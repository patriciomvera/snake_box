import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1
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
private def s40601 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473717) (lf 891795195497594902) (lf 57349)) (node (lf 10625612834976808796176) (lf 123154362826848) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 13893181639) (lf 900819987743703094) (lf 13893181639) (lf 13893181639)) (node (lf 13060754226330580041762) (lf 855768600722751496) (lf 13060754226330580041762) (lf 13060754226330580041762))) (node (node (lf 9731907717) (lf 3375457) (lf 828755800662294560) (lf 9731907717)) (node (lf 2751782921) (lf 8265060165114212745244) (lf 2751782921) (lf 2751782921)) (node (lf 59928820162573) (lf 126450683117632) (lf 59928820162573) (lf 59928820162573)) (node (lf 16040878283) (lf 693631310173995020) (lf 16040878283) (lf 16040878283))) (node (node (lf 2214731785) (lf 954848891969896476) (lf 765703202024013862) (lf 2214731785)) (node (lf 532497) (lf 136347495432232) (lf 532497) (lf 532497)) (node (lf 123709085556881) (lf 1103496267310956556) (lf 123709085556881) (lf 123709085556881)) (node (lf 958517) (lf 936853185493598220) (lf 958517) (lf 958517))) (node (node (lf 50031738724379) (lf 100064886784054) (lf 1044946176573243466) (lf 50031738724379)) (node (lf 12685107357) (lf 1116987273641754668) (lf 12685107357) (lf 12685107357)) (node (lf 122610379350219) (lf 16443179096) (lf 122610379350219) (lf 122610379350219)) (node (lf 3326217) (lf 111063023042580) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1138821) (lf 3440961) (lf 720660608680460314) (lf 1138821)) (node (lf 6644080675) (lf 981870486713860124) (lf 6644080675) (lf 6644080675)) (node (lf 48933703852101) (lf 918836583665762362) (lf 48933703852101) (lf 48933703852101)) (node (lf 57731273252903) (lf 8560027915313891016712) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 81000833945388945089052676) (lf 3441009) (lf 882793493800976416) (lf 81000833945388945089052676)) (node (lf 12550774955) (lf 94561490010152) (lf 12550774955) (lf 12550774955)) (node (lf 114912724033677) (lf 9150539935839179931724) (lf 114912724033677) (lf 114912724033677)) (node (lf 1941709) (lf 6272568601973985820684) (lf 1941709) (lf 1941709))) (node (node (lf 5570207763) (lf 9060220968) (lf 882796792335859750) (lf 5570207763)) (node (lf 1387172460461703204) (lf 116554944118824) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 14295916739) (lf 134705744510996) (lf 14295916739) (lf 14295916739)) (node (lf 2039929) (lf 8191291194421656813580) (lf 2039929) (lf 2039929))) (node (node (lf 8043492070650799079562) (lf 102263641604154) (lf 108864402554950) (lf 8043492070650799079562)) (node (lf 6644342851) (lf 102261292744756) (lf 6644342851) (lf 6644342851)) (node (lf 14832853149) (lf 1103509465343000646) (lf 14832853149) (lf 14832853149)) (node (lf 3277077) (lf 909835981346619412) (lf 3277077) (lf 3277077)))) (node (node (node (lf 872488965) (lf 3244363) (lf 765696604954247194) (lf 872488965)) (node (lf 55528894275619) (lf 954848888547082268) (lf 55528894275619) (lf 55528894275619)) (node (lf 128107132035269) (lf 8486457139288823463994) (lf 128107132035269) (lf 128107132035269)) (node (lf 131407143297191) (lf 1044936277747367944) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 7527046286980775231620) (lf 3375485) (lf 8781695102167609573408) (lf 7527046286980775231620)) (node (lf 103915460010125) (lf 116553870114856) (lf 103915460010125) (lf 103915460010125)) (node (lf 5302214727) (lf 1008926170010091610) (lf 5302214727) (lf 5302214727)) (node (lf 909417) (lf 8559982881516640485388) (lf 909417) (lf 909417))) (node (node (lf 10182836931262867980292) (lf 136348770959400) (lf 101166478983210) (lf 10182836931262867980292)) (node (lf 135802505339063) (lf 918828887084269612) (lf 135802505339063) (lf 135802505339063)) (node (lf 134154714497220) (lf 87968782680096) (lf 134154714497220) (lf 134154714497220)) (node (lf 2007277) (lf 82469277843476) (lf 2007277) (lf 2007277))) (node (node (lf 121506572230797) (lf 116557561364544) (lf 8560199085085080240196) (lf 121506572230797)) (node (lf 55530236715075) (lf 112156897542196) (lf 55530236715075) (lf 55530236715075)) (node (lf 123710025195679) (lf 5682227753418909384712) (lf 123710025195679) (lf 123710025195679)) (node (lf 3490077) (lf 6272586621870053474326) (lf 3490077) (lf 3490077)))) (node (node (node (lf 882795696314450053) (lf 3211609) (lf 8781559990880253329434) (lf 882795696314450053)) (node (lf 56628540153895) (lf 8043618171436002656284) (lf 56628540153895) (lf 56628540153895)) (node (lf 120410416455883) (lf 1008918473160097856) (lf 120410416455883) (lf 120410416455883)) (node (lf 8121032805) (lf 7674737322161552801800) (lf 8121032805) (lf 8121032805))) (node (node (lf 1695889) (lf 85764591550471) (lf 1044936279626416164) (lf 1695889)) (node (lf 12819226795) (lf 102258876825640) (lf 12819226795) (lf 12819226795)) (node (lf 1712209) (lf 1103490769484300296) (lf 1712209) (lf 1712209)) (node (lf 13651122103079349665842) (lf 7453232280287582666764) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 12282159251) (lf 4295393291) (lf 111063426596938) (lf 12282159251)) (node (lf 172627285393434) (lf 1116987273641459756) (lf 172627285393434) (lf 172627285393434)) (node (lf 53332287332425) (lf 1103489671985922086) (lf 53332287332425) (lf 53332287332425)) (node (lf 3227907) (lf 909815090625380372) (lf 3227907) (lf 3227907))) (node (node (lf 10805829787) (lf 954875276826345483) (lf 1044946171204403274) (lf 10805829787)) (node (lf 117111478853765) (lf 837769590544482358) (lf 117111478853765) (lf 117111478853765)) (node (lf 123710025212065) (lf 74772696432648) (lf 123710025212065) (lf 123710025212065)) (node (lf 3162411) (lf 7674593214670058078230) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 548869) (lf 3408183) (lf 8781559988681230073878) (lf 548869)) (node (lf 10625756967207516225552) (lf 1117015862219309152) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 8486430125394151096454) (lf 8043735279319965663286) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1859779) (lf 7674539163777948139528) (lf 1859779) (lf 1859779))) (node (node (lf 1138699) (lf 3514795) (lf 936849888300892192) (lf 1138699)) (node (lf 7046766629) (lf 8265096193911231774748) (lf 7046766629) (lf 7046766629)) (node (lf 12249124496039062568972) (lf 9150503904843137646664) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 130857723248842) (lf 765688905285664780) (lf 130857723248842) (lf 130857723248842))) (node (node (lf 5436088337) (lf 981870486713761803) (lf 909828290939273254) (lf 5436088337)) (node (lf 3959857203) (lf 1008916274136809512) (lf 3959857203) (lf 3959857203)) (node (lf 941365585509941392) (lf 82471224000532) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 991351) (lf 8191237151226128269324) (lf 991351) (lf 991351))) (node (node (lf 85232590957988797898440714) (lf 954863185889493046) (lf 1044949475108126800) (lf 85232590957988797898440714)) (node (lf 105015911309471) (lf 900819985864507444) (lf 105015911309471) (lf 105015911309471)) (node (lf 122610245066955) (lf 134703463514182) (lf 122610245066955) (lf 122610245066955)) (node (lf 3260685) (lf 107764890763284) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1138823) (lf 3178821) (lf 7674584209669826576410) (lf 1138823)) (node (lf 11208532131) (lf 1116978477548240924) (lf 11208532131) (lf 11208532131)) (node (lf 48933166948361) (lf 102261292793914) (lf 48933166948361) (lf 48933166948361)) (node (lf 108203214782563847118798886) (lf 7305658325498614562824) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 95117487743109) (lf 3391859) (lf 7674737335355692335136) (lf 95117487743109)) (node (lf 6862972516324592599178) (lf 918828887084204072) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 130305886822541) (lf 9150593979034708475980) (lf 130305886822541) (lf 130305886822541)) (node (lf 909415) (lf 675616915825278988) (lf 909415) (lf 909415))) (node (node (lf 10403111059) (lf 109960491499560) (lf 7674755353052736733222) (lf 10403111059)) (node (lf 1499191) (lf 119853479051304) (lf 1499191) (lf 1499191)) (node (lf 1728659) (lf 1103509462121775126) (lf 1728659) (lf 1728659)) (node (lf 1693419988130267224) (lf 1071933684510818316) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 1286173) (lf 954865384644313146) (lf 999913479236993104) (lf 1286173)) (node (lf 13356277955) (lf 116553870213172) (lf 13356277955) (lf 13356277955)) (node (lf 14832804045) (lf 134703731114058) (lf 14832804045) (lf 14832804045)) (node (lf 3227927) (lf 936859778536783892) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1409392645) (lf 3457357) (lf 936849887898239002) (lf 1409392645)) (node (lf 55528894308389) (lf 1116978477548339228) (lf 55528894308389) (lf 55528894308389)) (node (lf 1044949476249747652) (lf 9150566947541339553850) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 8781695141208057757862) (lf 909831587460890632) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 647185) (lf 3473789) (lf 747687704002871332) (lf 647185)) (node (lf 1062944631225090188) (lf 126450682724392) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 7449731143) (lf 1117012562409193562) (lf 7449731143) (lf 7449731143)) (node (lf 893009) (lf 855771899526119436) (lf 893009) (lf 893009))) (node (node (lf 10182981059645553156100) (lf 837764098019508268) (lf 7453367404769078444074) (lf 10182981059645553156100)) (node (lf 105015642742935) (lf 94564711301164) (lf 105015642742935) (lf 105015642742935)) (node (lf 14967005335) (lf 134702523777060) (lf 14967005335) (lf 14967005335)) (node (lf 1941693) (lf 747682203089190932) (lf 1941693) (lf 1941693))) (node (node (lf 990879889489084556) (lf 123154631229504) (lf 999906875724726340) (lf 990879889489084556)) (node (lf 55530505183301) (lf 116554944118836) (lf 55530505183301) (lf 55530505183301)) (node (lf 14967070879) (lf 7305541231908302716936) (lf 14967070879) (lf 14967070879)) (node (lf 3244321) (lf 7453205264187376533526) (lf 3244321) (lf 3244321)))) (node (node (node (lf 319495) (lf 3359067) (lf 8781587012478017601562) (lf 319495)) (node (lf 88859811120685952352403462) (lf 900805692213428252) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14698520779) (lf 981901273039798336) (lf 14698520779) (lf 14698520779)) (node (lf 57731139051561) (lf 909801897425715208) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 1302663) (lf 774704907143184412) (lf 936853187104210980) (lf 1302663)) (node (lf 16040583343) (lf 981886979388424232) (lf 16040583343) (lf 16040583343)) (node (lf 5436465225) (lf 1103509461182251016) (lf 5436465225) (lf 5436465225)) (node (lf 2007219) (lf 7231889365801174908940) (lf 2007219) (lf 2007219))) (node (node (lf 12416376969) (lf 119852807651339) (lf 127556101013608) (lf 12416376969)) (node (lf 105016045559979) (lf 7822338316140471222316) (lf 105016045559979) (lf 105016045559979)) (node (lf 1549291054346960968) (lf 134701315194918) (lf 1549291054346960968) (lf 1549291054346960968)) (node (lf 3318163) (lf 909817289648668692) (lf 3318163) (lf 3318163))) (node (node (lf 10671579287) (lf 1117004867103031372) (lf 8560289163674697580624) (lf 10671579287)) (node (lf 918844288368394372) (lf 8043618185729653817398) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 123709890896033) (lf 6051207670890045292552) (lf 123709890896033) (lf 123709890896033)) (node (lf 3309867) (lf 7674611229068567592982) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 155659) (lf 3391803) (lf 1071939182068957206) (lf 155659)) (node (lf 10805813393) (lf 774704900767809564) (lf 10805813393) (lf 10805813393)) (node (lf 57729259987013) (lf 8265123229802647207990) (lf 57729259987013) (lf 57729259987013)) (node (lf 107598678076773038304280644) (lf 7453205256490795139080) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 614411) (lf 3424613) (lf 882809991307231264) (lf 614411)) (node (lf 90067113590792198824411146) (lf 981870487385358364) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 130306155323595) (lf 981894676641169480) (lf 130306155323595) (lf 130306155323595)) (node (lf 130857051963562) (lf 891789696731086860) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 14026940557) (lf 85768618082315) (lf 1044936279760633894) (lf 14026940557)) (node (lf 3959840803) (lf 954875276826345512) (lf 3959840803) (lf 3959840803)) (node (lf 1728595) (lf 134701583253524) (lf 1728595) (lf 1728595)) (node (lf 974903) (lf 891789697939456012) (lf 974903) (lf 974903))) (node (node (lf 120407194837147) (lf 1008906378532012043) (lf 130854232637528) (lf 120407194837147)) (node (lf 105015844126878) (lf 1008906378532012084) (lf 105015844126878) (lf 105015844126878)) (node (lf 999920078253867210) (lf 1103490773510832196) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3211535) (lf 122058542137364) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1204363) (lf 3162439) (lf 7231871359099246788634) (lf 1204363)) (node (lf 11476983971) (lf 7527046286976412385308) (lf 11476983971) (lf 11476983971)) (node (lf 57729796874249) (lf 8265042167208377647162) (lf 57729796874249) (lf 57729796874249)) (node (lf 131407277777095) (lf 8560036922513145774088) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 95118293049477) (lf 3408249) (lf 8781559994178788212768) (lf 95118293049477)) (node (lf 7315234859) (lf 94564711235624) (lf 7315234859) (lf 7315234859)) (node (lf 8707854109071898132620) (lf 981901273710936148) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7449927727) (lf 6272586616372495335436) (lf 7449927727) (lf 7449927727))) (node (node (lf 945853788618670227) (lf 123151745089547) (lf 8781559997477323096102) (lf 945853788618670227)) (node (lf 1396180759362289686) (lf 1035951066443415592) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 48933972369429) (lf 909811794976522266) (lf 48933972369429) (lf 48933972369429)) (node (lf 1153058410315284712) (lf 720658405899026452) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 18143888187405) (lf 1116994971498381370) (lf 127556100358232) (lf 18143888187405)) (node (lf 13624729795) (lf 126450682822708) (lf 13624729795) (lf 13624729795)) (node (lf 53332690034767) (lf 1103509466014089296) (lf 53332690034767) (lf 53332690034767)) (node (lf 3162395) (lf 1071967769371164692) (lf 3162395) (lf 3162395)))) (node (node (node (lf 4630683653) (lf 3244369) (lf 936853186433122330) (lf 4630683653)) (node (lf 88255274378863047984037892) (lf 7527091322972686172188) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1044949476249747592) (lf 1116994970223149114) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 1908841) (lf 7305793433487435923464) (lf 1908841) (lf 1908841))) (node (node (lf 385055) (lf 3383707) (lf 7305676355290286866468) (lf 385055)) (node (lf 1433647) (lf 900819985864507432) (lf 1433647) (lf 1433647)) (node (lf 14966989007) (lf 1103458883646619656) (lf 14966989007) (lf 14966989007)) (node (lf 958547) (lf 720652912099065868) (lf 958547) (lf 958547))) (node (node (lf 1252030384766599174) (lf 954857684640038923) (lf 8191264189316566958122) (lf 1252030384766599174)) (node (lf 9076626847213796245654) (lf 819749696892747820) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 16577716375) (lf 1103492970386636836) (lf 16577716375) (lf 16577716375)) (node (lf 25636552814) (lf 909811792090447892) (lf 25636552814) (lf 25636552814))) (node (node (lf 990895282853224588) (lf 126452897726528) (lf 8560199086184591867974) (lf 990895282853224588)) (node (lf 97926681079912863791333380) (lf 1035947767908483124) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 53332690018337) (lf 693629111150739464) (lf 53332690018337) (lf 53332690018337)) (node (lf 3195173) (lf 6125057705276382412822) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1368199) (lf 3490139) (lf 8781650062872800903194) (lf 1368199)) (node (lf 819750800901554310) (lf 1008892084880932892) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 8043708269824413548682) (lf 1117009263874179136) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 66527500509225) (lf 936823495189987336) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 1695903) (lf 819740903148535836) (lf 891802892078989348) (lf 1695903)) (node (lf 4362461225) (lf 1116994970222805032) (lf 4362461225) (lf 4362461225)) (node (lf 6510223437) (lf 1103466580496564236) (lf 6510223437) (lf 6510223437)) (node (lf 1859795) (lf 8560054939110678544396) (lf 1859795) (lf 1859795))) (node (node (lf 12349259912) (lf 6711312391) (lf 936856486981271620) (lf 12349259912)) (node (lf 105015911276699) (lf 8265096202707324796972) (lf 105015911276699) (lf 105015911276699)) (node (lf 12691900407449987481672) (lf 1103509463463952426) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 3482023) (lf 101166210138132) (lf 3482023) (lf 3482023))) (node (node (lf 14966579351) (lf 1008922871206674443) (lf 14966579351) (lf 14966579351)) (node (lf 1630279) (lf 9150422830154240180278) (lf 1630279) (lf 1630279)) (node (lf 1153045214564941984) (lf 7453160220494521352200) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3457325) (lf 882809990636142614) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 548883) (lf 3522875) (lf 855771900465643546) (lf 548883)) (node (lf 1008894837821505680) (lf 85766202261532) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 44535120453641) (lf 9150593966940080570422) (lf 44535120453641) (lf 44535120453641)) (node (lf 107598678076773038304034852) (lf 828752500516749320) (lf 107598678076773038304034852) (lf 107598678076773038304034852))) (node (node (lf 1663115) (lf 3457383) (lf 999903581619077152) (lf 1663115)) (node (lf 102816082665643) (lf 9150593952646429409308) (lf 102816082665643) (lf 102816082665643)) (node (lf 121509793849485) (lf 1035937872303915080) (lf 121509793849485) (lf 121509793849485)) (node (lf 892973) (lf 999876089398591500) (lf 892973) (lf 892973))) (node (node (lf 936836693155217544) (lf 3489988619) (lf 104464745431078) (lf 936836693155217544)) (node (lf 12550824099) (lf 1035940071326973992) (lf 12550824099) (lf 12550824099)) (node (lf 6107586627) (lf 111058526748692) (lf 6107586627) (lf 6107586627)) (node (lf 16712130743) (lf 8191264172823892541452) (lf 16712130743) (lf 16712130743))) (node (node (lf 120407194820755) (lf 100064887078966) (lf 936856487383924804) (lf 120407194820755)) (node (lf 1597507) (lf 102258876825652) (lf 1597507) (lf 1597507)) (node (lf 999919527894007962) (lf 1103512763743715396) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3326223) (lf 936856480001851412) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1597587) (lf 3293511) (lf 855777398023864346) (lf 1597587)) (node (lf 15235113123) (lf 9150359765465805717532) (lf 15235113123) (lf 15235113123)) (node (lf 110514274869385) (lf 9150503897146556252218) (lf 110514274869385) (lf 110514274869385)) (node (lf 131407143526599) (lf 891813890416492552) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 6346382602072256233604) (lf 3506553) (lf 8781587015776552484896) (lf 6346382602072256233604)) (node (lf 59926403915789) (lf 102258474123304) (lf 59926403915789) (lf 59926403915789)) (node (lf 5436465227) (lf 8486511196778003169364) (lf 5436465227) (lf 5436465227)) (node (lf 7449976937) (lf 7453178237092054122508) (lf 7449976937) (lf 7449976937))) (node (node (lf 29139004465157) (lf 126452897726504) (lf 1071947978161979430) (lf 29139004465157)) (node (lf 101717107957927) (lf 1117019159478976552) (lf 101717107957927) (lf 101717107957927)) (node (lf 12544308434414017740820) (lf 134702523744288) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 2105589) (lf 104463671148564) (lf 2105589) (lf 2105589))) (node (node (lf 1279039888305586188) (lf 112159514787904) (lf 7674737355146901635140) (lf 1279039888305586188)) (node (lf 15235375299) (lf 1008916274136809524) (lf 15235375299) (lf 15235375299)) (node (lf 6376087631) (lf 134706147213400) (lf 6376087631) (lf 6376087631)) (node (lf 3375389) (lf 1071971067906097172) (lf 3375389) (lf 3375389)))) (node (node (node (lf 13221568645) (lf 3424597) (lf 7453376403172240179226) (lf 13221568645)) (node (lf 11074289796) (lf 819740900799725596) (lf 11074289796) (lf 11074289796)) (node (lf 99739700883462732043010058) (lf 109957874253888) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 8121032807) (lf 8191237149027105013768) (lf 8121032807) (lf 8121032807))) (node (node (lf 1187979) (lf 3506559) (lf 882806693040783396) (lf 1187979)) (node (lf 3154468903) (lf 1008906378532012072) (lf 3154468903) (lf 3154468903)) (node (lf 16040714443) (lf 1103473177297993736) (lf 16040714443) (lf 16040714443)) (node (lf 974899) (lf 7453223273088327909388) (lf 974899) (lf 974899))) (node (node (lf 1237139) (lf 1116987274916986924) (lf 8191291210914331230250) (lf 1237139)) (node (lf 16644513974) (lf 981879282807078956) (lf 16644513974) (lf 16644513974)) (node (lf 135254830104726) (lf 1103512761596231716) (lf 135254830104726) (lf 135254830104726)) (node (lf 17249009888) (lf 738678302235164692) (lf 17249009888) (lf 17249009888))) (node (node (lf 6375612447) (lf 136348770959424) (lf 1044943972181147718) (lf 6375612447)) (node (lf 112713432342723) (lf 1117015860944044084) (lf 112713432342723) (lf 112713432342723)) (node (lf 1585320401457315872) (lf 882780298318872584) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3227943) (lf 6272640665065582018582) (lf 3227943) (lf 3227943)))) (node (node (node (lf 9740205138888510980100) (lf 3244383) (lf 8560027928508030550048) (lf 9740205138888510980100)) (node (lf 8486322024707295297670) (lf 7822320292945868685340) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 44535388921869) (lf 1117012562409111616) (lf 44535388921869) (lf 44535388921869)) (node (lf 136355080093896) (lf 999873890375893000) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 1140957193) (lf 85766202163207) (lf 8560226089090658467876) (lf 1140957193)) (node (lf 4362444817) (lf 119852807749672) (lf 4362444817) (lf 4362444817)) (node (lf 123709085573325) (lf 134702523580428) (lf 123709085573325) (lf 123709085573325)) (node (lf 2007157) (lf 101164465717260) (lf 2007157) (lf 2007157))) (node (node (lf 32437673631771) (lf 837769595309211702) (lf 936857586492899398) (lf 32437673631771)) (node (lf 855787295844221082) (lf 8265123224305089069100) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 1558297154224275530) (lf 111063023394890) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3211529) (lf 909820588183601172) (lf 3211529) (lf 3211529))) (node (node (lf 53330676293663) (lf 1008926169741606923) (lf 53330676293663) (lf 53330676293663)) (node (lf 12027736542807803314182) (lf 100062269538358) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 6913040483) (lf 5903651732698609958920) (lf 6913040483) (lf 6913040483)) (node (lf 3309873) (lf 7674728322658879438870) (lf 3309873) (lf 3309873)))))) (node (node (node (node (node (lf 90117) (lf 3506485) (lf 7674755344256643710998) (lf 90117)) (node (lf 10625756950164884652048) (lf 123152013983755) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 15503794375) (lf 9150485880549023481910) (lf 15503794375) (lf 15503794375)) (node (lf 1892579) (lf 7231817306008113594376) (lf 1892579) (lf 1892579))) (node (node (lf 13490004101) (lf 3408225) (lf 7453250305681208459296) (lf 13490004101)) (node (lf 7046766631) (lf 918820092602056732) (lf 7046766631) (lf 7046766631)) (node (lf 59928551661581) (lf 136347495727168) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040878251) (lf 720652908340871180) (lf 16040878251) (lf 16040878251))) (node (node (lf 139273) (lf 954848888546885643) (lf 104465954029606) (lf 139273)) (node (lf 11215908652483279650832) (lf 918844280247222312) (lf 11215908652483279650832) (lf 11215908652483279650832)) (node (lf 123709085524113) (lf 134699570364428) (lf 123709085524113) (lf 123709085524113)) (node (lf 2040053) (lf 104463000600588) (lf 2040053) (lf 2040053))) (node (node (lf 50031738740763) (lf 900819990360948790) (lf 1071967774337515594) (lf 50031738740763)) (node (lf 12684992669) (lf 9150620983040286703660) (lf 12684992669) (lf 12684992669)) (node (lf 122610379350171) (lf 134705074077790) (lf 122610379350171) (lf 122610379350171)) (node (lf 3178765) (lf 114361557975060) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1204357) (lf 3506497) (lf 6125057707475405668378) (lf 1204357)) (node (lf 2886000675) (lf 1008892084880736284) (lf 2886000675) (lf 2886000675)) (node (lf 57729796874309) (lf 954865381221597242) (lf 57729796874309) (lf 57729796874309)) (node (lf 61029808365607) (lf 828753600028393480) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 81000834017446539126980612) (lf 3457393) (lf 8191237162221244547104) (lf 81000834017446539126980612)) (node (lf 102816082649251) (lf 819749693805658152) (lf 102816082649251) (lf 102816082649251)) (node (lf 121510062301325) (lf 8265123241897275113548) (lf 121510062301325) (lf 121510062301325)) (node (lf 1941677) (lf 7305586270103599759372) (lf 1941677) (lf 1941677))) (node (node (lf 1812127763) (lf 4295294987) (lf 7453376409769309945894) (lf 1812127763)) (node (lf 1387172460461703188) (lf 1035944469373550632) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 14295916691) (lf 1103472078725873686) (lf 14295916691) (lf 14295916691)) (node (lf 13872496543863466164312) (lf 8560226075896518934540) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 8043618172539944263818) (lf 102258876825611) (lf 936859785918808138) (lf 8043618172539944263818)) (node (lf 5033746499) (lf 1116994970222805044) (lf 5033746499) (lf 5033746499)) (node (lf 15101305045) (lf 1103512763877933126) (lf 15101305045) (lf 15101305045)) (node (lf 3326229) (lf 936857579513495572) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1409359877) (lf 3342667) (lf 8191120065332397817882) (lf 1409359877)) (node (lf 29140078370853) (lf 981870486713958428) (lf 29140078370853) (lf 29140078370853)) (node (lf 114912455598217) (lf 9150539925943575281722) (lf 114912455598217) (lf 114912455598217)) (node (lf 135805189808295) (lf 1071957875511640072) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 139275) (lf 3391869) (lf 828753601907441700) (lf 139275)) (node (lf 130303739076749) (lf 119852807651368) (lf 130303739076749) (lf 130303739076749)) (node (lf 6375989323) (lf 8486511200076538052698) (lf 6375989323) (lf 6375989323)) (node (lf 909393) (lf 8781343810401557757964) (lf 909393) (lf 909393))) (node (node (lf 10182981046450943836164) (lf 94561490010123) (lf 999900283755282474) (lf 10182981046450943836164)) (node (lf 101717107859607) (lf 954857684640104492) (lf 101717107859607) (lf 101717107859607)) (node (lf 1098999269653364932) (lf 1103509462792863776) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 2007261) (lf 1044917583901540372) (lf 2007261) (lf 2007261))) (node (node (lf 103914654638221) (lf 119852807749643) (lf 936856480538820676) (lf 103914654638221)) (node (lf 55530505150531) (lf 1117004865827602484) (lf 55530505150531) (lf 55530505150531)) (node (lf 15101321423) (lf 5903588682303826657288) (lf 15101321423) (lf 15101321423)) (node (lf 3522845) (lf 7453178242589612261398) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1105927) (lf 3227993) (lf 936833390794637338) (lf 1105927)) (node (lf 88858040197222780681601030) (lf 8264979100320919928860) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 13893214411) (lf 112156897542208) (lf 13893214411) (lf 13893214411)) (node (lf 7047258185) (lf 891787498916200456) (lf 7047258185) (lf 7047258185))) (node (node (lf 1302667) (lf 85764591550475) (lf 1071957877390688292) (lf 1302667)) (node (lf 16040452267) (lf 900822184887795752) (lf 16040452267) (lf 16040452267)) (node (lf 44535523156041) (lf 1103492968507588616) (lf 44535523156041) (lf 44535523156041)) (node (lf 2023669) (lf 8191102043237306908684) (lf 2023669) (lf 2023669))) (node (node (lf 12282224791) (lf 9328656436) (lf 114361961480272) (lf 12282224791)) (node (lf 172627285327898) (lf 8265042159511796252716) (lf 172627285327898) (lf 172627285327898)) (node (lf 66526963769429) (lf 1103490771497566246) (lf 66526963769429) (lf 66526963769429)) (node (lf 3252619) (lf 936836688792256532) (lf 3252619) (lf 3252619))) (node (node (lf 10805829783) (lf 981896874993221643) (lf 1071967769371279434) (lf 10805829783)) (node (lf 117111747289221) (lf 7379535399074901999670) (lf 117111747289221) (lf 117111747289221)) (node (lf 141302345490641) (lf 999873890375335944) (lf 141302345490641) (lf 141302345490641)) (node (lf 3195179) (lf 747680007421476886) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 155655) (lf 3424567) (lf 936831191771381782) (lf 155655)) (node (lf 10805829789) (lf 136348502524004) (lf 10805829789) (lf 10805829789)) (node (lf 1646665) (lf 8265096208204882935862) (lf 1646665) (lf 1646665)) (node (lf 1859747) (lf 693629115311538184) (lf 1859747) (lf 1859747))) (node (node (lf 106507) (lf 3309923) (lf 101165807894560) (lf 106507)) (node (lf 57727112224777) (lf 954848889621086236) (lf 57727112224777) (lf 57727112224777)) (node (lf 12249124497688531337228) (lf 8265096218100487585864) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 130857723248810) (lf 101164465160204) (lf 130857723248810) (lf 130857723248810))) (node (node (lf 663569) (lf 981870490002604060) (lf 936849888703545382) (lf 663569)) (node (lf 3557187619) (lf 109957874253864) (lf 3557187619) (lf 3557187619)) (node (lf 1008921229322190992) (lf 134700240912404) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 8121147495) (lf 8560172032700990390284) (lf 8121147495) (lf 8121147495))) (node (node (lf 85232590957989897410068490) (lf 981884780365135879) (lf 1071971072872398928) (lf 85232590957989897410068490)) (node (lf 860289795624386718) (lf 918834384642424884) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 122610245066907) (lf 111063426048074) (lf 122610245066907) (lf 122610245066907)) (node (lf 3293453) (lf 111063425695764) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1204359) (lf 3195205) (lf 8781388854094412939290) (lf 1204359)) (node (lf 11476967587) (lf 774704901304713244) (lf 11476967587) (lf 11476967587)) (node (lf 57729259970569) (lf 1035930175722225722) (lf 57729259970569) (lf 57729259970569)) (node (lf 131407277777123) (lf 7453232278088559411208) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 95118293082253) (lf 3424627) (lf 7674755349754201849888) (lf 95118293082253)) (node (lf 1417261) (lf 954857684640038952) (lf 1417261) (lf 1417261)) (node (lf 8707854109071898132676) (lf 1035940071327170636) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7449927759) (lf 5903651734897633214476) (lf 7449927759) (lf 7449927759))) (node (node (lf 12013723795) (lf 116553870016523) (lf 909818390100131878) (lf 12013723795)) (node (lf 30239992635415) (lf 1035947767908483112) (lf 30239992635415) (lf 30239992635415)) (node (lf 14698569923) (lf 1103469879971020826) (lf 14698569923) (lf 14698569923)) (node (lf 141303956299961) (lf 8560289126291302236172) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 18143888236565) (lf 981886979388424203) (lf 1044949475510779984) (lf 18143888236565)) (node (lf 13624713411) (lf 119852807749684) (lf 13624713411) (lf 13624713411)) (node (lf 14832803997) (lf 1103509465611436106) (lf 14832803997) (lf 14832803997)) (node (lf 3277079) (lf 111056580591636) (lf 3277079) (lf 3277079)))) (node (node (node (lf 2483134469) (lf 3490125) (lf 101165405241370) (lf 2483134469)) (node (lf 55528894341157) (lf 6863008536317934354460) (lf 55528894341157) (lf 55528894341157)) (node (lf 936859236700815496) (lf 1008908577824047162) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 9076843046387410583718) (lf 936853185225162760) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 90119) (lf 3506557) (lf 8560036937906308562980) (lf 90119)) (node (lf 1062952877763674252) (lf 136347495333928) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 7449862223) (lf 1035951066443448416) (lf 7449862223) (lf 7449862223)) (node (lf 860241) (lf 7305631306099873546252) (lf 860241) (lf 860241))) (node (node (lf 1237015) (lf 94562295316491) (lf 7453376411968333201450) (lf 1237015)) (node (lf 135802505322663) (lf 1035922479140732972) (lf 135802505322663) (lf 135802505322663)) (node (lf 14161600663) (lf 1103489671851704356) (lf 14161600663) (lf 14161600663)) (node (lf 1810621) (lf 765696601867108372) (lf 1810621) (lf 1810621))) (node (node (lf 990895282853224602) (lf 6711410695) (lf 1044942872669519940) (lf 990895282853224602)) (node (lf 55531042054213) (lf 1117009263874179124) (lf 55531042054213) (lf 55531042054213)) (node (lf 1008928926708908190) (lf 7453115184498247565320) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3277089) (lf 7674566193072293806102) (lf 3277089) (lf 3277089)))) (node (node (node (lf 581639) (lf 3391835) (lf 999883785980543002) (lf 581639)) (node (lf 100617059360931) (lf 918820090991345692) (lf 100617059360931) (lf 100617059360931)) (node (lf 13893198019) (lf 1008922871206674496) (lf 13893198019) (lf 13893198019)) (node (lf 8121032777) (lf 8191264170624869285896) (lf 8121032777) (lf 8121032777))) (node (node (lf 1433735) (lf 85765396856843) (lf 7674728330355460833316) (lf 1433735)) (node (lf 1071961176664260774) (lf 1008908577555300392) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 6510223439) (lf 1103512759717183496) (lf 6510223439) (lf 6510223439)) (node (lf 2023651) (lf 7453250294686092181516) (lf 2023651) (lf 2023651))) (node (node (lf 12416458889) (lf 123151745187847) (lf 130854635896942) (lf 12416458889)) (node (lf 105016045559963) (lf 8265060173910305767468) (lf 105016045559963) (lf 105016045559963)) (node (lf 1549304248956297300) (lf 1103509463195516966) (lf 1549304248956297300) (lf 1549304248956297300)) (node (lf 3326211) (lf 936838887815544852) (lf 3326211) (lf 3326211))) (node (node (lf 12819095707) (lf 981901276059746388) (lf 8781650092559614853200) (lf 12819095707)) (node (lf 954873085387358340) (lf 8264979114614571089974) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 141302345375905) (lf 6124994647185017716744) (lf 141302345375905) (lf 141302345375905)) (node (lf 3326251) (lf 8781415873493153955862) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 286731) (lf 3440955) (lf 6051252716781923729434) (lf 286731)) (node (lf 15100813469) (lf 85765396955164) (lf 15100813469) (lf 15100813469)) (node (lf 40136939708425) (lf 981884781036519478) (lf 40136939708425) (lf 40136939708425)) (node (lf 107598678076773038304280612) (lf 7674566185375712411656) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 1155211) (lf 3457381) (lf 909831589071503392) (lf 1155211)) (node (lf 10994466657705893576714) (lf 9150566931048665137180) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 114912724082829) (lf 9150566955237920948296) (lf 114912724082829) (lf 114912724082829)) (node (lf 1941613) (lf 909804095509004300) (lf 1941613) (lf 1941613))) (node (node (lf 10805715081) (lf 1116978477548142599) (lf 1071957877524906022) (lf 10805715081)) (node (lf 12550856883) (lf 981896874993221672) (lf 12550856883) (lf 12550856883)) (node (lf 6107603027) (lf 16443179028) (lf 6107603027) (lf 6107603027)) (node (lf 7986798647) (lf 8191246158425383026700) (lf 7986798647) (lf 7986798647))) (node (node (lf 102814874558611) (lf 1008906381418037302) (lf 1044957171689521246) (lf 102814874558611)) (node (lf 105015575691422) (lf 100062269456436) (lf 105015575691422) (lf 105015575691422)) (node (lf 999920078253867162) (lf 1103496271069052996) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3244303) (lf 127556100358164) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1335435) (lf 3211591) (lf 7453232287984164061210) (lf 1335435)) (node (lf 12013854883) (lf 7822194192156302082076) (lf 12013854883) (lf 12013854883)) (node (lf 57730333745161) (lf 900822186766958650) (lf 57730333745161) (lf 57730333745161)) (node (lf 131407277777063) (lf 7305676339897124077576) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 112710479093893) (lf 3424633) (lf 936836689329520672) (lf 112710479093893)) (node (lf 24741897609229) (lf 1035922479140667432) (lf 24741897609229) (lf 24741897609229)) (node (lf 8707854107422429315212) (lf 8486484175180238897236) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16040911055) (lf 828747003226963980) (lf 16040911055) (lf 16040911055))) (node (node (lf 29139004465171) (lf 9060515880) (lf 936839987864404006) (lf 29139004465171)) (node (lf 11437512780695877238806) (lf 1117015860944044072) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 48933972254741) (lf 1103509462390210586) (lf 48933972254741) (lf 48933972254741)) (node (lf 1153058410315284664) (lf 738672804676943892) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1279039888305635348) (lf 109960223064128) (lf 130854635290712) (lf 1279039888305635348)) (node (lf 14161600707) (lf 136347495432244) (lf 14161600707) (lf 14161600707)) (node (lf 6510338139) (lf 1103512764549021776) (lf 6510338139) (lf 6510338139)) (node (lf 3195163) (lf 114355115524116) (lf 3195163) (lf 3195163)))) (node (node (node (lf 4630814725) (lf 3342673) (lf 104463940124698) (lf 4630814725)) (node (lf 94569074278532) (lf 7822239228152575868956) (lf 94569074278532) (lf 94569074278532)) (node (lf 1044949476249731208) (lf 954873077803057216) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 7047274597) (lf 7453367386077380771848) (lf 7047274597) (lf 7047274597))) (node (node (lf 647199) (lf 3408255) (lf 7453250307880231714852) (lf 647199)) (node (lf 385067) (lf 918834384642424872) (lf 385067) (lf 385067)) (node (lf 16040730831) (lf 134699301371912) (lf 16040730831) (lf 16040730831)) (node (lf 958515) (lf 8781370831999322030092) (lf 958515) (lf 958515))) (node (node (lf 1252030385236402182) (lf 981879282806915083) (lf 8560199070791429079082) (lf 1252030385236402182)) (node (lf 9076653869361651826838) (lf 9150422824656682041388) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16577519767) (lf 1103496268921569316) (lf 16577519767) (lf 16577519767)) (node (lf 25636552798) (lf 936833390257324052) (lf 25636552798) (lf 25636552798))) (node (node (lf 1302559) (lf 126450682822667) (lf 936857580050448454) (lf 1302559)) (node (lf 97926681115941660810297348) (lf 1117012562409111604) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 53332689952801) (lf 720650709317615624) (lf 53332689952801) (lf 53332689952801)) (node (lf 3227941) (lf 7305649325995941199894) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1630343) (lf 3539291) (lf 7453223284083444187168) (lf 1630343)) (node (lf 1035923583015338118) (lf 85768618377244) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1679437) (lf 1008926169741606976) (lf 1679437) (lf 1679437)) (node (lf 136904835915977) (lf 8191291192222633558024) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1695919) (lf 819740897712504843) (lf 8560199067492894195748) (lf 1695919)) (node (lf 532527) (lf 109955995140136) (lf 532527) (lf 532527)) (node (lf 6510223433) (lf 1103469879031496716) (lf 6510223433) (lf 6510223433)) (node (lf 1859763) (lf 104465953816588) (lf 1859763) (lf 1859763))) (node (node (lf 101165808402568) (lf 6711312395) (lf 107764488273988) (lf 101165808402568)) (node (lf 105015911211163) (lf 954857685714108460) (lf 105015911211163) (lf 105015911211163)) (node (lf 1794139) (lf 16443228344) (lf 1794139) (lf 1794139)) (node (lf 3547567) (lf 909818389160312852) (lf 3547567) (lf 3547567))) (node (node (lf 14966841503) (lf 116554944118795) (lf 14966841503) (lf 14966841503)) (node (lf 56630151028807) (lf 918834384642506806) (lf 56630151028807) (lf 56630151028807)) (node (lf 1153045214564843680) (lf 7674521149379438624776) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3506477) (lf 909831588400414742) (lf 3506477) (lf 3506477))))) (node (node (node (node (lf 548899) (lf 3350935) (lf 7305631313796454940698) (lf 548899)) (node (lf 1335331) (lf 900805692213231644) (lf 1335331) (lf 1335331)) (node (lf 57730333745223) (lf 1035927976699265078) (lf 57730333745223) (lf 57730333745223)) (node (lf 1892455) (lf 7231862342004387381256) (lf 1892455) (lf 1892455))) (node (node (lf 1155085) (lf 3285391) (lf 1044939577892864032) (lf 1155085)) (node (lf 11745468587) (lf 1035913683048103964) (lf 11745468587) (lf 11745468587)) (node (lf 130305886871693) (lf 1117002666804543560) (lf 130305886871693) (lf 130305886871693)) (node (lf 7315693645) (lf 1044912086343385100) (lf 7315693645) (lf 7315693645))) (node (node (lf 1204243) (lf 100064618266664) (lf 1044939578295517222) (lf 1204243)) (node (lf 12550824083) (lf 1117004865827602472) (lf 12550824083) (lf 12550824083)) (node (lf 6107586579) (lf 134703730999316) (lf 6107586579) (lf 6107586579)) (node (lf 2023655) (lf 8560199054298754662412) (lf 2023655) (lf 2023655))) (node (node (lf 120409073901723) (lf 1035927978913873974) (lf 107764890927172) (lf 120409073901723)) (node (lf 4765294659) (lf 954865381221548084) (lf 4765294659) (lf 4765294659)) (node (lf 15101305051) (lf 1103492972668338246) (lf 15101305051) (lf 15101305051)) (node (lf 3178773) (lf 107758045659156) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1597603) (lf 3342663) (lf 7231889373497756303386) (lf 1597603)) (node (lf 8338730055520019054755) (lf 819740897712701468) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 128107132035271) (lf 8043735281518988918842) (lf 128107132035271) (lf 128107132035271)) (node (lf 127008828350631) (lf 909828288926007304) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 7526974222789667537028) (lf 3539321) (lf 1044923081460219936) (lf 7526974222789667537028)) (node (lf 11068532857727317475340) (lf 4295393320) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 5436465223) (lf 9150593983432754987092) (lf 5436465223) (lf 5436465223)) (node (lf 7449976913) (lf 7674539165976971395084) (lf 7449976913) (lf 7449976913))) (node (node (lf 46731190509573) (lf 126450682626059) (lf 104465954062378) (lf 46731190509573)) (node (lf 101717107957911) (lf 819749693805723692) (lf 101717107957911) (lf 101717107957911)) (node (lf 12544308436063486509076) (lf 1103489671583268896) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 2105581) (lf 882787994900283412) (lf 2105581) (lf 2105581))) (node (node (lf 88521223397517) (lf 116553870213127) (lf 891820484265033796) (lf 88521223397517)) (node (lf 1613893) (lf 109957874253876) (lf 1613893) (lf 1613893)) (node (lf 6376087583) (lf 1103512766159634536) (lf 6376087583) (lf 6376087583)) (node (lf 3391773) (lf 122052099637268) (lf 3391773) (lf 3391773)))) (node (node (node (lf 11074117765) (lf 3490133) (lf 7674755346455666966554) (lf 11074117765)) (node (lf 94569074278532) (lf 9150404801462079504412) (lf 94569074278532) (lf 94569074278532)) (node (lf 12175202411205714526218) (lf 1117002666804314176) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 7047274569) (lf 8560172030501967134728) (lf 7047274569) (lf 7047274569))) (node (node (lf 1187975) (lf 3539327) (lf 909828290805055524) (lf 1187975)) (node (lf 7449468971) (lf 100062269456424) (lf 7449468971) (lf 7449468971)) (node (lf 14966972615) (lf 134702523547656) (lf 14966972615) (lf 14966972615)) (node (lf 811091) (lf 8560027917512914272268) (lf 811091) (lf 811091))) (node (node (lf 12282224791) (lf 100064618266676) (lf 1044928579018358826) (lf 12282224791)) (node (lf 1531963) (lf 1008900880973955116) (lf 1531963) (lf 1531963)) (node (lf 135254024700054) (lf 101166210785318) (lf 135254024700054) (lf 135254024700054)) (node (lf 3162371) (lf 747685501624123412) (lf 3162371) (lf 3162371))) (node (node (lf 2080595991) (lf 918844280247222279) (lf 8191291228506517274698) (lf 2080595991)) (node (lf 117111478853827) (lf 126450683117620) (lf 117111478853827) (lf 117111478853827)) (node (lf 1585320401457250336) (lf 891787497707831304) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3260711) (lf 828753600967917590) (lf 3260711) (lf 3260711)))) (node (node (node (lf 79791760605864921497911300) (lf 3277151) (lf 828753601639006240) (lf 79791760605864921497911300)) (node (lf 2751782949) (lf 8265042150715703230492) (lf 2751782949) (lf 2751782949)) (node (lf 42336231399437) (lf 123152013983808) (lf 42336231399437) (lf 42336231399437)) (node (lf 16644907208) (lf 1044909887320686600) (lf 16644907208) (lf 16644907208))) (node (node (lf 2214731789) (lf 85766202163211) (lf 828755801064947750) (lf 2214731789)) (node (lf 532525) (lf 123151745286184) (lf 532525) (lf 532525)) (node (lf 123709085573321) (lf 1103490769752735756) (lf 123709085573321) (lf 123709085573321)) (node (lf 991349) (lf 1044936278015803404) (lf 991349) (lf 991349))) (node (node (lf 50029859676187) (lf 837769590141796363) (lf 108863999901766) (lf 50029859676187)) (node (lf 855787295844155546) (lf 981879283478380588) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 1558297154224275482) (lf 134703731900490) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3227913) (lf 936842186350477332) (lf 3227913) (lf 3227913))) (node (node (lf 35736342732817) (lf 1008926172627337306) (lf 35736342732817) (lf 35736342732817)) (node (lf 12027736546106405347334) (lf 1035927976698970166) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 6778806339) (lf 6051225685288554807304) (lf 6778806339) (lf 6778806339)) (node (lf 3375413) (lf 8191237156723686408214) (lf 3375413) (lf 3375413)))))) (node (node (node (node (node (lf 155653) (lf 3522869) (lf 8191264178321450680342) (lf 155653)) (node (lf 10625756967207516225564) (lf 1117015861950873696) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 15503777987) (lf 7822338321638029361206) (lf 15503777987) (lf 15503777987)) (node (lf 15504007363) (lf 7305604282303086018568) (lf 15504007363) (lf 15504007363))) (node (node (lf 13490069641) (lf 3440993) (lf 104465953980448) (lf 13490069641)) (node (lf 57727112241161) (lf 9150503880653881835548) (lf 57727112241161) (lf 57727112241161)) (node (lf 12249124497688531386436) (lf 8265060189303468556360) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 16040681643) (lf 738667307118788620) (lf 16040681643) (lf 16040681643))) (node (node (lf 5435957257) (lf 954848892238331932) (lf 882806693175001126) (lf 5435957257)) (node (lf 1466419) (lf 954873077803057192) (lf 1466419) (lf 1466419)) (node (lf 1008921229322191048) (lf 1103509461450686476) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 2007253) (lf 7453367388276404027404) (lf 2007253) (lf 2007253))) (node (node (lf 85231410240267290920763402) (lf 918834388870463542) (lf 114361558040656) (lf 85231410240267290920763402)) (node (lf 103916332482716) (lf 837769590141796404) (lf 103916332482716) (lf 103916332482716)) (node (lf 121510733439131) (lf 134705745166440) (lf 121510733439131) (lf 121510733439131)) (node (lf 3195149) (lf 12348751892) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1335429) (lf 3522881) (lf 7305649328194964455450) (lf 1335429)) (node (lf 3422871587) (lf 85768618180636) (lf 3422871587) (lf 3422871587)) (node (lf 44535120437257) (lf 981886979388473402) (lf 44535120437257) (lf 44535120437257)) (node (lf 61029808136231) (lf 855775197792616456) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 81000834017453136398098442) (lf 3482023) (lf 8560172043696106668064) (lf 81000834017453136398098442)) (node (lf 12550791339) (lf 94562295316520) (lf 12550791339) (lf 12550791339)) (node (lf 130306155323533) (lf 981896875664425036) (lf 130306155323533) (lf 130306155323533)) (node (lf 15906480301) (lf 7453160222693544607756) (lf 15906480301) (lf 15906480301))) (node (node (lf 5570224147) (lf 109960223064104) (lf 7674737338654227218470) (lf 5570224147)) (node (lf 11363716796102272647188) (lf 1117009263874179112) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 1794259) (lf 909809595953266710) (lf 1794259) (lf 1794259)) (node (lf 1693419988264583272) (lf 8781587004781436207116) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 8043618171440365453450) (lf 102263910039610) (lf 111063425810506) (lf 8043618171440365453450)) (node (lf 6644359235) (lf 109955995140148) (lf 6644359235) (lf 6644359235)) (node (lf 15101305037) (lf 936859781019861066) (lf 15101305037) (lf 15101305037)) (node (lf 3162391) (lf 108857557303316) (lf 3162391) (lf 3162391)))) (node (node (node (lf 2483101701) (lf 3375437) (lf 104465953931290) (lf 2483101701)) (node (lf 55528357437477) (lf 1008892084880834588) (lf 55528357437477) (lf 55528357437477)) (node (lf 128106595131529) (lf 8265123232001670463546) (lf 128106595131529) (lf 128106595131529)) (node (lf 9076870068535266394310) (lf 882809989696618504) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 253969) (lf 3416479) (lf 7305658340891777351716) (lf 253969)) (node (lf 846771849111306380) (lf 123151745187880) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 7449731147) (lf 9150593986731289870426) (lf 7449731147) (lf 7449731147)) (node (lf 7315726417) (lf 6051252709085342334988) (lf 7315726417) (lf 7315726417))) (node (node (lf 10182981059645553156114) (lf 819749693805658123) (lf 909831589742592042) (lf 10182981059645553156114)) (node (lf 105015642841255) (lf 981879282806980652) (lf 105015642841255) (lf 105015642841255)) (node (lf 134155184283844) (lf 1103473179177041956) (lf 134155184283844) (lf 134155184283844)) (node (lf 2007229) (lf 1071939182068416532) (lf 2007229) (lf 2007229))) (node (node (lf 121506840682637) (lf 119856096297024) (lf 8191291225207982391364) (lf 121506840682637)) (node (lf 55531042021443) (lf 981901273039798324) (lf 55531042021443) (lf 55531042021443)) (node (lf 15101321375) (lf 6272523563778688778248) (lf 15101321375) (lf 15101321375)) (node (lf 3178785) (lf 693636811892932630) (lf 3178785) (lf 3178785)))) (node (node (node (lf 73735) (lf 3277145) (lf 8191291202118238208026) (lf 73735)) (node (lf 88859811084653856798556166) (lf 837755299309240348) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 120410282221763) (lf 1035940071326974016) (lf 120410282221763) (lf 120410282221763)) (node (lf 7047258153) (lf 8560181037701221892104) (lf 7047258153) (lf 7047258153))) (node (node (lf 1433739) (lf 85771235426332) (lf 891817190830424100) (lf 1433739)) (node (lf 12819226791) (lf 918836583665713192) (lf 12819226791) (lf 12819226791)) (node (lf 53331750412365) (lf 1103496267042521096) (lf 53331750412365) (lf 53331750412365)) (node (lf 2007267) (lf 828755799320117260) (lf 2007267) (lf 2007267))) (node (node (lf 10805764233) (lf 112155286732811) (lf 12752191576) (lf 10805764233)) (node (lf 1414162721943142426) (lf 900814490185564204) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 66526426865737) (lf 1103492970520854566) (lf 66526426865737) (lf 66526426865737)) (node (lf 3260675) (lf 87966836064276) (lf 3260675) (lf 3260675))) (node (node (lf 12819112095) (lf 1008918473160097803) (lf 1044949469739286608) (lf 12819112095)) (node (lf 954875284611965122) (lf 7527109351664846848054) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 123710025113761) (lf 1071931485487005704) (lf 123710025113761) (lf 123710025113761)) (node (lf 3244331) (lf 7231889371298733047830) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 286727) (lf 3522871) (lf 8191291199919214952470) (lf 286727)) (node (lf 123705863954589) (lf 136348770959460) (lf 123705863954589) (lf 123705863954589)) (node (lf 44535120453701) (lf 954863183272247350) (lf 44535120453701) (lf 44535120453701)) (node (lf 57731139018789) (lf 8559982879317617229832) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 221195) (lf 3375461) (lf 999900283084193824) (lf 221195)) (node (lf 7046766601) (lf 9150539909450900865052) (lf 7046766601) (lf 7046766601)) (node (lf 114912724082885) (lf 954873078876897352) (lf 114912724082885) (lf 114912724082885)) (node (lf 130857723052202) (lf 104463000043532) (lf 130857723052202) (lf 130857723052202))) (node (node (lf 9731940489) (lf 1008892084880637959) (lf 101166210547750) (lf 9731940489)) (node (lf 3557187603) (lf 1035937872303685672) (lf 3557187603) (lf 3557187603)) (node (lf 1008921229322158224) (lf 134701180551188) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 8121147447) (lf 7453376395475658784780) (lf 8121147447) (lf 8121147447))) (node (node (lf 87421711769747) (lf 981884783385329718) (lf 122058139484248) (lf 87421711769747)) (node (lf 105015844192430) (lf 954863182198259764) (lf 105015844192430) (lf 105015844192430)) (node (lf 122610245001371) (lf 16443228248) (lf 122610245001371) (lf 122610245001371)) (node (lf 3326221) (lf 114361960628244) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1335431) (lf 3227973) (lf 6272640667264605274138) (lf 1335431)) (node (lf 12013838499) (lf 6715389547731715719196) (lf 12013838499) (lf 12013838499)) (node (lf 57730333810761) (lf 1116994970222854202) (lf 57730333810761) (lf 57730333810761)) (node (lf 128108608643271) (lf 7674593206973476683784) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 112710479126669) (lf 3252619) (lf 8191264183819008819232) (lf 112710479126669)) (node (lf 3020251173) (lf 981879282806915112) (lf 3020251173) (lf 3020251173)) (node (lf 8117504253868195217548) (lf 1117004865827799116) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 909359) (lf 6051225687487578062860) (lf 909359) (lf 909359))) (node (node (lf 12013756563) (lf 119852807553035) (lf 8191264187117543702566) (lf 12013756563)) (node (lf 65424633159703) (lf 1117012562409111592) (lf 65424633159703) (lf 65424633159703)) (node (lf 14698569875) (lf 765696606900404250) (lf 14698569875) (lf 14698569875)) (node (lf 136905775456441) (lf 8781650055176219508748) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 18143888236557) (lf 102261292744715) (lf 1071971073275052112) (lf 18143888236557)) (node (lf 14161584323) (lf 123151745286196) (lf 14161584323) (lf 14161584323)) (node (lf 14832738461) (lf 1103512764146368586) (lf 14832738461) (lf 14832738461)) (node (lf 3293463) (lf 999910174259494932) (lf 3293463) (lf 3293463)))) (node (node (node (lf 4630618117) (lf 3178833) (lf 882809990904578074) (lf 4630618117)) (node (lf 55528894275589) (lf 819740898383806492) (lf 55528894275589) (lf 55528894275589)) (node (lf 8560226109437932765320) (lf 8486511182484352008250) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 9076870068535266164902) (lf 104462732165128) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 253963) (lf 3539325) (lf 828755800930730020) (lf 253963)) (node (lf 8707709974640019669132) (lf 837769590141796392) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14027448523) (lf 1117015860944076896) (lf 14027448523) (lf 14027448523)) (node (lf 1657385143260479568) (lf 7453205258689818394636) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 10256632915856606773254) (lf 918828887084204043) (lf 7674755355251759988778) (lf 10256632915856606773254)) (node (lf 7010591510958326464662) (lf 1116987273641361452) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16577716423) (lf 1103490771363348516) (lf 16577716423) (lf 16577716423)) (node (lf 1153055660864929980) (lf 104463939616788) (lf 1153055660864929980) (lf 1153055660864929980))) (node (node (lf 8117414157133615939724) (lf 9060515904) (lf 1071964470836396100) (lf 8117414157133615939724)) (node (lf 55531042086981) (lf 1008926169741606964) (lf 55531042086981) (lf 55531042086981)) (node (lf 1843297) (lf 7674476113383164837896) (lf 1843297) (lf 1843297)) (node (lf 3326241) (lf 720658409657204758) (lf 3326241) (lf 3326241)))) (node (node (node (lf 1122439) (lf 3440987) (lf 1044919782925336602) (lf 1122439)) (node (lf 127005875298467) (lf 954848888547180572) (lf 127005875298467) (lf 127005875298467)) (node (lf 14698537163) (lf 116554944118848) (lf 14698537163) (lf 14698537163)) (node (lf 8121032745) (lf 8560199052099731406856) (lf 8121032745) (lf 8121032745))) (node (node (lf 1695879) (lf 85771235524636) (lf 8560172045895129923620) (lf 1695879)) (node (lf 3154485289) (lf 102261292744744) (lf 3154485289) (lf 3154485289)) (node (lf 53331750395977) (lf 134699569807372) (lf 53331750395977) (lf 53331750395977)) (node (lf 2023635) (lf 765688908372852748) (lf 2023635) (lf 2023635))) (node (node (lf 10738647176) (lf 123154362794036) (lf 891820490707484740) (lf 10738647176)) (node (lf 103916399648923) (lf 918828888695078956) (lf 103916399648923) (lf 103916399648923)) (node (lf 1549304248486494280) (lf 1103512761730449446) (lf 1549304248486494280) (lf 1549304248486494280)) (node (lf 3416479) (lf 90165859352596) (lf 3416479) (lf 3416479))) (node (node (lf 14966579355) (lf 981901273039798283) (lf 1044957166320730200) (lf 14966579355)) (node (lf 954875284410613892) (lf 837769592960401462) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1153045214564942032) (lf 6272568599774962565128) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3375405) (lf 909828289865531414) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 548875) (lf 3473723) (lf 6125039693076896153626) (lf 548875)) (node (lf 123705863938193) (lf 819740897712603164) (lf 123705863938193) (lf 123705863938193)) (node (lf 48933703852103) (lf 9150566945342316298294) (lf 48933703852103) (lf 48933703852103)) (node (lf 107598678058756990325784612) (lf 720650713075810312) (lf 107598678058756990325784612) (lf 107598678058756990325784612))) (node (node (lf 1269899) (lf 3408231) (lf 936853186835775520) (lf 1269899)) (node (lf 10994520702001000833034) (lf 1008892085149630492) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 121509793849541) (lf 1008916274405441608) (lf 121509793849541) (lf 121509793849541)) (node (lf 893029) (lf 936825693675880460) (lf 893029) (lf 893029))) (node (node (lf 14026940553) (lf 1116978478823964700) (lf 882809991709884454) (lf 14026940553)) (node (lf 12282388643) (lf 1008918473160097832) (lf 12282388643) (lf 12282388643)) (node (lf 5704933443) (lf 134703328296980) (lf 5704933443) (lf 5704933443)) (node (lf 16712130791) (lf 7674755338759085572108) (lf 16712130791) (lf 16712130791))) (node (node (lf 120407060603027) (lf 100064618643510) (lf 1071984267011932264) (lf 120407060603027)) (node (lf 860289795624386718) (lf 1035927976698888244) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 999920078253801626) (lf 134703328460868) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3260687) (lf 891820483057057812) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1597579) (lf 3227975) (lf 7674593216869081333786) (lf 1597579)) (node (lf 15235080355) (lf 8264916049926136627228) (lf 15235080355) (lf 15235080355)) (node (lf 114912455614661) (lf 9150485882748046737466) (lf 114912455614661) (lf 114912455614661)) (node (lf 135805324288199) (lf 7453250292487068925960) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 112711552835717) (lf 3449251) (lf 8191291205416773091360) (lf 112711552835717)) (node (lf 3020201997) (lf 1116987273641295912) (lf 3020201997) (lf 3020201997)) (node (lf 8707854109071898083468) (lf 9150566961834990714964) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16040911023) (lf 855768600991186956) (lf 16040911023) (lf 16040911023))) (node (node (lf 46731190509587) (lf 6711214091) (lf 8191291208715307974694) (lf 46731190509587)) (node (lf 11437512780695877238806) (lf 126450683117608) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 12544308436063486623812) (lf 1103472079396962336) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 1121531563521933496) (lf 747680004065902612) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 1279039888305635340) (lf 109960491499584) (lf 1044957172092174430) (lf 1279039888305635340)) (node (lf 15235342531) (lf 918844280247222324) (lf 15235342531) (lf 15235342531)) (node (lf 6510338127) (lf 134705073340504) (lf 6510338127) (lf 6510338127)) (node (lf 3244315) (lf 999913472794427412) (lf 3244315) (lf 3244315)))) (node (node (node (lf 9463472261) (lf 3375445) (lf 7674728324857902694426) (lf 9463472261)) (node (lf 11544076450) (lf 8043600157037493141532) (lf 11544076450) (lf 11544076450)) (node (lf 1663051) (lf 981894675969933376) (lf 1663051) (lf 1663051)) (node (lf 66527500755045) (lf 7674728314962298044424) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 647215) (lf 3441023) (lf 8560054952304818077732) (lf 647215)) (node (lf 385063) (lf 954863182198259752) (lf 385063) (lf 385063)) (node (lf 13893198023) (lf 675614718748180488) (lf 13893198023) (lf 13893198023)) (node (lf 974947) (lf 828752500785184780) (lf 974947) (lf 974947))) (node (node (lf 10256632915856606773254) (lf 1008900880973791243) (lf 8781559999676346351658) (lf 10256632915856606773254)) (node (lf 9076653868811560468630) (lf 900814488306450476) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 135254830104774) (lf 134701180977188) (lf 135254830104774) (lf 135254830104774)) (node (lf 25636487262) (lf 84668301131796) (lf 25636487262) (lf 25636487262))) (node (node (lf 2214846491) (lf 136348502523968) (lf 8560226107782356140102) (lf 2214846491)) (node (lf 97926681115943859833552900) (lf 123152013983796) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 53332287299617) (lf 765686706262409224) (lf 53332287299617) (lf 53332287299617)) (node (lf 3162407) (lf 7453223278585886048278) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1122313) (lf 3162463) (lf 7674584212968361459744) (lf 1122313)) (node (lf 1035927981061849222) (lf 1035913683047809052) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 44535388921925) (lf 119853479051328) (lf 44535388921925) (lf 44535388921925)) (node (lf 16644907238) (lf 8560226073697495678984) (lf 16644907238) (lf 16644907238))) (node (node (lf 7600842271574581133446) (lf 819740903416971292) (lf 936838888352776228) (lf 7600842271574581133446)) (node (lf 4362444841) (lf 112155286831144) (lf 4362444841) (lf 4362444841)) (node (lf 101553310987325458780586000) (lf 1103472078054785036) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1728691) (lf 909828289194442764) (lf 1728691) (lf 1728691))) (node (node (lf 12349341832) (lf 136347495333895) (lf 1044942878038360132) (lf 12349341832)) (node (lf 102816351084699) (lf 8486457131592242069548) (lf 102816351084699) (lf 102816351084699)) (node (lf 52232909905947) (lf 134703329247300) (lf 52232909905947) (lf 52232909905947)) (node (lf 3383707) (lf 936839987327189012) (lf 3383707) (lf 3383707))) (node (node (lf 8191210140627843104918) (lf 1117009264881107028) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12027628456416746422278) (lf 954863182198341686) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 1153045214430625952) (lf 675614716802023432) (lf 1153045214430625952) (lf 1153045214430625952)) (node (lf 3522861) (lf 936853186164686870) (lf 3522861) (lf 3522861))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375425) (lf 7453205266386399789082) (lf 77978150488493595035746308)) (node (lf 2617548835) (lf 918820090991149084) (lf 2617548835) (lf 2617548835)) (node (lf 48933166964745) (lf 9150620988537844842550) (lf 48933166964745) (lf 48933166964745)) (node (lf 61029942616135) (lf 7453223270889304653832) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 42334217805837) (lf 3375473) (lf 7453367399271520305184) (lf 42334217805837)) (node (lf 102815948431523) (lf 1116978477548732444) (lf 102815948431523) (lf 102815948431523)) (node (lf 121510062301381) (lf 9150620998433449492552) (lf 121510062301381) (lf 121510062301381)) (node (lf 7315693613) (lf 1071933684510261260) (lf 7315693613) (lf 7315693613))) (node (node (lf 1543675923) (lf 102258474024971) (lf 7453367402570055188518) (lf 1543675923)) (node (lf 837769598262853778) (lf 981901273039798312) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1745107) (lf 114357061681172) (lf 1745107) (lf 1745107)) (node (lf 16577781943) (lf 8781559983183671934988) (lf 16577781943) (lf 16577781943))) (node (node (lf 120409073868947) (lf 1116992772206690358) (lf 1071964476205285444) (lf 120409073868947)) (node (lf 5033730115) (lf 981886979388424244) (lf 5033730115) (lf 5033730115)) (node (lf 14832853205) (lf 1103496271203270726) (lf 14832853205) (lf 14832853205)) (node (lf 3195157) (lf 999906875724562452) (lf 3195157) (lf 3195157)))) (node (node (node (lf 7158066364012550996100) (lf 3162443) (lf 7453250302382673575962) (lf 7158066364012550996100)) (node (lf 1351717) (lf 837755296490618908) (lf 1351717) (lf 1351717)) (node (lf 114912455614601) (lf 8265096210403906191418) (lf 114912455614601) (lf 114912455614601)) (node (lf 135805726941383) (lf 936849886690279432) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 7527046280383705464964) (lf 3187075) (lf 1071944679627096096) (lf 7527046280383705464964)) (node (lf 95119232770189) (lf 109955995041832) (lf 95119232770189) (lf 95119232770189)) (node (lf 6376005711) (lf 1035944469373681748) (lf 6376005711) (lf 6376005711)) (node (lf 909421) (lf 693631314334793740) (lf 909421) (lf 909421))) (node (node (lf 46732801187861) (lf 136348502523944) (lf 909828291207708714) (lf 46732801187861)) (node (lf 105015777091751) (lf 94562295382060) (lf 105015777091751) (lf 105015777091751)) (node (lf 1098999269653364932) (lf 909815093511405600) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 2105565) (lf 909809593067159572) (lf 2105565) (lf 2105565))) (node (node (lf 103914654638235) (lf 116557292929088) (lf 8560181070686570725444) (lf 103914654638235)) (node (lf 42336097181763) (lf 1117002666804314164) (lf 42336097181763) (lf 42336097181763)) (node (lf 12913153249393756454942) (lf 630578715964833800) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3440925) (lf 127550328864788) (lf 3440925) (lf 3440925)))) (node (node (node (lf 13221601413) (lf 3539285) (lf 909811793030365210) (lf 13221601413)) (node (lf 11544076420) (lf 837755296893321244) (lf 11544076420) (lf 11544076420)) (node (lf 12175256455500821782538) (lf 954875276826345536) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 7047274537) (lf 8781532959386884407304) (lf 7047274537) (lf 7047274537))) (node (node (lf 1302673) (lf 9060024331) (lf 936849888569327652) (lf 1302673)) (node (lf 7449468967) (lf 1035927976698888232) (lf 7449468967) (lf 7449468967)) (node (lf 16040714439) (lf 134702926200840) (lf 16040714439) (lf 16040714439)) (node (lf 811059) (lf 828753600296828940) (lf 811059) (lf 811059))) (node (node (lf 1302679) (lf 100059182432267) (lf 1071950177185234986) (lf 1302679)) (node (lf 32439015923739) (lf 94564711399468) (lf 32439015923739) (lf 32439015923739)) (node (lf 135254830006422) (lf 134702523793446) (lf 135254830006422) (lf 135254830006422)) (node (lf 3187075) (lf 104464342319124) (lf 3187075) (lf 3187075))) (node (node (lf 6375596059) (lf 918844280247222283) (lf 8560226109981379395658) (lf 6375596059)) (node (lf 117111747322053) (lf 136347495727156) (lf 117111747322053) (lf 117111747322053)) (node (lf 1585320401054597152) (lf 909801896485748744) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3309863) (lf 7305658333195195957270) (lf 3309863) (lf 3309863)))) (node (node (node (lf 9740205152082650513412) (lf 3318163) (lf 7453232291282698944544) (lf 9740205152082650513412)) (node (lf 22542605918217) (lf 900805694092541980) (lf 22542605918217) (lf 22542605918217)) (node (lf 59928551710733) (lf 1035951066443415616) (lf 59928551710733) (lf 59928551710733)) (node (lf 16040960227) (lf 8560289124092278980616) (lf 16040960227) (lf 16040960227))) (node (node (lf 139277) (lf 85771235622940) (lf 7453250308979743342630) (lf 139277)) (node (lf 368657) (lf 6711410728) (lf 368657) (lf 368657)) (node (lf 123709085556937) (lf 909804098395127820) (lf 123709085556937) (lf 123709085556937)) (node (lf 958565) (lf 882809989965053964) (lf 958565) (lf 958565))) (node (node (lf 32437539397651) (lf 837769595577647158) (lf 1071965575314260038) (lf 32437539397651)) (node (lf 846779546229620890) (lf 1008900881242652716) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 1558297154224209946) (lf 114361558278224) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3260681) (lf 93464394285076) (lf 3260681) (lf 3260681))) (node (node (lf 53330676293661) (lf 119853479051275) (lf 53330676293661) (lf 53330676293661)) (node (lf 12027736546106338197510) (lf 1116992771199598646) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 6913024067) (lf 6125012661583527231496) (lf 6913024067) (lf 6913024067)) (node (lf 3391797) (lf 8560172038198548529174) (lf 3391797) (lf 3391797)))))) (node (node (node (node (node (lf 286725) (lf 3359031) (lf 8560199059796312801302) (lf 286725)) (node (lf 87046201075363972919820304) (lf 1117015860944044043) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 15503843527) (lf 918834386253217846) (lf 15503843527) (lf 15503843527)) (node (lf 15504007331) (lf 7453178234893030866952) (lf 15504007331) (lf 15504007331))) (node (node (lf 900799099506311300) (lf 3490145) (lf 909828290536620064) (lf 900799099506311300)) (node (lf 2751766537) (lf 8043735265026314502172) (lf 2751766537) (lf 2751766537)) (node (lf 12249124497688531386380) (lf 918844281857867848) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 15235375275) (lf 747674506507747340) (lf 15235375275) (lf 15235375275))) (node (node (lf 270353) (lf 981870486713761799) (lf 891813892429758502) (lf 270353)) (node (lf 3691421747) (lf 981894675969933352) (lf 3691421747) (lf 3691421747)) (node (lf 8265082710607389065360) (lf 1103512759985618956) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 2023543) (lf 7674728317161321299980) (lf 2023543) (lf 2023543))) (node (node (lf 85232590831888008332066826) (lf 954863185621057590) (lf 999913478834339920) (lf 85232590831888008332066826)) (node (lf 105015911309487) (lf 100059853537332) (lf 105015911309487) (lf 105015911309487)) (node (lf 121510733373595) (lf 134706147819630) (lf 121510733373595) (lf 121510733373595)) (node (lf 3244301) (lf 127555697704980) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1597573) (lf 3547567) (lf 7453223280784909303834) (lf 1597573)) (node (lf 3422904355) (lf 1035913683047612444) (lf 3422904355) (lf 3422904355)) (node (lf 57730333745221) (lf 1008908577555349562) (lf 57730333745221) (lf 57730333745221)) (node (lf 108203214782563847118798918) (lf 7231871349203642138632) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 81000834017453136196747268) (lf 3359091) (lf 7453376406470775062560) (lf 81000834017453136196747268)) (node (lf 12550758563) (lf 900814488306286632) (lf 12550758563) (lf 12550758563)) (node (lf 121509793800333) (lf 1008918473428697164) (lf 121509793800333) (lf 121509793800333)) (node (lf 1957999) (lf 7674521151578461880332) (lf 1957999) (lf 1957999))) (node (node (lf 5570256915) (lf 109955994943499) (lf 891803991590617126) (lf 5570256915)) (node (lf 1387172460461588500) (lf 1008926169741606952) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 1728707) (lf 134700241453078) (lf 1728707) (lf 1728707)) (node (lf 1693419988264583256) (lf 1044912086343942156) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 8043618172539877081226) (lf 918836583665713163) (lf 114361960693840) (lf 8043618172539877081226)) (node (lf 6644392003) (lf 112155286831156) (lf 6644392003) (lf 6644392003)) (node (lf 15101304989) (lf 1103496271471706186) (lf 15101304989) (lf 15101304989)) (node (lf 3211543) (lf 999907975236206612) (lf 3211543) (lf 3211543)))) (node (node (node (lf 4630585349) (lf 3391821) (lf 909828290133966874) (lf 4630585349)) (node (lf 29139809902597) (lf 85768618278940) (lf 29139809902597) (lf 29139809902597)) (node (lf 128107132035209) (lf 981886980059775034) (lf 128107132035209) (lf 128107132035209)) (node (lf 9076870068535266394278) (lf 891817188951375880) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 385041) (lf 3441021) (lf 7453232293481722200100) (lf 385041)) (node (lf 1062952877763674276) (lf 6711312424) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 6375989319) (lf 1035947767908565082) (lf 6375989319) (lf 6375989319)) (node (lf 893033) (lf 6125039685380314759180) (lf 893033) (lf 893033))) (node (node (lf 10182981059645083369476) (lf 837764092583575563) (lf 999903582290165802) (lf 10182981059645083369476)) (node (lf 105015642841239) (lf 1008900880973856812) (lf 105015642841239) (lf 105015642841239)) (node (lf 14967005383) (lf 1103475378200330276) (lf 14967005383) (lf 14967005383)) (node (lf 1941725) (lf 738675003700232212) (lf 1941725) (lf 1941725))) (node (node (lf 846764701413228684) (lf 123151745286155) (lf 8560226106682844512324) (lf 846764701413228684)) (node (lf 46734412161093) (lf 1008922871206674484) (lf 46734412161093) (lf 46734412161093)) (node (lf 14967070927) (lf 7231754255613330292744) (lf 14967070927) (lf 14967070927)) (node (lf 3211553) (lf 8781343815899115896854) (lf 3211553) (lf 3211553)))) (node (node (node (lf 188423) (lf 3342681) (lf 8560226083593100328986) (lf 188423)) (node (lf 88859811120685952419553286) (lf 9150422815860589019164) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 13758980291) (lf 1117004865827602496) (lf 13758980291) (lf 13758980291)) (node (lf 66527500738601) (lf 7674755336560062316552) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 1695883) (lf 774704900767711243) (lf 909831589339938852) (lf 1695883)) (node (lf 16040452263) (lf 954865381221548072) (lf 16040452263) (lf 16040452263)) (node (lf 53331750412361) (lf 134699301928968) (lf 53331750412361) (lf 53331750412361)) (node (lf 2007251) (lf 855777397084340236) (lf 2007251) (lf 2007251))) (node (node (lf 12416458903) (lf 116553870114827) (lf 122058542874718) (lf 12416458903)) (node (lf 105016045559987) (lf 9150485875051465343020) (lf 105016045559987) (lf 105016045559987)) (node (lf 66526963769417) (lf 1103496269055787046) (lf 66526963769417) (lf 66526963769417)) (node (lf 3293443) (lf 104464610787348) (lf 3293443) (lf 3293443))) (node (node (lf 14966595743) (lf 112156897542155) (lf 1071971067906162768) (lf 14966595743)) (node (lf 7822338331541218279556) (lf 7822257256844736544822) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 141302345490593) (lf 5682272789415183171592) (lf 141302345490593) (lf 141302345490593)) (node (lf 3260715) (lf 7453250300183650320406) (lf 3260715) (lf 3260715))))) (node (node (node (node (lf 548871) (lf 3359035) (lf 1044917583902081046) (lf 548871)) (node (lf 15100813471) (lf 1117019160485757030) (lf 15100813471) (lf 15100813471)) (node (lf 48933166964805) (lf 9150539923744552026166) (lf 48933166964805) (lf 48933166964805)) (node (lf 59930162274341) (lf 8781343808202534502408) (lf 59930162274341) (lf 59930162274341))) (node (node (lf 352267) (lf 3391845) (lf 1044936279357980704) (lf 352267)) (node (lf 1400875) (lf 8265123215508996046876) (lf 1400875) (lf 1400875)) (node (lf 121510062301387) (lf 9150539933640156676168) (lf 121510062301387) (lf 121510062301387)) (node (lf 129757540335786) (lf 882782497342128140) (lf 129757540335786) (lf 129757540335786))) (node (node (lf 10805715085) (lf 1008892084880637963) (lf 999900283486847014) (lf 10805715085)) (node (lf 3959873587) (lf 1117002666804314152) (lf 3959873587) (lf 3959873587)) (node (lf 1008921229187940496) (lf 134701314785300) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 974951) (lf 7674737324360576057356) (lf 974951) (lf 974951))) (node (node (lf 102815008792731) (lf 981884783653765174) (lf 127555697705048) (lf 102815008792731)) (node (lf 105015844192414) (lf 981884780365135924) (lf 105015844192414) (lf 105015844192414)) (node (lf 120410684874907) (lf 134705745215592) (lf 120410684874907) (lf 120410684874907)) (node (lf 3162383) (lf 12751405076) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1597575) (lf 3342661) (lf 828753601236353050) (lf 1597575)) (node (lf 15235063971) (lf 774704902110019612) (lf 15235063971) (lf 15235063971)) (node (lf 48933703852041) (lf 7527172404258653405242) (lf 48933703852041) (lf 48933703852041)) (node (lf 135805726957799) (lf 747672310840082440) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 112711552868493) (lf 3375481) (lf 8560199065293870940192) (lf 112711552868493)) (node (lf 3020251149) (lf 1008900880973791272) (lf 3020251149) (lf 3020251149)) (node (lf 8707800064226900869260) (lf 8265123246295321624660) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7449927759) (lf 6125012663782550487052) (lf 7449927759) (lf 7449927759))) (node (node (lf 14161240211) (lf 123154362794024) (lf 8560199068592405823526) (lf 14161240211)) (node (lf 1396180759362289702) (lf 123152013983784) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 1744981) (lf 134702523695130) (lf 1744981) (lf 1744981)) (node (lf 141303956185273) (lf 693636807732150292) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 15944730714125) (lf 102263910334522) (lf 122058542137432) (lf 15944730714125)) (node (lf 15235326147) (lf 6711410740) (lf 15235326147) (lf 15235326147)) (node (lf 1826911) (lf 134704133767248) (lf 1826911) (lf 1826911)) (node (lf 3326231) (lf 1044946171204288532) (lf 3326231) (lf 3326231)))) (node (node (node (lf 2483200005) (lf 3211601) (lf 909831588668850202) (lf 2483200005)) (node (lf 88253503491431971867082756) (lf 7379517370382741323804) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1044945627757707400) (lf 9150593969139103825978) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 9076870067985174806694) (lf 1044939576282251272) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 385035) (lf 3359103) (lf 855777398694952996) (lf 385035)) (node (lf 1062952877763625100) (lf 100059853537320) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 14027448519) (lf 1117019159478976612) (lf 14027448519) (lf 14027448519)) (node (lf 974965) (lf 7674566187574735667212) (lf 974965) (lf 974965))) (node (node (lf 1252017190627065862) (lf 954857688062918700) (lf 909820589123387434) (lf 1252017190627065862)) (node (lf 9076653869361651925142) (lf 819749694476828716) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14966907031) (lf 909817292534661156) (lf 14966907031) (lf 14966907031)) (node (lf 210014640652382) (lf 891797393312530452) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 990895282651873420) (lf 6711410699) (lf 8560289157077627813956) (lf 990895282651873420)) (node (lf 97926090784102505085681668) (lf 119853479051316) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 53332690018385) (lf 675614712372822024) (lf 53332690018385) (lf 53332690018385)) (node (lf 3178789) (lf 8191075027137100775446) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1237127) (lf 3473755) (lf 1071941381092212762) (lf 1237127)) (node (lf 127005875364007) (lf 981870486714056732) (lf 127005875364007) (lf 127005875364007)) (node (lf 14698504387) (lf 1035944469373550656) (lf 14698504387) (lf 14698504387)) (node (lf 7047028777) (lf 8781559980984648679432) (lf 7047028777) (lf 7047028777))) (node (node (lf 1433759) (lf 819740897712504839) (lf 7674737337554715590692) (lf 1433759)) (node (lf 4362461229) (lf 1035930175722176552) (lf 4362461229) (lf 4362461229)) (node (lf 5436448841) (lf 693631316280950796) (lf 5436448841) (lf 5436448841)) (node (lf 2023603) (lf 8191120057635816423436) (lf 2023603) (lf 2023603))) (node (node (lf 12349341846) (lf 123151745187851) (lf 909834889216999492) (lf 12349341846)) (node (lf 105015911276715) (lf 9150503889449974857772) (lf 105015911276715) (lf 105015911276715)) (node (lf 1549304248956297288) (lf 909820591069544490) (lf 1549304248956297288) (lf 1549304248956297288)) (node (lf 3449251) (lf 1044925280483049492) (lf 3449251) (lf 3449251))) (node (node (lf 12819095703) (lf 1008922873824018516) (lf 1071984262045827160) (lf 12819095703)) (node (lf 954875284611965060) (lf 8486340043499488362550) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 1013431976714698912) (lf 7305586267904576503816) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3391789) (lf 1044936278686892054) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 286739) (lf 3506491) (lf 6272613645666841002010) (lf 286739)) (node (lf 15100813457) (lf 837755296490520604) (lf 15100813457) (lf 15100813457)) (node (lf 57729796874311) (lf 1008906378800791606) (lf 57729796874311) (lf 57729796874311)) (node (lf 107598678076771388835266596) (lf 6125057697579801018376) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 1400971) (lf 3424615) (lf 104464342777888) (lf 1400971)) (node (lf 10994520702000933650442) (lf 8486511165991677591580) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 112713566560397) (lf 9150593976835685220424) (lf 112713566560397) (lf 112713566560397)) (node (lf 893005) (lf 76971719688204) (lf 893005) (lf 893005))) (node (node (lf 14027071633) (lf 94560953106443) (lf 909831589474156582) (lf 14027071633)) (node (lf 12282388627) (lf 112156897542184) (lf 12282388627) (lf 12282388627)) (node (lf 5704933395) (lf 134703462531092) (lf 5704933395) (lf 5704933395)) (node (lf 2040055) (lf 909804096448970764) (lf 2040055) (lf 2040055))) (node (node (lf 120409073885339) (lf 100062269456395) (lf 891820491110137924) (lf 120409073885339)) (node (lf 21475368992) (lf 1116992771199516724) (lf 21475368992) (lf 21475368992)) (node (lf 990912328639266970) (lf 1103509465208782916) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3293455) (lf 909834881834975252) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1335443) (lf 3260743) (lf 747682206444732442) (lf 1335443)) (node (lf 12013887651) (lf 774704904525938716) (lf 12013887651) (lf 12013887651)) (node (lf 128106595147973) (lf 918836585276473402) (lf 128106595147973) (lf 128106595147973)) (node (lf 128108608413863) (lf 882806691161735176) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 112711552966797) (lf 3473785) (lf 8560226086891635212320) (lf 112711552966797)) (node (lf 7315234829) (lf 100059182432296) (lf 7315234829) (lf 7315234829)) (node (lf 1695823) (lf 1008922871475208276) (lf 1695823) (lf 1695823)) (node (lf 131407076245678) (lf 7305604284502109274124) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 46732801122323) (lf 9328951336) (lf 1044926379995103270) (lf 46732801122323)) (node (lf 105015777091763) (lf 136347495727144) (lf 105015777091763) (lf 105015777091763)) (node (lf 12544308436063486623764) (lf 101165808132128) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 25502318700) (lf 765694402843820052) (lf 25502318700) (lf 25502318700))) (node (node (lf 1279038238836817932) (lf 112155286831115) (lf 1071984267414585448) (lf 1279038238836817932)) (node (lf 14161633475) (lf 954873077803057204) (lf 14161633475) (lf 14161633475)) (node (lf 6510338079) (lf 134705744511064) (lf 6510338079) (lf 6510338079)) (node (lf 3277083) (lf 1044949469739221012) (lf 3277083) (lf 3277083)))) (node (node (node (lf 11074084997) (lf 3391829) (lf 8560172040397571784730) (lf 11074084997)) (node (lf 94569074278532) (lf 8264961085922410414108) (lf 94569074278532) (lf 94569074278532)) (node (lf 50033081294923) (lf 1008916274136809536) (lf 50033081294923) (lf 50033081294923)) (node (lf 57731273498665) (lf 882780299661443080) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 81605370723245044590002182) (lf 3473791) (lf 104465954013220) (lf 81605370723245044590002182)) (node (lf 909359) (lf 981884780365135912) (lf 909359) (lf 909359)) (node (lf 14966972619) (lf 1103472077786349576) (lf 14966972619) (lf 14966972619)) (node (lf 974931) (lf 855774098549407756) (lf 974931) (lf 974931))) (node (node (lf 12282159251) (lf 94564711235595) (lf 936842186887659562) (lf 12282159251)) (node (lf 16711622839) (lf 954857684640202796) (lf 16711622839) (lf 16711622839)) (node (lf 122059885166742) (lf 1103509463061299236) (lf 122059885166742) (lf 122059885166742)) (node (lf 17249018081) (lf 1044919782924828692) (lf 17249018081) (lf 17249018081))) (node (node (lf 2214846487) (lf 136347495432203) (lf 999907975236354118) (lf 2214846487)) (node (lf 97926681115943860034904068) (lf 1035951066443415604) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 1585320401457315920) (lf 104462731608072) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3211559) (lf 8560027923010472411158) (lf 3211559) (lf 3211559)))) (node (node (node (lf 9740061023700435124228) (lf 3211615) (lf 8191093047033168429088) (lf 9740061023700435124228)) (node (lf 1035927981531652230) (lf 1116978477548437532) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 59928820162635) (lf 1035947767908483136) (lf 59928820162635) (lf 59928820162635)) (node (lf 15638249672) (lf 8781587002582412951560) (lf 15638249672) (lf 15638249672))) (node (node (lf 1187857) (lf 837755296490422283) (lf 8191291207615796346916) (lf 1187857)) (node (lf 368681) (lf 116553870213160) (lf 368681) (lf 368681)) (node (lf 114912858317001) (lf 1103473177566429196) (lf 114912858317001) (lf 114912858317001)) (node (lf 1108019663920054450) (lf 936849886958714892) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 1269787) (lf 136348770959412) (lf 909835988728627270) (lf 1269787)) (node (lf 855787295844221098) (lf 9150539918246993887276) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 52232909840411) (lf 134703463465030) (lf 52232909840411) (lf 52232909840411)) (node (lf 3178761) (lf 104465013489684) (lf 3178761) (lf 3178761))) (node (node (lf 1318945) (lf 1117009265149542484) (lf 1318945) (lf 1318945)) (node (lf 98531217785703672605851654) (lf 981884780365217846) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1859683) (lf 8781325793804024987656) (lf 1859683) (lf 1859683)) (node (lf 3178801) (lf 104463671689238) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 1106053) (lf 3408193) (lf 7674566195271317061658) (lf 1106053)) (node (lf 2885984291) (lf 954848888546983964) (lf 2885984291) (lf 2885984291)) (node (lf 57729259986953) (lf 900822184887844922) (lf 57729259986953) (lf 57729259986953)) (node (lf 61029942616103) (lf 738665111585325064) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 80999653353768227677749252) (lf 3408241) (lf 7674728328156437577760) (lf 80999653353768227677749252)) (node (lf 11611234467) (lf 9150620974244193681436) (lf 11611234467) (lf 11611234467)) (node (lf 130306155323589) (lf 954875277900152908) (lf 130306155323589) (lf 130306155323589)) (node (lf 7315497005) (lf 6124994649384040972300) (lf 7315497005) (lf 7315497005))) (node (node (lf 1812111379) (lf 102263909990440) (lf 7674728331454972461094) (lf 1812111379)) (node (lf 29140480991253) (lf 1008922871206674472) (lf 29140480991253) (lf 29140480991253)) (node (lf 14698586323) (lf 134704133701652) (lf 14698586323) (lf 14698586323)) (node (lf 2023607) (lf 936825694213242892) (lf 2023607) (lf 2023607))) (node (node (lf 6862900449933387776138) (lf 1116992772475125814) (lf 936857586895552582) (lf 6862900449933387776138)) (node (lf 5570601027) (lf 1008908577555300404) (lf 5570601027) (lf 5570601027)) (node (lf 14832853197) (lf 134703462678598) (lf 14832853197) (lf 14832853197)) (node (lf 3227925) (lf 1044942872669356052) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1089541) (lf 3195211) (lf 7674611231267590848538) (lf 1089541)) (node (lf 29139809902627) (lf 85766202359836) (lf 29139809902627) (lf 29139809902627)) (node (lf 128106595147913) (lf 954865382295502906) (lf 128106595147913) (lf 128106595147913)) (node (lf 135805726941351) (lf 101164197281800) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 7527046286980976582794) (lf 3219847) (lf 8560289137286418513952) (lf 7527046286980976582794)) (node (lf 103915460059277) (lf 112155286732840) (lf 103915460059277) (lf 103915460059277)) (node (lf 7449747535) (lf 1117009263874310228) (lf 7449747535) (lf 7449747535)) (node (lf 7449944145) (lf 8191048000041778364428) (lf 7449944145) (lf 7449944145))) (node (node (lf 46732801122309) (lf 136347495235595) (lf 936849888971980842) (lf 46732801122309)) (node (lf 105015777091735) (lf 900814488306352172) (lf 105015777091735) (lf 105015777091735)) (node (lf 134155184283858) (lf 1103492970118201376) (lf 134155184283858) (lf 134155184283858)) (node (lf 2105533) (lf 936831191234035732) (lf 2105533) (lf 2105533))) (node (node (lf 103914386186381) (lf 116553870213131) (lf 7674755369545411149892) (lf 103914386186381)) (node (lf 46734143692867) (lf 1008918473160097844) (lf 46734143692867) (lf 46734143692867)) (node (lf 15101321435) (lf 5534653800828964536328) (lf 15101321435) (lf 15101321435)) (node (lf 3473693) (lf 130849266401300) (lf 3473693) (lf 3473693)))) (node (node (node (lf 13221798021) (lf 3178841) (lf 8560199061995336056858) (lf 13221798021)) (node (lf 1368103) (lf 7822257242551085383708) (lf 1368103) (lf 1368103)) (node (lf 12175256455500754599946) (lf 981896874993221696) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 66527500754985) (lf 7453376393276635529224) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 1433745) (lf 9328656391) (lf 101166076330020) (lf 1433745)) (node (lf 11745452199) (lf 1116992771199516712) (lf 11745452199) (lf 11745452199)) (node (lf 16040845519) (lf 1103489669972656136) (lf 16040845519) (lf 16040845519)) (node (lf 679987) (lf 7305658327697637818380) (lf 679987) (lf 679987))) (node (node (lf 1499287) (lf 102263909990452) (lf 107764891713604) (lf 1499287)) (node (lf 172627285393450) (lf 1035922479140831276) (lf 172627285393450) (lf 172627285393450)) (node (lf 1108007568218308758) (lf 134702926446630) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 3195139) (lf 891800691847462932) (lf 3195139) (lf 3195139))) (node (node (lf 6375596055) (lf 1008916274136809479) (lf 999910174259609674) (lf 6375596055)) (node (lf 112713432342661) (lf 1117019159478976564) (lf 112713432342661) (lf 112713432342661)) (node (lf 123710025212113) (lf 936823494652624904) (lf 123710025212113) (lf 123710025212113)) (node (lf 3326247) (lf 7453232285785140805654) (lf 3326247) (lf 3326247)))) (node (node (node (lf 9740205152083120300038) (lf 3342687) (lf 7674593220167616217120) (lf 9740205152083120300038)) (node (lf 57727112241189) (lf 9150485866255372320796) (lf 57727112241189) (lf 57727112241189)) (node (lf 44535388872717) (lf 1117015860944044096) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906463915) (lf 675616911396077580) (lf 15906463915) (lf 15906463915))) (node (node (lf 5435957261) (lf 918820090991050763) (lf 7674611237864660615206) (lf 5435957261)) (node (lf 532521) (lf 126450682822696) (lf 532521) (lf 532521)) (node (lf 114912724066449) (lf 1103492968776024076) (lf 114912724066449) (lf 114912724066449)) (node (lf 958549) (lf 909831587729326092) (lf 958549) (lf 958549))) (node (node (lf 50029725442067) (lf 100059853537291) (lf 936859785516154954) (lf 50029725442067)) (node (lf 12685107373) (lf 9150593961442522431532) (lf 12685107373) (lf 12685107373)) (node (lf 1558295504352788506) (lf 134704134553680) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3293449) (lf 12752191508) (lf 3293449) (lf 3293449))) (node (node (lf 53330676293649) (lf 1117012563684425818) (lf 53330676293649) (lf 53330676293649)) (node (lf 13490512067) (lf 7822320307239519846454) (lf 13490512067) (lf 13490512067)) (node (lf 6913024035) (lf 6272586614173472079880) (lf 6913024035) (lf 6913024035)) (node (lf 3424565) (lf 7674737329858134196246) (lf 3424565) (lf 3424565)))))))
set_option maxRecDepth 524288 in
private def p40601 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x97612e82649153231445486e0a6e7019413e804500ed4b7696e8776a5f7040414082d50fb94b2e0328047085601e23eec06525f621f43ee8263002e001c96552fb80ca1dfc3d692faa6e301940a9536f8f521ed29b6c39b09764b5e00e80d725ae1d7a3f4c87d0fd14dae079850c905b22b4416536984560b2a41dc81b10754bc697880d6a6cf016c9b2c2bd26c708ac12947918f22035a9b0c22925d14d7e03280f9013e01e49aed31f0f0d0a460478290a68b1bec9a2535b8db21d4a9acc8d31023231440853578f521f229aac89b0fcd4d4e1728390a6a3214c40d878ca69f1fa443e878aa69b22cc410534b8e4a4d2639b88b1118a230a9a3c50f0bb14d163848724a6870a4c966d2cd0fc94d06469886b918a21aa99fc43b0a114a5e386872505060cba407d297101d22ce45a88b28f2f1e5c06b4857918a215a99ec70106120c8a99dc30906c11fde3f087f706054ce61848320a66f07ac1ca53358caa482a999c30f06c11e763ce88bf0ef14cc637d830906c2203c46888af0e494cbe26980f4a65b137c2e54835821a20d2995c22904a54c66380830926314ca614987e381ae4b5c3f15327917a1f82992c2230c4a09a2991c8ad0fb14c863e4931f915a1dea989c06905024c4a98ec067029d05560338154a637042c06b531986424a241b0531791a2203a98ac70106424a8c3925313808601da3c2c8bf0f09483e3708737241e229a988d2030ea54c3e37d88cfa4064a923bac775119e1d4a986d1fd11194b0637092c111194c2e047806904464bfc14993098fae4c1e45f87e2a60b01a497f52f18f1e22f43c148358126015405c476980aa073a3aec7d50fba1d743b4877710724bc23c9c79301ad1d8e06b878f0f261d743b18777106a4bc6978807aa60722b441a53018fba21f441c52ff8446099297ec3a307f94bee03b800502994be602b9232a5ef026497ac4cd01e94bce97980d68f5322b43d452f38f5222b43c9415581ae1e4c3b187a902a91fe63b487f8a5e300241fb52ef84524a6a976c8bd0f494b4603392d0a5d701dc95dc0d725761dda974c2e500e20cf413852e791361eda972c1690ab54b8e194838ca58f4b1c3ea52e183b6053296fc2e506a14b763ae87a5029d4b6e45e87d48f6722fc3d94831917a20c296cc0d70f261d8c41a83f4a5af22fc3c852d58eba4b4e3e28202834702540d152d182464b3e06b8793259b1d8c3d4814e8f571eac44d87daa597053403b92c98f4a4b1e45e8776a58b1f1c961c8bf0f394b0646888a6a57f1da43ee425d8fba035c3b4879684ab0954012825c834f02540d352bd8446098a0d3c129034d4aee45e878ea573037495bc0df0729228e03882e5045209c23b8c7711145488602c9220a56b1d44901c8cf0eea23064608736901b02540d3438f8e12480a1c6c38f01de0e3229ec0f107210f7638283dd0b5214f23b9c77310194a26944880ea5671c1439952b1846608d437b52af8e0619cc39852ad82be0d42955c0ad09694aa60c081b2a54f22bc3ba88cf254b1c243a9527da4fa203a951c8b10ffb23143fe52a1822e0862947c7370bb64a3c461529f8dae1d4a94ed24700794a6e02d82568edb21ac3b688d325331c443a952978eea20741cb5295872e0cc4949c81d100f2344403529190ae4a3e4628882a51b07f41cb47ff8e0a14742d5853e8edf1ffc1cb876f10414a2e467928991a21fea943c32324931cdc92487fea4d70e5c40f876d118649aa393c6fb0e4d4a16130832e915722ac3704859916a2162434c86911a21ee2941c12d0ded4a064388889102d49fe4688868a4fb2344457527b8ede202c19852798f7a49de45a87fea4eb0b8415452738d42167c23484aaa4e31d3c36688cf11a22272937c5d70a1f22cc45a88848a0b1414070850ea4db1c44197526b8d2e1cda934c22d04560df22f5c3b10bd5499e9338e71082e398a933d25d1cea106c73052658eae19ea3fbc8bd0fed498e1bf837ca4c3037407085caa4bf1c5c39a525d885a1054732525b80e61c6c20440018012001400084bb082a0fd40a79259906e495e44d87aaa4ab102431ac62d0c6a1bda929c1e70b95494607380ed0079493e34a924d8dfa1864925c7371122492645a88c6a48f08b411786f68aaf1c6c2ab807309aa1022922c7170e61490e26f80f4a4831694258523f8dd61bc42ac523d8e2a1cd291dc5b30bb521d645e8874a473169425a523781b603a410c523596c20dfc616523380da111c04352318d4a1d32917c5e5245b1344286522b81de0862914c67b0cee1c5437b522780da111404345eb81321354238455d8aba1bb42ab45e38bd617a43a645df8bc6177c3a652258ab2155c38d9222a43702641d5921aa447133c03984350752102290cc4cf2431488603681150886021a90fc1e70bca13442e5521d80da133c21e8408a43712342668470a43310f428652178b5a0e0c3a652158b5a1d32909c57924231cdc434920f91a22302906c2310551482e37d87250c264826458888f918a223a3f8c7370fe2229446452078c8247ca281c4fb0a0603d2902c6fb0e12192c32786510d4e480e39292018ea247fe45791fd91a2233a8fdc12f034147e637886ed0c9619141738270a3ef1bec38687268a431484291803ca3eb0c3c1af51f384620b7c13c44858d2e1212391c6fb0e4547c627784f31951) (q (ReplayFast.packedGroup 6 0x4b3a9d1c2d3055a087c896d2cd05251fde3fb81f3225a12f49d152ff811e0ab410f87d4a23b447477082af01fa4bfc71580412212059c7ef8f7303b6048c0d7809f27331e1c9c2c7a926394dfe194833f25663f7a9bec7e50fa609449bbc69526731cdc897c825072d44763f0912f26723dcc8849377218e016c1948d65067e0d0419b816b1fbe38ac08180432566495c3be8079081644ac214842f223a44a49ba84a107d14dde143910902d638aa99cd12f0fc24ce48845375875e0eb437b42c380b60b0c25480bca6bf077441e533986520cfc7ef8f7302d638ac0818043264b01dc96492b2a25f043c3f08d6525fe38ac9928287051a431c884912f26be070c0e2933900b60b0c35080bca6bf016c08781e5017202ec10c82c30582169499cc74d0e5e0d62992d32522114cc61748392a64b4bfc71581031ee6059c7ef8043023e076c03b93138eee4c2e976931ca603201c3fd52ff82d6442297ec7d30fc94bee901874ea5f3221c2eb52f182d23f9a970c43f271d499e42588c2a4bf144c1e38534a4bb06a405c41c98a1a072428452558e3e0d521a9d2bd0fb6495c959434d869a1bbc1a95245a6020fda3eac2d30fa9234604592f084bb01a412e48cd8e1a4cc2465c07324a91d8e04887628ebb01ac3ae45578aae1562464c10526fd231e0359324918b130c97e48bf81164d7a45ec70324bd22d63289266915b075c9cc414f83ae053a455c1d725f5229e045937c914b0b64985489b885e497203dc06500f501de032807680fb019403e407980ca01e203fc06500fd185637e86148c2f1bf430b4185811a0612131c06904c5028e04580a2814f022c0534293811e0a4a0c3c08d030d062e046818a87f301ac1fc43f780d60fda04fc08b013d116e048845a87eb01ac1fa43fd80d60ff21fdc06b07f509a6034826884cb01a4132426780d2099a0a8c06702a1054e0338152829b019c0a644598122116222ec09108b9028604580a0814b022c052448589e21212192c70106490c8e3808322864f1c04193453b8dfe14ea29cc6ff0a7114de37f853686431c041904297811e0a5a22fc09108bd1c9637d87248e531bec39445358dfe14d214ac08f0529062604681888c331bf430c46118dfa1842309c6fd0c2522663819244912f22d44554893916a225a405c8b51015224645a8890911323144534847918a211a3f7c8c50fdd1eee46287ba8ec322b43b04863915a218a3e9c8ad0fa51e7e456879e907b22f49ba475b917a1d6a413c8bd1079209641388249033209c40c4805904e20123fac8270fe91f0e41387c2910f22244434871911221c242dc88910b5212e444884a8f8322243e0487f914a2262424c8a5109121f645288928dc32344370481b903621fa433c81b10cd214e40d8852905f206c417460190fa1802432c89b10c91f2e44d87ca8ebf22fc3af482b917e20aa3e8c8bf0fa11cde46687369187232c39b48a791861cda445c8c90e6d1dae46387368dc3229c37046019116180200ec76b00391d9e3b3801c8ecb1d9400e47618ec200723afc75f00391d6e3ad801ca57b01a49c252b38246019c970527583aa4eba91ec701267148be38a92aea4331c5c959520d812e49d2903c703247947ee02f9226a3e7045490c5145822e48ba238c09908e1030604980c0817b024c05e513180e2481a138c07104e109e6038827884eb01c413a427380e209ca13bc07104ed0aa604b82a8a247025c90647318e061cc229fc7050a7d102603984088177024c05d40b9812602e205fc093017d151638285448a831c142a045438e0a150a043c06d010d1cd638187348e671c0c3995117812a47ea0d0c0950341067e04a819e834b02540d24ff3822a4be2724c07123e5362e174932e8fef01b425b80f505d244c425f84c922451f867f9911725fe424c82791451b164ddc72487b11f151f563fb82928f630a0408381d50446023416a8069023e06ac02193130eee22f43ad87b10faa1f8400e92bd275d4dde0b49160a5ff059c8b052bd830e4bfc95e82930bfa14641ae871326ed1dee3f288ad0ef64ea29d9cddd035e372a9d8c08f1dc23dcc157811f035e0a543db8184a75f023408f81ab03094eb6304803ca7573e049d4c1032625072625285e2838f07243a581c68fb301a43ec87e4a74f4e9c0d681ab1d254e9e76681af1ec14d0e35084aa9fe7445c8a28ff3209e048c0ed808d26860aac156825521cd4d0e11182d500d24d0a9d2c0df0d6d4e8e2639123a25210f489152cd80ce4b323d2c12303b61ddc45e87a5029d4e8609192dd83b6040c03492dd26254e7e2e593558a4a165a3dbd3550f6d4e7608b8508a7370a0471d48439036210a98dc8bd0f614b5604580fd056a012c04f47d9915a1f4c3ec82510ca609923c7c10701224c6c2ea92d50f1d4e6608e814ca72f00e41f65395887a156a9c9c1e301e94e4601d83ec82af055c098487b82ba156a3cac4030ab5035e06b8795113621ec2de538f80da015c043538d8f2a035a98dc4b926354e2e26880f4a5e34bc405147a191361e829c4c8310eed4e1e2398508a70b0b6495e5383906620fe45f883ea703019403c800907e94dfe21284f4a6fb0104051537ba63e1f923b1c10309821d8a9bcc4b900ca0e8c20c83f68f331e6406b414f80ca053a3b1c28d083e01943b153778562483a9bac78f01ad) (ReplayFast.packedGroup 6 0x3f260b5937c9ec30abc0b58dca8fab05ac733435d85060a0413d822300d20b4c047835d1c2241cc84390af021a015404381691fe647ec21f8f611f9242ac84e90a7023e076c3ea435d86ba043c141827b044601a4169808f2736436c8c0805502ca021c7f991fb1f023fb421f917f22de047c0ed91770fab042c028936c86bb0a04111816b02ce37c46ee811f05a60d7417b829286bb076c96642fd801a088c169808f05fa040c1ae937b1a7a3b3415782930faa1fa43c5926b114d4e8e11192db264e098c9d88296a7430abc02093a2a6f70d7417e800d26f6059c7d082af1d264e847524fa184460b4c45282930c361f9498f8fa0a6f7088c1698ef51f020abc9d4937b05254f561c693d386b64f460c287b7052d1f661ad818486bb1f6417e8d4f20e6016c69e800d044601a4169808f0fc23d8408f93a900861ddc3bc92db264e1d6c9618263260a0a4c14b85fd06521c4c155835d21620d6c0d492b901711f6617e87d900194eee923825aa7574c7c03d52ff89ba0ea420447d98fb24bfc95f877f27554bfe3ec93bb00b6353c087822305a6098c9828713044601a4169808f1af23e0408f93a900861ddc3bc875b264e4b0c2fe8293052e0aac1ae80b9035242c60a090b102851f669dd805b021e040c11182d302ce1f643eb92bf260e1dfc14993a900fe4bfc1558fab085e02f42508fa88fb3353c087822300d20b4c0478263260a1c4c30d8fa10eee1de499392c305260a5c155835d017206a49e8811f008605043ad81430e0248f42fe87d8a7a34bb49e78f3c9f43040c9d4807f25fe3eac217841d1f52488c7d053bb9a9e436c6a781671ed24e847ea52ff82064ea403b80471f2d353e08182d3055a4eea3bdc22300d20b4c047877b055a3da46a7811f2752010c3bb877925b64c9c3ad92c304c64c1414b85fd0282050c389835d216348f43ecc5150dc21fea3bdc10304460b4c9dd82930ef63da2273c22300d20b4c04782ad25fe013c45282930fb21f943e993230ec2094412782630bfa1a541838713072e207c44788a9073e184217ec4e701fa0bf476690b11b954d0e1cd83f6a16303f40b58ef485fb139c08580c501ee00349a18e1121564f4483990b105fa2292858cff3215e188485853d184460b4c15682930fca421c3d481691ec24f447e45343821603dc00687e127a6399c9eb805b27aa0aac05e84a51c7607940b38df106a60ca49a153d5801a4f4c062822305a60a4c3f287a91c76377408f93d4a7af088c6ee82d31c3a0ab414987e50f52031408f8e3b27ab059c98e8df0a7a70bf4006822305a60a4c3f287a9018a05940b58f811fda4f4608f931c8d571a8c16344e7801a088c16984e70d563b3415782c985261fa43c58ecd274e0b247b046ab84460b4c3558dcb055e0a4c3f4878b26f94f3e0ed93b382464c729becdcb27660b246ee47f7904a1cda355c16b02ca3bd4157822305a60a4c3f287a90fed0b26024809e858b0b243a482c489cf00343f084e71c2201540868f611a7a4df483986ab106a42b605e85ad03961d24129c253045e1a3a355cd3d1ec24df48398223021a01b4049806905a6023c15588a505264c1c3f486ab00d2023c0e981f30f2242b425e84c7215642c6853843d271d1aae355879703b63f240b490868d5712dc35580f505d242c29bec22305a60ab402792ff26fa0a4a83ec69511110f1611182d3055a22941e2829289cf00343f0907d09ce38ea9e6c2e907214f2e1d4843707d54b0602d810f0582070c05c44e79bba047c08781e500d20b4c04784e705560ab470e805b017202f40e28167042637c40ed835306524b0473384a526874cc434652c1a59e12dc25e939f1cd5460e92b931ca2571a843a6511d86b64b8a273c11f04460b4c14987e50f52059c2738df0878b088c16987e52646098c38987d30f3e1fa4034808f009e1f641e2507d8fc241f40b5911c8c2f492c30b511d855620d41568055021e02f40e281e50126436c7b9c06d1ee646047f991fb2685431e17480f4a0fb003411182d305261f943d4816b1f02047c0b284e71fd90f160278767049e09440a185fd063e1a541e286110a2a4b027b9c6cb0d8245fc6c591829c573ebc36586211f5210f47d047f79f023fb408f84e783b64c72006c7e1223a41f4273800d0fee38ac14390c7020e0b4c7b982ab04a93dce7b990c7279644ac08f805b03aa4f349938293043609629e6c0430eee1e6c3e280790286158410153cb83563dca3fbd1090fee00329e4c12303aa1e1c3c187a9263605340c293b186524dfe1ad838a801b0b4c0838ee1055e06b49db81d5011e3dcc9d8811f0092027c3c387830f121e7c98d93270f96050c0a081870526080c289923d001a1fec41e927f0b6215e23fbc093021a1fda273d11d20fa1f84273937f1c554f1e04f93c5a7821e1a9bfd37f22114f0e98f807ea7834c7c03b537fa6fe3dca9dfc111094202f29dec3a907d54eee10f804527470a4c9bd8076a6ff041c02180770eee4bb498d937f24ea44a61ad838c89cf447483e810703aa0b4c04787e127463b8415781ad221205a47ef8f73038e019c02488e5013e1fdc3c18789022a021441e87cb2252286c2738202a7731a8c16553b78096087c9dac09f275f4d3c14953a3a0fa024c08691090fef041c0ea82d3011e05a47ef806702464e8c863938f0fee))) (q (ReplayFast.packedGroup 6 0x13ac715835d078938ae6e580491bb90f161e2804909d113ae196822305aa3f246e584e982d23a92196c223020e07dc16a832d094a13a41aec115007e48cc16a93a706ba13ac1578049114a38ac9c78f6889d73a4c02892211e09129609181d51b960abc0d6829327a20d6c25244e984460754046810703ee0b5403493a7038e0f1402480511e2a3c1478b85d50002080c78687c5087220f42748a1a878b07dc9d381d5011a041c7498fa9055e0a4c3f393070f9613ac3c8435d855a4edc0278e92865b048c111808d03ee0b540348fc919fa372c9d3832d1d2604541e28ed9271e488421e8f051e2e3c34299835c9f93041c0d68fc2865b0d4c196832b0246088c0ea808d020e07dc16a8069274e4f447e18cfd1e2a3a4c1e28f170baa40127e1c2af27691e9600682d505621e9481e8eb9203a088c15780fd05261f9498f816b1c0e0a047d0c04100ed1e9600682b105923bac841816b1c6a0a0407e87a502ce3f9a3d2c0410f493d8697693ce801b40cc00690fc9cdf00ec12c4e5f8baa080a70ed31d0f5609a23ead31d24ae1d922d8c4cf0a0d072608781c885631f5415890fd1c6a16c47bc4e1181be03741c945b1820640f404682d500d2047c0218e11210607540d593a90eee1de43be931b107a4b0c3e59275030e05040a1820306120d7c28985b1102e21c42bc4e11a07a047c0b392dd1fcd1dee7e484bb00e6452a158c7d50fc2416c11182b10502381c16482d31c0e37740d581d5023e4f441ad877b1be20cfc1c6477b85a606ac0ea811f27a20d6c08384a505260bd48048200894b1f941c687a906524aca158c2b10222416c3ea909d056204447e1905b1ec204443bd805b1f420aac05e84a504a50bf60fb816c8563416c11180690faa1f8470e80df01c203dc08782b105020a0c7038e671c2239b46ee81d505a606ac08f93d106b60b4c04782fd05260bd410087c5107a12ec25f8e5f1cde18c435b42fd8fca0e343d48329067e05346f842b1a0b61f5417e8d311c0e3d4411182d327521ddc96d932704c60a4c14b82b1210f0c3c1b08da5a62e230217ece1d021e0bf482d87e11b4a3d823d2c7a500ed369685380f701ba037c1698da51f5610bc843807ea14f037406f82d32752421e9d18776a04f0ca41ac4e6b80760fa2734c83d0f321ddc41d908685fb0bf480e4e1da0b6088c03482d30faa1f84813827b050238747038e6700b60b240ea810b1cd639a2813d05b0faa409c84ece07214e3d42813cfc320b63d84813805b0ef541ce217807ea04f075408381f7044601a43bd8da5213a0aac85680b89b4b36943d88fa89f87416c11182d30faa0bf4703901d1a9e059c8138f511f863e8402d80432752047415587770ef202e499392c3035241ca853c22305a6010c9d48d4f0eee1de481392db264e4b0c02d8263260a0a4c14b871305564c6418780b906c206a4409814110160474198509d85a6023c14987e5260e4c7c3c884e900fd421e03d800907e91dee6a7877b03563da2839c2971f5b4c640a047d59f5a015408687d5207a05ac84181d502d23de48a78fe70356047c8018086a0bf17441019009a6ae4c72801c443200645223eac2d320b6088c3ea816b203a05a47a890091f86047414981d725991f5682d822300d2023c7d68055021a01d41648f61050648840438447087a3ebc8f091c123a206ac3ea505b801a40ca7d6c10d00da024c3f08fad21fa40f48a6806905aa02340858fc902d6420c7bc914f03aa06ac2ea9059907a4b4a7e4c4bd1f9207cc8a84fc9896e12fc07a82e922a93eb602a810d1f5a40cc82d80690446021c0b58169203a3f0c0eb8fc920130aac1568255204d3f2608582d3011e0a4c98386cb0f22417c25d843f20b13eb6169808f00aa043403a806d01261f8400682c91ec201a411181f7020e09ec141808702d23eb414982ab017202f42d681cb0e9212ac12a844521e53eb60ea87e50fce4c1c3d492e70f963eb43c84f73859200343f08fc9055a015415580b9017a436c2d6809303ee05bc0f78f72a00f14cc0a14fc984460b4c14987e50fce4c8c9738f8104c6447493a44eb89d6080a7b0c7e1001a3d841644e6b8126023c73585d50f2e20f43f487c50526080c155925c9f630ba435b4e6b896e12f425d84bf1cd6397c73781f300e6431a7b0c1d504460b4c7b0810d1bba06ac08f93d31f913d867d88f6105a6088c6ee811f03aa06ac9ea500584061f243cf93230ec24c142fe90b09fab4c749b781869f63024c11182d302d23ec4149829705560ab41ad82551faa4b8c1a9500380a214cc0a18feda6161e6a7d8c06d020e075403482d3011e1f943f393070f521f4c99192e70f961e4498284b71f5a3fb40d5811f0406061c2d88fb1200607cc98e9004a00701b407a82e9263a3f548048ff30c3e401a7f6d3b31e793eb60ea8fad0356047c10181870b623fb40f991db0baa477a7f6c4b701ea0ba47f684bf0baa478a7f6d31d20053ec611182ad009e0f14380824e9f5b12dc7d484bd097e3eb47d881f3218d3f2606e80df072a3d86194833f06a637c2766c32907151f560288533023e0d761cd81430f421d92164c00d04460b4c17e835d0faa3b3415780fd05911f56141828104f6088c16987d51dea3e0415780fd035e01249da47d585a63d8414987e90f163f2408580fd0faa372c76c8ff31e35) (q (ReplayFast.packedGroup 6 0x1ddc9938296a86707941c9542b903e0e5a3f4c1e50652037c1c9478b80920b4c15782950fca1fa498f878b2856027c0d78de6a8633d0479b8f3f1b9e10bc16982af008201e43bb93270522088c1388f34a59f019c967542f84460a42a16c6c320dd50ae9d4807900ee10bc212828704e24324890942980be09629c2c11d035e06160ed93850f6a0612a13c05f00795096302871d0ded508e169821f055a0a4aa10c4c90c3a0fdaa0fc0f301c209cc0128086a8031354a0052f383ae4bcc0a9541d86e64832a0dd277104150668fb9417a3fe1d4aa0ac5ad016e0742a09d413159619945ee54138cda198456354118bf2184aa07c88711b150362d385f0a817168c2a154098d2a2302a03c73710320d8a4e9c2e1072524ee49d89d2a80b1bfc44554038222142aa00c3b108114ffe351874c8a774fdc29d43ef8e02222a1f2c3e5004e0fba49dc2ff12754ff608880bca7f7017424b83ab07cd4fe6183880506414fde42d88c2a7eb07dc2f853f3909212229f8c5b30bb14fbe2ce851f0a7d4fb642b888f0c221b6c29a53eb879a12229f4c51f0a854f9e34b876aa7cb1a5c96653e38e3e157a9f0c71f069d4f7e28e8540a7bb0c1c19853db8a3a14fa9ecc81324ee4cf29ebc71f02be0d3a9eac2a124c54f4e2cf84690b214ede3e088c2a76b1c7c0af8558a76716cc2be53b190b622e439353ad90da4e9e42c8536a7431c24393539b85c20e429c9c8b10e4d4df6441888510ae22cc29b86d70e4d4dee2788697090d4dce36a8610a6db065c9abc5250b254d361bf874c842b4d341cb420d842a083407a5349827a06da99bd3170f714c8e150868aa61721c42bf52fd91820c2498b8364a5e30a841bb52dd86120d92966c09101164b32969d3490e4d4b362788486a4bb0234045924383fa06d2919c86d244f22cc39351e38a2615fa8efc2e106e64cda8edc06910724c0c95f8793002609928e8c091098a20f28c0c093021e03d28bbc59f0b2d45be02e80ba9db3045c76c51558f0a20ca8a9c28d22a30e8c20f914f87ee45369c4807aa297079c08b938a918b019c462925902994526024806701f64474456912da5da1e0a88ec1b1013d43f60238103051a10ac03d50db8c061a22869c0fd08f6013446850c78b4e0742858c04708260fdc857d38900f142b68278f8b035e3bfa78ecf1d0c4a3c32855c0550175429e2e385250b2142760f48129033d420e35284b2a0bf162c88b45f381c2180c7d845ef8be61cf42f7400d813e0034101505b80b2489a3add3a90ef24b0c021832b023a1bfc380814686570a046a782d9044601940478043275204743bb87790eb64b6c99392c3257a4c1414b8713065617f498c8361028e204c28a8896a07b040c14082d904464e82819c5250b3616fc2c8501d81fe013423f80a2a013067c0d1812f0b214016022807a8c7b182c9d646398c7218f437b42b7835a0ada801c3b507661bda7e4c1a927a13f0e26784089f5f144c2bc4f81843a4dcc96382629ef310dc2044f73897a20f27b4c06f03de03d27a8d35d01413c6e02f83ec9e331a843474f17a5da4b4a715c39107260e047154f1580de4e4a782c47301413bd616d87929db3179410c4ea58b521d3271dc3931c570c4c1be4dcb83e613aa6c5c21f05264bf41284d7984061f2c3b24d6f8d6e33f6301868e87bb14741ee47e18baa13d23d8c39b07e91e960f7806f1b151e5e10180a1001b1e143e340018002003489e477b89be3ec2275c2e9248513963cf87868593180c32542b1a586050a052c7ab04cd00360009047001a088c16a84eb055e0a4c3f4878b0fce1f2c07e808f00d2000416481d5035a3f2410187970562029402685cd096e11cc272916f1c7645fc08a84430a0d13ae000904700023bd4164800d000213ac71d8d790f623e02275c77b00aa043400680011ee613ac1418051010e4604222916e8ef7015408682c903aa041c0068223011e0b5403480011ee613ac13d8283023e021c86d9181088e47ec21f917f22de4db48bb44eb80023e02271d31b030d0ade15993b68563010407c93b480030ac43f0800d0f4a000416a903d1d72088c7a88107036201247e140018002138c7758041035a35bc140810700ee1ddc3bc931b0f0a4b0c04f82b70e6e20647bc811f24ea0504274c30906bd138e16a822309c601047e444e399fa1ec4749432d8c3619da000c0011c6a4bc40008eeb065a01247bc432d8246000477581ad1c6a07540838069065a09ec14190d322a63fcc8a68f79229e175410187c90f8e1e7c3d487b3028222b40c28307247a4a241af435d88fe0282196c12300023bac0d68e3503aa023408381f705aa01a47bc81c7229e239482f915103e60cb4869835d271e286c06f81152792453405085d509c641621aec12303aa02340429003229a17543bd9058865b08f415a82c51421000611181d5011a041c16a8069065a09ec141835d007e000471584e9055e06b402482930fce4c1c3f487cb0f221e2c10180a509ca3ea47d784a5822a48ca000c2d5044609ec141835d000a075408384a500020abc89640019e363b647f98f15000a00fc0ea81f7274e3a4c0288f05088a3c5c000905f1e1a3c641d493cb07d2151c1e2c5a90a7d0d760838fc91b963c6c76c84e91fe63c540ea81f702463c5c2ea9009274e080a196c223020e07dc16a8069065a) (ReplayFast.packedGroup 6 0x1cc3f493311a121f9c161809b07821d6c093800f1c0e37446ff8e0f00920b6c22b943305ca37f411180fd055e4ebc051445789b611cc23c847b1c123354701400f82d6059c37a86ef0ab2156c3f4832903ca4cc468482c301360f0437984db00e61f9c3ad8127001e076c091931d0f4e1ecc6f58457009237546ee445783ca136c03987e706524cc422b8de51bba4e141ad838b00030b940004de583b6048c98e87a70f0a37540d780fd014137560ed8123011637546f282db098a03f4967445783ca136c03987e708e6115c6ee847908f6377c6ec8cd58bca10d428344578246076c0459385035e0d6c1c582d119aa38d407e8457259d335698e87a70f0a03f4157809e8f17088c149400f83ca136c03987e71be2373c6fb8ded1bce01240d7800f243e37ca007c4c505b603fc23c80a10f064c9c413845b08ba003c00d91d103060a5a093c6ef0dea059c2ad832903ca156426d80730fd21f9c161816b1d3e3c1466a83292662049c3618fea824f138407c83290dea1bbc2ac93310ab6136c182812705ca08cc3c54127855e0b4c07c80411bf63d1479a8281024d37ee07c8041035e3cec7e8478b89c234241c5835b0f1650c266ac3290fd20b0c74f8f0503ca1bd437781670ab2156c684809b07820e4c379832903ca4cc426d80730fce1d6c0b3830505a20b947998ed9035237ec79e8fe719aa3f7a799cf3f1fd23f840d78cd49bf703e402081a91bf61e1c98f807700f20a0420591451fc137ee07c804109b6028404f847b055e3f947f484351bf53c1637786f502ce156c0f2855909b601cc3f38d0901360f047828f331e6d3c160b381e51a124cc43618fc69d3f0b0c07c804103ca1bbc37a81670ab615643f483291a124cc474f8f051e8611e425c943305ca3d2c3bc87810f0a214c05081a90432173427a842f28593d2e03b8079085e0a0481b4f439d3e1bcc0f2933109b601cc3f38d0901360f043ad86c320c13c1619486f50dde059c2ac855b0fd20b0c74f81e509b601cc3f38d0901360f047828f369e774d7404f4f3783ca3b6481f839305ca40f481a4f3383ca136c782c2130b953a8644388c2878307942df83c1071a0e0410c4e9f81f201040f284db00e61f9c99886f303b6048c98e87a724ae1ecc3c2877d1bd601e42b9840b0eb637ec07c80410246076c98e92570efa01e40458e9f085e3a847d58f7d1f7e0b6c1954ea1808203e409181db263a495c3be807705021e9c3c29385035e0d6c04f838b055e0b948804e9f808203e409181db263a495c3be8077050e0a043d387851d3e4e140d7835b013e0e2c15782e521fd3a7e7ba93611ed537ee07c80411db2179428381a91e090cae08284b9259d0b0e19481e50dea1bbc0b385592662156c26d80730fd21f9c379832b0586076c091931d0f4e1ecc6f585730eb61a426f5d129031533be02890068fcf025c17080f48eb717ac273c6a10d150d9e082842f00f10cae16183290dea1bbc0b385590fd2156c0b592e306320cac172827086574b8c1b783291a120d9c19543c18b7e08642d081ce86cf0c6418d836706de0d6c0f28d09266201cc26d86f30126460416884e70fce00fc02e83c10eb61a2a1e0c0671ba237fc7058dfd1c0637ec08e808f044614cc13d82ad05221f943cf87d310c61d840a1825103520f0410c85cd0ad11d6e03984db23020b44081875b1d3e17342f28cef050201dc3bb877d264e21946f5822305220ab481486c3205537ae7a59041207637a62148d4f8a6615a2677d02d20460a1c6a7475b820637ac2df821903521d6c7a4811d19dd1d6e1408ea10eb637a481d4ea19e96353c7a34de982060a0403b8779258604743ad8de89bd7126c2f54de9828614cc8204cef808640dc8188623885214cc311807886573ac47408dc119de0cac7574d0986e20e323cec11d02463a02311c79d0285139e960805b0dd21bd43779247012607941c6831b0fcd0b0e19481e50dea1bbc0b3855926621fa42ad84db02d61ba4182943301ca0b4417282e109ce3cd473f8f371b9e3d1414081030c4608641c685e70bc20d9c1b8874d1e5e0b0c0934623865207949988f4500e6136c37786e9060a1bd40dd8f2f024e00fc02280471e663cec92383a9007a0c6c1c6412780ee049c3bc42c3808a011c79982c31e75049e047822300d2342403b877725b64c1430d87130c46187c1988f43101222a4093875f07320e7c20484371e75139e19487e909ce0e326dfc12d1019335602182812752088c3bb8779264e4b6c96193050e260cc440487fd1022353c14b923d0282047c1b044e782ce1bd4377855928660b8417282d103ca4cc40b5835b06e2139c062810b020637cc6f68de71bd63b6408f82231f91139e18c831b06e20d9c1b7835b0dde1bd40b3855b0ab2136c0b581e52866039416882e51b7e139c7f58ded1f823f6408f8cd5275208642e58777035215cc98d818899ab17943618fe889cf1bd437785590ab6139c3f3c07309b61ba401e83b11d3e084c2f385e1017248c405d44e78dde1bd42ad855909b61bcc0fb803f00b63a843f287e7263e4b9c7f18e9f0bca3f4466a8de71bd637a408f827b09cd3f8e26d868b09361a8c2f580bf0ae616fc0d4850b1fa2379c08f81889fa34ea403c8fe1085e3f8a750c2972846088c7e84e9f843207149cf4dbf9b7e3a8474f93a90446)))) (q (q (ReplayFast.packedGroup 6 0x1c5ca36c07300de14742ad546b8ab651a629285caa8cf20ac1e754659baa03b4074807300de172c38b85250ab5518e3879462a5f34be43a954638bae22048fe94618d521d3a97cd2f911b1517e41288daa82b0e0ca0a545d823a4b3aa2dc4772679516600f802d04b1515e07680db0a194e063be883708324e02a2ac6850d0e1912a29d21d0e3e400aa28d2c902a5513e16a825c8ebb1d74132544da5260e5aa25c37f06f151262d081d0a88f0e6c20783f4a88b0874a21c2dd04c951061fb80d504c94eae27a93ab10a150fe9288408a87b1374204543b8c061a42a1cc6371e9550de24b9435875611c2a19c11f035e061a2c5c58b101950c69588270a42b0e0490a42c385a60b0a1dcc52707721bdaa08c58d0bd509a616c826888c3167c23090a69fab076c09181ab1fa94fde08680868d031a0437b53af8706431a9d3c6030db21b5c86d868b08aa0a3c2bc928106bd4e5e0388273006603d29c2c8b1111e1842434c57b10d206d29c1c51d269f1c7c37b53018e3e1562315c6d70db218aa971c1e50fcd4b0634a85610cc60f2c9f6529588d212ca93dc69f013a122e4458849091548c62d98578890b499c242521f87061a9405b82caa413008c9cb40c180ba030267ec099012e33f24c1c7011305472671191050826441a450c891114145461309110a29b100c325513b92821994506512992ee04f448a5101856a3b9287fc5f90dfa483a856c099012a16842ca5093806609c2830cea10bb140f68fe8750a07316b42584fe98d6e1a42798c6a70ea13cbe44488b10e513b5e191880511761c9a504c0930042025c019903893ff024c04b89930589200643e880093d30c1c19147958e361e524ecc5a327b5263e7ac81ad1d090e3e37d838e926f19b433089369307492491e491f91621ff491e48f5855e3b5a476c66d0e4923a6332861291cb144c29b48df9e5e39fc0d68f308c5714dc1918477900a217219ac14b0661094e19a8253123e038c0a580e50126025c1c588df061e11dc81e88e511da1c4419888090ffa0c8411e8243058a23a22ccc62b0ded11de47a898313b2245418780e301b2026404a8fe910320d840c089ff0a4a40cc8bb898f0b32086450489e911a623642d781fd1112221c2ed847721253fa604a88db131e27fc4cfc1812089263e04c80950a4a16642d7929893071c044bb48f581ce039404c80971fd2401a46fc0e301b223d44cf903d200e1cf43ab89830432237c4c7503d82ce26023b8c88b0ee21b3281cc259059940ae445887d0c210cd619a87471ebb025c07380e501323f9a764c4c122a1264e010803304b12606049809512fb24144be48df812a23d44c08993030207f480c46018c021d9a19ac983066a237a485c70d205524164af8f5d035e3b2246fc91f04a6242c4c7870d061e052c07280e301260e2c4e287f70662257c1b0881110110cd607193db04a6247c0728093012a0e2c19a88f503023d3475a81b12032059c8224335a07a052c48281810e1a0c3c04c80930112025c04a90ad06c23d3481c8eb51026205c02481b1101621c43fb9019066a270446f816505b2144c2b28e010af603e403c84c30b764aea482c70d061e1bec04c8097120a144c1988809115222242fb86930d1d40f6386830f029640aa818d27b11a925f64be9018a05b1a5c4614fd9900a3f62815c3310e4e40a63b988ba93930c2494349b58b6615ea4c1c099012a4d524acc04100f24d744534253923e052c049809512b2094c4da89830e7a1cfc0e749b581c603941c549898bee1a3a4c2c70d061e0c8c9808330930745943ff8983136a27244c289890ac6264a4e4c9c10ac627224dac093012a169c10981cc930745943ff874b130626144e085630aca27244da82130bea17c427e85af205226e24c2c093012a1fdc0fb81c693071d2c3ff89890ac615944c98983042617d42f884fd0b5e2614814c697261d1fde386830f2529094e071895901ca1fdc3a4873f07060e2c1294959812602540b381c684a702640498021012e401c4ac913b1de60acc12990d68fef038c3ff80e50132024c04a902903ee059c1c581cf0e7a16b480389e913ee276437f8ef322c20e5c23e87f6a053024c04a81c6a0471a9c34650078e2e1cca7f5c1b103563aea7f4c73b1fcf35bc3464fe5912e23527f1d3a70ed53f7e9fb85349fb322ec392497d9e9a06c475a495f835606b47464949835e3b4248fc97d0296247c4af83070126025c388833110121ff4190823d04860b144a44fd185be08c41394fc980ba02f2588cb2116220f2458242b98e021ff444482b9064d3f1e11b82390ded3de643588830bb13d2e11482729e8b4ff41c180ba9e8713041d183fd2706117a1d6c3ad0a3a0fb279ec3a91ef13cde26283a30c4a0ff279ac62507f53cce04884c310793c1614691109d3f3a7c2e785d521453a7e8e485d3214138d60f58373033d383e38787509c0f079407a4dff83ce03d26fec4cf0a1137ee11582a89bef1a54a084df38a2615ea6f8c6610c3248243924ded8a4e15341da86f69bab01bc6ea4deb88f211d47474de78746130420e90af07e9379634886a108e1377643387809bab01cc2ae4cd5822e043c74a47e9897610648a683fa88af11e405043c18aee1162161c2af013e4d3c14841278c8209e2007c6f30dde1bd40f2832902d6059c2ac855b09b6) (q (ReplayFast.packedGroup 6 0x39de3eb82649c0b4afc1324de39d4217724f5c049023a27aa6ecc1d1034127d62c681a093df20fc22d464d83ae39da031c32923bd00be326806300e200bc20e841913de44cc08193a905020b543bb92db28b243d47c0821d065251c413249ef80de01b4702816c81db06c40d58ebc81d301bc039855d01da03a476f402f80c601b46f18415081e376472a89f5081603b4074807300de00bc00f855d13de0f9c76fd3ef0b9527d620580631bc6103c20a806d1bb227d472a4dd99bc637bc6ec840b01da036c28389efa91251944f785610aca28126f1c06f00da378c0b64e77820e4b3a6f1c40b00da018c7028e71081a395c6f189f5a8f227d26f1c0631c0a521ca4a4dc98dda1bd41aa49f5a7b6475a4f5c1d72732129a251c1d7065b047498e41c983be4c72031c40b13ea449c6f7864d094601cc03189eb039239dc14082d527521ddc96d94591bc60874196826493d701cc20580ed01b6007c4f58ddb1b92141c7a285e29d47123490d8e33a7de0f9a031cea30206010c205807300c639dc9d487790f0a51647198f0f085e3c42719c02f003e38cc23983e880c703b406d802f003e018c714c50713b20f9a031c06328b238a2031c48d08e6040c02180770eee1de43c294591dbe0b54719914500c538ce039802d0142028c0d794af05560abc7199025283a4342031c07300c63c4c78681df1e653a8e081804300e6102c038806f003e00b47ee9001050210bc7ff80770ef21e140e48ea3224a11cc05182ab056a095c7e941c9a24e03b406d801f039212847a2501b856a027a7f6c1df029938ce03990e493eb37bc251807313ea381680d8dd98bca37526e4c40b00e6376c862949893eb27d42178429237127d68dd842523a527ae6ed84a12931070e0e1874c93531a5439b494f8b3e12c2251c07300da19342518e62894f06c42534901811e088c3af44a781f60282251c4a30a5e01cc03685331bb23942251c06d00e601bc074802b13ea38cc6e484a31c0a06840dd816c894701b403989f51c663724670840b01b6007c4a780bb017237bc48084a30d4a01cc037855d291227ac0c089a906fe1d342f39236894701cc03684a3094e39842108e50920352244804def80da26f6037816c929f01b4039806f1bde04740ed931d0f4e4b0c7198dc90352050c0288e5102da00bc00f81c527b626f41f380b7129d38ce036807300de37bc08e8e331c0a076c7f694ba9c670124036807300de37bc08e80e90056068440681a902861e6c3cf92ed0f0e4c7472380c506e6027c1578e3293eb01cc03793ef0aba16fca3289ef93de159c4fa54bb809206bc0a154b9828652de3cf87b4a8f300bc00f85a328f152d60d88796a967012407d84e4a96301cc038871b0c9552be15a80a2a95b087413146278d52189aa55c6a91c1d52a6074802b101a0e040d054a7900a0c9aa52c6f50dde157a326c64d0b5e3752a51c72525460c8aa50c10305020b5441e92cf0eee001403b549f8836109c728549d88324612a4dc42f22f15256039806d292622d4a4a84151ce95266a4c91bb086646f2a4cc42908564762a4bc413083e10748e55493883a524aa4ac07300da22d473d54938832107c8f2549184460972a47c8010c314f163508508a60b0b64982512581da036c28450c581da036c89249bd85f626f276fce29020601cc03890c51dbe011415a93c5114d38a61408e28a82f505c9a2548da54e4d12a3cc5a507cd3996732840f1cb5513e13d944ea8af3f644f45127805e007c38283eaa24b127c28450f184fa4372877c40b0cf53eee2d485449f4f1b641914fa5916239e63fe89e89cef01cc038912728f244926f1d0f1085e43ba6edcddb085e10c48ec4ddba3a610cc8ea4dd98816475a326c64d00e601b46ed8dd91f4610bc7d24dd980e619347d38de3203519366ec864d081639dca2b84191cf251647b54e7980e23dd413e892e9cef102c6ec8413083a10647dd89d91bc6475c7cc4de380da01bc2f2816c9bb301b46f18e77081600bc00f94571bbe376420a8e7907d539de037806d1cee05b2a36c6e1115d39de2f28de1082a377a507c8372606495c3c98011263919362e6864d09e6102c07680db00e601b4507850d1cc1283e326840b01da036c2868a0e9c631bc4375855a9c5b09ec7184a0f89e6519407680eb00e201b47168e710ace51b450786250d6e39daa45c58d0b9551b62b3856113ea1c6ca36464d89e6102c07680db290e193420f850d1f6d1936279840b01da036c039948a8c9319343758648a91714347d154898b524f6aa43c40b28ca19ea937d26f0e51406e205945689cb06c42724ecba90e406c0d78ecaa90f06c40d58eb69cf303b4037806d1cf205b49f79252a90b1c243a7548388d21a22a40c6a5016e12d2968c1db25a151fe4588df98ffa0c826e1c249247937066e08dd31b7a06b46e84dc19b82370c0d78df89b8306c40d58dc0a8fb092c34e861889cb02842728142a29f006c003914e9f2b20ac3bc4dd980e6376420c84251f293766039806d1bb610346ec547b8eee20c41fa5155a2aa02828ebc02f003e0faa73cc07300da39e420c91d6a1630e6c8584e2980e601c40368e29050e4312a3cc07300e201b420a842f1c5151de039806f0ab551d66fb947390020c82a38c0e900e6474c31291a72662479aa35c0ed01d201cc037946aa8df) (ReplayFast.packedGroup 6 0x1d2c25a52ab8b5a4aaaad2c8052b4956a602f83eaab4f07dc2f75393860e22a49c953ed879a4fb2ad2c6d90641568e4199446ab4307f4a91559f8ac6305aacec10f017138ee0d08e3b06f5566e1218b20a66b17e43859334ab33092455555978e1255b2acac3132b271c741a855918b1e1bda7efc6ff1fbd51fe08e864ca3ef51fc8fb558f864e0c8c36f86d90a721834392558d8aca47daac5c71b08061552ab8c70b2ae1562618383208feb16841c087f4a94f529c39b53f9a7f21cdaac3c5632b0b04f4a94558380b602eaac0c1fd267155fe2b195298c5654a2abec7c306fe498c0bb924301360b2aabdc8c324920c8c42d95798dbe14e2abbc23d064155d60bb9356aae7026c16755718caa1c92ab7d4e30a7155b638092d2aad704f47f1556988920164228512fa25e236a71dc1a11c75559e0f081e506f55596189838906ed558e1bb81eb034151fe183947eaac302d4165555f8e361bdaaaed33d06460c1c5f6555b830229f2aacc0f10725555e40992278e12489aaaac6fb0dfa2f724d9c02f1365554e0fe94feaaa30b84aa7c1eb0721553608a8086aa9705dc96e55038d2a540aaa4c037101913fe27f80f4aa8f1c0c3ab874caa8b1bc4322554382be1572aa0c7110ea154fe10580f4aa7b05dc0e7553b822e0732a9cc71b0aa9543e38d864e93931c044e4527da68a49f427452a3a67a4a8c9a252338e12158c919950eaa6f1964a3094cfa99e2352a9ac529007954ce37886eb0aa954c64f4928b0ea154be0f4952d82520682a95c6510e5154a639394e591621ff442b94e4aa4f045c2865525a8fe1ca2a91c76f13d13e9e444876b116249dc7d38724aa4307f40dc551f8bf2194c34a902aaa3b04f4193551ba422543aa8cc89f0d9951863879460aa2f37dc13d8628aa2b1c5c2aa551387120d3aa88c7150c89543e2899230916b14a437b489b916a226a0abc6f102ad54360b085290261220693f8880aa17009c12c450f8a1e1ca2944d2dd251248f2953d2a70e4d542627e85ecaa0f47f4a5555058ce6191aa81c6611e5d54061ef84b49f4b3e948fb54ff842a47daa7ed277064553ee37d86ff179553e60f080f4a9ef017c16754f5911222c49a252f380ce4bcaa79c66114fd53c62b0856314fd53be2b08563193553b638b86f6a9d707f40d954e98ac204f40fe8f64a9cf078410c54e58a6e538e36f8322a9c31c2496954df8ac2158c5de54758ca651d29d5c105275550663889418a2a713048a9400d81f60032a66c0512999439632a90e49fbb041c7ee4edf81f63b7a313c70f0c4d4e060829380858703f416148f5855a23d2a6ec5252769454632f9150a977040410147e9820a1fa2462c1df118923a634a88e889d7024c27552378d4648daa57c11f2975526602594ae920301a44805497a92e526294ac59f25294e0e3829382a81b084ca064f3589923cd21aec0ff06b906160918184a23b012488e48c785b6231a45fc041117d4b362d092cca88707b4a2149f583da27d2a6dc9d901d1129e02484a6a90316b4a404df78ca637da093c2e7024d53560f99330a6db16849b64ed983ce3b62456c0671159229e07c88a68b1707b42c554d38eae401a9fbc05527ed417e0f6905ea2470b7c891540b8c4a1d72966c1970b291fd60cb85930dea0df23f9c08d011e4b723f8c4df0fdb0b8c07a4489a9a6535435187f10b5e1fd43808693011a024404582fb0fe6222c460884924fe4b34244857d0fda0eec1e68953281625423f8c7010d261a8c3f894daa9ab5354a6954db8116023c4a582bb139d53563fa87010d26024404594db111653543f687470e7613842f654db8fea1a4c4f8d2cd10920fba15dc24b05751fce35189568fdb1fd43a386930122022c04786a312aa280c12582bb0fda1fcc93f884b09120eec1e689f10a86536604680910a22147c2bf89f8a9af08a413854d59092121a3fac7f50d42279a3fac7f50d4653523fac693011e022c12582bb0fea1c0439b54d58d422532474c24911d1534e35194d192860bdc48c540b8a3e502aa67c8b3268953362998146a99700dc0118258a993008c01c94c787d652241f454c5845209d26f2cde50d15530e081875ca9831bd41a854bfa59201e2995c057265552f61cd83f8a29f044405f475da29e1d724a4c4df03e6172a134c22304d103b607689492041525633194948cb7198c32d866b199d376e6ed86590cda2c326edcb0f0cba327245acddb1169226e6ed8e75113639eaa49cbbb191a04f453e4ddba926376aa5ad495193619b458554958cde19ac59b548b879a0f2c58153c780824f1a2c5c12f0b1513ae036810d09d5521e02a844727ed42ae08690aa946328c451b83cd146551e628f8592a8e3181c01e546d8c6250f29e3c0f9278d5166097858f1019513e19f91dea887135ca4553a98d4218242338688a7334e649d48a2b049228da9d4c243048a291a9ccca11144a092c50953858e3619129b7c1ef072548de15082c6a3ff1aa43a888d51016224c19786dd0c51062e9b7818aa3af017405c5127a6060fd2892c69b0c21439638585f9270a1c92868c307241d43162fc865528da1c92812c6252885406e2d681d0a0031e0c413845a9fbb06c480d4fd385020b549754f818eee01da7a2c1bb01753cce0dd81a09e23144c29a4f0d8e9e47fc3934edf809252d2750c21d289d))) (q (ReplayFast.packedGroup 6 0x1c04aaa52978e321d5cb1450d18e024342922c6fb252d431637e90c4941f0b649d144e580ce283a257c04909c912b6257874709594096312924520495c16212804700f15c0e3ed877d00ee001c1325701811a4b4294ec057253956c637e95b08a771bfc29d56ff827a4cf2997c117265d49e693c933cadfb085439244ff89fe0e5ab7dc5b325315be634591230c9d5bde04a80990b2d5ad6a4b8e572d6a39eab51d69d2d455bd60af93b52de71bd49f056f18dda1bbc09840298702025404b80e301ca38ac01456ef821a02f2b3fc5a12cfd5bb63d98778add716bc2f856e983e60e42b3fd67f0b2e429c0f680f48a0f133428356e78e3a192ab72d39b03ca07ac0e656e383c22032b70c03d0326579ab6fc3132559587638f961cadbb07944e953f58b5e4fd41cb56db8b7e5b640de85f0adb316fc9ab56d78b7e17c2b6ac28f09d122d638d88b4ada7025404b837caa931cfc0e85101a20243328a0d5490551433e8a082af1df13b9e2e480f491eb23d477382b5219d5b1604c96c4ada3172ca2196cf83e60de2b66c5af26ad5b2e2d7969ead935a749a75673832a59ca9a7c525269d5b1e9cf8594ac470374b11435d809a0d72b62c3ab00790ede1db8470ad871dbc1904c1d8ea64a6460e56c19c7e0a0488656bf8d4e1a2a2bac811115215d41b054fb8e0253eab5ec15f255a4f841728272ad7706ec0ba56b989b61022b5bc71127b95ad62088e62ad67048c32656b18322164aa3fc091098a51fab57c71d2d3a1bdab56c04300f15aae08e969383ae4b3a70cd6931c320a0486156a983e61572b53c0df01ba0e42b52d0df055a450219dc33b0ab55a8e38f88b4ad3b0c54b4e53bf80ba4efab50cb6716fe15845bb569f8a4a59fab4ec3170079446e26885069c9f393c140911aad3700bc492569985ce09ca393c7090e4d3c363848f0ca94301a4a50569789da1772b4ac75326b20d8ab49c28704f6388a720ce4105024442b48c71f0a520c5c37b568f83a2073c105880ca55b1c7c956552586125492a6fc0b720714bf60af834c98b71c0497e4c5798ae316c638856118fd315ea6f85650ac6315a60ec70f18395a3617f8ac4ad170c749ba568998f216cc63f568790162352b42c5a72a8d54fe108953ead0707941c856818b5a420ab3fc5a10b2159f6184830717d559ee48f9344ac5f58bcaa0567984c249b2b3bd5070ff559b6276966caceb083407a80ab275d59ce2968592ace3057c2ad566f85060a34711566d878e15848e1566b97660bfc56552118dfe478c34b9210acd316bca67d4cf29091246248874caccf1c6c3235665a91e0c82b31c1970b2d4f1e15a93c6acc3198c5de565f87da1122b2ec71d0c8d56661259598acb7169c3ab9659842617d2b2bd6171181517ea2f8750a55f1c543ab92aea407480ca55565591a61d42b29c4fd0be913e628084f901e959462d5853eac9f0eec22754718e361bdc302c60528e1593636f857aa54f1c24953564b8702065c9b685c913a559261838711112d591e2018448ac8b149ca12476d8b661db44da5643a6a213d2b20c6f3270958fe93f8df2ac7b19543338b30a7271c349c9563b88ee14e281ed6170ff5227681e889cab7b092cade56398166406ab1bc6ff262158d60bb81caac671b5c2bd5631a53258be9459588ac5b1c44988562b8e024c4436c9286ac530d5c399551987963c42a0dd2c12a3113fea0d832289ef13dc27f5615ac2a37cab13c243162d58962ac855b09b6172a900c2e728611c9e9008726ac4703c42835621a3fa3cc2a70c6fb29c1587e17d82f715f1587629386f6ac3711548f15619a58620cab0bd27f0af5585643688591e21584e17f8aacac2301740e7560f85fe2acab02c7192c09274e1be89d306f10be617c82ef27195836b03960b96b60bfc557560785f6581ab04c2290c95581e17b8afaac0b0d5c39a56039112234c3aa5601916e21fc314514d8e364532affc40308a157f61839286abf7100c9c253b18e1a4ec478855f9a42237caafbc1cb039e043c05e525582be49524dac513136957d638d85cb0a8e137c32751ff8e2247faaf9c3070e1a0cbaa6fd5f318d52ede5db8bbd17b215845e54bb7abea537c2b38bb6abeb2ee42b28bc6abe7159c6294029812a00a4af351eda3ca42ec2e991ecabe357841bb42a3805a08ec15180f4abdf045c9554bb589e213cc5da55ed83ca072aaf5c66b0cda2af2af4c66b17713cbe37d8f2eabcf0de41bd80972bc1579604a809706f54266af291a90baa4262af2c5d10b9e4252af1d097234e174c8d755e186320c6c01e55df812a024c0e7432b81220caaaeec21103a204340b652878e024a1aaedc143258a080aa71d4e30af5150e2888542abb316ac2a255d782ee15faaeac13d29d5574e09e94a6a8fb090cac454738e1a55b2905c709268a482c45886dd1bf137c612586610d3237c4a3e86d928e557462d99310ab9f07f42ec53b78e024edaae6c24b04922abaae5c71d0c0e1bdaae4c24b04922ad2a7ec6fb29f9571e1248ab2a5a71bec96955c589da175a20dc42d084e106c8dc55c38de60dda9a3d3470e4d57061899382a9fb55b43b586d929f956fe1218b2eab7b091456255bb86260e1c1bb55b9820e3a82adbc05f0a8556d638093f8ab671c044445545aa8a1552ad8c69d111156be1258249154956b61db8554ab57) (q (ReplayFast.packedGroup 6 0x5fce2498111099a1422bf8c62707e21552bf7cd9700be51dabf6c21d2fd70b541324edf83b23b7abf4cc8b027a29eabf3d38900f95f9624b83ecafa7113c22897d32fc712848b757e1886a10ec6cb515581fe5c9423c9154afbf1e1405057dd8e062f7409e8a9cafb7361421b8d74afb30414b8257d7841e17142f857d5827a29fab9cc70d2df9424e54c813d197528368498a0d0dc61b9cb9c80f4afa332fca778cccacb31594b2c57cd992a53bc64656598ace32daa3bc705277944a63308c8ca1271b8c37381e703c615624fbc7430e8a1c0c38295df225227da505c6e90e8a282a506c6e30dce51da505d6d304a5250634d848a925f5f3450589410aca158c49797cd0e06283409e9412941b1984512492f8e861ce484996590e861d14aef8651125e2c245978a0d2c79424e37186e72126156c03797d10e861d14aef86510e062834bc457d18cc22c2a849c7430e8a1ce484982130be207442a7816d087a4fda849cb09165e100cb1e494194161c0cbc487032f9a2b2c09e8a29127a25043288a0d292a2c3a506c7430dca1b8c3a286e70806156c2aa86450c9605748494a0b8cca1c0ca4a97cd0ca21d0c37286e30e8a1c0c373866d17ba282c64d8a0d027a2a74be8855b0aaa07c4be786450c96424e26f82e721265f4ca9f81d0afa704440868450afa3100cbe7c7032f11424e037815f21255f3638187052f9a19943368cbeaf9b1c0c3828b210cc22c92b8ec0512e395f2e203855caf931c741aa57c7acce543c201867aaf8b1c4495a57c38d465f06301868aaf7f0924b3d57bd85ca50c2bddc24b24155ee614e92629cd7009473557b785ca0cf4a1857b58492482ab51d6a300794b3623492cca0531c3432f979320524d12b67c4df09ae436a865c1ed2d9d38b629283b6994716b42d385a1194538868658e2d1c41432e140828721955ece17f8aaaaf6352ac5af57af80ca040cbd6c2d327195eae3308a9aaf531474b38c71f2ce15e9e2d99484abb704740eb95daaf4b166c2d381a0af471d1c3a582caaddf0154b7757a18a3a4ed29d8c56327615e7e1ab815f02e15646ac8837caf3b1c34476579b8d460a841bd83770de604b44fa868e87870ad400d80090fae1e143e8949904a21a542fd83c320555e6632986a90e1e49c2997c09705c64cbaba7c1b103563abaa05c4c928150ace159847b2e9d5e5e07c807aaf2b1c4cbc9c26114014386bc990e104f64442bc9c2890506430ab19c5b323fa49fcb19874e9a5717b408b85f099e71bfc4444cf199e634ac0d88cf099e706bc0d58cf29e9f3d3c7484f499e923a1a164c2c90d6d3d7e01380869eb73a5c7aa81ad1ec93d3e7af81ad1e9d3d267a481ad1eb55e26bc69789166e194c59c5791966e2b2c1258ab4af1f090c1228bdcaf1b19b4330865916692cee59d8b9304862d4259dc249048a2ceabc5c05727755e26332865d199d424e84980f4aeeb0114bba5787851a01fabc2c2812e055e0e020809eaf03102cb92577f9f8e0aa2804c1eb06e64022bbec4d728695dee118863304e55de62de811b2eef15cc0d05775850e01dabb9c77d10ca15a2bb8c3a309820fdabb7c04100f15db634c869516c95dae06e80f10a115da62d185f4aec7008cbb1576783da067abb2c08f011a3ac273bc2d91ced5d8e01c83e8ad1700ec01c968aaec320bc3c6575f80ae0962baec3830d465a12badc115088e14349fb8505099a12caaf1c7570be9397e0848e5ea1334264af142df84620b7c1385759999632f42b18cceaeaf005400d825c8fc310543f05755899612fc2eb433380ce01a41994e77920239daba9c46922ed4e4e173827682e7057c0b953918e024e4a12dc05f2722096aba8c05f04b55d3e554866516d95d363ab8898ae9705642ad4fe59fca1d4aba4c4d708e15d1e37a86ef0ab15d162de81870f6621daba1c6a90cb20e3a46bc87f11ad5d062378590ae7f14a42ad530da9564c346fb54f58df653d2b9ec05f2d89500e2499402ae771d5c39854c3a50215ea948c2d5298540c63889031253114d69488534a42b1a8490a5739a296133c2aa52f583c2025408b92f4838707140e14765873a014c3b257378a9a151c7e35735a56209d2b99c6371e795cc6021811f035604040c396ed00f15cbe0ef832cae5b131ca23572b8976511ab94c7a72586051a9c5c11500da07cc9c55727812e0b7c07a572589820e8c1fa5723823e07540c34239855208e434457218ba20764a5d571f825227d28a7c493229e02ec02d96728c47010c311571d8736103cb8dc533079d44b6253912d11595c6608884cd092602ec0138470ae135c2440f54798b3a51e2a0dc4f30d2a506aa3ac24928e95c5e3be8078ae2b180c99144858d2e121273cd2a51cf2234ab89c7c129d55c4694c928ba5164cf2b87d12f25315c3638b89d4ae171154344570990224ceaa8bc13d13d114de092811d0a6d492e9259124a68f158c9a34a05aa825a1c936496d92da24ba500c30f065d25b64b68a0104921a54a328a050cda482a978c37f25e1224e2fc88d311aa223c4499516ae0f4c8c15095c2a6471a8c99156d98c825a62a84c5a52a113f760248fdca70312ec9c05681816e5a02b31c5a12cc513ae0f984eaace70dfc91b549981fa526294ac6a1252950363ab940ca23b03ec88e56298b365b62aaac5a12ce54fa62ce93e8a747) (ReplayFast.packedGroup 6 0x2aecad78afcb01f0a247104e178506385ac06c059010d160621191d2892b12542c0977caea30fac01d9750ad8f009401d83eaaaf304f4abc9286aabf07f495449378a3a557a39ac9370e693d6e09e928681db03b47ad513b8e124ad239ac735227550ee07380e301320254b63473581ce039404c80970ca21cd444c873b0d6e1a3239ac7350ca21c54398873d0e7e577a39ac0e70e2a50ec07280e3013200c404b8033012a19443988735301a1cf439f835726aa4e7c71d827104a648fc323580d8e2a039c0728099012e1cc439d8d6ea8771944ba6913aa42f1a8c67e50138d4a485a7acd2810afd3d1e04c8097287513fe18484fe931f263c7a34ec59d8a404c0d78f5882f305e40be92d6b0170c4cb694f4f812e025418992629d8f06bc7634ecb9d963d3ac04ce850c1a3a3a7f4c0e701ca026404b8fe8b00306b410157f58c360ff2bf7c3a309820ff2beec097012a0dfc1bd57db807600e418e5767807214ac8bb97670b215eeea558a74af6b199cbda55e786fe579c14e95f0abcf00f40ce95e6a8bf517c1cb5709861a04cc191552dae120e5a877c7430e7217d2697cce91a5e36c2813c2e90d1537e626c8fb09aff4d744534d3b8832109469d4d7b89ba3c526b9c13d142934eebf78da09a5f10646d0492f8cc219645ed44af879a2afa0f1cb89027a293a0a4c92f0dc61b9c0a481e3095e05c46c28a0d887e156a30acdf90dba1852257c4af03c6052437187030dce5fd42ad44af895e05ac5068149125e1c0c6748d29008604740818d3a83c712bc49781e302d635246748043125e12bc0a487031ae6078c5068d29023a34bc6d881051a7701e43bb92ed204e0542697c6e30dce15642ad84db2a4d28360a48d73095e24bc37186e70816156c2ac84db03c605ac6bd8ce9085e549c6d84a0b823a0542112c21d044a0c820f1c7030cf636120a4c15f141612bc0b3816519b6010c4978d851ae6078c1088d3b1af634bc6bf810502922832697c4af02ce05944978d8519b635ec69d90ef020605260d484af02ce059466d8043125e188c03c8019023e1de43be8d2f10564b0c43296bb079e0f4c0a4856d19f21a6cbdd88bea1df1c0c6ba84410cf535ee38190ee9a7712bc108816702ca336c021892f1b0a35cc381853321de28366c28a0d1afe041403c877710623614381952d0cf528366ba8a0d08824daa0f1c4af02ce059466d8043125e36140f18d730e06086407b810f022e33e46bf842f00f21ddc3bc877d10624b0c4328d7b0a6634eca96d7db1aee12ec1fd8d838c3619d26bdc4af02ce059466d842f295e15a469785cf2a5e360c2c6854f1af65c946bb4d73895e24bc38185cd0426083ca96816702ca361466d804302be35cc29984290ad2217c43288310efa01e40648105288e35fcbb98d76aa5b1b8c37385590b5e24bc38187052fba54b4a468cbeaa5b24bca9686e30dce15642d797dd3002482c49784af042654b437186e70ab2156c2d797dd30021c0c38285cd0ad62a3442f963102664bb40a88d292fea19eac00c7030e0a523465f824916495f7637186e70ab254b42578213125e5f74c049800afbb12bc1098533125e602c92797dcb0171b8c37385590b5e24bca464fd98e1a3f64ac4552daa5a12bc0fb892f0dc61b9c2ac85af0e06602ca468bb2b0171c0c37c980b26ee2f72c05c6e30dce1564c04c5af29195fe610a9344afc3125c8b7552d82be12bc0b387030426083c0fb892f0e0a35cc2998ba917965ce4bfc4d739b0a1ba43a28d492fc216fca9689d3071a35cac03cbdd159609145a64b47958a2f541228b46b00b1c0c1ac4e6f80be39bc1f555bfab9a56fc5be5801827a1c0cbee824914515ffe36e8320affb092498c57f98e0a057c5c657f78e0619d2bb9c43b0cf54e56bb98078895f12bc0b6815f0e060d640ba4d39820201e2257c92f0e861b8c39c86e7095e14cc69c93951b0a365c0b492211a5217d46d884a303ae1ea43e48e5f035234ecbf4c4390ab54e5625785330dc61b9c6a4843f088a4b946ba4d3b8e061c145db813d29e22a642b297e89a731b8c38286e71a72350c69d816900b24f2c2ad44af925e1b8c38186e7095e34e46a181690ab6348e21f867a895f5fe469197f7125e175425781691b0a35fc2238d48895f5fdc2ea892f0dc61b9c2ad8559272a4fdc6a48d051b6234a407d81152236047423984aea72b10fc21e8db09a931c0c33d4d23925e5ffc9ca8d571a9205a4691811d09461e9c3d792c310ce5ff49fb8cf5009206c40a157fd8816111c2b485d51aa54e5649786e30dce5fec20597fd1b0a05a469484a30f5e219c2b485d5272a36c2bfed7fb00ae096411582551fe65ff4c0057fb80ae096411582550e8a1d04bfd580188161114c0081691aea35fc6bb85d5097615a4a2398039062217ac00c6e30dce156abffc6e30dce34e46a18d3502d2095402b82590456156cbfec7450e8210fcbfdd3f705955fe649787430e7217342fa97f92ff6350c7f98d34aff70454bfd938f27ee021c6a48cf5007e05a407d81b12bb6348abfcc7430e7217d42e6892f0e06013cbfc97fb27ee19ec6c28d0502d203ec0d895db1a515fee497840b088e15a46c2885f02d24bb42518d28aff31c0c6a184470cf55fde3828cb7163e09245e357f5880619d2905c69524155f863a186e30e721b9c2aa97e10bd9))))) (q (q (q (ReplayFast.packedGroup 6 0x3a5c967931d05ba1ebc429886709ea15bc2b4869719e61c24b2a58878f264c7cb825885820a0424c445809811e024474494bf8d0a3a4a142c40d0f6109fec2e8e8701ba0a146de94bf1d36602413f8e85271e621c41b925731096026c0487af3109602641d9809310f52fc74d82851b7a6174743840b087a110c7488e8f0c4252f2c04c2851b7a03749c794bf1d364884c048e8f1616109c74b54bf850a36f4c2a8e8330ba3a1c16a8107050a36f422398871d32622cc4f94beb117131cc458e90a97f0a146de985d1d0e01a40e9938d24ae60f473f94bf313a1e72a5fc1d326390a1674681e503de07ac7418e7f0f3a0a1492b814e850b0a1474d8e8d03e63a640f78e7f03d61e740f28e83020252fcc498e9131163a04046985d1d0e01a40e998a32719622e26584c31d3a622c74958a3b0ba628616a8e86b1273a340f58e81011a07cc74c81ef1cfe617474381d3098e5282a5fc40b08823a3c02394bf0391622e1d8946c850b0a14080988a850b3a5cc2e8e87050a10ccc495885b10a3a32c4fc08d1d0262760f58e8cb137180c3428646b13312342845893b126625e3bb807eb12b621c74c5893a5da3a340f281ef03d63a0c73f879d029d6246083810331133a0cc2a8dbcb10b074c0f781eb311239fac2ed88530b9623ec278e8cb11b18dc139585db0ba0bf4c45d8611d0562263ce931cb0bb61540b7985d067a3a32c2ed85d310f07cc746585d81de09c4c2e815d0ab962160f78e8cad5307bcb5458838f5e20ec1fd5881850e3a12979c4e525e6023c00a8e8907fa186c7e8587fa5da4acc7404f81865209c212ec25d107a001c7c057e78c3a107cbf383fab0fb0b4c16f8e88b0f712e4c3cc39d08b5387625d88512606511a6bdc2e71af5054e3ef883b297902960528152802700440098e1cb0ef3a7407980df097e13242658e951d223a6420284030c0637942df850cb0eb1b2c74a52c7a58e01eac32d2c926e160fe25e84bf1d1a3a64a6a8e9ca6ff0b4c156937f05214a0e0ef81d91cfe3a0c0b298651b793926418984f22623924748861b0c660fec20f8e9aa04b01cc812520d9d164d847425183822a3a5421f9866a04b0dcc2c581f319da4094749858d0a9a20343439282a04b40941b9858b19da3a5c03380970f1e06a471a91df004600e430196aea04b019ca0096b91d2600e474b8e3503521e3a41cc2dd022a409441c8e91099e48348c1861b0c3e4874c1f8e9aa41b01b43eb87db260e1f4492b931d000a048c3ce8e8d271e07ac3f38e85241a3a228c1d445271e3a12714c01900364c743d582649073409408a82dd0c4a132441c8f3730760ff47498e8f0732133424680591c5120e641b883924ae4afc98e801704c94096205843d08863a44747839b099260ec8128837002e460ac38d871088e0a0c74d5871822a4e3cc38587380ae61c613d8e84b0df10fc31b941f081161b69638266b0d7098cc34d2c700fd509e9ba9426b0cf1b2c74d577b85a20b4c16a82d71d123a1cbbd8e9cb0cb614c0858287008a01ec3bb88310d863a7426c97251d25618e0898cd51b7a614c143804530b161761148e8530ba08c40128087087e3a6c21c985fb012617ac30c1e51d19617e7448e85058a0ab4c2f585d84623a2411e80e10226045416282ad30ba10fc21c8e9b3012617e1448ab0b0bb08c474482ad1d2e3a5474185d5007633b420498310c6e17bc74d8289155d616e3618e94b0b3041403d585790ce15bac2ac16b1d15614e20a8e96b0a313241fd584f867a3a2ac26c439301952460479490b097023c0488e891d2613343f358498d823a6ac23c28304f60a0474d8e851b7a1b0c7f98e94b08b042c16e82810832502a9e2c1f309a201b408a87e705d2372c04c87351d36111c9e28d6eb083075cc2058439b963a32c20c54f1cfd513e1c0901aa15f107474b45f38be6610279ac6c31d3917ce0e981d503b23a0474c8e8d0a92154467685f32f7a3a1a463c35b052117ce2a7944f1d123a440b48dbd1d2e10742a48551012a01bc67688c71d3a0ba46e5839506e217cc37b48c7918e3cd400490ae918f13243128223011e0b74037806919da40941fb827d10724c0c41d8e85257e1e04463832930861e4c0b390b100f23a0c747803f03aa07647408e991d1a025409485510a92491c68493750079610e080984182ce3a0ac1fc027094960f60b48e8ab07718941cd84c907f9483610f82ad049e0a44317d3d926750da61b48383241916663178598b07310dca365837870602ac0e85835b06a395c20c91c2b06b10342098e70a0ef17542e79076a103174c840583398f6158c63655bdab7a2cba919c2452f1e090c5e78bd524662f22c18c5470a9a4ac27e7cfcb0b9e3f3ac0ac37f302960be2b18bad0ac604f4538582d98e229dc09e8bb2b0572d5c5ad856316c14f86b4e93e0b05305740b856b18b425ac2c13cdeb1f316096c128fa908f63a52c12c47f08ea3a4a6c0ccdf2fca338a689cd131b01608e013840892b303e44ac57e580ba1c14bf2582193de213abf2c3ab2fc9344e0a48d12b03f05246db4d178292345ac0ecce70292334ac0dc70306b23612a3bc05d28ed606696784e5302f00641fa5815a4c607ac1bb5813841e17bac07c20f0be13906b378e40a75b144c9d68578a877172ca1d80f49c4304b40cf4e179c42603c1468e16b023) (q (ReplayFast.packedGroup 6 0x3a1cc2982651d3a029474c914b30aa36f4948861b2ef1452e4628e8704f23a0cc2a8f43850236f213ccf3704ca3a74c0480a51d3209e40ac8e7f3086046cb494265800e3a444628e870c4a029474c8f3704f2056473f9843005600c4c23826503ae3a0cc2a914b1b7a611474a4f37918a3a1c0038e911e863fb474e86251d1a0b8474498470d864c1474a87df10763cdcc1d8e9324363a3a7a1cf431d3a3fb61748e8c9e87098c74080a51d3216347498573118a3a1c0038e910c4a3d0a462c8c51f030b9474648c5806e623c1384279805600c413f80f7310a03d42688e94814b00dc4628e871d1a0b947c088c51d0e3a3417281591cfe077c0038e9104c63a04097812d3086046c01b8ced1fda1ebc41d80a502aa023c04880151d123a4c1fe861b04f21a1c1a586f6814b00dc05290258c3609ca462c1591cfe077cc21811b3122231474e9809259d2316c4881591cfe077c0038e9130861e66312984704cb476cbab83fc84c705640bb96f1000e5cfa052c0071d22056473f811b005600c413f80f7310a03d474a84d1099a3a644628e9280270e8c1fe4007814a36f4009861b000e0ca40ac8e7f308600e467690251d0e3a3413180c503be076c74c8e8109b604b409791df1d12088c140826525b61ddc03f840b11961e62131c007204a3a1c74680a51b7a098c009861b0652610c13f839305c23a24c4882812921409600986410c6e4092052c0130806056401c8023014a021c070925b0a521562131ce8d04c636f425b8013005600c413f918301ea1f9c1749876a307460c08a80a51d2a12f474c426384c6004c964828d1d354b2631b82811d0d098e13180c901a6004c30d81591cfe610c08d807f263a495cb818e870c6e1e66c2f8e9a84c7034c0ac8e7f02364c4a009c1591cfe046c01c801308121e6474a843d1b7a098c06980c9263a4b2496542638072004c20487991d2a10f46de81591cfe4b4474c81df0206098a968c039002610243cc8e95087a36f421d8e9b02b239fc01580313122098c0eb8e831d1a33546e589da8f331e6474c8e8d140f1b0c3bd8e9c8f33621427080390026102429481591cfe610c08d85af03be12f41318dbd30aa10fc7418e9b1d2e15642f792cf0ba21c5c49d8659140d098e01c80130812102c0ac8e7f3086046c98e92cf24ae000cb8b415186e63a22009c1591cfe610c08d84b709b613542678e991d263a540ef8091310a4b3a003c1591cfe610c08d8007096e136c26a84cf1d323a4c74a81df012262140aa40078046098c0038e95002655346de4013b12200e413184090c36610c74b815124ae1df4bc28e870c6e3a6c2199786800f098c0098e99014a36f474b984302a21eb492b92bf085e1df496880071d0d004ec42803904c6102430d852902b239fcc21811b19da077c25e8155011a004c7408e87025a6172131c40b02a2495c3be82631b7a1e64743989125963a54968d8912e0a5e1c74797331d354b2e21d84351d364b2c747479984c636f40a892570efa1eb495f840b3086001a131c1510f5e214c2059855087a10e47418e951d1e3a5c2ea92d10f31001e1409841000e098a0a8c1591cfe046c0a85861865209d2c2fc4331d2d617631d86430ded610ec50988f31420b4401b8270b043053492c97248be717cc19f8e8c9f633a3426a86c31f623a7211acced30623a6411a8e970b9e3a741188e8905b6023c25f98850076610c2049733081610fc7478dbd00ca60843ad85252562154c73f81df310d608625f84e11d2660943cc839d3041610e26a8690b0830a0403e57798ef63a32968c81b10763a3c968972b1d214b4620585d5310a4b4474c84bd03b213d423998410bd54b46c338f35081617540fb988509c21374039843f0c623cf46de81191d1e5c143c088530f320264c214799b10a13847499825097213d23c7d8551d0601a404881d9097a1754c42827f05aa1e3c3cc92d1259e06a440d97791d0161062b985bcacab040c03c53c585b60a4a31cce970c724f14812ce9b13b71b0474e4639a4423fcc08a84d1014a3a44036827f1d1e0e6c20789db1d26026407a8e8b2ef6615474181071d0a05a473f81d71ebe132474e82e705c63a1c74482c504f618e27afc4e507e9276e0528e911d1e103cbbd98551d06041c04884c11d1605a473f81d7303118e61568aa6814b029401386391d36129435fd77b30aa3a0c08383b11d2602441d48e8f1d2a12b4c1284b91d2e175421084f513b62134c20883c8c7361d405281151ebd029626d96b9014a3a1c32086371d3a3a6c35f8e951d3601b413f811524424e3cb93985e814b136c2a78e7f0a8e5ae4c2a8e8300da09fc67696551d2a0294c4290251d3618b431888cb1d3a0b74b8086391d023a34c39809506e2021cb5792b6a04b0294b2a8e9530aa3a0c14182d50c735ae430d854f1cfe075c746988529225c0474490251d010296b2a8e9530aa3a0c2a78e7f03ae151cb5c861b00da09fc67680d5097e12e474e8e9328da18e404c8e9b05063a346e582e9014a0ca41ca80812bc159562a788391d3a4f169e28e8c907361547418e7f03ae61c441c427fb0ba36f4b2a840b04fe3a5406e8e97301a1084747585dacaa09fc74a842f1d2d595613f8e952caa12f4c4a565584fe3a54c42985d1d0e074cc308e83313e3a340f781eb03e639fc3ce8e990ba6) (ReplayFast.packedGroup 6 0xd6c284847308ba15cc0c1863e84bb0ff4749809104ba004c74382d531220ff47498091002a36f4032826507e23a44140861b24463a3c02392ea84bb09940098e8705aa00546de82813122019412e445f9d3a0fc4748843b30910ff674e8e8d07e23a442678073002a36f40098e87050209fc3f386c11d123a6c21d94010c3620e49828e8f25b6011c3bb9183308109961f88e9100e6004c74380151b7a0a04c48827f096e3a343f38e8907fa3a54132845f1d3a488c2628e8f1d26011ca00807708761ddc74d92db0c3e4c121fec3fd1d323a341f88e9100e612fc25c8e9d1d2602646e5445f84fe0fc4748807304ca3a742628e9325ee12dc74687e730ed09961fe8e991d1a0fc4748807304ca372a1fece8d07e23a44039827f097a132c2618e951d3a3a4c17492f687e30fc406983fc87e3004c74383f11d2a117c16a80151b7a0a04c4890af0eb91d8e266883888bf1894310814f1d390ff60098e8705aa62441fe8e9d09921e621fec3f11d2a004c74382d5002a36f41409891029e188420f87631d261a14744986926090fc61f880131d0e0b5400a8dbd0502624413f98452592106425d8e9d0eba186c22f8e89012e0b8c07a806f1cfe26f446e83fc937b39a4746445f80263a1c00a8dbd05020b5425d989108321d7430d98451d3a0fc496482231d1a0ba44de8e691cfe3da404a80991d023a4c1d18fed0fca210414b818308bd39a60ef877b1d3126f60098e87011e12ec00a8dbd08320b54140989107fb01947344279808a0a1c03d8777264e508a11ac2292851004e7c08071002a36f413f82351d2a4bdc74982791d22004c14383fc84f308d474a807104fe133c07a80350e6a3a6c31b843b1f85004e11a8e9500e200546de827f00263a6426880f50e6a053c74e89bd081609e47428f471e9526f600a8dbd215e24a2009c0151b7a42bc11a8e9500e262444de8e9b029e3a7400a8dbd1d1a004cc4b49bdb12200546de827f0e6a03d42698e9d0c3a0b5c3b185f38be63a2a11ad867046a18cc79a4235846a3a4413f86c304e64a0c9cb42358c6e08d431b827f09ba4e5a2f9c5f303be39fa41cc44131311e3e20c98588d7f011496343fd9d0a26f47454153a56209ca00ac0151d361e3c35f8e91002a3a6c41c8e870c420ff474e873500da09fc36582831d2a134c91080f51d1e0b8c2088e8902a64c1241cc3fd1d3a005474d873500da09fc173883901ea134cc3a4839802a1e3c74d46bf802a3a6c35f878f822a61d235fc3fd1d3a137400a8e9b0e6a01b413f92ca8c73021ca0f982289cb08a4baf43fdb09200561fe8e95307a39fc31c8e9d002a3a4421f863128da500401d86bf1d265b6474c8e870f1e3a5a00ad77b307a39fc1fe8e9530aa3a0cc428e970976075c20a84e5002a606231cc3fd30b5139620a8f5e87fb0ff4328814f1d3a60f42238115010e009cc37883887fb5decc488651029e3a74223983d1cfe615474186391d32132c0eb8e91094a009402c84e51d1e60ec1cd8e8707fa186cc3092f29ebf075c7af52d1897610349a152c99d223a1c16a806b310a12dc3618e9d09b2137c7498e9901220e8cc2992d903b23a0cc2a8dbd2e4a20ec3c0807ea5073a7426c8e9309be3a64c2983a3012201acc4284b7045208c47428e8905a64a0c96c4235846a62328edcced30623e04139518388523a5a7f6c28131224f0a79bc3a90d963a6c36198391d39283e74d86311d3926f69b08e8c907320e47434279808a0b5cc48940b00f63a1c3bb8071264e09fc16b942328163a24b938e86829f3cdc74b8e9b0c623a4430d89bd022a36f42698a0f1d0e0a0416a989123b601fc948877704f24b6c74c814f04cd3cde4de84d32749283e06f86330d6d26f62698e9b04fe460c74b8e9b1d163cdc9648dbd05aa01a45078e833122134c13f91db25a2110474780471fda3a344de80f5262602540ea8e80a627134c13f80f53096099497552d189a609fc494969b25973fb407a52c9894a111c013816928da18e42ae4f3789a609fc79b8e87050261c46de4a0f89a609fcc2a81171b7a283c14091839d0e3cde1738633272d283e74b81173122134c8c192c91d121ddc9938a0f1d0e0b9c79b52c9b0aa36f4269807f23b710a420e8e8f1d2218c479e4a0f84fe3a341748a0ea30761546de827f265e01cc0178e9100fe4e24b9294be9e6f09fc03886332e4e3d2c79b8e88a2970ea4c1c479d8a1216942864013a64e0b940098e890f3a3a44a1c8f37a8463a12009c4c500263f42462c6a3059d004e418861b0c6e004c748479d85ca0e8c4189327098a508c74297f51e9518fe4068e80872b107ca104279898e3a4421d988a84c7052c0b640a59d0636f413180a504cb001c0198021006a026439a8e931d3613047488631087650fa131c07104c63a1a052ce8d1d0636f41318e871fda33b413280a528863a4c2608e910c8260c413940a584fe3fb43ce8e81014a0d6cc27839484cb052c25b827f09f21dec320863f1d2213047498e2d0ab5098e455814f8652535474640a581a625242b9818b029d001e13f8031005600e40038e9104c63a0405284b70992131c26084bb1d3a3a647498e950b1a11c4a218fed09f102960ac8e7f3086046c015803104fe029474c8f3704ca3a74c0484df01ea09e466a864d1d0509e646282791d0523160038e91118a))) (q (ReplayFast.packedGroup 6 0x2a94b078b5e954b2a9417f90f2a1ab22243b888d321a943ce32890f31561449629293d2a1e71a5437f86a920fa227c46986cd21ab173ca304aa58ca22d74552870f0d52224cbd850af8ac22d5ebd98b5686d3222c988887d26e50c7e18f8361023e0da2839c70111124c3cacb881f0ba20e5a1b4c4e906c20da4a1147758e120c2491e891f2d861fec2e88774a04b01341e7976101413fb6380888b0e6e21f440297ff0c253cc62fb86d51e621a2a7e9c2650de25d4a7d8c711060e1c04444873726224a1c404881f103216cc9ee83971faa0d8248fc91f27413e567b98c709f03236c3a94f798ace4e827b9c357200d3d7e44c83589e8f3dbc83c8edb1fae43cc87c847922593a562118e949e87075c1014f378612599279ac63327253bc632a870b26293b369528e9d91a63a6e408886b2c9a0d8274cc19f034a07b42c84e93898a61e2588ce9316222c5a74bc09b055e440274ac47f0c1a321a588cb111d260f1c5854e93a9162c42748c11325c503262b4885f10c620c43e483f501a603241014e8f898e17441fa98030ad10a2e145860d00fa3e541e94e8d899a11c2745c4c30ba216f2744c4292e424c8469c4e879cbe4b146774e85823e188a1e0c4c307813a0e02d81ce9d0301947e94e7f83ca4adc10c4de381b2038c10c45178b8617bc267855c849b158438084f307961a5433192c1283649347ef8de311065d54120824d0a2a145c0ff81f905e64b5a734c1e10341220644085789cc716cc7bc857a9bb71a3c16684d9286d196e32d8dda8b831704b584e498d42520a703c03b05520b8c9d44deb8c1609926dec69729e9056e0ad83132a2533b61e6912499ab1cf425a4a0f851e0d7a503c3830395101629384050ab5276e39f874b2fad26f602b817091bb1a54bda48a38132135c6ff414d829a3b6c1568ef0914313f491c48398d861b048f447b7ad321a2a3ccd835084a398a3aec6a50a1118fe34a86530bf21b3445086108be70e0c0c9837d057a071a22ed24928f90fc68fa933305260da63db818684ff1a8c150868e84cb11a478c42638966044405c425d8dfe57e20a8c6a529bd053e1748e06829b0ad415790d482331cf4aa440db82123dca06ac05d2d89029635b84d90d1d018e24980be802b118c009c6a121b5001e24b8fc8800b001c19480d51d0e61f4002400781aa3a1c12e8e7f002a36f40528005002603dc003827f02320b5c16980631d3a3a247468e91029e08c420f978701b661fc3bb40db86e638d4a0e880d0b4260da06ac2d5000902960028e8d05a63a2416b8e9d05aa3a1c06a80151b7a02947248776814b004c0318e91000a3a3416a8e8730c64832031c0051d1a0b4c74482d71d3a0b54743984f22610016009800500c60294c1f8cd4814b005412e82631cfd018e00280631d22034c12e8e7f002603dc00a8dbd0652029474380db097e12e474e8e9307621f741418e9b30723a3cc32970481b7097473f8013002a36f466a88ab1d05029619480d304ba39fc00980f7002a36f40528e8528a25dd2052c01301be018c74894391d3608a4139864113b5018e12e8e7f0026005425d84c9098e3a5466a8e9d014a3a62002ce8d00c63a1c002984f002a36f44519880800b097473f800508ba0014132877710624c9c12e8e7f03b63a0474680631d0e001c0a683450696054474880db1d0a508c74482311c6a50741b488c481b7004c66a80df01b603640038ced04520fc4747902525a1054612e8e7f03be3a6467691db0a8e61720a6c013000a09943bb932704ba39fc0ed8e811d1a018c74380df04fe477c744920d043e4dfa002ce8d00c63a1c0a6825d1cfe004c07b80151b7a01949758005008a055474283290be5053612e8e7f002603dc06f80151b7a09fc047808d019a000c0088e891d0201dc1b9877725da3b340a640638c7e3a3412e8e7f0026037c00a8dbd04fe018c3ae81db03be075c7408e991d063354132877725b61e6474898451d3a53541948391257a05423ccc01304ba39fc0eb8e8319aa077c74c8e8d0d961b0c5078a0684cb004c12e8e7f03ae3a0c1328cd48ebb097473f8015294236f2031c25d1cfe004c07b80151b7a023c04680cd1d123a0403187dc8c7f00547a145f38452004c22fc0df04e10fc6114942684cb03dc00a863f1b7909760098e8b1d1a0cfc7084013b1220fc4748845f0026136c2f98e988027097474a83f11d2201cc00a8dbd00263a1c140989104fe3a343f38e8904ca186c98292db0eee18fe8398e9684cb3a3422f825d1d2a099473f81df140e3a62132c25d1d2a09941f88e9100263a1cc4880151b7a153c74b8e99085e173c7d88fed1d26214427a8f371bd5117e22f8e89012e097474a83f11d2201cc13f863f01ea0b8c79a463f87e23a4412e8e9509ba3cd222fc25d1d2a09941f88e9100263a1c16a80151b7a0a04c488065011e52443c9861b263e0ff474783a908be50f479a445f802a36f40098e8708163fb21fec047084a616212ec25d07e23a4403984cf04fe053c39a92ca84bb0fc474880151b7a004c74382813122097430d92231d1e011c1fe93c110810ff622f83f11d22133c12e861b08120e641fe8e9304ca4e1c22d445d83ae3a0a12ec3fd1d260fc474884cf04fe01cc22f825d1d1a1f9c74480131d0e088c13282d5002a36f41408007260a1f5c983883f052e) (q (ReplayFast.packedGroup 6 0x2094242831f08aa165c0bb8360890b0c247ad8fd4863f1c0439b882511824c5c1849287130615ccb4b8533063e29ac2428a7083c70c2438087170a4a15cc0f1922f1ee60e34b9a8a511eb6260c4608737250e4c5c4128fd5aaea2bdc1248c6c94a30c24380898311821cdc9438807262e20945288397267644647ea827b2d6e28520f1c3090e0214947b996572d2e260c460873711864a1c4039317104a221c0f18a5194320924b3f41e38ae64cec1cb81771faa164cb5b85af14ae078cae28a50ad2f29b45448fb114a5595e18487011eb6230439b88c3250e4c5c41288872aea31745fa8c5318d64ccc0d59696aaeb0e5c0d5933a88c31cfc2308898aad31c0483052bd8d961b0485c446186fe0e0c230516b8de64af24a7d1630d8645aa230c94f08c21d2cb2487170a4a1d14a0b85c92ea642747109656a82f1494aba4ca195de289c633c13d1391299637f87011581253e23087170e7e48bcbab889880571cfc5328f732e2e16fc2d7837f07064fbc34b802b129e319c3848651282d253e01597170b8e16fc5328383129e3b64285811502be05b24a7c38327de5ccc015971714ca1c7c292837f0e9632842ad8403129d328684e854f26aa55a4224846f07d9253e532871f0a4a156c015973306fe0e0c532871f27de1a5c292874b0e8a01cc1ff894f1942114c1f6805d28760b147e88e16a8771a5458b4ca1ae6601cc01597170b92171c2df83830e9642ac042943b05360b124a7d6f72996491c74c929d2e7a114a015c74506fe0e0c53297170b923284292802b2ea63b6438f909d1c4205b4a29855a80571d141bf838314ca5c5c2e48ca10e3e14943a596f70e925d4c234909d1c42067c4a7803700560afc057868d1b965a641aa57578a4a5d4c234909d0ab61d2c3a48f3d087612aab99ca650e3e14940af855b06fe0e0c9f797172e661cfc7b985bf0b5e1a5cba98695193e321c6568ca70ac24a9ab99c5c90e3e1d14710934f2006180cb5c4ca18a4a180cba98e21269d319e5428ca1178604f46335557aaae4ceab8bca6507060dfc3a59716ae632f5452381fd175d5c9e3a2985d06a95c8e0fe96d6ae2f14949ab909d26015b8635e9540adaf08549d0566da4f20f0aabad6e10b2130160ac8e3097cb2fcc6028b8b14a255d45f25653ac9240cc2df85ed09fa5b82532d3ef0d2e0e0c1bf874b0e7e2992abac13d2cd9548e84e8558a7b316bcaba4a658d2a29946038a8318c62f0464f813d2b42548c65381f72dad29969ec84690a4a16442cb90330b5e05dc5328b93181a29645f69653182d299694c88d30ffa20449998ba1187e545c53253d98a4a31b49898c2917f22ebc09e975302ee4f6499957138e964f6ab82c42f12b15bc634386f698cf2f0c5428c3918ce59b465456e18a4a4d5c84e8556adb71bbc2ad56d9866e0e32945d28b25495b4611e9318863f4cec1cb81d5063d5a6e0d58396ad27561452e567f94e604f4636566d83fa13faa74cbf9182e303452c94e91801599623983e517aa2f24b368bbaacaf232c2ad5653a67604f4b89881698a32e8461f8c4b14ca561c62847aba6660d7c9e787ab26093a6674c85969be333046628bcd1be22de2a1cc1d528714fb634d93ecac9b0754b984e89808e3a229b8c1d726e124de3828936ac931194bb3560f86fe5e6aafcc6952f3157d633397beab97023cbd7514f8222453aa48c5a729213c161408f04ab5b11d4c3d4e9180da3a42142c4bb0509565e07c976eaac30104bcb5403899a500aaa6c1ab2e4555260389726805300d401455458eae5422a89c08b2ec9069e0f481a6a9bf0444bf1529d80da4a72a67c5252be90a8e18c82a2a983135cb6854bf87025b8260ed2a5183952861d895aca18b1c2c86254918e7e5b6aa45c7012c910aee34e82baa2a7040c8a94029804200a2a41c5a52ca551f618a95ca8fdb1a2434784dd0fd9514612a825904565e8aa1fc10f22dd50cea1994b7295d3d160878f44a87303ecc0054218b4a17d439d84aaa83f0abcbc151b9899a6262730c1eb0fcd394637694c08f331e64c1a841d082a103c72a47998f32394421484211cc139468dc842f1ca11e663cc91baa837111c2229480a8170b9413b53dd8df6222c444887d11621c9436a8611077615029e1c6a90ee14f0635283752ac257829d2c5b325f1147e28f9650a72f1a9ca67539383fa5c3a9bfc3e10a814dce7e88376a6c31bf4988534b8e1e4d0e354889328c14ca60c09656a5831c6c2019544a4bf159492f51d38d4a4d32400c6990ed51e663cc91d28fa319cc90343c3827a06ca186c5f5244205b2127c61310024b02099c27b043a01a415a804b01161f5c1e187850fa21d7c96a9499049e0c3434b8133250d4c5638d855aa6271a5453952f3acfe11b407a92eb8b925ac296cc6fd0dfe323296bc7030e2e38b437b412b82560c72965c68f0d120b8c35b489d913a1b32964c6a90c7d4b1e047932891af5f6c80146298d5252ac46b8628a58b0a9c11d52c186120c9295ec34f06a20b940a952b7861e3f9273bc2231ced4a4e2d79478a50717e46765249a5260cba906c5630d2a2dca8edcaab2f6a2dca857c70d16ab1bec9a54aa5a15e2d5c55285cd16aa60aa8c1c695170144c64f78832a1e709247f650d58d521bfc86a4b5596ae158c8578aa505fe2ad2552caa50ce62d5417f8aa6954b) (ReplayFast.packedGroup 6 0xe343a585f503ee17b42d781a30eca1f7495392348fbb5c3c5c28bf10e123c3435e956c8ecb07dc3b2970f254e296c60a818120a51d963b292a717f91d964ec9419305a3e3a053c7a7260e0a4a000c37f00560e0c4ed81a30002029c825876505aa414c19e90368ecb0dfc015838313b6068c00080a702be3f14194874b0e7e0aac3b28e0b02d617c48108f552292414c75e971909d629423b2c37f00560e0c4ed81a30002029c0af8fc50652040c829833d206e22ac14090210fba3b640ef906a814f0dfc015838313b6068c000838d20a5000639f874b014e603c6ea85f11a5605dc015837f0eca37d42ae923f1a82133c07692e300020e426fac15f071935066ea855d099e4b8c3a4923f08aa1a3a3b2c73f0e96029cc078dd50be234ac2e6802b235e07743b28ff70aba48fc9e780ed0f5e469440d8577098616f23b2c16722c903b639f874925ee0ec42f5950905361a2c35a8fc2814f029c0768ef90bca03b41c1873f1a8205d2076c5e501da01d405385cd0eca37d40b64e158f524f3a6fac37f02be0e347c7476580ea0e0c1bf804302da057c2a7838d212e04043b287c9263e01e478191a129be104c8cd476583aa06aca5d40ed81da1794053837f0f921ea49e7876502be05a41c68e4c8ecb0e0c39f8df51a823aa2076c5cd0bca029c3b280ed1c2a07540d58e949c2b38540b48fcc81db029c2f285cd07061cfc0a581db02da35040bb8ed101da3a526a0d0ab29064fda3b2c02b1a824f3c3d492570f921d9400282bf05823df410f8f6c8ecb35040ed812300ce3d943b28e95820e080a3b2c08d02ee0e0c07697190582537c7d58f6d0eca3e6a053c5e50b9a0dfc3a5873f05563a5405381ad03aa50e400687c9009201043d493cf1a833d040b48de0814f17942d780a71ee60e3484b40a786b2057c7e693cf0f4e1ecc3c292c31f9a076c0918d41013605dc0768f65061a061ca5780492142144c053848308f6484a7c2c71f25be4f8274ac2ab211606b40ea800d00923e126bcc0f91f412a360ed8ff694a340847e2905d28fe41ba467c40b00f506ce0d987bd0f7249dc93f94e28da718b479e44ed83ee5baa0bec10702f90c46408836106c60c44149448ba8b623920bec36106be060c10f8d7880570dfc1c1817d091613b439f874b13b253ecb14909d02ee16fc819802b0a4a1d24c0796530ab24c042f68d2b0be2375491f819f0e364bd40fb8023053602ec34582c50d4e08f43698c7114ee233c5d946d38da629d499a8a728da71b4ca7a88cf122719845d748cfa76e0f0a369d7c517e913b639f874b06fe122c1c19629213a16fc81985250e9215642f685f11baa48fc38392f503ee0a6c34586a728bd122eb8986d30e3e1c1c0be837f070600ac15588cf29f613b4245891314ee299c7d88a5a9227244c2b194e0922741cc536448b8e962224460881f262e560498885af26ae05dc245933b29c2158c61144eda9f6244cac08a4909da158c5204913976653842b18ba8919f05f4369871b119e2f64ba18bd6919f1b4c38f837f070600acb3e88cf14c63d6c61e48cf8da61c7c1bf967d02fa0e0c015871b119e3d6c54c8a9714ae40a451148cf8da61c7c0be871b197632e46059029163d1b4e36988cf27de1d2c292859302fa0e0c01582ab29f61dac93b891314a248d2489c37f070600ac0be85af29f63a544898a8d1fc6580a489c37f07061494015817d0b5e0aac2b989131d2a53ec44488d32532580c988870f1fc62a7c52d94f120c3057c3ca4fe3a9f607f4361928e9d2b53ec3b5927719762f6462796ff1531244ea7d88c1262e3a549418fd52c064c4436b86d906be0b6c4898cbb17b255ac54c4913811a222444190612b9e5d540fc81ff12262a349c68fe325ce5532941d4fb0ed62f9693b8a50919f1d2c29286d30b2616bc015930e8da700ac5f286fb0da616bc46750d7a54a4d6499d4be586fe0e0c36985af02ee05f401582ab17c93f564609311262e1b641b04be5a7de2f9274acc4f246a299c5d181fd2ad12f96a7d88891182230c46993170f8229ac627923514ce2e8caea8c4294d74d6c1b04a51b05a4cf45d946d387060dfc84e86cf8a4a156229dd39b058914de8b1916921ae3a5477944eda9c22922245c48b26762fc2245d333246a4a3453344858cc25982230c701027a540c53341e39b4a4cea0bec38306fe05f438b85252c5216fca91417d86fe0e0c230802b02fa078c18fcb9905fe2ae20f1c37f070600ac230817d0e7e078c18f870106fe1d2c9ed802b0e6e2094611928d18790c7e39f874b27b605f40f18f73027a1c0439b88c31eb6201442d83072cfa55e45f283cd2ab9078e3808a5d11ee298c46091fd100e3dcc5258307253256d49368a170b6a16dc99c82612b7105f639f874b0e8a4f6c0f1817d148a23ac5208a3f0dfe33cc99c88c111862024469931710b63dcc51d830f25321c44aa091f5066216d42e882db0a6e19320bec31f090a1bfc6798809103e234c4609317072e07f44b78f7317220c3c94c97c526661c448fa833109960b6c0be864c890b2f1c0fe83972672207c40e86cf0da620448fe875327b20d8218fcba7175a2ea437f888b10fa0c7c5d2922f11322ebc5d8865125050c7e67988830dfe0f1c27685610a7617740d8848a83c74f6c0f183090e024f6c2928f731306230439b9287262e)))) (q (q (ReplayFast.packedGroup 6 0x4b2a09cc74b0e7e17c42f68a6f184a2eac184813918f2159462a95090ad504e609e8c250e2e5d34a698f7302ce05ac1c696ff0aba1564401843b0a22375c42d8c55085214e201ac00102f61cfc7b9813900560e0c01a818318f229bc6348bab0aca0c2462a84fd0ad7317c28dc6971eb5060e01a873f02f63dcc2d783830306144c6388e0b14d9060e01a873f02f63dcca7d85af07061d240c18c71175229b43848309030215ec436887310e2225c40c88d90bee4b74a42828f2d7d060e01a873f02f63dcca7d837f0b8a03ac0af871f030604e2240ca770aca29a20c1c5af00020e0c0c184810aca29dc99485198d2a320a240c38314d24ca41b3c69518b1060e01585c30b8a16bc27e8353030608fe34b869518c5060e1c1874911124ca44698a7711fa5214281829b204500d639f817b1ee60dfc00081390b5e0aac91a8c230aca307c27e8c210d2e00d20bdc13900560dfc2d7800107061d24155817b06b2060c52e8be1173230946118e510e221c0418385130ff647f493f86e10af21d3c22a85f70d4e1a220c1c5cd030608fc5c38bf717ea04f40c08513207a4cf211fc721090231a44df8ba913762bdc2b5818110c20d9c98c851b0a32091c11f875e890308145d5813d2e2108160c0851306cd060e5378a4d147e29b438085130e220c3c3a98fe511a6204443591f50c0215e20bdc5af0e7e17141c685e5034617348038183246a29745f08b99184639443848307027a4a1c3fd817b2945060e0c1899f18f231a45fb8bab027a39e20c1ca6f149a4114842830f0306081481881b39c2a1f2209cc73f06fe06cc1c6874b0bea07dc2d7802b07061d2415586c517fa534c0b3816b027229745cc8c251846394409e85130ff6200c93f87c110b615e40dc853908aa026c23d9241184104e61558383005600043a5873f0bea07dc1bf85c5071a068c2d785cd0e9204e453788fb149a28fc47c8a6d14323a542898701026e04fc24091f510d218042bc886d24ee48f44c4c24914e521a638892b68c031154147898889031c44409881724ee202ca458871247a5e4c2bc823f04920e9c3004367a9864cca09cc48118d22ea42b58e950302219409c90511c021df41b344819d2a14c409e8bab0302097443490511c021204b824e959e9a3e3479c8dd7279e10bcc2b87ae97fb48d453b8bb318f231c45fe818107864cdc99946c58b5e1b14a464e5197c2545c5cc46c58c5a16bc8b186c5261d18b6390835883671d2c39f85f503ee00ac1bf85af07060aac7b981b3291a3944316866d15c139463368a188c5b18b45d58e0b83023b32316d2a511a6204499d862d030231a20d9d23514ee2ecc63c982d030206ca546c6f10de638c4301860b0262102401e80b507be2282525c68f0d1a1bcc4d2c2e724a918b6184813d1eb64cf495187fb02f747f435c9484806b4c3c91a400187060dfc39f82ab13b605ec7b980eb006a000491a8b9913b25a4c611400186fe0e0c01589db00021cfc3a585ed02f63dcc07580350b5e2764953832a86a717ac1db855a86573e545d98c79305a122a075c15f0e3e01c403980eb0ab60e4437a9254806b276c39f874b000217b42fa817b06fe00ac1c181a306a6057c0fb85af006a05ac3168391065518b60bd8353006a1d2c39f80010bea05ac4ed85ed06fe00ac1c181a302be0ca40fb85af149618b49cd8a8c8c5b276c000874b0e7e17b42d785f503ee05ec0af835306fe00ac1c1803502d62694525862c9bc31bcc345462d8e961cfc2fa816b13b6068c0af83290c5a4f34546d053234e3e3c7fb8e4d151a4462316c73f0e9617b42a385f502d63dcc0af871f065207dc2d7874505d60cdc1cb86f7103a47f43168d418d821d52316c62d1cf644dc836900f1f7a4794546c10500860a04992462d8c5a19d2525c02b06fe0e0c0d182e5065526960bd815f0e7e3dcc38f855b0dea269492a826f2f1219d48d849a582f6057c71889db06fe1d249cd9026806b276c39f874b000217b42fa85c3042e05ec1bf815f0e3e05c401a86d31157156c3b2d6f305ca3942369c6d3004e0ffc04346d382be0dfc36989bd01060154b5c826f0a760d3201ac15f0e3e085c1c880f52de64bf401a87350ab661bc8d846d381ca5a747c2435382f6057c39f8f73065200ac1bf874b000217b42d7838313b6068c15589d90da60d4c45586a70eca469a455c8ab1e1a2e8c4d0c13d188522ae7868a668ecb1b0c8d9435387224e6c16882e505d20d4ca16906286a7047c3b2900b22ae44cc17f83528ecb1d9436190108ecb02340ed93cf0f4e4c1c3b284bf02164b3a3b2d15d285e44e2369c15f1eaa3d047d98f8f07220b44174810b2e0212fc7df417b8e961cfc00085f5042e07dc2f685c30b5e0dfc015838313b6068c155838d0eca5d34a69816702d627640bd86d31f1e5c3c3eecb85149604f45f346d38b5e0cae7c7839720a6469c7fb8e4d103e2074046811f151a041440891fd0eaa1d4c25f86d9259e0b6c1af417b834605ec1958a4d170e2fdc5fa813d09150cae82991a71f1e393402181050e220c3c81887530246076c9e788d311aa495c408880b0efa4e041af832f00ee5f648d0828f05b209f48cd914b0da61d6c19590e702ff017c9e5417b8346308c52e89a1134a2e64612813d01ea3d546f08f411f664eb4168817f02f60caa3b2c73f13b6) (q (ReplayFast.packedGroup 6 0x295447988ef14b6294c38492a50a2604dc09f88d311aa236c44b87fd102221ac41283210af20e5c1d3817c82f31cfc3a587490be207dc0bc89d929f605ec1238a5b2ff21c24a2f86b92671091e09e8c0903070604a96417b93b253ec3a5873f0be207dc5cb8b8d0aca2e24a84926b171505e627f8b8f14762e5c0c092a90e121ee48fe927f262e1d441b083630d4e1b7c147857f08aa1a32053d4d32e9a1c5c0c1802b0e961cfc3a480a70b5e17b469589af03c6276c21d8559247e149c0bd40a793b20dfc01a8383055605e494c871111a62354408880b048e0c3c50091f5266640c416a8223014e4f3a123d29911a61ff417f8ae7142e545c55c417986fe03ac01a802b070605e43ee8247171e28ec5c681810a2615ec43988711032236453542478612091c5298c0903020d8415fc817103221c446d929f0af5091e09e82ff142905e61bf80eb00561d240bc8be9170a2f9c289962b048e1fec42a83270a72183c5f64247a3fa49fc3aa87530af21a9c387845521b62fba0bcc0eb070605e45468a3a82f30dfc075838d00560e0c7c885c503463d3404680350e961cfc0c08b8f131613fc99e81f703f6257c3fd85f52e320afc16094df23fa3e2c7bb8f671f121d5456b84c5073a0b6c123821f02f1060e075803500560e0c1bf94a9071a0c34a3782fd11e225e44ad898d0306261a17ecdd50b5e01bc03682fd2e1d0c36186848180de29a21dac1f72e1d0c361ac80eb93b20c3439f8f73076a00d401583830e9203ac2d78481072e53ec48a81ab1faa25dcb35813d05fe2c924bbc6c729192456a7d853b291a1b0436396028a770bfc5144481903e207440891fd0eaa4a943a98a6b0d4e1c3c0768a93274e2a7a076c181122903ae1da803506fe276c075873f1ee60c340af802b07061d2c3a485ed1a5617c49da855d247e07dc29384cf01da14ec2408915030254b44bb87ec922b32d409e8bd28a771d2c39f815f247e15746958f7313b61d2429d89150fd914ee39f874b0bda057c2ae84cf276a149c2f881f7247e34ac4ed84818e1212047e1945f2ff21a9c39a80f50ca209bcb3344818e7e3dcc20197892df90c361bf89db183e1cfc7b985af0706057c1da871f18aa2704240830d0dea5b642ad8c5d02da348c7c9448181ca1cd41c8948d13022452186c383005600d41da873f1ee6307c2d7874b06fe00044ed8c5518a617d40d1815f18ba5234186848102da14ec21e89a48a770dfc0b68f93022a4fdc9c7853a934b17342059483089e15bc8558863000a3d5c3e4943889030dfc4ed80eb0b86057c39f8f7300561d14240867b0cea38c4281964513493176a09830906461fec8fe8d4098ab0ed401a8c1f0e7e3dcc2d7802b070607dc629c4ff072e207c40e87bb23fa4a945fe4c1f80560e0c39f8f73076a00d43a585f103ee13fc1cb881f10421eec4598bfd28264d125fecbd325522922546d33d0ff647f43aa86bd2c55292e14797c293630bfc56043b58e7e3dcc1da49af83c61572240c7450a8e10ec6f688ca876b0dfc1da89b109021a544d744818e6a53d21dac15f06fe276c24080eb0e961cfc1da85f50b8605b408a80f50e961cfc2fa811502be1c7c01583830e920a6c525868f2e320d4c1629483271d292e0af87450de638c4301945293771984a5a49a58d6a26921dac9db06fe03ac10b83b482af1bcc0ab46d38d2a1a5c61b43b593b612042e180f502be0dfc38f802b076a156c71886f50a4e1b4c4d2c29b1bc91b4e9e689a4876b0dfc24089db0706170c07a815f0056068c3a486d3076a0a6c54685eb0d1a4f34525499f8cea385a369c4810a8e276c1c185c302be3b6438f802b0e8a1d2437b86d30fda1c7c1a983b128025a741ef80b524711b4e24089db0b8603d414d86b52f85120601589db0da61d2c39f87490bda34ac6ea81e3247e12042ae48ab8e3e22aa369c71f06fe276c0af89bb14d2267c37a97470ab6170c07a86d302e129a603681709383057c0b749bb8e961cfc10b85f5022a05ca4cfd3d726a64ab2489d38310d25a7247ec709294523e6b5c8e30806b276401a413982722eca434c3a92f5104e648994f50d2a2eba01ac139175200d4ba686c58ca231b457b86018d2a43ca0f1c1670be100d61bf8139184600ac634838314da060401a874b0e7e17c44ed81a303c615740b38df52089078e09c80350e961cfc2f6837f005631a45d4838314da078c6298c71184606043358601119a2fd2300c139006a1cfc3a585ed1a56375401589c113b61d240af923f090303b43f641e39846060438084fd18ba1a5c0f14139805600d43a5873f0be217b46ea8d2b0e8a1d244ed81390e2e5d34a6981670aba5d1c91f843b200605ee076946d0d1104e61bf83830056000401a81390e961cfc2f881f7055605ec2408601246a2eccc1692a90f7a49dcb7f46018aca307c5d284fb830204f4b364183830204f47a6417b86fe0e0c01580350e961cfc2f881f71a5617b43a482ab2a1213ec0bd815f02ce094c0b28f1517fa060cac583b70ad71ad486d41838e7e1d2c00085ed0be213ec695837f070600ac09c817b0306115490d8e2d0bd6113c2aa86510e0e1c9428988b1115e1ff443591fd0afe5eec0c08e5083070dfc1298f1505361d24965868d2a6635ec21d8e4116025d0c57f417b8e7e1d2c2f684fb0aba48fc20185eb0e92) (ReplayFast.packedGroup 6 0x2f1c28981810df649fc98b91e30af64ccc22a85af17220c4445887bb111206dc04d847d21062efa188c4ed0622550a276c721176e13b2188c403062115fe5e68bc70a26060439086fb077614e442a885d10b649fc3e188c323c615ec0db845508fa16bc04d8bbf096215fc0d28f55176e15944ac84431ba115fe2948159244913b6af4872886232f54ab88bd683f7081401583830e4200d41888bab03fa07ec27685af18a513b628e97a1171e1fdc1cb814b10421564459871b17a255c45e741fb840a00ac1888bab03fa00040fd96d6862316cc705820580020e0c3a58a45040a158c9ed8a40840b0e0c0158a4300020c420fcd2212eb500d60fc803500021c84b898bb700560e0c27682050afe2f1a276cbab0ea62f32102c0010e425c4c0fc8035176e0e0c102831189da2912102c0010e425c4c0fc8035176e08145dc8ac50ce21ca445888571e220f2c5ea4205840a060400087212e2607e401a8bb72bd61ca4458817990d626d201ac1792e260004015838303f20814155878b006a07ee5e68563178900d60fd8563148200d470541fb975a25bc5228ac512d6060470585af0b7616e4aa1840317ae197c1c793452ff21ac445881fb0fc60c423c5c17902be5c4c00081f9040a00ac1c1837f0f162f1c5d68a45179a0604b6b92a727421c9c0fb85af11621a9c9da881110d614a41b191e3034a0b6c22a8a508f1707e4015838309da2eac3a9d723148515fe2768bc482f307e40bc838314765c4c5c6802b171e00045c38b9103fa08140c085630a26398a0fcc1f9040a00041c1857f0a5e60bc09e967f1432199c12495248aff1d2c9ed81f918da1a54bda8af683f3081437d800100561d2c9ed81f9027a15fc3a982fd030232c4bda8b1c8eeb1a54606475380560004102874b27b607e409e857f08c21a54658457f996e237458f45798e16197c3924575a1be09ec88641f983f21d2c9ed820500560e0c2ba85630eea287c2bc85b3150d15e6144948c8aeb08140008383144657d454a41f9840a0c2437d800100560e0c15581f90af2243438496d7254e4e842dc891f2aae075445888110aea0d7c11082d3020e4b1a2bcc3830056000410284ed03f30c244838909151e5b5c95393a10b6a555c0fc81ff1162047c0c3881125ce5eb41af44ed8b664a9a230c1fd03050bf64c1873718b608f43e1828f058a026c92142158d921772102c74b27b60dfc10282150df6540c5d0420586fe0e0c10a80010e4208142308c50840b0dfc1c1874b02fa0dfc10242158e960dfc1c1817d00024f6c17e820585fe2b9a0bcc00107060dfc0bc8205042a0bf62b18a63027a2e7a10ac2050e960dfc1c1817902fa000410a813d2aa62e7a10ac52f00560dfc1c180010e42298c5308a3d276247dca39860f18a108163a5837f070605e410293db14bd08163a5837f070605e40be870d000200ac9ed8c3d187607f410287250b661bec36586c7251d08160bc800106fe0e0c3a5817d187a07f410a417d94ba2e6409e93db184505e638686fb00020e0c0bc817d305e540c9698205027a2eba102c383262505f6000802b070605e43a593db18d631a453685b31c1505e6187870d0556029c40891f5266605e41cb87f710424f3c40587a7065e4c1c0bdc2d90f1505e6187870d014e1bec444872102f20cc43b988bb0d8e1c920bcc1f70652052c075c35902dd029e187870d0df620244589245065e0cc439286590d8e36943d54035978e16cc5e2400180560e0c1bf82ab000200d407580a702f205f417e89d929f605ec10243b5a5da128a0bdc57f0e961cfc444817b03ee17c42d7897682f71c340bd945e874f16bc1da430d89b211c2102c9d929f61cfc3a5838d0e92276c0d1830d17a629244ba8bcb0e2204ec0c082050a664ccc2d785bb0b72413440c85ed2436537c46d8737209e3ad43a8847d01fa0b5c468430da9f60c3c388830d072e54b4b87881f103a03b440891fd152647d42ba828f1e610c3618785cd03ee17c42d792992062234c08381d7094620443d493330f9203b410142fd82f200d40be830f0e7e1d2c053802b07060bf418683230ff647f4403931723ea4ccc3f9871109fe1d4494c96b709960b6cb59430d97a629240c09333102e20643e088db17fa13b494c42fd82f200d40be830f00561cfc3a580a707061c3417e8579074e0c340fb839728be314c3fb88210b5e052c405855d065e100c30f866117b50c36386830f0be216bc95288d51166202c9228659061915fe3a5873f103e234c1cb84ed254915e638697390e4a07dc45785f123fa16bc95243a782f205f417e95ea861b0c3c46988d51022202c19787ab06610bf6386830f130a0c8ca5187fb100a201c98b88bb2be6491432c87aa82fb029c1bf817d01d60e341ac8f7e82fb0dfc01a80a702f20e0c4ec94fb0e22091c0be8751071e0b0646982bf8d8e22220bec17d0b5e1b04a46417d8e961cfc2f8817d03ee4ce2123cba31342299a0bec74b0e7e17c40fb817b8d725ce20bcc03501d60dfc1c1802b0002029c0bc8b8517e21cfc3a587090e0205ec2f881f7225e5fe499c86b90ea105ee01a80eb06fe0e0c0158001014e05e45f885af12ee4c3a0bcc1790b5e05f40bd928b14b630540c082bf267505ee0be85cd13b205ea0becb8f1476382c5cb417b82f604f41238c0f0356435a0bdc30929f6))) (q (ReplayFast.packedGroup 6 0xc4644c86510c022a2a127c17900560e0c127825d85fe2882127c1b70e960dfc07693db02f200ac1278c3b19662c740fe873f1ee60974604424f836e05e40fe802b06fe07ec127876f2dfd093e17f8ae8836f00ac00083830e7e1d2c1bf80ed27b607ec0db8cc3188a2c9c5478caf2dfe1fec40397951ee630420dbc73f0e964f6c0db8a63187a313409e8f732cfa2fac19187fb15d6201cb3c41b78e7e06dc5448a970a26093c7b98a57267a288c3fd88072f29093e487890d06121c0409f81371ee6295c3898a232f2a20243fe8811115256248fa85ff0bfa1d843f29422836f1cfc0c0817d19723dcc605933b10262c7c405979482fb060418896fe82f307ec076800107060dfc3a58179184e29c463e93db18d604f463d85f915f6092432b8695049d05e60bc802b0e7e1d2c1bf838301da00d463c93db18d2309463b8a6f03f62be47b98bf70e265bfc3fd88072f2505e639f874b006a05e49ed8f950e960dfc1c180ed02f205f49ed8c23030231bc0fd8bf50e264cec409880b2f262bda0bed3db14d905e6289838303f603b41bf873f02f205f438b87310ca211dc19581b688ef30ac7b98be118520c1c38985188657060427d96ff0ba258fc3fd417d8a5e00d4000802b07060aac91a8a7703025a246f98be510d905e60fd80ed006a00ac1c1837f055605e40be9235030229da0bec2ab06fe0e0c015803501da07ec0bc873f0e9605f40c08f73149a29d438983090a261464539417d9ee605f20bcc52f0e961cfc0bc880908ee3dcc195923488ef05f4184848b027a29d45268713250a28620beca5d02fa394417ec47711c907ee076802b06fe1d2c39f81fb27b60bf45d48bab17622e642898f73170e0c3c3898baf0a331a5487f42fd86fe07ec000802b05fa1cfc17f8f73156e2b145618ab903fa06043c543678dfa41f217ec38306cd0976a26979483f700040158383006a0dfc3a581fb174629245e9818117662f640fe82fd1106176c27984f1177a2f0c1ee8bcb04ba1a545ee42fd974629245e9818110d637cc9ed8bca83f7000401a802b17a616cc5ec40ed806a000401582fd01da2f645e985b3006a0bf41bf80ed174607ec0158bd303022ecc0008bd903fa3a6ca15424783da068a076c03505fa0aac076923503f600ac63c8181000231fc28c82468d8b4a049d94247855648d43808c5b11820a3cb1986a72f8503b60768001006a00ac17e81fb06fe091c2ddc2ff15e1091e99e87fb0ffa4c5c40f933b03024a3466240ed800200d41c1802b05fa07ec1bf874b027a0c7c0fe9713048e03b4a96431fa7b632ea17ec7e3063e07ec3a9874b0e7e0bf42dd813d27b61b1444c42fd8ea607ec3f18181063e000417e877524f253aa3bac1810e021cfc7b9933d0ff649dc98b93330fee305a17ec75303f61f8c0c0831f00021d2c09e93db05fa2c7cbfe8cb685fb1d2c9ed831f03f604f43a987e303021c0439f81fd1ee60bf43c587748fc70c7c38d837f0e7e1cc432887e31852180457047e38e7e1c6c3988651063e00041bf87e315d6180462547e38e7e0c7c0fd8753245e0dfc0fe870105fe2bb4571869509e616cc947431f86fe0c7c3a981fb03021cfc91780010fc62ee45d281fd0f163dcc5c447e38ea607ec00087e3175e0e0c00081fb0e7e1d4c0c087e32e621e2c7b98b928fc71d2c3f1880f040a5a32407cbad0ac24f6c5d447e383021d2c3f18bad27b62ea41e585b32c291fde34a876a8fc70bfc0c0873f158a07f43c58f73156d1e2e40793328ea700ac39f875317562be444c86510c0231d23a9c1fb000200ac29d875305fe2c9a3a9c6710e530bfc59446718e0218be34a95808a772f3423ecbcf040b1a5437e958083f71cfc1c18001006a07ec10282ff1445081639f8383006a07ec102836785fe284a102c73f070600d40fd82050a75093634a8a9c840b1cfc3a58383006a07ec91782ff040908563008a58840b286c47188e1144a09349ed8a1e83f728fc53b88990ca206de50c931321e629ca074c70d294500d60fd8205006a4a8c335874b27b607ec01a820501d24cf440187c1042a00ac1c183672abe06da1b3c03503f608541c1957f040a0c249438695151506deabf933d0ffa207c9468a8681d308540fd8205061200d4943957f06ce03a434a8c6c81d307ec01a8205267a201445d87fb262e0004015838306124a1c3a5854507c20f7407481b70c5e11f45398c7503020d8223ec69b2ae226e46328603122506de99e88030f821fec93f8309250e0e0c3868ed70d2a29cc63a8c6303024aa40db85d108fa15f2317cbf90d362fca10ac1fb040a00d4000802b0706085454a8cc10b77060431743118ff64c5c99d42158d2a07ec10280351391081610a851d06fe00041028311186219ac2768c4a8aff1bec7d344ed8d2a4f72188c51d07ba1b4c625866127b908560fd837f0002081401a8c3d042a1a5462542158df622243b588b124ee2164ac78c4a840b0dfcb89803503f60e0c0008215040a158c3908ae711ba3142102c38306fe54a41028a5e842b5c4c1bf81fb006a55fc6114205a9fa1b1c0fe94fd0e5222e4443821483f700d4000802b06fe1d2c10281fb173e2e645ce831127b62e6a188c1fd0ac64df49f841fb80021bec0fd831111821a545ea431185561d243a5837f070600ac0008035040a07ecb89857f179a) (q (ReplayFast.packedGroup 6 0xf344a04803ac3a5a8a1e9c53300a20f4a3f8c5af0fe217447e747f1a016174c7e6478b8a5a1e2a3f1c7950a4e54d23dec2130b4e281a3c5c52b00791dd636191908edf51a42ae47698d4a228222bc049035e115a0f1c59b0eae1494a6987170b7e078c2ac47538ad64b2a389c27f09b24c8a383c05b04b1195eaa696ed042918e6351860b053e1a2a309c07b2ac2010c00245ff86fe0a849dc45fd8e02574a2ddc43f30de18dc01d863901be09ca29bd23f2ccd129604b87f0891702349af447783d60dc4710445f88324a42175c0dd01e21432151cab115560f2c55342578e0a3a9211dc8f9247d07ee29285bb08ee1a2c3488e490d261cec3a087470e921a8c0fd8257047509d62b2856316c5095e328806d004a5b2429282570e364ac4a8797c7087e401c9ed808702d605a425295dd0aae16bc2fa865684af19d433b8717200e093e21f92e484771a2c3a0852503f6392439d869108da1d1c44c8257047603742e4980f0b26142c0f59789236e1b0c8d5423b88ee14942dd86910d161cec3a0846d03f601b401296c904ae22643499789047610249f7808704ea155c2ad85af0e0e5e24a46824e84eb05a47089168847711dc29285bb0d223924345873b0e821d1c3a486a308da07ec03680252d92095c13a88992dde02149f782eb02ca074412a823b05463884b1493570a9e122a175c4770a4a16ec34586911c921a8c23681fb27de01b404280f50e7622643a082572f121d1c3a480252d9209d4b77869308be05ac12a823b2e8e16342df82eb029a4384126871320d9117e23b85250b761a2c0fd873b0e8201b444c80252d9203aa188c5ff216e173c8f64275913200dcb778525256208cc13a978904ee03bc17283770622067c9ed85fc862307440b5916884eb009404380df04ed095eb33871b256107ee348846d0d161a8c3a487411c9214942dd847703f609d437b93ef0a32095c9c296670806117c292806d01020c449da826f1dcd0c4699585252f7a09c407785370b1a0c4229bc0810a125bbcba381690a6e457a22fc06d2d920da622f8086862301b4011808101ea09bc172837b0639095e23b85250b761a2c3488e490d4611b40fd827527de1cec44c96ef0d26095c04180570812196c2ad855502be16bc0a6831084af11dc29285bb0d161d043488e490d4611b40fd827527de1bdc39d88992dde1d1c349806d007a5b2409693570b5e5e2412b8311983a52344698cf316ed09d639d87470d260da49f7851911321c6c32d871f0a4a09d4188858d0aae05a412a90e1162245d2188c70726ae16bc18843698e8e01b40428083007a0da407a861302b21c7c3778525026206741c6471395662abc86a8aaa8c271c6c38f827505d517fe2e891ec8bfb1c6cb1493570a9a122a1b4c1990b924d5a0fdc1fb068b1c6c38b867483f71944724868b0d465bbc39d869108da1d243a387410d2614942dd847700da1bdc2ff85fd27de07ec1a2962926ae16bc2e487130ab661bc3a996c905d6073c07a81130ed20da43098905148d1da61b486132e6240623a9c06d01020bac07a471382d2401c33d43458a4a1634ba3855502d261bc80397c683f7392429285fd27de1d0437b86a32dde1d243a3834506e21634ba3941702ca07ea1a2c5250bfe1d1c9ab81f30b5e58a439d85250e821bdc1a285fd0d461d243498e490e250d161a28f732f8d1c4e282865100da19ec80383c302d61da432bc3690c2659945e046138e0258b4a7443698dfa4c441b4876b0daa1c4458888911676184a2ffc6770bfb01b4041843f2e9600f22ddc0992dee1d1c34642578556095c0a6424fac6e093a28cc05907d9122e042850b010619d4b2f424d82ee58a412644778c1211bc348424d849a044c18fc1e504310c46a7d9310849f4d8465f424d82ee093c03681130b420c4418f8099049a1bcc375816b03ca01b408980f505ca05941a8964b071909360bb806d0226093c18f85a1062202640a78fd3049a1a2a230c6c123cd0f0e1c695e113a50cae5c1865317010c7e2d081e50b2e1bc434882e91c550c46073846d0b2a165c6e586f10d21093e2d0811300da025c748846d0b2a165c6e586f11c921a24126c7490d461da4afb41fb83f6071a10ac043020201da0fdd449034d06de04782d30f25060e5528b7082fb44bca5541798962475c25540ed8492199479b404d8d2e230201ac66521e500ae14f860b047500060268383006a00040768a9f03f600ac54e8a290cae43ca015c04d070600d41268001800200d4015804d03f60dfc0bc8c4f0e960c7c0be8cc482f300d4015804d02f2060c17f8b2c8307060c0c08179006a01341bf85ba830707ec0c1817903fa00d4015804d06fe0f0c3de87b924ee49fc4da96ff1891060eb89817903fa00d4015804d03f60dfc65a8183188501360bc81fb01da0dfc3a5873f05564f6c0db824f042a07f4026831118822b9c7b98be7060e1c4c1308323a4920e5a188c1fb02f206dc1278461042901360fe84fb027a144c0fe87010622200c40287c110b61cdc0dc83c311ca14e404d80fd02ee15840268483200e028c4ac87870f524f3c191816702d6373a191c8df02d2374a188c13d13d20c9c7b98acd0492557210ac24f02f20e0c39f874b01da4f6c0fd8f73113219441888323042a2852188c311143d0c8e183851305fe289c38985191449) (ReplayFast.packedGroup 6 0x51c252bc01f25ed035600f80d494ab007ca134a53803e5cf20a7c01f029d294600f95e6949b007cb574a47803e4cba522c01f2be1285e00f92f493b7007ca5f49d5803e54fa4e8c01f2d89273600f96c889f3007c27c49bb803e5a724dcc01f2ce913de00f84f6936b007caf049b3803e4b8a3f3c01f0fcd269600f9180841b007c10649a1803e372a07ac01f01e9140e00f8502807b007c01e4521803e14824cfc01f23f1267631e93228c031994300499b9fbe1b5c9694995919a5ce40bb82fb03ee281c5b2498fa9de32524c6c383016e5a040e784552bad262e30196f8930f1a5463349818f6a1e7c0a049798cc230ca4bbc6a5016e0b324bac2ff161525be3308c0292db473c8e0857720ad0dd61bf837492d70a84ae1827e92b7256c1b9975292bf137c9cf495b8d4211a4132868d0c061dea4a0d3d3259a1bc42cf846904ca40242ca493d803e1e2cba0803c92731bdc31ec01f0c7924cebea8c8e924b052c3674921867a0b7a48fc26d2cb9241e384890692371bd4b6d491584f63362489c5b3268d155e130865d23fd1206351868a80e705dc9994071a5b61ddcc20406f89760fd2036c57308e100be2b98186805b38c4325401f890201cc036806f06ae00bc2ab801f127a24cc49c86950cea593c872401f805a007c240806f04b2155c1ab807100da267a486c6591b79155e2ab82ff121923a644787fd2ffe23a2486c48100de0d5c49e871d00e601c43019204920f1a543308b54805f155c01782ff124903a618380e891f30e0c05b862d8d4a0b3a037c06f0c592216062807880df37bc0fb855700e601bc2ae85af2e1d18b6442862d133a23e44ad462d8c5a120247cd74d123619443008994910b37bc4b6807300de07dc6ea8e3129b616bc4c39465133a4d1c2b1870b0bb2266c44294b1116654aa477c69b0bf2492a3adc5f92c01161672486f127a5155e2c2807300de375471885af28d6155cb86463b850e38ba2c2c9b300e601bc6ea8e310b5e155c4ea974d0eae48bc328892113a24d2c4e645578aae54dc4e8455780e601c4a58950f0ca24e5a203c2a706f90dd615093d506f61bcc18981f326624c8a1a4c6fd2a3d0ace37b83752efd0a8e37986ef0dea192c900964084eb1a2434782e32efd08e627984f1185d08ce23c88a683f756fc5a340818102263a0aac155035e06b47b14155800a06ac767414d812a53e2040cec5036206ac7564021829a09bc19493f7010219042dd806d03f60d24119811303ca021c9038021120a03d425b84cf09b6465477d8f871fde08e48c982d7011604740ef8154847303f40858ef683f707ec119c081138205320fdc14d04de02040368113010e00842038dff2de905369fb85bb09ca0b7c4778081240e24140a682c51f0e45d49ef918f0a662d5a040c63b0c8207ec012823301020b7c13880f311f102060fd802525d205a40b5832906ae02049fb84e511de16ec48282c5029a23449ef8f930aae14cc3214081846607ec04093f70c8223bc11c87490e96436c26a82b32a9212d44ed82ea84730d5c194823303f60094974808127ee05a40b584e511de16ec11c874704ea0b3c48293df054509d632087470dea0aac891837921b6161422a82b3120a4f7c239901b0b4a241a11cc35706524ba49fb816902d6190427288ef0b76151413a873b0472436c159847312261d6a483c907273248cc48695bd03fa426a489c905120e0bec486d811048609145d74907a0f23dbc7eb912d1db524164dd9495296a1994587475b86ae0ca49fb816902d60a8c4dd949516cd0a8e32188d10eb60a8c2ab8f9e8eb71d6c5a6860117011d6e2b28b3f11ba2d92321cb7716862aac46e8b7284731cec9fb82388aaf3c2c85291491ff90ce685f85d523d10ace26a8e2c84eb1b9c3a682750d46448a13ac6e70e9a190c0e885450dea14441bc817720be17c415983390bfe1a4c35085b1282609d484c95bf0d9643d213acc5705f609d219cc5f10d260ce4350867f0b623d1c18891b12b7e2eda19cc5f10556474c46885b1176e0c44a7a8ccd21e62cca159c5f10d26151415982ab23a646d4a0985572746230c43891af0af61b3c19c45579e123fec85191491f390ace34993a30d4216c48da88c310e215eca0991af0d9e0acc19cc4271622324cbda8c90856737c474f91c484670acc11982df06726172119c2b30c8616ec119873b30ba1cc419c835884eb5a8413a91da856718ec32087410d164fdc3a2816b0e860744374874103f60094974802302d21904159912306f2436c4fa855685671d143a0823989ca0b3a119c63b0c821a2a0fdd3f702d205ac321864109ca23bc2dd806d010e036406f80dd01c204540fd80370a520da497485592d3a5c9c098985d0e821d0c87782cf096a172ca21819d04720acc0a48daf0d9636da0fdc8ef010e038432081150b76037406c93f702d618ec272806d007a08cc118890503f60b1431d86410eb612b4c2e87450e8637640e382b319e205249cc8d54856734446908d1b000a34541598d0c920b08c431d864111f314946f248f1855a3b52477c43911cb0164470c3a9298d160600082ce882310442c048dfa396476420691e491a3403c85d8f2722923ef2454c1d72129228604580911d7116262c484d7076d225ec41931c912320ecb96485d86fe0dda42ac4b908f213d49a880a2901f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2a1c6e04c3d8752496a611c5771cd9307661e8c230866109c2168e5492675ad4a4b949f183922d630188b5126600f2622c11d2e520cb2620d825304e3e5a61ecc23187a10a42108e74987b396c21791c6987700e41f54b1589e613bc58a4c23984630ec21184251cf530ee738842b23c930d664484f1192d30ce2d585ad07c92c3ea7a8b0e950f020413e8a86982b30546194c319862388a30ec61d0c3e18848be461da20e18748894c33a2f6527471f4c31a20e10648854c2f814a1a2a235c46b0d1130ae17182a8984f1a2c34680990c79308e8e591c30862395a31dc63b04f60a0470f463b8c764322283c48f0a0d307e021804100093076a4b8e64933f1bc4376899e982b305471e84151c71305620e949a88c311848f786c323c9184637f888b10fa0f2c30886db1fbd1eae38f815f0f55304699d969b2679302e34d94f498131594ac24c03ab3e3032600c5af2b4d2ffe9fb82ce931b26347884bfd812e024c1664bf5a7ee388a5f9d33303565ce25f8c6bd29e92fbe124958897d709845d84151a90227440a84245ab5e60441228b3c93371a7c1e3899a97d30424aed445781fe115a5e8c70f17a12f9e07c941e9797102c5e547e182121f8248fc607123d25ae1bf896a97cb1714c094be38b3e5922450c08d114129766ed868a86db0db452e428b808a0a2a5eec1031d012f6626497e6912719944494bd783ba5d125eac6f1299d29862928a6097a319949a145f3863617ca5e6c1d91d15036e0ec80da979710c469d47e189761f825e2c71729412946bee8a50948b57945224bbfa3861b0c8e64bbd841a072a5dcc0b300c111863658460976f19b456d498d877626325cec73b0e7e0b1a5cdcaab05f62bda5cbc6592f552e46292958a958b2b142b18ac0971f4e24bb84b8983d64cc25c2d23d2b122fb25c1c19b1706165437a90ca9707066c2cb42a38dd20a8a43dc40310f61bd40ae90cb0ab92a1e7a4974f1d8e405253ac721150e58f453a487b8e36100c43d499fac12267a016c71b080600b25b8c69f28e52b9e57382c696cf0c1c7ad45378e4214da5b2c8c123fa4a642e8933884af1a9412b4b638e121d420ccc78b033245da5abc6050c8d2d267e882c6968f02bc2584b3f93aa07422fac73b0be92a3e3368659151e2cc2591c0df01e6142a3dbcfd10f6d2ba6b1192a095cf560c1654ab981c203c410c4a9f8542487a549c31326e64952543c563150e5d62547c56316452a1e32f8b2094eb29d45974a7f96922dccac38b7c94eb197c6654a638a4a4baa527c387071203d22a2c5a90a7e16a429083e30a89292ec06816c8fc70b1c38382ca8beb1d1c2fa45c383e603d2281c6610e425e2439087e3120a057c39a86510f2a100c37895432dce17142e1826f01ea140c04295fe87b30f6425549959112234c54b497984da5b9a3f1c9790e422414bc6871d0e6a1944201815f2a8638c4b73864504de09b426f87e313aa020c0b649858d4e1c9a4bcc721120a25e4390978908065ea24bcc98512f2263e3368b2e930f19b451249858cda2c824bcc7210cda504cac38a2492df0dfcb8349338a4e296a32dc4f124f514de192893312de196c330896f17761b1c18386510df614da4b7cab918b20e3c35386a919325c5417d8b64926730044b78a9c919b5bec2d981811d391ef6289963b26791eae2df86ce8d7316942fa44ed88de1a22242c383039b02dc2d681cc864b0c942768c9b180630d437e86950f5629fc2428c93118247f498b92990b5e1ae499947ab8ffe0c9235cc17728f117de2d9970e89db24142fb832509da2a1c6008bbb119a52340bb9293152513b62768c328bef241419285ab153a2652242c181210d0c9696c84851936300c61a8bbd0d2a0c3c2fb89330e6e5f1440288190d4e1aa419291f5193a292c53145f79806326c34a8c8f25b217dc649873710324ccc0bb85a10e22326c34a92d9153d17de18787110d2a144c9078889262223042fb88d30b5e16cc98b8751192e47d435385a704260a3c2f8873b0d1512162428c8d17fe44a455c44858f7a25e435c8987061e263c242865929e6199c09e89e9130a1fec40393170f55263e4bc87bd153a1ae24c3cb89130e293a35cc70918022eeca498a7d061e54c47ad86b925451ef63de8c8d22522a723d5c7ab2be51ef63de8661153a1ef66008bbb0f7a16844ca8a8f131e084ca4885bf206617bcbf990c68f7b30044bc8bbb2e86326418792d90f7a1944547898f042614dc53a94152ed92a3ea3986b90e4d1ef64bc8bbb18022334a7a8a8f02ee5db43de898e92f330cc5f1897915731a548574a9fad9a4c4254ec69529e92a5e3608750951f4b6454b870d0e46540c458886b10ae323464885131e223cbc54783bb131a5db254bd2d92a0630024c6c5ad13192a4eaad8c908a6f1c4444493111012234c2d7832f06621d4412f814b0d4e14da547c8b125b229d44444a8d8d661ad407a4a898dfa40aa543c66109db14742764a7781be48aa53ac6970d2a321a535d589047a23e2534c24b1e6d298e5318bbc92ef0e0c4bb49959866326c62c8c01132a2eea4bcc9791869298e1258b66894b07acaf6401f803e12920a6c01f02991e2e00f878a9007007c40147e3803e1f8a1e1c01f07851fb600f87ec94c3007c9794a5f803e398252ec01f2781228e00f88a28c0b007c3024a5b803e) (q (ReplayFast.packedGroup 6 0x2c3261dc02318753ab61dc84709d531c6462e4ea58a060e3a29ac6d70a693a769cd82ca9d370bfc17d8ab09d334af485b86c32181098e13185049c5b135c2e5415582aa407c0aa8feb1ea52a064d282ce94f72a0453d47658eca38b274ac6a90e1e16bc93846298e1e18a2748c3172a193a2e2cf84691d313a0602d959c9cf716cc9374e798e022b1a736c6ff0e022f22732cb77027a28e2731cfdf0db62a225a5d5c7169523be37e88ee9cc30f141f485409cb70c4c978423b8c1208ea728d07721ed191e5468646837313f42d286a1095631a422a809b242630040dc4e2f8d4e436a273ca8d09cd38ae613868f09b2053a61bc29f12791da6293803c8a47168c715452183ce589228fc6a30b560e0caec851f2ca20f841ed86f10a46148461b8a5c87bf02d41ef87689c5b0e44b794e2b8a4214fa70ac05907d5382eb1c83ea9baf180c54695fa9b9716b405995009b7b1a8492086891e3202b400f4cbd83260df2656c4670079329e9ae956092bf0e0463586f112bd24f62d09555127932369d484e7054e00f2635c4692cc5257e2d684691c924b340cb8b8312bd30de3518dff2d1e0af4347868b09b20eda608c03b2a152f06b1a933a968f2d1c4ed4bbb864e2ede11e96728fef1bf43fb4b97816a0faa5a3c2a7148915ae2d785848333180c350859f12822e5c2348be30ad6004c132829f007a066454684f7168d2e5e05a83df25292df6353971495cb5e9c6eb9230928311a413f896b0de22502541ce4927a61a9cb344a7d85425c5435a8c88919b0f2c6e54667854255f2074c0a70cce2f0446685030cce029c6318a8301d22b9465348cd8cce029c6318a8301d2329c6039587193e4e4c2d993ef194903a605386671782199c0538c63150603a46038503268a0bbc61b88b10ffa233419396272ce62db2074c8cd2bfa1b1c07448cd827a276464f465b8cda2ca228dc31918d50bbe45888bb0ffa20444128c10814f196c4668a7d0d2e37cc28d80a705dd2d9e3368aec814f199c37d8b672b02029c60b42ef8a36199c37d8b6705de56045be42ef8df6560437d8737100a5c2446091fd0ee6280c60b93392d6e4a64aa082ef1c292d9e37d8a9514b22d94a7040a7ace6199c62593ef198206040534a7d8a36199c497c2ff158d23364ec865b8d2e199c6f994f50ca2196c4668bb716ce19643358cbd191a382c64848cd8ca21bec5c9870d125e19ac2bf8bba8cb7194437d8a590e1a2e5c3358a7d0aff32b464840a7a6662044053451b8a36199c539857f18f6196cb398c291b7a140c5fc93ef119a31d232dc6670afe31ec539851b16ba1bec9ef83bb0cb515fe4ec851b8a36199c5398c6d175e04f4b39866716ba1a7c2bf85032bfa2fe228dc66714e6146c6144c0b80020e1228dcbaf0612146c6364bf3879a14e2572c1fd2ff1287609e83270c1e55ba333c6670a062a7246ec6031499199e5728a1d0cce2374386872511621ff45f786fb1bb6222246ec8dd17152c5e2b985ea95cb1a6c50e866729e928763308c0b15a61c3437d8725116222246058ad30e1a2bd439288b11022287458b8abf28ae59cc5f98ae4981719846054e1f94864fa45204e1589961932705c6a71ba10ae615c81b89bb71a5434b8bc098d7182c9624c558b4231aa0ccc0230331117e140845e977b182462a4b3f8b4e2ef24add5df167d203e37f880e8333038c0cc493d9bb624f24a0c95b1281117e25d845e81db1a5407643118b5e0c421b6c09506d90a2e215828a84f3040c13c4e078d2a3fb2700c5650c5537fe13f871308e137d634d95b29be7140ca7a4df18cc219b45584da5a68a56c44584b179b4a2c5a6f7d7db0771376e04a80990b29376638f81610a52589242ac0ff10a9375e353970a8a7b03cc29e4dd584da0d526e9c6f122d5374637d913a84d709ac617472385f65eca315c13d0c5653943914dcf827a58eca8b4b6b8d2e1a645b54b418d2e1a645a04d7f9afe35e2276c0ab01622a342764dcb8aca3c426d2c69b0d3a2aa26bdc27b14012c5e558869f162d3506055953a94bb0a7c52e4d3b8d3231c49068c96858b025c04982c49a474c240bd4d1ba80250f43464cf3a22e54bc2ac4cf194522c6c04e8ab4999b60540d04ccb8cca2e0265fc697194d32e634b943a996b09ec1974cb38d321a5455848ef879a23ba657ccbb079a32a264bc695192d32661748c98995b1a9c95a46178dfa185a540c4f309de2a0264ec05913a1326e345868d0c1211c23c7c0450f1d237e31e88df00793266aa796e90b2513b661380970c7a13b401e4c978d322df264ac6990d2a2d72649c69b0e6d324630195fa99130ddc1c98c8786ee07ac1be4c7d816a00f2638c6992305039630580e489671d2c3a484b509660bac08a8a5681cb18f40728097184d31ae856878b0b25315e079955896d342bc60148df9c0e315233ec0df01c21ada072c63d0d0619f40728c5688375f34b2c97d08823104420d8c71238e10548de44118822237a20bcc6b0d361a745b444118822470c20b91ba98e3108420791d498df1a5c9014c6b96e61a7c64f4c2b8d423c646158688986b47c461a4c6989fa1a8491c4c678d2e1a546564c5d8eae1cca62dd1a71c9a10648d04c578c12309c92886b698ab119c78c4c5389ae1a32628c46d214d313e34c86970d2a2db2626d0030ab531262e49416950f) (ReplayFast.packedGroup 6 0x388c0218f708cfb081c76e867d1bf5081e3c49105040e046c711842d1eee442cacb89590eee0abc41390fb0d86444c34295ad22111e26103811b1c4610b44ac82ab056a0abc86190fb00be4d8a2a8c4b92211081e7bb910b1f5611cc0048f77221611e4884847f220a5df42c484950236388c216868521f60b4c157820714a60a52103c35b1932440a08dc10d02263b7483d811b03623dc208dc10d1dba3ddc885811b220a11fc886811320f6175421680f706ba1e243c687cb10a613d40698e5e8237046c88380091eee442c0708d5d075210e446587b68237043476e808b022641ec88680091eee442c07b80d91aba38748828059109e11cc23c910907561624bbe8f570ae640bc0d681d5040e061c08d8123127215447ed4207897601ac2ea92e726364e343e282f3040d213e7bb910b022641ec88687e1109e20f63c2810d107a3b7270ec11320f6043476e8f77221611fc70e87e09bf704347119107085a03dc02380790eee3ddc885885590620a12004cf772216443c17680088f6f1b2c88842ed8b9e4432004cf772216443c25e842d0cfa441c0048edd1eda41ec0898e2300821e3c884847913be215417693aa8f1f044c711878f1eee442c25e842d01ee1edc27a884f0f0a3e4445347b78226388c7bb910b097a10b423f8685220a43ec3db8a539bf61f923dbc2af05a601ac14994230436006c8618a53224e1edc0ee81df205e04a47ed4f6d811601ac7bb910b097a10b407b81d91eda036c3c9884d1e0a13d4711847308f211fc884910500b21b2c88884451f353db63c78f77221612f421682d321f63db442893031f0d3db62168f77221603dc27a84791f093c162168dfba63e565a3c7cf9f2225002633e9107221e0024884810d1c463ddc885910f11921e3c88248c99192213c41f95ac8f1f44241d1810f20f607640358f77221612f421680f70f1e43ec89381b68f1f0174884810d1eee442c6fd93651c4638643c790c29bf70e8c7bb910b097a10b4a3d4009821e41ec0ec806b1eee442c25e80f700124c7c0db86c31bf50026087907b03b201ac7bb910b097a03dc36191130d0a43ec0db800926063c12004c10f20f60434711842d001234e2782c42d1eee442c25e83f49bf73e2c889483d82263db483d467d9eee442c36186cb22264444318867c81af3ddc885910f097a10b407b808b107a3f6c03381df01ad20f67bb910b221e12f421680f7107a41ec0898e2300ca01047d3848b205e440c6fd93ab08fe441436186cb2226452c8884dfb8252388c020842d1eee442c07b8f052b2e1de43c28f7d0d8637ea7d3c041085a3ddc88580f70eee213403d84f50d863c146fdc47f2226452c88249df9c4601040328f77221612f421680f701be11e442a84f527560aac157884d1c3243ec2458dfb205e0dcc881483da21e07640458f77221612f421680f713be035e41e80d7109a15cc27a847308f23e9a4efc1f7085a3ddc0328e23010a17bc4ef442d9eee442c8868421082a10b488291072222452c7d5c6c322253e9e2f591089f43209cad64f1783623c5c2514f9f9eee3e76361910a9f370eac1f44f97a00252627cac2ab055e4d8c87d4f93885210cc20e91052222452c8834f91855e3e2e34290fa9f0f5c947c2c68522113df605180a1055e06a471a90fa9eef045408b81749edb129c7b84f678dfa5022690cd210e99333e05b9295199e392431c86f30dca1bac52a88c49ecb073c147954a8feb065c15087f49b97140ca464ccf832a14b4ba94c378d460e0c16786ab016230da5efc7c32ae6548259ccccf16722f7a3fac3750fe925264a494c10d1901363808697009a4ce498b8bc183ee2f020e6c5ad016e0e0c0e6881f102254f499d41cd872e07dc0e688f902ee5b4227bc6ff2af5054635284f71b96054259cc601167137463638dd097e3140c5f88ea49ba31b046e84f558202416267eccfd15192e965d28af30c023162762c1670ab9316e62d8f551d8939c689982811ce13d2e31982e71e953d5e2c6974885f31e24261809101f6447417c82008b8713442e141318de21bcc0984e6d8dfa39b23adc70b0eb655c277ac08f1de93d56217841d233d2f5e2bb8bd69ccb39945a64f4daf223d34bc795c916993d3659b978f17013d2648395c9300d3d1e0f987e69e831cdcad28b549e731c44197968725313cde74d8f369bab1bd43768dd49e6f2bf417b8b5c9e5f044c82d4f1586fe0a8471d412b845a04aa785caf32726286a727c10100fd3896727828d05063892784c10f2b053bee035809109821e4a773c2d504f652b26c1c7872606360c9684cd58e76335276dc651117904ce10e813304f65faa122c24530222ebc1218b5c9b7b156c2ae852524c12e0e5b9959b1791232e2a388ca926730747e1893292bf2e0c4af4c6ba7aa1bcc13f4a0f8dba283c7984b8387021684350846918d64b345c186e70de2177c6de4ed98e02529a76bc54d0a8e491a69bc8b1115e21ac8fe8ae48f6f03f40db426b9fa209ac3db4b0b961619ec5858905211d2c2ea698b0b16123b5c76c86951a6e505450d4d3795e634dcac04ed995e60bec5534ed796122c0c28284f12111232625c847511913b563ff948922dd3b461b88dbe9d9b4bb441884c7302e0722248c48f09210b3614d82cc9d8f0bfc5174ec59c8e10547254eb9adba512a586caf302fa))) (q (ReplayFast.packedGroup 6 0x242398493091a3b748828429055e06a40d881af20f6539c81740418b9a44347b88e230086010403b87770efa4bb4432972f1fb602846f491048143388c04c8f71008600243b191b9222210d48838bd922261e9488140419c46002402087631c8101062e6910d1ee2010c88284290a664e5200ccf710086133426791091bce441a006c0191c460104006805f068e3e5445f401980820034885800923f61eda006d0c3056a442c07f8f710092027c3c39303049a4444020881b00b2028408f902f012a04747ed80190012021c0b2840b087241ec88691070baa003425d83f703b2187488189a1221d093640d80410012416a050cf710092442c020910d06ba213c0508e232b2e1de496181430a5e22fc15582af08e6096c40d40a180820024c2680a0829f0eac71985ea8143442c020910d06ba213c7b88049014211cc0a781430f361e8c98d8867049a443c2e78568849b0eac7b88f572efa40bc2b9954d20f60934881414fa2160d7402083ab014211cc02c852f10aa0f9a050d10b00820d7407f8f71009202843c3879f028614bc0a78855888a1eda427c4150b0e441a1aed10d0082442c7b880490012442423c835d1c46213c205980c909f01047b8804922164434884847906ba388c0049155309a441a1aec42f055d01068859105008210848864041a21644147b8910d06ba1e1c3cf80ff0a6633bc00c8040907b3dc40249597055e11cc2f58f570ae60dbc817481b9c46430c70c93c6894f125c004916f0ffe125c1d5805d07d9053e9fd8edd01fe0eac88384bb1ee201641f38473221a053c0b2907b094e4d443f0414f813200247ed855d1c6205bc26b88a305a25c0481791030b1a26cc0a78de48f9b10548864587881600242c3980d0f99161e20583ab0012206c2f58587107a46e4885483d89c2102c1a393db00b20f9a40dc40b00121234c0683468fb3022c7b88009023a077c967832d05a21e9c0a68785094e41ea3e6ce230f9a102c3ec848d068d1f662f5947907c91f362058009221a10bc885921b091a1634b14911a86df3dc40d7811f0eee1de498d8785030e3dc40d7800903ba443c88184d713660dba3c7d52f289e069a17cc1d71ee2019c0d880fb0012128c78b87a70f52495c2e687850f92129c239847b220a110c88d82f9221d1dee7b881ab023e44343bd8cef1c461e2488242a99ee2047c0ea87b5030e15cc0048a570f1a444c0838203221a486c8828f71023e19f467785d10f36443c418854f0552441a3c6c2e922051e261d5805908863a8a3bdcf7103aa397c885867d02025c84742910f220a153c90d91070ae61074b2646818ae6486a33ec1f702dd16f67b0879a8b335cb4b0c8cee8aa311cc23c83e700ba3b722a6c0471a710346068910c8973102c21c84371c464444082837110a24c7cb37807e891710a4886442da442388a1d6c41d22190dc623984970aa213d21b7cbe721f50d1e8858e23085e4432176c4cf267d0abeacb80f91ea10aa62649446850b0b4407a42379c46390403e420790624bb41fa80192639046e21b911081b35f6423a839d28ce1de206bc2b51afd034620e83a3098251ecacb40a390aa20a2020c47f204900260518edd021a388c03280d9221e010483d81d91eee442c2e980d1097a002421680f701ba046c87d80d7057a386472787770efa440c3e58ed1041240bc179848a823701940ec85d3097a572c0db87cb263e082417f8e4e81af002406f823705520dbc88140a39ee23ddc88580d9221e010483d85d3097a10b407b804903620d1c88280a32c860282051c0d11eee442c070847308f250d4884404181b2443c00480e101ba037c4d28edd1ee2035c3da804105560abc08d90fb205e077411b82a9035e047c3ec404181ae1e1c06e80df01c2269476e81131c4601040688f77221603dc80e82330146441488484732869035e06e80df01c2269476e81131e0a388a068c57301a2035c81782071dba06bc7b842078ae6035c81780d1021e41ec0d58f7081af03440d4800908ee440a068cf772216036488782ed040e41ec08982851dba0364887837101a2035c4ef91070f1e44221b8c0f71eee442c21680d9221e12f41428edd040e41ec0898e230b7a010443c8877263e1e14ab082f7013d081e7bb910b01b2443c25e80f7040d0d1e23f964306b90a167bb910b01b2443c25e80f7021e41ec103c5d303b216f440d87cd0405046e00486f30dde1bd406f8d5d05560abc08d40d99eee442c06c9105068e388cbec877710624bb414291070a9e3f6c1039102868f3ddc88580f7021a044c1a38edd20f6441c2a7910d1fb617540eb8f171ee10d1e06c9105021a3b747bb910b08fe0a1441e883282370acc87d40d9a206046c00486ef0dea036402c83470ab60ea44da89bb25710d1e089907b021a3b7402c8009085a3ddc88580d9068e153c8838f71036201248aa9109075626d495c411ba206388c08d8174840f046c83d800926e24f3c1948d09205d046e004842d01c2037406f89a51dba565c3bb92ed02363f6c9e7902f06e2553a08dc009068e3842004cf7722160024103811b2205081e6ae84bf097612e488991072212151c2a686808237081c76e867d220a0174886811b1c46043c83d8f7722161754004842d01ee35743c48d390f021b0c36588532226444427a877b08e60eb42cc47898236) (q (ReplayFast.packedGroup 6 0x135c7b8800b205e047c0178edd221a33bc0d480c91c465f6488584930bca142a064c09900aa20d4855829908ca26d493140a38012006c2b9835b1ee2002c817811f005e3b7404c81890352440c4d09113229e3e7200dc35b09ae002c817802f1dba44347b88009286e44140288533008241ec00d88a28137028cb8e4041823e06aca5c927480373dc4886802f1dba135ca1b91050a6601441ad800b205e047c16882a521f6006c0a1879b264e032414a821b043e0aac94d90c2803700bc76e80090352006c05d80272e91006e7b8800b205e06ac83d802f1dba06a415290fb221a135ca1b91050a6602647dd8467003626d402a80b500b6430c70c82ad1555006e15293d506fa3a0439f90c31e6e401c7a4400b805e3b7404c80090016443c26b858d03da03d400d81a913ea068c01b8023017602e424d829906fe1f8a00dc09b221644340178edd0016443c26b858d286e44142108f710a6601440f68009013203d40208fdb023a33bc3cd87a3264e20c4417972b220e17ac23983cf0036032412381bb20f617545f440c985a20d6c152829721f50106005910f005e3b74b8f81bb02ea00bc76e800b221e5c7c0dd907b037e16340d3812909ae50dc88281ed0012026407a809b2216443402a804108e6126c06482a5168e268461340c988423dc4299805107320ec41e79107105a21443f04041805e3b74886809b2216002c887971f037641ec2ea858d09ae50dc88284211ee214ccba4941107320324883400b8136442c0178edd221a11547b885cf0082034c15781bb20f6076412d810904061f243e287a92e5e3f6c0f481290016441424b884f049a026400482a901e9002e08485cf03b2080c3e4879f0f8a026422a8f7100121084677800b0022093414280da855f034c0178edd08aa026c8858041221a3dc48558497220a3eec2998a6d05fe287a069c02f1dba115404d910b008244342e784bd1ee206a48558473092e441402885330842034c27a8851105a218c1eb89070ae1034e04d810b2215010671181050081026e0178edd08aa00246ae84930136443c06981a906b9034e069858f1aba00240178edd0136443c249910d055e5ac40f090ab29be41ec7118e8922090abe6ae8009005e3b7404d910f0926115452b82af06bb42ac1a3ce2302060102157c0d31aba00240178edd0136443c249910d013211540dd955520f6096c1548e2302020102154c0552dde00f43c6863884b717447b8839907560ec488291070a66103c06440d39aba00240178edd0136443c24984cd221a3dc4b8c94370bd611c40dd9105220e0e6483d8533081e3a3a04dc4930b1a07b47ab97190072009c30481bf101a02f435193230bbe4cb2017d10d1ee2002404d804901a641ec07d81b106ba0034887802f205e16340f6921b14ae4414299825b1fb6576c2e6944284b71634b8f878f034e0e048638b22805f034c83d835d221e3dc40d8800d221a047c0ea867d03e203fc3cf8cef0ef644143e3921b0f6600ba07fc7c90551034e8868f7101a6388c07c80ff220e1074acb825b205e06bc742836f001a1a04882425b81a6388c88680ff220e1074acb877d10ca1de44158777106211541a3910f1ee2163412d921b220a14cc1cd9447297a15b41e984c90caa1d6a12dc45501a60d1c887858d1c46443407f9107083a135c07c910b001a06a4b8f925307ce3f6a07fc45501a60d1c8878e23221a03fc817825b001a06a4b8f817084b71794a2140ff876203e47b881af1d0a20f42c3910481a744347b880091aba034c1d883a5220a14cc07f843d243a096c15781651fb615bc81785bd295d15be301809903c2285c2b784e7054a5b8a07fc0d3074a441426a809b1ee23574885800d08fe06a40d7902f03c205947ed862901fe443ca08858d18d2172a07fc0ff097a1f62314c3b109aa496c2b789f50d9e06822b7d401013200dc011812d11690e96004984c81a7443488380d3220a1e2488584150749034e883910d01a605947ed8f71081e15bc1d2861da28a443a069d10d08160e942708789088e441488880d3061705947ed40d3a20e0e6c7b8853300d607dc024808b0012356c08e856f221e079c3149447297a034c30e832d188a1f5400f87a70f5e0c2c87d882b10ce087c1e98ef10ad918a62998049106620dc4158865079e15a4241928e8adf5cbc92c972c874b441c8868f712216003407f81a9035e40bc0b28fdb07ce15bc88785cf074915be2c684d724a50f9e7b88d5d0b9a0e94887858d0bce27d42f0824700725d24895836b22050e9608e84bb03be3b3444b884d10be13d4486856e86bb11541a38f710092443400480fb03b206c42e88797001a080c23987890f924414981972d220e10f412d42af9ee24434004825b091a441429984730762135492d8455055e443c367850d0b9a0d1c0b28edf20f50d1e71180f900810abe2b98f710a9e16347ed902f03b650ca12dc4d50a11046ebf9843d0206388a020d10d22123dc471180430082442c21785cf00f21ddc3be8865049a046c6a79104849b20c488484d509b2441c88986a930a1046e88680412216173c711842f097a3dc402180790f02214c27a8473286a4fbc1f28e23221a442c2178f71008601e43bb8831097a028488384510ca201bc1fd83a50c510286365811a808344347118009099a01042858f710086) (ReplayFast.packedGroup 6 0x1d4882805d01720aac04981292a5e427401e8a5106b60dcc10d829121f502f600c809b1dba01d4882805d003602f4470806f8032442c88387cd001644241d19303003201bc88540bd8032005c88585d3021207643e482f3041101d600d801901363b7400b910b0ba6002c88488c917e9006e00b80192216174c084800b2212130c7b8840b00364414028839d08ea13d4428882d2e36443200dc075220e102c00c809b1dba005c88585d303b23dc400484391c46036c25c801a80eb102c00c809b1dba005c88585d302120764005910900120e8c03a9105221a01bc41b93030f9621440648e5e80eb002c88483a3002e006488585d30212130c23a84f510a24c0c037401b835245ba00cc01b0016442400c9105002e130c0ec80911ee2443429980bd1c4601d481780c70ae6034c33e952f034e576407f840f220e47cc8868019220a002c8848f710a66005c03a902f01a6024426181d9003602f4711867d018e15cca9781a72bb203fc2139111070207dca4390c681ff005c88685d119165b7ca698537191d034e00591090122006488280170986076400d80bd1c463dc4299839d081610f47479106818f00648828017221a3dc429985d1018e217c069840b0ad1034e88680c710be3dc40059109002e006488284c30a6617441ce8009179a15a443b840f107e441c22c84cf270d031e0059109002e21d45e64075823e06ac2bb8cef296e553200dc01b1fb6002416982d7220643ec88980970f49006e0059109003244147b88017094601d471182f91dba4fdc7b8811d00164424261840b087a006c8834075a4ae1df43d487c9018e3dc400c910500a2005c0ec800900ea01e410a91c90816133c28685cd05e2082200cc01703b23dc406980191fb6128c3d492570f921df407f80c70402488471182f1042903fe00b80191fb63dc408e800b2212130c048864c8033034c9108e2301fe40bc04a81e9221a0404032800b2212005c26181d9012200242e88019050a3d5208dc433221903fe71181011ee20194069800b2212005c26181d9012215dc32b954d25ce4c6c9c687c505e2080206dc0431a724c84a5d40d39ee206a40d894df1db9005e887800b2212005c26091070a9e19f200bc017220503260d4837122dd02f6032842902024aec2a6401783ee05d47b8910d002e4414299910f0016442400480bd222613ac4d08edd012a11eca5980c5823e40ba05ec017221e07cc00480bd09a21f9c005910921f6441400480c5088e3fcc86194230fd6210c9c38e92818b1b048884017817a10b488781f3001202f426887e721f64434005910901223dc40808017083a3e4c88391130a9e0b6cb558fda802f3dc4021910f03e6002405e84d10fce43ec69c87790f0a005c76e81b117cd005e3bc92c30eee4c9c98f81011ee2010c03281f3001213443f390fb01264efca6f89a10b860aac0d4911305a24f1477a82952846005c0ea8fac817b026c76e910b221e002404989a11f55028e9fb8edc81373dc40d8800c8083495c251402f881a12ec00dc1c90f5e20ec3d8400b805e3b7402080550136002c88284970872053a005c0bd0352026c1d884d50082002c817801b221e07747b8811f005e3b748868cef0f364bb498d972f030e3f6c2b984710926442c74380a2817b00bc76e804100aa006c887800b205e44347b880090176124c24b910b220a10842e785330ad23dc408f886110be4b0c9768cef2e5e06ac05e409b805e3b740208055221a3dc40049107018a02ec2398493092e442c04d9104818b006c887910d220e3dc4005902f023e00bc76e81a90b32129c88240418036443c22a834680373dc40178edd221a01042398493092e442c882801b1c465f643bc882b2e3a441c05fc54f02e1006e020802f1dba125c8828493221611cc8868f710036026c88340bd9fb6028e0b2907a803701040178edd014602dc7b8910d092e441429980510926442c2108fbb08e6006c005902f023e0ec405e90c3017e33bc53c87a3087e20bc888860d07ad02fe88580bf087e51b47d540bf9ee2430c88691050a663eec888860d187e06049398cb0817b01040178edd0926442c00492e10f6d028e12a802f1dba010424b8fbb220a00247b8800b205e047c23984932216028c05c81a9019241ec8868cef0f421df4bec8e2300a2108429987a3105e0f3c1cf83d70f364c6c2d784551ab6430c3079213030e05940ed8fda81473dc4886853300a2108402a805b1c46430cbec877910564b0c1eb95992999010626b8f71001640bc08f802f1dba44340048041220a028c05f80bd2dde06a40138e2319de3a14238879b018a15cc27140a39ee20104882805109ae002c817811f011a00bc76e910d00120aac051802700aa016c2388e23218615cc03284292c9a41ec45182d1053643ec10f82930fca4c7c3b097d900f20e6c885811b220d028e02091050036002c0178edd001202ec0d480c920f6071405140c99ee24434005902f023e33bc3cf81d51d0e442c07f81f10cf9028e35180990012281c451829b220626843458c2702ae0e32020c02f094e3b7200dc00b005e3b748868f710012028c00d85330081028e005802f1dba3dc400480510083441424b83751f91006e1ad8f71001640bc08f802f1dba0024020907b01461ed498f879f0036050c88281a92fc1006e00488a30036)))) (q (q (ReplayFast.packedGroup 6 0xbec553828512522c2c586821101a506ce5798241050a173455e81a9252e1ffca068ad1160a16bc2df83072e1e4a645839031020e234c2898f4310d606cc2bd428585162b441208f73157a0a1414ac73d27b50a16582824105162b4438c8af314360a1458481fd027a13fc571831306ae057c0ad92ad117a2c2c10c8dbd0c6e2c32145c28b160a2bcc50d8285161207f412087170a3a3c2c1cb85af10421564405814b2d6e2af2145caf314360a1458481fd072e207c3fe951715790a1650d8241252e2b4455e830713b22c14a8b8f5b0ff6096e8fe96e0849b4f6c39e8898848f1a5c37d8f40848308244828695161d01c602280711dcd08de2819344844f0c643f14215a9960682104c97518b1081e00080a684070c1caa092992b6a49b426581d91d410806700809a830306047ac836283bb293c72d40bf90ae21ac05f41c9ad1a2eb20e2c695197d068e39b88191faa0d841b185b9044e4b1a0c4c7010d32230a0c3cc4b173e1804575415787921a6c3348249291e2fba0a7c0f91e76184a0a3c6011659050e2d291d282371f74193410996762adc551824b15b504169cc81fb03fa091207fc1491aa9038e1a5815281b70a640a840d98b8e4db2069ca8d2e29034637f8701171903262c79116818f144c69b40c59936315c4b740bf8a26263205ec5ad070602dc7b28976817302c416540a78b4a551a050c2811c85026e5e38cb70c022c7a03accbb1be61a5465b406f8e02117200dc2fb05ee2aea00ccf370032006c54e40358b4a169c074401b9ba2006600c801b19962ad200dc2fb002d00667a68c710032006c01a8fed159500d67f682f51765006e5a68035156900665c08b3705ea320a00bcb0117661804641400d86220ce48f6400b81c607b4098803c8013003400c8009220a10d4050910a80134434006840b1ee2026c71180430032002c884853301b2442c21d80090ef208da004cf71221a14cc04d8e23001644241ce8019001a010c20580d9221610ec888828b2186005c83d800910564b0c1e7847308f63b74ac181a903760314677400d8136388c006910509160034882809b0032005c83d800b22123dc4004910d27be14cc0b88553003611cc23d8edd00de11d42d8910a80df11cc62e8213191e3c24053401b801a3dc4882910d0a66026c0b881593052002c88480bd221e130c1ce8e230086005c83d83cf105220bc413878108b20f04acb8573205e3ccc76e400d8172003400d910b0016442400c80752296444c26283a90136388c886842f017a443c2e78c8500de1ffc2a840bd813602fc00c40b98136388c00d910b020a002c884801900ea452c88984c51ee2010c239910d085e01e43c0885309ea173c05f910e801b006c00b907b00163dc481989d901723b7400681a9035e30ec734902e8173276400c805d2779006e00c8009099e14246ae8009003202e476e84cf0016442403a914b2226131400b907b1ee211cc24e849f00363f6c2a7854b221e164428685cd0bc6028c81781bd2a5d028e08f81af17ad006e004801901723b74267800b221201d48a59113098a028c00d910e8147026c71180f91ee2010c0ef87d9065a40bc3d381af2fbd01d604d8e230032002488887b72216488c0518fdb01723b7408d8f71023a444439a809b1c46005c83d800b0012565c3bb92ed263a077c881910f1342004c03a40b9894237f2051c0192446440c888873500121e943019666813700641d2910d0136442c00591091ee24414028839d084211d429983cf1f4220a204dd221002e41ec185910d220a006421e8009271e430c0518f71023a019c0059109073a014400b907b012202e43af87a7013502e60059109073a11ec7b8853300a202f41ea811d002e41ec120814701721e6a05ecf71002e41ec41480b9a5da026eb97861c8033005c83d801902ca441c71183ad1ee2002c88491072e4a20ec3c081032d5901be00b907b001644247b88043020a232403c91050f02214c27a847308f250fc76e4019a20e002c88483a30982006404d800b2212441c7ed801901725c9420583a3098201bc7b8811d00d602440048a0b279e0ca48179103271e430c027845b10821d8410f91df21f502e6005910907461304898406f9fb6441c00591091ee2388c02180b900de5c9205ccf7100323f6c08e800b2212441c1d184c1081630c400d910f0392026e4f787a68037005c8a2907a80333dc47ed800b2212441c26084730032441423d8edd0036388c8e480510f6201be41b883b24ae1e04442832c80373dc408e800b2212130400b907b00aa42ac7a281a9205e44340ed840f19de081c3cd40199fb600648858473220e005c83d800900363b740378e230886157403ac5e5223501be00580d12211006e7ed80192216002c88491070982005c83d8f7129be06ec81781db2442388c0218103221a107403c82070eed0066239800b2212005c83d847908ea3b74882805d287e3d140d4902f0216076c7b8811d220e005c83d800b221200643d387a90f663bec0c382d10aee443c0f389a509be0b5c889401983b60cb47b840178032026c76e801b002e01945fa4017802e006488585d30212002c88484c303b202447b880bd0f261e4482c9307035206ac817806f003201d4882910b0212002c8848017098607640488f71075202e4a2e8fda8173002400c809b1dba) (q (ReplayFast.packedGroup 6 0x1bcc18d9403184e40fc1bd8e2b1342405c2e9904281cb007c2d080e508da02ac05b808d011e1fd4284903f20a20af417096e9186d1426044808d011e13cc27889dd134e0d8c40c88db295624ec53186731bad11b6a01935481cb007c05880b70e06279434b87f50b420394044808d011e061c1b1881911b652ac49d846f0c0611b462a878b0b5e293494c899088db0234047829f1a5a1cda072c089011a024469885970b2a14b429585af09363f540c3401f8a121cec23685370322065405580b101ca1a24347829f003e24f229bc46d037602dc15581a9011a0244045808f0a6e069c2a685518aa221149bd89a713c61b141b14551811a023c98b855106c626aa2a8d27f011a02449d9454d8186000c06580cd019e023404889e513f2061c34b81a30dfe34f469295db1a3114de23685090e7602c40c9852981ca09fa236c5290a12510c39d80b1016e14dcaaa893d08da039411692d68a6f510c05b8537288614fe0d385eb0e061c5ca52855f1d5a03c4a2c4537816e0f6c058808903262f1401e4529816e023404796730a52071450181870dfa501a294c5092886500c5ce81bb0536553c84c450983821c0c1a344e3aeba138a283cee31e5a1894789401181860044045808f1b8a3bb43118ee889db24ec046808b011e3ac445091230d0a3abc76186250c3e3adc21d8ec089c753442718381281a16bc94b808d011e13b4280c947128a1c44b4a44ed811a023c27684f593460bd448e44eda512090c17d892289d7090c49544e389125a12261c84b205912f6121893089771c8405144b9a3ea280417f88a4894f19846d2449f8e42006224ac62502650ebe92e88ea874b0e940e4432587b60962051c9d9093e1ffc12b80310a3a4f7c9f79763075e12e40d080a30aba12f424a40a384ae4f7cbb187ff27de1474018849f13b20ebc25c81a10a7e39ac00084a7157212f4a9985550dde274c19280a3193a05d2192c32501c21d1c0b484bb0a0e134c34444bd98ae2ae41d484cf07d2017c074897d21322a62253c03106b2129a25dc38d18b5129e9ef93ef286a095cbb1851d00621ffc24f89d9075e12e40d0800101462ba40b284a71cc20ea42aa8c150dde3ae419240a384ae4f7cbb187ff27de068401880010a3a05d402c8e610752155437789d3071a41148b2908522ce45847bf8ef30ba2130c05144b981e2057424ac55d187a15621d7d3ef27be276412b9261075e07c40f38a4a875f4fbc4ec85cb09b600c462b932d24c21ffc12b93df2ec6068488d851d0a7e12543a38001075e0fa402c86890de6274c62d8324875f0ebc344449f8ffe42ac04982570062000428e89d927de4f7c24f94c91cd6537c02e80dd1c22498401e81a1075254e42aa86ef06f20c9433c889a8483182c12044a780024f6c9ef874729ed127e76a93de893b4da416744538cea114a1edc03b0939095e9ef851d26fe1ffc1ee803107b64f6c39e85a30b3a127424f8257094e2ae492944a782da05bc2228f5e893f0564a97803d13a231ac12942578a3a562c9ed859d0d460f6c1ee923f0aba095c2f5840105361adc344449d8d46182c14f8256893700f44da97b888eb5b4c22e803c861b0264656403180621a8c00093df00be017416742578d160c34347403180620c5c18a86a30002095c5fe803d10d24f7a12bc031062a0962018d3830c161a8c38f80010a3a1c140af93df047600c41f0825917fa24e20b0c75904ad00c60b085291d221c7c2ac81ed0062276424e403182c214a438f973f086e156490494cb02c214a43ca8e910d4200c4011871f006e11d40f683172c0a00640008b490936495224ed3ef1bb1126e35282cf0fc602bc3f3427d84fa43aa245cb4924a911ee39e873f1d0511e602f8057089511d6200973f0ed2156a238c2290e0d1196739828122691176116822b199a49a222dc5d11ca1116616f82c688af037c9b5444399da1b6c5f9442d87ca0fac02e862c87cf09241218b6c87ab149488b43d3859e015ca2843cf972604f452c43c18dfa39e21d6c2170a025da21d2d33d030d0bc61788ad8873f43c471e439dac0e2aba1bac3072c6209ec79c43718e6e185c40297fe86df48f40c34361a1e607221aec6372989042e081810b01fa37321a5c193177a18f43508a4517121a2a19ec33d02be403a19ecfbd0652025483692b30f5a4afc3d38785024602648f080931e4e025c8ad918f0092115c8f291b1067a44dc480826907460e7430d91d92446472a1a3c38327fd0ce6330920a865b1b64281872480df1a6403743118e02260c39b823d10325b54163430b8b66580a180c69b21e50bf644782490c29080e44488d3103e1dac40583970602080a17cd3db0e7a4862178cacf03fa285216dc73b059d0b4e17e89e881730e0c05c42cd86ae2702157c6a3059908ee301823a83ff1bac0ff42a987063502031c11100c50a663038978802b1acc00a42978d4613b2145c6fb26710a162b2899a84831a8c52e42098a4e31320ffc6e51ba5039630180e48367017cba840d381a606cc56840d381a62b8c1208af3050a2af47b9873d0e7e013417d8b03039a2a9a0d9c0d315c606cc5848af3050a2af449382fb03fe2a9c34b81cd1605034e0d98b0915e6034c5688abd124e07fc34a820883ff1c0444493392406202446981ff0405034e120871706ae057c0ad867d15e6) (ReplayFast.packedGroup 6 0x4f4c74593ef025a16bc01b8023137e22d437f893b139e1aa4387869525f5004606680c3136e4f9434b884900210646048808b0d360f349f9940483131bf464940cd811a023c06180cd24ba1ee498b83630f7e21243e1809101164dec06789e7128226b2067c6fd1351033606180030122022c066894111fe244437e869b24ce4dea066c00311d6000c06188f7003e206446d8525000e1c5c40a88491026202c93b87030112024404580cd0e7a52ac9bd893b11fe180c0cc8be32ea61bdc6248e20819b001c0018f7311e6238cac487111af5030e35180070e06000c046808b018623ec4e387570b364d344d189610fe6205c3e0934927de26fa061c00703c60bfc498401f80060234047836311ed00461f789608007000c003c9d705fe24fa001c4e30312000c00880030312007c00380c312a60bd449640c381660234048894501862572059c08d01224ecc9a096fa800f001c05980cd06e6033ca2183572de9033e0598007019a0dcc0c840cd811a02440ca808d011603341ab8eb2819b0334381800706261c641dc80b3054e022401e80552f3d033600381931d2102ce0038003003e0d5c189838106fa064c38c87030122022c047913d1dca0ee4a6081bb2286069c86680cf01663a3406640cf811e4334048913d01163b9406780cd819a255425e81c8834f023c38183130e32024489e83b901163b94044805b007a08a4b6f401f800e000c4af818900220bec4a1894d0e02007a0c4c003000e252c4e381891386257c4db869f13e225820c4c9c70006252c4b0808d0122030e0c488712765001e061800706ae0234048808f208e44f4aa89160832b0d5c823419181220d5c8b040c3800e000c0c880c305f6251a061c003000e06440ca82fb018506562d7808d011e0d8c40b887101220bec4aa93b32d3e254a0c8c08d0122268c4e3897f2666205c40c887111b64ecc94c96cb1385030e046808f0a01001e00385af0006023406182fb128e250ca9681f70321030e001894b1346023404780c281970d5c8a140c392c24a241218922800f023c06180cb000e022c77781bb059a0e348a34191811a023c4a396950e220b344a240c38006023404780c312aa251c2d9836312a6205442493e508d22532061c4f50006030c2d9808d011e0d8c40a884905f6270c23480e5a7ca26da066d081227d032e00380030d0a032c06680c3032206ec07288391d3211842ea91ea81cb06fc33f870303821d3434286870e5e03920c8c685019603340458f2d0d863c82066c0cb0d0e1a1400384cd2806022c79680032246069c3608f2b03221414066850c8323022c0d1843b0a0e24ea065c68700061a148918007019606440ca81a785d6068c354893a83471c54a824195a8b21a1c3428703032a5164343870316461c5c15941959c9236fca7641918322032c00395510d86022c780419181961a1c33f80030d0a001c38181bf038206eca01874d0186039439786c1001903960dd96bb02de5bbc72481a68197000c3428007018603940dd94030196174c2e891e681cb000c06186850116039479285cf1e51039600387170116000c06186870d0a03947698a1703c22c8ca2c8e49034e1562072c6850116174479440cd81be39248a040cba172173c85e400781961a14046808b000e3afc83894030d864192003c0cd000d033e24993fc819b0334a01808d01163b0c3608ec0819b023404580cd28063aac75e85d1019d033600184cd2806549c33984ec800f000c046808b019a3aec83480cf0d82419c072901f021e001c7a995d920aa418c2998aa505f626fa072c08d0ba2418a067c0030185033606586870006030c27880cd05f626dc2d98e49138503364a68e490b66254a065c003011a023ca899043280640fc82085cf0187271c008c2fb12a9000e0088003019a22840458091011e3bac0658eff2d4e297a008c0110196000c06680c30d46022c048808f1dd62284078880d025e36fc38180cf0d0653b2067c8a1034e48fc34440cd8186032c00880cd01e603c41c880cf08c614fa066c0cd00060e0c9dc40cd8e2e032c0088703019a4e6c0678dbf28b25bc2067c003011a022c75a40cd8196000c1c1808d011603342d696e51d6a0e0c00181e12035033600883b70bd65454061c01100061c5c06180f103da079c0f888a1090a0d4a061c0110196000c71687170e0622844068dbf0b1600dc37b85cb0116024407984df09b6180c061893a8197000c2ff40c39e3a09cc77040118fea1ffc0088003018606440ca86a507060224048808b011e11a494a8ccf20723bac1718a47053e05441678c111c15030e23488a0802316840018383011a022c04780111d625b9475a4011802216340458091011e000c775829b0b42314406140118a4a1c5c0ca87ff00060e0c38181a90112022cb4f846f01962984157829b253a3c6c008800481971684628800301be1684061c38312b5007e26193e4800702dc15580c301960334067808d0122023c0728003003e27944fc81870d2e0d8c0d188170da24c2a00fc08d0122022c047855080070e0c00f80e5015602c405b82bd13ca1a5c05b89e5015602c41c181a90186000c044808d011e4f543518c6b07b60a843798313063603545018c2706f640ec38989911c5607241e682e91ed2405cafe95db1f810af6044808d011e4f543518c6b0542))) (q (ReplayFast.packedGroup 6 0x113a261c621167112fe30d9788868712ec3a187450e721d041a1843b1a4212ec1a1843b303d0d0e25d981d0686113a25ec7e304a90d0e25d87030dce19d41a1814b0f290d0e38184bf0cea186c25d840b097a3454685804706b20ca41a184c31a1d12f638184bf0cea186c25d840b0dce1e54c02804306520d0c19f84c31abd12ee6a480d30a0233a425e84ba8a031c0c48244f58e0a0eac24683ec897f12fc6ba84eb80be1d14382874104aa304412c83ed0942127225fc23d0e06095466d8047097e361433d86750876102c30d8d7709d60024c2084ed8eee20c4a5e44eb82063d2c6c384e3899242c2261c28105aa61b4c2044bf85561c0c382828d21fa504c3bc86c70f0a12fc2818b37164a0f342fe8b1b114e28a405b8cf8897f1b1c38194132f121ba43a28703130612fc4838a7d15d912feada8ade897b10cc2148d96897736542158db68927011c0228d4a8913192cbc4448782d2344a242cdb119d2034c69792ff084a365a236c0f1167d118614d93b888bb115471740d3974a0bfc06941918d7a58ba090c6fd0e6e201444488d310121c3c2fc90d12a8227a4b5b933902421ac4357819088b34c1c14840ab815602c472d8313149e4f5438981930c7910b65da81c8880f2f04bfc43efa95606521e2c7012406000a008c5b3002108060e4820115290ee655082ff16790ebe0fe8a1286f3025c04c8f1886df0c642034363839213a40c34335847a0aba196c3670d322dca0f6c56503d90bae2d3834685c72c5406942e1a2023a5c47842cd8a1e176215ec1fb055d0aee269939c856756a421642af86de072210ac215157505361bf8a771572053410c8eb907120de2134cd2304d10656aa0929909960c1c41288050ee60e5cac4926d020e07640ca424787022d1a04ec24b0139090e38a973a848331b457b8601175108e68da85d1213508565f58b86840712fc0d341ed8ace026a0e0c313070e09bc92a41bf8e425d642538b748377158430840038006080a0dac0030fa9069e00190588333000c5ee419580063a820c8c0030c990076001801c8313000c3af418180061e4a096c0030ecd039611c8186819b152cac940cba98a1162062d7c11671030e38b85270ab502ce8a68403180a181204ec69d1fd902466588a91027a23f2047c0df01c226e2046d61f2c262d62045c6771179022624e975e803f1bfc39b4011854255f47c040079786292404e8b4c8007000c00388b10185001e003823d002259cc0c04007800e1ff400f8002800f001c11b800280230044044808b011a25442758966811b022c42380cd0166032a045c0071022000c072894312ae1fcc3309571128e1c9449d870d0c0657044a2408985f6001c3fe800312865624190832d1289007e4838088800f007c00387bb002227640e487ff075d007e04688110fe6001c3fe808b128e007cac4803112f5007e40887f3011a007c124891c811720443f7808b011e0aec00f408d811a127c001408d917620943fe808d2ce60dfc4a08011054208f4190830527aa321c1cb81f7282a0852046c0070976000a003c08d000e27ca046c0c5019a21ac001808d0122478c0968189120e27f20c4c941030320440018907003d04b6048808d10d6478c40887bb0116278c4b287f32692269c3fa88fe81cb0bec00840cd802203344a882f51255033606587ef0022022c04780cd05760bd448c40cd929a250c048808d10d6478c4a988110f76022c3f99349128e257c47340cb81960042062c011000e0314065c2fb12ad0316048808d10d627cc8f184731022032c11e80c48197000c07489fd0fea007a062c7fd011225cc0018503048d030e061890711da24d2061c709000502ce048808b0d364faa044c9972b1225ca00fc9730fe626b2008c9cf000f241c001c0071246001c00182f71295001e17d800305fe245a001c0b3018a004400f80cb013627e4003808d0122023c001818706c6060440985110dae1b7c40596950e2e00c42d78559066a2642001c0b3018a004400f80cb0136001c04689f90006022404880c30afa53642d783c50a821c5c2aa8257299215642f583a92a5e039445040c38166031400f801103921c041bf80cb0136000c04488711186280c34d80c313c9032e4fc808d0122022c8f188730f864d240e440c58022023404780c513fa032c1bf896913560d8c40992771b8624b2065c0110d46001c3ab870327fe029c2d189e3032227b2062c0070eae007c381808d01220314065800127fe168c90889f281970234048808b0dfa1a6c0c488c111861f0c93f884b036a15f424381f70b5e13842f740c5819621cc3e180010d46001c046808b014e03149a489648197023404891e30002031635180070eae1c0c9ff80a70b46278200fc0030166243c06288710196007a062c01100062424046809123c62764481401f800623cc35180b3121e0044003881711b2007caa0837f05421a9c05380c481974a5c00340b38022001c001808d0122023c2e680cd121200049d985b3016621cc4798819003e0c4c24482a125e2252406540e580ba126a066c08d0122033492e87b924fe4ecc3e18011019e27f2066c0010022000c044808d0122022c4b089c3276621bc43988490f8620649a487f3137e268c07280c38a8a3eec01b845d0481004600387030006022406680110b3e2504234852526aa) (q (ReplayFast.packedGroup 6 0xaac038807d0e0632e4085807b19ca334466f86cb029f1b0c80e8ce919d6360c3188ce080f71d043a184b50e0a1be40d68d671a02364c68f82d51622102c03d814f0efe06c43fc9339060506b630d86cb0d8606b46cb8d611b32117c3188d90835b186c1fe87770ef220c43c292d1203a3414683863119f5035e381807d03a601c430d80970e8a1d0411981ad19ca336436586c32fda33a467587df0cf6035c318883b08160b3c670977125a236020d6c0710e0601f40e982330c36025c3a28741020606b46b386cb0d8635ac6b6867b01ae18c420582cf1ac640143bb883126f24b446b297e51ac106b6038870300fa074c11980450c36025cbf692db0eee61042059495035a19ec6d8852d07fa51dc6cb42338c3601f404b8cd71a8a354c22f86cb0d8635346ab86311ab1074e0e98cd7050235120e9c2871229035e038861b0e0619ec20580d700fa194430d86c303a6335c6a28d5908be18c46a641d38e060e3c7a640d780fa025c6728d671aa6040c14086bf2fd901c603e80970e0619d4bc48ce91b6235ac14086c31b76121420580d70d0a36ac0e980711aad074e12a936705563414ab0935d0465035e38197890cea0a0416a81031ae2088cc0d832930d501f604b87450e061d0412f807d0cea5e247e88ce91b62035c0e98d57058e0a1c7a68ab315621b0c3ad41d38e8a1d0411484bc81af0aac12a8d57055a35c203ec0d700fa14220d6c0970e06102c33d8d2e81af035c04b86370c8236c43618dba80fb035c04b807d19d218cc67586c319c901f606b809700fa36746d086330d86368a03ec0d70c36025c3a2874103a618cc6d88d2f01a6113411a82cf1aae5f94022807d035a36aa0e9c2ab0c36025c37286e30e06191433d840b03a609e43618d99008e4b44419883b0f0a1e0480e807d1a0e11c46ac4279820636cc2718d9283a71d143a08235059e5f940e98d531b4e01145c7807c83a71b0c6ac8dad008a01f40d6d38926f1035e328861b012e035c36086cb1b6619046ce841f01a6113411a828d02061d1438187411aa601147648da72fca340416782b51be23d3206bc0970d96339204bc3f901ae025c328844f080606b206bc3f90816025c1a1843501ae0b9c0e98ce704f20cac6d442799aaa1d143a097e5091a0fdc1678d0301d209e2195c3f903a6339c1a18d55008a10d46cf809722a6186c0d641d38686025c1fc843503a612241ca80450656345a1cac4351a9a0cac0218d0c86571c0c25f915283a712241fc840b0686074c239848d094235442838cfe83a712241a1809707f210d406b82e708161cd4328870506560444be997e500ba06a46cd8d5107da011403e83990eee1df441887cb072a36b4269850b01ea173410681d3297634fa195c4890686025c1fc843501ae0b9c2058493068603a43a08745059e1c0c1958f4d19e90cae04b828d068603a43818cf084f3194437187030e0a09e415a8e65065651546884493820606a41fb8d5119fe0a24802935d25a90fde3a1874507ee13d2244c343012e0fe421a80d705ce1d0c3a2848919c65f9424684f509260fdeb088a1703a10b9e32886e50dc60b9c1fb44898912025c1fc843509da1cd432887430e72134408897d30a1603d410685f103e63372268c48907f210d4670834319ae102c04b870319a2124c0d492d50f0e4c0c25f97708927335c66882b50e821d1416787050e0603a47328cd289130fe421a8ce1074613041a18cd708e612847cb8cd087f3140404b43f78e061914bc441adaf9e025a06bc0970ca21b9437187030911025e37186e7012e133c268409789d60d0c38180971b6e355421d83f70ce9025ec0e84eb0816035c1a1850f035a025c22084930a7e14dc2a083f90eee1534c208d448a9b102c03e43f990624b6c1fc8d451a8e0a049824537881615343bb883125b614dc20583f9850e5fb41fc94bd1ac114fe1a184eb01ae607428781ad012e1104249840b0a7e08c497485410a9a1ddc4188d77297a35d22a6cd3900fa34d22a0c117136501f6143807c8a7f1d143a082c70a1114de2058d4d297a352a284c7030031025e2058d57050e040c0228096835b143cc0e84eb0816035c1a1843b086a355c24982870206025e03d87770ef24bb496d87852fda35ac28482e51aae1d143a08231012e045c0888d43059e3414a0e92d5035a34ca04bc0971ed2297c69493cf1a6514b63a287030e820b3c00c407180e20ca4c0d450f8e861d1439c87410a1e186cbfb44ed8dc61b9c268c4d10aa913ae381867b0a55049e3208127007610221fcd7ed1ac5035e275861b068614b406b840b07f2335c6ab8d4d0882124c6a584ed2ca90fe666e852d1b12035c1fc84411b1d0fe602284eb0a5a035c205861b089e0fe4143810300f61ddc41892db2fda358431998511b311326205807c87f30e6c022840b0c360a1c081807b0eee20c41fc43f78816186c6db8ce71b3e110402282870206365403d839b0eee20c496d83f7099236e43198d69043a510206bc52d06861c0c069853701ae19ec6db40d799ba034c3828429083a36441f284a1050e11cc06b8cfa8a6f335c6a6841d1aa914b629587032ee514ae6db87430e8a1ce43a0850f82923482284c2791ae1141e1438ca7293113aebfb8d8e89770aac00c44938926337c0298cd6868713ac1a187032f120d0c25d84030ca2) (ReplayFast.packedGroup 6 0x31dc354865306920eeca4084e11139093e0dd8091046a02dc1c181470ce6180c47c914d08c2535a11ac15718ea08d43328af8846b051c0ab8c75046a31cc62f84f101221ffc12083cd259231dc3398bf70e221a5464886a7113908d60a380912eba06ee0ab8b5917ee2eac0378af882af055c39481bb0d2a048638081208377093c0a381bb0ca258120ddc147049e4a5c39480910c02074434a82fb1fda08f458e8b27155a06ec47c80d3162658143398234849f1ca43008ad684870c1cb61423591de2caa04bc09724f9051e0a38907046a2ca460981472f3a22ec45791fd182631d4a558195179d08d611a872918e908d600c8235047a024447c8147046e22c4121824905fe2eaa121cac31bea2c4a11ac23502ae2eaa11ac339028d07463ff8090818b1a9c35480c4835b1a641e5866314d1029e27780d2812302440a381d1252e029c0d68ad70c02304a103c7fb0ffa47f440f93f52531029e05381ad040e0f120d6c0a702af0bfc56140a7975607440488c79252e2fdc18380a701a64abc63b8c7528ea2be2053cbab03a2024463c929717ee0c1c57c8c7528ea029c1218c76814f2be42058bab03a2024463c929717ee1d5c4e28a6f040e055c12481ad0cee1c4462f85fd11a61a842d28241014e15141d6810b0d4e2a343a785af301d081e10386950d322dea103c20701221a5466442078d26074434a8697040e3292119c3cb01a502465f8809083a70dfc23a41218242000a0e8c1d1049e2eaa0e8c1d10a76290a0e8c1d303a2097433881fd04661a5c62384ff027a3294a448cb084671c04ac041d183a2074e59382ff18e507460e981d1046608d4127caf90c0231d211ad28d078a096c40e423388fa2eaa0e8c1d117ee0bfc56b41d183a2074e5108a430c022a420e8c02f0626587c0e889c516b2396c1c3838927aa3c5488b8c75004600e41b388dd11a652ac63b41d183a2587c1898233198a2de438c81d3289654bc11a41d3805e08cc66086952c3e2de44fd81d30e020c4c1c3838927aa3c5488b8023007223749018cc28467074cb0f823316f61804556423586ae0d3a119c02f1e9e0dfc0fe83131cb64f5415086a3070e0e24abe8e3b02fa445c06780230072237466341d3ac3e0c4c0e48b4517560a843518bcf2afa033a0e8c237116622c437d81d106ce20045bd41d1846e22c40e888bb062637cc349836718ea199c66041d186ce2a420a1c02f028506b612488e8828f33240a38bd28123241c609865b179e0c1c0488fd9047a5224074414f8dba32d207fc90701d603fc0748baf18c61a5c11e86fb27f105263058037054e0c641b782652ac5042e3058037004a18e4646838481ff241c0758a730e1a52241208baf060e04f4a51866d15f903aeba18329120e1c3439080eb01fe042c94c970f2726234c46a81f70ffa204440597891e6e263c15586a3029e5f040a494d52c1e19b425c8aec829f0a3c15091f516cd042e48380eb01fe042c1cb81f7251a16bc4c7870d01ae052639089050bde13f4074823d2b12504a085c70d103a58842d786510e425e24960890481ff241c4c340eb8e1a1bec392838f11621af444440d78ff647f454b4097871e4a8cb3d86ad009e0ab46c5407f8cda196403f88a50d82281203fc4e910321b0446d8b6280e31cec16f97c0805f025c03f80710dc61b9c506802f00fe1b94381852b2bf65e2204bc48700e101fe3818d49120a14aa017c0711a261b9c0b486e30ab201c468987410e8a00bc12a805704b212740b4810d132605ac27286e30dd226841aa8096805f03ac0a480ff00fe03ac4fb80d71a2601c43a287030e8235546db8447087e11146d78d9f1b2a3d34167810d02d2349c08e802f1b6a26846c640ff80fe344c3a287030e821944085814f1aaa03fc7a682c7124236320a7c14901d5042e07580d700e210f40a486cb1b5d03fe6b48db70dca1b8c3818d9f0c96130a075c0d71a2601c437186e7049e035c03f8d1300e21d0c37187450e721c0c3a086e702d234346908289166e1834bf48d1481af01c43a2874101d62ffc06b40ebaff601c206bc07127ee01c4689816901ae01fc3a1874503a203ac08580ff00fe1c0c7a6410b9a1a0ad400240eb81a601c437187030e0a1b9c5c08b771cca0f2c68a8059277a156a06bcd1302d601c203fcd1300e205ac03f409780e2344c0b4870301d501fe04b807f0b5e1a9c0a48f0c812f1d0c3a287390e061d0404b80d30cd619ec69040979a2601c43818169012e140c075409780e21d0c37187450e721d043738a0d1a4101fe68980710dc61b9c0b4855880fb1084069407b879e3032038c703029e01ec038861b00fa025c3a2874101ae09543f1821b303a040c0858d672fd64b6c3bb807f0816525433d8db08217040c0d680d30d961d043a282550fc6086c165861b00fe1ddc96d97eb021506b6381840b0cf62f2a0a7c07b00e201f404b81d3303a1d043a2825505961c0c081828d0502359c6b5867b0217102c6b5861b02163584bec877710624b442018d6282171c140bf97e51ac635949bc883b1a1e1e04b56407b80f6035c115825900be0954155936700fa025c08582811ace33dc6b0847f084a2562085c09701ae4d9c03d822b04b2017c12a82ab00e201f43818ce519b2334466f8283029d01ee3a080d726ce1d0c04b822b04b2017c25a803f04aa))))) (q (q (q (ReplayFast.packedGroup 6 0xa941ed44bfa5a629d45aa44bd8d46070c23043db80321fd435183db0fc5039e06c8213120e1ffc108820b03ee039c0798a61080f02340e382cc88031c8406c82130ffe0844105801903ee241c292808d059a27fc0e342cd84821c244898c7a838f01cc4838397104222cc9d08c032e72055e3288dd7151d03663ff81f7046e22ec41280d9059a158c26140d9846e22c442b87ff0426026c0e384bd01b2055c046840101a6159420344bd897e084c3ff809b039208dc45888110ffa07dc25e44bf838e084c0e482371162057cad986932d9e5f2a0abc15f02ad101ea8c84be838f057c3ff82130416071c2658407005207044ea44cb83da034c3ca84030edd071e10987ff013607240e38237116220443fe821103ee06b425ec187055e0e941848407097a14c426882491bea431405e8b18880f084c0e481870ffe026c0e382371162215c40887fd0a0607dc25f84a727da132c2718f11017a328c2038c60899707243fe82af0c1e56ca0d6c029035912fe10982cd03ee12fa166c1f7046e22e44438503059a16bc0af871f27e21b3c04641c784261ffc0fb874b070200040de81c7094e134426584e3adae2d6a265c5030995134625385030e425fe4c1541c7846e22ec41288b10ffa130c0e38503097e132e16685af26ae16cc04644c3872e090225fd6d718f512f639097590e1660cc28196fc87bb07dc328815f07ba03a410987ff120e300cb9c983287bb057c328872107ba12f447c82131a76241c5b444bd82be241c1ee81670ca212f427e80ff00f653d43648f82897b057c48383dd01fe300a25cd00f21763c9c8968fbc878f0f1c06944b589ba4f8a23ec47d1905124e12f8258815702ac2ff44918b66574446086d72c2d12260c982a1017214a2243c701118112161bf86a5054205243f1447d85fe2cda23ac37f058d11c6000823483c7078c046444b9c0615dc72942eb8f32112c06940bda47a08f405e402f805e0baa22fc02f1bdd113601788d6868f00bc1a340e3805e038a21ec02f119510d60178490884300bc76b4153805e054a20fc02f11b90ffe01793fe87fb00bc49c4209805e08221fcc02f0c690fde017912a87e300bc45a4275805e09d21e7c02f10050f2e0179214877f00bc52d43ad805e29521ccc02f2b210e56017968a871300bcbc54387805e5eda1c2c02f2025070e01781c286ab00bcb9b4343805e5cd219dc02f25390ce60179690865700bcb0e4303805e4d3a173c02f28f90b5e01792b0859700bca1842c5805e3f1a142c02f1bd909e6017942484cb00bc9ba425f805e491a12ec02f0bbd096e01785e2849f00bc9144235805e1d32112c02f0ded069e44085da825b1bcc4dd83ff025904c60b4813102ad06363518f4f1cb60a840ee89a118a5055e0c6855c8263055c0b581a7010a05a4041843f087210f409885ef031b16bc6e541318a061c840988255031a56fc2b19599170506368768f6f20f243e429985d500e904c61ff822513fe002c01e86390d4e3a92005c02f006e5a446ec800b247d024e01783db01260c9401e80e92d2204c40c68dd8844b49cc04981d1805e1a8c38f83ff0802000436789cd0b92182c07a825905360b1a0e3c563057906ee0008f4f035b293c54941a7a7be10e4bd44093812a024c4c981c701d1055e0ab81ad00ae05ac0b489930376069c12a41bb9be6051c3d586930d2e06ec55f82ff174d051e0a38ac08377023427e85ef0b5e021411b88b110d63ebc22a851717ca508407a8439037506b60ab816b02d202140d684fd290617bc2e287210032074414d8b9c83a31c8400c82c50a2e03d20ddc0f31c621d4a0d6cddb1be5069e29183dd27de0f6a0abc7210106055c00c82c5034e0f7428f80e8834f07242b1823711620d9c5e441578392158c38f8137158a051e17f8ba8826f00bc12b851d277504b6017871f06761bda05fc6c31c85025e2cf808c812338140964073920e0046039801117f21ffc07f4011893e01cc069809101fe29645c9801117da0bbc7bc89d9182d004607f87091332296435187210542028c28e89d90b5259cc4a08bbd2b6e305c04689b5002102463ff807381a601cc07f8a59172630246064073835201cc12089cb17f22ebc2b2830727423e9445888af026e04fc3fe881110ae201c0488c292be64a9c393890b05ba08942d781df012d02462b293a1115e47f445886fb0122325444440978d4e025c78883bf0369025e04683f10b0a0a1463140738352025c4b88b9317921594ac694ff254e1c9c45885af03b2132c408810705ae069c2d9808d26da16849ab80731741025e24f86a3070602fc04b93a1116222bc45d87fd102247f45c2823d058e0a3c27483ef17d9025e2b28c3f0cd60bfc04b40bf817e1594606866b176e3f6205fd3a1116222bc45d91fd01220fbc606409190ae1fd404682a10d46144c92f80bf180e3cc49c8408d805e06ec069815718ea051c0e88241011a024427784f318be31cc6518757242a30941a38b59035a2eaa046c15718ea08d463b81bb01a6074412083cb0c062be45d580ed049e30940468dff182259ca127c15715f202440768c25153e023211ac157012208d496483bb2bb2090211ac1bb01a60f2c96441bb82ae051c0dd823518ee19ccb02423582ae31d457c870f0d52224c70741bb82ae31d434a809117ee1c440dd8235049e) (q (ReplayFast.packedGroup 6 0x9045e480eb1515031e03985a527b501ce00a8317062a0c4c11b88af23fa22c443587fd1166180c37d807306f21a840b182bd1856237c234808d0ed62b94063832d0b520f8c2a1416380e600540b1803101a60c5c18986f50a06241c390841b034a3a2c10084f31cf602320d2c7210eb20e120b1c6f520c103d6112871304fe0edc1bf827f05420e6200ac073093e069400080150d42180c1bc8303011a24dc19c871d044a144411b816301ea03740ee81bb0b5a02dcb4740f580e6127c0d2816300020054350860306f20c0c046893706721c741128511046e03d40d682a1053e20341e781bb0b5a0aa4b0892aa837722bc8fe88b110d61ff44838ae50136072454a813d074906b6301850309021a9c1c741a58c060de406f80ef0536139a0b1c073093e000430186a106f224dc181832b067206b40dd81a5037e495413683cf07be02d40b184f9056648e20b1c1630b8a002c0fa41bf8c060c0c19c81bb00021a841bc83912d065ba40b181bf053e0f3c05a88c52ebe05b20dfc0010c060c0c34793b92e3217ba0ddc2a1302a3c520d6c001002a180c1bc80b7041a406a0d0c037037d065649980d281d70bbc61f4093a24a023203fcbf1120e1c845638adb00320c1c4838afd01d61c3415583830126035c03f832115da08f491b415b84f2107a047c0dd011d04b60969295016a09620abc6a509622e5c25540db831e064c05b83830d4a487c24e80da829b13f42d2846707b104b614f8dea81274d1445791fd07de22ea042cc1b17b60654640407381260214069800b00e6057c28183290e42006433d93f70556028c0f688d0812701cc042850501a61c8404980e9003219ec60880a32b523072049c0850ffe0f94039850501a61c8433d8c1c810b002c0af816d0e42006403980850106002c0af871f080a1e542928092810b1c840058503138204c433a91b10e42002c2818019014627040988675067a020c042807302be1c7c19b82090a3204b422481d1012504b68f98b2327161572039c72100321c7c0af800b0a2e1eac1a9807317ca1714bb59543247e100c6f98693259501ce000815f0016145c3d5871f02ae04ac39d8a09029a04b4039983701e904b6005871f02be1eac000815702561cec504814d0a2e0d4c9d789b90162056c980825d09260684096826f169106869cd86aa825b59c497e9255137604b41d480d324ca4fdc60e415b8de21d4a0a6c14d01d1055e3a380350b4e28240a6d4cb182206840b684e500ae0cec8558dc909363a72039c0df038206b2005c721001601cc2f385e1003204ae00083fe80e71c84005820f042e04ac3d5954302be48fc9da852700e60534605876502d6127c4ff86a30fda096c26a85eb01ea0a6c23084e71a36125c229414d80e604ac00587ab041e1c7c679815f2e8e1c849ea801880eb23342b28a730c562eba005c07502ae04ac0af871f0a0601cc00581bb2b2a07040ad826d15720864265814d1b7906ee005807502ae04ac0af871f0a0601cc53b9683069e4bf4b7983150f2a034c0f6891b029b62348c7400b80ea055c095815f00e61c840b5814d00321c7c55c8a77181608dc45c888711621ff40fb800b0d9e16bc0f389a5099623142ec833480171c7c00586f50a425d1a005cde314ee5a0c38f800b004600946f986931816140cbe481bb0432079c2ae8403311a034c0f691b08377043c08b8dbd059e100cc4683ad183a034a005c71f080a26ec00597c904da00f20a6c49f02560c4c03981d3029901d6095807300ea2ae40e381bb03a7043c2ff41c783a601cc53b827300e629dcb41812b03a62ae403a800102ae08dc45d88251172221c45887fd02be07dc92a8dc9060a4c042d781e7134a172c4628573047a096402f82af0642071c70f928d1751074e0398a7700ea04ac012803700760c540f2822f04520c0c92a81d32d050796095831500e629dc55c8075000203a4352848b03ca2a020dfc3172d7901d60ab812b046e22c43dd807303ee1c840df85af29ba0234129828b0b66072403a8a95027a0ae2129c5b3094e08dc45888570ffa140c39081c900ea0b3451a41bf82ae04ac11b88b9110e22c442b87fd111e140c03981f70e420a942538253037e072403a82cd943a53d20dfc4a70bb2071c0df8b432b3237da152c2371172221c45887fd0e420a2c15281c716420bd412042a5839201d454a81fb2a390a2e53f8a3684a728cc51a81c78ac617620abc12b02be1c7cbd0851d03ce4fbcb12412b80e6241c07f80e797f2036617f8ada80e7036410989070ffe07dc073800100e604ac1cb828b10420a94913412b975e2fe4c198c6316e22d72039c7ff0426241c0fb80730e1260cc4c2812a80e703640398213120e1ffc108820b03ee0e5c41088b32742300cb9c873502ad039e390821301ce16b43ac83f68257090463d82cd268e15ac04640e78802036410989070ffe084410581f701ce1bcc37587090256094c2d096f7038e090463d8baf17f260cc9a38307121616bc49242a596d6158c20b425381b2084c48387ff0422082c0fb808d2c4a0b3412981c68257036410989070ffe084410581f70052592c20340e781b201cc10989070ffe0a941c680e70802084428583db0e361e54201822502ce0594228812b07ba45921edc72104261d643848fe9097e275425e8c4e854b039c390802913aa) (ReplayFast.packedGroup 6 0x92c0e981af1f6d00369ef87ff23ca03044ec803104e65d8c1f48fb700b2017473a8f23075a47540d781e503ba003434d81f703c100360b6854f0019078613986fd216e07848338577251d06be0d881af216e419c0f0c1e12eed083683391e90aee47720aecddf1f660d3c7db41379dee41240d78f828183095c00c80318062147438b93db049a0be49ef965129120c0c1dd820d04ae19cc1f084370882111409b80c1189e0d0c2ad815902ba059cbbb824927322a1c6e081551d96307c3f483491e6d0926328924d1e6d0836126820d0ced084e84c81c8841b1474106931502ba54e44ec93db06061d1cb678336841b52249ef824d27b60c0c3a3914b162e436a082c24503f6042408285f683db079c19b41bf9cce15dc739414d8c6e19da018c031052a3dca018c031003104c6098813d029904e615783150b5653ec0df9311027223048fe93110dae08320dfc5a7062a16ac2d9809b0dfe16b40f687470172061c34b88c1262e1d2c0e483630622260c15681be825b1804096420d8e8e484c22e8754838f151c17541ad806e00ec305803d054e309c34784d900d9064e0368fe6831f137c19b40c5879a0dc205cc019002306b40c78193018a01fc00886a300524cc405c40c5818a276497881ad0626065c0bb820d10da2354351848912de115435391e32a82071a106d27701960c14abb967283830a841bd41ad818a084c1c080c50b4e072a062c0c5062a1d641a340c584e61a540e086fd0d460a849ea80c50626032c18581ac8383094c0e0820d02ee094c12480cb04e61ffc332869504ba026c17e861911a6223493f961b04fd094e106825302ee09cc37e8490817302e44ce420d8eb20f2a0d6c20d024206b21f9ce7d184638321f7cef7056a43721b8c6fd06e10926139824901950f8e7088c570a190f7e1ee8add0cca306a1eec65d0ca62b6a06bc0d713d10f6e266806c80f3102c03c4237881608da1ecc40b07e90f5e20583fa81a70fcc06943bd877a034a1e8c40d01a50f3e20a80d28793104c06943b78832034a1d6c41d01a50e8621280d2873310c406943918852034a1c7c42301a50de621580d286e713cc0694365881e034a1acc42701a50d4e21780d2869f10cc069433d8ac2034a19cc66f01a50cde2b985ca866b15cc406408d8b260232196c59701190cae234808c8337066c046432588de0232190c58301190c5e2df808c833b06740464197832e023218ac5a101190c0e2ce808c85df166c04642db8a4a0232142c2850879036e04a80da856f07dc22d40fb81f60ada166c0fb1e2d038e071940a857309ecbf6412789ba049a13cc71b080906d61c0827880cf019c0da426f86fe29f2071c2e501c504e6387826e819704e417f80ca855f1a54139411b8b5e046a13fc27f0c0652ac13742a9a61a09ba152c66301a50a7e1888130852f0f24069428b8892104406942018392061c0fd898283eb07d4125820084f30c6c65e422786fe089a005c00b212509ce005847c818b002c06240078016001a00bc00b002d09be0058b3884bb002c657425b801630d2129c00b18cd090e005982c846f002c2b6420f801630b2106c00b18fd08060058b6e83eb002c5e141ed801632a20f2c00b150907760058a9883a7002c51c41d180162e8a0e3c00b181d07060058b32837f002c5bf41bb80162d820d6c00b183106960058c3882c7002c5a9414d8016310a098c00b14cd04b60058af081ff002c58d40e980162d32065c00b159502f60058b24814b1dac4609277262e02f203fc3732aa101ee12185d12c6100562d283f6801701ec005849f002a021400a807f0cda4d1445791fd1166241c37d93e7295632aa042c3830b5a02dc47c80852996096402f812d2d1d0216351860b0c720a7c23080a480f71c8400c8721002a5e244839345115e47f445d86750d4601ec0058381019601fc1ac808522a202ae17f8bf880f7002c24f80118702602c055400b829a127c00a807f120e002c00880ff183601ec32f92a311622fb43fe8bba80f7005403f89070af2306a008c907093e002c008825701fe01ea005c49f13fe1c7c0d2800b01d2532c608816301060cec29283248017069411b88b710fe140c19480150e42057c00589c102c604c433a847308163ef425c900f217622b408e81d70f4e06b48e58439092e4764c1091e0835b20ac0a68015120e01441eb83d10c560e841cd86271535069624f800b02be0004351816d27ee2314044d3f70111058e0af800b02d9053648380152e862f6a08dc5b30125031eac4923d0235023e17b82ff16bd01d617f8b4e802b005424f40739722023201ac60305be09c435a8480802b01fc00a86a70cda0e3a00ac71b0c06005424082df120e0044201864e802b127c03980150626485c03a8317060a08dc45888110ffa22cc063814d1be6376c190823d01d200d41c186ab2d1e0a3c14d80b106ca26ec0bb846d011d053637d86d30ed5023e90b808f0d46180c4dc8a8d08d5031e0398015242e01d418b8315060a1bd411b88b10ffa01fc2cd814d064208f407483470b820a5c063414d920e03ae17f8bae818f0e0c190823d05b501d600a86f50a06180c541801500e6180c1bc849f018e034c18985a5062e01d405b83832d1d031e35083df029a26ea03ac237002a0c4c06380eb011a22c442b850300fe0bfc03a40eb920e))) (q (ReplayFast.packedGroup 6 0x194407c801d1afa017c38c87330e761cfc0718b3515fa0bec9e18ab119722d2435588f9034238d497e40e3800e002c34a817f00be1c64399873f0e76060c1949185026e19cc32880f91afa4f0c5648b31013a2a945a480e304d2002202fc00b02fe04dc33986511afa017c56d818d15b9017e005900729a6461407c90dd003a35f402f916323be2e7209bc8bd001503e6005817f0fa2002c00e809502fe532c12a82ab02de461c07c917908f21574a8a84c704b207a416d821b045608a419a913f00120d6c0dc82d905221f9498183d907ae0e8c312917f1bf2462a07cc00b02fe1c5c09b9189086e10fc8b88e3d01f2096412f854b02e103e6023817f230a016c77b8f8301f214cc03c8ddd046d05be00594d30e2e0074a21917f02de153c21089bd04b105be12a82ab003a05fc8bc847909820e8c12c83d9043608ac114825f106644fc004858b260e0b6446341379db6002a00ec00b003a22f202fc24503f632cc5b2401d801605fc3e88d7d0ca2017c86e801d048a3a6c34a82fb27862d2a00ec01d01c744fc14d89ff0542458cb53853d2d063da40b7405384f6437200ec05f21ba0074029827b0011014e005805f02fe1f44351804580022d2200ec00b0556017c0bf87d1003a002402287330e761cfc5a44045801605fc3e886ed01c6458a00ec17f00be437410f9185209201a40bd87770f9e011471e8445087e04dc8b8917900a60e6c1288e77003a2244afc4045808a13220bdd32702f5017e4c994cb1822017c01e8229045a095424d9163255a0e3209bc11f1f05017e0bf91852092020c02f805b1c7a45c477b81371f0603e474241839d52002a0bfc00b01161c54399873b0e7e05fc9fb8089059e002c045817f0e2a1ccc39d873f011243749fb8c5d240e46140fd83ef067a001c0c14089811209520bfc0070016022c90391851c7a0eb48bc863700120e448b8914b2316186c0bf93bd21ba0e7c02e94451dee4b6c3bb8d7883a312c41f2408b8116002a0dfc4dd0d6d06ee25481c2837300ec0dbc9b5053a21720d7cb9325922e520cdc6970d2a301a0c9c19305fe09020c9cb210326026c0cd92970015066e0c9809b0482066c4d841a583c6002a0cdc00b2e9a194434a8241024243cc56a4193840a09020c6c6952785058ea69800a81db08cc07640a38b5e16cc18a80a282c30a9419c8ac682b70dcca31413981f2233a098c00b04ee0b2c3789510825f10d422f83da825b04b4097813102720de40df8e08827346fc2bb905482630e641c7844a825f04bc1cc838f1cb104be7398379238904b61f9896d0742083207fc0ff025a391c1c891a0825b0d941e48e4c81ff466c72283ad232d03ee4be88f5142103d61ea89d2805b002c339802c81d33fb40e440cb85fe2cba064ca190c0228fa060cc4f039207ec7f640bd98362f6c1e28c808177289457e8b2f15b6568456340b9839202a65118601152901b64c48a1880634c0c0db401f936a0ff200cce3f22e60f248bd400b800e002a00bc88b0ed621f442c84428023175c29a92f88017006406580170016090c15789c9003d002e00b80cb0e020abc005801900221cdc40280a8801708f400c80cb002e0abc00886a30016000414f400b81960abc008806d001604f438088c310b61cdc4028f5b2dfe1b7c0d28bf304e5002e0658701055e1cdc402806d027a230c42d87c30d463d6cab7800b0dbe0eec1398233037213f4018400b900a04f40088017001602960008bde80db0bfc05e404d867a08cc036401f8022083a00bc017097602e409c82af29f6029406081630c8603a4184801f280a4ce494388891306013440c887d05e604fc46987492676283c27480bb01f633b4365880e818302e406080cb025a09ca060c13901960e0c052804d002d029600b80a505fe03fa05dc1bb05e60d7c17f8d8a814b0064a7d80bb055e029406540bb84e602e409681d0816b0cac25840af83e60cda054d23d02620c9a005c00b074901b61528e6280730dcc0fd40238fc608a45ce40118bfe0a841bf86a30022008c05a80a915cd008e008806d00460c4c9ea82a106fe56ec3518f5d007204bc094815b03fe30ba01cc31327aa0a841bf95bb2aca1a8c7ae863d0a5230bc064815a804701b418993d505420dfcadd86a31eba004406080230072067405780bb01c2064a057c6a31eba01b4060831327aa04bc72d833f054202bc527818d08c612d434640c1854200441bf80c102922ef463e40c186260a8472d83410d4603d431e805b08e901b62ff806d1c22004415086a31eba09cc1bf967315ce08f402d8bbd136a09bc154406d802217fc150885d06320c6c4b7896b09b20dfc1bd86a31eba03040b0819b00da02d4186406d8176009c03641618542217418d896b06fe0dec351977706562b9a060c2a110ba0c6c1bf837b12d603740549777064a26d2051c197011900c604b832b095500361dd84f6800f00c40608905001a09544ec8031000e0304a44825a801b00c4051800113b20582003d489000e03044ec8504800f52240038031018219ea003c00706064f6a003c0c1000e2c5c8ea91e505160eb41d583e900b239d2003d1dd21f200c41398007014607d2003d1e50ffe003401c90f9006209cc0608297238e0ea48ea83ad1cea42ac00380011189001e3ff91e5018247541d68e7521563c8c0188273000e) (q (ReplayFast.packedGroup 6 0x1ac1dd8d1d01263dd416a8e6f1ed6012c13d8495056a087409980d303021f4c31f825081270164b63836880bb002c013805d003a02547db88e51bbe024c7c6835718ad017600380951f6e18dc7ba861b004e0ea468e83eb2b5201747b581330009021e0038e14804f002c00e80951f6e3ecc7cc83651f460e446ef85bb1eea0b549fb800501fa01a4396802702d6021c0b48f6301be3cfc0eb80a307660ec47d48c41015e3ee431881be815f4744262878321a6526415583891ed5028e005801d012a3edc7d98f990722377c04380e106ca3e8c2dd8f7527ee00143978d1d0812186c0998f6b04aa51440954027812a3edc7d98f990722377c9fb800506ca3e8c2dd8f751a3a009c02b946d1ed63ee43548132812b02540518f990ca20574005801d301a0d5c06e93311f19028e1ac8fb2812b1b047dc40939f660e441d68f991e7a3e8a046d65b001501ee016809b00161d5c12082ff00ca169c12082ff00ca0d1c5cd40558016596c032402d805a090400f80550d2a18041e28ad480ab0154016801f048230345908711078a0dd49d286970b5e024c64f4055805a007c120870100aa01ec5b2823d05f61a5434b8b73193e23e403fc193151501960c98a1e80ab2b543008c0c805b002c1ab801c803f002c00e83570023002c00f8011029e3e348d3805515762b0419e8533158e4b2417d8ac9154200b43ca8403245e19cc4cf82df173901560a780111f1a007c7fa91a7023a015419e805f171a06a40a2879b25da128cb9785db281e4a6202ac00b00223e3400f8ff5234e007408e8055235607840b5909509461e9c3d792c3107653348cc8439233e030c28c847313d63c0424b978123450156005814f00223e3400f87170b9a469c00e872f028e14cc8cc8445086e05b40e9855d1b7a030c12a8f1b03ce0e1410c401f803a059c00f81a90022053c2e68055003a3e3484a91a903e205a472580650202010c046905103aa047c03f8141066e1e6c3cf84b709b6137c26b88310302467c8d691a30d625fba046d1a70a9e510c8cf8de7234501fe08f89812a9901562d79098803f00440a7801d00be05a400e8167003e01540058f8d212a426472591a70a6606c40fe854923323c0455d81b900ba1c5c2494055801600742e68167029628fc1098a3b14261524388903105ea4be47c68e4b060a0c3c5158533147a21740dc91990e2e0b14a14401f8b5e173400e8167042500460a7801d003e0cfc0f7936f071a0b940b3805500be01fc094836b02d25ddc008808d0b6e16d404a8a131ce217440ee4095812a17440fe8e71157502567b1907f1c2604ec0cc408da16a11941d78aba8023002c00e81690dfe16bc2a7832105d60eec008833d08a219cc39781af046a1c44349931080ff007419f8e1102ce0e341ad936f05d20b941688c5703de1f9c0a5807f011a16bc2a78095060a40c40b48b87156e07a451d4095a4c602540aa8a3f05f628aa04ac83523ae0baa046c2db011a1d1c3a58de106f901fe2e685b3066e419485a8fb5226a45640ea81ab023e079202ac01d003e0cfc708816726de0b9462b81ef0fce0e340a5814f0b9a0e040b48055012a0df40e586f5060a0c540518337206201fa04ac5cd02ee065c2d9876d066e01fe2328ab680ab007400f833f071a07bc0b48e1102ce4dbc1728c570fce052c0a785cd04822e345608e7103ba174417a846520622d0c0578305032e498a00fc00b029e007402a801f00fe0d5c00581770b9a0e3462b8b8d032e16cc05796fb11a621ac38b85590a2215ea03fc00b03d601fc0bb85cd003a0d5c1c68c5707260d6c0cb82d105ca16cc057876d1f6a403489a9159170e2adc50582f5044611643d3401f80aa053c005847703d6173400e83571c220c7c38b83d502da089411d800b010607ac00e8357071a315c23b80950e2e0f541048559015e067400f4055829e02c402f800b0b9a00741ab8e11063e0e341ad8c5700aa035451d8a13024606143f89031201a0bd41828f4724c628aa091c00b0e2e0074831876d067a0b6c1c381da81ab07f41cb901f1f96208c091888724750156005801d06ae0e344b18abb170e28fc0aa816d27ee015441a837f0aae2ec443d8279078502c600581a9029e173400e8357071a315c1ad80b10b6602bc0c540b180160d5c1c680290702315c70885cd062a12940e781cb0fce274c0fb816b036a1bd418c808d01460cb40f985db001e035402d8bb90162220c0688b41111107ce0058c5703e64e7c38b82db0ab60ec41e141e983fa07720edc2db0f2a076c50982ff147d076e005801d06ae07a4091901f03b640d20f4cfcb1fc2076e0fe82148247076c09141e584464f420c5d00d030a4192091d3cf0246062a0f1c7492b5507861468e4a83bb41fc1408e1283a7392c0dcc28721d1053e005801d029e07220bfd74d0015053e1ab80f9001605fc38a973b0ca24abcb2d805f0dfe1c440a7816f1bb64c446009338829f2aec5d783670d2a08cc404924d029e2a220bfc17f1592068617f8bb082ff03e40bf8557157505fe005965b00be03e437f816f18de05c617f8abe82df002c3ab85a50d720e9c2f640f9970e038e17f8ab680bf064c52040458e9230ba00ec01d008a03e486e805385fe0912022c0f9003a1a8c022805300110116005817f026e19cc07c8044803b002c0bf81370ce6) (ReplayFast.packedGroup 6 0xaf2010c1370016038401d81690042102400b806b00ae36f2010c045026e002c01280951c2200dc0038115021a00b407080dd007600cc023860501ae024c39d873f023212740cf80e5004225f407e909917aa09d42108355066e0cacb6388f5007228c48cc40fd944628d417a8a7081cb38541454045826e002c0128095006e043401680dd007600cc4da8045008e181404982250e7e046407e89d2808b04dc04a8e1101be011201cc37314f5002e01c800b0ced011601d8025006626d401b863d054e01141bb40cd8dfe1c0402f40ad86a60f3c71c4039801600ec01c40a98076009401989b501be0a9c644403982760652015c15f1b79002e01586a1015a00ac3a4803b0066009400589b5054e0dda005c03b004a0fa400580ad01fd002e01587490e8e1cec0058033006e00943028047007651b401c85051a56151c1aa831705ce04bc34840398076001c01283e9015a00ac3a38693006600dc01685f5025a0b9c1df8123060a10b4072816d1306153c01c83a100fa393201cce9f0072026cc1b8f5b015102b6708804700561cec04a8030805700ac056810f022209b4066410f805609b4012803b006626ec92a40cdad4e146c2ff8254815b00ac1368025007600cc4dd800b006e181400396c705d60254066824e805700b4015812d015903ee64b8200815b04ec087402b9c22001cb6380ff0076011c162800b28da5f02005c033006e00943028047005a038406f803b01261cec39f806b00160b9c16b8225058a097c3258b57136a35bc470802b00d6046408880ad0246385c171402b9c2200b406e8037033e0b1c70b811f01f6018c091400b808e024c39f800b01fa00ac14c854b1baa0dbcb53402b808e024c39d800b01fa1bd4035873d006600dc012860501c2037416d8337024e08c4115864b16ae238401586850225049e0238033006e0094302802d024e192c096c54b02d9049e0238093000e1cecb63810f024e5f02089c2630259043e70880fe81fb03741ea400b805a011c07e82db01ba00dc19a804701261cfc39d8033004a0a9c0d6800b069503f6049873f0e7a072a016c10f01c2050401d80fd28da005c003817f0812190408b81130059047e1b9960c805b1cfc39d849d2d8e095466a8e170a36313c588820105c6470c19e802c81fb085c0a2814f02921a4c01d80e10282043c08b8113081218dc00396c7028e037c7368155023e08f4116822b01fa3224091842d1306039208fc03b01c2050408781170226102431b80072d8e194430d811e82ab05140a786a1029104e619e8138829729940a5414f807603840a0810f022e044c2048637000e5b1c328861b03c6000410b8e6d04aa047e08f814a8293085c0a280e100760504204810f022e044c31b80072d8e051c11a849d0ca2186c7368255023e052c65984ad2bde052404b845500ca546c100411f8c76047c03e83531c36371c0998e26823f001403d8533023d052e58882e31e0e447c09990ea828f1cec39f806b00f2335424e801d04aa38641714145807603840a0925b081200dc0198025002e2d5c48f80708283045c08982eb0277001cb63413986e6469a094c33d1fbd032e0658c7a82470e348cc838d234e0e447254107820e090208fce5504fa447a083c233078e318a005d605001504060d1800a81fb3dcc00540d7ae76002a06ad75d0015034eaf1800a81874abc00540b1a45e002a057d51500150296a06800a8147401c005409fa40e002a04ac3570015024e398800a80f31cbc005406b8eae002a02bc72b0015014e38c800a80971c5c00540478e2a002a01fc673001500c6399800a802f2264005400d832256d2002c00b004e001c006867300960aac00b823d0062011c6ef810304b250a401f805b1f320014000805305023dd47e893b880a7233c00f807b0ef21e14453809f090617f2023c0312ebe005a018c00b00a63ea400b804b004e003400e8fb30e5e1cb412f822904563dd47bd8069008e377c21f844502d601ac7d18f991ec63ed4b96810703b2131c0184047802e08ac7bd82291eea00ec01280531f52012c1558027000e0a040238f9907da11cc24b8005183e229c9ae813880a7005c02582ab004e001c22a80571bbe304403c8025045e08a41158f751ef6011c7cc8f1907d9011e1408103008e014c4674079804e005c02b8ddf0206115402582ab04b250a401f805b1f320014c1288a70f0e4c7c03c4057802e015c12c8027001a10fc7d184c101264c1c00b84e51eea0b5402582ab043608ac1498f7a8127009c006843f1f4611147cc95a31f6501ae2c486a30256000424c83d280a705ec3bb401780163dac013800d0ce6007400b827b1eea0d5ca058f8c802f002c003801f0096009c0068673002e2cd4b398aed2cee4cf200bc00b004e0034003807b003e012c339801d0e5e194468e8017031a2bfa00bc695002e063458c805311f21a945988a27014a033a029cb1911f2050c650404b8016009c00686731f6619440038d1d1e6e09547b58053048a1a545cd82fb002e2d2c5508aa51552573474a9544801b3edc025800b1f6e001c013801d06ae007c03d805d07ba2b6c56e86950019017638880d680970a0c14682891eea377c2728f6a801b0034b234027800e002c00e80951f6e3ecc02e8fa3075a377c01381691e7e3cbc7b181d720b603dc9fb800506ae)))) (q (q (ReplayFast.packedGroup 6 0xce255839502ad008e39f873b05be008a018c6490d660b22016c2f700e9009e0038240803b13c45c540199ae62ada005c2330d2a13da004c0a30e761cfc004800b05be008c004800b05be04dc0b18007003a00c4019833d004e053400c82e12c1500669fb8019015a00b2013c4e506ba06cc01340338012002c16f8033219e4bbcb524033826e00240058f3523220b7c051873b00661aa4be08b5e8067002409b800b1e6a464401886ff0d7a0bfc3548aa100062a8a018c00700431c8c120401d8146002c004804b00760d0c39d82df026e3cd4378868a80170024051873b00960084005803b02a61bc4135400b8116002c004813702c618cc018801d02be00da018c775079e1b0c8be40218016057c455400b82be04dc004863701461cec0ff826a8013002407880ef001600ec35b8021026e10fcb5480a30e761cf40b181f9129d0086c148009801604dc010843f00124ab437a9670801301340058021026e111c00e84450076028c39f873d0e760024019857500621a5402b84f100922f4417f86c304f6023c63290e3058e1a142554031826e00ec2238031003900ce0b18137001600ec0108447003a001c7368053166a1b2401940538d2a014c02c920315fd016634a8121090e541c56e405383922aec27882fb2b022afc550941b14250136010800b026e10fc22381630096264ca658c110676014c16d804d00fa0164597407d8096532c4c98c1106760b6c11e8137088e10fc34a81370ca2058c0748059803a16cc02c918d0aba17540b2908c80b3058c19b84df18ae253a026c04b0042002ca65899318220cec16d8137088e007401d8163001200c434a805700b216cc8c6818f0ee900c6364807c8043002c01d80a30e7e1cec0188a0900425b0470c800918220134029805900fb02f413080aa80b300ec09b865100ae01245e890f30341015e09b865102c60d82026c00b0042386460880092d82028c39d873f006228240268053a55a057c4de89ba809b028c39d873f141204dc029804d299602dc90f849d05360542029c163038a376c0cd804906e9013601d816302ea29dc55c82190d6e045c05086bb00390086018800b0076058c0268cb90d2a2bf45978ac7166a046ca3088d311b61ff4412802115b629ac9468a24804300ec0b1804b02be5b7c0b98021010a29da026c031001600ec051873f0e7600cc57f8ac9166a048456e96df06222bba019c6a90e1e001c73692b48063001c0058e6d007604dc32881630096095470c8cb311122254469803128c216bc1ce8f370b6617e416d97f080632b2459a809d1565002e0058031006500e60268f36806700cc00e81630032133ca9381748033009c00c403181461cec9fb800b0062160439f808880630954003816301461cec09b873d03f2007405393f719aa10b432886770c36052c2ba83e700fa4362005c0a30e7a1cec0b18007026e012c01893f711ca07e4c068059001636f40ac89d103a100c609b865102c6001c7378e1914ca00c4051873b0072007425085810012014c86f8ef9073a04cc08d815a80a7001c09b8e6f1c32028c39d8163007200c400e84a10b02299432880530d4e1dc434c8aa5155d014e0b18007026e39bc70c8031003a028c39d8039091a436c33b4031826e00c40298353015a452c05f4053a2f6452c3ba40498b5e16cc2e782db003a10ec057404582360dd201dc03f013d00e61718505003900de0258dbd245a1572019c03300fa0d4c71b4033a2e60e8471f4031879e0edc71f402da77e0072015c04b0ab615740f682da804f009c71c839122d9009e1b283ad1c6d00861a8834d06265a0a005c00b004e00940108095007600cc4dd802b0b764ab2015c18300a600aa013c00700160454016803b007200dc01390b321520d9470a909e804f002c08a80450072009c02b804901be0374016810d00620d6c10d81b10102469c80582c322ae08ac8ef90f520c64f247ee408180ae002c08a8007008a00e401381b1006e012406f80dd005a04340188081016a075c08e84a3059a1e9c19e82b0810300ec70a40378016008408a8039006e037401680450076009401989b501a6194408680e101be102414283f911ca0b6c70881b701ae09540548105096643d483a82b70182032a02bc00b022a011401c802701be0374016810d006200ec0128033136a0d6c01080e11d9e3a9c25187a70f6649d475d805708120fe404383d480af002c08a8039021a001c01d8f1f1e1e0d9470a8f068073015c06f80dd005a002c0868115008a00dc01d8025006626d4069802101c210241fc82db11ca38440db80d704aa02a41ea81050966020401c40318076009401989b5009605a4018873f023203d41628c88810f384406b4057801604540438e1100ad021e005803b010d034e069874b2f4a274a06bc03b0066009412340b5a0163ffc1b28ff880a3025c05a404581ba037c1c58021000e002c0868115005a03dc10d803b008a05a470a80570b7651b406b80e5004e42547fa8f0100a222a408e89eb077a019a072c07d1fee3e3c781909708fe27aa06bd19923363e2488a8efd1fe242448ce806905ba06c40eb85d50405015e02b91a1234e0f448cd405780ae467c1b2919880af01f41e79196808b028c01080070016043408a803b0e761cfc0358079093a007470a8e6d19aa313c39b880506e6) (q (ReplayFast.packedGroup 6 0x13400780030dfa199434a801d156e1c444ca401d8006003c02686fd0cca0a943298695003a0d9c1e288d3004a0f7c3aa80c30b5e2b641858072803b2b3c57f87110afd000e0038003003a003c73682ff166a0b04a554003803a003c30d82fb05fe001c736804d15b62b1c5908ab100ba000c09e8cb911f2289200ec023001e1cd40268baf17f2007457e4023809a2fe457e85571901007619c806f01622d7401180b30106385a007c17f000e007401383070e0200b43888043006257f41e2876b1112230412092771016234c98b88f9027e56243519311065e0cc410e800f2ce61b84798828f23ea3084614830115c100c6016804311f208fc17f8cb8804f00b4021802711f2376a013c0071cda0724016801d0e22013498892b50b5e1aa4b39838d0072009a016c02d006e006c59e402d803a00b464b8c4f008a32ca016c701003a1dac1e29277048a562200ec04d003a042479b802d0d2a3fb455b401d800e013401280d100860e0c47c86a303361dc4b39801d00a20bfc018401d803a0722021c0430392013402480470171012656c8601182d011e003809b039204f4afe869501760bfc63d4043800e03340218049008e013402580510c5e0362028cacf0c022fe2025c13d2a2e5684afe87fb047e47f408d9298808f010c0288047078a003434a804b1449011e026804680a303245394049800e0122023ca150c022962021c01b009a00d41b388d3077259cc1c694ab236200e484d85d1253200943aa403b8cca2eba01cc007000a07dc7368bb126ee2f6a01ac0eb158d00ce0bf81c8805708740484027847246c2012c02b0d521a9c073802515ba0bfc5fd402581f200cc5f08acf006a00940768026806b00b456740338066180417d8aa280671a5435180010c0200c61888acc80571aa4353802b18362fe4b8a82fb16a100ae3538033008e00c432882a50cca024c038802a80671aa456e8601172900c607c8695004204247f6402b8d521a9c56e8603020100963518639008e00fcbe180353136436a010c6390d460dfc15087e28027025c095400f824a077c00382410a2a019a004c0790011001600380090042004c012803f02d60f941758637005600c4002911f06a6389a002c0090056009401f816b002600841f28057000a39543618e5c800b002416a80310056009401f816b002600841f282eb0c36040c1a98281000a010c03b97030eee059c92b92db1ff25cbc13391c52332071c00783f8806300240158025007e05ac009802107ca0bac31b80571cae448414080588057009401f802b004300240188021004a01e401985a518160fda019c009006200840038013004a07dc04a8e7f0072012401f804702721a940e48187017213ec04b832b006500860038021157229dc01c837f00d900e60128013007200ec028803f00aa07ec1228373000a04f401b4055807e194479b8233249d01467638a108077064c5194039804a012401f869905f6091401c805e80430024012803f000e004c03c81f70b4a17b40a182170b5e00ec028869900420bec00d82f70bfa2862028c009012a01840c9805500a10186516816f145d01562d280550d2632540bc800b0655015617f85fd1679014602a8a11154232cc2fe40318012009403c83cb001200c40128079070a004c046803f06e603ea018c009000e009401f80311876013403c81bb2d8e0e142d6801303ee018404683cb063a018c1fc8693192e1444258805108aa046c0d34063801200c40128079070a001c01f804d00c230ecb6383bb0026023418e83f90a2201ec09480fa80c300240128079041608441e580470d4233f44c5403180120254004802500f216b401881bd07ed00c62d680130062078c0e740318012009403c8013011a0f2c003838503861a4c1c6803f040204e4010402b96220bfc08340138012009401f811700260bb428285e9228a01e44d740138012045c012803f00f200ac267879d00261d742384013805609540048025007e01e48a28631022e133ca93816b02ce0294ba3801301321d8c031843500c2042c1f8402b8012009401f91451d89009602380930e7e01ac012802b157229dc018806d8bfe0a84ab389a480bf07242fe80b88063180c004802b009a0e34023809300d62ae40b580250e7e07dc011864b1c4a11341e0803108060acca93812306e61b2499c8afa8063011c14a80928057011c0498025009a008c0048025008e024c39f873b1412059c105873d2bba011c3018646804b001c004816b00be57fc004816700be011c049806b004a03cc201802a804b00240b5805f009a100c023844f0062011c04982a304ca1cec16f8271004a181c1f6848d0d1d017e0268047012601ac02f952708ae134c26781310c91017e0268047012601ac0fb811f002201ec380960d067a47942ee82bf110501661f28b11177d015e01f863105760baa029c4f1174d013604a800880970bfc036400b8a26002c02580090466025406787f70692058434a877310b2493c54485390daa1b7411085fb009e04d40718333065e06243eb82b8809724bc005c009012a002c025852f00d60134a8b805305fe2c42029c5a5040d0136004809500160362025c13d0a2601ac27b8dcf0f7a1a5c6038bed0d32050c5a8400b827a002a024c06500be180403f403b80120254084970f048900de17d82ff1541) (ReplayFast.packedGroup 5 0x8cc00b8b99061e1a8c00886a70d86436c00f80010256123c09782ef0a090046003869505fe090411987110ca20044502827b0c31005e34a803f000a19445be8011176e1862008c651111a223c8fe889f0e9e1b342d784e106e617bc0e4400d80160bfc008400b800e003c5608ac70006005c550800d003200fc55d8009005e284c00581a480332b2400386a90e1e1a5453292b4801b003c0e48ac70006003c00680070d2a2b04532833d007e480c564400d800e1a54001800f002e2a8455d8a65001a08f43289339000e2b0455d81fd1426398c47c84ae802f006c007c04d000e2994006800f048a001c5678711060e090457e86951eb64ad40038003001a08f457e8a19048200243548aff003a0e1401f9673068e00bc1e68c33014e0e342829198801f0034001800f15b6001c56a8a650ca21a5401292b50daa1c3c00b8a88801f0c1c388800f072e5c3c0be8323103e208440e80690ffa202c8fe89e92d6e550402781df023a1ab4714802a801f0c1c32882fb078a1a5400780190d7a281200cc6bd0e221d4446988d505721ff440587db13d20104b5b400fa3fe52ac10e88d311aa1ff440589e92d6e013c12883b50f9d0036007800d000e000c3288ac1158e4c3400c401d94320e1457a4017802e2b72007c00f009a2ada00cd24f1592005e01f8232801f000c328804d1c0e2b6a001c04d000608f4007801d002e006434a8adb000608f4006800e802f003c001802100060954003800f003a013456a8017000a000c11e941515b632e40628ad2804308f40064019800e019438087371db22014ac48018802f005c001825529961a8c15080210bfe089c02d885d1bf214a200ec00f000608f400682ff009a01440074017801e1c04001823d009a005c39b8983100a56245f082ff1599005e0078003047a003434a801d002e003c026819b17f207345f6401d84aa000a00bc007009a000c11e800f018e05fc38088050e6e033c3fd91fd002e1af43a840178db21c445fc96c305fe0bc2007c00f0065004655d80171761003e026801d000e003c0118ddb00060954736877100221a9c0104023801e014c2788170801f000c11e804d001e0e3400e80232362175484d8039261a00d2011c04d001e004400ec0071cda007436386c105fe4ad43888ab6803b00ec55d4011800e01341c68e6d000608f48d88035261a1a547b380390ee247f484d80250ba24a62007c0070006304412a85cd009a0dfc007837300220f8c0e0836d25e1003e001825506fe304400e80db001d0076001848504a9005e17f8557170d003e934800f08f6005a007c029009a00f44ed85f3036a384462b89b28007))) (q (ReplayFast.packedGroup 2 0x904631804d17f20c1c57e8003047e00fc0378f5b020e0f940538b5d14e6035463d8505067a470a005c04d00220034005855717f1004617f800a80130024001400d800a1804005400580160bfc0068bb1009a0012006c61b009a0032002c00700160bfc5c3871105ee2cf4120800300120d14002803f006a) (q (ReplayFast.packedGroup 1 0x180400240018012002c6408005009a2bf40068003007e001c00a80011e6d001e003800917f2090463d806f067a2d741c28a73027a0b4c009400d800e) (ReplayFast.packedGroup 0 0x44002800f0002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40601 : (runProg 6 (evenMask 217) (s40601,get4 s40601 0) p40601).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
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
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z463 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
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
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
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
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3922 := (m.poolC true [31] [2, 4] 0 1 (by decide))
  have Z4049 := (m.poolC true [13, 19] [2] 0 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4061 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4089 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4337 := (m.poolC true [26, 44] [2] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5961 := (m.poolC false [3, 10] [57] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6037 := (m.poolC false [5, 12] [57] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6077 := (m.poolC false [5, 36] [57] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6101 := (m.poolC false [9, 10] [57] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6145 := (m.poolC false [9, 36] [57] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6149 := (m.poolC false [9, 39] [57] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6209 := (m.poolC false [10, 36] [57] 0 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 27] [57] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6325 := (m.poolC false [15, 36] [57] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6333 := (m.poolC false [15, 43] [57] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 36] [57] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6545 := (m.poolC false [27, 36] [57] 0 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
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
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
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
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h24 h28 h30 h31 h46 h56 h63 h64 h74 h76 h84 h90 h96 h107 h108 h114 h117 h120 h127
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u88 := (R u24 Z1182 24)
  have u43 := (R u107 Z2189 107)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s40601 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3568,(R Z7274 u108 108),(R u1 Z3 1)⟩,⟨(R Z779 u12 12),(R Z4650 u114 114),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u107 Z1796 107),(R Z5448 u114 114),(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨(R Z2530 u53 53),(R Z6770 u31 31),(R Z2530 u53 53),(R Z2530 u53 53)⟩⟩,⟨⟨(R u76 Z178 76),Z3758,(R Z7424 u28 28),(R u76 Z178 76)⟩,⟨(R u24 Z976 24),Z5005,(R u24 Z976 24),(R u24 Z976 24)⟩,⟨Z1940,(R (R Z5638 u96 96) u114 114),Z1940,Z1940⟩,⟨(R u117 Z2757 117),(R Z6885 u74 74),(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨(R u7 Z339 7),Z4082,(R Z7574 u108 108),(R u7 Z339 7)⟩,⟨(R u56 (R u24 Z1202 24) 56),(R (R Z5125 u84 84) u96 96),(R u56 (R u24 Z1202 24) 56),(R u56 (R u24 Z1202 24) 56)⟩,⟨Z2071,Z6082,Z2071,Z2071⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z7004 u31 31),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z609,(R Z4320 u96 96),(R Z7757 u28 28),Z609⟩,⟨(R u126 Z1536 126),(R Z5301 u114 114),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2323,(R (R Z6554 u28 28) u108 108),Z2323,Z2323⟩,⟨Z3359,(R (R Z7131 u28 28) u74 74),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z20 65),Z3616,(R Z7303 u108 108),(R u65 Z20 65)⟩,⟨(R u1 Z821 1),(R Z4913 u84 84),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1829,(R Z5510 u96 96),Z1829,Z1829⟩,⟨Z2623,Z6804,Z2623,Z2623⟩⟩,⟨⟨Z269,Z3828,(R Z7464 u108 108),Z269⟩,⟨(R u117 Z1058 117),(R (R Z5057 u84 84) u90 90),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1963,Z5715,Z1963,Z1963⟩,⟨(R u126 (R u117 Z2806 117) 126),Z6905,(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z4138 u84 84) u96 96),(R Z7608 u108 108),(R u1 Z396 1)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R Z5151 u84 84) u114 114),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u121 Z2117 121),(R Z6162 u74 74),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3071,Z7028,Z3071,Z3071⟩⟩,⟨⟨Z647,(R Z4370 u96 96),(R (R Z7778 u31 31) u108 108),Z647⟩,⟨(R u1 Z1669 1),(R (R Z5334 u90 90) u114 114),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨(R u126 Z2384 126),Z6646,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3417,(R Z7152 u74 74),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3665,(R Z7339 u108 108),(R u1 Z36 1)⟩,⟨Z873,(R Z4942 u90 90),Z873,Z873⟩,⟨Z1856,Z5546,Z1856,Z1856⟩,⟨Z2658,(R Z6846 u28 28),Z2658,Z2658⟩⟩,⟨⟨Z298,Z3873,Z7488,Z298⟩,⟨Z1119,(R (R Z5078 u84 84) u90 90),Z1119,Z1119⟩,⟨(R u7 Z1990 7),(R Z5817 u114 114),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u56 (R u24 Z2885 24) 56),Z6930,(R u56 (R u24 Z2885 24) 56),(R u56 (R u24 Z2885 24) 56)⟩⟩,⟨⟨(R Z461 u12 12),(R Z4184 u84 84),(R (R Z7648 u28 28) u108 108),(R Z461 u12 12)⟩,⟨Z1374,(R Z5197 u90 90),Z1374,Z1374⟩,⟨(R (R Z2186 u74 74) u108 108),(R Z6333 u108 108),(R (R Z2186 u74 74) u108 108),(R (R Z2186 u74 74) u108 108)⟩,⟨(R u126 Z3204 126),(R (R Z7049 u74 74) u108 108),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z687,(R Z4432 u96 96),Z7806,Z687⟩,⟨Z1715,(R (R Z5367 u90 90) u114 114),Z1715,Z1715⟩,⟨Z2431,Z6715,Z2431,Z2431⟩,⟨Z3456,Z7176,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R Z87 u74 74),Z3726,Z7387,(R Z87 u74 74)⟩,⟨Z926,Z4971,Z926,Z926⟩,⟨Z1899,(R Z5601 u96 96),Z1899,Z1899⟩,⟨(R u56 Z2677 56),Z6864,(R u56 Z2677 56),(R u56 Z2677 56)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4049 u84 84),(R Z7529 u28 28),(R u71 Z322 71)⟩,⟨(R u71 Z1169 71),(R (R Z5102 u84 84) u96 96),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2030,Z6002,Z2030,Z2030⟩,⟨(R (R u57 Z2948 57) u61 61),Z6965,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u107 Z535 107),(R (R Z4263 u90 90) u96 96),(R (R Z7735 u28 28) u31 31),(R u107 Z535 107)⟩,⟨(R (R (R Z1470 u30 30) u31 31) u61 61),(R Z5245 u96 96),(R (R (R Z1470 u30 30) u31 31) u61 61),(R (R (R Z1470 u30 30) u31 31) u61 61)⟩,⟨Z2253,Z6418,Z2253,Z2253⟩,⟨Z3321,(R Z7076 u74 74),Z3321,Z3321⟩⟩,⟨⟨(R u71 Z733 71),Z4515,(R Z7838 u108 108),(R u71 Z733 71)⟩,⟨Z1753,(R Z5418 u96 96),Z1753,Z1753⟩,⟨Z2484,(R (R Z6744 u74 74) u108 108),Z2484,Z2484⟩,⟨Z3517,Z7222,Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3574,Z7282,(R u1 Z7 1)⟩,⟨(R Z783 u12 12),Z4668,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1814,Z5465,Z1814,Z1814⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6774,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨Z194,Z3763,(R Z7448 u28 28),Z194⟩,⟨(R u24 Z983 24),Z5014,(R u24 Z983 24),(R u24 Z983 24)⟩,⟨(R Z1949 u46 46),Z5661,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R (R u117 Z2766 117) u125 125),(R Z6889 u74 74),(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩⟩,⟨⟨(R u7 Z343 7),Z4091,(R Z7591 u28 28),(R u7 Z343 7)⟩,⟨(R u57 Z1242 57),(R Z5131 u84 84),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2079 u120 120),(R Z6101 u74 74),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u63 (R u57 Z3019 57) 63),Z7013,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨Z624,Z4332,(R Z7761 u28 28),Z624⟩,⟨Z1591,(R Z5315 u90 90),Z1591,Z1591⟩,⟨Z2332,(R Z6574 u31 31),Z2332,Z2332⟩,⟨Z3376,(R (R Z7137 u31 31) u74 74),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3632,Z7315,(R u65 Z24 65)⟩,⟨(R u65 Z840 65),(R Z4919 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1833,(R (R Z5515 u96 96) u114 114),Z1833,Z1833⟩,⟨Z2635,Z6811,Z2635,Z2635⟩⟩,⟨⟨Z285,Z3835,Z7469,Z285⟩,⟨Z1070,(R Z5062 u84 84),Z1070,Z1070⟩,⟨Z1969,Z5736,Z1969,Z1969⟩,⟨(R u63 (R u56 Z2830 56) 63),(R Z6913 u108 108),(R u63 (R u56 Z2830 56) 63),(R u63 (R u56 Z2830 56) 63)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4144 u84 84),Z7618,(R u65 Z424 65)⟩,⟨Z1341,(R (R Z5166 u84 84) u114 114),Z1341,Z1341⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6226,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R (R Z3097 u28 28) u64 64),(R Z7033 u108 108),(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨Z652,Z4382,(R Z7788 u31 31),Z652⟩,⟨(R u65 Z1689 65),(R (R Z5342 u90 90) u96 96),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u126 Z2391 126),(R Z6658 u108 108),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3425,(R Z7158 u74 74),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3675,(R Z7357 u28 28),(R u1 Z40 1)⟩,⟨Z879,(R Z4950 u90 90),Z879,Z879⟩,⟨(R Z1865 u108 108),Z5564,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2662,(R Z6850 u31 31),Z2662,Z2662⟩⟩,⟨⟨(R u7 Z306 7),Z3877,(R Z7497 u108 108),(R u7 Z306 7)⟩,⟨(R Z1125 u88 88),(R (R Z5083 u84 84) u90 90),(R Z1125 u88 88),(R Z1125 u88 88)⟩,⟨(R u7 Z1996 7),(R Z5826 u114 114),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u56 (R u24 Z2894 24) 56),(R Z6937 u31 31),(R u56 (R u24 Z2894 24) 56),(R u56 (R u24 Z2894 24) 56)⟩⟩,⟨⟨(R Z466 u12 12),Z4200,Z7661,(R Z466 u12 12)⟩,⟨Z1384,(R (R Z5202 u90 90) u114 114),Z1384,Z1384⟩,⟨(R u107 Z2228 107),(R Z6362 u28 28),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u126 Z3208 126),(R Z7055 u74 74),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R Z700 u74 74),(R Z4444 u96 96),(R Z7812 u108 108),(R Z700 u74 74)⟩,⟨Z1724,(R (R Z5376 u90 90) u114 114),Z1724,Z1724⟩,⟨(R u107 Z2440 107),Z6724,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3471,Z7196,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3733,Z7391,(R u7 (R u1 Z100 1) 7)⟩,⟨Z943,(R Z4979 u96 96),Z943,Z943⟩,⟨(R u117 Z1905 117),(R Z5609 u96 96),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2682,(R Z6870 u108 108),Z2682,Z2682⟩⟩,⟨⟨(R u71 Z327 71),Z4056,(R Z7534 u31 31),(R u71 Z327 71)⟩,⟨(R u71 Z1175 71),(R Z5107 u84 84),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u56 Z2036 56),Z6022,(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨(R u121 Z2953 121),Z6974,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u76 Z580 76),(R Z4283 u90 90),(R (R Z7739 u28 28) u31 31),(R u76 Z580 76)⟩,⟨Z1475,Z5258,Z1475,Z1475⟩,⟨(R (R Z2264 u12 12) u43 43),(R Z6434 u108 108),(R (R Z2264 u12 12) u43 43),(R (R Z2264 u12 12) u43 43)⟩,⟨Z3326,(R Z7089 u74 74),Z3326,Z3326⟩⟩,⟨⟨(R u71 Z742 71),Z4548,Z7846,(R u71 Z742 71)⟩,⟨(R Z1761 u114 114),Z5423,(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨Z2495,Z6750,Z2495,Z2495⟩,⟨Z3524,Z7233,Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3591,(R Z7289 u108 108),(R u1 Z12 1)⟩,⟨(R u76 Z795 76),(R Z4904 u84 84),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1821,Z5481,Z1821,Z1821⟩,⟨Z2581,Z6787,Z2581,Z2581⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3778,(R Z7453 u31 31),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1044,(R Z5030 u114 114),Z1044,Z1044⟩,⟨Z1953,(R Z5681 u114 114),Z1953,Z1953⟩,⟨(R (R u117 Z2771 117) u125 125),(R Z6894 u74 74),(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4099 u114 114),(R Z7595 u28 28),(R u71 Z364 71)⟩,⟨(R u57 Z1253 57),(R Z5138 u84 84),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2083,(R Z6122 u74 74),Z2083,Z2083⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z7018 u108 108),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨Z629,Z4343,(R (R Z7765 u28 28) u108 108),Z629⟩,⟨(R (R Z1603 u96 96) u127 127),(R Z5320 u90 90),(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,⟨(R Z2342 u125 125),Z6602,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3384,(R (R Z7142 u31 31) u74 74),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3642,Z7324,(R u65 Z28 65)⟩,⟨(R u65 Z849 65),Z4926,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1837,Z5525,Z1837,Z1837⟩,⟨Z2645,Z6816,Z2645,Z2645⟩⟩,⟨⟨Z290,Z3859,Z7478,Z290⟩,⟨(R u24 Z1080 24),(R (R Z5067 u84 84) u114 114),(R u24 Z1080 24),(R u24 Z1080 24)⟩,⟨Z1974,(R Z5762 u114 114),Z1974,Z1974⟩,⟨(R u63 Z2843 63),Z6920,(R u63 Z2843 63),(R u63 Z2843 63)⟩⟩,⟨⟨(R Z436 u74 74),(R Z4163 u84 84),Z7622,(R Z436 u74 74)⟩,⟨(R (R Z1364 u28 28) u31 31),(R Z5173 u84 84),(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨Z2140,Z6269,Z2140,Z2140⟩,⟨(R Z3118 u108 108),(R Z7038 u74 74),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨Z663,Z4416,(R (R Z7792 u31 31) u108 108),Z663⟩,⟨(R u65 Z1698 65),(R (R Z5347 u90 90) u96 96),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2403,Z6682,Z2403,Z2403⟩,⟨Z3441,(R Z7162 u74 74),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3691,(R Z7365 u31 31),(R u1 Z44 1)⟩,⟨Z887,Z4955,Z887,Z887⟩,⟨(R Z1869 u108 108),(R Z5575 u114 114),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2666,Z6856,Z2666,Z2666⟩⟩,⟨⟨(R u7 Z314 7),Z3881,Z7505,(R u7 Z314 7)⟩,⟨Z1129,(R Z5090 u84 84),Z1129,Z1129⟩,⟨(R u71 Z2012 71),Z5954,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z2936 57),(R Z6942 u108 108),(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R (R Z517 u12 12) u43 43),Z4215,Z7675,(R (R Z517 u12 12) u43 43)⟩,⟨Z1391,(R Z5216 u114 114),Z1391,Z1391⟩,⟨(R u107 Z2234 107),Z6378,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),(R Z7062 u74 74),(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z704 u74 74),(R Z4450 u96 96),Z7821,(R Z704 u74 74)⟩,⟨Z1735,(R Z5392 u90 90),Z1735,Z1735⟩,⟨Z2461,(R Z6732 u74 74),Z2461,Z2461⟩,⟨Z3489,Z7202,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3739,Z7396,(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z964 u84 84),(R Z4984 u96 96),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1919,(R Z5615 u96 96),Z1919,Z1919⟩,⟨Z2686,(R Z6874 u108 108),Z2686,Z2686⟩⟩,⟨⟨(R u71 Z331 71),Z4062,(R Z7548 u108 108),(R u71 Z331 71)⟩,⟨(R u24 Z1187 24),(R Z5113 u84 84),(R u24 Z1187 24),(R u24 Z1187 24)⟩,⟨(R u56 Z2044 56),Z6038,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u121 Z2961 121),Z6980,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R (R u76 (R Z596 u74 74) 76) u108 108),(R (R Z4289 u90 90) u114 114),(R Z7743 u28 28),(R (R u76 (R Z596 u74 74) 76) u108 108)⟩,⟨Z1485,Z5270,Z1485,Z1485⟩,⟨(R Z2268 u12 12),Z6486,(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨Z3335,(R (R Z7097 u28 28) u74 74),Z3335,Z3335⟩⟩,⟨⟨(R u71 Z749 71),Z4563,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1765,Z5429,Z1765,Z1765⟩,⟨(R Z2503 u108 108),Z6758,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3531,(R Z7257 u31 31),Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3596,(R Z7298 u31 31),(R u1 Z16 1)⟩,⟨(R Z808 u96 96),(R (R Z4908 u84 84) u96 96),(R Z808 u96 96),(R Z808 u96 96)⟩,⟨Z1825,Z5492,Z1825,Z1825⟩,⟨Z2586,(R Z6796 u28 28),Z2586,Z2586⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3789,(R Z7458 u31 31),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1051,Z5040,Z1051,Z1051⟩,⟨Z1959,(R Z5693 u114 114),Z1959,Z1959⟩,⟨(R u62 (R u56 Z2787 56) 62),(R Z6898 u74 74),(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩⟩,⟨⟨(R Z386 u88 88),(R (R Z4127 u84 84) u90 90),(R (R Z7601 u31 31) u108 108),(R Z386 u88 88)⟩,⟨(R u121 Z1279 121),(R Z5143 u84 84),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u57 Z2100 57),(R Z6145 u74 74),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z3048 121),Z7024,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z638,(R Z4348 u114 114),(R Z7771 u31 31),Z638⟩,⟨Z1659,(R (R Z5327 u90 90) u96 96),Z1659,Z1659⟩,⟨(R Z2347 u125 125),Z6626,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3390,(R Z7147 u74 74),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3649,(R Z7334 u31 31),(R u65 Z32 65)⟩,⟨(R u65 Z856 65),Z4935,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1848,Z5540,Z1848,Z1848⟩,⟨Z2651,(R Z6841 u28 28),Z2651,Z2651⟩⟩,⟨⟨Z294,Z3863,Z7482,Z294⟩,⟨Z1095,(R (R Z5074 u84 84) u90 90),Z1095,Z1095⟩,⟨(R u7 Z1981 7),Z5769,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u56 Z2879 56),Z6926,(R u56 Z2879 56),(R u56 Z2879 56)⟩⟩,⟨⟨Z457,(R Z4170 u84 84),(R Z7629 u108 108),Z457⟩,⟨Z1369,(R Z5185 u84 84),Z1369,Z1369⟩,⟨(R Z2161 u46 46),(R Z6310 u28 28),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u126 Z3200 126),(R (R Z7044 u31 31) u74 74),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z4428 u96 96),Z7798,(R (R Z678 u30 30) u46 46)⟩,⟨(R u65 Z1704 65),(R Z5356 u90 90),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u63 Z2415 63),(R Z6698 u108 108),(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3451,(R Z7166 u74 74),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3710,Z7377,(R u65 Z65 65)⟩,⟨(R (R (R Z914 u84 84) u90 90) u114 114),(R Z4960 u114 114),(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,⟨Z1893,(R (R Z5592 u96 96) u114 114),Z1893,Z1893⟩,⟨(R u56 Z2671 56),Z6860,(R u56 Z2671 56),(R u56 Z2671 56)⟩⟩,⟨⟨(R u71 Z318 71),Z3885,(R Z7523 u28 28),(R u71 Z318 71)⟩,⟨(R u7 Z1141 7),(R Z5095 u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2019 71),Z5978,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z2941 57),Z6953,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u107 (R u76 Z523 76) 107),Z4248,Z7679,(R u107 (R u76 Z523 76) 107)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u96 96),(R Z5239 u96 96),(R (R (R Z1442 u84 84) u90 90) u96 96),(R (R (R Z1442 u84 84) u90 90) u96 96)⟩,⟨(R (R u107 Z2238 107) u108 108),Z6398,(R (R u107 Z2238 107) u108 108),(R (R u107 Z2238 107) u108 108)⟩,⟨(R (R (R Z3315 u96 96) u120 120) u127 127),(R Z7068 u74 74),(R (R (R Z3315 u96 96) u120 120) u127 127),(R (R (R Z3315 u96 96) u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z714 7),(R Z4464 u96 96),(R Z7828 u108 108),(R u7 Z714 7)⟩,⟨Z1739,(R Z5401 u90 90),Z1739,Z1739⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z6740 u74 74),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3501,Z7215,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3753,Z7409,(R Z163 u12 12)⟩,⟨Z969,Z4992,Z969,Z969⟩,⟨Z1928,(R Z5630 u96 96),Z1928,Z1928⟩,⟨(R (R Z2716 u84 84) u114 114),(R Z6878 u108 108),(R (R Z2716 u84 84) u114 114),(R (R Z2716 u84 84) u114 114)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4069 u96 96),Z7559,(R u7 Z335 7)⟩,⟨(R u24 Z1196 24),(R (R Z5119 u84 84) u96 96),(R u24 Z1196 24),(R u24 Z1196 24)⟩,⟨Z2058,(R Z6062 u28 28),Z2058,Z2058⟩,⟨Z2965,(R (R Z6997 u28 28) u108 108),Z2965,Z2965⟩⟩,⟨⟨Z602,Z4314,(R Z7749 u28 28),Z602⟩,⟨(R Z1496 u125 125),Z5285,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z6545 u28 28),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3352,(R Z7112 u74 74),Z3352,Z3352⟩⟩,⟨⟨Z768,Z4623,Z768,Z768⟩,⟨(R Z1789 u43 43),(R (R Z5437 u96 96) u114 114),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R u57 Z2509 57),Z6764,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3550,Z7267,Z3550,Z3550⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3569,Z7278,(R u1 Z4 1)⟩,⟨(R Z780 u12 12),(R Z4651 u114 114),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u107 Z1799 107),Z5452,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6771,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u76 Z182 76),Z3759,Z7428,(R u76 Z182 76)⟩,⟨(R u24 Z977 24),(R Z5006 u114 114),(R u24 Z977 24),(R u24 Z977 24)⟩,⟨Z1943,(R (R Z5641 u96 96) u114 114),Z1943,Z1943⟩,⟨(R u117 Z2758 117),(R Z6886 u74 74),(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R u24 (R u7 Z340 7) 24),Z4083,(R (R Z7588 u28 28) u31 31),(R u24 (R u7 Z340 7) 24)⟩,⟨(R u24 Z1203 24),(R Z5127 u84 84),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2074,(R Z6086 u108 108),Z2074,Z2074⟩,⟨(R u126 (R u121 Z2992 121) 126),(R (R Z7005 u31 31) u108 108),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z615,Z4324,(R Z7758 u28 28),Z615⟩,⟨(R u126 Z1546 126),Z5305,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2325,(R Z6558 u28 28),Z2325,Z2325⟩,⟨Z3372,(R (R Z7132 u28 28) u74 74),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z3618,Z7307,(R u65 Z21 65)⟩,⟨(R u1 Z823 1),(R Z4914 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1830,(R Z5511 u96 96),Z1830,Z1830⟩,⟨Z2626,(R Z6808 u28 28),Z2626,Z2626⟩⟩,⟨⟨Z270,Z3829,Z7465,Z270⟩,⟨Z1060,(R Z5058 u84 84),Z1060,Z1060⟩,⟨Z1965,Z5725,Z1965,Z1965⟩,⟨(R u126 (R u117 Z2807 117) 126),Z6910,(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4139 u84 84) u96 96),Z7612,(R u1 Z398 1)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5152 u84 84),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u121 Z2119 121),Z6178,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R Z3092 u64 64),Z7029,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨Z649,(R Z4371 u96 96),(R Z7782 u31 31),Z649⟩,⟨(R u1 Z1672 1),(R Z5338 u90 90),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u126 Z2386 126),Z6650,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3420,(R Z7153 u74 74),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3670,Z7340,(R u1 Z37 1)⟩,⟨Z875,(R Z4944 u90 90),Z875,Z875⟩,⟨Z1857,Z5549,Z1857,Z1857⟩,⟨Z2659,(R Z6847 u28 28),Z2659,Z2659⟩⟩,⟨⟨(R u7 Z302 7),Z3874,(R Z7491 u28 28),(R u7 Z302 7)⟩,⟨Z1121,(R (R Z5080 u84 84) u90 90),Z1121,Z1121⟩,⟨(R u7 Z1992 7),Z5818,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u56 (R u24 Z2888 24) 56),Z6931,(R u56 (R u24 Z2888 24) 56),(R u56 (R u24 Z2888 24) 56)⟩⟩,⟨⟨(R Z462 u12 12),(R Z4191 u90 90),(R Z7649 u28 28),(R Z462 u12 12)⟩,⟨Z1375,(R Z5198 u90 90),Z1375,Z1375⟩,⟨(R Z2187 u74 74),Z6342,(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨(R u126 Z3205 126),(R Z7051 u74 74),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z692,(R Z4439 u96 96),(R Z7808 u108 108),Z692⟩,⟨Z1718,(R Z5371 u90 90),Z1718,Z1718⟩,⟨(R u107 Z2432 107),Z6716,(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3458,Z7182,Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z88,Z3727,(R Z7388 u108 108),Z88⟩,⟨Z938,Z4972,Z938,Z938⟩,⟨(R u117 Z1900 117),(R (R Z5602 u96 96) u114 114),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u56 Z2678 56),(R Z6865 u108 108),(R u56 Z2678 56),(R u56 Z2678 56)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4051 u84 84),(R Z7530 u28 28),(R u71 Z324 71)⟩,⟨(R u71 Z1171 71),(R Z5103 u84 84),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2031,Z6006,Z2031,Z2031⟩,⟨(R u121 Z2949 121),Z6968,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u107 Z538 107),(R (R Z4264 u90 90) u96 96),(R (R Z7736 u28 28) u31 31),(R u107 Z538 107)⟩,⟨(R (R (R Z1471 u30 30) u31 31) u61 61),Z5251,(R (R (R Z1471 u30 30) u31 31) u61 61),(R (R (R Z1471 u30 30) u31 31) u61 61)⟩,⟨Z2254,Z6422,Z2254,Z2254⟩,⟨Z3322,(R Z7077 u74 74),Z3322,Z3322⟩⟩,⟨⟨(R u71 Z736 71),Z4523,(R Z7839 u108 108),(R u71 Z736 71)⟩,⟨Z1756,Z5419,Z1756,Z1756⟩,⟨Z2488,(R Z6745 u74 74),Z2488,Z2488⟩,⟨Z3519,(R Z7223 u108 108),Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3575,(R Z7283 u108 108),(R u1 Z9 1)⟩,⟨(R u76 Z785 76),(R Z4686 u114 114),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1818,Z5466,Z1818,Z1818⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6775 u108 108),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3773,(R (R Z7449 u28 28) u108 108),(R u7 (R u1 Z195 1) 7)⟩,⟨Z986,(R Z5015 u114 114),Z986,Z986⟩,⟨(R Z1950 u46 46),Z5665,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R (R u117 Z2767 117) u125 125),(R (R Z6891 u28 28) u74 74),(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩⟩,⟨⟨(R u24 (R u7 Z344 7) 24),Z4092,(R Z7592 u28 28),(R u24 (R u7 Z344 7) 24)⟩,⟨(R u57 Z1244 57),(R (R Z5132 u84 84) u114 114),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R Z2080 u120 120),(R Z6102 u74 74),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u57 Z3020 57),Z7014,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z625,Z4337,(R Z7762 u28 28),Z625⟩,⟨(R Z1600 u96 96),(R Z5316 u90 90),(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨Z2334,(R Z6577 u31 31),Z2334,Z2334⟩,⟨Z3378,(R (R Z7139 u31 31) u74 74),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3633,Z7319,(R u65 Z25 65)⟩,⟨(R u65 Z843 65),(R Z4921 u90 90),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1834,(R Z5516 u96 96),Z1834,Z1834⟩,⟨Z2640,Z6812,Z2640,Z2640⟩⟩,⟨⟨Z287,Z3837,Z7474,Z287⟩,⟨Z1076,(R Z5063 u84 84),Z1076,Z1076⟩,⟨Z1971,(R Z5738 u114 114),Z1971,Z1971⟩,⟨(R u56 Z2831 56),Z6917,(R u56 Z2831 56),(R u56 Z2831 56)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4151 u84 84),(R Z7619 u108 108),(R u65 Z427 65)⟩,⟨Z1355,(R Z5167 u84 84),Z1355,Z1355⟩,⟨(R u121 Z2126 121),Z6234,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3104,Z7034,Z3104,Z3104⟩⟩,⟨⟨Z653,Z4391,(R Z7789 u31 31),Z653⟩,⟨(R u65 Z1692 65),(R (R Z5344 u90 90) u96 96),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u126 Z2393 126),Z6666,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3427,(R (R Z7159 u74 74) u108 108),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3677,(R (R Z7358 u28 28) u108 108),(R u1 Z41 1)⟩,⟨Z882,Z4952,Z882,Z882⟩,⟨(R Z1866 u108 108),(R Z5566 u114 114),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2663,(R Z6851 u31 31),Z2663,Z2663⟩⟩,⟨⟨(R u7 Z307 7),Z3878,Z7499,(R u7 Z307 7)⟩,⟨(R Z1126 u88 88),(R (R Z5086 u84 84) u90 90),(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨(R u7 Z1997 7),(R Z5838 u114 114),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u56 (R u24 Z2897 24) 56),Z6939,(R u56 (R u24 Z2897 24) 56),(R u56 (R u24 Z2897 24) 56)⟩⟩,⟨⟨Z493,(R Z4203 u96 96),Z7667,Z493⟩,⟨Z1385,(R Z5203 u90 90),Z1385,Z1385⟩,⟨(R u107 Z2230 107),Z6370,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u126 Z3209 126),(R Z7056 u74 74),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R Z701 u74 74),(R (R Z4445 u96 96) u114 114),(R Z7813 u108 108),(R Z701 u74 74)⟩,⟨Z1726,(R Z5380 u90 90),Z1726,Z1726⟩,⟨(R Z2451 u127 127),Z6725,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3472,Z7197,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3735,(R Z7392 u108 108),(R u7 (R u1 Z101 1) 7)⟩,⟨Z954,(R Z4980 u96 96),Z954,Z954⟩,⟨(R u117 Z1909 117),(R Z5610 u96 96),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u56 Z2683 56),Z6871,(R u56 Z2683 56),(R u56 Z2683 56)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4059 u90 90),Z7541,(R u71 Z328 71)⟩,⟨(R Z1177 u88 88),(R Z5108 u84 84),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u56 Z2038 56),Z6026,(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨(R u121 Z2955 121),Z6976,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u76 Z589 76),(R Z4285 u90 90),(R (R Z7740 u28 28) u31 31),(R u76 Z589 76)⟩,⟨Z1476,Z5261,Z1476,Z1476⟩,⟨(R (R Z2265 u12 12) u43 43),Z6442,(R (R Z2265 u12 12) u43 43),(R (R Z2265 u12 12) u43 43)⟩,⟨Z3327,(R Z7090 u74 74),Z3327,Z3327⟩⟩,⟨⟨(R u71 Z745 71),Z4558,Z7847,(R u71 Z745 71)⟩,⟨(R Z1762 u114 114),Z5424,(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨Z2500,Z6751,Z2500,Z2500⟩,⟨Z3525,Z7237,Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3593,Z7293,(R u1 Z13 1)⟩,⟨(R u76 Z797 76),(R (R Z4905 u84 84) u90 90),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1822,(R Z5482 u114 114),Z1822,Z1822⟩,⟨Z2582,Z6788,Z2582,Z2582⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3780,(R Z7455 u31 31),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1046 u53 53),Z5034,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1954,Z5685,Z1954,Z1954⟩,⟨Z2772,(R Z6895 u74 74),Z2772,Z2772⟩⟩,⟨⟨(R u71 Z365 71),Z4113,(R Z7596 u28 28),(R u71 Z365 71)⟩,⟨(R u121 Z1274 121),(R Z5140 u84 84),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u57 Z2089 57),(R (R Z6130 u28 28) u74 74),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3033 57),Z7019,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z631,Z4344,(R Z7766 u28 28),Z631⟩,⟨(R (R Z1604 u96 96) u127 127),(R (R Z5321 u90 90) u114 114),(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨(R Z2344 u125 125),Z6610,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3385,(R (R Z7143 u31 31) u74 74),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3644,Z7326,(R u65 Z29 65)⟩,⟨(R u65 Z851 65),Z4927,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1838,(R Z5526 u114 114),Z1838,Z1838⟩,⟨Z2646,Z6822,Z2646,Z2646⟩⟩,⟨⟨Z291,Z3860,(R Z7479 u108 108),Z291⟩,⟨Z1082,(R Z5068 u84 84),Z1082,Z1082⟩,⟨Z1975,Z5763,Z1975,Z1975⟩,⟨(R u117 Z2863 117),(R Z6922 u28 28),(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨Z446,(R (R Z4166 u84 84) u114 114),(R Z7623 u108 108),Z446⟩,⟨(R Z1365 u28 28),(R Z5176 u84 84),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2151,Z6286,Z2151,Z2151⟩,⟨(R Z3120 u108 108),(R Z7039 u74 74),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z4422 u96 96),(R (R Z7793 u31 31) u108 108),(R (R Z675 u30 30) u46 46)⟩,⟨(R u65 Z1700 65),(R (R Z5350 u90 90) u96 96),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u63 Z2404 63),Z6686,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3443,(R (R Z7163 u74 74) u108 108),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3696,(R (R Z7366 u31 31) u108 108),(R u1 Z45 1)⟩,⟨(R (R Z911 u84 84) u90 90),Z4956,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R Z1870 u108 108),(R Z5588 u96 96),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u56 Z2667 56),Z6857,(R u56 Z2667 56),(R u56 Z2667 56)⟩⟩,⟨⟨(R u7 Z315 7),Z3882,Z7506,(R u7 Z315 7)⟩,⟨(R u24 (R u7 Z1132 7) 24),(R Z5091 u84 84),(R u24 (R u7 Z1132 7) 24),(R u24 (R u7 Z1132 7) 24)⟩,⟨(R u71 Z2013 71),(R Z5958 u74 74),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z2937 57),Z6945,(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨(R (R Z518 u12 12) u43 43),Z4223,Z7676,(R (R Z518 u12 12) u43 43)⟩,⟨Z1392,Z5233,Z1392,Z1392⟩,⟨(R u107 Z2235 107),Z6382,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),(R Z7063 u74 74),(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨Z705,(R Z4451 u96 96),(R Z7823 u108 108),Z705⟩,⟨Z1736,(R Z5395 u90 90),Z1736,Z1736⟩,⟨Z2463,(R Z6733 u74 74),Z2463,Z2463⟩,⟨Z3491,Z7208,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3741,Z7405,(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z966 u84 84),(R (R Z4985 u96 96) u114 114),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1924,(R Z5625 u96 96),Z1924,Z1924⟩,⟨Z2700,Z6875,Z2700,Z2700⟩⟩,⟨⟨(R u71 Z332 71),Z4063,Z7555,(R u71 Z332 71)⟩,⟨(R u56 (R u24 Z1191 24) 56),(R (R Z5115 u84 84) u96 96),(R u56 (R u24 Z1191 24) 56),(R u56 (R u24 Z1191 24) 56)⟩,⟨(R u56 Z2047 56),Z6042,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u121 Z2962 121),(R (R Z6992 u28 28) u31 31),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R (R u76 Z597 76) u108 108),(R (R Z4291 u90 90) u114 114),(R (R Z7744 u28 28) u108 108),(R (R u76 Z597 76) u108 108)⟩,⟨Z1487,(R Z5271 u114 114),Z1487,Z1487⟩,⟨Z2295,(R (R Z6534 u28 28) u31 31),Z2295,Z2295⟩,⟨Z3339,(R Z7101 u74 74),Z3339,Z3339⟩⟩,⟨⟨(R u71 Z751 71),(R Z4567 u114 114),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1771,(R Z5432 u96 96),Z1771,Z1771⟩,⟨(R Z2505 u108 108),Z6759,(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨Z3533,(R Z7259 u31 31),Z3533,Z3533⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3613,Z7300,(R u1 Z17 1)⟩,⟨Z811,(R Z4909 u84 84),Z811,Z811⟩,⟨Z1826,(R Z5494 u114 114),Z1826,Z1826⟩,⟨Z2613,Z6798,Z2613,Z2613⟩⟩,⟨⟨Z247,Z3823,(R Z7459 u31 31),Z247⟩,⟨(R u117 Z1053 117),(R Z5042 u114 114),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1960,(R Z5696 u114 114),Z1960,Z1960⟩,⟨(R u62 Z2789 62),(R Z6899 u74 74),(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨Z387,(R Z4130 u84 84),(R Z7603 u31 31),Z387⟩,⟨(R u121 Z1280 121),(R Z5146 u84 84),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u57 Z2102 57),(R Z6146 u74 74),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 (R u107 Z3058 107) 121),Z7025,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨Z641,Z4350,(R (R Z7772 u31 31) u108 108),Z641⟩,⟨(R u1 Z1663 1),(R Z5330 u90 90),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u126 Z2377 126),Z6630,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3412,(R (R Z7148 u74 74) u108 108),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3651,Z7335,(R u65 Z33 65)⟩,⟨Z859,(R Z4937 u90 90),Z859,Z859⟩,⟨Z1850,Z5543,Z1850,Z1850⟩,⟨Z2655,(R Z6842 u28 28),Z2655,Z2655⟩⟩,⟨⟨Z295,Z3864,(R Z7484 u108 108),Z295⟩,⟨(R Z1101 u30 30),(R (R (R Z5075 u84 84) u90 90) u96 96),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u7 Z1984 7),Z5772,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u56 Z2881 56),Z6927,(R u56 Z2881 56),(R u56 Z2881 56)⟩⟩,⟨⟨Z458,(R Z4171 u84 84),(R (R Z7643 u28 28) u31 31),Z458⟩,⟨Z1370,(R Z5193 u90 90),Z1370,Z1370⟩,⟨(R Z2162 u46 46),Z6318,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u126 Z3201 126),(R Z7045 u74 74),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z680,(R Z4429 u96 96),(R Z7799 u108 108),Z680⟩,⟨Z1712,(R (R Z5357 u90 90) u114 114),Z1712,Z1712⟩,⟨(R u63 Z2417 63),Z6710,(R u63 Z2417 63),(R u63 Z2417 63)⟩,⟨Z3452,(R (R Z7167 u74 74) u108 108),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3713,Z7383,(R u65 Z67 65)⟩,⟨(R (R Z915 u90 90) u114 114),Z4964,(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,⟨(R Z1894 u53 53),(R Z5596 u96 96),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u56 Z2672 56),Z6861,(R u56 Z2672 56),(R u56 Z2672 56)⟩⟩,⟨⟨(R u71 Z319 71),Z3886,(R Z7525 u28 28),(R u71 Z319 71)⟩,⟨(R u7 Z1145 7),(R (R Z5096 u84 84) u114 114),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2021 71),(R Z5990 u28 28),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z2945 57),Z6957,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u76 Z525 76),(R Z4254 u90 90),(R Z7683 u108 108),(R u76 Z525 76)⟩,⟨Z1447,(R Z5240 u96 96),Z1447,Z1447⟩,⟨(R (R u107 Z2239 107) u108 108),(R Z6409 u28 28),(R (R u107 Z2239 107) u108 108),(R (R u107 Z2239 107) u108 108)⟩,⟨Z3317,(R Z7069 u74 74),Z3317,Z3317⟩⟩,⟨⟨(R u7 Z716 7),Z4469,Z7834,(R u7 Z716 7)⟩,⟨Z1740,(R (R Z5403 u90 90) u114 114),Z1740,Z1740⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z6741 u74 74),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3503,(R Z7217 u28 28),Z3503,Z3503⟩⟩⟩,⟨⟨⟨Z164,Z3754,(R Z7413 u28 28),Z164⟩,⟨(R u24 Z971 24),Z4995,(R u24 Z971 24),(R u24 Z971 24)⟩,⟨Z1931,(R (R Z5632 u96 96) u114 114),Z1931,Z1931⟩,⟨(R (R (R Z2718 u84 84) u114 114) u120 120),(R Z6879 u108 108),(R (R (R Z2718 u84 84) u114 114) u120 120),(R (R (R Z2718 u84 84) u114 114) u120 120)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4071 u96 96),(R Z7568 u28 28),(R u7 Z336 7)⟩,⟨(R u56 (R u24 Z1197 24) 56),(R (R Z5120 u84 84) u96 96),(R u56 (R u24 Z1197 24) 56),(R u56 (R u24 Z1197 24) 56)⟩,⟨Z2061,Z6074,Z2061,Z2061⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6999 u28 28),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z603,Z4315,(R (R Z7750 u28 28) u108 108),Z603⟩,⟨(R Z1497 u125 125),(R Z5286 u114 114),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z6546 u28 28),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3353,(R Z7113 u74 74),Z3353,Z3353⟩⟩,⟨⟨Z772,Z4624,Z772,Z772⟩,⟨(R Z1790 u43 43),(R Z5438 u96 96),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R u57 Z2515 57),Z6765,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3563,Z7269,Z3563,Z3563⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3570,Z7280,(R u1 Z5 1)⟩,⟨(R Z781 u12 12),Z4666,(R Z781 u12 12),(R Z781 u12 12)⟩,⟨(R u107 Z1805 107),Z5454,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R u121 Z2547 121),Z6772,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u76 Z185 76),Z3760,(R (R Z7444 u28 28) u31 31),(R u76 Z185 76)⟩,⟨Z980,Z5010,Z980,Z980⟩,⟨(R Z1945 u46 46),Z5656,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u117 Z2761 117),(R Z6887 u74 74),(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u7 Z341 7),Z4084,(R Z7589 u28 28),(R u7 Z341 7)⟩,⟨Z1235,(R Z5128 u84 84),Z1235,Z1235⟩,⟨(R Z2077 u120 120),Z6094,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7010,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z620,Z4328,(R (R Z7759 u28 28) u108 108),Z620⟩,⟨(R (R Z1547 u90 90) u96 96),(R Z5313 u90 90),(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩,⟨Z2328,(R Z6562 u28 28),Z2328,Z2328⟩,⟨Z3373,(R (R (R Z7133 u28 28) u74 74) u108 108),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3619,Z7313,(R u65 Z22 65)⟩,⟨(R u1 Z825 1),(R (R Z4915 u84 84) u114 114),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1831,(R Z5513 u96 96),Z1831,Z1831⟩,⟨Z2632,(R Z6809 u31 31),Z2632,Z2632⟩⟩,⟨⟨Z271,Z3830,Z7466,Z271⟩,⟨(R u117 Z1064 117),(R (R Z5060 u84 84) u96 96),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1966,(R Z5726 u114 114),Z1966,Z1966⟩,⟨(R u126 Z2818 126),Z6911,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4142 u84 84),Z7613,(R u1 Z402 1)⟩,⟨(R Z1312 u28 28),(R Z5155 u84 84),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6209,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R (R Z3093 u28 28) u64 64),Z7030,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨Z650,(R Z4372 u96 96),(R (R Z7783 u31 31) u108 108),Z650⟩,⟨(R u1 Z1675 1),(R (R Z5340 u90 90) u96 96),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u126 Z2388 126),Z6653,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3422,(R (R Z7154 u74 74) u108 108),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3671,(R (R Z7353 u28 28) u31 31),(R u1 Z38 1)⟩,⟨Z877,(R Z4945 u90 90),Z877,Z877⟩,⟨Z1860,Z5559,Z1860,Z1860⟩,⟨Z2660,(R Z6848 u31 31),Z2660,Z2660⟩⟩,⟨⟨(R u7 Z304 7),Z3875,Z7494,(R u7 Z304 7)⟩,⟨(R Z1123 u88 88),(R (R Z5081 u84 84) u90 90),(R Z1123 u88 88),(R Z1123 u88 88)⟩,⟨(R u7 Z1993 7),Z5821,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u56 Z2890 56),Z6932,(R u56 Z2890 56),(R u56 Z2890 56)⟩⟩,⟨⟨(R Z463 u12 12),Z4195,(R Z7654 u31 31),(R Z463 u12 12)⟩,⟨Z1378,(R Z5200 u90 90),Z1378,Z1378⟩,⟨(R (R Z2188 u74 74) u108 108),Z6350,(R (R Z2188 u74 74) u108 108),(R (R Z2188 u74 74) u108 108)⟩,⟨(R u126 Z3206 126),(R Z7052 u74 74),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z693,(R Z4440 u96 96),Z7809,Z693⟩,⟨Z1720,(R Z5374 u90 90),Z1720,Z1720⟩,⟨(R u107 Z2434 107),Z6719,(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3469,(R Z7184 u108 108),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3729,Z7389,(R u7 (R u1 Z89 1) 7)⟩,⟨Z940,(R Z4973 u114 114),Z940,Z940⟩,⟨Z1902,(R Z5603 u96 96),Z1902,Z1902⟩,⟨(R u56 Z2679 56),Z6867,(R u56 Z2679 56),(R u56 Z2679 56)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4052 u84 84),(R Z7532 u31 31),(R u71 Z325 71)⟩,⟨(R u71 Z1172 71),(R Z5104 u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2032,Z6010,Z2032,Z2032⟩,⟨(R u121 Z2951 121),(R Z6972 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u76 Z577 76),(R Z4271 u90 90),(R (R (R Z7737 u28 28) u31 31) u108 108),(R u76 Z577 76)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5252 u114 114),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2256,Z6426,Z2256,Z2256⟩,⟨Z3323,(R (R Z7078 u74 74) u108 108),Z3323,Z3323⟩⟩,⟨⟨(R u71 Z739 71),Z4527,(R Z7844 u108 108),(R u71 Z739 71)⟩,⟨(R Z1759 u114 114),Z5420,(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨Z2489,(R Z6747 u74 74),Z2489,Z2489⟩,⟨Z3521,Z7230,Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3579,Z7284,(R u1 Z10 1)⟩,⟨Z788,(R Z4688 u114 114),Z788,Z788⟩,⟨Z1819,(R Z5467 u114 114),Z1819,Z1819⟩,⟨Z2576,Z6777,Z2576,Z2576⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3775,(R Z7450 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u24 Z989 24),Z5019,(R u24 Z989 24),(R u24 Z989 24)⟩,⟨Z1951,(R Z5666 u114 114),Z1951,Z1951⟩,⟨(R (R u117 Z2769 117) u125 125),(R (R Z6892 u31 31) u74 74),(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩⟩,⟨⟨(R u71 Z361 71),Z4093,(R (R Z7593 u28 28) u108 108),(R u71 Z361 71)⟩,⟨(R u57 Z1245 57),(R Z5133 u84 84),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R Z2081 u120 120),(R Z6114 u74 74),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u57 Z3022 57),Z7016,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z626,Z4338,(R (R Z7763 u28 28) u108 108),Z626⟩,⟨(R (R Z1601 u96 96) u127 127),(R Z5317 u90 90),(R (R Z1601 u96 96) u127 127),(R (R Z1601 u96 96) u127 127)⟩,⟨Z2336,(R (R Z6586 u31 31) u108 108),Z2336,Z2336⟩,⟨Z3380,(R (R Z7140 u31 31) u74 74),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3635,Z7320,(R u65 Z26 65)⟩,⟨(R u65 Z845 65),Z4922,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1835,(R Z5519 u96 96),Z1835,Z1835⟩,⟨Z2642,Z6813,Z2642,Z2642⟩⟩,⟨⟨Z288,Z3854,Z7476,Z288⟩,⟨(R u24 Z1077 24),(R Z5065 u84 84),(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨Z1972,(R Z5741 u114 114),Z1972,Z1972⟩,⟨(R u63 (R u56 Z2834 56) 63),Z6918,(R u63 (R u56 Z2834 56) 63),(R u63 (R u56 Z2834 56) 63)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4159 u84 84),Z7620,(R u65 Z430 65)⟩,⟨Z1361,(R Z5170 u84 84),Z1361,Z1361⟩,⟨(R u121 Z2128 121),Z6245,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3106,Z7035,Z3106,Z3106⟩⟩,⟨⟨Z654,(R Z4399 u114 114),(R Z7790 u31 31),Z654⟩,⟨(R u65 Z1694 65),(R (R Z5345 u90 90) u96 96),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u126 Z2394 126),Z6670,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3428,(R Z7160 u74 74),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3689,(R Z7362 u31 31),(R u1 Z42 1)⟩,⟨Z884,(R Z4953 u96 96),Z884,Z884⟩,⟨Z1867,Z5567,Z1867,Z1867⟩,⟨Z2664,(R (R Z6852 u31 31) u108 108),Z2664,Z2664⟩⟩,⟨⟨(R u7 Z308 7),Z3879,(R Z7502 u28 28),(R u7 Z308 7)⟩,⟨Z1127,(R Z5088 u84 84),Z1127,Z1127⟩,⟨(R u71 Z2007 71),(R Z5841 u114 114),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R u56 Z2899 56) u64 64),Z6940,(R (R u56 Z2899 56) u64 64),(R (R u56 Z2899 56) u64 64)⟩⟩,⟨⟨(R Z514 u12 12),Z4211,Z7673,(R Z514 u12 12)⟩,⟨Z1388,(R Z5206 u90 90),Z1388,Z1388⟩,⟨(R u107 Z2232 107),Z6374,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u126 (R Z3210 u125 125) 126),(R (R Z7059 u31 31) u74 74),(R u126 (R Z3210 u125 125) 126),(R u126 (R Z3210 u125 125) 126)⟩⟩,⟨⟨Z702,(R (R Z4446 u96 96) u114 114),(R Z7814 u108 108),Z702⟩,⟨Z1729,(R Z5390 u90 90),Z1729,Z1729⟩,⟨Z2454,Z6726,Z2454,Z2454⟩,⟨Z3475,(R Z7198 u108 108),Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3737,(R Z7393 u108 108),(R u71 (R u65 Z115 65) 71)⟩,⟨Z958,(R Z4981 u96 96),Z958,Z958⟩,⟨(R u117 Z1911 117),(R (R Z5611 u96 96) u114 114),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u56 Z2684 56),Z6872,(R u56 Z2684 56),(R u56 Z2684 56)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4060 u90 90),Z7544,(R u71 Z329 71)⟩,⟨(R u24 Z1183 24),(R (R Z5109 u84 84) u114 114),(R u24 Z1183 24),(R u24 Z1183 24)⟩,⟨Z2041,(R Z6030 u74 74),Z2041,Z2041⟩,⟨(R u121 Z2956 121),(R Z6978 u108 108),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R (R u76 (R Z594 u74 74) 76) u108 108),(R Z4286 u90 90),(R Z7741 u28 28),(R (R u76 (R Z594 u74 74) 76) u108 108)⟩,⟨Z1479,(R Z5262 u114 114),Z1479,Z1479⟩,⟨(R (R Z2266 u12 12) u43 43),Z6446,(R (R Z2266 u12 12) u43 43),(R (R Z2266 u12 12) u43 43)⟩,⟨Z3331,(R (R Z7091 u74 74) u108 108),Z3331,Z3331⟩⟩,⟨⟨(R u71 Z746 71),Z4559,(R Z7849 u108 108),(R u71 Z746 71)⟩,⟨(R Z1763 u114 114),(R Z5425 u114 114),(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R Z2501 u108 108),Z6752,(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3527,(R Z7251 u28 28),Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3594,Z7294,(R u1 Z14 1)⟩,⟨Z799,(R Z4906 u84 84),Z799,Z799⟩,⟨Z1823,Z5486,Z1823,Z1823⟩,⟨Z2584,(R Z6789 u108 108),Z2584,Z2584⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3786,(R Z7456 u31 31),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1047 u53 53),(R Z5036 u114 114),(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨Z1955,(R Z5687 u114 114),Z1955,Z1955⟩,⟨(R u62 (R u56 Z2783 56) 62),(R Z6896 u74 74),(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩⟩,⟨⟨(R u71 Z367 71),Z4116,(R Z7597 u31 31),(R u71 Z367 71)⟩,⟨(R u121 Z1276 121),(R Z5141 u84 84),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u57 Z2091 57),(R Z6138 u74 74),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u121 Z3046 121),Z7022,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z632,(R Z4346 u114 114),(R Z7768 u28 28),Z632⟩,⟨(R Z1605 u127 127),(R Z5322 u90 90),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R Z2345 u125 125),(R Z6614 u108 108),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3386,(R Z7145 u74 74),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3645,Z7327,(R u65 Z30 65)⟩,⟨(R u65 Z853 65),Z4930,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1845,Z5530,Z1845,Z1845⟩,⟨Z2647,Z6823,Z2647,Z2647⟩⟩,⟨⟨Z292,Z3861,Z7480,Z292⟩,⟨(R u24 Z1088 24),(R Z5071 u84 84),(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨Z1976,Z5766,Z1976,Z1976⟩,⟨(R u117 Z2864 117),(R Z6923 u31 31),(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨Z447,(R (R Z4167 u84 84) u114 114),Z7624,Z447⟩,⟨(R Z1367 u31 31),(R (R Z5178 u84 84) u114 114),(R Z1367 u31 31),(R Z1367 u31 31)⟩,⟨(R Z2157 u46 46),Z6294,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R Z3121 u108 108),(R Z7040 u74 74),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z4424 u96 96),(R Z7794 u31 31),(R (R Z676 u30 30) u46 46)⟩,⟨(R u65 Z1701 65),(R Z5352 u90 90),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u63 Z2409 63),(R Z6690 u108 108),(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨Z3445,(R Z7164 u74 74),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3707,Z7372,(R u65 Z62 65)⟩,⟨(R (R (R Z912 u84 84) u90 90) u114 114),Z4958,(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R Z912 u84 84) u90 90) u114 114)⟩,⟨Z1871,(R Z5590 u96 96),Z1871,Z1871⟩,⟨Z2668,Z6858,Z2668,Z2668⟩⟩,⟨⟨(R u7 Z316 7),Z3883,Z7510,(R u7 Z316 7)⟩,⟨(R u24 (R u7 Z1135 7) 24),(R Z5092 u84 84),(R u24 (R u7 Z1135 7) 24),(R u24 (R u7 Z1135 7) 24)⟩,⟨(R u71 Z2016 71),Z5961,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z2939 57),(R Z6949 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R Z519 u43 43),Z4227,Z7677,(R Z519 u43 43)⟩,⟨Z1393,(R Z5235 u96 96),Z1393,Z1393⟩,⟨(R (R u107 Z2236 107) u108 108),(R Z6386 u108 108),(R (R u107 Z2236 107) u108 108),(R (R u107 Z2236 107) u108 108)⟩,⟨(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),(R (R Z7064 u74 74) u108 108),(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u7 Z707 7),(R Z4462 u96 96),Z7825,(R u7 Z707 7)⟩,⟨Z1737,(R (R Z5397 u90 90) u114 114),Z1737,Z1737⟩,⟨Z2472,(R Z6736 u74 74),Z2472,Z2472⟩,⟨Z3498,Z7209,Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z141,Z3750,Z7406,Z141⟩,⟨(R Z967 u84 84),(R Z4986 u96 96),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1925,(R (R Z5626 u96 96) u114 114),Z1925,Z1925⟩,⟨(R (R (R Z2714 u84 84) u114 114) u120 120),Z6876,(R (R (R Z2714 u84 84) u114 114) u120 120),(R (R (R Z2714 u84 84) u114 114) u120 120)⟩⟩,⟨⟨(R u71 Z333 71),Z4064,(R Z7557 u108 108),(R u71 Z333 71)⟩,⟨(R u24 Z1193 24),(R (R Z5116 u84 84) u96 96),(R u24 Z1193 24),(R u24 Z1193 24)⟩,⟨Z2052,Z6046,Z2052,Z2052⟩,⟨(R u121 Z2963 121),(R Z6995 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R (R u76 (R Z598 u74 74) 76) u108 108),(R Z4305 u90 90),(R Z7746 u28 28),(R (R u76 (R Z598 u74 74) 76) u108 108)⟩,⟨Z1490,Z5272,Z1490,Z1490⟩,⟨Z2308,(R Z6538 u28 28),Z2308,Z2308⟩,⟨Z3341,(R Z7102 u74 74),Z3341,Z3341⟩⟩,⟨⟨Z754,Z4582,Z754,Z754⟩,⟨(R Z1787 u43 43),(R Z5433 u96 96),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R Z2506 u108 108),(R Z6760 u108 108),(R Z2506 u108 108),(R Z2506 u108 108)⟩,⟨Z3534,(R Z7260 u31 31),Z3534,Z3534⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3614,Z7301,(R u1 Z18 1)⟩,⟨(R u1 Z814 1),(R Z4910 u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1827,Z5501,Z1827,Z1827⟩,⟨Z2619,Z6800,Z2619,Z2619⟩⟩,⟨⟨Z267,Z3826,Z7462,Z267⟩,⟨Z1054,(R Z5045 u114 114),Z1054,Z1054⟩,⟨Z1961,Z5700,Z1961,Z1961⟩,⟨(R u62 Z2790 62),(R Z6900 u74 74),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4135 u84 84),Z7606,(R u1 Z389 1)⟩,⟨(R Z1282 u90 90),(R Z5149 u84 84),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z6149 u74 74),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u121 Z3059 121),Z7026,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z644,Z4362,(R Z7775 u31 31),Z644⟩,⟨(R u1 Z1666 1),(R Z5332 u90 90),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u126 Z2380 126),Z6634,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3413,(R Z7149 u74 74),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3661,Z7337,(R u65 Z34 65)⟩,⟨Z864,(R Z4938 u90 90),Z864,Z864⟩,⟨Z1851,Z5544,Z1851,Z1851⟩,⟨Z2656,(R Z6843 u28 28),Z2656,Z2656⟩⟩,⟨⟨Z296,Z3866,(R Z7485 u108 108),Z296⟩,⟨Z1108,(R (R Z5076 u84 84) u90 90),Z1108,Z1108⟩,⟨(R u7 Z1986 7),(R Z5774 u114 114),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u56 (R u24 Z2882 24) 56),(R Z6928 u108 108),(R u56 (R u24 Z2882 24) 56),(R u56 (R u24 Z2882 24) 56)⟩⟩,⟨⟨Z459,(R Z4182 u84 84),(R Z7646 u28 28),Z459⟩,⟨Z1372,(R (R Z5195 u90 90) u96 96),Z1372,Z1372⟩,⟨(R Z2183 u108 108),Z6325,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u126 Z3202 126),(R Z7047 u74 74),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z681,(R Z4430 u96 96),Z7801,Z681⟩,⟨Z1713,(R Z5361 u90 90),Z1713,Z1713⟩,⟨(R Z2423 u43 43),(R Z6713 u74 74),(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3454,(R (R Z7168 u74 74) u108 108),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3715,(R Z7384 u108 108),(R u65 Z68 65)⟩,⟨(R (R (R Z916 u84 84) u90 90) u114 114),(R Z4966 u96 96),(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114)⟩,⟨(R Z1895 u53 53),(R Z5598 u96 96),(R Z1895 u53 53),(R Z1895 u53 53)⟩,⟨(R u56 Z2673 56),Z6862,(R u56 Z2673 56),(R u56 Z2673 56)⟩⟩,⟨⟨(R u71 Z320 71),(R Z3903 u84 84),(R Z7526 u28 28),(R u71 Z320 71)⟩,⟨(R u7 Z1148 7),(R Z5097 u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2022 71),(R Z5994 u31 31),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z2946 57),(R Z6961 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u107 (R u76 Z526 76) 107),(R Z4255 u90 90),(R Z7684 u108 108),(R u107 (R u76 Z526 76) 107)⟩,⟨Z1464,(R (R Z5241 u96 96) u114 114),Z1464,Z1464⟩,⟨(R (R u107 Z2240 107) u108 108),(R Z6410 u28 28),(R (R u107 Z2240 107) u108 108),(R (R u107 Z2240 107) u108 108)⟩,⟨Z3318,(R (R Z7073 u31 31) u74 74),Z3318,Z3318⟩⟩,⟨⟨(R u7 Z720 7),Z4471,Z7835,(R u7 Z720 7)⟩,⟨Z1749,(R (R Z5406 u90 90) u114 114),Z1749,Z1749⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z6742 u74 74),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3505,Z7220,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3756,Z7417,(R Z165 u12 12)⟩,⟨Z973,(R Z4996 u114 114),Z973,Z973⟩,⟨Z1934,(R Z5633 u96 96),Z1934,Z1934⟩,⟨(R u117 Z2746 117),Z6881,(R u117 Z2746 117),(R u117 Z2746 117)⟩⟩,⟨⟨(R u24 (R u7 Z337 7) 24),(R Z4072 u96 96),Z7572,(R u24 (R u7 Z337 7) 24)⟩,⟨(R u56 (R u24 Z1198 24) 56),(R (R (R Z5121 u84 84) u96 96) u114 114),(R u56 (R u24 Z1198 24) 56),(R u56 (R u24 Z1198 24) 56)⟩,⟨Z2067,Z6077,Z2067,Z2067⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7001 u31 31),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z605,Z4316,(R Z7753 u28 28),Z605⟩,⟨(R Z1498 u125 125),(R Z5292 u114 114),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z6549 u28 28),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3355,(R (R Z7114 u74 74) u108 108),Z3355,Z3355⟩⟩,⟨⟨Z774,(R Z4627 u114 114),Z774,Z774⟩,⟨(R Z1791 u43 43),(R Z5441 u96 96),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u57 Z2521 57),Z6766,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3564,Z7270,Z3564,Z3564⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3572,Z7281,(R u1 Z6 1)⟩,⟨Z782,Z4667,Z782,Z782⟩,⟨(R u107 Z1808 107),(R Z5458 u114 114),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R u121 Z2548 121),Z6773,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R Z190 u84 84),Z3762,(R Z7447 u28 28),(R Z190 u84 84)⟩,⟨(R u24 Z982 24),Z5013,(R u24 Z982 24),(R u24 Z982 24)⟩,⟨(R Z1948 u46 46),(R Z5657 u114 114),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u117 Z2764 117),(R Z6888 u74 74),(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R u24 (R u7 Z342 7) 24),Z4089,(R Z7590 u28 28),(R u24 (R u7 Z342 7) 24)⟩,⟨(R u57 Z1239 57),(R Z5130 u84 84),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2078,Z6098,Z2078,Z2078⟩,⟨Z3018,Z7011,Z3018,Z3018⟩⟩,⟨⟨Z621,Z4330,(R Z7760 u28 28),Z621⟩,⟨Z1590,(R (R Z5314 u90 90) u96 96),Z1590,Z1590⟩,⟨Z2330,(R Z6566 u28 28),Z2330,Z2330⟩,⟨Z3375,(R (R Z7135 u28 28) u74 74),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3620,Z7314,(R u65 Z23 65)⟩,⟨(R u1 Z828 1),(R Z4916 u84 84),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1832,(R Z5514 u96 96),Z1832,Z1832⟩,⟨Z2634,Z6810,Z2634,Z2634⟩⟩,⟨⟨Z272,Z3833,Z7468,Z272⟩,⟨(R u117 Z1067 117),(R Z5061 u84 84),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1968,(R Z5732 u114 114),Z1968,Z1968⟩,⟨Z2825,Z6912,Z2825,Z2825⟩⟩,⟨⟨(R u1 Z405 1),(R Z4143 u84 84),(R Z7614 u108 108),(R u1 Z405 1)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5165 u84 84),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z6218 u108 108),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z7032 u108 108),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z651,Z4379,(R (R Z7787 u31 31) u108 108),Z651⟩,⟨(R u1 Z1678 1),(R (R Z5341 u90 90) u96 96),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u126 Z2390 126),Z6654,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3424,(R Z7155 u74 74),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3672,(R Z7356 u28 28),(R u1 Z39 1)⟩,⟨Z878,(R (R Z4946 u90 90) u114 114),Z878,Z878⟩,⟨Z1863,(R Z5560 u114 114),Z1863,Z1863⟩,⟨Z2661,(R Z6849 u31 31),Z2661,Z2661⟩⟩,⟨⟨(R u7 Z305 7),Z3876,Z7495,(R u7 Z305 7)⟩,⟨(R Z1124 u88 88),(R (R (R Z5082 u84 84) u90 90) u114 114),(R Z1124 u88 88),(R Z1124 u88 88)⟩,⟨(R u7 Z1995 7),(R Z5823 u114 114),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u56 (R u24 Z2891 24) 56),Z6933,(R u56 (R u24 Z2891 24) 56),(R u56 (R u24 Z2891 24) 56)⟩⟩,⟨⟨(R Z464 u12 12),Z4199,(R Z7657 u31 31),(R Z464 u12 12)⟩,⟨Z1379,(R Z5201 u90 90),Z1379,Z1379⟩,⟨(R u107 Z2226 107),Z6354,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u126 Z3207 126),(R Z7054 u74 74),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R Z699 u74 74),(R Z4443 u96 96),Z7810,(R Z699 u74 74)⟩,⟨Z1723,(R Z5375 u90 90),Z1723,Z1723⟩,⟨(R u107 Z2438 107),Z6723,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3470,Z7187,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3732,Z7390,(R u7 (R u1 Z99 1) 7)⟩,⟨Z942,Z4977,Z942,Z942⟩,⟨(R u117 Z1903 117),(R Z5606 u96 96),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2681,Z6869,Z2681,Z2681⟩⟩,⟨⟨(R u71 Z326 71),Z4055,(R Z7533 u31 31),(R u71 Z326 71)⟩,⟨(R u71 Z1174 71),(R Z5105 u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2035,(R Z6014 u108 108),Z2035,Z2035⟩,⟨(R u121 Z2952 121),(R Z6973 u31 31),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u76 Z578 76),(R Z4275 u90 90),(R (R Z7738 u28 28) u31 31),(R u76 Z578 76)⟩,⟨Z1474,Z5256,Z1474,Z1474⟩,⟨Z2259,Z6430,Z2259,Z2259⟩,⟨Z3325,(R (R Z7086 u31 31) u74 74),Z3325,Z3325⟩⟩,⟨⟨(R u71 Z740 71),(R Z4531 u114 114),(R Z7845 u108 108),(R u71 Z740 71)⟩,⟨Z1760,Z5421,Z1760,Z1760⟩,⟨Z2490,Z6748,Z2490,Z2490⟩,⟨Z3522,Z7232,Z3522,Z3522⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3589,(R Z7288 u108 108),(R u1 Z11 1)⟩,⟨(R u76 Z791 76),Z4702,(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1820,Z5471,Z1820,Z1820⟩,⟨Z2579,Z6778,Z2579,Z2579⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3776,(R Z7451 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1023,Z5029,Z1023,Z1023⟩,⟨Z1952,Z5670,Z1952,Z1952⟩,⟨(R (R u117 Z2770 117) u125 125),(R Z6893 u74 74),(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩⟩,⟨⟨(R u71 Z362 71),Z4095,(R Z7594 u28 28),(R u71 Z362 71)⟩,⟨(R u57 Z1248 57),(R Z5136 u84 84),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2082 u120 120),(R Z6118 u74 74),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u63 (R u57 Z3029 57) 63),Z7017,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨Z628,Z4340,(R (R Z7764 u28 28) u108 108),Z628⟩,⟨(R (R Z1602 u96 96) u127 127),(R Z5319 u90 90),(R (R Z1602 u96 96) u127 127),(R (R Z1602 u96 96) u127 127)⟩,⟨Z2339,(R Z6594 u31 31),Z2339,Z2339⟩,⟨Z3382,(R (R (R Z7141 u31 31) u74 74) u108 108),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3641,(R Z7322 u28 28),(R u65 Z27 65)⟩,⟨(R u65 Z847 65),(R Z4924 u96 96),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1836,Z5521,Z1836,Z1836⟩,⟨Z2644,(R Z6814 u108 108),Z2644,Z2644⟩⟩,⟨⟨Z289,Z3858,Z7477,Z289⟩,⟨(R u24 Z1079 24),(R Z5066 u84 84),(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨Z1973,Z5761,Z1973,Z1973⟩,⟨(R u63 Z2842 63),Z6919,(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4162 u84 84),Z7621,(R u65 Z431 65)⟩,⟨(R (R Z1363 u28 28) u31 31),(R (R Z5172 u84 84) u114 114),(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,⟨Z2136,(R Z6254 u28 28),Z2136,Z2136⟩,⟨Z3115,(R Z7037 u74 74),Z3115,Z3115⟩⟩,⟨⟨Z657,(R Z4400 u114 114),(R (R Z7791 u31 31) u108 108),Z657⟩,⟨(R u65 Z1695 65),(R (R (R Z5346 u90 90) u96 96) u114 114),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2401,(R Z6674 u108 108),Z2401,Z2401⟩,⟨Z3430,(R Z7161 u74 74),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3690,(R Z7364 u31 31),(R u1 Z43 1)⟩,⟨Z885,Z4954,Z885,Z885⟩,⟨(R Z1868 u108 108),Z5570,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2665,(R Z6854 u31 31),Z2665,Z2665⟩⟩,⟨⟨(R u7 Z309 7),Z3880,(R Z7503 u31 31),(R u7 Z309 7)⟩,⟨(R Z1128 u88 88),(R (R Z5089 u84 84) u96 96),(R Z1128 u88 88),(R Z1128 u88 88)⟩,⟨(R u71 Z2010 71),(R Z5855 u114 114),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z2933 57),Z6941,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R (R Z515 u12 12) u43 43),Z4214,(R Z7674 u108 108),(R (R Z515 u12 12) u43 43)⟩,⟨Z1390,(R Z5209 u96 96),Z1390,Z1390⟩,⟨(R u107 Z2233 107),Z6377,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z7061 u74 74),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z703 u74 74),(R (R Z4447 u96 96) u114 114),Z7815,(R Z703 u74 74)⟩,⟨Z1734,(R (R Z5391 u90 90) u114 114),Z1734,Z1734⟩,⟨Z2459,(R Z6731 u74 74),Z2459,Z2459⟩,⟨Z3488,Z7199,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3738,(R Z7394 u108 108),(R u71 (R u65 Z125 65) 71)⟩,⟨Z961,(R Z4983 u96 96),Z961,Z961⟩,⟨(R u117 Z1914 117),(R Z5612 u96 96),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u56 Z2685 56),Z6873,(R u56 Z2685 56),(R u56 Z2685 56)⟩⟩,⟨⟨(R u71 Z330 71),Z4061,Z7547,(R u71 Z330 71)⟩,⟨(R u24 Z1184 24),(R Z5110 u84 84),(R u24 Z1184 24),(R u24 Z1184 24)⟩,⟨(R u56 Z2042 56),Z6037,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u121 Z2957 121),Z6979,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R (R u76 (R Z595 u74 74) 76) u108 108),(R Z4287 u90 90),(R Z7742 u28 28),(R (R u76 (R Z595 u74 74) 76) u108 108)⟩,⟨Z1484,Z5266,Z1484,Z1484⟩,⟨(R (R Z2267 u12 12) u43 43),Z6469,(R (R Z2267 u12 12) u43 43),(R (R Z2267 u12 12) u43 43)⟩,⟨Z3333,(R Z7093 u74 74),Z3333,Z3333⟩⟩,⟨⟨(R u71 Z748 71),Z4562,(R Z7851 u108 108),(R u71 Z748 71)⟩,⟨(R Z1764 u114 114),Z5426,(R Z1764 u114 114),(R Z1764 u114 114)⟩,⟨(R Z2502 u108 108),Z6757,(R Z2502 u108 108),(R Z2502 u108 108)⟩,⟨Z3528,(R Z7255 u28 28),Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3595,Z7295,(R u1 Z15 1)⟩,⟨(R u76 Z802 76),(R Z4907 u84 84),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1824,(R Z5488 u114 114),Z1824,Z1824⟩,⟨Z2585,Z6793,Z2585,Z2585⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3787,(R (R Z7457 u31 31) u108 108),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1049 u53 53),Z5037,(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z1957,Z5691,Z1957,Z1957⟩,⟨(R u62 (R u56 Z2786 56) 62),(R (R Z6897 u74 74) u108 108),(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4123 u84 84),(R Z7599 u31 31),(R u71 Z369 71)⟩,⟨(R u121 Z1277 121),(R (R Z5142 u84 84) u114 114),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u57 Z2093 57),(R Z6142 u74 74),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 (R u107 Z3047 107) 121),(R Z7023 u108 108),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨Z635,(R Z4347 u114 114),(R Z7769 u31 31),Z635⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),(R Z5325 u90 90),(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64)⟩,⟨(R Z2346 u125 125),Z6622,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3388,(R Z7146 u74 74),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3647,(R Z7328 u108 108),(R u65 Z31 65)⟩,⟨(R u65 Z854 65),(R Z4931 u114 114),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1847,(R Z5536 u114 114),Z1847,Z1847⟩,⟨Z2649,(R Z6840 u28 28),Z2649,Z2649⟩⟩,⟨⟨Z293,Z3862,Z7481,Z293⟩,⟨(R u24 Z1092 24),(R (R Z5073 u84 84) u90 90),(R u24 Z1092 24),(R u24 Z1092 24)⟩,⟨Z1977,(R Z5768 u114 114),Z1977,Z1977⟩,⟨(R (R Z2876 u120 120) u127 127),Z6925,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨Z450,(R (R Z4168 u84 84) u114 114),(R Z7628 u108 108),Z450⟩,⟨Z1368,(R (R Z5181 u84 84) u114 114),Z1368,Z1368⟩,⟨(R Z2159 u46 46),(R Z6309 u28 28),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R (R u62 (R (R (R Z3194 u30 30) u46 46) u61 61) 62) u64 64),(R Z7041 u74 74),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4427 u96 96),(R Z7796 u31 31),(R (R Z677 u30 30) u46 46)⟩,⟨(R u65 Z1703 65),(R Z5353 u90 90),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u63 Z2411 63),(R Z6694 u108 108),(R u63 Z2411 63),(R u63 Z2411 63)⟩,⟨Z3446,(R Z7165 u74 74),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3708,Z7375,(R u65 Z64 65)⟩,⟨(R (R Z913 u84 84) u114 114),Z4959,(R (R Z913 u84 84) u114 114),(R (R Z913 u84 84) u114 114)⟩,⟨Z1873,(R Z5591 u96 96),Z1873,Z1873⟩,⟨Z2670,(R Z6859 u108 108),Z2670,Z2670⟩⟩,⟨⟨(R u7 Z317 7),Z3884,(R (R Z7522 u28 28) u31 31),(R u7 Z317 7)⟩,⟨(R u24 (R u7 Z1139 7) 24),(R Z5094 u84 84),(R u24 (R u7 Z1139 7) 24),(R u24 (R u7 Z1139 7) 24)⟩,⟨(R u71 Z2018 71),Z5974,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z2940 57),(R Z6950 u31 31),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u76 Z522 76),(R Z4231 u114 114),(R Z7678 u108 108),(R u76 Z522 76)⟩,⟨(R u76 Z1430 76),(R Z5237 u96 96),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R (R u107 Z2237 107) u108 108),Z6394,(R (R u107 Z2237 107) u108 108),(R (R u107 Z2237 107) u108 108)⟩,⟨(R u126 Z3302 126),(R Z7066 u74 74),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u7 Z710 7),(R Z4463 u96 96),(R Z7827 u108 108),(R u7 Z710 7)⟩,⟨Z1738,(R Z5398 u90 90),Z1738,Z1738⟩,⟨(R (R Z2475 u46 46) u64 64),(R (R Z6739 u31 31) u74 74),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3500,Z7213,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3752,Z7408,(R Z162 u12 12)⟩,⟨(R Z968 u84 84),(R Z4989 u96 96),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1927,(R Z5627 u96 96),Z1927,Z1927⟩,⟨(R (R (R Z2715 u84 84) u114 114) u120 120),Z6877,(R (R (R Z2715 u84 84) u114 114) u120 120),(R (R (R Z2715 u84 84) u114 114) u120 120)⟩⟩,⟨⟨Z334,Z4067,Z7558,Z334⟩,⟨(R u56 (R u24 Z1195 24) 56),(R (R Z5117 u84 84) u96 96),(R u56 (R u24 Z1195 24) 56),(R u56 (R u24 Z1195 24) 56)⟩,⟨Z2057,Z6050,Z2057,Z2057⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z6996 u28 28),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z599,(R Z4308 u90 90),(R Z7748 u28 28),Z599⟩,⟨(R Z1495 u125 125),Z5275,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2310,(R Z6542 u28 28),Z2310,Z2310⟩,⟨Z3351,(R (R Z7109 u31 31) u74 74),Z3351,Z3351⟩⟩,⟨⟨Z758,Z4584,Z758,Z758⟩,⟨Z1788,(R Z5435 u96 96),Z1788,Z1788⟩,⟨Z2507,Z6763,Z2507,Z2507⟩,⟨Z3545,(R (R Z7261 u31 31) u108 108),Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3615,Z7302,(R u65 Z19 65)⟩,⟨(R u1 Z817 1),(R Z4911 u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1828,(R Z5509 u96 96),Z1828,Z1828⟩,⟨Z2620,(R Z6802 u108 108),Z2620,Z2620⟩⟩,⟨⟨Z268,Z3827,Z7463,Z268⟩,⟨(R u117 Z1056 117),Z5049,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1962,(R Z5711 u114 114),Z1962,Z1962⟩,⟨(R u62 Z2792 62),Z6904,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4136 u84 84),Z7607,(R u1 Z392 1)⟩,⟨Z1296,(R Z5150 u84 84),Z1296,Z1296⟩,⟨(R u121 Z2115 121),(R Z6150 u74 74),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 (R u107 Z3060 107) 121),(R Z7027 u108 108),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨Z646,Z4364,(R Z7777 u31 31),Z646⟩,⟨(R u1 Z1668 1),(R Z5333 u90 90),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u126 Z2382 126),(R Z6638 u108 108),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3415,(R Z7150 u74 74),Z3415,Z3415⟩⟩⟩,⟨⟨⟨Z35,Z3663,Z7338,Z35⟩,⟨Z866,(R (R Z4939 u90 90) u96 96),Z866,Z866⟩,⟨Z1854,(R Z5545 u114 114),Z1854,Z1854⟩,⟨Z2657,(R (R Z6844 u28 28) u108 108),Z2657,Z2657⟩⟩,⟨⟨Z297,Z3868,Z7486,Z297⟩,⟨Z1110,(R (R Z5077 u84 84) u90 90),Z1110,Z1110⟩,⟨(R u7 Z1987 7),(R Z5777 u114 114),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u56 Z2884 56),Z6929,(R u56 Z2884 56),(R u56 Z2884 56)⟩⟩,⟨⟨Z460,(R Z4183 u84 84),(R Z7647 u28 28),Z460⟩,⟨Z1373,(R Z5196 u90 90),Z1373,Z1373⟩,⟨(R (R Z2185 u74 74) u108 108),Z6326,(R (R Z2185 u74 74) u108 108),(R (R Z2185 u74 74) u108 108)⟩,⟨(R u126 Z3203 126),(R Z7048 u74 74),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z686,(R Z4431 u96 96),Z7803,Z686⟩,⟨Z1714,(R Z5366 u90 90),Z1714,Z1714⟩,⟨(R u107 Z2428 107),Z6714,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3455,(R (R Z7169 u74 74) u108 108),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3725,Z7386,(R u65 Z71 65)⟩,⟨Z917,Z4969,Z917,Z917⟩,⟨(R Z1897 u53 53),(R Z5600 u96 96),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨Z2675,Z6863,Z2675,Z2675⟩⟩,⟨⟨(R u71 Z321 71),(R Z3922 u96 96),(R (R Z7527 u28 28) u108 108),(R u71 Z321 71)⟩,⟨(R u71 Z1167 71),(R Z5100 u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u71 Z2023 71),Z5998,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z2947 57),Z6964,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u107 (R u76 Z529 76) 107),(R Z4260 u90 90),(R (R Z7733 u28 28) u31 31),(R u107 (R u76 Z529 76) 107)⟩,⟨(R (R (R Z1469 u30 30) u31 31) u61 61),(R Z5242 u96 96),(R (R (R Z1469 u30 30) u31 31) u61 61),(R (R (R Z1469 u30 30) u31 31) u61 61)⟩,⟨(R u107 Z2241 107),(R Z6414 u31 31),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3319,(R Z7075 u74 74),Z3319,Z3319⟩⟩,⟨⟨(R u7 Z723 7),Z4485,(R Z7837 u108 108),(R u7 Z723 7)⟩,⟨Z1751,(R Z5410 u90 90),Z1751,Z1751⟩,⟨Z2482,(R Z6743 u74 74),Z2482,Z2482⟩,⟨Z3506,Z7221,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3757,Z7418,(R Z166 u12 12)⟩,⟨Z974,Z5000,Z974,Z974⟩,⟨Z1937,(R Z5636 u96 96),Z1937,Z1937⟩,⟨(R u117 Z2755 117),(R Z6884 u74 74),(R u117 Z2755 117),(R u117 Z2755 117)⟩⟩,⟨⟨(R u7 Z338 7),Z4079,Z7573,(R u7 Z338 7)⟩,⟨(R u56 (R u24 Z1200 24) 56),(R (R Z5122 u84 84) u96 96),(R u56 (R u24 Z1200 24) 56),(R u56 (R u24 Z1200 24) 56)⟩,⟨Z2069,Z6078,Z2069,Z2069⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7003 u31 31),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z606,(R Z4319 u96 96),(R Z7754 u28 28),Z606⟩,⟨(R u126 Z1535 126),Z5296,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6550 u28 28),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3357,(R (R (R Z7128 u28 28) u31 31) u74 74),Z3357,Z3357⟩⟩,⟨⟨Z778,Z4644,Z778,Z778⟩,⟨(R u107 Z1793 107),Z5444,(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨(R u57 Z2522 57),Z6767,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3566,Z7273,Z3566,Z3566⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40601 ok40601)
