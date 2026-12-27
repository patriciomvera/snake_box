import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s37216 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3449251) (lf 972885284000301124) (lf 90117)) (node (lf 3288653861) (lf 136347495612468) (lf 3288653861) (lf 3288653861)) (node (lf 13826089098) (lf 1130514566271811592) (lf 13826089098) (lf 13826089098)) (node (lf 1957999) (lf 7674638242969750470664) (lf 1957999) (lf 1957999))) (node (node (lf 95118293082253) (lf 105561572507659) (lf 95118293082253) (lf 95118293082253)) (node (lf 11879702699) (lf 8265042170506912530496) (lf 11879702699) (lf 11879702699)) (node (lf 119311307530437) (lf 1130514567211335702) (lf 119311307530437) (lf 119311307530437)) (node (lf 141303956299961) (lf 8560054939110678544396) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 117108525670547) (lf 837755299711893532) (lf 117108525670547) (lf 117108525670547)) (node (lf 9224227824150620029098) (lf 1117009263874195540) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 6241820701) (lf 1130500274633703462) (lf 6241820701) (lf 6241820701)) (node (lf 3260681) (lf 7453250302382673575962) (lf 3260681) (lf 3260681))) (node (node (lf 2214846487) (lf 8412670155297269645356) (lf 2214846487) (lf 2214846487)) (node (lf 117111478853827) (lf 136347495776346) (lf 117111478853827) (lf 117111478853827)) (node (lf 130307766132901) (lf 1103500669115629636) (lf 130307766132901) (lf 130307766132901)) (node (lf 3473729) (lf 8560172045895129923620) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1335443) (lf 3441023) (lf 8191291221909447508030) (lf 1335443)) (node (lf 90068884532267569981440010) (lf 125352782102580) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 5436465227) (lf 1130493675819008012) (lf 5436465227) (lf 5436465227)) (node (lf 974931) (lf 8560172030501967134728) (lf 974931) (lf 974931))) (node (node (lf 1433745) (lf 9329164374) (lf 1433745) (lf 1433745)) (node (lf 106114751783085) (lf 12885639232) (lf 106114751783085) (lf 106114751783085)) (node (lf 103367511432038939215151126) (lf 1130517866014703642) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1007675) (lf 738671705165398036) (lf 1007675) (lf 1007675))) (node (node (lf 14564139159) (lf 1026906483659030556) (lf 14564139159) (lf 14564139159)) (node (lf 8523358271) (lf 9150611997831264501844) (lf 8523358271) (lf 8523358271)) (node (lf 123160269275294) (lf 1103512761730449446) (lf 123160269275294) (lf 123160269275294)) (node (lf 3162391) (lf 101166075904032) (lf 3162391) (lf 3162391))) (node (node (lf 53330676293661) (lf 1116987273641672748) (lf 53330676293661) (lf 53330676293661)) (node (lf 13826064578) (lf 15033417824) (lf 13826064578) (lf 13826064578)) (node (lf 16577798375) (lf 1130534362313244752) (lf 16577798375) (lf 16577798375)) (node (lf 3375445) (lf 936849888703545382) (lf 3375445) (lf 3375445)))) (node (node (node (lf 10000343173) (lf 94567328858156) (lf 8191327257303536304202) (lf 10000343173)) (node (lf 11068262641749675245580) (lf 105565599039546) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 1712209) (lf 1130485979774369812) (lf 1712209) (lf 1712209)) (node (lf 2023603) (lf 6493920523659648335884) (lf 2023603) (lf 2023603))) (node (node (lf 3288604689) (lf 15301640199) (lf 3288604689) (lf 3288604689)) (node (lf 1387172460461703204) (lf 8486457146985404858440) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 15101272277) (lf 134704133701664) (lf 15101272277) (lf 15101272277)) (node (lf 2007229) (lf 7674701299961603538964) (lf 2007229) (lf 2007229))) (node (node (lf 85232590831888008332066826) (lf 1035913684658733084) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 175926223028256) (lf 1026943867054456918) (lf 175926223028256) (lf 175926223028256)) (node (lf 9445746397716005191888) (lf 1103489672657010736) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3457321) (lf 1044942872669356064) (lf 3457321) (lf 3457321))) (node (node (lf 11476983971) (lf 136350985551916) (lf 11476983971) (lf 11476983971)) (node (lf 99135754527527676485861384) (lf 137997837049864) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7047258185) (lf 7453115184498247565320) (lf 7047258185) (lf 7047258185)) (node (lf 3277151) (lf 8781623047872106397734) (lf 3277151) (lf 3277151)))) (node (node (node (lf 13490004101) (lf 125351036878859) (lf 13490004101) (lf 13490004101)) (node (lf 8707709976289488486564) (lf 12482986042) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 5839151171) (lf 1130525562193559572) (lf 5839151171) (lf 5839151171)) (node (lf 8523817079) (lf 7010456379322219577356) (lf 8523817079) (lf 8523817079))) (node (node (lf 10134659219) (lf 8412490002516081475612) (lf 10134659219) (lf 10134659219)) (node (lf 16711688377) (lf 9150593976835685220424) (lf 16711688377) (lf 16711688377)) (node (lf 52232909840411) (lf 101166076616740) (lf 52232909840411) (lf 52232909840411)) (node (lf 3187075) (lf 1071957876451164182) (lf 3187075) (lf 3187075))) (node (node (lf 10478164982626875817996) (lf 837764094731173932) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 1614019) (lf 16643981398) (lf 1614019) (lf 1614019)) (node (lf 15369789603) (lf 118759604838488) (lf 15369789603) (lf 15369789603)) (node (lf 3506485) (lf 7453277329477995986980) (lf 3506485) (lf 3506485))) (node (node (lf 125905692565637) (lf 13422362676) (lf 125905692565637) (lf 125905692565637)) (node (lf 128106595131529) (lf 1130485978969063432) (lf 128106595131529) (lf 128106595131529)) (node (lf 61030076801067) (lf 6272631650169745866760) (lf 61030076801067) (lf 61030076801067)) (node (lf 3391851) (lf 7674728336952530599984) (lf 3391851) (lf 3391851))))) (node (node (node (node (lf 155659) (lf 3187075) (lf 972888582535184458) (lf 155659)) (node (lf 7046832167) (lf 7114276916) (lf 7046832167) (lf 7046832167)) (node (lf 6241787979) (lf 1103500665089097736) (lf 6241787979) (lf 6241787979)) (node (lf 69826438291503) (lf 909828288926007304) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 774698310208405636) (lf 116554004594699) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 11745452199) (lf 8265096213702441074752) (lf 11745452199) (lf 11745452199)) (node (lf 121510599237781) (lf 1103509462121775126) (lf 121510599237781) (lf 121510599237781)) (node (lf 141303956185273) (lf 882806691430170636) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 117108525670533) (lf 8412580074508629049372) (lf 117108525670533) (lf 117108525670533)) (node (lf 9224227823600260169882) (lf 116555346821204) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 14832803997) (lf 138001058676774) (lf 14832803997) (lf 14832803997)) (node (lf 3244301) (lf 999900282681540634) (lf 3244301) (lf 3244301))) (node (node (lf 4228112411) (lf 954857687458938924) (lf 4228112411) (lf 4228112411)) (node (lf 117111478853765) (lf 136347898544218) (lf 117111478853765) (lf 117111478853765)) (node (lf 9003074085041039229092) (lf 1130517869235929162) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3457353) (lf 8191327236412815376420) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1089541) (lf 85771235524636) (lf 8781695118660283990078) (lf 1089541)) (node (lf 783720904639398026) (lf 136347495776308) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 7449731147) (lf 1130496974353940492) (lf 7449731147) (lf 7449731147)) (node (lf 1007667) (lf 8191291192222633558024) (lf 1007667) (lf 1007667))) (node (node (lf 1695883) (lf 9329000538) (lf 1695883) (lf 1695883)) (node (lf 97318457409680) (lf 1008911878103760960) (lf 97318457409680) (lf 97318457409680)) (node (lf 66526426882133) (lf 134701180551200) (lf 66526426882133) (lf 66526426882133)) (node (lf 893021) (lf 936830091722489876) (lf 893021) (lf 893021))) (node (node (lf 14564139145) (lf 85769021243420) (lf 14564139145) (lf 14564139145)) (node (lf 96114251527134608856825886) (lf 14227947604) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 14966964382) (lf 138001058709546) (lf 14966964382) (lf 14966964382)) (node (lf 3326231) (lf 936838887815544864) (lf 3326231) (lf 3326231))) (node (node (lf 87046201075363972919820304) (lf 123156845821996) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 15436726466) (lf 15301689444) (lf 15436726466) (lf 15436726466)) (node (lf 15504007335) (lf 1103512765085892696) (lf 15504007335) (lf 15504007335)) (node (lf 3490133) (lf 1071957877524906022) (lf 3490133) (lf 3490133)))) (node (node (node (lf 11074117765) (lf 94567328989228) (lf 8560289163674697580624) (lf 11074117765)) (node (lf 97318390292621) (lf 900822187169611834) (lf 97318390292621) (lf 97318390292621)) (node (lf 123709085573321) (lf 1103473178103300116) (lf 123709085573321) (lf 123709085573321)) (node (lf 1859795) (lf 7453151215494289850380) (lf 1859795) (lf 1859795))) (node (node (lf 11879456909) (lf 15436177510) (lf 11879456909) (lf 11879456909)) (node (lf 4228276263) (lf 954873080621727816) (lf 4228276263) (lf 4228276263)) (node (lf 136904298930377) (lf 134705073340448) (lf 136904298930377) (lf 136904298930377)) (node (lf 9445858999802391134396) (lf 7969930269934786052116) (lf 9445858999802391134396) (lf 9445858999802391134396))) (node (node (lf 102814874558611) (lf 10470015004) (lf 102814874558611) (lf 102814874558611)) (node (lf 869299194305118384) (lf 1117015860944044118) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1153045214564909264) (lf 1103500667773452336) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3244331) (lf 999913472794427424) (lf 3244331) (lf 3244331))) (node (node (lf 15235113123) (lf 12482723892) (lf 15235113123) (lf 15235113123)) (node (lf 13490495625) (lf 137999716098084) (lf 13490495625) (lf 13490495625)) (node (lf 136904835915977) (lf 6051225685288554807304) (lf 136904835915977) (lf 136904835915977)) (node (lf 3490145) (lf 855785095679164458) (lf 3490145) (lf 3490145)))) (node (node (node (lf 106507) (lf 900822184887795723) (lf 106507) (lf 106507)) (node (lf 8707709976289488437388) (lf 1008908579568877626) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14295916691) (lf 1130488178931875862) (lf 14295916691) (lf 14295916691)) (node (lf 8523800679) (lf 738667307118886924) (lf 8523800679) (lf 8523800679))) (node (node (lf 10403111059) (lf 9150359765465805717532) (lf 10403111059) (lf 10403111059)) (node (lf 34638576115739) (lf 126457259802696) (lf 34638576115739) (lf 34638576115739)) (node (lf 104576584825608357357895706) (lf 1130514568150859812) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3252619) (lf 747682203089240090) (lf 3252619) (lf 3252619))) (node (node (lf 121506572230805) (lf 864785692227010604) (lf 121506572230805) (lf 121506572230805)) (node (lf 1663171) (lf 1035951066443415642) (lf 1663171) (lf 1663171)) (node (lf 1876069) (lf 134705745166440) (lf 1876069) (lf 1876069)) (node (lf 3424567) (lf 8781442902787499622436) (lf 3424567) (lf 3424567))) (node (node (lf 125355399856260) (lf 1008922871206674484) (lf 125355399856260) (lf 125355399856260)) (node (lf 128107668906121) (lf 1130493675550572552) (lf 128107668906121) (lf 128107668906121)) (node (lf 109412288176133265261609002) (lf 7674584199774221926408) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3285391) (lf 8191291214212866113584) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3416479) (lf 1044949475108126800) (lf 77978150488493595035746308)) (node (lf 7046733833) (lf 1026943867054456884) (lf 7046733833) (lf 7046733833)) (node (lf 5436383245) (lf 1130534357481406472) (lf 5436383245) (lf 5436383245)) (node (lf 16040902862) (lf 1044936277747367944) (lf 16040902862) (lf 16040902862))) (node (node (lf 253969) (lf 14228217940) (lf 253969) (lf 253969)) (node (lf 16040452263) (lf 1008911876090413120) (lf 16040452263) (lf 16040452263)) (node (lf 9003002018649834406036) (lf 1130493676758532122) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 9445854497302812360888) (lf 8560172032700990390284) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 10256777031044682629126) (lf 864776898818342940) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 12953559213) (lf 8412724220483030745172) (lf 12953559213) (lf 12953559213)) (node (lf 53332690001999) (lf 1130514568285077542) (lf 53332690001999) (lf 53332690001999)) (node (lf 3211535) (lf 8560172040397571784730) (lf 3211535) (lf 3211535))) (node (node (lf 6375858207) (lf 94565114232876) (lf 6375858207) (lf 6375858207)) (node (lf 954873085387358340) (lf 1026943868799320160) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 1892455) (lf 1130531063375659082) (lf 1892455) (lf 1892455)) (node (lf 3457357) (lf 828759099599880230) (lf 3457357) (lf 3457357)))) (node (node (node (lf 4630585349) (lf 85771235967004) (lf 8191291225207982391364) (lf 4630585349)) (node (lf 1417261) (lf 136347898544180) (lf 1417261) (lf 1417261)) (node (lf 14966989007) (lf 138001058463756) (lf 14966989007) (lf 14966989007)) (node (lf 111830139851395718072385586) (lf 8560262102494514708488) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 927837191354318986) (lf 9329164378) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 1466419) (lf 1035933475868033088) (lf 1466419) (lf 1466419)) (node (lf 53332287332425) (lf 134701985955872) (lf 53332287332425) (lf 53332287332425)) (node (lf 2056413) (lf 7674593213570546450452) (lf 2056413) (lf 2056413))) (node (node (lf 118759605059720) (lf 8486511165991677591580) (lf 118759605059720) (lf 118759605059720)) (node (lf 105565935583406) (lf 14228111444) (lf 105565935583406) (lf 105565935583406)) (node (lf 53332689952801) (lf 1130522265135022122) (lf 53332689952801) (lf 53332689952801)) (node (lf 3277083) (lf 936839987327189024) (lf 3277083) (lf 3277083))) (node (node (lf 2885984291) (lf 125355869110316) (lf 2885984291) (lf 2885984291)) (node (lf 44535120437257) (lf 15301853284) (lf 44535120437257) (lf 44535120437257)) (node (lf 9076870068535266394278) (lf 1071978764957499486) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3490135) (lf 7674728331454972461094) (lf 3490135) (lf 3490135)))) (node (node (node (lf 13221798021) (lf 94566456066059) (lf 13221798021) (lf 13221798021)) (node (lf 130303739125901) (lf 9150539925943575281722) (lf 130303739125901) (lf 130303739125901)) (node (lf 114912791167120) (lf 1103478675661520916) (lf 114912791167120) (lf 114912791167120)) (node (lf 991349) (lf 8559955859918876213260) (lf 991349) (lf 991349))) (node (node (lf 14027202705) (lf 9329164394) (lf 14027202705) (lf 14027202705)) (node (lf 7986470951) (lf 13422477384) (lf 7986470951) (lf 7986470951)) (node (lf 1117015867454554312) (lf 138004682096672) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 69826438225983) (lf 693636808134836246) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 837755303000948874) (lf 94564040212524) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 1153027620231119024) (lf 1117018059967332438) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 7181475939) (lf 1130531061630828592) (lf 7181475939) (lf 7181475939)) (node (lf 3457325) (lf 7010510435711887654948) (lf 3457325) (lf 3457325))) (node (node (lf 29140078338083) (lf 1035933474257109044) (lf 29140078338083) (lf 29140078338083)) (node (lf 15638143177) (lf 138001460928574) (lf 15638143177) (lf 15638143177)) (node (lf 1117020816129425608) (lf 7231817306008113594376) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3424613) (lf 7969903260431649685546) (lf 3424613) (lf 3424613)))) (node (node (node (lf 1155211) (lf 1026922976333217803) (lf 1155211) (lf 1155211)) (node (lf 4228259887) (lf 1035930177333149754) (lf 4228259887) (lf 4228259887)) (node (lf 46734814781461) (lf 1130494776001740822) (lf 46734814781461) (lf 46734814781461)) (node (lf 974951) (lf 7453223273088327909388) (lf 974951) (lf 974951))) (node (node (lf 1220629) (lf 1008892084880834588) (lf 1220629) (lf 1220629)) (node (lf 11585104751532957909018) (lf 136352864600136) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 6510321755) (lf 999889285082234916) (lf 6510321755) (lf 6510321755)) (node (lf 3416479) (lf 936833390257373210) (lf 3416479) (lf 3416479))) (node (node (lf 846763051944411276) (lf 105564659515436) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1613893) (lf 123153758814298) (lf 1613893) (lf 1613893)) (node (lf 107598678076773038304280644) (lf 1130517868430622782) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3391803) (lf 999900283352629284) (lf 3391803) (lf 3391803))) (node (node (lf 385063) (lf 14227767348) (lf 385063) (lf 385063)) (node (lf 7181295691) (lf 1103478674856214536) (lf 7181295691) (lf 7181295691)) (node (lf 7315742821) (lf 7010510420318724866056) (lf 7315742821) (lf 7315742821)) (node (lf 3359091) (lf 882809992917844030) (lf 3359091) (lf 3359091))))) (node (node (node (node (lf 1597573) (lf 3539325) (lf 1071978769453793374) (lf 1597573)) (node (lf 58827831877675) (lf 123153758814260) (lf 58827831877675) (lf 58827831877675)) (node (lf 12249124504285802479628) (lf 1130488178260787212) (lf 12249124504285802479628) (lf 12249124504285802479628)) (node (lf 131407076245678) (lf 7453367386077380771848) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 647215) (lf 123154631229526) (lf 647215) (lf 647215)) (node (lf 4362477615) (lf 105561572687936) (lf 4362477615) (lf 4362477615)) (node (lf 48934106587159) (lf 138001058578458) (lf 48934106587159) (lf 48934106587159)) (node (lf 2056315) (lf 6051225691885624573972) (lf 2056315) (lf 2056315))) (node (node (lf 12416376981) (lf 954848890023739420) (lf 12416376981) (lf 12416376981)) (node (lf 4362592315) (lf 9150593983432754987092) (lf 4362592315) (lf 4362592315)) (node (lf 69825364451359) (lf 1130522264866586662) (lf 69825364451359) (lf 69825364451359)) (node (lf 3326223) (lf 8191291202118238208026) (lf 3326223) (lf 3326223))) (node (node (lf 12819095703) (lf 1008900880974168108) (lf 12819095703) (lf 12819095703)) (node (lf 1026937276696404100) (lf 15033253984) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 13208400238713586335782) (lf 972891876976427088) (lf 13208400238713586335782) (lf 13208400238713586335782)) (node (lf 3260753) (lf 8560081975002093977638) (lf 3260753) (lf 3260753)))) (node (node (node (lf 2483200005) (lf 85771236130844) (lf 8560289157077627813956) (lf 2483200005)) (node (lf 59926403964965) (lf 8265006138411358617658) (lf 59926403964965) (lf 59926403964965)) (node (lf 16040714443) (lf 1103500665357533196) (lf 16040714443) (lf 16040714443)) (node (lf 2007219) (lf 666609712812425228) (lf 2007219) (lf 2007219))) (node (node (lf 3288473613) (lf 1117015860944044039) (lf 3288473613) (lf 3288473613)) (node (lf 483379) (lf 12885934144) (lf 483379) (lf 483379)) (node (lf 12691792317210438565960) (lf 138001460477984) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 2105565) (lf 7674638249566820237332) (lf 2105565) (lf 2105565))) (node (node (lf 50031738724379) (lf 1026906484061798428) (lf 50031738724379) (lf 50031738724379)) (node (lf 105015844126878) (lf 7114276950) (lf 105015844126878) (lf 105015844126878)) (node (lf 12986944728738600452128) (lf 1130534359763107882) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3211553) (lf 127555697704992) (lf 3211553) (lf 3211553))) (node (node (lf 11208532131) (lf 1035922480751755308) (lf 11208532131) (lf 11208532131)) (node (lf 57730333810761) (lf 16643981418) (lf 57730333810761) (lf 57730333810761)) (node (lf 8121032807) (lf 5460866824533992112136) (lf 8121032807) (lf 8121032807)) (node (lf 3440987) (lf 8560226090190170095654) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1122313) (lf 116557561364532) (lf 1122313) (lf 1122313)) (node (lf 130304007577741) (lf 102261695627322) (lf 130304007577741) (lf 130304007577741)) (node (lf 1728595) (lf 1130507970007253012) (lf 1728595) (lf 1728595)) (node (lf 2040053) (lf 6125012663782550487052) (lf 2040053) (lf 2040053))) (node (node (lf 1812111379) (lf 774704901304713244) (lf 1812111379) (lf 1812111379)) (node (lf 1396180759832051750) (lf 109958277054536) (lf 1396180759832051750) (lf 1396180759832051750)) (node (lf 51133398278171) (lf 792723702222815268) (lf 51133398278171) (lf 51133398278171)) (node (lf 17249018081) (lf 828755799991205910) (lf 17249018081) (lf 17249018081))) (node (node (lf 18143888236557) (lf 11543150636) (lf 18143888236557) (lf 18143888236557)) (node (lf 5570601027) (lf 126452293746774) (lf 5570601027) (lf 5570601027)) (node (lf 7181459523) (lf 134703329247300) (lf 7181459523) (lf 7181459523)) (node (lf 3375413) (lf 8560054952304818077732) (lf 3375413) (lf 3375413))) (node (node (lf 6778429477) (lf 954873077803057204) (lf 6778429477) (lf 6778429477)) (node (lf 128107132035269) (lf 1103458883646619656) (lf 128107132035269) (lf 128107132035269)) (node (lf 61030211084331) (lf 747672307484590088) (lf 61030211084331) (lf 61030211084331)) (node (lf 3359079) (lf 1071957878195994672) (lf 3359079) (lf 3359079)))) (node (node (node (lf 1155085) (lf 12483387450) (lf 1155085) (lf 1155085)) (node (lf 7449468971) (lf 136351925076026) (lf 7449468971) (lf 7449468971)) (node (lf 102762974726248130400632900) (lf 138001058545686) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 13872496543863466164312) (lf 7674593209172499939340) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 46732801122309) (lf 85770363109404) (lf 46732801122309) (lf 46732801122309)) (node (lf 105015911276715) (lf 1026937269984608340) (lf 105015911276715) (lf 105015911276715)) (node (lf 6510321749) (lf 1130534359360454692) (lf 6510321749) (lf 6510321749)) (node (lf 3383707) (lf 828753601236353050) (lf 3383707) (lf 3383707))) (node (node (lf 8117414155484147122316) (lf 900814490588217388) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 55531042054213) (lf 126450951569498) (lf 55531042054213) (lf 55531042054213)) (node (lf 107598678076773038304034852) (lf 1103509464806129726) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3350935) (lf 7969849213937586257956) (lf 3350935) (lf 3350935))) (node (node (lf 126455515504802) (lf 123151745466420) (lf 126455515504802) (lf 126455515504802)) (node (lf 58829979639883) (lf 138001058430984) (lf 58829979639883) (lf 58829979639883)) (node (lf 7315693613) (lf 7453250292487068925960) (lf 7315693613) (lf 7315693613)) (node (lf 3252619) (lf 999903583229689918) (lf 3252619) (lf 3252619)))))) (node (node (node (node (node (lf 155653) (lf 3473785) (lf 999906881764573252) (lf 155653)) (node (lf 2617548809) (lf 8456421428) (lf 2617548809) (lf 2617548809)) (node (lf 13624688778) (lf 1103496267042521096) (lf 13624688778) (lf 13624688778)) (node (lf 69826438324327) (lf 8560081958509419560968) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 95118293049477) (lf 954873077803057159) (lf 95118293049477) (lf 95118293049477)) (node (lf 11879702695) (lf 8412616123096857378880) (lf 11879702695) (lf 11879702695)) (node (lf 121510330785989) (lf 1130517865746268182) (lf 121510330785989) (lf 121510330785989)) (node (lf 136905775456473) (lf 7453277316283856453644) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 10537312389) (lf 102265050841116) (lf 10537312389) (lf 10537312389)) (node (lf 9224227824150620029082) (lf 116556688965716) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 761885) (lf 101166210785318) (lf 761885) (lf 761885)) (node (lf 3326217) (lf 855785094605422618) (lf 3326217) (lf 3326217))) (node (node (lf 4228128799) (lf 954857686116761644) (lf 4228128799) (lf 4228128799)) (node (lf 125907571876035) (lf 8456585306) (lf 125907571876035) (lf 125907571876035)) (node (lf 128108474179749) (lf 1103509465208782916) (lf 128108474179749) (lf 128108474179749)) (node (lf 3522881) (lf 7969930278730879074340) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1597587) (lf 3473791) (lf 8560226103384309628990) (lf 1597587)) (node (lf 102816082665643) (lf 15435874356) (lf 102816082665643) (lf 102816082665643)) (node (lf 6376005711) (lf 1103473177566429196) (lf 6376005711) (lf 6376005711)) (node (lf 974899) (lf 7674755336560062316552) (lf 974899) (lf 974899))) (node (node (lf 1695889) (lf 123154631229530) (lf 1695889) (lf 1695889)) (node (lf 106114751766673) (lf 105561572720704) (lf 106114751766673) (lf 106114751766673)) (node (lf 1777753) (lf 1130525562596212762) (lf 1777753) (lf 1777753)) (node (lf 2056379) (lf 765693303332274196) (lf 2056379) (lf 2056379))) (node (node (lf 12416360585) (lf 85769021210652) (lf 12416360585) (lf 12416360585)) (node (lf 4228341807) (lf 1026937271729553492) (lf 4228341807) (lf 4228341807)) (node (lf 15034212510) (lf 1130534359494672422) (lf 15034212510) (lf 15034212510)) (node (lf 3211543) (lf 855774093314916384) (lf 3211543) (lf 3211543))) (node (node (lf 10625612834976808796176) (lf 94566456442924) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 126457663258818) (lf 1117015861346893920) (lf 126457663258818) (lf 126457663258818)) (node (lf 135805324288167) (lf 1103503968992739416) (lf 135805324288167) (lf 135805324288167)) (node (lf 3391829) (lf 972878685722574886) (lf 3391829) (lf 3391829)))) (node (node (node (lf 11074084997) (lf 1035922481624170540) (lf 8781695125257353756746) (lf 11074084997)) (node (lf 11068532857727317475340) (lf 864793391492759610) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 6510223433) (lf 1130488178797658132) (lf 6510223433) (lf 6510223433)) (node (lf 2056419) (lf 828743704692031500) (lf 2056419) (lf 2056419))) (node (node (lf 5436088337) (lf 15301640203) (lf 5436088337) (lf 5436088337)) (node (lf 1387172460461703188) (lf 954873079279550536) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 136903762026697) (lf 138002668584992) (lf 136903762026697) (lf 136903762026697)) (node (lf 1941725) (lf 7453367392674450538516) (lf 1941725) (lf 1941725))) (node (node (lf 85232590957989897477251082) (lf 10469851164) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 175926222913568) (lf 1035951066443415638) (lf 175926222913568) (lf 175926222913568)) (node (lf 1013431976714764496) (lf 1130514568956166192) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3522857) (lf 936859778536783904) (lf 3522857) (lf 3522857))) (node (node (lf 12013854883) (lf 11543756844) (lf 12013854883) (lf 12013854883)) (node (lf 14027399365) (lf 134699302215688) (lf 14027399365) (lf 14027399365)) (node (lf 8121032777) (lf 7674476113383164837896) (lf 8121032777) (lf 8121032777)) (node (lf 3318163) (lf 8781695105466144456742) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13490069641) (lf 425995) (lf 13490069641) (lf 13490069641)) (node (lf 8707655931444491223180) (lf 102263037837370) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 5839151123) (lf 1103509461987557396) (lf 5839151123) (lf 5839151123)) (node (lf 8121147495) (lf 7453178237092054122508) (lf 8121147495) (lf 8121147495))) (node (node (lf 10403094675) (lf 8486276978811053899804) (lf 10403094675) (lf 10403094675)) (node (lf 16644571321) (lf 1008916276150272072) (lf 16644571321) (lf 16644571321)) (node (lf 50033349713947) (lf 138001058660388) (lf 50033349713947) (lf 50033349713947)) (node (lf 3195139) (lf 7969930271034297679894) (lf 3195139) (lf 3195139))) (node (node (lf 10478164980977407000588) (lf 837764095804915756) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 13624713411) (lf 1032278) (lf 13624713411) (lf 13624713411)) (node (lf 15504007363) (lf 138003206307928) (lf 15504007363) (lf 15504007363)) (node (lf 3522869) (lf 7674638258362913259556) (lf 3522869) (lf 3522869))) (node (node (lf 94569074278532) (lf 1117002666804314164) (lf 94569074278532) (lf 94569074278532)) (node (lf 128107668971721) (lf 1130488177992351752) (lf 128107668971721) (lf 128107668971721)) (node (lf 61030076604459) (lf 6493992579054663139336) (lf 61030076604459) (lf 61030076604459)) (node (lf 3457387) (lf 8560172052492199690288) (lf 3457387) (lf 3457387))))) (node (node (node (node (lf 286739) (lf 3219847) (lf 1044946176573243466) (lf 286739)) (node (lf 7046750217) (lf 737332) (lf 7046750217) (lf 7046750217)) (node (lf 7315529803) (lf 1130525561388253192) (lf 7315529803) (lf 7315529803)) (node (lf 13503516619794991923246) (lf 936849886690279432) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 774704907479523466) (lf 116554273030155) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 12819226795) (lf 8412670166292385923136) (lf 12819226795) (lf 12819226795)) (node (lf 119311307415701) (lf 1130531059885998102) (lf 119311307415701) (lf 119311307415701)) (node (lf 141303956054201) (lf 909828289194442764) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 954848892909928580) (lf 8486367050803601473564) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12953559227) (lf 14227816532) (lf 12953559227) (lf 12953559227)) (node (lf 1826911) (lf 1130507971215212582) (lf 1826911) (lf 1826911)) (node (lf 3260685) (lf 7969849208440028119066) (lf 3260685) (lf 3260685))) (node (node (lf 6375596059) (lf 94564040491052) (lf 6375596059) (lf 6375596059)) (node (lf 125907571875973) (lf 1026943867457142880) (lf 125907571875973) (lf 125907571875973)) (node (lf 9003056068993060733092) (lf 1130522267282505802) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3195211) (lf 8560289139485441769508) (lf 3195211) (lf 3195211)))) (node (node (node (lf 872488965) (lf 954848892238331932) (lf 7674755369545411149892) (lf 872488965)) (node (lf 837765199746654346) (lf 8456585268) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 7449862223) (lf 1103478675124649996) (lf 7449862223) (lf 7449862223)) (node (lf 811091) (lf 8560226073697495678984) (lf 811091) (lf 811091))) (node (node (lf 1433759) (lf 737291) (lf 1433759) (lf 1433759)) (node (lf 864788446912544912) (lf 125357211287616) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 53332287348809) (lf 137999715434528) (lf 53332287348809) (lf 53332287348809)) (node (lf 1711434936395595868) (lf 7674584206371291693076) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 101165137297544) (lf 10469720092) (lf 101165137297544) (lf 101165137297544)) (node (lf 106115691405487) (lf 1117009263874359380) (lf 106115691405487) (lf 106115691405487)) (node (lf 1843297) (lf 1130507971483648042) (lf 1843297) (lf 1843297)) (node (lf 3162395) (lf 999889283538255904) (lf 3162395) (lf 3162395))) (node (node (lf 10625756967207516225552) (lf 9150593961442522431532) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 1646665) (lf 1117018059967381604) (lf 1646665) (lf 1646665)) (node (lf 16577847527) (lf 1130534362850115672) (lf 16577847527) (lf 16577847527)) (node (lf 3539285) (lf 7674701309857208188966) (lf 3539285) (lf 3539285)))) (node (node (node (lf 13221601413) (lf 11543085067) (lf 13221601413) (lf 13221601413)) (node (lf 130304007577771) (lf 109963645616186) (lf 130304007577771) (lf 130304007577771)) (node (lf 123709085524113) (lf 1130494775867523092) (lf 123709085524113) (lf 123709085524113)) (node (lf 1859763) (lf 7674512144379207122956) (lf 1859763) (lf 1859763))) (node (node (lf 14026940557) (lf 868359) (lf 14026940557) (lf 14026940557)) (node (lf 4228276247) (lf 1008916274136924232) (lf 4228276247) (lf 4228276247)) (node (lf 15101272265) (lf 138003608223776) (lf 15101272265) (lf 15101272265)) (node (lf 69826975227999) (lf 8191291198819703324692) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 102815008776339) (lf 864785690750517292) (lf 102815008776339) (lf 102815008776339)) (node (lf 9445602264933595545776) (lf 123153758814294) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1153045214430691536) (lf 1130522265537675312) (lf 1153045214430691536) (lf 1153045214430691536)) (node (lf 3260715) (lf 999917870841004064) (lf 3260715) (lf 3260715))) (node (node (lf 8338730055520019054755) (lf 954868679756480564) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14564335817) (lf 137999850315814) (lf 14564335817) (lf 14564335817)) (node (lf 136904835899593) (lf 6125012661583527231496) (lf 136904835899593) (lf 136904835899593)) (node (lf 3514795) (lf 909828291207708714) (lf 3514795) (lf 3514795)))) (node (node (node (lf 221195) (lf 954865381221548043) (lf 221195) (lf 221195)) (node (lf 1433647) (lf 125356808634426) (lf 1433647) (lf 1433647)) (node (lf 116562394103954) (lf 137998775877654) (lf 116562394103954) (lf 116562394103954)) (node (lf 8523800663) (lf 765688905285763084) (lf 8523800663) (lf 8523800663))) (node (node (lf 12013723795) (lf 774704906270769180) (lf 12013723795) (lf 12013723795)) (node (lf 34638576050203) (lf 1035937873914544200) (lf 34638576050203) (lf 34638576050203)) (node (lf 104576584816600607743361050) (lf 1103496268921569316) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3260675) (lf 765696601867157530) (lf 3260675) (lf 3260675))) (node (node (lf 121506572230797) (lf 864785692495446060) (lf 121506572230797) (lf 121506572230797)) (node (lf 1728707) (lf 123152416637018) (lf 1728707) (lf 1728707)) (node (lf 55531981545509) (lf 138004682702958) (lf 55531981545509) (lf 55531981545509)) (node (lf 3473719) (lf 855785095276511268) (lf 3473719) (lf 3473719))) (node (node (lf 125355869642884) (lf 1026937269984591924) (lf 125355869642884) (lf 125355869642884)) (node (lf 8560262142083443753096) (lf 1103473177297993736) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 109412288167125515646877738) (lf 8560027915313891016712) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3309935) (lf 8560226095687728234544) (lf 3309935) (lf 3309935))))) (node (node (node (node (lf 1138821) (lf 3441021) (lf 1071971072872398928) (lf 1138821)) (node (lf 7046832137) (lf 123152416636980) (lf 7046832137) (lf 7046832137)) (node (lf 7315529741) (lf 1103463281961631756) (lf 7315529741) (lf 7315529741)) (node (lf 16040902830) (lf 1071957875511640072) (lf 16040902830) (lf 16040902830))) (node (node (lf 385041) (lf 116556688949259) (lf 385041) (lf 385041)) (node (lf 16040583343) (lf 1026926274868330560) (lf 16040583343) (lf 16040583343)) (node (lf 9002984002601856041108) (lf 1130494776270176282) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 9445854497302812229816) (lf 8781695091172493295628) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 10671546515) (lf 8265042150715703230492) (lf 10671546515) (lf 10671546515)) (node (lf 12953559197) (lf 8486511196778003169364) (lf 12953559197) (lf 12953559197)) (node (lf 69825498701911) (lf 1103496269055787046) (lf 69825498701911) (lf 69825498701911)) (node (lf 3244303) (lf 7674755346455666966554) (lf 3244303) (lf 3244303))) (node (node (lf 10671579287) (lf 11543429164) (lf 10671579287) (lf 10671579287)) (node (lf 1026930679425286276) (lf 1035951066711900256) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 61029942616103) (lf 1130534361910591562) (lf 61029942616103) (lf 61029942616103)) (node (lf 3490125) (lf 7010555472807673069606) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1409392645) (lf 10469212171) (lf 8560226106682844512324) (lf 1409392645)) (node (lf 26941055131685) (lf 7822284280641524072506) (lf 26941055131685) (lf 26941055131685)) (node (lf 16040730831) (lf 1130507969470382092) (lf 16040730831) (lf 16040730831)) (node (lf 2023669) (lf 8560289124092278980616) (lf 2023669) (lf 2023669))) (node (node (lf 1187857) (lf 123154631311456) (lf 1187857) (lf 1187857)) (node (lf 434227) (lf 12885770304) (lf 434227) (lf 434227)) (node (lf 66526963769429) (lf 138000520839200) (lf 66526963769429) (lf 66526963769429)) (node (lf 2056381) (lf 8560036929110215540756) (lf 2056381) (lf 2056381))) (node (node (lf 118759605043336) (lf 1008892085552283676) (lf 118759605043336) (lf 118759605043336)) (node (lf 105565935583390) (lf 123151745499222) (lf 105565935583390) (lf 105565935583390)) (node (lf 53332287299617) (lf 1130525563669954602) (lf 53332287299617) (lf 53332287299617)) (node (lf 3375389) (lf 972868784883023904) (lf 3375389) (lf 3375389))) (node (node (lf 2886000675) (lf 9150611975841031946284) (lf 2886000675) (lf 2886000675)) (node (lf 57730333745221) (lf 15435907174) (lf 57730333745221) (lf 57730333745221)) (node (lf 1908841) (lf 1130534363252768862) (lf 1908841) (lf 1908841)) (node (lf 3342681) (lf 7674755353052736733222) (lf 3342681) (lf 3342681)))) (node (node (node (lf 73735) (lf 94567329153068) (lf 73735) (lf 73735)) (node (lf 103915728511141) (lf 954865384040333370) (lf 103915728511141) (lf 103915728511141)) (node (lf 123159329751184) (lf 1130500273425743892) (lf 123159329751184) (lf 123159329751184)) (node (lf 958565) (lf 8781316788803793485836) (lf 958565) (lf 958565))) (node (node (lf 936845489248239752) (lf 16643981323) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 7986470935) (lf 1117002666804428872) (lf 7986470935) (lf 7986470935)) (node (lf 52233044189259) (lf 1103473179177041956) (lf 52233044189259) (lf 52233044189259)) (node (lf 14093884496544902529118) (lf 828747003898052630) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 837756402512576650) (lf 1008900880973856812) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 1153027620096901296) (lf 125352782102614) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 6778806339) (lf 1103512762401538096) (lf 6778806339) (lf 6778806339)) (node (lf 3522861) (lf 7231871364596804927524) (lf 3522861) (lf 3522861))) (node (node (lf 55528894275619) (lf 105560230330420) (lf 55528894275619) (lf 55528894275619)) (node (lf 14564270217) (lf 138002266234954) (lf 14564270217) (lf 14564270217)) (node (lf 136355080093896) (lf 7674539163777948139528) (lf 136355080093896) (lf 136355080093896)) (node (lf 3457381) (lf 855785096081817648) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1269899) (lf 102261695397895) (lf 1269899) (lf 1269899)) (node (lf 7449485359) (lf 12483117114) (lf 7449485359) (lf 7449485359)) (node (lf 51133264076869) (lf 1130496975025029142) (lf 51133264076869) (lf 51133264076869)) (node (lf 974935) (lf 8560027917512914272268) (lf 974935) (lf 974935))) (node (node (lf 29139004465171) (lf 1026906483658752028) (lf 29139004465171) (lf 29139004465171)) (node (lf 11585104751532957843482) (lf 13422805064) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 6241869909) (lf 1103503965503078436) (lf 6241869909) (lf 6241869909)) (node (lf 3449251) (lf 6125057707475405668378) (lf 3449251) (lf 3449251))) (node (node (lf 990878240020267148) (lf 864785694911365164) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 6778560579) (lf 125351439925338) (lf 6778560579) (lf 6778560579)) (node (lf 107598678076773038304280612) (lf 1103500668712976446) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3440955) (lf 1044936279626416164) (lf 3440955) (lf 3440955))) (node (node (lf 843815) (lf 1117009263874179124) (lf 843815) (lf 843815)) (node (lf 6107521091) (lf 1130500272620437512) (lf 6107521091) (lf 6107521091)) (node (lf 893035) (lf 7674593206973476683784) (lf 893035) (lf 893035)) (node (lf 3391859) (lf 909831590682116158) (lf 3391859) (lf 3391859))))) (node (node (node (node (lf 1204363) (lf 3359103) (lf 1071984267011932264) (lf 1204363)) (node (lf 90067113590792198824411146) (lf 125351439925300) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 12249124504285399777292) (lf 134699569905676) (lf 12249124504285399777292) (lf 12249124504285399777292)) (node (lf 131407076245678) (lf 7674728314962298044424) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 81605370723245044590002182) (lf 7114244107) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 4362477613) (lf 1008911876090445888) (lf 4362477613) (lf 4362477613)) (node (lf 65427317923927) (lf 1130507970409906202) (lf 65427317923927) (lf 65427317923927)) (node (lf 1040507) (lf 6125012668180596998164) (lf 1040507) (lf 1040507))) (node (node (lf 14563860629) (lf 116558702215196) (lf 14563860629) (lf 14563860629)) (node (lf 69823350956091) (lf 1008922873220038740) (lf 69823350956091) (lf 69823350956091)) (node (lf 105784551419033653416149022) (lf 1130525563401519142) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3195157) (lf 8560226083593100328986) (lf 3195157) (lf 3195157))) (node (node (lf 14966579351) (lf 1026915279752085548) (lf 14966579351) (lf 14966579351)) (node (lf 13893181635) (lf 1117015860944126048) (lf 13893181635) (lf 13893181635)) (node (lf 15638257891) (lf 1103503968455868496) (lf 15638257891) (lf 15638257891)) (node (lf 3293521) (lf 855785095410728998) (lf 3293521) (lf 3293521)))) (node (node (node (lf 4630683653) (lf 837764092583575563) (lf 8781695121958818873412) (lf 4630683653)) (node (lf 59926403964941) (lf 8412580091001303466042) (lf 59926403964941) (lf 59926403964941)) (node (lf 1827023) (lf 1130525561656688652) (lf 1827023) (lf 1827023)) (node (lf 2056439) (lf 6051198665889813790732) (lf 2056439) (lf 2056439))) (node (node (lf 2214731785) (lf 1117015860944044043) (lf 2214731785) (lf 2214731785)) (node (lf 12550824099) (lf 954873077937373256) (lf 12550824099) (lf 12550824099)) (node (lf 12691900407449987498056) (lf 134703328296992) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 2105533) (lf 8560081965106489327636) (lf 2105533) (lf 2105533))) (node (node (lf 50031738740763) (lf 125354795368476) (lf 50031738740763) (lf 50031738740763)) (node (lf 1581121) (lf 737366) (lf 1581121) (lf 1581121)) (node (lf 12986944727638820388896) (lf 134702523875376) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3244321) (lf 936853181466918944) (lf 3244321) (lf 3244321))) (node (node (lf 11476967587) (lf 11543593004) (lf 11476967587) (lf 11476967587)) (node (lf 48933703852041) (lf 1032298) (lf 48933703852041) (lf 48933703852041)) (node (lf 7047274569) (lf 6051162634893771505672) (lf 7047274569) (lf 7047274569)) (node (lf 3473755) (lf 8781587019075087368230) (lf 3473755) (lf 3473755)))) (node (node (node (lf 4899020805) (lf 5771788299) (lf 4899020805) (lf 4899020805)) (node (lf 103915460010125) (lf 12482953274) (lf 103915460010125) (lf 103915460010125)) (node (lf 5839167571) (lf 1130514567077117972) (lf 5839167571) (lf 5839167571)) (node (lf 2007269) (lf 6272586616372495335436) (lf 2007269) (lf 2007269))) (node (node (lf 5570207763) (lf 7822194192156302082076) (lf 5570207763) (lf 5570207763)) (node (lf 1396180759832051734) (lf 13422510152) (lf 1396180759832051734) (lf 1396180759832051734)) (node (lf 51133398212635) (lf 1103478676735262756) (lf 51133398212635) (lf 51133398212635)) (node (lf 17249018049) (lf 7674638250666331865110) (lf 17249018049) (lf 17249018049))) (node (node (lf 51129505521691) (lf 1116987273641361452) (lf 51129505521691) (lf 51129505521691)) (node (lf 6644342851) (lf 868438) (lf 6644342851) (lf 6644342851)) (node (lf 7181459491) (lf 138002266783818) (lf 7181459491) (lf 7181459491)) (node (lf 3391797) (lf 828759099465662500) (lf 3391797) (lf 3391797))) (node (node (lf 29140078338053) (lf 109956934729780) (lf 29140078338053) (lf 29140078338053)) (node (lf 114912455598217) (lf 1130480481410842632) (lf 114912455598217) (lf 114912455598217)) (node (lf 59930565173323) (lf 792708304429383688) (lf 59930565173323) (lf 59930565173323)) (node (lf 3408231) (lf 7674701315354766327856) (lf 3408231) (lf 3408231)))) (node (node (node (lf 24740957921293) (lf 105560230330375) (lf 24740957921293) (lf 24740957921293)) (node (lf 4228243495) (lf 12483280954) (lf 4228243495) (lf 4228243495)) (node (lf 102762974726248130400632852) (lf 1130507970141470742) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1693419988264583272) (lf 8781397853597086302220) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 10182981046450943836164) (lf 7084387479601361141788) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 105015911276699) (lf 1035944469373567060) (lf 105015911276699) (lf 105015911276699)) (node (lf 794717) (lf 1103475378334548006) (lf 794717) (lf 794717)) (node (lf 3178761) (lf 7674593216869081333786) (lf 3178761) (lf 3178761))) (node (node (lf 990895282651824268) (lf 109962706092076) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 6778691653) (lf 15435874394) (lf 6778691653) (lf 6778691653)) (node (lf 128108474425509) (lf 1130531062570352702) (lf 128108474425509) (lf 128108474425509)) (node (lf 3375425) (lf 8191210142822503530532) (lf 3375425) (lf 3375425))) (node (node (lf 15436406946) (lf 125351037157428) (lf 15436406946) (lf 15436406946)) (node (lf 58829979607107) (lf 1130507969201946632) (lf 58829979607107) (lf 58829979607107)) (node (lf 892973) (lf 7674611221371986198536) (lf 892973) (lf 892973)) (node (lf 3375481) (lf 1071961177267748926) (lf 3375481) (lf 3375481)))))) (node (node (node (node (node (lf 286725) (lf 3506553) (lf 1044942878038360132) (lf 286725)) (node (lf 7046750245) (lf 123151745499188) (lf 7046750245) (lf 7046750245)) (node (lf 113263322349706) (lf 936823497538797576) (lf 113263322349706) (lf 113263322349706)) (node (lf 69826438324303) (lf 855785093397463048) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 6346382602072256233604) (lf 109957203165195) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12819243183) (lf 109964048269376) (lf 12819243183) (lf 12819243183)) (node (lf 121510330785941) (lf 1130522263792844822) (lf 121510330785941) (lf 121510330785941)) (node (lf 136905775456441) (lf 8560081960708442816524) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 14295474325) (lf 837755301054070812) (lf 14295474325) (lf 14295474325)) (node (lf 9224227824150619963546) (lf 1008922871206723668) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 15101305045) (lf 134702523793446) (lf 15101305045) (lf 15101305045)) (node (lf 3178765) (lf 882806692369694746) (lf 3178765) (lf 3178765))) (node (node (lf 6375612447) (lf 116559775957036) (lf 6375612447) (lf 6375612447)) (node (lf 125908377182403) (lf 16643981402) (lf 125908377182403) (lf 125908377182403)) (node (lf 130307497435301) (lf 1130531062973005892) (lf 130307497435301) (lf 130307497435301)) (node (lf 3547567) (lf 8191291207615796346916) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1597603) (lf 3506559) (lf 8191327250706466537534) (lf 1597603)) (node (lf 102815948431523) (lf 126452293746740) (lf 102815948431523) (lf 102815948431523)) (node (lf 7449747535) (lf 1130494775330652172) (lf 7449747535) (lf 7449747535)) (node (lf 1007715) (lf 8560199052099731406856) (lf 1007715) (lf 1007715))) (node (node (lf 1302667) (lf 125351037190155) (lf 1302667) (lf 1302667)) (node (lf 864788446912544912) (lf 8412724209487914467392) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 53332287348821) (lf 1103509462390210586) (lf 53332287348821) (lf 53332287348821)) (node (lf 1007725) (lf 101165002129428) (lf 1007725) (lf 1007725))) (node (node (lf 14563844233) (lf 10469687324) (lf 14563844233) (lf 14563844233)) (node (lf 4228341791) (lf 126458065109076) (lf 4228341791) (lf 4228341791)) (node (lf 123160269275294) (lf 1103478677137915946) (lf 123160269275294) (lf 123160269275294)) (node (lf 3227927) (lf 882795691481792544) (lf 3227927) (lf 3227927))) (node (node (lf 10625756950164884652048) (lf 8412724198492798189612) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 15436677314) (lf 126459138850916) (lf 15436677314) (lf 15436677314)) (node (lf 15638257831) (lf 1130525566756962392) (lf 15638257831) (lf 15638257831)) (node (lf 3424597) (lf 999900283486847014) (lf 3424597) (lf 3424597)))) (node (node (node (lf 13221568645) (lf 94565113888775) (lf 8191327260602071187536) (lf 13221568645)) (node (lf 11068532859376786243596) (lf 900822186095870010) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 6510223377) (lf 137998641659924) (lf 6510223377) (lf 6510223377)) (node (lf 2056403) (lf 7010429357724455305228) (lf 2056403) (lf 2056403))) (node (node (lf 5436219409) (lf 15301959780) (lf 5436219409) (lf 5436219409)) (node (lf 11363716796102272647188) (lf 116561655005256) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 14564368585) (lf 134704670638112) (lf 14564368585) (lf 14564368585)) (node (lf 1941693) (lf 7674728321559367811092) (lf 1941693) (lf 1941693))) (node (node (lf 85232590957989897410068490) (lf 85770363551772) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 106115691389105) (lf 123152416637014) (lf 106115691389105) (lf 106115691389105)) (node (lf 1153045214564942040) (lf 1103496269726875696) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3162411) (lf 972888576092618784) (lf 3162411) (lf 3162411))) (node (node (lf 15235080355) (lf 864793387331960884) (lf 15235080355) (lf 15235080355)) (node (lf 14564270277) (lf 137998105485324) (lf 14564270277) (lf 14564270277)) (node (lf 136904835916005) (lf 7674512142180183867400) (lf 136904835916005) (lf 136904835916005)) (node (lf 3408225) (lf 7453277332776530870314) (lf 3408225) (lf 3408225)))) (node (node (node (lf 109960827576452) (lf 1138740) (lf 109960827576452) (lf 109960827576452)) (node (lf 8707709976289488486540) (lf 1008908578226700346) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 102157552558725185994768402) (lf 1130531059751780372) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 8121147479) (lf 8559982881516640485388) (lf 8121147479) (lf 8121147479))) (node (node (lf 12013707411) (lf 774704904928591900) (lf 12013707411) (lf 12013707411)) (node (lf 1531963) (lf 125357748158536) (lf 1531963) (lf 1531963)) (node (lf 104576584825608357357961290) (lf 1130507971080994852) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3219847) (lf 8191291199919214952470) (lf 3219847) (lf 3219847))) (node (node (lf 86322065875085) (lf 102266124582956) (lf 86322065875085) (lf 86322065875085)) (node (lf 14161584323) (lf 136347898544214) (lf 14161584323) (lf 14161584323)) (node (lf 15504007331) (lf 134705074077790) (lf 15504007331) (lf 15504007331)) (node (lf 3359031) (lf 8191147092427720228900) (lf 3359031) (lf 3359031))) (node (node (lf 125355869642914) (lf 116554004594740) (lf 125355869642914) (lf 125355869642914)) (node (lf 119311039013001) (lf 137997836353544) (lf 119311039013001) (lf 119311039013001)) (node (lf 58830516477995) (lf 828752500516749320) (lf 58830516477995) (lf 58830516477995)) (node (lf 3506539) (lf 7674755358550294872112) (lf 3506539) (lf 3506539))))) (node (node (node (node (lf 548883) (lf 3375485) (lf 972891881070067792) (lf 548883)) (node (lf 3288637449) (lf 136347495645236) (lf 3288637449) (lf 3288637449)) (node (lf 5436432397) (lf 1103509461182251016) (lf 5436432397) (lf 5436432397)) (node (lf 13503584176538181550126) (lf 972878683709308936) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 774704907278172292) (lf 116557561413716) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 16040452267) (lf 116561118134336) (lf 16040452267) (lf 16040452267)) (node (lf 121510330671253) (lf 1130534358420930582) (lf 121510330671253) (lf 121510330671253)) (node (lf 136904835801273) (lf 936849886958714892) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1237015) (lf 864776897476165660) (lf 1237015) (lf 1237015)) (node (lf 12685107373) (lf 1117009263874228308) (lf 12685107373) (lf 12685107373)) (node (lf 53332690034775) (lf 1103489671985922086) (lf 53332690034775) (lf 53332690034775)) (node (lf 3293453) (lf 8191210137324945391642) (lf 3293453) (lf 3293453))) (node (node (lf 4228112407) (lf 1008900880974135340) (lf 4228112407) (lf 4228112407)) (node (lf 125908377182341) (lf 125359358771296) (lf 125908377182341) (lf 125908377182341)) (node (lf 9003074083391570215076) (lf 1130525565817438282) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3342667) (lf 828755801064947750) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1409359877) (lf 85771235803164) (lf 8560199085085080240196) (lf 1409359877)) (node (lf 837764100167843978) (lf 16643981364) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 14027448523) (lf 1130500272888872972) (lf 14027448523) (lf 14027448523)) (node (lf 811059) (lf 8781587002582412951560) (lf 811059) (lf 811059))) (node (node (lf 1695903) (lf 1138778) (lf 1695903) (lf 1695903)) (node (lf 105564995960976) (lf 1026926276613275712) (lf 105564995960976) (lf 105564995960976)) (node (lf 66526963769431) (lf 137999849668640) (lf 66526963769431) (lf 66526963769431)) (node (lf 2105595) (lf 8560027921910960783380) (lf 2105595) (lf 2105595))) (node (node (lf 118757323341960) (lf 85770363420700) (lf 118757323341960) (lf 118757323341960)) (node (lf 106115691405471) (lf 116556689129556) (lf 106115691405471) (lf 106115691405471)) (node (lf 53332690018385) (lf 1130514568553513002) (lf 53332690018385) (lf 53332690018385)) (node (lf 3195163) (lf 792724797103849504) (lf 3195163) (lf 3195163))) (node (node (lf 10625756967207516209168) (lf 1008900882987483180) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 48933703852101) (lf 125352782151780) (lf 48933703852101) (lf 48933703852101)) (node (lf 16040911015) (lf 1103509466953613406) (lf 16040911015) (lf 16040911015)) (node (lf 3359063) (lf 7969849215037097885734) (lf 3359063) (lf 3359063)))) (node (node (node (lf 11074183301) (lf 11543863340) (lf 11074183301) (lf 11074183301)) (node (lf 95119232770189) (lf 954865382698156090) (lf 95119232770189) (lf 95119232770189)) (node (lf 123159329751240) (lf 1103475377126588436) (lf 123159329751240) (lf 123159329751240)) (node (lf 1728691) (lf 7969660049559096819724) (lf 1728691) (lf 1728691))) (node (node (lf 11879456905) (lf 868363) (lf 11879456905) (lf 11879456905)) (node (lf 3422871575) (lf 1026930672914841672) (lf 3422871575) (lf 3422871575)) (node (lf 16711950553) (lf 134705744511008) (lf 16711950553) (lf 16711950553)) (node (lf 69826975227967) (lf 8560226080294565445652) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 711654513434574986) (lf 954857684640104492) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 1153027620231151800) (lf 125351439925334) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1859683) (lf 1130525564072607792) (lf 1859683) (lf 1859683)) (node (lf 3309867) (lf 6494001601647080685604) (lf 3309867) (lf 3309867))) (node (node (lf 1351717) (lf 105558888153140) (lf 1351717) (lf 1351717)) (node (lf 15638077641) (lf 138000118751274) (lf 15638077641) (lf 15638077641)) (node (lf 136355080093924) (lf 6493947543058389352456) (lf 136355080093924) (lf 136355080093924)) (node (lf 3375461) (lf 936849888971980842) (lf 3375461) (lf 3375461)))) (node (node (node (lf 352267) (lf 102260353220619) (lf 352267) (lf 352267)) (node (lf 3288719403) (lf 1026922978078392378) (lf 3288719403) (lf 3288719403)) (node (lf 1744981) (lf 1103472078725873686) (lf 1744981) (lf 1744981)) (node (lf 1040503) (lf 855760899175350284) (lf 1040503) (lf 1040503))) (node (node (lf 14161207443) (lf 954848888547082268) (lf 14161207443) (lf 14161207443)) (node (lf 32439015923739) (lf 13422641224) (lf 32439015923739) (lf 32439015923739)) (node (lf 104576584825607806998102042) (lf 1130517866685792292) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3293443) (lf 855768595756744730) (lf 3293443) (lf 3293443))) (node (node (lf 103914386137229) (lf 8412580083304722071596) (lf 103914386137229) (lf 103914386137229)) (node (lf 1859779) (lf 15033172058) (lf 1859779) (lf 1859779)) (node (lf 59930430971941) (lf 1130511271360757822) (lf 59930430971941) (lf 59930430971941)) (node (lf 3522871) (lf 936849888569327652) (lf 3522871) (lf 3522871))) (node (node (lf 1368103) (lf 1035944469373550644) (lf 1368103) (lf 1368103)) (node (lf 1663051) (lf 1130494775062216712) (lf 1663051) (lf 1663051)) (node (lf 109412288176132714901618730) (lf 6494001586253917896712) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (node (lf 3342703) (lf 8781587024572645507120) (lf 3342703) (lf 3342703))))) (node (node (node (node (lf 1204357) (lf 3473789) (lf 999917876880851032) (lf 1204357)) (node (lf 1333122667527847972) (lf 15033172020) (lf 1333122667527847972) (lf 1333122667527847972)) (node (lf 6241689613) (lf 1130484879725854732) (lf 6241689613) (lf 6241689613)) (node (lf 131407076245678) (lf 7674701293364533772296) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 253963) (lf 6040502283) (lf 253963) (lf 253963)) (node (lf 8781505959783715651750) (lf 105560230510656) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 9003002017000365523092) (lf 1130496975293464602) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 9187586568371679461560) (lf 5682272796012252938260) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 10604437650) (lf 109961632350236) (lf 10604437650) (lf 10604437650)) (node (lf 12684992669) (lf 1008922871877861460) (lf 12684992669) (lf 12684992669)) (node (lf 69825498701855) (lf 1130517866820010022) (lf 69825498701855) (lf 69825498701855)) (node (lf 3260687) (lf 7969903251635556663322) (lf 3260687) (lf 3260687))) (node (node (lf 12819095707) (lf 1116987273641639980) (lf 12819095707) (lf 12819095707)) (node (lf 8412670170696942895236) (lf 126458870415456) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 13208400242012188368994) (lf 972891876573773904) (lf 13208400242012188368994) (lf 13208400242012188368994)) (node (lf 3178833) (lf 7674638259462424887334) (lf 3178833) (lf 3178833)))) (node (node (node (lf 2483134469) (lf 10470121500) (lf 8191327254005001420868) (lf 2483134469)) (node (lf 26941055131661) (lf 864793388808405050) (lf 26941055131661) (lf 26941055131661)) (node (lf 1695947) (lf 1130514566540247052) (lf 1695947) (lf 1695947)) (node (lf 2056437) (lf 5534689831825006821388) (lf 2056437) (lf 2056437))) (node (node (lf 1140957193) (lf 15033171979) (lf 1140957193) (lf 1140957193)) (node (lf 3959857203) (lf 105561572851776) (lf 3959857203) (lf 3959857203)) (node (lf 66526426865737) (lf 16443179040) (lf 66526426865737) (lf 66526426865737)) (node (lf 2105589) (lf 7453250299084138692628) (lf 2105589) (lf 2105589))) (node (node (lf 1269787) (lf 123155772080156) (lf 1269787) (lf 1269787)) (node (lf 864796144299262110) (lf 125351037190230) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 12986944728738600517712) (lf 1103509463463952426) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3522845) (lf 909820588183601184) (lf 3522845) (lf 3522845))) (node (node (lf 3422904355) (lf 1026915281496997932) (lf 3422904355) (lf 3422904355)) (node (lf 48933166948361) (lf 136354877866086) (lf 48933166948361) (lf 48933166948361)) (node (lf 66527500755045) (lf 1103512766159634536) (lf 66527500755045) (lf 66527500755045)) (node (lf 3359067) (lf 7969930279830390702118) (lf 3359067) (lf 3359067)))) (node (node (node (lf 188423) (lf 109955995041803) (lf 188423) (lf 188423)) (node (lf 97318390243469) (lf 102260621885498) (lf 97318390243469) (lf 97318390243469)) (node (lf 1008921229322158224) (lf 134702523645972) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 958549) (lf 5682272791614206427148) (lf 958549) (lf 958549))) (node (node (lf 1204243) (lf 16644137080) (lf 1204243) (lf 1204243)) (node (lf 7986274327) (lf 109959619199048) (lf 7986274327) (lf 7986274327)) (node (lf 52233044189211) (lf 1130494776941264932) (lf 52233044189211) (lf 52233044189211)) (node (lf 14093884496544902529086) (lf 828753600967917590) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1286173) (lf 1026915279751774252) (lf 1286173) (lf 1286173)) (node (lf 1597507) (lf 126450951569494) (lf 1597507) (lf 1597507)) (node (lf 6778806307) (lf 1130534360165761072) (lf 6778806307) (lf 6778806307)) (node (lf 3178801) (lf 7674593222366639472676) (lf 3178801) (lf 3178801))) (node (node (lf 3557138469) (lf 12885426228) (lf 3557138469) (lf 3557138469)) (node (lf 15638012041) (lf 138003608412254) (lf 15638012041) (lf 15638012041)) (node (lf 136355080077512) (lf 8559982879317617229832) (lf 136355080077512) (lf 136355080077512)) (node (lf 3506533) (lf 936849889374634032) (lf 3506533) (lf 3506533)))) (node (node (node (lf 1400971) (lf 102263910383674) (lf 1400971) (lf 1400971)) (node (lf 3154468903) (lf 1116994970223198266) (lf 3154468903) (lf 3154468903)) (node (lf 51133264076821) (lf 1103478675795738646) (lf 51133264076821) (lf 51133264076821)) (node (lf 16712130791) (lf 828753600296828940) (lf 16712130791) (lf 16712130791))) (node (node (lf 46732801122323) (lf 1035913683047710748) (lf 46732801122323) (lf 46732801122323)) (node (lf 11585104749883086422042) (lf 116554273046612) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 761947) (lf 1130525563267301412) (lf 761947) (lf 761947)) (node (lf 3514795) (lf 6272631660065350516762) (lf 3514795) (lf 3514795))) (node (node (lf 990895282651873428) (lf 900814489246040108) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 5704851525) (lf 15301640282) (lf 5704851525) (lf 5704851525)) (node (lf 107598678058756990325784612) (lf 1130522266477199422) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3522875) (lf 1071957877390688292) (lf 3522875) (lf 3522875))) (node (node (lf 127005338427555) (lf 116556688949300) (lf 127005338427555) (lf 127005338427555)) (node (lf 7181262915) (lf 134702523547656) (lf 7181262915) (lf 7181262915)) (node (lf 7315742765) (lf 8560036922513145774088) (lf 7315742765) (lf 7315742765)) (node (lf 3424627) (lf 936853188446388286) (lf 3424627) (lf 3424627))))) (node (node (node (node (lf 1335435) (lf 3383707) (lf 7674728344649111994430) (lf 1335435)) (node (lf 90068884478223274941366282) (lf 15301640244) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 12249124504285802430476) (lf 137998104789004) (lf 12249124504285802430476) (lf 12249124504285802430476)) (node (lf 1007735) (lf 7969876220142187741192) (lf 1007735) (lf 1007735))) (node (node (lf 1187979) (lf 9329000534) (lf 1187979) (lf 1187979)) (node (lf 4362477585) (lf 1026926274868363328) (lf 4362477585) (lf 4362477585)) (node (lf 52232775720983) (lf 1130511268944838682) (lf 52232775720983) (lf 52232775720983)) (node (lf 1007723) (lf 6272586620770541846548) (lf 1007723) (lf 1007723))) (node (node (lf 12416376969) (lf 9150539909450900865052) (lf 12416376969) (lf 12416376969)) (node (lf 4362592303) (lf 1026937270387376212) (lf 4362592303) (lf 4362592303)) (node (lf 105785658228184424664121374) (lf 1103509463195516966) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3227925) (lf 747687700647411744) (lf 3227925) (lf 3227925))) (node (node (lf 14966841503) (lf 94565114265644) (lf 14966841503) (lf 14966841503)) (node (lf 15503794371) (lf 123153758896224) (lf 15503794371) (lf 15503794371)) (node (lf 16040927463) (lf 1130525566220091472) (lf 16040927463) (lf 16040927463)) (node (lf 3342673) (lf 882806693175001126) (lf 3342673) (lf 3342673)))) (node (node (node (lf 4630814725) (lf 864785690750451723) (lf 8191291228506517274698) (lf 4630814725)) (node (lf 26941055082509) (lf 8486367067296275890234) (lf 26941055082509) (lf 26941055082509)) (node (lf 1958095) (lf 1103509461450686476) (lf 1958095) (lf 1958095)) (node (lf 2023651) (lf 6124985642184786214924) (lf 2023651) (lf 2023651))) (node (node (lf 3288473609) (lf 123153758814219) (lf 3288473609) (lf 3288473609)) (node (lf 12550824083) (lf 8265096218100487585864) (lf 12550824083) (lf 12550824083)) (node (lf 123709622493385) (lf 138001863180320) (lf 123709622493385) (lf 123709622493385)) (node (lf 2007277) (lf 936849887495585812) (lf 2007277) (lf 2007277))) (node (node (lf 50031738707987) (lf 1026906485403975708) (lf 50031738707987) (lf 50031738707987)) (node (lf 35738356162593) (lf 136347495645270) (lf 35738356162593) (lf 35738356162593)) (node (lf 123710025212113) (lf 138001058758704) (lf 123710025212113) (lf 123710025212113)) (node (lf 3277089) (lf 972881979022753824) (lf 3277089) (lf 3277089))) (node (node (lf 12013838499) (lf 1116987273641803820) (lf 12013838499) (lf 12013838499)) (node (lf 57729796874249) (lf 136347898544234) (lf 57729796874249) (lf 57729796874249)) (node (lf 66527500738633) (lf 6272523563778688778248) (lf 66527500738633) (lf 66527500738633)) (node (lf 3490139) (lf 8191327237512327004198) (lf 3490139) (lf 3490139)))) (node (node (node (lf 4899086345) (lf 9328869428) (lf 4899086345) (lf 4899086345)) (node (lf 130303739076749) (lf 1008908577555562554) (lf 130303739076749) (lf 130303739076749)) (node (lf 6107603027) (lf 1130517865612050452) (lf 6107603027) (lf 6107603027)) (node (lf 2007253) (lf 6493947545257412608012) (lf 2007253) (lf 2007253))) (node (node (lf 1812127763) (lf 774704903854850076) (lf 1812127763) (lf 1812127763)) (node (lf 1396180759026647062) (lf 1008916274808094792) (lf 1396180759026647062) (lf 1396180759026647062)) (node (lf 52232909905995) (lf 1130500274499485732) (lf 52232909905995) (lf 52232909905995)) (node (lf 17248821441) (lf 936849887629803542) (lf 17248821441) (lf 17248821441))) (node (node (lf 15944730714125) (lf 94566456131628) (lf 15944730714125) (lf 15944730714125)) (node (lf 5570650179) (lf 136347495776342) (lf 5570650179) (lf 5570650179)) (node (lf 15504023779) (lf 134704134553680) (lf 15504023779) (lf 15504023779)) (node (lf 3424565) (lf 7010555471708161441828) (lf 3424565) (lf 3424565))) (node (node (lf 55528894341157) (lf 1008916274136809524) (lf 55528894341157) (lf 55528894341157)) (node (lf 128107668906181) (lf 1103463281693196296) (lf 128107668906181) (lf 128107668906181)) (node (lf 59930564976683) (lf 936823494652723208) (lf 59930564976683) (lf 59930564976683)) (node (lf 3424615) (lf 7969849220534656024624) (lf 3424615) (lf 3424615)))) (node (node (node (lf 3020136461) (lf 12885426187) (lf 3020136461) (lf 3020136461)) (node (lf 7449468967) (lf 7822320312737077985344) (lf 7449468967) (lf 7449468967)) (node (lf 102762974726246480931749908) (lf 1103489670912180246) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1693419988264583256) (lf 828755799320117260) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 10537312403) (lf 837755298638151708) (lf 10537312403) (lf 10537312403)) (node (lf 105015911211163) (lf 116555346788436) (lf 105015911211163) (lf 105015911211163)) (node (lf 6510321693) (lf 1130496976098770982) (lf 6510321693) (lf 6510321693)) (node (lf 3211529) (lf 8560036932408750424090) (lf 3211529) (lf 3211529))) (node (node (lf 1302559) (lf 900814491930394668) (lf 1302559) (lf 1302559)) (node (lf 55531042021381) (lf 126452293746778) (lf 55531042021381) (lf 55531042021381)) (node (lf 125909316706469) (lf 1130534361105285182) (lf 125909316706469) (lf 125909316706469)) (node (lf 3408193) (lf 8560145024297365651492) (lf 3408193) (lf 3408193))) (node (node (lf 15436464295) (lf 7114244148) (lf 15436464295) (lf 15436464295)) (node (lf 99740291233317385788735498) (lf 1103489669972656136) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 15906676909) (lf 828759097586614280) (lf 15906676909) (lf 15906676909)) (node (lf 3408249) (lf 909834889216999492) (lf 3408249) (lf 3408249)))))) (node (node (node (node (node (lf 548869) (lf 3539321) (lf 936859785516154954) (lf 548869)) (node (lf 3288653833) (lf 125351037190196) (lf 3288653833) (lf 3288653833)) (node (lf 5436432453) (lf 1130517864806744072) (lf 5436432453) (lf 5436432453)) (node (lf 69826438291535) (lf 882806691161735176) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 702640716170477700) (lf 13422911560) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 16040468655) (lf 954868679890862144) (lf 16040468655) (lf 16040468655)) (node (lf 117112149942421) (lf 1130525562327777302) (lf 117112149942421) (lf 117112149942421)) (node (lf 141303956185305) (lf 855785093665898508) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 14295408773) (lf 864776896402423836) (lf 14295408773) (lf 14295408773)) (node (lf 9224218816401005428890) (lf 1026937269984641108) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 15101304989) (lf 101166210834470) (lf 15101304989) (lf 15101304989)) (node (lf 3195149) (lf 936849887898239002) (lf 3195149) (lf 3195149))) (node (node (lf 2080595991) (lf 9150539918246993887276) (lf 2080595991) (lf 2080595991)) (node (lf 125908377215173) (lf 1032282) (lf 125908377215173) (lf 125908377215173)) (node (lf 9003074085041039229124) (lf 1130534361507938372) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3227973) (lf 8560226089090658467876) (lf 3227973) (lf 3227973)))) (node (node (node (lf 873787397950750852) (lf 3539327) (lf 8560262132181328658494) (lf 873787397950750852)) (node (lf 6862972516324592599178) (lf 868404) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 6375989323) (lf 1103475376589717516) (lf 6375989323) (lf 6375989323)) (node (lf 1007699) (lf 7969930263337716285448) (lf 1007699) (lf 1007699))) (node (node (lf 1433739) (lf 7114276875) (lf 1433739) (lf 1433739)) (node (lf 105564995961004) (lf 123158187999296) (lf 105564995961004) (lf 105564995961004)) (node (lf 48934106603593) (lf 1130534358689366042) (lf 48934106603593) (lf 48934106603593)) (node (lf 1007709) (lf 855765297221861396) (lf 1007709) (lf 1007709))) (node (node (lf 14564139157) (lf 1008892084881145884) (lf 14564139157) (lf 14564139157)) (node (lf 8523341883) (lf 1035944470984310868) (lf 8523341883) (lf 8523341883)) (node (lf 123160269275294) (lf 1130500274902138922) (lf 123160269275294) (lf 123160269275294)) (node (lf 3277079) (lf 909817289648668704) (lf 3277079) (lf 3277079))) (node (node (lf 10625756967207516225564) (lf 1008900881645305900) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 15436726472) (lf 1035953267077333092) (lf 15436726472) (lf 15436726472)) (node (lf 16040911075) (lf 1103509466550960216) (lf 16040911075) (lf 16040911075)) (node (lf 3473749) (lf 1044936279760633894) (lf 3473749) (lf 3473749)))) (node (node (node (lf 10000375941) (lf 94565113888779) (lf 8560262142076933308496) (lf 10000375941)) (node (lf 97318390292645) (lf 8486403096093294919738) (lf 97318390292645) (lf 97318390292645)) (node (lf 12396644407632502259728) (lf 1103472078591655956) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 2056371) (lf 7231790286609372577804) (lf 2056371) (lf 2056371))) (node (node (lf 9731940489) (lf 15435874315) (lf 9731940489) (lf 9731940489)) (node (lf 1387172460461588500) (lf 9150539933640156676168) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 16711885013) (lf 138003205521440) (lf 16711885013) (lf 16711885013)) (node (lf 1810621) (lf 7674755343157132083220) (lf 1810621) (lf 1810621))) (node (node (lf 102815008792731) (lf 136349911810076) (lf 102815008792731) (lf 102815008792731)) (node (lf 141300197695665) (lf 15033172054) (lf 141300197695665) (lf 141300197695665)) (node (lf 1153045214564942032) (lf 1130517867491098672) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3195179) (lf 999910174259494944) (lf 3195179) (lf 3195179))) (node (node (lf 12013887651) (lf 102261695397940) (lf 12013887651) (lf 12013887651)) (node (lf 15638012101) (lf 137998776573974) (lf 15638012101) (lf 15638012101)) (node (lf 128108608659657) (lf 7674521149379438624776) (lf 128108608659657) (lf 128108608659657)) (node (lf 3440993) (lf 8560081977201117233194) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1138699) (lf 8456142859) (lf 1138699) (lf 1138699)) (node (lf 8707709974640019669132) (lf 123157785346106) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14295916739) (lf 1130534358286712852) (lf 14295916739) (lf 14295916739)) (node (lf 991351) (lf 8781343810401557757964) (lf 991351) (lf 991351))) (node (node (lf 14161191059) (lf 94568469331996) (lf 14161191059) (lf 14161191059)) (node (lf 34638576115755) (lf 9150611991234194735176) (lf 34638576115755) (lf 34638576115755)) (node (lf 104576584825608357357961242) (lf 1103492970386636836) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3227907) (lf 738675003700281370) (lf 3227907) (lf 3227907))) (node (node (lf 103914386186389) (lf 7822284272944942678060) (lf 103914386186389) (lf 103914386186389)) (node (lf 15235326147) (lf 1026943867054456922) (lf 15235326147) (lf 15235326147)) (node (lf 1035953273856082082) (lf 138003608961118) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3408183) (lf 8560081973902582349860) (lf 3408183) (lf 3408183))) (node (node (lf 1026915284114751620) (lf 116554273030196) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 128107132035209) (lf 1103472077786349576) (lf 128107132035209) (lf 128107132035209)) (node (lf 109412288176133265261609034) (lf 7010501413119470108680) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3539307) (lf 7969930285327948841008) (lf 3539307) (lf 3539307))))) (node (node (node (node (lf 548899) (lf 3391869) (lf 999913478834339920) (lf 548899)) (node (lf 7046832165) (lf 8456454196) (lf 7046832165) (lf 7046832165)) (node (lf 5033730061) (lf 1130531058946473992) (lf 5033730061) (lf 5033730061)) (node (lf 110621361574202983892762670) (lf 999900281473581064) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 139275) (lf 14227767307) (lf 139275) (lf 139275)) (node (lf 12819226791) (lf 954868682575216704) (lf 12819226791) (lf 12819226791)) (node (lf 9003002018649834406084) (lf 137999044313114) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 9445854497302812360920) (lf 1044936278015803404) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 5838725143) (lf 105563585773596) (lf 5838725143) (lf 5838725143)) (node (lf 12685107357) (lf 116556688998484) (lf 12685107357) (lf 12685107357)) (node (lf 69825498701915) (lf 1130511269750145062) (lf 69825498701915) (lf 69825498701915)) (node (lf 3162383) (lf 7674728324857902694426) (lf 3162383) (lf 3162383))) (node (node (lf 6375596055) (lf 1026915279752052780) (lf 6375596055) (lf 6375596055)) (node (lf 1026937276696404162) (lf 9150612004428334268512) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 9003074085041038983332) (lf 1103509465611436106) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3391821) (lf 7674611237864660615206) (lf 3391821) (lf 3391821)))) (node (node (node (lf 2483101701) (lf 85771235835932) (lf 7969930296323065118788) (lf 2483101701)) (node (lf 837765199679471754) (lf 1032244) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1712335) (lf 134702523580428) (lf 1712335) (lf 1712335)) (node (lf 679987) (lf 8191327221019652587528) (lf 679987) (lf 679987))) (node (node (lf 1695919) (lf 8456454155) (lf 1695919) (lf 1695919)) (node (lf 105564995944592) (lf 126456722931776) (lf 105564995944592) (lf 105564995944592)) (node (lf 66526426882121) (lf 138000118136864) (lf 66526426882121) (lf 66526426882121)) (node (lf 2056429) (lf 828753600833699860) (lf 2056429) (lf 2056429))) (node (node (lf 118759605059732) (lf 8412724189696705167388) (lf 118759605059732) (lf 118759605059732)) (node (lf 864796144299262110) (lf 136353669906516) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 53332690018337) (lf 1130517867088445482) (lf 53332690018337) (lf 53332690018337)) (node (lf 3244315) (lf 101166210138144) (lf 3244315) (lf 3244315))) (node (node (lf 1335331) (lf 1026915280154820652) (lf 1335331) (lf 1335331)) (node (lf 57729796874309) (lf 136354743648356) (lf 57729796874309) (lf 57729796874309)) (node (lf 16577781927) (lf 1130531064717836382) (lf 16577781927) (lf 16577781927)) (node (lf 3424599) (lf 8560145025396877279270) (lf 3424599) (lf 3424599)))) (node (node (node (lf 13221666949) (lf 1116987274916986924) (lf 13221666949) (lf 13221666949)) (node (lf 130303739125925) (lf 116560715481146) (lf 130303739125925) (lf 130303739125925)) (node (lf 1008921229322158224) (lf 1130496974890811412) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 9224480056518695862450) (lf 8191020978444014092300) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 14026940553) (lf 1138794) (lf 14026940553) (lf 14026940553)) (node (lf 4228177943) (lf 109958277021768) (lf 4228177943) (lf 4228177943)) (node (lf 16711885001) (lf 138004279394336) (lf 16711885001) (lf 16711885001)) (node (lf 69826975096895) (lf 8781587009179482718228) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 837756402579759242) (lf 94563771777068) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 1153027620231151792) (lf 15301640278) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 6913040483) (lf 1103509463866605616) (lf 6913040483) (lf 6913040483)) (node (lf 3391789) (lf 828753601907441700) (lf 3391789) (lf 3391789))) (node (node (lf 3557072931) (lf 1026926274868150324) (lf 3557072931) (lf 3557072931)) (node (lf 14027399305) (lf 138000521404464) (lf 14027399305) (lf 14027399305)) (node (lf 128108541542600) (lf 828747002958528520) (lf 128108541542600) (lf 128108541542600)) (node (lf 3391845) (lf 7453367404769078444074) (lf 3391845) (lf 3391845)))) (node (node (node (lf 614411) (lf 102263910252602) (lf 614411) (lf 614411)) (node (lf 3288719399) (lf 1035930175990972474) (lf 3288719399) (lf 3288719399)) (node (lf 51132995625029) (lf 1130493676490096662) (lf 51132995625029) (lf 51132995625029)) (node (lf 7986798679) (lf 909804095509102604) (lf 7986798679) (lf 7986798679))) (node (node (lf 14161240211) (lf 85767678754844) (lf 14161240211) (lf 14161240211)) (node (lf 11585104751532957909034) (lf 109959619362888) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1810525) (lf 1103500666968145956) (lf 1810525) (lf 1810525)) (node (lf 3318163) (lf 909811792090497050) (lf 3318163) (lf 3318163))) (node (node (lf 121506572181645) (lf 864785693569187884) (lf 121506572181645) (lf 121506572181645)) (node (lf 14161633475) (lf 1117015860944044122) (lf 14161633475) (lf 14161633475)) (node (lf 57731139018789) (lf 1130514569895690302) (lf 57731139018789) (lf 57731139018789)) (node (lf 3359035) (lf 972878685588357156) (lf 3359035) (lf 3359035))) (node (node (lf 319523) (lf 116555346772020) (lf 319523) (lf 319523)) (node (lf 6107553867) (lf 1130496974085505032) (lf 6107553867) (lf 6107553867)) (node (lf 1941613) (lf 828753600028393480) (lf 1941613) (lf 1941613)) (node (lf 3482023) (lf 8191327243009885143088) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1335429) (lf 3506557) (lf 1071975470918910040) (lf 1335429)) (node (lf 1400875) (lf 1117015860944044084) (lf 1400875) (lf 1400875)) (node (lf 12249124504285802479684) (lf 1130485979237498892) (lf 12249124504285802479684) (lf 12249124504285802479684)) (node (lf 16040706222) (lf 8560145008904202862600) (lf 16040706222) (lf 16040706222))) (node (node (lf 647199) (lf 9328869462) (lf 647199) (lf 647199)) (node (lf 1450033) (lf 12885606464) (lf 1450033) (lf 1450033)) (node (lf 9003002018649834291348) (lf 1130500273828397082) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 9445854496202495295672) (lf 7674521155976508391444) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 10134659209) (lf 8265096193911231774748) (lf 10134659209) (lf 10134659209)) (node (lf 1564735) (lf 123159530176596) (lf 1564735) (lf 1564735)) (node (lf 69825364451415) (lf 1103500667102363686) (lf 69825364451415) (lf 69825364451415)) (node (lf 3293455) (lf 7969930273233320935450) (lf 3293455) (lf 3293455))) (node (node (lf 14966579355) (lf 94566456410156) (lf 14966579355) (lf 14966579355)) (node (lf 1026937276495052932) (lf 1035951068054077536) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 108203214782563847118798886) (lf 1103500669920936016) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3244369) (lf 7969786164642314584102) (lf 3244369) (lf 3244369)))) (node (node (node (lf 4630618117) (lf 85770362912779) (lf 8560262135479863541828) (lf 4630618117)) (node (lf 24741897609229) (lf 864793389076840506) (lf 24741897609229) (lf 24741897609229)) (node (lf 14966972619) (lf 1130517865075179532) (lf 14966972619) (lf 14966972619)) (node (lf 2007267) (lf 5682263784414951669772) (lf 2007267) (lf 2007267))) (node (node (lf 2214731789) (lf 15033524320) (lf 2214731789) (lf 2214731789)) (node (lf 3557187603) (lf 136352327729216) (lf 3557187603) (lf 3557187603)) (node (lf 66526963769417) (lf 16845832224) (lf 66526963769417) (lf 66526963769417)) (node (lf 2105581) (lf 7674611227969055965204) (lf 2105581) (lf 2105581))) (node (node (lf 50029725442067) (lf 8486529180390187106332) (lf 50029725442067) (lf 50029725442067)) (node (lf 105565935485086) (lf 126450683035734) (lf 105565935485086) (lf 105565935485086)) (node (lf 12986944728738600517664) (lf 1130531061228175402) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3178785) (lf 936845484885409824) (lf 3178785) (lf 3178785))) (node (node (lf 6644129827) (lf 126455380754476) (lf 6644129827) (lf 6644129827)) (node (lf 57729259970569) (lf 15436071014) (lf 57729259970569) (lf 57729259970569)) (node (lf 7047274597) (lf 1130534363923857512) (lf 7047274597) (lf 7047274597)) (node (lf 3391835) (lf 8191291208715307974694) (lf 3391835) (lf 3391835)))) (node (node (node (lf 319495) (lf 116553870114827) (lf 319495) (lf 319495)) (node (lf 130304007577765) (lf 1008908577555529786) (lf 130304007577765) (lf 130304007577765)) (node (lf 123159329702032) (lf 138001058529300) (lf 123159329702032) (lf 123159329702032)) (node (lf 958517) (lf 6051225687487578062860) (lf 958517) (lf 958517))) (node (node (lf 1543675923) (lf 1032203) (lf 1543675923) (lf 1543675923)) (node (lf 1396149972701069334) (lf 1008916274136957000) (lf 1396149972701069334) (lf 1396149972701069334)) (node (lf 51133398278219) (lf 1130496975964553252) (lf 51133398278219) (lf 51133398278219)) (node (lf 14093884496544902398014) (lf 7674593214670058078230) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 18143888236565) (lf 94565113954348) (lf 18143888236565) (lf 18143888236565)) (node (lf 5033730115) (lf 15435874390) (lf 5033730115) (lf 5033730115)) (node (lf 7181492323) (lf 138001461477438) (lf 7181492323) (lf 7181492323)) (node (lf 3309873) (lf 8560036937906308562980) (lf 3309873) (lf 3309873))) (node (node (lf 6778363941) (lf 105561572507700) (lf 6778363941) (lf 6778363941)) (node (lf 119311039013061) (lf 138004682154094) (lf 119311039013061) (lf 119311039013061)) (node (lf 61030211084363) (lf 738665108095631368) (lf 61030211084363) (lf 61030211084363)) (node (lf 3539301) (lf 1044936280431722544) (lf 3539301) (lf 3539301)))) (node (node (node (lf 1663115) (lf 12482723851) (lf 1663115) (lf 1663115)) (node (lf 4228243499) (lf 102263037968442) (lf 4228243499) (lf 4228243499)) (node (lf 48933972254741) (lf 1130500273559961622) (lf 48933972254741) (lf 48933972254741)) (node (lf 2039929) (lf 7453232280287582666764) (lf 2039929) (lf 2039929))) (node (node (lf 46732801187861) (lf 10469408796) (lf 46732801187861) (lf 46732801187861)) (node (lf 105016045559963) (lf 1008922871206690900) (lf 105016045559963) (lf 105016045559963)) (node (lf 6241869853) (lf 1103509463061299236) (lf 6241869853) (lf 6241869853)) (node (lf 3547567) (lf 6493992588950267789338) (lf 3547567) (lf 3547567))) (node (node (lf 990895282651873420) (lf 900814489514475564) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 6778593349) (lf 125352782102618) (lf 6778593349) (lf 6778593349)) (node (lf 107598678076771388835266596) (lf 1130525565012131902) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3277119) (lf 7674701308757696561188) (lf 3277119) (lf 3277119))) (node (node (lf 11678310562) (lf 6040502324) (lf 11678310562) (lf 11678310562)) (node (lf 7181393995) (lf 101164197568520) (lf 7181393995) (lf 7181393995)) (node (lf 893029) (lf 6494019600652427411464) (lf 893029) (lf 893029)) (node (lf 3506547) (lf 972881985465417790) (lf 3506547) (lf 3506547))))) (node (node (node (node (lf 1597579) (lf 3408255) (lf 7969930293024530235454) (lf 1597579)) (node (lf 90068884532267570048622602) (lf 1117018059967332404) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1695823) (lf 1103472078054785036) (lf 1695823) (lf 1695823)) (node (lf 974947) (lf 8191237149027105013768) (lf 974947) (lf 974947))) (node (node (lf 1302673) (lf 8456421387) (lf 1302673) (lf 1302673)) (node (lf 11215908654132681342992) (lf 105560230543424) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 12618104422856315822162) (lf 1130514567479771162) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 1007707) (lf 7010456383720266088468) (lf 1007707) (lf 1007707))) (node (node (lf 14563860617) (lf 1008892084881113116) (lf 14563860617) (lf 14563860617)) (node (lf 4362592287) (lf 125358553464916) (lf 4362592287) (lf 4362592287)) (node (lf 15034212558) (lf 1130531060959739942) (lf 15034212558) (lf 15034212558)) (node (lf 3277077) (lf 792723697592205344) (lf 3277077) (lf 3277077))) (node (node (lf 999903581552459926) (lf 11543461932) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 15503843529) (lf 136354475212896) (lf 15503843529) (lf 15503843529)) (node (lf 131407277777063) (lf 1103509466014089296) (lf 131407277777063) (lf 131407277777063)) (node (lf 3277139) (lf 909828290939273254) (lf 3277139) (lf 3277139)))) (node (node (node (lf 9463472261) (lf 94563771711499) (lf 8560226109981379395658) (lf 9463472261)) (node (lf 59926403915789) (lf 864793390150582330) (lf 59926403915789) (lf 59926403915789)) (node (lf 16040845519) (lf 1130534357749841932) (lf 16040845519) (lf 16040845519)) (node (lf 2023635) (lf 6272559594774731063308) (lf 2023635) (lf 2023635))) (node (node (lf 5435957257) (lf 123154631475296) (lf 5435957257) (lf 5435957257)) (node (lf 102266595197074) (lf 8412670170690432434248) (lf 102266595197074) (lf 102266595197074)) (node (lf 136904298930389) (lf 138002265882656) (lf 136904298930389) (lf 136904298930389)) (node (lf 2007261) (lf 1044936278552674324) (lf 2007261) (lf 2007261))) (node (node (lf 85231410240267290920763402) (lf 126454307012636) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 175926223028272) (lf 8456454230) (lf 175926223028272) (lf 175926223028272)) (node (lf 123710025179345) (lf 1130507971886301232) (lf 123710025179345) (lf 123710025179345)) (node (lf 3326241) (lf 999903577189629984) (lf 3326241) (lf 3326241))) (node (node (lf 15235063971) (lf 94566456573996) (lf 15235063971) (lf 15235063971)) (node (lf 57730333745161) (lf 16644030584) (lf 57730333745161) (lf 57730333745161)) (node (lf 8121032805) (lf 6493884492663606050824) (lf 8121032805) (lf 8121032805)) (node (lf 3539291) (lf 8560262118987189125158) (lf 3539291) (lf 3539291)))) (node (node (node (lf 9740205138888510980100) (lf 123154631229492) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 6936768500368374268044) (lf 102261695660090) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 6107619411) (lf 1103500665894404116) (lf 6107619411) (lf 6107619411)) (node (lf 2023543) (lf 828747003226963980) (lf 2023543) (lf 2023543))) (node (node (lf 5570224147) (lf 8264916049926136627228) (lf 5570224147) (lf 5570224147)) (node (lf 1396180759831953430) (lf 123158724870216) (lf 1396180759831953430) (lf 1396180759831953430)) (node (lf 52232909905947) (lf 134702523777060) (lf 52232909905947) (lf 52232909905947)) (node (lf 141303889002688) (lf 1044936278686892054) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 18143888187405) (lf 7084387488397454164012) (lf 18143888187405) (lf 18143888187405)) (node (lf 6644392003) (lf 8456585302) (lf 6644392003) (lf 6644392003)) (node (lf 15369789635) (lf 134704671424600) (lf 15369789635) (lf 15369789635)) (node (lf 3473717) (lf 7231916400593078714404) (lf 3473717) (lf 3473717))) (node (node (lf 125905692565667) (lf 1026930672914726964) (lf 125905692565667) (lf 125905692565667)) (node (lf 119310502109321) (lf 1130484879457419272) (lf 119310502109321) (lf 119310502109321)) (node (lf 61030076801099) (lf 6125057697579801018376) (lf 61030076801099) (lf 61030076801099)) (node (lf 3457383) (lf 8560145030894435418160) (lf 3457383) (lf 3457383)))) (node (node (node (lf 80999653353768227677749252) (lf 12886040640) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 7449600047) (lf 900825484362317888) (lf 7449600047) (lf 7449600047)) (node (lf 102762974726248130400518164) (lf 1130511268676403222) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1693419988130267224) (lf 7453250294686092181516) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 14295408787) (lf 8412553052910864777244) (lf 14295408787) (lf 14295408787)) (node (lf 102816351084699) (lf 14227783764) (lf 102816351084699) (lf 102816351084699)) (node (lf 761941) (lf 1103478676869480486) (lf 761941) (lf 761941)) (node (lf 3227913) (lf 828755800259641370) (lf 3227913) (lf 3227913))) (node (node (lf 2214846491) (lf 954857684774584364) (lf 2214846491) (lf 2214846491)) (node (lf 97926681115941660810297348) (lf 868442) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 130307766132933) (lf 1103496271069052996) (lf 130307766132933) (lf 130307766132933)) (node (lf 3440961) (lf 7674728330355460833316) (lf 3440961) (lf 3440961))) (node (node (lf 126455515504802) (lf 704564) (lf 126455515504802) (lf 126455515504802)) (node (lf 113263322349706) (lf 1130511267736879112) (lf 113263322349706) (lf 113263322349706)) (node (lf 15906668716) (lf 7010555456314998652936) (lf 15906668716) (lf 15906668716)) (node (lf 3424633) (lf 936856486981271620) (lf 3424633) (lf 3424633)))))))
set_option maxRecDepth 524288 in
private def p37216 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x445c8aec071010d456e0918cd102ae319a892d12519a1455e2e381e8a24b44d41478d2300ae02bc8a7859504aa35540609125049a34e4136806d0d460cc419d81a30e6e1b84387809b1b5644828a7d14f014a456a8a7cc3f0b2a455466880b7050a01a48ab8d39229e456c0ce8199032a36cc6468ca702b201546d59125226e026c13a81f71a45456e2ca9155050a1a8c8ad514f8b2a455414286a3229e456e8978334a29f30fc2ca8cd1004244c4653815922ae34e435986af04ce06e4691827500ae009405b912500d202b40ce8199080a36cc6468d931b560374270914ea2b3202c3965157987e16548aa8cd1016e4494142806904621a8c123822f19f2008401280352262329c0ac807f0e0a1b843959157066a02b40ce8199080a36cc6468d9301ba13840a051578b2a44bc8aac6b30d5e1a8c132826900ea0a2c8a8515384d245460dd822ea29f050404d914d8e5a452e40587108b2b16546b551498dc2451e39b81a4a26f037402a9136a28b068c8a1c09b2283447439b513f8d4644f6039814ea23344640ac8071187d44ee35986ad0d460cc4894c339050a0d4a2cac6a3225216546aa8345066a027c1524595a25a34e42ca823319f208d461f804900e244a46689133182244ec0aa9117010944ee02980c1224a09b40369135033a06640ca8db3191a329c6d5913981ba026c89bc70f0e221c4c37086e50dd21cdc3968725034a05042868110a26b1a8c19c5133809201c435986b1018e078c0428021024605d4898c19520c944a62ca912d1a721acc35880a1014e02ac14782851a463554119823519f230fc0248085040e30440f18123004241940ba511b8e722106405871a8b2b210435185950671210689488408b2b165414782851a46355410081e519f12106420809f033a06546d9911b109d44be1a28d6aa25b1a8c0f5c07503d544ae0618da0a2530294056819d032a36cc653912789c2449a3f0c8110fc1449e2008d92a23f1a8c88f41eb851608aa0f2c1e5002e07aa892c17d0d4605fc0c08ca7191a448e039911ea24314a46d9511f81d2054a88ec8090e1d446e6538cd122321acc35884e111ba05dc0ba8047011144660aa815702b2319c61f910f808e02126d5c427109f42ec6c94595a22e0c5c6d5828f050a348c6aa8209040e36dc6088d6b221e01940948595109d36ae3518331067206740ca8dab182235ac1a28d55040e0834691911119f136ae6b58cd1194e36cc35986b10d5a04a40918dab0a8a319c0ba852f02ae237a88bc6a3222b027c0508338a2270a3c888c1b903ed443e35786430c6a010c022858ca21b0d841d2510b803200940f15109808a4202883c0c700c9213e42785cb1381441636a86f990361be4881c80d0d55213e35786ad0c8618ec31a85870d1e0e0c4de89a1109e100c1fb8d92a0cb1a8c4dcc07302a51db621d85288b2b2f5c34c85b30eda26fc832897d0b8e26e42ab86630cf61fec37c87d90b2941966d584af132d1db63309064866710ec2a04331866602ac19846f78dee1db2378c2f10ede1dc437c86f10eb21fec3b382c10cf6081416c50e1a1c21dba880c1c3038a193a87fc6590986172434746f58dea201287ec66121c9435686a876ea1f71ff487cc8110eb51bce3ff86f30efe0cfa337c66f093d43de0578526a1eb428c01350f38df21dea878c66d0dad43be3bd90ed903a1d92875c5350f4620443e250e983420d02873c10502e9439634d86d68ebb1d741a086f30efd438e40d90e1903a1d6286fc2c3214b1aac852875ca1bb194433e50db856607cc16c47f58fea18c23d2c8010f491ed63da881d0e6543663d090d7903a1ed286ac81d0ff5434e362834ea1a31bcc3b482da8f5b20743d650cf8d460c0c18282bb04514336400875c8acf00840118566a1970c4c36450c98cf2431e29a84578ffe20043e3444d889a028c22b50c58cb6161c361848ea18719b419082d8a1831954253845b08f142fe0de81bb217142f618190b900ea06ec1458228a17701dc21a836908091a5e36c8696860f1a8c1868306a1731a8c18350b7813e028c29050b58876066c29050b386221b22858c3a3215f166c2d0864ea15b066c08a50ab8152009a854c6530af2429e35587d1214b200440950a3837a06fc32750a1886a0e8284fc077181610dc202509d8d1e19d41d4509b887e02c284cc6db0d2d425e33a8694a12b0f9c03250938cb21a5a848c43108a9423e3518a76a11b17542e786750d261ab4327508b819a0192844c3e100c9421e4048794a10b0a1c30c50839802138460543ff80ee0d8c1ff452386c20e8a28fc523015a147a83cc42f20f14206067907f87b6019283ec42f079e0e8a1ffc42d07fd41ee21783cf074141e61e78454a0ef1aac19f880f10221df2828c8130de61d7440786f10ffa414283ac4f50d3e0fdc2f984e520e71aac3da9071903a2032837c1c1044d41b6328867b0ae641ae3fe87cf90221f3a834c69f09ea0fdc275506789e2139a832c67b0daa418e3fd9061903a206a82fc0ef0299417614881f6a0b3416482dcb1709522d1a82cc4ad09662bfa82bc6510b8612dc33f50558ca2199c33e505388ce11a401350518cfa188c160504f8d420ae418c82ee83ff070414481fea09b13c434f850d08be1392540d04d095a12bc540504d94fe12dc548504b83e6085233cc6510cf1) (ReplayFast.packedGroup 6 0x2d5290fcb730a2e2d3290ec5c50b1148669098699243643c490c881ea437282428b89fca42b19b434c86510de2485433d87fd243320443b891eaa42f0f3422852158c6a190c35785b30b7e162450d46f18ca20ae4378521385721a649098bbd0ca2199c3788a2aa4270ae4515865721e62ad434c86a305e21dbc40e875905c2355c64c819506720a3c1428a2b1a1234f410082c0a1e71a8c19d833117761a6415c82f10ee620043b4876f103a1d645e890f3218608041608a26a4232ef45c0851716b9483e333867b05b2082419f47ff90021ffa906c7170135482e64d912f18f547be28f91ee98f331e48978c98a4131ec43e588248f4720443d152078cae0ad41615205845e34aa8ffc33b23fe0c8484752018d464802901c6a312c626fc18d896ea40328fc8ffc319064e2ad2879d1eb067e43cc3b751fd8b6247ee21e8616a3f319ac28986d6a3ef0ad416051f59ade10a46be51f180e61a8c8f851f3832a0ce28f8c22d045600840559064a0a3414435551ef8a1e328a897c193225d47b603986a301c605940a851eb85720c9c17851e98866185a8f3c81d103643f238dc71b10161bf28f2cc950bc6327a841d08317c5478e21f8616a3c3427c14b917aa3bf10cc05851dd84da09bc67e51bb884e46ea8edc517190d47661068cd4a3af031c8ca51d58526185a8e4c0e32261427e14b909f23921b828e9c1b903c5443e04f80a5221d47468e891d3182a055c60c51d382be056462151d1988a323c0ae8c1ca39b1a8c1708330a13f427c8e4c2930d460ce41499133815a185a84fd133213e46ac0be912f239a165489691c90bc642ec8e7ccbf030232028e6d09f226605f4351899d12c6080409d91cd235704748d551cd8d46258c18b869920ca008400a81e31792255c15a91b6a13f44cc04a817d04de015c89686a3239a26744b189bf040e08248e0813b0a322fbc6078be30366419410e8021002a008c06a80e30e92079c84f8bdf0ff2160c60086e717fe0d5c01d8010a39b44cc0be91cd23564194010801503c647028d5d1ab18d205fc63551cd8b2a44b489991c90bc605f4351912f067202bc8bf818b02fe14a466551c982fa32bc0bf8181192a44bc6395133938644cc2ca51bf8bc632fa899c6a306620cec88b826f00ae44b41008207041207bc8df829f17de335c69b913322fa30a48e48d2ea39708743aac09b22961d1a14fc06d04de015c377829f0c0a1d5410e874590121d128dfc0b92352030460e91331955469e8df91a718514726034914ea38f067429451c5807e441a8e1d0bb1a594706100820717d146fe11e823519ad46ce1008caaa30f1cec8aac7f90dfd1ba685d8c008dc3165413986e50d4646f437491550dc206648978c93066232b419d817f023a04645f68c4b00a6055c8a246e18dca45543748c710dc2060465651558d46019c035806d192633f40ca91868dd3030465646e18dca31c402a8595237a09cc04d870f0e261b8437487370e4a455467e8cad23660154351811106620cec0d5852b0a3e346c2868513170642ec2f18d10a2ab1a8c03a828b045608bc8aa801703763354106820f17da347c0639162a37b10a48ddd0bb1a2146ce06a80dd236546e6062809aa36f0b0487082f0a36b20743b751b3a262324a8d8c0ad067146be03b8400a353030405e8be4999f190c31d85b12352333a8d6d0fb0cf546ae0c08187191d322e321863b0b62322c8d4c5931765469e1198c20a34b1d6c16051a390161c1a838c6310d5641c43f846f98df21b5a8d0c6510df243f28cfc76d1b394676065919b809202128ccd1932329465e4058746a32b01c401f8084a3271acc3589191822e05d28c7c6b30d6200fc0208178a31710b48c5518d8e26026a8c5c07108014626351806b00da325c6939187a0ca0a2c8c2c021045d447e0bf8181192e447c63b51838852460685d8d42a25f01cc88f46e58b2a44bc372517fa176327a8bec0432129453e06284250ddd1b968aa912d051e1acc35886a3067207dc05280ad02fa06740ca8025035e06e40bb8405229e1b946598c97185a33746938d4d1a860564270823711b91b9602a917322fa45fc3728233046a30828bfc273197e30d464f8d8d018205642159138a2fb1acc35881771852335c64a8caf1a5a34cc11e815909c223728a7c199014a44b48a78c72a25f0a3c888912ea2f71acc35686a306a60cc28bcc7f90e4945de55c8ab30c062aba3abc7250ff21c4a377c09b0e2e0a7c3778756a2eb178c640517380d601b464a51718092078a390c8090e4145be0ec8958a273015489c511d8136447437d512fa25e45b614781f6a2d71fa439846e584f201b421485e3133a08743a386e50e22026c0608c8f09c2332a8a7c02122620094056819d0332101463b8c6f18d2320464382330bc613844ce512f802e1acc357828f00e235ac1309117011135ae351916a8b2b1acc35786a30b2a453c0388d6b22ca0a3c897826122d7070411751698676068a8b3c6a3068a0cc28b2cd6b19f2453c88b8d23040608146088db7007e458e1ea8064a2c30a2c19c512f8d4644bc1985125850a44d26b5d14f0b2a093412a8d391aaa01b4136912502fa06740cc81951b6632346538cd11b560154060809b222635ac691515b86760cc26b5c0c1040e30446b5915b226d457e1478338a24b453c89281550092)) (q (ReplayFast.packedGroup 6 0x493404d871110161b8c38788090e6e1c1409a829f013e029435181ef07ea05440aa81a300fe0cec11882a487eb44bc05680a500460354202801107ea3202667d12f032e321c925819518f609ec63580bb02fa014c055924d01361c3c404873723da080c6378ccf20fd4936036806918e648d460b524b884e492685d8c80a48f109c04d51699a7e0b3c63b4ccf82aa44bc0be8c6f18d645a466752458d460a148f95243a2f21cba8a8d1ff147d452e008809b22961b8a3a6c7c30e9933763518cdd1a4e01d48a8523fa47e329a912c1bb2449421e2988423210d49063ca8446a47f0bac69c523d880a350a3c3c7f90f0d48ee0dd8264a4730a0467e5237868a0ab291ac0710d4609241155233850e185a918c049049a06ec0f1522f901648b6388809aa29b0bac04d914d027d421e04d8447210e1c3a915c0bb195948a669382eb1a7d489e03a8a58986305540ac907f186148963518075048e08b28e9c04d23a547f6321863b23f9488e02980b500fe017c384d1550e11487e175821aa43b13c422f850d09cd486e1428334a433185c6aa521381564622908c06d04351b5e32886d6829f01cc35986b10d460a0c152809f0192053c8f7d06501c605ea1a1c29b0685476e14d8ab2a3930c6c19f51b7850208ba52cc6a314b146ae40f91a590221dc28cdd1790e751d2e3f4874aa313027c15651438d621ab428f85290892152a89dc6b10d5a487288fc42f21e70d841d0470d8e9a1f0c386509f81920954152508f85060ab283fc071019209548cd4d6b8ffe1dfa52cc1c1051208ba33ec52b0a3d0a7e14f8a590cf9322e3a680110f861bb263cc2550551310e14181f694eb19ec532c6ab0ffa20444074a59864e2eea3a0c75f0fde1d02526c015007e05ec0a841a9a28606a24e3c6ad0d6215146388cad1a36346424e852f16891d6e35986ad02460d3233ec29f23fe480418b875b0cfa31a44e38a498d661ab408c834c938f19f46218a491946147c35186b10c6a19144e38a4d098212424e3c6b30d621a8c0ba890101ee271a524c6a314be322c84747b7850e47a233ed12f0eb6423c14f867d01c6419405580ad032e321c36887658c2e323233ec75b225e2f1c351908f0cda1ac431a86450cfa12443b2909f14e91d963518a5f211e12fc52c851f23b519f6897875b18821a8c847866d053e47fc90086b10d5a29343b282c918f2271c1708a750cfa128c25984b508ee04b45328a4918fe0f6c2a5467d978e321433e81290ffa2f84408820323491d963518a4d225e271c3ad8bc70d46423c336829f23fe480415982dd18f21d94170881d14ea1fec6b5867c8eb71a8c847866d14be0a7c8ff9201062e1a643ad907f05c2271c53a8657213e293422e84f31ad619f43fe88110f6e322c273509fa11e1a8c52f86b10c6a1a6432284910946130452c867d14ca117c28b87fd0ede419a83fc6b30d5a0d323adc6a3053e47fc90083170d661ab43ad8a75197b0b841a6475b853e1a8c16782cb211e19b443a91ff24020c5c35986ad0ca21d6c6b58a4d020a03fc65e81510ec6326464987850246201c5f1834f0dae1bc41088c909ad71a8c2548a588eb7194433e87fd10221d6c65ec0f10d460b0c4e346f58dea1ea2378c28322210a7e14f86f12416326c3518875021a427c62c8d6b02a600540a786b30d6218d43568645197a35d42488a4d08ee35b48798a6502f604b42a580c720fd43ce35184a514b132f63518d5714be423c65e8a650a1e147c6bb4cbd8d46271c32b84cd09960b8c53a8a490b8632f26b5c6a314be35ac847509f8d46297c84780e320ca35ae0cb8c8b1aed29be1008ce48de31bc4351829f138e0cc443a8d6b213e065419c828505260a3c32b86430c7648540f98a6f0b6216cc65ec6a314be423c1708cbd14e9427e3518a5f211e1acc35886350c8a310c0ba890101ee293424884c123de29926b5c6b30d5e472464c9167192e43cc64881d50402427c6498261051e35aa879d1c922ce325c8898c93040e048c5f14ccf8d661ac4055809f24320a9265ec6d70ff6207440d90fd1917145c52c46d78cc219ea14fd0f30d321a8c15c86d7039a0a7c1988bd1236e274a14fc29f1aae1bc689d819519310a7e36b921321e61a8c9089117068a1bc419c80a7015e09ac145828f052648542ca81ef235644bc8988021002a008c06a81e303d21014118829f196632fc1038ccf17ca160c8be8cbd080e330a14fd21500ae1654645911f2352081c5f78be103020a7a88fd189223e349c8c18bf3043a02ec3aa4c8ba42a015c2ca8129191631dc8c4911f1a4e352c10e87490ff21c94088849d0a523532645c6b10d5a0824060921b030206146458c8722fa152c292521b80ae0a7c69b8d2d22fa01bc8a78d2ea357165435986b1191e325c64a80c1040e2f8c8d58043053e048c118823502ea021460c46f1a422484c0ca819d194619b434c86f0a4231b5c909866d0d32326c90f8d3f2442065c6bb86f185c24844378921aa44301cc3518153029e1acc3588021002a038c90c81e2a43f1acc3568297069d4876297849d0a1615145a2521984aa05ea90ac6e11a012d5640f876f90221eda36bd2130cda0ae434c92152432195c178876f0ee61dd440e88010f0a1d643b4882705820b640ec81f316aa484436b4b558d3243c431a86430d5e487c90e8b790a2e) (q (ReplayFast.packedGroup 6 0x135438a87e90f821c3c4048705005206641fa80ab014a1a8c26f8d310da230842708d2d045648d4118926d186934c603580ab014a1a8c695822b246a08c49368c32984305f4056809f0a3a14ac2978531184231a66988c311a5d30861fa80ab0d661ac491a922502ee24b40ac82031841137e35986b11a16344467e86d109c248d40bb8c2502b224b226ac0ad0156029435183ed080a009411791c285a310ac51a817d00a601ac04d871110161e2c3a3872d0052066405680a50802056e035842b02fa1a6435187650592342c9028bd11ade13842f18a5f043a2e0c1fe82ed0d96056a164c6990d461b441758a6314ee138426f84d50bc217646888bd305a20b2483847658d461d9465c4bc78bc6297a51ac029033248dc1fa80ab0d4602ec05e80b5017e323c65c8ccb19a232cc60e8cc3246a462c6578765997e0bac2f184e114bd00a601480ab014a1a8c638876518e608bc0dd820318dd1d9601480ad01561d940148c7104ea48dc643924b146a0fd4634806b178e05f402986990d4642ec64084e10bc62e0c52f86cb05da31ac05d809b0e22202c39687470f1608741fe815b8bf600341ae835f20e2056c0a052378052066c638820718ee4a041fa8c69033a31ec1018c6f244a31cc1758a3500d609ec63580bb02fa014c91b8c8d04421d1c40590bb0e223204214809aa46f066c0148c71040e31dc940820318de48946398c8d0bc6492251ac0ab014a1a8c0d781b3045e31ca014ca35059e00a289bc42924a100a60149137197145ee2f18d2aa26f00a451a809f0156081c65b92371965338e0ce8cb88fe720443f9863098a708c410d4c318796115251ac02919591b8635183190642298a0f8c6a315460c9c51b41ef8a2e28d2014d271005207bc0f891671a1107c6014927103de02b40558d0122f6185c37041ef833a02ec1fa817d015a02940298c3118a61cec39e87f90fd21b9c38a8ce3040e07c40f78c971a9a01ac06e809b0022109c1aa923c99c702ec0be80ad00a6000410381f11a9a026c21391af1a85314e0be80bb034606ac35686a306621acc6188353033a0fd41038c971a9a055c2978c53024e352a618c19d22ce359c618820319c5312e1e583a098630fd464c806b017605f405680a500a648946188d29226e09d404d84270802356a385d0bb23c900a608683f5033e49c405d80ab00a600a46498d0b0e16309493e815502ae312c887927524d20fd46498d0b19fa09dc118806b02fa014c68092811a4646f43775281815a49fe0558616a4eb48d41269274a4fb1c2c61283f5192602ec0be80ab014a1a8c63c82eb19fa08bc91a81bb24eb4764680470b87ea324c0359271017605f405580a50d4605640d18c790e7a0bac3f48cfd0e1608ac118802b00fd49a6035817d015a02ac91a907f19fa335413b82eb036231e40ab8c4b221e08c410d86170e8e348c40591bd245931e606e806b24ea04fa014c3f5017605f405680530d661ac435682cf1936481403580dd005205540bb926903460d3c39d87f90dce1bfc63c927b80be004493cc3ab06aa0e8263cc09f015600bc63c8ce480530b3c01452718d460cec1989271059e49a4014d27707ea04340cf80290a3e14ac93c4029813e0294014802b010e30ca93cc3f5193602ec0be805300be1bfc3fc873b24f20692902c0ab014a1a8c0d781b3240949de08683f5033e0eac93d8d7124ee35b41da8d750a7e147a93cc09f014a49be0ab815918b249bc6195277815a43ca934c3f50d460cc4167810d033e02ec0be80ad02aa49dc0d2873b0ff21bfc93483ab0a3e49ec6b8853f1aea0ed493c527b875602b41d89279a1e635b293bc3f50d460cc4086867d033d49a635986b107ea05dc3518331021a067c28580bb00a6017c017820724d245a293ac72d10161ce4939c67d034949c619d86a3066202ec1fa817d00a61acc3588c931a1601ac06e831906423424938815502ea04fc08281270e5e1cb45298d190ff2202c3928739022212940d2527187ea324c04f80a50d4624140ab815918963094937c047010d49b6015815900fd49ae69c922519f149a6055909f19ea06741678ce4a4bb01b403791c2a4ab09dc1368d3ea4571c1c6d7d0bb1b191c1e05680ab085249646d943f58e0e065c1fa8d1b24be33d49138d33026a0a7c05680ab014a08440fb8daf004a49542028db32377178c6c6470787ea06540be80ad0156029402986a324ba48ac6858cad2376499c9348cfd23e208bc1188021004a06ec0a8840519aa0554688806f24d6202c383807f184a48d41068d00a4d71c4439c809b063a068a934c3f5026a0a7c05680ab217634442f186171a45499e015802d184a47b4625526580a600c41db805ea4c309fc69c525d81564974930911124c742ec6745261a4ba02b405580a503ee07f40128405042216946c8525da44e04d414f80ab24ba178c92f8d3799ae08440fe85a51a6d497e0559110a4bb02ac0fb81fd037216b467c85a5042236da92dc0ad015649662d6861aa4af14c42235255815a02ac2cf861aa4a710ac6d55251a17632fa927ccaf244a32aa1fac135053e065405680ab07ea0b3c10382031a7e33949128d2b0c2e35f4926c5e3228342ec6b74ccf813645040d543f5832a44bc1fa820722d10fd68978ccf182e00ac0cb8c872496065463d827b18d602ec0be80530156) (ReplayFast.packedGroup 6 0x5f4029809b0e22202c3c5870f10121bec0028d3707fa356a69bc0ad00a60d5400383a10756017a648c029244e34a2524c7150fd21f04388880b0f161d1c396917302fa02b404f819f1492050c0a0800d18d20bac6be90bb07fa35ba634c7150fd21f046958caf1a6634e4368851d0a5614c42978c68949305f404f80a502aa29245eb8c9124de32e2648c6a305d6298c52f90bb18a71b448dd4bd799a235f488c82eb04620514005821a949334ac6578c6f1a6634e4368851d0342292455147198e32026a3bbc4f705d61a6435185e309c2138c53b821f04422f54366923c8dff321c2708c80865336cc270884e800b00a40be80ad01560ca40ce819b000a2f4c3bb8bd7217649648fa82eb188231e437f4c41991a10a46404bd7a44e49642f04bd397a609dc13c92591af92f4e9138d2b24b2492a3bbc0050652066c1fa8029244e45cc0be80ad0156014c04d871110161cb43a390bb24b21b9c3bb813f00160374110917519191dde19480050dce1c3c4048737033a05f4175927319711b9e38788090e6e067401492271a56493c6574005800a4a0437386ffa26e3342373c029244e178404c81370272055489383f522e602b4029815702b21ddc21491af18b630d483f910f19d208c401781b104361d243fc86e70dfe49ea3bbc3ef109d17868e184291a710016194819d0052489c3bb80050bb3492c93a4005865206743bb813902aa0fd4014922722e605f404f80a500a6026c38787110e26202440587f90df61cdc3a3872518c242ec0028cd1197e178c10f807d0462022c60e4005826e13dc09c81550336067489383f50052489c8b9817d0d32055c0ac8c4124e2117c28f852b03562f5c00285d90bc2178c6b78bd305a500161fa8029244e45cc029822123fe001493b805e97af1a645eb8d7d109e47fc2f285dd05a531066208c1720fe314a630c3f50052489c8b9817d00a6026c38788090e6e449c0558d2b238634e4928907f1a6d0ca61fa8029244e45cc0be80530d4649f49158329033e1ddc2ca827901361c3c404873718c232448ad8cca99233184014922724fa0fd4194819f0eee165413c922b22e605f427090bb197e44e46404c6187ea00a49139173245605f4029927d0652067c3bb859504f2026c388880b0e8e055409c8c61027205541fa8029244e45cc893922b02fa014c93e8329033e1ddc2ca827901361c44405874709c242ec65f815702b2316c61a907f221e08c49314777a4b600a2194c0292456489c93e83f522e605f4029819925060bac13b809b250a1c44405872d0e8e4a0409f800b043608841188329192236ca194c3f50052489c8b9817d00a6026c38a87e90eee449c04f80ab09c2213c3689269065148ae05680ab0c2e494c915528582aa00a4913927d03324a0c13b82eb07ea45cc0be805301361c4438a880b0fd21d1c3bb9281250a36cc630cccb2176055c0ac8d8d18c230ec2f1910f0462087a942d28304ee0bac270884f0da20ca494290bb0ec94a1635886ad0d46055c0d08a690a8a048408d8c56a50735dc85d84e11add49f68e184e11a6549d669582791af9456e8ad81a2a4c70fd4014922722e6086c10f81b119f2178c9314c6f995e055c6274c5398e6305c637910f0362314a938c053022149b604f80ab055149a619d82a4a4c300a491383f524bf0a7c8f28ca687fb178c1fe524f87ea00a49138c9502fa493a928c029244e32bc1fa8c9502fa1acc3588c2902ee05644968d33249f066c6398c790632068a496c6d109c224b2925c27724c1492605581f6a433459c6b35127805202b40559127243234fc92c86e4a433449c05680ab2492460c90c52498052489c8938d2704ee0fd464b82eb179e45cc0be80ad0156014c34c86a301361c4440587472176350c92c8d550bc629dc52f8221043e1b3426d84e3247b06dc0da85fb20e10fee13b82eb001a003c0a283fb0441449e05680ab0c2e449c01486e51972492401492270dca449c1fa86b30d5a1a8c6688c8f195e0d3c175923d147d49268938cd10052449c3729227197247fc657923d8bc64942169c2d3059641c2893c6ad0d6600a405680ab0c2e1b941a792270d46449c14d8ab914822acc10c83271a55449e0149227015a02ac30b86e51b561ab4359834f07ea05f4029912722e61a8c3778ab914822acc302923f1af9449e19e8029041a449a91bc70f0135450619e82eb12bd449e92f8ce49b5749541388d2a805302b40558617005133762ce8d50946b0bac52e42d1884e4502014c02903320b4426fc4df04fa09fc68544df9a4609ec6be42d1946a00a40cc92370156029435182d11a4633446be8db309be34e411781bb040633e226fc3f5194e01ac0be80531b56026c388880b0e8e1cb4056809f014a0bac0d9821b04624464893814285a328d40148199246e0fd41688d1b1aee328c26f8d3305d63374698c4291b5d337626f8d3303660fd4651806b02fa014c04d871110161d1c1108c918bc636ba26fc0ab014a1a8c11784d58376080c67a42d18052066435986ad09be0d3c1688c9109aa33746568d0b1a2234043688d3099bb02ac103820319b934c619e84e1154532461fa870a85a3137c1fa82d10e17324c1038c9689bf0fd426f829f19261c2c1fa8c21a44a080c64844df85a2137c6568203249d137e2158a3502fa014c035809b05a2)))) (q (q (ReplayFast.packedGroup 6 0xd5491984df01361c543f487c1026e1a8c85d913707ea0bac52f8c5314c50fd685d800524e249bc8e1828107e949c66ce8d3301a21d92937c189026e001436888b10a3a49bc05882811a5e14ac229526f826a1acc35880d1019248d4661817724d705644965137831201ac029809b0e22202c3a3872d026e1a8c6d0913701a20bac0d9886f0286086c03e81550462022c61f4355800e04dc351843d085e367468a8da10da2298c1758d2f244a080c6764007800e00141aa85288ecb01d414080b086ab10ec003c13700d6014c0038d6d0eca35dc685818b217635bc91984df1afa026c388880b0f160d549394d6d884610846d74765800e48cc26f90bb00d60624029809b0e22202c3c581370d461d9493c8d6d05d6298c9358a349adb1c543f487c1031204dc93791368ecb1c44405872d0e1e202437d8189026e01ac0298d6d05d61d940a2526b87fa49c26b6d0bb026e44dc934926a800f04dc03580530d32107c0038d7717a2062c85d843d1ade137c6be809b0e22202c39687470f1649cc006800f06ba0d7c0a28d6d1a560bb42f18b83043a1b2c2fd9277881241c293ac40d186549ce1fe8d2b1adb10343bb8c3286ab42ec6b7835506ae35b410582031af633941e3858309ab01441c94007883e04dc03580530d46062421e84df01361c4438a880b0fd21e2c3e090bb000e361c26a926f05d60ff453192718da23632937d26b0da2110c28e526b9b1a34cc3bb840d187513560298137087a107c035818909be026c6c3871110161cb400383ab0e2e1f0c3f58355001a05141d28591064e1832003d0bb0e22202c3c58137000e361c26a92698da22e1a26ac41f015e02a409b806b09a9361e388880b0e5a062405180a9026e01ac427913705d6101c20681431b0e30fc0aa804b010d135626a8d8d07fa34ca003c70f10121bec003526399fa1ddc6124a3588821ab43588547026e1a8c6d98cd1226e14c451a400780a6001a637c115031202bc054806b0d46008406a80e1045e05140a082eb18dd498621880b08eaf026c3ab8110a4b31a8c0bf833919714946064924e880b01dc202524f850602c291eccaf0eee307291acc370eee34ba915cd390eee30fa90cc2eb19bb178c53941b58e5a1d1c0da4bc9867a28fa5e2c2830c2d087e103820b19b906de05180af055106d61758277031201ac34c86a309c6136c2f1822110ea087c53b85fb001606c40db81b504621b3409f815500fa41c45e28bc90092023290ac43f23c30a4430b5175887e48ca8b8c0050a51456e2188528826f04dc89cc0050ed944de69c807514b2348c101926a991709c413d8d0098f30014524c43f0a5104de85d8a49026e02ec6654777850248d209bcc791492363409b8d770eee346c90c86e48eef292489b80050d460a146458334826f31e45248db3085201ac029818904fe026c388880b0e5a1d1c09b92271a66178c17587770442002c09f413798f229246d9842900d60624029827f01361c4440587471a3604dc69985e305d606cc11041379492346c63c8db3085201ac0c4805304fe026c09b9137840e35321f9c67320e104de03a871110161b8c38788090e0a292403580530d460a0491a822b045e30ec11881af005601fc1f98137002110062168400a24f4854684511980ee4462524d0bb1491446621680d1016135f62ca8d7c9a6f02ec65f4c9181460ab2524cc7909c229246488d2d1a6e35bc147828518c132460538a5905023182524c4e118f2001435183f51a5a3244524510f9b121ac435686a30a8e32fc2988a6887eb1a8c03a83f49a6f1384648cd9305d61b443518a7a87eb29641178d1103760fd23a4d1550e9131e663c91fb050e0a446a682071a35322e1a28d6698f7001489a44d58d46296426a4c79a3f602bc05384e1080231e2616c0bd016a30b263cc291050e31866a18bd7840e3442524c3391add0fee35986af0d4601d4115822f016206ec1fd47658006017a373c23323c11786149833889ab08bc26a8d1a87f7032c13443f5840633a2049c43300530a3430b4005815602b41fa8005016a02fc0148c191942462c30b92608053001405e80bb196600a48b38cb68053001405d80b5183a02fc661918b197e00a49138caf250233442f186a31972024c17583f314bd024e00280bb016a307405f8cc3231632fc0149227195e4a0466885e3017a32cc04983f522e632e43b282eb1996066c63580dd07f632ac0dc825522e10fee029802f0362322c1104005805202b40558005217649649304005800a0fd4014922722e605f405680ab00a61a8c524819d03362f4c94083fb21761784373872d10161c4404d8c4123ea0bac5318a5f18f2181466846e78282050c06e82eb18f5178605580ad005206745e983f5244e45cc0be80530bc21b9c04d43fba50229240ce80050d46055463083fb217647d41758a6314be18141f8884e87f705546309281015602b40148a49033a2f4c0cd800507ea489c8b9817d013e014c04d870f0e22202440586fb0e5a1d1c3c58bd721760fec06e814505d635bc93b83fd000f001c02f43fb98f632041fd83fc98c34a0405580ad005229240ce8bd3244e17846304a498052489c5249281015602b45e9859504f2449c8b38d2894934a040149127245600141fa922722e605f4029809b1492459c2ca8c9121760fd4014922722e6) (ReplayFast.packedGroup 6 0x3405d8cb8801b001409b8007017a02d405f800d0dc229541419119146a02cc35182eb14be21bc9278431081649c48dd440b800a04dc00380bd016a02fc00686e101662954351886f249e10c46d98007026e1a8c02e8a450892102a52aca551a1628d40068d7d026e001c05e80b5017e1b84619918b1ade178c02e820b15b20f346bd4a55946a04dc00380bb0d460bac52f90bb237e28d4175800d1a4604dc00380bd016a02fc00686e10d4601741058a45079a36da51ac007017a02ec6598007016a02ec91e46e18d46351c6b88da1246a0bac9388a5f1b3a178c6c48437178d17861e68d50801b00342199233000e003e05e80bb1965003600380bf016a02f405980051a8e35c461b9235050e0bac03880b1087e2f4c00381370d621ab4351805d148a102c2658540800f001c006800f0bc21654372808b040e46f2007c00d000e04dc35986ad0d46003c2f0808b0dc20bac52f8a630c0a0d3c668884f867a28da370c00d0bc2314a0f8c6e103e1003e0068007000a003c929808b05da10a43b68dae85db34e403a8a5924f9022e8c18d54801f003400791c3084e31e4699400f883e00a2006c00705da003400786e5224d003e006829318f50036176884f000e04dc0358053179e28d49138dab01361c44405872d0e8e1e2c66a8d6d14aa35c46be90bb1ade34c42f183fd001a003c0a0821d02aa08c411a8c330196022a200c077080129561758a549b0f0f342d283a69adb28d49138d2b000e04dc69ec6b30d5a1b841a781f099ab213c5e7806b00a60bb40038a35244e36ac04d871110161d1c3968d3d1ada33546b84d6d8522213c09b806b0d460bac43781450286002c06c8155043608c411a823323d2317461b8ced23c2013405180849a7b489c6978cd58866478251ac2ed251a28d409b8cd51a4644e491f4cd5840e0bb251aca35179f06240bf8cb8946b4a2451a800724aa0bb409b806b00a61a8c04d871110161cb43a382071a160bac43781450286002c0aa821b046208d41198c25233a335251ac2ed109e081c68a42ed909e001c09b80050d46351c5e79171250e35543728d01230210bc1fd8d270bc6297c5c182ed0416080c69e91cd14122e04160866123590fee14583fa909f28d421284211ada31e44274a35800e178451a86e51b0e449e10391269b0f001c2f08a350dca459400286a31b0e45846934d87a176350c09b9272946b178409b800524724a3c91392791b0e49a451a4d878bc24a3c913813724f204d46c3528fa2e24a348b88137251e49a410391391a354a3e2f0917124fb081c69152398bc204dc93e92270bb249e40c49238a4f335f469590bb24f148e6035805301361c543f487c1244e178409b81350876147491c8d86a4fb45c493e928d840e342a93ec1370bc210ec1038d23247f49a468d4d87a47e361a8b8c0070bc204dc69f8d55251a45c493e471781361c5c3e187eb0da21832946c007026e10ec93ed2691a99178600286a30bc249f4945c43d23c149f621e800724fa4a14685527da4fa4a26943843d0c2e0a3493d5287800e10f48f08d01250b087c308527d85d6361a93dc20719f949e66b792738bc62dfa6c3c13714ab1a8c530435d970e2dfc3018b7a800f04dc0028007244e0a0c1ae841f14aa185c6c38d7d08522f1c06880b1116218144544d87a4a604dc002876d0a392f1e8d78d8894ab107c212842123c2213a1aec00705060014351833906ba001c1419227026e001492c8617178e29546c39272978f35c46be80d122322f1c0584d878d46361a939cd391a5634bc36880d1116202c292cc43b087a44d492c83f50a3a49c635182eb0da2298a92cc43d085e368289ac42f1a5d361e1758a6310de1b4405880d11b412f4e21f84331b390d760038283000a0d740c4925886bf14c4451435d86ba001c002828322690d761af8007000a0d748f08a550eda35da5e3cd311add29569138137000a28d6294851d8d4634cc6d990bb05d62f1c6c6435d80d6014c1af800705062f4c04d871110161e2c91381370d321a8c52a851d17a234ac6be90bb06ba35ba28ec7150fd21f042858007244e04dc351851d146929561af8bc5000d0d7e0038283000a1a8c19c835e8d972dac2898b3888171a8c5318a5d0a2629521afc35f087645ea1afc007244e10f42ec813700d6014c34c86a301361c44405878b1b0e2f446958d7d217610ec6b78d7706bb178c9398a5f17060d741af82ed0d96102420590709b0f001c913843d0bb201ac029809b0e2a1fa43e081370d46361c91c926f05d62982937c43b1a6548e691386a30a3b1b44531851d05d614c4657517b8312062c6bb51378a622db265bc005050a1a8c19a8345196d449665684410d621ab42a38d1b0a622dc45b5860316d1001e0038355800a4492003c355000e107c9198c53a17647d2003c00706aa35c40028c5322b635da629c00706aa35c40688bd11a1604dc035800500a61a64351818b18a648cc26f8d7d01361c44405872d0e8e1e2c85d8d6f1a6202c41408d2b0366178c1fe8a5f17060874006835d06be0bb436585fb0282140c8384d3180ea45ec4544c53800e0d541fac42f1ae10d560028355083e14a41fa92531a6236ca1fac41f24650d5689c8007026e0014351835524660fd468d8d151a461b440688a63116202c4175923887eb06240358053000e)) (q (ReplayFast.packedGroup 6 0x3263dc1290a96147a63cc09f000a1ac43568bef007e31ce28f806518d3132c2a54c2587f60b3c68a840d1849319e697840d1851305e61d840d1b39296635686b10a8e001435190831816301c5f2871f8a622972370c12302e9003e0cf800d800a003403a87770502003c64f8be318320334058840d14b1003e37086a3001a01d4140822f002e00140078bfb1afa0334058876d18d24a0c1ae400f8dc21a8c0068075050208bc00b8777042e1db460b800f019a1c7c0588c6918de319c6c88d111b2636bc2c986d1176d319e63386cf06b931be066801722c531a6066839f00c9319e6d0840d2455003e002800f1801305e068842f01612f5e06892608e3f1a8c0068075050206d411746e1801a10f4140861687f7320c2068c16836b008408a400f800a301c2068bda801b003c006925f0eda45ea006c1b5193645d400641b5a2ea45ea007d173000a003c1fd925f036a1c7c5fd8d6f1afa03342f186e10a5221be0028bfb25060b241e78065008200fc8c791d112511c7e61682eb0d461b8438f8a5f146a178c5e3471f8a521b3a370c43b0e3d1b3e27086ff059e346a366c32111f5134e0028bed059e2f820dac00f0369102e01f806485d30ba427184db0d9a177c2eb907087f7001414387b707f62f8c65080cd087a1b8405842e78d9e0b9c26943fb801e06d421e876d0f6e0a1c1fd80cd016201c420585e19ade49d46b8440b8d460bac43788750dfe0fdc1678d1087f700145f68be1059e2fea0daca631a55003e007840b24be1db41fd8355036a35bc65c92831afa178c16483cf23261784494815918650b266bb8cb90d621ab42a38d710a622daa0dac76d24be45cc5eb81b5059236ba0dac2eb0eda1a8c21485e310e6297c27081b51996202c388809b016e030c61d919f189f0f3c2f04bd785d61db43518cd106521c2c1e791930bc223f452ac159187d1c2e6d986b10d5a151c3858da0948b04746ad471f885e1c7c6b78d8d1b260bac368910e8e3f1ab43588547083e0d5438f8d771a3636cc6658d9d0a3a015c061922f03691c7e27092590e1632e46be85310bc62daa385c6a305d649c452e853119a10fee00286a317f6300460882eb0bc6297c3b6908286bf35c40618cb8801f34b41af8d39085233f402b800517de033464a835522e61acc3588caf001e0fec04d80b7185201c401f9191010d178601f908a87f714a469c8429000a2fbc0668d3309c231a2007ccaf1a5a34e42148cfd00ae0d54007809b018644d2007d26f0e22202c396800f1a550d7e3db8d2f050e00145f780cd192a34b435886ad195e10f452480b10a8e34cc270835e86ab0d5413b82751a150d562f08d2a843f13846b3408b850e0ab2007c4e118dd001e3f4871e800b42ec00780050d46457c003829f0116003c10f828b052613742ca83fb0bc62f5a10fc6a3000a0ce4007408b86aa003a02ec2850671003e00380050d46003c64d807302a6008c02e84031add0176003800f19361a8c039800502a6008414f805d1a16489c69585e320ba35f202ec05d001e081c69f400fa176001c14f821f0116489c52a912f148a087c045922714aa1a8c039800502a6038c011802100ba003c92580530e16316c696802d00da313c04d841f24a614a46c64c4f80a61c3c40486fb18cd1c2e10f808b244e29543518073000a054c0718023004201740078007053e1374925805300de1c2c04d841f084e10a4890470b800e0a7c91380530e1e202437d870b0bc6313c0168c6780be0eac0fb8c61815e0e82385c70f10121bec0298c67005a017c10983ab1b6e0bb62d283a48117001c002808b0eda0032045c05d18c2087c26f805d0e1631cc10b8c79011610a41764c79a3e208c40378005227e0554007912f00a6026c38788090e0a31e4103926700fe309412691d898f331dc1678d0098e731e4639470b800e1c2a610c33d034528d651a8c8c89bb350c69385e31aa9087e21e91e100ba10f426e8073000a1a8c0a98023043e34041d4859d0426347a10fc05d087a137403980050d46054c011805d043e0ea226ec007250a324a269c4dd09a641c21fdd27b1a4d04de92a8dab1a4d0176003829f081604dc6be924d026e01741408d2a826f102c00283fb1842489c1418137235e2952610d0bb08160fec0028c21026e0a048978c73185a31e68978007053e178c5314c73a25e2f3a610c0071926308452a4c538bc634ba09bc6b30d621a8c09b4a55800e497a1fdc3fb18a602bc205922714aa001c14f80051942329c88c91e498a7001c1fd80af0152102c00286a318a629662178ca087f702a420580050d4631cc1fd8a5898e7102c05780a9000a1a8c52c8c53a25e054c010822f2176001c14f8c3794c62f3c2f18c2d9a222f4e1678c80979f32345e3c2cf1a45298e67e82cf18e52966003829f194e42ec8f28c9f0eee103460c4a558d4602a400283fa948b06346468c81146b178c63946e180e601c403b8c19081a327a2f0c27b19f904de039913f02a6038c09b80b088170a1c8fd43fb82a600846214137819205ea02ec007000a1a8c64d8d2b00e646140a9400d831a0644643912f1945001e0028137000e02cc05e80bf001a102c6168d4700e2462c69b86e10b2a1b94680842f07f6349c2f1805d0416178456c46e18526477a205c00d000e02ec65b400d800e02f405d8cb3000e) (q (ReplayFast.packedGroup 6 0x3464d8c970d661ab41a78c8f067a0b4c64d400f801e00346b7806b197205fc04991f5045a056a14ac66d20e108b669f8cb91a1635f435686b3069e1a8c1168075052a08bc0dd8a6e852b02ac0578528845b030402b826f01361c4440587471a5606cc2f191db0439056e6be8d6f000a2fec6bb84e11a620b240ad822d1afa190c31d85b106b908b606786b30d5e1a8c1f3917d00ca005c01f82690459056e0028bfb1ade35dc27082c9019e11046be8d31197205fc0358d3f0182342c02b826f23ea026c388880b0f161d1c3968d2b052a056c1fa80b0859335dc65c86b10d5a35c42a391368127342c164809288130a3430d43f980860192164c43f24fe14a2049cd7709c20b240498d2b000a2fec0678d3f0d661abc3518a6116fe08644cf8261041245f46bd42c9997205fc0358d3f0182015c1378d77084e026c38a87e90f82138430086ad17a21ac434c86a31ae2151c164853114ba2dc428d866b0daa206c40f881d102220343b883f905de0ad450243f98bba102435542d38d4608ae5208327157106a627184db20e1050e351921917dd003e007800d19161acc356834f0352050c6888d43197e015c19e80c1148636340cd8bd2828706a405580a50d5a1acc006834f001e1a8c0a1819b09be08ac427824d05a632b48d98cb285a708c40f884db09c6322c0c4806b0d32178419e80c124020fe430285df0bae1bbc5e582d318e11bbe02b86ee8c0b348c1008cf88bc345a468044df8d5a1acc1a784df0bc232b41678c6a8bc30cf49008a35178e178c1678cfc89bf1a8c26e922922a1050e35686b3001a0d3c0a185e086531a8c51b8a3f09c2178c6d941a98d5a1acc006834f001e322c0c4806b09be34446a18d93197e015c19e80c1148a290c6c681a9065214a20d4cd43197e030403586b30d6230d40bb884f02b202bc488890d0a4a181429581a8948732fc6c9818900d61a8c92986d101362a8c521870f02722024524c737034529166a18cbf067a1ab4359834f0d4634b44b0c2eb1481137e00689610eda050a194c05700ea1a8c0578431045608c4126914f040233b20a1c6ad0d6600341a7800f0286137c063803f03de190c31d8329125b458c2d844df800a30445f2908318160cf43688aa282871ab4359834f0d6205dc26f86b30d6205dc5228cd11996138449681430246474226fc6990d460cf452484df17aa30ec47dc159120e23ec48882e9121929266d98c3f09c2056448343298d5a1acc1a786b10a8e0ca46688ccb09c20d72194c33d22ee36841948db2948b00146088be51946302a4b0c6ad0d660d3c26f876d1a99213e03a86b30d5e1a8c8a9822a8d9f00143518c1117de2f942f182eb1791003e00786a3051a01d411781bb001a1b3c6888d43040233a2367c00d001e0a3489986af0d6601d414686a3045608bc0dd8269000a1b3c21f80b1018e213c5f946cf8d5a1acc1a786cf109e031c21e80b0909f00148e08bec8d9f001435886ad0d462fcc6598d4d018e138405884330a8e351c2988a9b14ba0c6c5b8400fa502003a0f7c3cf00c9003e006800f1a5a0bac6a186b30d5a0d3c65f833d14921a8c51b8a4303de3632007c00f086614a436746ff8e2a026a367c6ad0d6600341a7821b1a7a1384367811d1acd17866a684df89c207c210dc0050d462fbc5f98be521060bac427400f801e33f4175800d1a021acc35686a3069e32b419e8a3709c2292468d419f884246e20a1c6b30d5a0d2c0f8400f801a003c64586b30d5a0d3c0cf8a49018e015c0c4806b07f60bac0d985e10e22202c3968747043608c48ca84df02aa050c09f80dd0dfd178628e8d471986367406092468a3b108404d80c5018632ca26fc0c723310fee35686b10a8e349c6578d331a5e0cf4194c4e10a622a6a0cfc6ad0d6600341a786b102ee292435986af04ca1ac435686a30a8e319c1758c1709c223f452e8a3712c201f40d08c1c801f00145f782eb14922962006c6a3001a0294055800f193e4a0492f8777045e306400b800517c6103c2068c9d21023282007c00d0156029400286a3001e2fec685819f1a5648941178ce518de08146bd419f801e32348fa8d7d09be003468592051ade00145fd817d013e178c194819f19c60fec1e7840b00ae00145fd806b186602dc04d871110161d1c032821d008608dc67243fb801a003c6858d6f191a35f42f191f509be481402b800517f601ac0be809f014a0d7c04d871110161d1c10e82310bc200fc0444329813e066c437400f801e34445e9800f000a2914600400f991a003405580a50c8618ec3518329001e08bc01283fb0a3a134a1fdc00f0eee085c19483fb059e34542069262801f00340078329191a027c2698a55079e102c26986b30d621a8c0bb8a6305d62f3c2f191ff120228fc3ad91d094ab1a8c6128c7905d633745e7400f8652003a28ecc6f0b6241f2194cc8d001a02ac05286a30336325465383cf2326147400b803f045e0ca228ec09f00c90ca63518cb705d60ca428e927111fa295466843298d4613841948ccb1876178c0ac8900996f34e46148caf24d634ca653c0050d661ac4608908318162f949388bef0eee05dc651d26b17b53256006819b191a027c05586b30d5a325408e834d05591c2e27092710e15325635686b10a8e001460890831816301c5f28c938da214c45b84c8da502) (ReplayFast.packedGroup 6 0x44424e91431b19026e007815b244e04dc35686b3069e003404d8329024604a40a78055031a054c055809f032e019417382c9188a331c66580d7093a08b2164c6ad0d6215140c682c901820cf416842e7884e1c1a168c05500de01cc35181f102a205548a242c98d46352c6a6849d0a5e2a4452b831b169507c601081f682a7003400786ad0d660d3c91381370136053c0c68055065201cc35886a3227e054c0bd80d5018e019416481f105a208b608887270fd21c541e7822c85a3331c24e914319950b2620f80b105220f3c16441f1801a44fc0aa800f0d5a1acc1a79227026e026c0a7818d00aa01bc0f880c1067a45120f8c00d06521acc358913f02f6031c03286a300e6054c010800f244e352c82e84dd2276450c6a6414f80de003c91381370d5a1acc1a7800d225e31ac63b833d03e2053c9458c4083e3489c43d928b1469026e037912f000a2fcc8d48be117ca01540c6833d05a22f7c06b82e7032e302c213809b0e1e1c4c40487f90e6e1c940d581110a1a07c2173c005225e2f8402a806f227e05540d1873d0fd21c5404d841f084e14a460542d1800a2fbc5f98bc10d661a6435786a323da038c5ed826520ca08d4901896b032e25cc4af85dd0bca0b9c605415b801e00348978135000a056c1fa920b17f635bc6858cb91a7e0604194812300de03041378c5901ae04a46ba840b227e065c6bb82d1093312743ab440b8d6235d465c8d0b04de00145fd818102b61acc1fdc15502f6031c032819f079e35c20cfc0c100de067c29991490e1d0fd6006912f185a003400786ad0d660d3c0f8813507ee0a7a116c06f0a3a026c6a380c11985053e8978c6b18ee060c060833d01361c3c40487370356068c642852f02aa321c0cb913e801f003c006814f1ade04d49138d2b053e310c2f180211afa496c832414f801e0a0c913800d0d661ab4357822d069a053c378835f84ce0d5606482ac845b003c0068135053e310c012835f20f600340078c43004241940cb912f026a0a7c1af809f025205f405686a300e6054435886ad0a8e08b465f8c811b163634297849d14ae0c9c5a5422d82aa0a0c913912f178a176451a8055055a0cec1aa82c900de08b48a2435f801e489c0028c0117de4a2c2f18c1086ab32bc2f18cd0845b08b40618c5285ab008c1cb42cd8d4646da0a1c00517f1003e006800f1ade00145fd80730d661ac435181430eee0a04117802102a205ec0918d56828701bc65c813524160604685912f02b60a7c1aa8d2b0bc617742f28d7d0f6e35c41af842101361c4c3fc87251aae06040028bfb17a21a64091812918b235d406b8111059a0b5424c927681270fdc0f8400f801a003c06680730d661ac435180930eee0a04117802102a205ec3ad82ac8127003404981428653010403986b30d621a8c526421b819a458a0a1c135053e44bc61b4093850e00340078135053e01cc35986b10d46024c3bb822f004205440bd875b024607c41fb8d5a812700340a1912f185a003c04980cd007e01943db8287225e184c8fe83e104360b3c68a84071a1d0b4e0ec906c8437320c2038c7e8127003c06682870d661abc0494143828600320adc05500ae31c20a1d221010f02b4919400fa25e134a006c00f001a489c945925e801f003c6b7800d244e34ac9458d7d0bc600145fd86b30d621a8c5398b7f0272355c3708942801f1ab4359800f069e003491386a3010e350c65f8d2d067a2582043c00d001e1ab4359834f010e050c10d82d305d6056c1948071010e0bac0ad80cf244e1acc31a86430d5e420403283e70b0e0fd4130808887eb06e40f443298d66489c357826505d6033c31a86430d46420403283e70b0e0ca466e86b30d5e09943518d5519a2469c8a043298372079a169c0cf0d5a1acc1a792271a4e34e4657833d079e102c6578bcd0d661ac434c86a302ee23ec61442c9884210a46d0421b801a003c35686b3069e021c913814305920bac0ad821b05a60ba604f80a30a510b4e91386ad0d660d3c10d86b118e50b2634c86a31a4e34e45e68caf067a2ae45598aa105d2290210dc3fb0e160bac6a68ccb067a0ca20adc6a3008200fc8c791d111fa0fdc4804143a5160032043d227000a2fcc10d92150d9d003e0068005010e2fec1648087001a00145fd815b001d021e0068005010e3004164800f010e0014600815b0019021e043800f001a050c0ad82c9819a0a0c91386b30d5e0aa43788c4f04cd08b68958cd082b7033414186b30d621ab41568c7b0699050e0028c11000a489c0a14087801e003414191e2801f00349138005001e2fec6b78d2b019a4a2c6be85e310dd003e0069227001e363469682eb010e364c368910f001a489c6968cbf000a300435986b10d5e313c3788c3502ee099c6748159046e23aa043cd8d197e1ac435686a30f6e151c6c4910f0a62297428b8a56801f00340078ca7019a45ec141922722e61acc35786f1010e313c049c2670551021e0ad80871996030c210809282b736743858d2e81271ab4358854724961a8c04980871b6634cc17585e3036221cc3aa8220810f1ab4358854709c21c2c69c8c93195d003e0068283244e1edc00780cd010e0ab2049c6a319ae33d465582eb09c21c7a043c6b30de2033414192270d621abc30b82a90152099c01f875b02ea021a007c00517de0bac52c400d801e))))) (q (q (q (ReplayFast.packedGroup 6 0x2f3602681e89797057c03f4bc98cb607a22a4c50702f5150e2a486b90a852f1e14282a8978b03345e0c04521112de615480af08a12a6e04f82a88b57008c07280e70752169e2d385ab0c9d29be28486c894c70db41b5864e94b301b413b914c94ab0a141a28a3e949b02bc2294a45885e0e8a521c25901111f4606487d0947f03441564a37878e0e8a51ac4230eb5271e0cc80b0854b0d1415249738b0617524b5c707088d1f4612a87d092c343bc19f495f808e0222197c199050a0d14197492d850e0a92486d1590e72068a480c34511fb0a1415648fb865a02c243dc285033a2f5a439c19d102d21be0708114909f16441d1481da3461ce240dc4ff0d55206621d83a8902f0a4c84d481588760e9a409c361102310ec1d0480f819e4252406c42f0741202e1608809a1f21df419f48018a6606923fcc3c707411fde2ce83a884bb10bc227425b84ba096c36447f586c20e423f8c02507251fbe297849d034a466c08847ed8eb6451a3f5c47701f51fa60ce85208fc703ec003c0070d9d1f7e1b083a88fbb1b843ac47d9885e0ea2131c03f22b9097e13186c504bd1f4e1b083c707291f4602480888f97429c2bb4631893e1cc431847c980921f0e065915c8f83032c04447bd86c20e521b3c36706ca193a3dbc04904ba02223d9c15522b91ec616c87afa1da1d623d4c6ed0e8e14d237cc69b0df11e7e036921e8f3b108c92b43fd80de0ff23c9c69b23411e4603492228f1f196484e478d8d4642f23c5c6a123d51e2600290828f0b1a6c878405f80a6017a2f6c69d0bd917ae34e85ea8bd31a742f445e78d3a179a276c69f09d913a634f84e889cb1a7c27245758ca615d22bbc6530aed04fe035813e843b01b410e414180d605020a2c06b028901fe034807e8223015408842c58cae0b12161c65705850b1e32b82c688ff195423f447d8caa11f223dc65508f50b0632b82c0844301b4110467b8ca219ea369c69b0da50bbe35082ee89d71a7c27544e78d3e139a3c1c69f20cd0bd635082f485e71a8417942f18d420bc233fc6510cfd11e632a84788dab1a6c36a45798ca615e22b8c6530ae115ce32985728ef320043fa477790021f723bac8010f5d1da640087688ee320043e846eb90221baa3b1c8110f1d1d3e408874e8e3b1fe438e475b901248da3aac7850f051d4e3c287748ea31e143b1474b8f0a1d4a3a1c7850e851cd63c287348e8f1f2c3e4473d8f961ef2398c7cb0f611cb63e587a88e571f2c3c947278fde1f8a392c7ef0fbd1c7e3f787908e2b1fbc3c447138fde1f4a370c81d0dc11c4640e87d88e1f1de43f6470b8ef21eca383c7790f391c163e187ea88cb1fa423246ef8fd21cf2365c80b0d951aae40c86aa8ddb205c35546eb901e1aaa374c8150d551b8e40986aa8c631fdc31846e18fe218c2232c79f08c9004637680108d9f1bac00846cb8dc6004234bc50921cd056e0bf815a8d2b10bc6c346938cae47da348c69f24391a3e34d91f88c0b19d487f45e18cb21a5a2eec659212d176632c90988baf033c83c408d80e20232044c0710111162632d8588880701dc201422f80ea08ba113c075044d08a603a82288b1f01d483743038d460c0a2c6c6590d1d124632e8490810b01c404245878cb6161a2c5c65b0b1d147632d858a8a37196c2c644978cba125a249c65d0925123e32e848e892b197424a44e38cb21a4226fc6590d29137632c869286131a8c18443058d460c12180c6a30601136e039905e829b01cc0a6415180e60542007c3ed001d134e00286e889330da4850440b8086422a1fdc0cf22f90fd60028c1086bb00146054351800a301a1a4c00518010ca60028bfe85cf00145f942d1800a2fba166c00517d90b260028be8845b00145f2421f800a2f820b9c00517c505c60028c0e82b701ac06c8157027d054e3af814f8fde1d4209bc1730d8e05c2049c06b028a08843a58730810f0d4435d8348801f0034922800d222e0a143518339015a021c8968617014a0b3400b806f02fa06640ce92250eee08c400781530b2a024c1ae400f800a003c5f04093801a0a143518339033a459c09b408782b6024c0a7800d22ce0a1435183390332050c01f819d222e0194043859502a62de40f989c7224a0f9468a41538c8618ec496414f82b60a7c00682850d46053a049c15b053e003414286a3067206748b386b30d621ab40bb8093043e2e0c49491d102a604942a286ca843f00343518339033a087a049c0052106024a043c00d050a1a8c043833882b700348b382850d460ce40568d290bc6185c8b241539996056461d414f867206748b3821e826f087c64c409b8ef21e32049c00517ca0a7c35986b102ee2f6c0ac8928801f00145f18be521062fa45ed80dd006a056405b807f02821c14404872a801b026c6ad800d001e026c09a829f0d5a1acc1a580931aad026e007800d026a00140ad9227026e026c9058bfb1ade32e469f80550302048c03780c118b2035c0948d75029e065c6bb82e70931053e0068135241632e40078d3f1ade00145fd83290302015491381370d661ac41fd913e81371ab4359800f069e003489780050d62026c6008d43197e320409180c1067a04a46c5814f032e36342a2849d0a5e2a420a7cd8b225e320462d80d7000a300402a8329197e473c35986b1227e05540bd81a3018e1cec03287f90e4a) (ReplayFast.packedGroup 6 0x155c838453980ce14e446a482983ae15e229cc539105620b442c882b068e02a40528073112e148441448599056225c44c850f114120be13a875a905720ac29cc313068e1b6c29c482b868e02a405380a500e6148419c882b1e123fe41938d7b027220e2415c82b1146144c458482b8a1a145c45f482982723c2211dc01d03ed01ee66b853680cf36441a3884d00ce01ec41a88ad0ca2029c0388075003a01cc27b813905721a8477f8e5f1da608ec355875305e20b3c0fb8ef88a73029c0528339069908fe3968478847313fc5f6407b9cda22da033c84d00e201cc0338239047e0c4c03d423f909a019c41784f10ca21a8411f910321ae20c4416832587ee413211fc5f5106108e62958325068e199c32886a100e201d441584f9096620a486e87fd21f21bac349823f047239f2192c2b90ca21a840388073062605dc09b84ef01e2216416187511cc10c8e038807300f714240bb40679b220d1c426866709fa1944350807700e2019c03a80730bf61bb437587470ffa4374256889d057213f410c8d331dfe3b6473e8fcb064a0c8c03d81591a4e10842138538868f351c6c882e111aa217443c8347109912261618751100e43721a3cea7014e00740fb8345068e0c4403880750cce34f446285fd119e099c0e688650d26122432d86c90ea220d42848507100e224462c88b6891302a404e81551aaa356c45681390d9212242828453116e0fdc6be48c5868a34f4188807100ea00744628bcd1da2099a69ec07100e604dc41a8d871a7a0bac6c64ed18cce17bc4678ed103b22192768c5510b7e41b2753c3111d4701c403a826504be17f46b84e9f897a123a74ec5731d371c4c3af4e9585660b0a42ec85d10f139b61898d4c82f303c40bc4e6b9d42056471d4d938b7e23126c6c07100e6363469e485fa14a1a4a42ec2e111aa217411880a7013a364c154885e9cbb1ff487c86929b3b15442b94d8780ea361c6ce815902ba3a8a6cecd8700e201d471f81571cd5351e05380a500ee0ce4006485f915a20d4038807500e604e403e8d9d1cba08cc72d485d862601c40398d4d026e05dc078810509de216490387510d42194473048598d42194442f885910ba17ec6a34e618bf61aaa72ac3f709c936de22e847a9b6713ec3714daf88f636ae1618da18ea21eaa6cec07100ea01cc72b8ef5046a3bda6c9c013003a078a6c6cd8d059e3a54768815f1ca93646052801b0229363603880731dd23a6c0af8e589b172f241334d898dd21c4c2b84d8780e201d40398e5b1dd6057c74e4d7d80ee01cc78a8eef0a663c4a6bdc327116135de1328d75814e02741564d71802600740f44d6f919e17d44264d338d4234ca69ec07100e634e669e8d391d4e05747364d6da34a1d9a6b5d0d1104134f669e8eec9a7f1d4469f4d6788160d4a6adc01b0026042a6abc2b521bd355600d80130cba042a6a8c50f09cd353603880730a0e05da6a5c0a7013a0aa26a3c4b308ba309661286e29a8731c423c4d3f900e19ea69ece9f02be398269cc15702b23912698c2831a6134de02580889a6717d410c9103236a0bba0e4c1c70392193a698c1b903f134be3e0831522b934ae2938d29813e114a51bc361146d349e06e87569a4701bc213875a9a3f084c7d34d1b86d60ea268acd15208214c47a24d158a5a14cc7a34d11819209240444d0f8cd21b52685c43d074d3406217845099fb3a3c0198ebe99f3479c3fd4cf5a0d619ea676c5510aed33a666a80b100e642e2672c40d19c7101c7234cdd87ee40aa5aaca6520a90b7e5aa84e685af0b5c31182de8e1b08d403f870d24211c26384807e99af1d1c37647eb80761faa66ac075051602c238dc3b508ee1c6c02f4cd181ae037471b471b8e3603ea3abc0550ead332e0c3813f24860442663c0510b0607a2661c051004d32fe05180a10c2d32e613681b10466087265bc0af014607e400b80649967064c657c0e9022931e621a8c78866b065417e8334855f187c36942a7855e02841534cada19a1dfa655c5450a8e132c2284ca7945a328e2df8a1c90f721ec1a94ca1880e14d264fc4cd0bc10e66282839890f721ec2a54c9d862e0d3264dc54f0ae5326622d84a508f5325622d8c94992f1d1c4124c95894a1a3c23d8c938f4a2082647c4cd191b141c2a24c8b8db61b22643c505091d32162478c838c92161a640c28b066d31fe065845298f71b6c17084dc98f30da41d143998a9615141a9887b06990e3e1c78019073131de2c6863d0b1131ce1598751058131c639686ec98d717c45f74c678f461f3c2b8862b08f113b628b84ec98b70c6c1794c5989664372629c387092d313e159832105b5311637487270bd531063b990cd240d30fe2548c2d08f530ee18b8302986f1e8c28987c50a6930d61b8848e98670e1c86244e98a1e13a2616c72d100a4372612c7a508f5307633090dc866b0a2c19a4c198ffa437260bc5610abe009a5f4c4fd17d1304618686c897bf13cc5ef4c0f9ad60d02605c1050921301e07b8162980312a45f64bff8e4e1ba25fdc6ab0c3a43725fcca650cf10bd615a82f497e706ec1144bef80de01b45f04bed94ca43725f4c06b00d206840b04be58d222f8e3dc87ff21b92f862a885ea97bf11742754bdb85160bf48f94bd580de10a43ad4bd3802a078a5e8c361078a0e8240ec1a3103a01fa5e7c04b22b9)) (q (ReplayFast.packedGroup 6 0x48ae9158b8ea4d716fc50d5269815e0cda933c5f10dd5498e159845f20e1489e22e9226a4c30b8c095525f8d3a15442f8925ba14e15ca92cc2b31e2946664319199118530463518c10a4af19945af525596d6494e2568b38a49b145c272524b992e14d2923c0ad066d49162898b3499170c446454c35894630d2921c4b7095e2d127e5cfcb0b1545a63329168a47f0a04117523d819e019291cc0f1058548de22d8778a46b0c5c16c52338cb21b64364522f895a2be25f0c5f117c148ae2528b50a45319b419086d4a44f1a742ab86630fe6480a6abc6a10cae355a912c72d0fa92f8e33084b317c647828d6d1ad1041488e25484b5159d488625484b515a1487e25a8adea43b064c074814ca43343748c2c7fd21f21e8c8c252159b4211ea905c1cd240b0dc428d519f8d36467a901c7fd0cf547e65de8b810d3647e2900c7fd0cfd31163158c44a3ff41345b151fd81ee24fa84cc5c5213147ee638847ca3f341cc8f051f78eb20b028fac60315d147b63018b94a3d7180c59251e78a1e144c57a51e58c06288a55dc4ad096e2aea8f1cf470ff9478622e889ca3b711745ef90d908f1476628b8b42a3a3143c67c51cf8a263baa169c5bf05a530fe22d8c3ea38700640f451bfa26604c2870c2a304d1322e32c8c8a85eb0bd487086928bdb155c30185ec94b70c6c52d51bd8eea127a8ddc379218146e62d885c9074130fe07b8c3ea36f17242d84c3f8cca30fa82fd05f20a946d63d587511d29303e6079054a367078428d51ad8ffe1b5a4a3c94701ee2cba8d3d0cd05854686328865513e5467e37587fd0dad46762528b5c988b1a74622519b8ffa19e28c0c6532301466632b9180a32b01940954ad3896212cc2528ad2a2eb33346d685311b3d33268ba852d0a6633228c9c5f1163d464618b834ea3031a742f89180a31f288c3018a2ea30b11ec8c1c62f058546062a88c44a2ff1a6c8bec66117d945ee532867ea2ef12cc2528a00a2eb33142988da2a2e70b8c6af51718d361a745155169895a2fb28b2ca1d1b1717c451348a98a0622a23f7c1850fdd29660c48a58811b011c046470d8d7a362a05cc0b90e19458605d81a49a5710c469545ab887a16aa895c5f12255205e0388816828b062c0a24cd78be2335a8afc0d11a01332e06e8cca979700cc5e544ed88be13b2274c4f109d11e7e13b879e8f3b030c3ce43fd88520ff23c8c02b0f213a7e2828e9ea2a7070c0fd4525832e14928a8c197029933b62f88cec8c370b8430d514f86421e1264cc4f9193134be0658d2e9487032c521513d80d601bc8bf41518d460544011913d015a10140ca800ca29b065c0775149832e136a2c7c2890b1d451e035806d05e92fbe4668bef10c5451621f828d01612fbe32b8bef0d3a17bc42586e900d201b40a781d504852ffe21d8bd097df1a742f785fd11862ffc5f751418dd21c7c20c513f8b6e075c2fc8c9aa2770a0c0fe5139804200540f45137837207ea89ac2c10c5e11e2899c86f0265102621c8408a25b0134085512b86f633b2893c5f30bee2ea2892c505092144860688542a22f0334156510fa172091c3c64817818e205a883c03f07ce441a131c0c704c5079e0dd81e6a1ff193c1b38565004d43c619c8337061642e2862c59d1b1903be07789b88a4b10dc29246138c2623640ec88e08c2707540eb88f28c2318440578612a17b17dc2b850b389e6117423c50a18cba1964268509d82be207605b881c8e5f1c74397509b8c92125284cc55d0b0d425e187814ca12b1d4416350898cca4372841c67b21f60b0a840c5f903ba0b1c83cce9b0af133e667c86d6a0df34fc74a46e78dce0b42007c00f069136de2798db6a0cf080c7b6505f8ffa43e474a505d8a7e04b2820c5510be215ca701c55d0b1137d67018df49f9717542e9855d0a353f262c18bcc9e8f43e41634f458cc21b4a693c1871a4d3c563fe8f13a1f20b02784c1dd0bf215e2414c5f9105119be22d866e9dff17f43644ef588b611e2405c2b310151f763ee82c09ddf3a6c1604eed86160d32775c3210f0a3ba619f8ed98eaa209a701c2011c053b4e185834e9da3081c1018f5a9b171b046c54ea78c9219340e54e7d861a0c0a730c921095a24ba72fc509091d36be00c801f004a414c2494d91a1560e8a6c6c43d074535f61b184049af744040fb414589c20512386c26d0e19356e02a818f24191eee07681148f6b1c9c3dd41618f6a05826aac6a306161b22468c5f711a1351e36e90b28fb31f641f54d3d88ce0e4a699c62d0589335e1bc8c958aa215c262cc6210c4636ba4afc5070a8d23461bb85bd0ae1231631584710aed22fe27c8c9491631b14361817712be05d2416c55d105922a62fd807d11431ba438f841c913b13c428784e491330e0c1c5802685ab005416a489786420d0242ec04b0119214e32b885e90933e347cf85e31f51210e33a88398db6138a418c6e3219a0b0230dc6db098e137229cc07100e604da033c879068e14e436e80671062133426e88490152029c05286751086186c19c88530c060c9c7fd4831868e39b405380a500ea21744188219067220e41938fc890bb0d1c05480a500e6217409c85291e12225c10c889d0a2e234244bc07500e63bfa42ec3471af6217410c88a890bb029c052807506723f2242cc4cd09b9019e03388d4905b171c2c3482b8ce2) (q (ReplayFast.packedGroup 6 0x4dc62f985fb12ad4dbe1ba92bea6db1174834536b802e00941c853698d3e1a745b5536789f613d45824abd89f62af2992c3f717c52fb634e93248c472fec3a882c10c52188c5f64d5188ba3542993d3270bf6269a9b2cb290bea26129b1c69f0d3a2c229b0c2b30cce0b6299ac64b0ac24c1a97cc29b067d2c068e2812a95c3116c6a14ad380e64d4a55dcae115a62aec58051db89e6476a90fd34906012b8697c921f15c14be657b8b19095e2af2570cae1094e2d22580cb0109562b1a502c66125f12806289850f167512265028387089a122428f93351429278e4f184b7095628024f1c9e313b712b44ed535f941a12b44fb4a05a62a12244508a05145a122433384fb22e24c749804a05a2e24c745029305142d4d762868a00a66b4d6c85d8a0b144e27841fb9334a6b74d6c507850d14054d6e289850f13ed4d664ff8a0b064a289a9abc5c313c14d562dc8a22a2f719448bd535386060c1403a9348a6a34d0c9a7c2b321bd4d36039807506094d2e9a590210a663cfa9a5c52f0a5a3cea79ecf3d203e14c4812534985760af4013534782f6031c09641cb8ac2072a86fc65721bd4d161878696a6871a7c34e8b80a683143483a4bfb900e2fea99ec0fb22360692994d10321ae41a25b8c4c705c2424a244c48916e2439e5dd85f513852dc6244932916e2439c5c353158a124c52873c30f0cae2d8c34f910321ae1424348813521cd4c6e0e682c695ab12b425b8ad49143142498d4489a63a1224994865711424cf41c39341167612ac56d534189f61a6c3768747070e4cfc29a851316754cfe2218adaa67b195c8c1c30f26752286244932909f62dfc1c383710d36195c284830f0a1e1aac881875121ae4cdc450807902ee05ec09a80f12306139a99bc44315d9122698e8488a58317cc2fd89bc89134cdc24493290d36195c5bf8b8509f61aac8818b3b0ea2418428992c116f615742e292770a394cde24493290cae0c3c99b933b87ee17aa99bc4f10d36195c88190d720c24cda99cc5c509bd4cde284830f17722d6c348868f026a0c5c181864d098e123a244c489263b17cc98e4489a652122432b84fb167612b48bf5335888640f2997c509020a131424b44898a1e13c434d86570a120c3c35591030f261d4486b831709111e0e082817a891313c424492390c9a4cbc3c1523988b218bc91c53338cca12bc9375329a6522e82998c2b105814cbe09a8302a6534ca45b6532d8c7e12042c64ee99dd21b52995c1d5058136462b0855d1b214ca65cc93270cae1a6c1fb84f522062d1c86b924ca64f17d44d452f58b62227621e83a08e4f48a41908ee88bd713c434e910321ae1ba4393850f09d2227409a862b0c4217ac37c821725e947fe8ff8b86a47348e424a524d88be493298ac4c726294c9634d869f170505e632b86e30dd243340a782c5048601e40bc5323899e1772990c1d525254c7e333926ea57f1a7c95f514180fa450298ec5fb1375495e33092568913125424780f10946122298dc4a32629469e332926e8913469c30e862909114c6636b8f13a0da1ff43168f12a62f188c7774085808e021298ac105092d2b3e25684b7159d4c4e2fc930aa48b143c922531186421a3a987c4f509f62dba986d04d16c94c2e0ee92e2a613145c2878b48940b13d45025307a1720c0c1458228a34f19448d353058ca22d525b8c4fb16e14c0e1598488a60319445f64b7189ea2dc297fc4430a694bf67d082071c154bee27a8b66a5f3198c3328b5897f319445fc52f7826a4bd618b8304a5d743343b882c525d615da979d06b0cf14bc60278392a5df03c474a51a7a4de1b8c31191a6a5db12bc4fc52eb86e203c424a52e989f6140c49752e78342225a478c4fb0a0623c2972c50f0f7220842748c3ba1fa04d461d52e38cae31ca970c32120ed4b7e14d9076a5bb13d4587526389e2498a379c6f30cf54b6e8268b0090170c844054cf58be233d464a52d988be2c0296bd04d13c94b562fc86eaa5a7325411fc23f0fa94b4622d8b3ca59f05ac13352cda14e3252828d2cb0caa2e0c51589bf177a2e7434f85f903ba12cc82852b58ea24ad2965c4f309f22daa964c5f706f6350a963c4b106f211e2962c50f1f094b0e2fa86eca583180c33486d2a57f11746a152bd856630663f98c18a5770dec63352b98a2e2d0295bc1d720d94ad631182c0a56713cc27c8b70a56312a45a552af89663092956c1dd24bd4aae32b88309b5736ac23f52a98d861adc2668544a54f144c3695215894e116c90a52a5856619c437049558be217d44aa52a3a45e2c42398c7310cd64a8622d929f8a26127a8dad1b519314a7622d929ba42a3a526a1c6551a854a662a8869d0caa0acc33692930ebe1d6438986e108de33b294bc1dd24b3496482a4f1583ba0acc78a90dc852b0acc14a529583ba4a4e15982c0a52311dc6765095a12a1aaa73dc1f31cf54a26374872725114a3e25484b316814a360ee82c6a513155c30185e698e731cc35552878a622e2a942c5f70bf626ba941c4b3243303dc90c491789fe140c27d8916a4ff01248ae5277856649da93cc7d50fae1d443969279058949f614b8260a433316490c527b89661a7432a8beca4f318bc23e50fba1f619e293bc1cd058149d62548920a4e71d843a8872d0d56189c23e527181ee460c23e526f8cae2fb2638cc7108fd) (ReplayFast.packedGroup 6 0x440c41590d7174e1a4433a807b0c362c8a14ac1d113a62a6448684fb152a0a5494282950d36194c36d830f0dd61b8c40f90cd167e143c55a878495471a6c375881f0a1e1e1418b910321ae1b6c3488aa3026a01d4867828105c20d2a59fd29513390a56329869b0be21b8c2a8830f167e17ac0d48aff08ba0a5259fd0cd0aa2194c8d0869b197a2c2a0bcc1dd056605e2486ca9913a607444868a958a122a52486c2e5161e2fb4329833b02aa418c88190d7121a2e0c5af8b2d0d22143403d490d8ca62c3c3718551246e2cfc966845d20e901ee37187a50dd61f142528c9900f614d40ad817f01862432966cb0308be1de615986730ef12c3e27c84f1161d48de2a886530dc62cfc853c50d16c52cfe59f8b0f197b0acc33992369533274c0e88a9926b613ec33686530db60c3c8318bbd8df22ad618b8cbc9533194c5018a2b141e4d6c22f9074952b186c31f929e8bd307644ae42af855e17a24e9c1d113a613ec8318bed15562a5455a92451532195c50e4ab5975a2d4c510845f0a1a195c83a4a9596ee2cd4922866b140e195c19086f893a7074455a84f10ca6418c5f689d3152a143c54cc6eb103e453a54ac4f10ca62fb488190d7152a26fc1928996952b13c43298bed2206435c3558751177a4a5451541a989e2440c86b86eb103e19ac3478691214e06a24e9c65317da0c3c54c89d3267625ba4e9c4f10ca60c3c99d86eb0d56440c4e98a95103e1d4486b81dd0d1e1a4418b813526620c0a853c317026a0ac41814ab595424b345c34aa38d224bdc3474a9995322a8c8538ab4a59b28044cf8a0b03ba4b02961c3710aed4b068a790e3a1c64a4a94fc105098e1242784c603136d1d2e34e92cc8487077478482430e961f5a92fc4f909e22c1a4f3c4f909e2279a8ffc69f0d3a26728fcc1dd23cf3bbc6ce51e18d3e1a745b95073a0e61a428cec1f30b2d1ed63da85e6a2ff11f49128c94a2570774418441787ee105a853c45f26810fce159845f07e5418e2f992849903298c1d44c378ca6497a5f2c69d0caa429c8954aef86f64b4a56cc69d258527de86e90630da912263328be4889f02b422741d18912074450a87a713e219548b8931d2206435c9ac478d8ca245fa398c437235d12c686b84e683b712c461b90c083a312240e889f70f4e46740ed8c810bb22fb43988135263a1e32398cbed0cae1cc49b28b092206435c9b3473197da195c3988ad90bf6439c4bc8d5106ea12c43dc87a521652b6688190d71aa24dbc577473197da195c5c18ad9263a12c43768731167132065f684890f4e076c32b830f0be6440c35590d70f5a1d448f38c8107ee41348f09321132d32068d084a508b63204335929ea3434c844c545d9899e0b842ec519d83a2076c24487a70b960c3c98e8bed233a195c8f391a115b64cec57951a1896246828f3cb3126762c2a8d0c4430cae1aac3a886eb0f8a14d48d08375257e350c4cf862f265546868f38b30a33b2ca4576936f16fd41c625884a515a13286990897a988b2bfc2558ac49657110c562478d8cae1aac3a8830f266a1e3415890df058203c40e693730b1127de5f681db0cae12244fb931d0f4e1aac3a88b2b188a320699089a2988b2cac32b8bed263a1bb439e8bbd87ee47fa595cbed263a2cac4cf8b4983aa4b8a595c657263a460a3c6d335260e1e3400b80250722147258cc8990b0d2c1685c8c81060527de98e81db0cae12245f687a70dd62eec40f89f7229e2aca4fbc50f16fd076e993865709122e6434e81db0d561d444d5d321135122ee375881f0da522e621b84048ab70dd486041db89fe2c5a0e8c4890f4e07448d0937103b6283424489e722e230044fb41db891207440ed89f3142e468422e8a2926ba41d20edc1d1091246840ed917109121e9c2ad88b922e24dc483848b9a6e20fdc376873d25ad156e9b8917109121e9c83889ee8ab304d40ba41db89121e9c4f4937122e230044fc41d18ab62e149a192c10cae12243d386ed0e562c1422e8b19165607441fb90750a5a105c23b935083a312243d39343160a2c64595845d0cae4b0437190cd0dda1cf40aa82e5117622e44d5907525260acc0ed81d121be2d2424d8558965746745cd4b19960a12243d3865726864b04376873d16322e7c1fb91e126192c6695f93430dda1d1c5cd8bbd23f2143c6504b0589121e9c9a1865725821bb439e8b1916560fdc96d455b8ab612243d3931d160a311425993750d3a4c7a9bad31d0cae26741598bfb0ea24caa905c6b70b1531162448b0a960b4da42448b050cae3004599455ba416156c259869f0cae12243d38c4520e31b8c3ff84b320a941a62ae851c988b1a7c622455b97324c9c34f865709121e9c6008667131a195c34f8c010dda1cf422e906900d61b8c866910321da05541728ccb056641c416090df05ba156c0ed80570ab130063328c00a417482c24493650d3e195c3d3937907ee4dd49bb8988a6f31a7c32b898326ef0acc37190cd26554dd632b830f0bd54d9e3488afc8ab31a7c83a877920d2062c2ac80d9027d482e2448b168f4f13fc9b3471f8e3e1e9a622c5ef0cce482a616c6671859106e1fb8417083614b411b8c4509c9145628a881ca6df12c49b7520b88ba195c15990dd0ffa43e43d187f3058242cc2a6920a985b30b4859413f827e45ac36750c7a18e43729b9c6c302e9)))) (q (q (ReplayFast.packedGroup 6 0x25542aa89808ee303d40e8813f0aa6188c922869d0d2e4c7c330830f13d627ec22d89e28d2f4c7c50346238d3a26d42fa93048aab263c4cd845b17c6176c54c4553a51e48ba1f9c2b30ee24c7a1bed34508b204d454a41798ca245a209fc1d1197a03d603d81790c9a0ac415d82bd01ea04fc5098b9b134e07741608751100e0df428486671166496433d84a30b7a1244247877915b90df607a813f1426269c2fc8b15173a1a6c965930a827f05e4326813f0a120a541f9837d0aa21a7407a8653252e266454c845f13190fce1be80f512a61a5c50c437d80f603d45cf413f827e283407a8622827f283407a89530cce27f207ac1790c9a03d4284813f052b128c605413f852a04fc1be83f309e24a5c4ce43f382f204fc1be82b103a2418c3298bfb0ea20b040ee91ff263d0df609f80f50a120a540bc864d00f643044de9343170213c41f9413f852a194c03d8a2912ae17e45159171141213c48be40f5852a283407a84b313de274c59689830d3613ec98540f5941a0a5492b865302aa0b943ee883117da22844ce89bf108e21144c1845d0a1e2a6486e85530aaa1ff43fd87a30ede4184859847b1aa243f41be80f5027d22865f69312906313e478a8982827f062409f47dd852a27bc27c8a0d12ae17e40e8926b156a41523b8c4a30ee212423bcc1090702009a14ac2950be2228441887dd12a2279c2a885f10d3a1de44cb845f177925464c589a3095a30d23eec69d0cce1f72418c8a102f20a542a885f10d3a0ac4418897f0ef241444c448318be21a7432981dd1062199c57a8f14914305e414a85510d3a0ac4329807b061e199c9ad89a112a2253c450845f183126864d0829500f60c3c56c866726be2a8a4f3c4ad141e265a4d0c2950d3a01ec59f89e722550a5603d8be50aa217c434e8653052a2654339926313410a5603d8be5141a14242a885f10d3a05e4158864d0ca60774975930f0dc505e60bc829517312a5634e84f526511dc607890de8d234c5c2b942958aa21a740bc82948c473bbc2f8869d0ca62c6c4d686910dc643343b886228ef3198416946978cc22a8a250c517161d106e90484a082f31a5c0bc8a95095a106c3bc84f10d3e4c4c4c846978ef21a5c507c5f10ca6460a34bc5f1152a128c3bc84f10ca6283c284869f061e041434b8491026a11649944a95952a106c3bc817903a213c434f8b551322418c8d34b558ca617e45bb49e3961e4372450c4a3167e278c450851f0a1204141c0838902f6100c3e083f71a2a40f2587c7fd0ff61dbc8308c3b09cd2b66284810502ea04d424489fe93fb15442f88b0e883705e45aa84ad129e27f45aa877920e615442f884f10d3e194c450837115b21b8c395873d0ee2106c2bb507382f22d5403d8b3e96ab1de40bc8653152a255c2fc84f10d3e2d5254ac77902f217c4278869f15291de60bc81d120c6282c3bc8661186a2d7492a4c358cc230d483947dd8aa214243ee50739e2a2672777c5f1186b19845aec55105a52cfe256917713c92bd625684b315e925fe25684b312fd1f760ee85f90ca61f7422c81dd0cce0acc160875f0ea21c4c4038577186a43723bcca0b141e05e498e87790d4e267c333850903ba04145ae8551167e1164317849506e23bbc6764b5d8cce495478a4b3f8ca61f723bcc6670ef247fc4c584ad24dd1de659f92550d3a4c2a1f9c65303ba1b8c3b890cd058e0b04078862d258612520bcd07300f62f941f9813502f10fce278869f2182194c3bc83f323411de6860862b0aa21de45ae51a189e21a7c8d0417980f641cc5f284f10d3e283428490c10ca60c3c85c821702f215448f683f383ba0fcc4ca4179a18205e44de51ed97ca13c434f807b234343043298c72a0e701ec5c2490d8be22432244c4ad091141464d1845d177b194454c895c961f16fc95b4a0f941a194403d8bed161e41cc82885f10d561ba43a88713141e2ef45174a0f9346188c507512b8ca217c45aa5073961e19444c48b2d13ea16fc9564a0d80f607445068bae94634a649714a0d80f62e7c03d89c120e6283415884f900f64304329934322562f92506d07309f201ec860865326860c3c5188a0d1702143c3759103103e435c6a8813506060c5c3c24a0d80f64304518830f14192f9603d8a2c946313e43299343146207746394a0d89f2194c99d8be503ba2832860c5f90be226f2839c07b165d41ae0e88b8c9b3b4c7c4fd4cbd80f62eba311c6530bf2077494692910c452ef625984f90ca6188c37592bf0ade480259fc5f90ca62cfc5bbc1dd0c452cfe8b88b54956b4aec3fe4aa38be2075c2df890c9533199c95e4779a686194c3bc855120e62e023bcc7790dc520c62788830952b194c5aa49d38bf217c44c1490d8cf241ac6ce471f9b4211f22f5c37521821c7c20e4295852a26a203dc07b03a22e3403d85eb17311f7615987dc8d234acc58d42df8cd6117c28b82df21c917ae03d85eb1351186e28b914e8bd7154434e82958ca62db450a8b4703ba0acc22f86730fb906a68f68ba080f7274c0e8830f02aa0b9414a807b143a195c0d48b73169a13c49428aa2835307444e9829505ca055403d8a1d0cda2fb454a85f30cae4914187925f0c360c3c2f586eb103e1b4c2ef81a9169d186e32b86db133617d45de407b97da0cec5a98b77175a26d4510845f0a1a13c42fa86570566) (q (ReplayFast.packedGroup 6 0x1243e04363966a0d8c0064c2d896630b29bec04f091d0bbe19382b905dd4dee22f8e54a6f310fc8ea53758a121252558c6c10d7e05d251ecab1064e28f29b9c18301861c62146c28d045d482633881f324114dbe21783a69faf4dbc7b98fd704023e9a9b7d36f041e08147c8536f9eb608247a748979db2225a9b3c6550a021baa9afc6d9097e163252dca9714b62d8a9aec80d26b700640325359804604529a8d35926a1287e0ea81d7143d4d662dc85bf17494d465d785b717694d162e08bae847708ec0585341805e017a99dc43108a14cd6015807ea663037408853298786152a993d0a317994c661898176a62f07241134d7d886e35f2989c18124454c3e06a814ca61b04c40cd9132999f09c4667511f8786447a985c02b00bd4b7696e9306a613027c0568450a60f1b7428284c10a8a04b4248819b0f754bde36e92ef8a0a4bba975c01525d50bc615c82f0a5df13042a552eb80460e4a4fec025004627f296ec6dd0a0a130496dd1090a954b6602181e903c64b5e2fe8586a5ab1b642a548018186200279ed34b1e794b462ae85c50b114b360e0828903ed423e066908ea59710d41b483a883df03440f75089850e324484242dd80aa015c16e4f13852207f2348cf130c3e1a42789cf130cf51bd637a90889533195c54c52c38946496295fc6b721314af6078912490471c9441152b78ca2140c8cf52018952480460e47af8cda1eba959c4e11df135ae3368d6b0f092eae2f985f717554ab688081faa0a3169451b4141805a03640ab80bb0282414402f529f875200940fd529980ea0a2405852978786204a948c0d902fe0502946c52f030a45828a8c0e922a11c6e016871aa50b07642bc526b870e17f441652638cd635ac3474c0b8a12302a92bc0f71d29037e06f80d708f549569778492a46f0ad4178522f85720b6224fc45b093d489e078812aa44702ec0d1918700bd483e91489e32185482615c831905b148063fe87a31de9426e2fe909b0a3547be1c3882c8bcf17c42f351ed8a124a7a5b8c6db16e146b636e895e992b17c464a4817833a205a647c6d9191d46ae1e6915e979702dc5e54dfd8bfa37f253bc69b14ed2cf63518b3c90571a7441551a78ca2483a1ccc6dd07312d560c08b54a3430ec4018805ea307194c96a4c978a6a325c8724c718caa31c28bec2a3054202c28b4c4f50dc544c625e85448ab713fc2ad512b809e0e4288dc4c1224943f626085448a6f068427e8536a1c717cc5dc50e184d2099c150822ea183091c1a28304a0f3020487041db89f2076a569c30f014a029c19b8ad2a0e7031c044506b8abe0e142c35051a2b21bf27a5c3130a913d1622e847c957b13fc55e4f158be63bbe27d81789da311a44dc4dfd8ac2077c2c44d9d8c86161a6a8c0ad1a2b46bc0064cbd804e05249a947a98a261ea2627c1050982151409b914d092130ee2858544908b211425484b514fd30d6032812c9833446c07d4a778d421a7453b4bfb870a2f96233849494bb13ec27a8a5c97c71b447b54bd380e601d485c4bbd8d7605ea164c19d060507ae173800d03d60b225cec6c923de05da227c09f089d2e6e0288586970306544dc4b7780422f4a5b7c4030abe0d8c28d4b5581ae0442373c28b045d07ae0f586e6967f178c10e4b3d804a00844dc9131015a2cd6202800c962b130424b4b0da6122cf42898b6e8ebb1d741604afd88760e8a57ac66d189d2b6618d834095873d2c812833d1fdd03d607a92d116191ebe94987af189d2ad60a48174954717ec1224a07940e37947688f4e842b075410a4a9583aa1a4a519c651244d286e02587c0940f286c5034a2b9fbe385c1038fae93ef19844fb4a2989f6110c29d42f3863643948d582f2943708341008dee942738447eb82071f4d283e07e8136941b1424829802702021242504c125026d281e7c88ed11bf927f615f836693df0c9c51949e788862bca4f1c7691041274e2839232937f0394073864e937b133c2c6498b93163e441058dfc9347397436b49a1a1c648a24cdc1f32185265e18c8a7a931b1a347ff498b8412084c6f742398ca212a411c497f888627824abc1650265255619089cc91f746b47a2432b865623ea4a8c4ff25b923464ff84af13c122ce59484a916b5211e9118ac3095e2bf2422ca7d095e2a1a418c45d09e612c23eeccb302591de683c82c08ee3154446845b58b6a288a34bc1dd263102e6050809f066d00de01b80b88bcf15442f346238a16453a2f2c285066d177e27a8b0a8aab0c8419f44b18962440a2a9c6750db213241bec5c90b190abe27a84ff161907461bb85c1105104fe3b0872d1de903d622e92d880f703d483580f500f6074409f8bab055e12b45a642af83a201ec07a813f175626bc50d829583aa496209fc4fb03a20df483182b10c9a04fc07a85530a120a54328869d0d2e188c6ce8661248a437422f869d0ffa1fec3b787e10fe64184157904c8aa703d40e8837d027e1dc492285530d2e0ac434e87791b3a116c33086510d3a43745f187fd0ff61f843f99061055f17942ef82ae86fb13ec0e885550a12418c09f86510d3a03d43ee84ad166a27ec1be83f28fbb1a7418786971b3a1994286845f13c6188a2aac0f503a2497c2aa4779a63e27aa34bc69d133617d434b4771964612cc311455583a203d409f85530ca21a7431187710bea) (ReplayFast.packedGroup 6 0x10442038e489b7700641d14d9380a20e5a6b7c04702152e3e027810a959b19648b94ab1817e0eec5584a8f806622de32c865d151e22dc25284ad13e522de5478659116e4e42547c65b0cb22a3c9c884a903b22e3a547c65b0cb2197425284ad18d9294e21e83a8942712a4566498b8cb20b8c5fa48b78952285a456c65905c635a2448c8911ee63e9c1018e109123224410582051bc922467a782111bdd2236266858c910f0c1c0ca830090ff262c509485f81964242426cdeb10be36fc4268deb10be36fc6f148798ade2afa43aca5306322a3a42fcdeb041e08441028dec909b08246ef4835819a1ed602280648a73005c012839485570f0c2c3423b8476364c456869f04761944053809d00ee01c403a87b510fe35bc27a8891119e213422e83f7110e21d46f088351cfe219442f823d1f8a0aac29c8e6d01e24abc45b485f90fe1ed445688cf07ee221c43c84f51ade1a7c11d865110bd221e426889100ee01c400d8013110e2194085883500fa3a62443c30f1a9a01ea43fc23b10fe1ed4456869f0ca2029c04e807100ea0ab412f8dbd039a223446785f30dc64334432869310f121fe9de85fd10fe221c1e2882c910f17f40388075062209941338887105a029400d83c9022a04c2443c31100e643041a3487f847616e446447b59b764efc43f93b5115a029c009801d109a221c1c38df7265e20d443a93c1060a048c1a281f703c61ed29e0c8cf07ee213403b807100fa3a2a9dfd3bf1b7717f46dd93bca77f4efc08280f104760cec456869f0ca2029c04e807700e201d46b782ab10ca233c426883509ea0fdc03e86e31d0639fc8668233058d4efe6fb93bd910e4ed62e1823a9bef13146fb8c528473199411c539589f61a740bc51b989fe49ba86ac45b095211ea827c0f7272921d64268de110e93a8682a90d5209d21d603b807100ea01cc03e8e7f1cb60fdc09c887499070e1c6418e9e9bef1b0c6ddc3870152007c41683a891ab141425e8c52914713d427d88a2911b13fc27a888c912f225c8a747b59b7e36ea272c3f70be61ed4272423b91aa02a400f823b0751361e03880750d6e1aec133423b8152007c1d085b30bb2029c0528d870c0a01c435c86b70b66130c9da86750d7602a404e801300ea0074156823b04ca16c40f1884d0c924ef46dd83c9091d361e7508675014e0274038801300ea00742d984cf0b1a1adc35c86bb055a09940f18df7237205ec6c38834a37301c400d801300e605dc0854ea1a76a16cc75080a9003e1aec267878e9d4319d405480a7003e01d400e80732172192c0fb91b89d3303dc7244bd386162f4a735ce6b1d3139a67348ee702ba3a829dec0a7013a0ab46dfc20b042608447a64dbd80e201d42fe93bc9b7701c403a8dbd277e36ec1198dbea77f08d411b8de2a77b0c3413253bb9c7615bc72353b982b20692182c07500e60c2c1824df780e201d412f8de1909a233c10c88789b7b36f46f0823d1bed4ede156825ea76b02a40538616a3c716fc0ec91e30dad4ece0128023057d4ec634e85f30a061baa934d2690a4d4ebe9798c94a75b1aa4917c5bf245d297e3518a5e96d713ec27a8b6aa36717f41c691b2a757099c15bc0c922b903ce15b80f305854e9e27e86eaa74b0dec64a539b86f627ca9ccc6390d821af403a807117a6099403345b58b6a28728bcc5f70d2135fe05f80bd1a8931f692785b098db07645904b558cce34fc9494ab180be27964b5870281f728440eb8952806727fc25180f1006604b407d8cb31561247e0ec81d5134903ee9cd80fa908318b4160472380be461c0d640fb8cba2bfa019d39909461afc35a803308ee03ec3918d691b0604748848c890a96367c5aa81810a6645e439d880102aa247a391d399006611dc07d84a30d7e1ad438583e107ce35646bf854b023a14cc63e8b55030227e48bc80f70e762002385c65b0cb2175225cc15f0c2503ee25186bf0d6a196432e8ccd19760f84884854b157500ce019865b0cba2be40ec89e480674e649d393a519ee337c08e8c6d01ae2d54391872910821c2c25c91c5183e00cc0af80fa89730eac1f384b90a6633aa9d2d39927520eac9d28d69023a32245aa87290e1612e429983cf1b3d4e9632d93a4a753196c02181e90376079436086bd238a102c13253a78cb6333465493a583ca010c0f481bb0d821af41ea821b238a09929c8c65b0cba2c440ec89e89b3717e49c84cc1894633246cd8cc0a7471c2c39f4d9b8a5e14cc6cd53a187860f346c1539f817e46823a5c5f10e954e760ce85448f7b01143de539b81ee24929ccc65916c2196c9cbc5bf169d2bde35f86b50896152a48fc65d123e27e407b8af6a33b07644d147418ce2467210ac741042949f6159867103e64cac2cb87110eb1085e18c904f067e085c93e53958a02437a9c9c65d062a29ba1b7c36f08094e460ee8690931b26348174c6798ce466a9c7c225060d1fc600b87f0a71b0a3c6bd522f83b21a427ccc5fd0b110b260cb82c89beb07cc9174deb9f3237d46f54f999f32081c1018f669f333d5c1068f98a71702f49c541eb8d661abc13081eaa71703040628ddca71302fc05d8f36a70f1b0c3628176a70b009400e8017061e487a9c1c1b917991a5e33085f90d2d4326332850d2191106e335841b21c94cf606b818126794e0636186c704c941ce01f9072a6ff))) (q (ReplayFast.packedGroup 6 0x2bc9ad8023232e08842f193d68317024c05780ed01d6008c60a8c13031638f42d483a88317024c0508015040e08248b18db8828b03a474c4093812605147248189804610120a2c18b1ca610a400d81ef012602c405981891c8a07c471e80e91c6e4d6c06a814527b5062e0498616828b015c035818b0dfe45ac19c82e50289026e1a280b8812707c471e8bd7087e38fc0d9841f01460624722805701d238dc035935b01aa10ec21a843d1c9e3924729818b09c2178c38c809301360b941fe92af1b72081c721832f1c812f5e9f493bc8b5f4f846dc443f9bee10d40748e3700d64d6c20f81f11c7a015c37f916b01aa0084724822f05ca051421d8e4e831303a471b80eb01aa008418b85af031245ac5eb843f0872393c724814505d64eea5ebc5af01da03ac60a8c130b4e2f5a9ebc4051c9136360f78209041639049e88db897af18642d741898b5e4f5c0748e37031207c471e805700d603b4075935b182a304c37f8bd7084239242d392ca97af008c07580ed0b5e03a471b818900d64d6c0f88e3d00ae4f5c37f801b03de107c0588d8d1c9e392c5eb80cf1c824f561038db89b1b305460984231c9603442d38d8d27aa39029ebc01b03de02cc9f480b10866392a2d7c01b03de16bc05993e901624ef62178e4aa77708a471f4b7788524f5a2d7ce5301d238dc0c4831703e238f402b80eb004208a471f81b30b5e1e7c7218231023a36e41018b771c7516be035935b232e48b421490bb1c9108a61178e7d045116a62d485af0c9d4d6e135802103ee09ac71e827d1ca6185c71e827d087a394a943c05308464fa49f641c5804a0ea49658a53074a10ec7248e5326b638f40e08e3f0bc607141e38ce4838b06e471d81c51ca24a1c1088db8a50f3944727844107920f4c71c85430a3a4eec943535b80de10ec72783ab27d2015c13e8e39210f0614843532b879a203288cc4250852392c88c8e4885db4fa460a8c132342391c1b3805f07560ef41768e50a61f109413f918ca3bf4cac72250c18b224b2c6df4d27887a07bc14393d1002608ec10d8e50833f127402b806f030a108c9f481ef04de067c693875702aa4c3c71b4ce399c63922668c28723bd2cfe05d805e94ab09e459f4a3790220da41b08e471b7e2044067935a8e5308141048e3b081639020f7c7291b7207bc1d58a551c96027c72181291c9a1ed41d68e468e5307bc52a8e4b015a0eec1d893bd1c9907be52a8e4b03de38f439484231c9e066c0ce93e68e532954725817d1c724f947228199032a067471a8cd11c9e28dc726849d02224fac3944a37946e43029f2ca551c964fa49f78e3903de38f402b817d04f61bfc37793e51c6a066c72785310356027c055833b067a0ab472053ef83de4fbc71e4a3783de38f451b93ef80d638dc0c9819527cf38d41678e44946f07bc71e8a3727cd4fae383879c946f29540f78e3d015a4fac729859d146e391c9f782751c7e10246df53ef815a4fac729859d146e391c52a8e4b27d207bc71e805702fa4fb68c6915523414fae52a8e4b27d207bc71e805702fa02b413e87f9a31a45548d08e4706c21fe29f4c0c31c714f9e1058e5094ab4c2452a83cf1b7143160948e4c94ab07bc71e90c51c8a390c52a9373840e3902862d3731ca207bc71e817d015a027c055827b27ca38d40c9819b1c6e393c71c806b01764fa472093eb218a1cdc9f350c583de38f402b817d1a461d6c724842b1ca60f341b490c4a7d70cec51f53e983de081c71e53e7835614ac297845507c639329f2c1ef27c70b3c71e53e1817638e29decbd11c8d4dce0f7820b1c7925ae0e4822e854b16940fc41ef83de38d46f682a483df4b3471f806d015607dc012801703fa015404f82a500ca38e41d585ad277a0f3c0f78e531c9a392c7228279084a030c299896b26e50a9605581fd278a0a946dc53c58b4a3942924c24705510a96152924883df16940f78e511b720a960dc82111c7507be0dc828f0aca009400e801700ca16949de839f079239444e3851d025e07bc15293c4a18343046dc53d984f2394c1368e410b5a4f629efc19902294f769668e3ea0fb0f3c9ad907c8c1b0a2471f806d050639041488e5300aa09ac05780ab018a109438c870f0c1a1b449edc5291c9d4f660668db9040638f405081f9004a028c1d453d7a59639229eace4b019e0f346dc93d3842639428b1d1631ca14f4606680b0a79f060c138875aa79b01b413b918ca797298c83d53c986d241ea661c36719854f1e187854898df045471a41ef802e07040dc825f019a019471f8025277a31bc0f78e4d1c96390c08e8e391c6a14cc02a8181278e38e40618e51067617640d58737068a38e4061806d1c8a09dc9a885ad0eb6109472953c7838206e4847825ea78b38ec9e1c20f1c814f0605180cd1c824efc1ea820f1ca14efe01283a0a77b0f4c9dac3a1014601929c8c0c5088d4cae0c18e3886df10dc1b752af86ae391c8b9c3c90f690cd671f83351c6d43060948e42a1230f9c2284fc5830a38e27b9c4991c913a6671b81871c6a37de71c817f196638da6f6c11d1c85310662092369bd70f1c8624de5862a02040bd4de3a5f232b49954a718a6614b47954a3d947a0c645384aad955a0c645364a3b86420c9c51d4de1864228f251cc3271471221e18688869bbf33947624dbf9b7a3b1c2078e4a9b7b) (q (ReplayFast.packedGroup 6 0x33462bf85ce984b19546124cc3a1de0b6265bc66714eb194453a4c6f83b215ca625c7770e8115ce32b86e90d561c4c3a8857283bb17e40ee87cf21f215ce4208572846f129411b4c158a1205ec09b830f1da10f7e1ef838e982713ec97f47798302069215ac2b50ef12fe62cf8f1297af298c1d049df93be27661bd89d8977b1b746aa4bad876a2e8e9469187167d2dde06c871a96d302b469445718dc618942b84b3786f645fa565c5f70be62eb23e1c0470f8529be023915c946b298c1d24901961a2e8a418c1d90aea0b1a3fcc4b317f11fde3fb87f91bb6080c79647f9841a08046ec47f79e3e375c1038f1c8dff1f3c87c8d330ae51a56312906c8c1f0c540ba45759d3615d2119d0970601034e0698e851ce608cc74045af8bee2dd22d6c50f168d169e59b851316d1168e5b68a01170d12865ca850f176d0ff636e831306990db69bc859482a709040a982c0868f17f428d433988be128219ac315029242e41268136860b0b6c24e878485db0c8497c42a5895208de22d837b09fe11e2110c30f0d46197453741ef8d3e1954418419f86260d3a069c0d31f8e08dc7b340d3847a08d47ac409b8d722ef2049c0c3146901de04d8e3d012601dc06986f11c764f649ee40d38442390204dce4300ee024c1378e4104f6026c7224093854a067c0f7807701a6024c19c8e3483df0a9403b80a3014202740f780d12232392c729842105da392471e83691b1a1fdc72842ed884610947278e530b5a16ba152c2a505da38f403b80a1033e36e40fe91131c7608449e242ed854a024c71a80770166028c050809d033e36e402982071b1a39047288e4301a20d147258e3903021fe4036806b06690a960498e351c8a4f8c1108e411c8a067c6dc86f11c7600bc03b913b012638d40688e4b031a02cc029821118864b3472881c31c7e168c9e6915505d908860cf8db9041a081c1108e3b037238f2144c0a103ed088603b80a1033e36e410381f71c7907160dc8cc280ef01dc0e28e3d033e4f52049c09303de04520e2c289054a392c0e280af044241442d28e4718f236f2144c19f1b7201dc0e2826b051238fc1528e4b00da084c72885a507fa16bc72742a580ee067c6dc869527a507160e28e4b03de10bc058801f047639442d283cd148907160e28221833e36e4728821300ed07162d281c480ef39041528e5100ee38f42d2913a80ef2ddc7258e4103de2f5c11084250842394c724828700ee02c2110cbd71c8639040f782211ca60a1c04580b1068e0d1418242219c822f5c04981ef0442392403b80b1050a2b2c72242219c82169c37f8e3f04ea2ddc72593e9033e36e4029890100da48343a687190e1e06cc1b685e3050a183c11083271c8924067218e411202477a5ebc6ff1c7e06cc13a819f1b722ddc72593e91c82014c057841f087610d421e8e4f1c92394c7e2836d80da48343a6836c8dff067c6dc82030dfd2dde72082a523563942565c2cf18dd294e96686f104cd169e1528e510b4e16445298c791b7a44347234a53854a39441e683c72182391a2d3d1ab1c950ff61e38e47033e36e47e29286854b067c6dc820b042238f43788e3a833f067c1528e530b4e10f403183a6833f067c72882a51ca6349c72085ad07f9169e1528e531a4e390421e819f1ca208ec0f780b105220ff2152c19f1ca208ec04982a50b22164c71e87291c96294c71d80430372169c0134a53833e394415285931c7a164452980a1278207e2529c19f1ca20a942c887291c96164c71e823b03de294c1e48e471b7a10d492793c294a7019465b8dba8e53033c83e46ff9c8238ec306c28124910db6154823114a90a9615280a3085e10d47258e4906da0a940cf8e51085e392c71c843b1c9e14c45ca854307a61ca465b8e3c86db0e7c3da8ce4854b067c728823b01260a947208209041e38f471d80430372009c1b0836d25b10a960cf8e51047607bc06693d1249e0a1471e8ded27cd067e1ea86ff1c8628dc71e83d51ee6183472082a51c9637b471a8e39033e431251bc3d50b4a32dc1d3460d9c860f545e28e471bda38d40948e4d0c1a127437fca371c9d18361528e4b1c9a0eb471c8533159628dc2a142a587ce033c9ae41c5838a0a922d7c43b0752169e1b0836919c5109e1b08dea86730ce472784271c920da420f8c4b021a04b221fc0d119a10ce620f81ef0a4e043482e40d5804207ea049c0931c6a035471e8e43059e391419c8db903de10fc2d38e41068a0cda2d3c33927a910fe142937281ab0ce46dc80d5004216946218e510426390219cc0d50b22024c71a80211c72060421f8e45059e38f419c81f7079e1834725443f8672035400d81ef073e0f540318e5101620a141478e4107fb082471e4339804600549da41f181460e820c5c3cb0259035601183a9012638d49ad80d5083e10ec21a842f1c9e3924725818f00de4fa43ab842f1c964fa40498e3500aa107c21d8e4f031e4d6c21a8e4900de1d6c37d8023093a0e9472683c507a6391c8d08db8828b02bc0fc40938046024c7298a530126394c07680eb182a304c2d34093812603b40758c151826062c72082831c7a05146f68db9041642bc728414583e2024c0c58e41050638f402b80e91c6e0514035935b16ee48b46f685ae865f008c1d441f181d238dc049818b1c820a1472282811c7e0bac1418e3d0366) (ReplayFast.packedGroup 6 0x4df42484e538cc213c428790c6892b394c24a53db885e2f5a9ecc19d016130560828c14a7af048c1f54c3f8a0230fa9eac48916e9441634d9104a79b4b4c9e653d38d86123a9e6d3b90ffa43e457289e1278b0acc0ec82c0a7870cac90f4c3b81e23a545134abf98761be2509ca13157d225e2878896833f1b740cf53c1a59a16c29dec0f721054eee36e835287fb39b41fe8c8ca6b74d6c67c53b98cce19ea6c4c6531b114af622c92bc82c3058427553b38a062452745d0530921244e28184fb12252f1e5e3834c9d134ecc745840d080e3a22745cffd08223a2a9d9ce8d200e103c7ff5239a4722a62864c4f121914e9e4ed89dc86bf0d7c130519ba7662f5a627c509189e38d408284c11cd6152c2a2804b229a4cd2825c66514e91d0e0eb913f05361f5c3a1904a94ff0a9453f46219a86188498050bd89fe0dec633861f0c4208fc85e4ded9bda466a8fbc1d90a9e0acc95291f6a713133496a503989522b42816c0cb08a13c4681c902d09c23c42573c69b15e52b1e563837b15cd4dee15980f121054dce36e834ca6bb17dc8b4535b8a1632328a5cf891c5e080c7de4f2181ee46d2222cf211ee214c47b641ad84022faa0d3c445229502460d68091034d44969af84bf0c7e44929a6c089026d4d162fe9392a66b05d46978136a2d31a7c8b44c15898a305460551fb862a17f44e9482b8bea20aa633c5f718cd1bd625486f50a0247ea998c18503494c5e33a84dca3f712a477a50f5820a04b276cc64f05fe4c5a145c28b21e918a676c82c30c5218bc8fd4c858b960e1c261858d0d6e1ae4642504b8b6e412a905c5cb2416172c991c58d0c7a1472735c509092d30ce31e863f098630ca734c65d137e121c729491f8082019207dc91f01f5395e72b8e6a93bf277c1ba89ea9caf39a40af81571cad4bfe9698d6892eb25d428b9096a5a74b4c97cc5bf0b862b92969d34515e11b96372800ca07b1094215842920793cee1e4910c86ff01141e4806503e30d841e481f0851306e4021837f051106360c0818d1e75398e034806f1cc508ce11989b8a58f12a459852bb93860a6c55c52b989522d5a957c30d06014a9e5d48b4f212e2dd24e0c29b138139fe036806900de39fa948c50312354a1e25e92838a0a125a931c935140225221bfd13706fe498a8abd0cf09250dfe8ab9136807711dc01d837ea10f030c84351578086455a939c5070c1d498e1e481b9008607a42ae92d8a2af06e48ab5251867a4922927c5f31285492655585bf156d48662128446a41b010c0f4436d86da0032904d12d171e146a8fcc04903d12e7e82c8b9f16c212945975145971a2d3c2898bb08613195c28080f7212908ce1198308995706a45cc443988721012488c0752289241605080af19551b36366891112092e4695c8b909cbb397433c51e786160c0269cca3b1a710a2614480648bd3075c2f44e3b8a0638ea8efc193026d47565c08136a3970a9c7ea445581a211528e4c6c323571adc2a54bb5976a2efa0c4c197086e062483251a18c82192c2d84cc399860d026d0cda11b6d258618c8961241135b61788d6d24111d2e329874aa33f0d84247519d8b8e380a8bfc5f3165145ae171812e8c471d642a290610c45458e36386bb066710bc19941f983f207fc141825ea24717cc5395119804600640854b199bfa2c62155c3cd05551f4e02885830fa51b36366891186320c9c48850fd89f6140c49a42f186320bc277fc1d91dfd240e50888f30342273a13dca4f120603dc4e4427784f609dc7c64aad9276287458f9219175d28ee51d8aaca1eb190431c86470c9a25aa877c0eb27bd4386193878497132c345c450cf81fe041c01350c5a69a433a38bc17f0e2d37b62fb8dec828305fc0a04bad80622eb2860c4f9258d429633592a6a12f13d49bd507d8b7e46720f5c6a303d541e61899078980f14046034d1f840e347a43dc50510f538f62628e3c9c9f18dc727505d81a210ca6dec6dd1b79323636e8c8c90bf14f442f492d81a224b2828c07124a13f1e05e93889f8b02d49854af789962bda569c1572521007e00f8ad28327064c8914f73887a42ec8ea800c9eb3032c5e74f2d8a0a2c52518c69b14613c7e1e685d4980319546004cbd861e32f278ec31121c13bfe2f891e695df17c45774ed98caa49ca74dc5f125a50e662608398989f141c6274e998bea47e2121c5f904852b4e0098ad29b23157c6c84e858a024a0a5f2c36117c93a060f281e903764e02739c3c304b9394e02690f48e2f02dc9dc4187830e4cc211ac235266906460c887169ca3141425f86d90a81393e31e864b0c8628d2726c28f03f9319e27d837b0966319a725c4c518a5325e2898c969c931da416c4e478a2638fa6fac6711be939160fc8d310ac21622721c7df07d5390619382b924c538fe0d088969c7b041c1c484929c77194c37c4e398cd60c6c8e48ed921c921ee25f849090df1eec437849087fb1b74283831310f60ff271bc381091d38d62608c0a9bef141c2a5455981e215626f6c4ff257537ae328919e9bb70dc44164dd78cb63bfa607c31905e2055c6074dbd8a0a43f26ddc1f31f5136e62e493228af706fc2bd8bcc976b2ed43018bb8886710cc22a4d8d83aa075c50e428d84d2097c186828c9a6717ec9d34d2980da472a693d3b314c5339628190a499c74b340fe828f0601)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x256447b93f3228114765f68495070e16cc160c6510d564c7c15987510946147416042d585562fb498e82d513e2105e60089fe85ab4c743288bed0d561d4498f82d5123612a449242d5a4ae4c844c24029892a19dc16a8793194e105c87e8449005110666958e86882f0aac55d906308821944376872b082e256447b807d27e6106220bc2ab20c6194455d86ab0ea21bb439587930882125498f934f252603c420b83710ade4a1c6954417a0c6194445488a11376105c4cf48a9915224ea3c9cabb0f250b5616a85bf1fe50b5655d8677194e1e4c15581e505c6418c22086510d564d3c3aa875101e24a4c3098b1919c20b5258cc4950ca24a1c2df8371115322a44d847938cee329c15982ab20c61bd62df83f285ab239c4b889c325ce26a2155c49505aa0aac2d985fd1906199c89a8793092a2c644ff89f111ee4d546ed86f496332fb424a865126021aac58c875124ee46723c9c4950d524ffc8bf93ef105a0dc4900891687e72c7c827893a85ab0aac58d849508920b5433b8ca7005319dc9a88abb0a0a16cc2df80290a1636f2014d12712762ec4281879307e60c5c193864d0052479c5354ff38a0624ea58dd12715762c6c2df89ee96374a4498242ab892a3fcc2fe8b1b092a3fcc15594069fe74a8c7f8c5bf1a553a1e3338b8d12762ea427e869d224e4c026f0ca15095a27fa695cb8d095a2d3a58cc5b925722c924f7cb1f09522d3a43aca15096627c2184c69d16524c0c51342d585aa125433b830926a217f458d430985aa19dc2d9935126aa17f418481cd10ea162a184d3ff0b7224fc5f68309164921d61b8929127e90c6e5278875063627ba48bc5f316b50b5624a82d524d6245a014c6490c7e00a49e0491785aa19dc1718495122e2c6419892f9223e42ec9438ff11fe61f0c7434b19898a16cc1e78de0922f0b5424a84c50cee0b8c2d98d2b122e0cc497c8ff90b7e451248bc5d71bc10b5624a89170cee0b8c11d85b309960b542ae85fd1632161c88491338266038409842d5922e1254265913305aa2e3c884928ea267125448b83cf092a132c33b82e321764a3c3e1913306624be47f88ff31d0f103c74351338b663786098913319660664055928124be3782947c67705c604ca48bc495122e416494782ab8aba17f415552a3a24e199c55d90fd26014a3e333912715764c022b6c56d24b1487e34d921ea34319343208d7b234138de2628491098a38dc8674b91a48a2e4292fd2cd03ee070c4434b03960612cc958439d87d60e741cb521f8d3a4d8c8b892571289052e1868023002a487c9a98223029602c26f0d1a11cf928f66f08a3c960f13fc27a8b06a3b34a3c95145a78b4e143c8ec4e5588ba3952588d25f16214d5e27d89ac93d313ec27f89e8832310ac0c852f98b7e28ea961c30b2785440e27d893299c34c840ea875119c21aaa81cc9eb095227ea55dc5bf23c1125624a93f0956b0c5455a497595ce4c7a132c26504c1188633b8aba892b25d42e186210cee08ec2d990390a124f342ae85fd1bfa12547cc906b039a28349619356a07318842d9897525f237f411d855d2366414c2fe906b0b864f9c48985c312ea4be42d9855d1f320734573865126ae4a4c3a893fd0d5525f633b93cc92eb25f42e186770c4225d481c93cc92fb170c4be84fb09ea2b5a4bec5c3281a2b9c4f08adf263e25de2568ad092eb170c9d986510b865034573910321ae4ddc4bb897512f94dde2e189e10b862b9c328940d26ed503e3a8932092eb25d44bc50398aba141411d85b3098240e471a906b1c06125431f8a0d03724bd289ac50309ea24aa81cc4c1020a472473546218c42170c56246218c4244d481c51c98d8a472450d85488c4318849ab5135a6ae12d4310d2f90b6613fc310421980f62e6455389a90432299a310cbed0cce43743fe87a321f2157498085ef0b0e380c1b881cd226911e623c8620a607199c98f93030d3a03dc4a1540d95da17d44bd4ea18eb243b486144798c4e11e257cc4af096a2be210cc2191d4146e6333869d0be646e2a05c6a10d3a258aa04c3151bad501e9aa8c3f8b722d5c5928c3f127d4a4627f9290a80b17cc5135403809201340bd54018aba0d8497a53ff8b724fea9fec5f315d94fee2f98bb28a3b073428e53f98bf625c2865c5070dba432a9fbc5fd1a8d4fce51383f714154ca682993e687af41a499483d71c061b0c35b90690a962ffc2a353299c061b0c35b932920d14f4e01293f28a3b14742c5864927a54fd62dc8bb7164a48045ab53f38046006488585fd27d129360508a4ca7e3170c2dc8ae8a7df17cc5dd53e7a19e446a24ac015071a4f9c2d9906b0cb608ec2c386490c8618f424a53ed8146390a9f4c23b0b66226460b858696870e1c9974b1389f613fc5894b1b870e13149f44afb96362bec2568b12963712cc25485b916852c4e2dc8b1295f716e457d4b03963612b45814265a4fe09929f4c5b320d608ec2c386490ac2455a9f3c23b0b66162c2c4838d182d4f9634e8238a51317cc1fb92888837116c289841b117e03c4086812aa7c713ec98053e1802a02223c1c3130f052e465c88b66962313fc588523d825e04c4020923c95bb2b3c56e53dd8cba193c35884908acb0e241f58041092d158e2b28562a33f119c8cf45638c92158c8678490a6fb09848fc8264a3ab005404191d4a18f) (ReplayFast.packedGroup 6 0x1ff49d783710f9e4cbc5f044d99d2a4af454c446f8cce19ec3fe84d9000e23c423744d98ca239846ed8e4488df1a742f88cb681b7036c01486670cf61ffc3fe86510be64ec48b4890688cb140c65b43258be629d214ac69d0ca2499a0a4c2e31601036e19280db0dea00a414a84d90cce211433c87fd08ca052454b846f27c9052637a88450a0e1a74939831500e605ec27f814888cb199c232867889b3199c33b8a7d0cf6119607887fd21f23a544ea42958dea11944e5884509b20a544b346f58dea17d635d830f189d136618a86f5151911963338677168629f49bd89ca81b7036c014832508ca19dc53e866708da211433c87fd0f9e1e8c23689cd19ae29fa232c0f10cce00a433d87fd08da43e43d18e9509b2273a06dc029064a1194333867714fa25a406d85f5095e25f22fac66708ca19dc53e89690cf21ff43e790f90be925a6041884525e625a2041c507062a05ec0418e35098234f4735496992d22a2a53ec507099645ac6598175026e1aec2a2854b033634bc00a811488cb199c078810520de272a0a4ccb30cce19dc32885fd1bca020c2328a970f46116c77a8149240911961fc92608293153460b87f30292119237ac507020a130472581751cd632cc1c6934718690c961928a7d15121bd45484a7d8052199c192869d14fa17cc27c4a7d8d3a3c5454349cd95162a4c2ad8a8292d31dc453e43258cce00a44b48a81064a480a4b4caa70be6199c34e93e2864b4cbc1b887cf0ede32545a18aa515260c9454e49458cce1a7453a40db939a25a44a28a92800f199c33d87fd21f23a545aa87fb21da0acc16e8ddb007219ec3fe87e10d3a19442a88c6b19ea074c3f980db06b2001c3f54de18be645a20f6d0530c9a378411281ed246a4aba232c2b308c9258e01486f32642258a4d7d321135d1b3e47b86cf14291bce33392930de608049b04e638536264a6f6cded13e12f863b8897c938b099c91f8268929704240808c168e9b07cc4e846cf89fa45ea2fac5f512da4c844e745f5a082179e0ec81d7129513664e682a51395135e51489a688df17d44b8446585722712178c5f120aa1fec34e8667056611bc9374011a52a00f463585510d3a199c1598e9503a62a6416e835901b60044367874d08ca135c26c85e717c20bc413c92109c8b4ec44794df7a2d22c222b5ccb709de15aa6f0d053044a3a9a58cc5f3163115ae92c83710ad648e2476c3a506d70dac247414b898223b200dc01b0295376e32b93b09baf12cc85e4695818a486211ac0b50469187630e869499c312b48644c838dba37da61fc507271130ce2e58c32980301ac731428b85f20a2a59bc6b30d6200fc020817a860b19ac18245718ca615c2518c5f114611fe62fb8b3689f313e43fc488d8db2223219ac2831c890af615e83348d2b1a9434a4b1381824f3a049c18501252bee0ce926889cb13d427248538cae4a92350c6a110a52bbe27f8aee92c70c644b1494585663a62370c923128a4c44499436786ce013c1cb446f8ca2154467a846f0dc1228658f9367127516e628184f5125115b62819102897b12f4476932e86130414284860e85832ea458f91b9143900a6014856d05821a7489383091dde4e5a014c02917da2bea014c4950b7200a45a1856d0b6617bc4508e03039a4964a024afb8ada12540148b430f4e194437587fd20aa15b424a8029168641622dcc49500522d0c2b685b90d3a199c9ff8b1315f64c0258dc6b70d760982395c72b1e9601e420e456d892a132c33b80290a0e15b49978105071223b48b58cb310de4cd40cd854291db041436e8df722124c1a2b6cb1b272e23b42b64b1b805212545a18677163600a42838495099619441718bed11660acc60080f120be0b0c3ac875121f243b4403877d187e0acc54691a706422cc2600d16b026632cc03080630c1e4d3258dc029092a132c32886dd191a2c6c28580f1020a2fb445982b320be0b0c3ac875121ae300461fc4a909fe245c3554c0196522bfc84b8b0a916722cc4f84b1b8626132c28385451e9605d46598197025a450c6eb90729633289c50a939513fd2aee4668c6b118529968c78a2691db0b0434e8239a24e08e2459ca2713fe1bd62f993e48b7316e45d9456d8b7e2c7a20bc13122664f7a184c5bf17190b062df8ba880530c241608029092a19dc2d98ca70ada0c2416a8a2713e217cc34e84168d4f132c28e4309a26a19dc01482c1092a0c2425e85050a3a16cc2b6924905662fb432891270b7e1bac3b3877d0ffa469c1908bb08adb141425e91ab19050c261848c3e883317cc5bf4309a52210642ae85b305660c245f686a7095215b449246a78ca245fc355875125264c840e68f99130915b62548917209d0c2624a83090831147636e854a8833106415986a90d4e1bd220cc5bf163e24ec07b92570ec21cb486a8b4e8583194487e82c1144e1a742f98a651bc24152160d0fd083212542b683870a3a4ffc2d982c08a3b125487e84190ada49ac98e851c8adb15b450a90fd144e17cc333927b13e122a677a8924914345fc25985f3173115b682c940721fa106424a83098ca2199c92c90dd039a1ff48ce85ef06121baa20cc677194e3fc420c856d17da4c7a160cbed05811e4e34e88b3061100a689a802885ab140c27f88ec8557140c27f8918805300a416a8bed05564c7422086510a3a)) (q (ReplayFast.packedGroup 6 0x239474281a11306074ca0684b709ad0b7600380f3144e199c014867b0ffa43e465b932123fd0aae328896f0bf645a454f421781e6001c51380290cce19ec3fe90f90ffe26bc01486511b3626748319168834f01d40388d76821f142c2a140f38cce00a433d87fd21f2085c0038a2701e60aac087925722fe199c014867b0ffa43e490f8cb6821f001c10b894281e703cc333846f005219ec3fe90f9000e289c74a80f1042e1304282911b092e0dc408788d5071a250c0148b55039a199c33d87fd21f23a5415987fb21da46945ad88cf15da07b42578c0f14e5043e33380290cf61ff43e787ff0ca2069c28191270052043c65b41a792724d7449440f38052001c51386670cf61ff487c81a705ba03cc92b917e854b471413440f3834e001c10b8667005219ec3fe8a2705ba1aa435280f30bfa2d540e687a31266246425982a512450b7607985fd0cce11bc014867b0ffa43e40038a271d2a03c45aa81cd042e074c4a18b990cce00a433d88050e8e06845678a2915d9069e10b80070052069c1558793196d069e2378029000e289c5aa81cd0cce19ec3fe90f91d2a03c407985fd03a6085c40287470ff641843708503196e2e640d081a683a713141c3851b0c92124a0d3cacf14522b9a087c57123c103ce10b800708de449c2b68667005219ec3ff865122d2289c4948667005219ec3fe90f901e632dc3ff865122d23a545aa80390ff643b415982dd100e1d5440287470f9e2ce49b48b73114e12b408781a121d214dc2b881d30a760c742888373034d08e6315847c842f11bc33380290cf6085c003852b100e1d543fd906102aa232c4668bbb064248a48a7855516fe0d0421580c104e614643f642218cce00a433d87fd000e43e461d87a30ffe19dc3288a7d108e45a458484ff08f232dc1ba8ae6842f088410b800709fe08e43528b990bfa199c014867b0ffa1e8c2598a2716aa07342308b39054b116c2018ef48473085c27f8221000e08e45a284a9144e4da498f423989fe17f432d8667005219ec3fe87a3000e19dc2598a2716aa4c7c23c81cd0d320dc41ba851b0b162b9c324863d0aba4ab41718d071ac20fa41018bf68443085c33380290cf61ff43d180070442319c5a691e1047108865a282a51715085e237800708ea2ca42fe8667005219ec40387550ffa46943ff83151686289c5aa81cd042e00a4110891717324cdc6708b7e844319dc328916914be088223ac46f000e199c014867b0ff641843ff865116d611d48b48deb170511d62fb8acb169a4c445c5446f800e2aca230c4b308ba30b4201ca9906e2153428d4325a38a37ba191c5570c061d0210cc2b32779052627d8a7481b74c7453a401182ea41cc3ee40078022086400386670052036c0a480290d3a27c42f982f189fe32da0a4c6f50805036e014869d10ea036c9d38b4311e2118206dc4b725d9004601480110d3a17cc89a8cb68023199c06d80290cf61ff487c8e9501e20864003869d0cee004437a8a7d02924c7465b847505b72bfc2578ac4802300a434e82db263a01ec65b86670cf61ff487c87fb21da004452e42db8052128c82c86670cf61ff48d28b55039a17f44038755062a085c87c8e9501e20acc3fd90ed0d3a302c7358323071a07b452e832484330864014869d05e20b6c16a84618be632da16dc2f10432199c94882da85e3086445982f10432199c014869d08c24c74937846389fe177a230c6770cce19ec3fe90f91d2a03c40a4ca7d02910bc610c866700521a7417889e906490bc63d382f0858347145e282688433001c014821905821bd433384038cf60fce3fe8651276223da160cb190433001c33380290cf61ff487c869d0cee3a5407882190982141437a84d917f6100c160913524dd0b062ed82e32011086610c90fd05e10a5622f88528433036c01480070cee0a54178821905821a8c03d82218bfa1b7c9c9421981b60bc4354869d04423bbc10c422180520a5417886770bfa297436f822085e3199c16dc69d0be649ba160c4fb14ad0a56333867b0ffa43e43fd90ed00230c64379400780520b6c00880072072199c34e85f119ea27c42398a74800f199c33d87fd21f219dc0038e9523b203c414a8a7d0582495c93a42c18cce19ec3fe869d2326228214acaf91425004616d866701b600a433d87fd0d3a004414a82c111e627ac8b293668583199c33d87fd0d3a17c44f8936711ed0a560148677052a0b043548aac85831a74014829505660fca008c011143a004416d80290cce37b2008c15505b6036c01480110581052618a92730a9232cc0a442958cce19ec3fe80110a060a52008c667121a4ebc01e867b0ffa1f8463585510be21fec87691a521f21a741598e9503a649bc54c82f105ba004423084630fc50b6e01482db08de186c2b5866700521a747f986cfa24e29d22b5c02905b611bc30d869d0be2001c2b5461b8a0a128c3338677020a29f424b897d06e212bc67a8b4e88df00a423784a30cce00a40828509092e0dc467a8d2a85b70b6c06d8667005219ec3fd9061169e2dd430d8bb085b70b6c28284c10cce00a433d87fd21f21a742f88551275e13641b88497020a15ae65b831f91ee13dc50542db805215ac50e80290ad61b3a087c31f021e0b6a367c6670d3a17cc93784fb171915ae333867b0ffa43e434e85f1275e15ac36786670cf6) (q (ReplayFast.packedGroup 6 0x19fc865833b02aa2fb401486670cf21ff42fe8231056619440798371068e15342ae87f30052199c33c88030e4a03e422e8715166103e65c38b7f06462dea079c0290cce19e43fe87a30abe10643d388050e8e200c39287630e2a11fc85980f916da2dfc1918b7b233a2b6c99f8c1301e6145420e47158052199c33c88030e4a2ca458b8b0b0646394c592919d165510668bf90b3083119fe321800d068e3e6418b8bc126c2050c8e0916705cd157e5c390b3166113e653b866720de4c7c078860f026a448c3c593ee84331564014855f043241644cc42198abe086498e86670052502c4c284f91351157e2ac80290abe4c844cc8751100e1b5c49c455f80b6001c10c802912ca157c4e184a3064e4d6a2afc21928164c742ac898509fe4c7a10cc05b000e1564014807b0432128c646850b0abe4c843ac875121ae201c36b8b3112a22eec72a8b868abf016c03d80070432128c646850b0cce00a433d87fd0ede26ec4c2899f08c6395210cc05b000e01ec28383130ab2199c014867913321ff43d1876f1376261410c899e8ab322cc02d85590abe2d0c4ed455f8cce22cc2ac8a270be6289c34e93e31429156637a805a84334db42ac8db6842f03dc62c91850cf1016e02d92910052085c594917f1289085e3338029042e19ec3fe90f9249e495ca024217842e016c9488a28842f016c94882170052086210bc217128508663338218842f00a44a240db81ee1c7c92b405b8cce016c1c3855f0946036c014867b0ffa43e452b867f0cce19ec3fe90f926424c7410b91ff14e919fe1a3864924a9157e02d8387000e19fc18885fd068e19242af85611c7a270438a467f8052036c33386790ffa43e498e867f2642085c8ff917a8e2b13148ab467fa63a29f202dc0290cce19ec3fe805b14be036c54083c1896e25da02dc0290cee237c2fe8fcb06e2297c003823101b60cec53f8a8309f625d427d867f100a1d1c40187150ffa1d8c079844318260f0420e818500b626ac40e4a8381b6297c014867f0ffa2a0649a8ddb173129fe014867f100a1d1c06d85f317322bb422b8c1294bf036c52bc8f1280a28a60148deb145d26ae333867b100a1d1c3fe90f91d2a297c0af8a289333199c87d932091bf036c01489ab263a295c53f8a5d11bd244e69f932091bf237c25b8ae7122632da46fc8df0a0632dc34f899894ff113433f87fd21f24c8487e89a912f645ec2218d9894af276c52b49ab81b600a4251867f0ffa201487c874714fe128c06d89ab264225ec60989930a26270a53fc4a314af1944014867f0ffa295c53ec8f122e245ea52bc6a5142a23dc699895881b700a452b83871d3e199c89a864917da0d1c06d4a57800e4bdc6de8431261214a24fcc67b0ffa43e452b8a7493b727e425b89da94d31b1c13449f993f212bc4ee4a5f95ce244c8bd4a5d83aa2d5252bce95063d29364d484b712f50f761ee84d09473089446d4a1391b629bc050822e939b198434d8ff320c629d24e5c07500e2027405393b6938301d446d49af949a28fa4d3c411080e39c24cec9c1156d264610082d89307116c2528aee92fb48ac5904979822a04b24b7c8d5158d1f2e32987ca92d31f0c2a549678bee2e32494c5f71251258e5af84a916590b6e91082da92734b1c5b1461f8c3e22822cbc54f0b2d24ce2fb86aa917722ec1908a38925317ec4da492389fe4b2219bc301066e2476180819521712466253891c921b17e44d44907a2c60e9a480c115025523960579246918b2cc48f58b288dd31ba46388d430e26231245dca6906322aa236ac66d0daa392441047e38d3622ea2d3c5a70fc5237605691be91b74eac13048d586ee0dd459048a18ca6496a423c51f08ae4052422c37b165d169e2d38b7d0a1a2d623f1c5a7172d1f865868901171214345b247dd9dba3fd41678fa0843f05fc0c08173225e087a3c9c2831af51c4603e8aa28de7080c7da46df89c238922d1c6df0b460efc1d983b91c351b866df8ddf1d851b7e2d186df076a0eb471546df9c420eec819439580460e5234cc48f0d86146a2d1c5a30d320ebc1d88e308d33389c1db90468c37140c8c1447588ea2bb22efc6db262d176e2828d468b7300641d245a3a06e40bc1de8e1c8b43310c8b6834e8ae3013c1ca4417882e0d322b5c6f122260d2a2aac5a117ad115621784548a77298c8558bd68a6f00b40158076835702ec0d5451981a22de2288c0af22210dce1b98511077a0ebc70345119c220ec480244d996c22e1428b8bbe88c3208c36a445788ae118226bc7110f4111e62e2884288eb47d4579446fa6f247a42a14461968e2e8428b85a288af280485385a28807116c5b143e9815e46c21b9d0111c160edc7ff405d86a60d3402e828515350b7669b87c105570ba42a142218a06236a10bc50309ea2372041c1050105074e2fb8dea81e712dc514845720ad001e003802901e6199c33d87ff03a6085c32885b90dea1aa427f8df681e7001c513802916aa07540038a27056600a433380f3210603c411081d3042e239407b89830a0a392c4c8897923fe4c749994221842e074c07986f5263a08820e9c1d3000e03cc5138667005219ec3fe90f90ff643b44b1932112dd074e00380f300f615b400380f3042e289c33380290cf61ffc159908301e21ff487c9293039a01ec15588050e8e0b742fd85ef134e) (ReplayFast.packedGroup 6 0x398c54b494b841e084c6f34945815e3242471c1f311c524e6966913b04bd0e5600a8394925316ec2e08ba49227124c24b863f0d72163247cc66d157d0dce8868372919f17cc46748eb8b8a138a474c29b1361072e11281ca8ac3158446f8e9e91c3123c1c290ce8ac317f42b081df0a35237e32491b320a51f8e6d887e291b3143c8758db68393428c0e448b38a0a13049949053070a123a40ece4f221a161a402c93d100a2882403c6550cae27c2402c0f71645200e4c380f711d108fe329823e8f530a6c4ac46e983ae45ba313c6b70d8a0d4a084c10907124dd2312c69b0f5108fe37486250c4e08fc2bb41db8886076a3fcca1722ee27ca0e4c1c911b51e3668d84928f1729c47c247838bea35323b8d1e5144d1dbe12b861a8ec708949c2471f80e601d4038938704cd1bfe61b8a268deb141c63446cf87a216c22a8c0290aa11a5e894834c8d230e84406843b2359031606280bd1c15154600881cd22f200440e68d8b0cce41b42a88a268c5700948e1448983ca00420bcc48916c503e62b4862b0d2203e428185f70c36073432881790d3631ca348cca301f318ac28185f70c36073407c462b8b7e23dc30d81cd22f10c1683090ed060918861c4849689f313e44e240838a2e020a30fc37b08f9186e0088006844313fc11045d38a0a44c22e3cc331909139635686b10a3e152c200800d0892471a25ec69d2511058627b816088cb47c476c419184fe06421ebc65723ed0b4e3358c96843313fc3fc421782f6038c5c041dd83e62e520e8c4b5042d020e22f84e4802300a41eb801100b62ec2008c0110bee08640e882d30022020c83e8a66802312f40ee84650022016c1848b4f026a4f5225ec08300b62e32169c08303ba0744008831100b6449c23284bd0cc22d7436b87fd0f9e19845cc84fb03b20b4c2bc86ff0c560dc4078937508ae19345878b7e897b1b5c3fe876f17224a9a041c1dd0022016c23284bd010511961eb805b224e198434d8b0714e907760ee83d783a2016c893922e83bb016c7f986610d361b3a0e8ca2f00b619dc65381d100b60f5c0ee8a2722ca119436b87fd0f9e32541b88771265e2782232c9e91bd507760e883d70dae1ff43b787cf0dba141c0ee8a270ee2278489889ff0a16425c50541dd8dae1ff43e781dd144d0fce19389c887af289c1f986d683bb4e944f841d38baa35a20e8c05b143903e630e861f14e9004602d80f9002205e62df8bb0802305242df81d102f2074c2fd81dd0a120c4c251810500220f5a0eec46509f61e320e9c1d10cc21a6c58891d90bf64c020bcc1d10d36194497485fb0d561d442e38179264227ea0e8c67725a6418c65381d1097a07544f7925883a319dc653869b0ca224ec6729320829316fc4d840f980b607740e980f9125217a40a48d9b145d052630e93570ae6257207cc05b03ba03e42e9866103a61b5c3fe85f70f9e20a41b886970d3607440a4869b13ba4cbc47891828ba7016c0ee81d30bee198434d814901f61a444a941d38f061b5c3fe90f90cc21a6c0e985fb0292171e07d92931421119607d92591421074e4d284fb0de903e60ee805b01f21e0c0e9876306f6375c4148a19281e1f5a0e9c9ad1bae262207cc05b03ba174c0e985d301f226c20eec6210f1617a438f805b0982171c232861d1006077430d88f890071ff49dc44658982171c2f4861d12521194475478b8c42016c3c1ca2114ba26d238fc62100b62ec44e1871f10520dec3b1cd9b13e91c7e389880327711c561bd83771591188638a87630c421b5c3fe87cf00b627342fb882906e21414330869b0982125c07889f88c431d8c02d871f0bee188238fd0630e3e1d8e26085c68e3f4adc470471580b61b5c3fe87cf0e2a1c7c34b882906f627c238fc6d70ffa43e42fd8deb09fe4c844f547158e2a17dc38f474786f615e238fd22f1bd613fc4a64715930213fc37ad0631bd519fe88486798246125a310d22f1bd6140c46c45c7820a0ff42e393068ba72c449d689e88b8f41cc0918f4a8abf3934426455985260d3a2a6c1d51eb5145634f869d24a64da227cc047142512ce9218adc883b1a6c34e8b5e8833146c1f0858887b345fc254891687072b541c18ae287af14243c1438d801a0d140a1438b937e48221c1c4af1695086627d8dea83db171c1eb417187160e0c65e41018a122834013848b156903e62fd8dea81e74dc48b48a0a80b7199c02d80290ab203cc00380f9020205c42fe907916de19ec3fd90ed0cfe00a40b893451b0e07b41c386670cf61ffc1e083d882e3128c284866702e24dec62941718cce244c526410181f2016c00380f30ab20acc33380290cee19e43fd90ed02e217f483c8b6f0cfe4d146c381ed020200a433386790ffe142410c83d883db14241a3894b213504069a28d870cb60e1c1c2838d269207b408090af0ba504066c385091f32305c0808ab487b319445cc8de116d9086633386790ffa469427d84f882e3199c33c87ff133201eca05931d0ca236cc4d440f980b61bd4079c0f3043217f402d80070cb603e41a386432196416207ccbed08c603cc25182190bfa016c00390790ab20acc014865b01f218848ce817122fe32da0b8c4b317322db45198b9481f3141c36e90cb191a320c96d843108a20f640b840f380b6001c10c85fd0cb615645b790790052199c33c87fb21da)))) (q (q (ReplayFast.packedGroup 6 0x31c73a81f1152b10447ce4a859afa3e7a2aac427014634146848555150a39d406380c910fd2a162138bff1f3a279611a84111f4115561e885551029109e11a8fa11f4a109c2988f2e887309b484344279f4a2a542138f9f06d2279473a80c9087127967d28a95084e3e7c1b489e51bde033421ccf9104e610e47d449e5846a3e842118a93016627945498fc4884f08d47d0842315262a643cb9155084e3e4406480cd150a39d2213c2351f4209cc7d484071f3a109c68f81f11bdd2a762038f9c95332a4c11a8fa1081a39d406493911f212a5611a8fa11f4a108c54a8e75018e03247c88a991bde3cbc11a8fa1152602cc3cac0530f2e1e548aa80930002017a54cca93046a4e447d04a959e5e01a411a8fa11f4a2a540498a99153710347cf4a9980a637bc0318498952b2a4c11a8fa101661bec208840d1f3a3e7c24c83c9261637ba549c2351f42028c1d58a931f460eb48798f9c9527028c5498bd11f392a4e11a8fa1076237bc0638615882239d21f1c4071f3d08d611a8fa9019e37bc05180a107c6447c7ce83b71f4e167430a4a91876a0efc7ce84271f4d2a2e94b8f9c87c742ec1f14a8981c605321f1c0cb1cea3e7c18283c3081e3e7211ac0cb1cea033c6f780d11f2208d47d1911f1f3a084c7d383e309322a1e2078f9e950b3f146f74235a23e3e740688f9104e6033c6f78053019639d401580691e5e02cc1da8b3f0df608d47d2842b030a1d6a11ac0b301a2033c0658e751e5e447c7ce8def00560ed459f8a070dfa468c7c880a1150a3be40ac823500fe3e341188bf2950b1bf48d186fb01a23e4413980cf1bde014c0658e7500d23cbc0598a8516261d6c7cd81811daa45440c98155046a0bf47c64a8588522a0e85d8f9e950332cc76a4a7f98ca318c3644a7d8c22406a538c1e5054e3d9a52bc6750b1919be253866e928f251c516421f843e08b2525c0f10c5319543144a458ea24f12162c2c524f21d842bb82398e5a08e2519c69b25c11f5605d87ec8e4702ec391472b8faa03c43954a298b060e3a50fcfb51fce081c71349e3a022402c2068e8e93c3175497f49b38a26492c852495ba1ce29d2401c80312b525ee0f281eb19ed0fd6a0181e283d707ac50f81d912b509f6936834e83d7287c4d9400f9ee625ec00c88b303d642ec00741eb803222cc4bd82cd07ea09f402b86a3004a0b9c85d800d06921b9c21482d103d608b48d481b30bc6442c10f82311a5125ee012916d03ee245600680af235d22ce35180650146445468a48598db22162413c67526710c1618289e08ef7077c0f088b28ad71aac95a8a74860b0c14578861b039a2d54182802915e1106e17084cd07f90c161828ae513c24f1486686530bee45a456d430593c22b44579841b14960c9c2b5841b149625ec542833115e60c9c15c88271fee0c143ac877b1d2a2b64078812f021a32cc7208d6b1e062b7c2858157191e24524bdcaf30836292c19388270db627844758ad115d215ac63d90930c7a29143b390f925263a5454a81cd01e225ec09985fd062228ca2b5caf30cda128c26384cd158a2b7c22d85130d1e46f4410441b904e2bcc2b5829714522a1419089e30cea171499c88eb0946131c2668ad10d6e2b1456f8e032132106c144940093c70a5c5148a8513c22ba44f18ad115e6145c56d49e395e60c8415989e294532784159882715e61b6c185834b277623ac568831715be2ba428989e383e61e122b5c9e1104e295c36d830b11d615ac23a89e28ad727842b5897b104e295c36d88eb15d207540f98f5b22763d3a4f1cad10db6209c57981cd25261d6483090a515be13349dd840b082d15ae4138a570db623ac1858a710ad611d430889e291d719d447549e3904e28a44f18fa894e317f441392d115d211d43088fd9227636ea52bc9e115e619b4542832110163ba419f81cd0efa43e465085fd25a211d24f1c1f315d11e1633682d913c61e1250cc1d51015209e50c8ae915e6278415982e1150a266c19086f7104e11d46874a1995ce19d42e28a570b1a128c50c8e0320d217bc1b88ad1098e13345628abd15c1286650c85fd2216297e2ae85c50cea4bd46309110943319d42e28a570b1a157484c836114324bd252bc9e115e61adc36d86d925a22a1456f81cd2582144c5684a4d83e60856990829b042929161938df494670b041a34a2b80522d52514c5fd0aba1b6c33a85c513b642642c685b11433444450bc0af17a123f605c88fc91d323a45554a138536267a489c4670c7e19242e385c525ea11a432686450cba163448986b7038a4b42508c1e103be009a506c53700bd27e62898e3892db28ac4b6821304163e4a4b6cdff041237c2223c0c3088d179e2f389cf03aa25b24fac6c70d8627ae13382690502445a4f4c3c91059277635d86b7054e484c3b2826693b717147cc49cd955624ec0d08b8c9053154400347e19c12383c2708dce8f9f1f842a891448e9f00a43308a748bf729142d144bd859214a220ac4f50979091632985fb0f9e1d3c3758829082a09124e0c331001926ee8cd83a0935b195c84a49ab820a17d42a449a5820a2c524ccc5b70a9e16624c4c24703c926062ce8d0a905f01b441749778062017c9cf80bb1e6125d67c48fef04023ef24b2d21b050a46224a9c257054d25464a58f7d1fbe083470b494b929637fc1088f5c929b) (ReplayFast.packedGroup 6 0x3047d08e751f2200fc8838a431f4e0f3c205885f1e9e162c24b8878807708d47cf835700063abc01d856f0fa23d3a005c2351f3e01bc0c1827f063a37bc0018eaf231a48b45ea871d232e1cdc2078e75007e098c8398155046203843f58f910016344452a8f8c863b014c1da80bb223a0c72165c299000604cc1ad8fa5059610c414c81c721223e8c7ce8fa707660f3c182435ba23e0b2e14c8fa300063abc7d08533059637bc0168ab08597044473a82991f463e842998fa506b2071c03888731f52067411a8f9f08760b2c058826b050a3e4434a879b080e1c147ce860b06c20f2442743599f460eac1d688131f390a6614c8fa4859708d40e38817033a33544244299846a3e7c0e38bff1f3a0a642038fa0853310ec29f8c30846b0fb45414117876a0c12088d0bb15363e82086c4430609039614382931f223e6c070c0c1184102662068391009639d2049c0031d5e066c0cb8ed51e5e3be40ab8778800702641658f9d077a0b2c11a809900063414684842f021a0384282848f0c7e193423393cb17ae4cac1d5809281c3039476a80e105963e7411a8fa3022e37bc1da8358821b071c04c800314de39d438086ef01ca3b542958f2f0e2e32cc77c40e58132000c29581c71a0a3424086802301ca039c0718ef905320d6c0888fa107c6024c38086ef14de3cbc38b8e7487c710bc1e690b086b70b2c7ce809906b60ef621c8fa086b70434011907a8533039c072802305963e7411a8fa31a0a34241d583ad07660a62086c10d059608d404c80031a0a3424797835b1bde01040858505091e18fc326846710b24f2c977854325ee1adc21d88190eda2f5c8f780ab033a0f5488b8f9b1f4e49447c8435b846a0164098435981323f146b78e74863b00c459f42cb8222447c7d04111822239d42068a8285333e847d3842f216108d60888e75044e3e8411a83c5152908d611a84991f3d08d61138fa10222103473a4227838e10bc1e584508223071c537809982223e7404c817f885a3e8204cc1111f3a026473a8f2f02ca3be40bf800302aa14ac0e382271bde00c405d81a50e76455402f83ab1a01089e0e3842f079e1142088d11f038e04448b98dee8223026473a8f2f02ca3be40bf80030a5605547d080c3034a1cec8aa816d0a0e071c684805902224d047a787b724661f4443f83c712e504461b08fa107560eec14c40998006055429580991f3a04446f78f2f044e3e8411a83ab07760d8414ccfa3091644aa11ac0b51f8a2a143808fa50dde4cc2113c099223e3e72088c111000602647ce81250a86061e1e48812822302647ce81c7024a0f6c08b83bc8133026405b8f2e8133000c0888fa301323b5409281550a56071c6f784111f423cbc3bc873b22aa49947d3842f242d026604c811182223b540c384651df2000c29583b51f8a1c0437787171e5d061e540811189460434208840f1f423e7c9e48130810b21d43fc4003800608d4042409982363e8a042c003085e021463f8e74810b02145438f9c812737bc7e2887f112241fc73a4085844e0f0c001c0931f3a089c1e480850262038400190ad1f49000e0428fa31f42089c04c815500063b5408b8def1e5e0eac94693eb0e7d000e04c81551f4202147d182270756063c24e82991bde061c39081111e5e000c5d1429981263e741e48226813302647974187875602fc211852d2481026604280931f3a089c04c83c9026102667d080851f4614b411383ab022e37bc3ce818501861e5c3cc879522aa1bbc7e29341035639d414c8f4f20fe3e42049c0851f463e8428f8fa51e5e024c76a81171bde02645d640938186024c77c80dd01321fba049c43902ca1852042cfa1044e0eac251812502363cbc6f78ed5078a0f447ce8fa7030e3e940498ef9010a21fa0c3d39f0e021bbc06185310ef202660aa8438812714941f14085a73e1bf437d8721047600c40c080530186071c6828d031a0e342403580dd030e19cc04280930eb63e9421284211f523e7c43985ab06d23e6c16580990d9606bc0138103087102661ac835b0c6102169cf87030e0e00c40e3826b013202147cd84470a623e9421d93d8810b071c18e8277262605540ac8e750492021221cc1c7082229bc73a425d85663a8474a4227844e3e740e384991f3e101c12e8fa0844f089c213c04f0fe90ef63da8130844f0ef41138131084e071c48f4227877a3e8c1138fa108720eec232c1171bdd10e61de8fa3044e3e8421390b51f4a14b408284991f3e3e9456b921d2565109e1138fa1084e3e74216c4071505109e08283bd044e3e840e38bcf079239d46f7802b1f464c347d284230a5a2ac21dec4c509163e741138fa109320f8a113c2271f3a08d47cf81c7020a29bc17cc40f1ce908d60e3842d08a5089e0e38e7283e30ef418241c793ca39d40638def01923e441748fa51e5e08d47d08a9303e23e340e3824d140d07c6029806d0871071e4f28e75018e37bc02980c91f220ba47d28f2f030a08d47d08531084607c432586410c9a02cc0508d05038e089c23282f91df23e6c035833d199d07c62138f9d03e2279473a80c901460d841d083c710fd109e2aa8fa303e237bc4f28e751e5e08d47d0853301923e442138a9306e225dc38187070d2a101c7d48f9f06d2126440c859d07d5279621382351f4227947ce8a85881a2a120f8c2351f42)) (q (ReplayFast.packedGroup 6 0x13940ce800f166907b60148149083a17bc65b411186b612a459481ed06b612a49b181490be204420f6c35b09524d8c0f68149163a0b6c088435b83da0d6c4148b4c86b717cc20e8149005232da16dc5f113dd07b61ec80f305b60b740a4802903da05240148deb12c507b634e8a7506b628140e681ec85bb0b740a480290a2a32da16ec2dd095a245a16ec029142a2d540e6805b12cd064e0ea898e829313d416e8149226a118c333842d06e24eb40c942dd88c6128c0a49135085a26ac3c18e3508ce11a45ba805b14220b720a4d0fd070613ec3d38b43265e2dac333837102924bea1e0d20714cd0e0e87e84570f4e13bc25184b30706302c082845908ce11a424b83c10cc20dc40a480290ca2228c31a805b039a284450a807b1346299a31ad07516cd030e0618dcd0402372a318c51b0b9d18a68338e0a8c4f0a6c4d4461f85664b041908eeb04021e1230ec751108118563498a668c1f0c5436192ce8bb706a45c945b58b4a44da2c4c2b30f623a521bec67506f915ae2a793c503b216dc74e45618a02155607b823983b20b1c41882390ec115366d08e94820319b408041c797a6071a292c057105d122e89b893883b70dd40ed446f89fe187a232c65d0bb5111e9e9862a887f15744ed443989e63d12216c509134910a618a871e87eb03cc51641518c6a054435786b30d621ab459e83f504aa2e740ca8d5085bb012c16e42c187c20b02210c29308dd107e0918d6687e304a433f40db8a02036a0a5c507029626921f7cc9f099a4b542a2930d07ce203c91e801521590f8e28292f71b7a431c407930c877b0dd418243b58b8a41a21abc2e106ad0d6e328856a86b3073402d41d18f4e074458b43578db60d32195c5fd04cd0c9607b8b16863f3af43468ec8863b27f497842f98b8a295a0f1c01d00263a8c0f142f181ee18a2165c6030646208c914429986ea2b4213fcb9b0b1109de36b87fd21f20b1c18f93711bd509c63348ee8848b2f8c7b84235865a3b4a113c5e9136a075451041d783d6337a0e5c61301f606842f341c78656479a0d1c65b27ed03ce513869d280a00a407982f113e103ce517869b01e6285427d94050e9d03ce28280f3143a199c07c89a506e2064e5138149805233d2079c14901e6199c46891ef168617bc89a802922e229d20a4ca230cc6282c34f84f5029203cc43288d1070e1584014937114e9052627a869f0cee288c3319165029229d2079ca0b0d3e13d4517866101e6459498040f3945e30743ff805b0ca221943bd80f2830f154450e417f83e6000a0a4c5b5145905069ef812e822300a4825410185360c8477440e9878e4432072c1d7129d038607280e101d226c452e8a1c81d3039407086e901d22d544ac40e981c20394374861d01d227543d493b9048a1ff2074c0e11b36039607081e50292329c17185bf054e23a42a640e1854e26740f281eb05c63d6a06cc5730dfd030e6e48ef3040e3bda04cc6c50d6e2f1c3134093a08640ec2078e92805b02841438c7c8007000c797400b85fa1b9a001c00b01263e8429880c3022239d40708f9d038e2f3c0aa804b0112036403882351f3e000c757836101320e4c23685090c1e039476a933d005a0c92072c19301d24d240808a1103950386049817e81b3024c7d082351f3e2a741d58093022239d40058fa10a6206140018eaf038e0f246f782f9012d024e1138fa300063abc11a8f9f0016447c7ce80d91df232cc04940d981b2055c27087eb0e5e2b4a04bc02d00772cfc8c39160801708d47cf8fa5001610847d08a8b1f4a0a6411a8f9f001610847d084291f5200ec0018eaf01c237bc0168b3f0e021bbc37d8745012e107c0e3840f07e20fbc73a814100e23be40cb8911016210fc7c680e51f22055465c927f1e9d03867d28299046a3e7c00584211f420f3c049819b26b22032049c003025d00ee7d183ab1026024c7ce400b85323e9401d800b06b23e82005c00b1f520a647d1803b152237bc07091091f3903860058fa905323e8c01d83ab01270ecc4c08fa68077002c7d482cb1f36060c14c8fa31f4a08d47cf806f00063abc0e3803b1bde00b405d8b3f04fe1bf4380827104ee468c3778f911222068c04981971cea14cc77c82491f42055c5bb8a1b1f3900ee0058fa905963e6c14c8fa50006071c18e8187007609dc0708910830f0a647d282351f3e0d5c7d0818715390d5e7d180031d5e4a5c1e7880d1f3a36bc23b8882863b3e9414c8003018602dc0608fa11cea3e44038843f01c3066c097403b80163ea41658f9b03060a647d182351f3e01bc0e3922d0eb6468c39b81a31cea00fc3d98183046a3e7c037922d23461d6c39b81a31cea46343c387ed01c220042958f911f42417488383db1f4e00ec7ce41a38306000c757815f02222f2c07081a304623e4419d892c84ff014c18e400b85323e940e3800b07560d6499d8fa080170b2c7cd827f030608d47cf806f00063abc0058def00a600b405d831da23a2cfa005c00b1f3a061c7d242f982aa2f3a005c2cb1f3609fc0c182991f4608d47cf806f00063abc1b88477063a37bc005840f1cea0d5c20382631f4239ac1e78882801708d47cf806f05323e8c1658f9b030609fc18e8def00160be41abc3ab2389002e11a8f9f00de0a647d182cb1f36060c13f831d1bde000c757847706e23e9400580c3016e) (q (ReplayFast.packedGroup 6 0x117c27587bf0e6a058c0788008811f00ec45a809500de01b40d287e50e7a08bc047824309ee4662121c06f00da22942819180811f22ac2fe88d30db206943f2873d0fce1d4c32c81db00d601bc5ef888f0a0a3044047422f80d601bc45384ed1135069655d88cd11a601bc03685ed118e058633a85c5111900ee04a81db00d601bc034803b115e22040d0816108be227a01dc06b00de00ec5f4873321ae13a44554167980e219a04bc653126502560008832811f01ac036887718b621f201dc1db10f9002628292ef09823cb488d8f5907fe15148a48c008003234c0ed80010011002e33a91b6801301ac03788b510fa235c45584e90a1e1cf4412914e800305540478009012a01ac037806d0a561b642838001062a002c4e9816704a242ec78081651d6a3cd4117803b1fa2152c1d58097034a37e439d83db0e3a1fac7e7422f80160c54117416782ce42ec73f4167862a002c0b3822f897e0a620b3c6d90a0e1514034806f02ce0c5400589d3049e39c41258e830db230040cb806900de141c1008e770666152c94c820d019e37020b3c31500161cc42008e510531002e89e8b3d0d4649740058915045d000636c806f00d201b4000913d23e230a4696918b0312257a000c1db000100ee28386d925aa0ccc8164001987e059c121844b09921b64295815511620bcc0b2800107ce048c8494001875642ec000809500de01a4737803b1b810bce264844b11621b142a490730f82005428386d90a8a065c4bc41678486132428386d913a60bcc2a282f502ce065c65783cf02590bd628386d909921514187855305ea05b483987c1002a42b409642f5918e01ac034806d1cb630042c784091cb2399c2c983cd1cc90bce28392d48487218c266824313a62fbc27a88aa84871b64034806d061e313c647850b05e60bd44358869120e19d417c858d10e216cc1bc824285e701ac036883d107e20ec33982f310a10bd6035806d03aa0bd20edc1db11a60b7e26681108533274c5f784ff111d076e45a88d305320444263888b099e221444a81db115d0a6608884c7099e0b8425186db00d601bc2c082df11120a648ed42df85c21b6c08884cf098e14f43df8753228e117418587a700d6168c4498c9d05bd168e08884cf098e14f43dc87a50ab60c122c0c53d0f721dd43d2885b10aa215c22f850d218219bc2c0886088bb14f43dc87750f4a21ac436886908ba1434860866f10e2160647588c68a7b01ac0378bdf209a2222299c28900050f061e08a148a2b1a8c4e044b3a47609a2256c02726924e3a254c6e91361119630a8a1488c7080c7bf44599be614cc6ec44378ec601ea216cc5518ae1b22022c497008a3a2a088c2e1022110760dc91f8882f38a47db82071fd10cb6196830487fb14bc3c5435b86b620421f1c3c710210f660fe8399815e4a7a1c1c5fb06090d8e966913b04c10d6e21d88190b921e3a14ac69f05290d5e0f98a22869707fc8a98e4d255d0b162c085ce832713fc0ec85f706f60b12072c19301ca27ea0c9c1d903250cb688685a285b709a40218e8084ef0b3459b88b2825f05040bf4111825e044210cc4a7060905261d283a7004a0512088c5df04322e5436d90930bbe09dc2e58bb702222d5c28984ab102a4052088c6db2126177c08882db029209dc2e58bb709ba18f431f8ad1065a0c5c1938eed148d0cb634788bf103e2b0487c931b0d310ba6277848f0f4d09de16d827703b20444163875f0e261b6c84985b305b6076482085df176509de2ef8ba4829305241b882db02221b6c84985b30bbe09dc2e589b721022e9213bc2190bbe2e5436d90930bbe173c2c1814905b62d5c4db8305095607547b7414986221b6c84981490db6105a10cc2190db6137431f83e3212508662ef8b2507fa1b6c2ef909304320c44464827726e64eec20b83ef033a14f41508bc527a2098c21b8e8884330ff408886db2126177c49f89b704ee4c348eb807d00ee01045ab845b0b662ecc10c8ba505d2172c032432596b22c9c4a08aeb08b61404253929a85bb365431242db8bbe288a13bc6db09ba18f42ef9093255215142a186c7082e0f9c0a483fb0c6104462ef812f0222288a11ac94101ee2c9a0f6c325126104460788111025e177c8fe85df025e2c9409785df1446195c07886db09ba18fc09785df10f6169c0f68b7b08be41d45d941ed825e177c5ab4149978a0d4a0a0ce4d22760d2a097c5df03e6000c043ce4d2276021a088c3130db61374320835706a604bc08882851966066400a8a0f1a2243c2088c6db02820d32052c873069d019e16e8111000e0b6c25182dd0222001c6de92f708621b74055809f033a08d405280670552434a052c6dd062211943b7834e80cf044416e80070296128c6de80a525ee10c40ce823508ca019c28283f1260e29dc07881ed0cca0524014861b039a09dc4ad42358c8a0d8c64340a582220b740038dbd0dba141432e830b177a02940558235032e0cb43b790c4814b0b7408882db000d019e08882dd000e36f497b806706160e64052915a80cf019c08882dd000e0c441cc80a505b5019e08882dd000e36f497b84a300ce4c341cc91090d8a321c9418649020e203c30d858703c907b600381ed061629dc0a480290cce245c53a42db9b7a456c97b41ed82220b740038dbd25ee10c436e85050cba128c0f686c922b6) (ReplayFast.packedGroup 6 0x1ad432c82e327be0d3a059c65b085e01d631583a080e3196c32c8bf500e23c7c6b440718002084c69d403d819a004e2dc8064800300048af80130002126432d86590cba0e3c9698d8f1b3e101c6c140138e160006000801300ea0074038870d1a9500060598001007a196c14c40b3807a0f5405980010cb60384151848903ad038605980e10d82000435a834d007a066c1cf89c683370f4409840bf8cb6196478f40b3807a000435f865b0cb202cc78f86a6816700041a2803d0cb219741ea83cd078e16741e88b9f181236046cb8d7300a602fc9cf91550165060e32c865d173d04868ec897c81c3000401e86bf0cb618dc31986390cb2197405080ab015e0a04141828705420a640e386cf1e3e418c1ea851d0aa2149c3d380f5010a33043508a668003000414186590cb61b0435e80e106aa294a059ccc51b2e36a40c183da800300f40908a3f07560a9c1189117055a0d540598af7216e066c2ad898b0cb644e432c819d00020b8c6b2419d8cb20b8c6ae40018cb219740008cc90a620f7460d841119750006211865d0f4e285458b80011836104c2ec400180a606140ce80010f22308c13a8c26833b19740aa80f7225a31246268a0d0a4a1bea0cdc65d02420a9c1568af70f4e42dc1aa9117046228fc1d5819b19522f9c6798ceb183e14c43c88a15162e104420982f0833704841568af70cb200f432d85cd128a18dc31980f5159a185c3674121850e18cc31b9213007a196c32c85cd0d9e0f5417191be81eb196c32c865d010a22dc0ec91d916a103460ab8ca4807b00f403380291ad2369c26583d307960f140908ccd181a367c6c18c89273e060438086ef115a0cec0d5851f22e900f611f833b0d7e196c31b86330c721b0435a86590cba1af45d580d105520a840ce80b1081a03d40be86a7099615141e791e903360b2409685b1055e03c49c18a5312d2055401e8ca71aae29e201ec3cf075633349d08c0d19ee00f4911419d8cb619641cf857681eb08fc06882a9054210340ce865b0cb21974653840d05520a8405887a7175618dc31986390d82185c2d892cd123a29e43508d57151e19649a1865d0cb62cbc5d780f51245067605886370c66185c2d88db505d606742c78dac85d7196431c86c11af24b3448e8d3514f20bac65281971b5a1b445df440d8cb619642bb42a98cb618dc319865924da06dc1548581005a4d42068c65b0cb2027c05180d101920a8c2c481eb19d6307c85d840d19cd08fe2d180d101922bdc85d865b0cb22eac32e86590cb6169c6538b2f0cb2196c32e87a7175e2e7c0ec837b047d17663c8841105e1169e6cf8d8f081a30f22d1c9452426196c31b86330cb202c40168577a6a215da2c7c65b0cb21f3a2c4c65b1ae245f40f241d78cb619640f281d68b03196c32c897a8aef19643088bb51b69156e32d89888ab32ea43018bb08aa3196c0f28cef1a2e080c60444c18a0e13021a1c3430d55153632985f925bd04be2c8812e82a71a8c0a9807a89831a8c2604245848a3dd22a4c97f142914f628082f083a328540e8892e88bb12d422e45038252025227bc45b169d13b61eb86a50ad512c634f84b089d7095400844e9a272004210bc313042e4c62273c2870ab11366289861e86c7063c1b14235846a28921a1c32105661d543a886f7067e4a4c10090c2864b4c846568342846b08d419244c1861e48ca25bd0df0c5e309223ac40b106a162a237c51712990e2e32d838a88bb12dc58b400180021f52204c0010fd90646000819087b7000498743738002356a1b1c0010ead0d66000871886570004916432780021d6a17ac09d0f69064e1bd81d90bee064c316862f0aee489423742f3a26e0d8a176c8df11c2124214cc5cd02c6173a128c2fd23bd093e1bb89d88487131c088424191d61adc968422fa38a0b6a0f3d25701ee48520edca131541069621b8cbc82cf03dc2c44163899e04420a9c30f13a5025604a80cf238a12644f1409580ca1ed48028019238a3a3c83d84112021023e259920c80f30c4436d8839108618f403c83530546023c2ec83f91f3224a4182408f8db60c441a6831706a60a841518843227601e441c8641193e2dc4448808f0c1a03c40958cb3033243c2047c003041618447098593118a176c5ab88bf176d01e641c86410222210c36d831100f232cc08f8353069a44ec0cc8697221e224203cc5d9022208c419d8edf1e72060403c91c5024a3a3c67e909d1d7d01e618886db06a6210c2ec8c9f14fa11d422a837280df093c0f3406da04e3eb41048fdc80d701bc53c8c8d235a0c4c28386dd0296132c59783f516c20c140358b85055e03d4078854902ea01b409a8d550cb613645d784e721b246ea037c14b07ea32341898507165e01ac0788175026a132c5b0830500de48dc3b987a50ab501be1938bbe80db01e422085ef09fe17aa035cb2f191a128c2a68b8480d30c44195403b8caa206a004c5fd1b3a068a000c00100120cec00340098002002433380290cf5002643e80090002154446140098ffa43e4431800106b24a4a000c1db10fa0024000884a801300240ea88628013002414d806900da09040a7878105da219a004c2b300d201b414d81d502a50006000806b00de01a404788af106e00244498bdf0f7e1cd40b3400991a600ec04788bd0db2000441b88af09ee01ac0378069113e))))) (q (q (q (ReplayFast.packedGroup 6 0xd641b9805705ad000635f800109461ad4018854b03060002018c19b006200cc884865b0cb21c2c96980e10062048c18280010d7e196c36086b50cb2197435e8d8314fe062c46a4033860a000432d8659017e1c2c9698d83075a367a000c65b0cb20104000803325a6369a019c70b000300c41ea80410cb2369c32d9351006600046a48da7006218dc31985b10512083c6774041808200c4000865b0d82196432e83d321422ffc18281292776001c46a8d588083010435a80a500621afc09485450bad01060528031079e035c01880a5019e0f9c1fd803100021afc32d86c10d7a47140328269008202f409480f519de30e40588cc4817b1af400086c104d21afc32d86b519be10b46178cb5016305ec25c40a5816202941e9803081631ad435f854108ae368a052c6bf0d6a196432e854709a100ce21e80010d7a196c019803103ca1b040218bc90966098c0198031008605f45e481bb0d7a1b0432d81e502461afc0ba80010966031c89c8d710c724a040588293046500ce0be8031025202f401980a50062196c32c865d01f204841ea83c919ee360c23b8c6d13e5048607c803300620f546d340f9817a00cc0528031079203e40af928b0241057e32c865d08ee2cba090c0011a1a08246a040f98cb6196407c8cee817b05f405e80f481f336042b78bae81eb00c4094819c817b00cc0be803101f20f9c09180bd01ea311a07cc17d0062000435f86c10d6a1af40918c4718a2083c53f40338062000436086bd01f20a9401940f9a75200c2019c031238a00c40be812302520c1405286bf0d82196432e817b01f204840d58ca9183e33bc0af8919006506ae052865b0cb207aa090c001188e314411e807681f30c1432c865d130e200c62f84a71329029607c812101e206ac018806302fa047409480010d821ad432c916b273202920d5c3050b860484182818b02fa00c4000865b0cb204a46a48da70ba24ea42cf8cef0402345a0c5c4af006504860be80310d7e196c36086b50cb21af409083050252048c62f84b50316175453f418b8cb619742de8b1e824305f40e3812101f200c400086c10d6a196408e8063031608ec439834f22d5062e090817d038e317c07c850b0cba180401886bf0d821ad435e8a7f11f60f9c2a58b02824306ac0be40f982fa00c40c580f902521974018865b0cb2048c62f8121035a21d20cec12318bd03e607c80310d7e1b04078817b238a05f40188129031606740cdc3cf006103e60c5817d0062066c0e381d107ce0f940e9817d038e197430080310002196c36086b50cb203e408e91d9100a45ac8c889f683a71afc32d86c10d6a196432e86bd18be29fc2df812083a305f40188129031606720d6d1e3160506760ce8cc10359071e0918030835b197482d419d8cb6365c66488291719066e0c5865d02fa196c182845d033606ac6d18d97033a33246c08b17142a0e545c78c5f01ee498a0d5c1290061067632e845d0cb6365c66483af162e0de40e8419b833600c20c5c17d00621afc35a81290a8905f6018817d03160f4c0ce8d69000234ec0188d5f01ea08242998cde833b0f54018418b831626046b4419b819e10ca0c5c17d0cb20c1432e80bf1ab20ecc2688d5e82fb00c432d865d02fa35740c5830503360ebc3de8d588337062c32d865903a5062e01883d302fa1afc35a854a82fb00c41e780e18cb619644f040d78cb2196c97f40d1875a0c1205ec6bf0d6a31a2059cb1f00e303dc49d403181c2034405980710cb6196432e80d7039a00c40be8bc317d602f460685d503160f44604806707ea2cbc5d5847708e626b20c5c65b0c5619746c98bfc82fb1af400086c10cb607949be81af0c56196410982071a26347467d85d5075609b468e82310cb6196432e817d1a1a4e7c37d87030e8a1c1c10e859d07a2348468b869500ce2cbc5d7898316c105f632d865d1b2500c607080010cb602cc06b862b01a201c432c865d1a8a2fc46928cff1afe02f46a785d50062364c6a0403180620eac32d9139000216746a9842500be1bec292817d022a31d40c08cb081c301c400080e1037648c45e480510316351461584111a81062e07081bb1792014491880b300e2062c1038d1318461044686418b80e2038491881bb179201446018bd908222ff2070c0b301af035c0708be7040e334a070c20d0359035e0008bf119b6080c67f40d18166000432d86590b9a4d4460680d11a9d02ce000865b0cb202cc2e6935103fe30346a780d70002196c36086bd0372066a059c0e101661694606820d035633da070c0b3000216946a740b38002196c36086bd033a0004059818b17e102ce10980010cb61b0435e820f033a2f9a038c00100e202cc0708bf1041e2f9a070c0b300e20004070818b8422336a070c2130165035e1068cf6817f196c32e838e816701c405f8c0d19ee00041068d4e80e301c407080b2817b0004105820917e102ce05e80f1031602ca05ec0bd0002035c0e38bf1041633fa0e3c0bd01ae071c1048bea838f084c05e40d78002196c9c18bdd0426314205ec0b300021afc32d86c10d6a1af41e68c0d1a9e02f453f938301a3081c68e40bd816601c400083cd0796369c9d080f1181a353c05e80d70e3604b465980d11999035e06b80e1191106ae000865b0d821af40cec1b9259a066e9be81e481c3196c89c80010d82) (ReplayFast.packedGroup 6 0xd9671986df1ba9074e80784e11e0d06de11d8365070a0e1c33a85b3280206dc1d08511087d06de2d983a109322274a0080af036e1b940e94365890e1204489435d924223fc497893d13f22422079c52f251a4e8c079434f8862148202fc3ab00bd03ce1d580f2860b0ec4182433b87720c1219cc5bb06090ca62e0830485cf0ebc18242cd876e0c12150c3b306090a7e1dd830485330efc182427d89560c12016c0ab0059093633890da845b0d941bc40a786c20f8a016c0a70059087e0ca827c842f13cc46c41ed8c8e0a620edc1ed142906a61bb8304834707cc49b419f942a299c07d86a082f30bc41d1417785e22bf20b9c7d9070505462d28a06829728546208a6680830e74020406b84c60b6a003c00700d50426003894681e7001c25d40bf800e2d8205bc007177102c60038bbe8123001c597408f800e438a042c559174901be0608273017d019e96681fb1c9a4e1202dd1c50816023a014c9b705362aba008c8a91235001e003805b039a00a45aa80f2800f02144148ba9000e00a436b87fd0cee0fd44148ddb1275001e003801100121222008c007091220a45d480a510522e3441480b10052021436b800709e2474418b806f14d610dc008806703d24c943268109163d02164148bb080df20a436b87fb20c2451487040678ffe0c54414833925ca0fdc5a640579ae2272a01ac5f70e8d003600483130d461abc35686b1014a015c0068261069e0d4c1f48bdb0fd246bc0ba81230f110036052800d00ce00d40b9835d09c2134a033c31300ae01bc3578643238a106489386b1001a05d40918163024a0c2407880090f4e1a8c2758d63175e019c0c98084801b0a8435191f321760032037c6b10d5e1a8c4e28b3d02ed015e358831300de1ab435886a300120c4c0aa833b069e0fa488982170fd209348d78091045a087c17382cd06ba0d248d491dd00ae348c52440918d621a8c18986ad069e085c126800906a6473418b9403014a1abc459812302ea04d459e91f3053e4df427389e90b2a2ed40d4802923a205e2037c25502a205da033ca511aae27ca01ac7310719003e26481108013106c0a58009001e00d4058896e806b003c004814b071e1b7420d85070a5608c4189815506764b4c2ea8f411b0a02440ed87392346019c7a58e91016e01fc01a802b1f02107c71040679b0a47140e382591c423e041068fe2801f002428381a3001e1a42004c50709963234037841b0a0e1a9c0a58067005200248718441194e2cbc5d78bb909fe07640c9872b19d900262d9837100120f12033c4cb191a141c033806f89ca068a033c3290996323428585070d4e1124225814b083639b418983cb078a20a427480110c56500c45c8027037e06f40dc8067166a0db431d83170842156478f85b119f22e9a033c3130a0e500c2858e6d0dba076c0e3806f04ae4b0c9c3819f229a0c5c0c38cf90cbe019c5368e5d14410f2e0e68011175e07649cd43c5908a2eba194c1550a560cec28386a707561b741e18329079e0f341188f411c421e443918e91005e071c7c0432986523614030880e875b0c8447c4379890e15c21bac6d925dd0dce4ae89d70e8628921b3d0031ffa1384782435992b203dc4c2434591c60a6c487431d9ba2138470c43198d8629a20e4c55316ad000600081c885e3000469342eb80020c72171c00127b50b5e00089ba85a700041b342c9800228d2157c001215d0aa60008792854b000429d429980024682149c001219509d6000896a84db00045eb425b800216a20e2c001038908fe0009326847b00049c6423780024ab2119c001137d08760008c8083d7000460841e7800243fa0edc0011a8d075e000910083a700046bd41d18002298a0e3c00104b506b600085aa83570004851419d800242320cdc0010d91061e000864e82bf3cac77384e11e4d035e23792ba816302c400340bf88561022058c1870c36073424a8b54814b035c05f80b102be0c141ba846d017e0b84052838f0336057c182844d1ffe110c5b640a5817e1b6c052831311d6050400181f316f5066e05f841b0149035e06b8aa082bf035c05f81631541035e06b8a0a82431a3c649823681af02fc0af8b870242066c36c80d6833713bc06b84cd0c464f12090cb87031604840af418b8d36195c1a14183a3da193426385090db217d46278c8f066612f20afc183170e035c05f833b014a323c0af850b03b63baa0c1c18316ce2e1c922861f170d060e5c380bf014a323c0bec50b0c3d057e61f91fb0802145207cc2b306421d7207ac5f70d3603863e5861d012d02f625282d2814b02f45c28b870d36282c15980a51256413c58580e1099a1b6433680f50cae0c842829135157d029607c80a503b62a845c38a0b1432267a07cc0bd01c203e436c8b8481f302f45c285af0002038426680f901ea17bc608850505f22c2c5c38a0b12562dec07b815783e6097207cc0a5154202f45c280f90b5d04862f88b7e81f3038426682f9170e282c4958a6105662dec33683191ada07cc12e8157198503d60528aa081c32e1c0528aa11416035e22b861e814b029405fcb85017b282c30d81cd1455029608884cd141602940588b3b1e4224aa058c2431615029612187a702c60c1450a8927162e079c599404187d6390c1cd83968067194c2fb809720ee362485486f70c5a2642018c70f0e0a)) (q (ReplayFast.packedGroup 6 0x418c35c837d014a1a7c28284ef0d621a140468483091a0f8442e8237011e04440f282a7025a32cc0c381cb0fed02360478685033a171c09981110d720df405285090a0a13bc3588189042a0a54078848501fe08dc0a6808d02ea079485d81ab02be0d3c0cf4295852a124a0d5c08f0222418c2d9869f079a06ac316934f1142240a0d5c08f0222079483182a70b661a7c0d582c11ec23d8c2038f5e8583023c0f290630d3e044447482c10ae62852160c08f022206842b9874d1ea6269c7aa4215811e0444099819d0b8e1ae41be85b301b106ae95588f6833f3ca479284071e4d0626047819d0b8e04cc08886b906fa16cc284826307ce048c249818901b302ac05680d8830f07942d98e57030e15cc47b40d98a12079483182a7014a1a7c28284ef02ea186406c88e9010a3da20c4c08f08d219340ce85c70266079483180a50a12141427786c70222053428f8175160a067c72b83310d9a3cf2099c08f0d7206742e3837d0b66029434f85090a0a13bc36386c30222069c099804708d2120c24281ab04c6018416d89f520a6484c0e68189029a449c14b85e501b234e41ae41ab825a0454056878c8267023c35c819d09ba18fc045848d07c204ca0cec08f0356142436386c3022206740238467090a0854160419d811e1ae426e863f0c8218f410a819c85830b04131805b13e90b061d080ad052b1eec0964215811e1b0c36381ab0222069c28482150116011c2468583058204ca10ac6c30c9211a423384831422146a0d5c08f0b66141408881ab0a3e0854553808f02222a5c05285050a1a09f4226810d2089085604780a50a0a147c0888215089a0a9c0868295208a3fa4163c27d12990a5628790a6842b141450a85050d72023c5c689a905f2077410a41ab8bee023c2b481e5022216cc052869f0a0a13bc0d585e9089a0a9c95d85730a923d8a0d5c08f014a141428f856903ca142408885b30d3e13bc22681750ae628542a492c4813f16dc51e4047808e022c14a809f011e1ac408881e903561fc40dd86750d0a0b1c9c089450fbd0b1e5e787c904c64fb204fc08f008e022c24686b9052a0b1c17f8bcf04c63d6404f80a3059204b217fc08f008e022c35c86c30d8e14142468295058e04444fa8269025a26bc909894505930454975837d1c861a142b393dc858f023c36386b10d721b0c0888641000216340f482c1025a03ac08a809f2426457418c4295811e1ae404582f90b8e4432045c08f091e1b1c3618c870926397c088808b0f8608bc4d784b3179a09a2117c08f0b8e1132045c08f091e1b1c35c86c31cbe011c088808b045e137433a82950b8e07a431581bb0752028c4a28264852b023c35c84dd0cea0424140c3f901460e9a117c08f0116073424980f1091e029435886b9190e0ba40888123045e06a44c08685047e0be440a83a7128a23941408295280a0de45174295811e1a7c08889ad122e09f42868ac301950a0634f8a15058e26b43ac891727f60a542ab8b98845f023c24786b10926171c1f58685047d022e047848f0d72124c04590930b1a19d49eb80bf82460cb2045c08f0116123c36386c3008e02fc31e86750d0a1a64084908b045d042646e83a6817f022c24786b1017e0abc16440bf8116124c2478499008e397c36386c30d62000446d80a501e2321c17482b10c961a6427c82ff011e147c34f8111224e437c2a48a15017e0424481408b811e123c72f80a50d3e124c07886b10d72321c174837d0b8e022c53782630142027c0518521075246fc34281d10562449c30b83828117023c24786b906fa1b0c72f80470d8e236c05286b1190e0ba4249811106320a0488b9213128a14841d4808f004a171c1be869f01e204448df868503a20ac4893808b0707437c5178a1506f3143c33687710fc5011e04781110032431c35c837906fa0e24249804d008e0c644a283a886f3023c86386c70d860064088837909260134023831904ce0e841408c9086f3023c863805100960c6400c811106ef25141d041a9811e163433a832c8163023c36c92d5261202c207ac1a909f603d21b6c66b21ca0d9e28b80a4869312cc02242d18c9a247426d90b8852713142339053219e1882007c7bb001d0a3605590f6844f4e74058409181ee024210fc3bd087107d606481c586ce0c143f041c1834e07140e081f506bd07be9be81b91635022e65f808b0519074e159866d1985068e78d904909c240fa0aece8d1e0e057475e418980420aec85f81bb123a05320c3c2a711d2068c7a641758bce03ec11381cb112d0426513810d03523372070ce2309c238a2065c5f3156502fe7a48f4309c23bc2058c0b10a8902de4d6847701c102c61998528811f02941fa8657016e1a7404783f709ea1bb439e80b1249a02fa064c1d3200d024622d847c8113005c010810a801f03ac0c3400786ee001c16f8108800f03c436e85071e960c4c00481750122151c065821f000e4f84832400781e2024400486dd0a0e0c4c7a585470196323404c812901124dfc00b8007001e1a3428c85a11099001e003809181e2141c189817501920ddc7a58379099604d400491c503120a4c2f7850b014a07bc0484189a3e206241b682d10692178c05b4379819214fc61f40c99e96320c283831302ea065c00490730f8200544bc409986a6066c064825901310dde07892dd1e59) (q (ReplayFast.packedGroup 6 0x26c02d84c700ea02bc05183f91c16126497e820b1faa404484f87d31d1101d60628075030e0e9a03ac07501350316047809b0512016c70591370de23f54062859100a606e426681f722da02ac05782911fea149c8098191201d026e0e58fd5013618a4001808f019209040e5913b1fa9072e7b6820f040208348088003146e382a064c0071eda03240e58e0b041a472a0e5c08f00b6131c8e283df001903267b680c91faa072c12f92cd0402000a0e5d1c5041a382a064cf6d0136382c10886292022000c2d285ce8137001c02d811f222e423c14287dc80b7023c00381cb0cea209c26e86b70d76026c8e2805b13d6023c00381cb104e026c33a84dd0d6e1aec02d8f6d10b2403415380fb058e3f5202dc05b03c9026e04781cb0cea137441385dd201a382c08b8fff25d6085405290f3014e126406480ad029a04144ab809a842b023c0e585dd201a382c2d28003022e3ffc3e986288397403410a81cb1c1508560a4800305023db400980cd04023f520e5c117039507d63d384a31742279c5988b63077a3bd43d187c50a6a143405241b583e22e84226851f036907c65d0827d16c506d64f39045214e02920a0c08f000e131c023830d0bfa069c176801703be05020d1c339176d012e023830d0922125c326846708d21fc41c98045009605ec09682d119664f7c1118228833f00940b5419986522ec20b5d349044a4aba0b1c007061a4d2419b4141861a28e209bc4c7011d04be023910d11d904461498e3680d301a45174079800e2752034c12f142a23c403c80690a920442097c07900d220540478505097e1b642a2411193fe09f43b889b281b3001c9738a9680f35014047806901b219d42e2935f098e01e206cc08f22ca01a426380790163023c26380470161021e1ba808e80f323c450a844d0a9227fc13e82dc80d3001c4ea808f0b8e01a450a86d900f2142c2e940798cda0c848b28e3b143901a65008e3e80cb2cc44f88aff000e2a341b3861e800f023c1708006801344ec0014007811e01a4004819f05be1e9c00381630222128c0bf8b5700ca4a7458b4069800e021a032c009033e01943ac876120c21cb464c806916620c2c28990e1149d01960048e9502c50026047807900ca0c4400380090db6050404cc17f127d01e60b180f700ca0c44034c08f000e067c59286db025d0196047819f000e058c36d807900ca03dc04c830b028205fc5924065811e0b7c034819f0f4e00240b1865700ca239c48d845b056620ac4a14099811e067c16f87a70012058c13d93650d4101e60b1819f03aa0d6400488e680d3001c004893e800f023c0048163033e11e442185b3000e0b7c3d38b17126a2e341bd8554800f023c00388430b6611e4034819f0a561e9c0b18079169e01ee1bd823880f346d40b14069811e067c29587a7108616cc23c816316622c7c34d807a800f023c42185b308f2067c00387a70012058c034869b00f22c7c03dc1d90bee15ca03cc08f00ca067c00387a702c6044425180f708b624ec1bd8e9b128501a60048163033e2cc407b894880cb067c0b1892501ee2bfa02ec6690cd62d5a00ac37b1b5500260da8015089a002200ac2df011d00260478009036a067c00a838f0b0601e402e4015811e0c4c36d835300121f440da800d89323a22004c08f00ca017418986db06a600341a68009049202640b5816f0256066487783070d2d00260478065036a017418986db06a600341a6819f00f603f400a80690496322c0b4800926d63c72004c08f06261b6c1a9805d014a01940da8009089a00341a68285033e044403c81f10d060364326827480d3023c0da805d0012113421483130db60d4c1a6819f04ce01a49c3838f032a45f421a8e88802b023c18986db069a0174032807b01fa06d4006819f002a099c034938705f601e406c85ce802b023c02e811106261b6c1a6806500f603f400a81b5001a4b34145822511221a0c152407b82f604dc09582510c1d019604783130db60d4c02e82a3036a0d340888125238a01940d1817b23aa0bf4307405d811e0b7c03d808f06261b6c02e41f1902a31e40fa4015811e005436d8313069a040c9ef812a836f076404241a3a38a28220b1c08f02c606dc1de81a2836f023c17081b708f20b7c2268a1512fe072e8868ffe836f023c16f8a1505c2067c1c781b712fe11347ff41b7833e093c4ef41b582c6023a0d1c9f1033f090c047419d833a067c0d181ab059a03860708dd2835740ac2708f0e834707c4173831c833f067c0f882e71c3d067e71482cd206106761b28f11060a068a0c4c08f036e42620c3c08f0cea17144759401257d05d60fe81fb015606d20afcee12032127480b41338a262d5a06cc08f0cea074423582ae813f38147b5820d1fa502362278900808f023c35c808d21260294282858d0cea197c320863f0a121b0c0888047013e171c40e409f854e147c34f84ef02ea418c0f280d7013e4aec66c86ab0ea24a4c1b98a20813f0a9c277809f152e253466c8a32813f0a9c27786c708be145c7b28cf109621be44748135062e0c0c04f40d7854e3d9c06b8f8a811b023c052869f0a12141427786b9022206742e3813320c6079404684dd0a3e18fc06c83e707c2124c0788175269e111450a40d9811e1ae40468133033a171c1be85b3022203648df408d811e1424099819d0b8e) (ReplayFast.packedGroup 6 0x18ac6b88047000a084c7dc86850d1239a40e38fb1217639e42078fb28137084c1068f871eaa01de04785c907b1014604784c3008e0f1c247401b8032006c028804f00ee023c0128213041a3e1c2e5839680ef023c00d8213041a3e1c04d8f5480eb05141d44051811e006c02c84cf07d6172410683d91ea9006e00d801880930124047401b811e002414b80050426006c0168fb900931a147e481bd039500b604781b92706474c2fe857d226e19d41c58233062a078c44c401b8012016400d812707d5006e047804d0012001402c868d0d0a15ec2e585c904664e0c3158819021604647da8ed7082e05540ae849d01e5006604780190036172401692cb1d8d00b60288eb9005a01d46e280490372081c7584049811e006400d85cb005a0fb40f48cc7009236fc762407580320f5400d40518032006c10a802d040a095403b80190a6e02d402f8007011e006400d85cb005a18ac2e490891d9e34c47588205048e3adc0d9894504621bec3a28a55080a3b1a016ceab04363ae40168075000e023c00c801b0b92422476785cb010900b604780070032006c2e485cb005a014484481d9010a3b3a10dceab0032006c106821587aa3712102c007011e006400d85cb054e3ae447481e50dd23aaa08ec00711d207643d485e68037001c0478019023a154c10e801b1d9a081475c8ea92426149c765821b174104760038ecd040a3ae4909808f1d9a081475c8215043a006429384c902390856003821d1d9a081475c9213042a085e9ac83a8842b023c765821500323a5c24e8216843b001c76689450439006e0478ecd0032006c2648553043a047600380190012484c4a2913b0bca390c7588ec1023a0b3c74b401b800e00b4028821504523b2c28982391d72006c5c681d910162a9a11cc2051d9908a60038ecd051a42dc156821d840a3ae210ac007005a2d8c02882150c3e2a5a10ac08f1d9a00641028eb900360854754821b8a5e085e2678ec8842b2d3c2db81c9168d08161048213041e3ac46e282891d5507260e4808e805b023c052802d224a147c76582050b5a2d8a102c5170a1a2e82016c08f0032130c02383c7092d006600c910d000e00b47668019017a37142d28eb121e625141038eb8817b2f0405190f28033023c0168ecd063e3b1408b8dc5238a006405e83690dc102f6047802d1d9a0c7c7628117276a371200cc08f00323ae40168ecd063e3b1408b8dc5146e3ac402182011d55006604780071d8a00b4766831f022e371410d801906ed00b600480bd005a3b1205ec0bd1d72001c4a290f2817b02f4762821306fe371205ec009005b0b341508dc502523b2200dc007005a006c2ae82a7128a43cc96b402d800e023c00d855d0cea3b3415389450bfa3e6401689e91b8a082c8888eb08037001c00d8dc51d9a0a9c2fe833504163ac200dc007017a3b3411d8c5d222e423c06682a7128a0a1c1428eb11bfa3b3c76085930322226400d8a3c83234b5c325863d043902f600380bd08ea17f415340bd800e3b346e282cd1d8a2514291405b987e023a028c00700b602f402881910a561e9c3368205152e144c29a87c70eea127a102c321017b016c29587a713e202f44ff406180c202920cac00715f50186003819500c2002419882e511ca046418b80f100b614ac2878065117e1fa40038ee51e923c6466581a1152d065600380610012239405c83310246016c29582f705f6065467485e5051e02942878521082d07de0038a9680c303c402d806100a207dc10b80a483ef018402d805103231294003895480c307dc0048123024e016c80f819120460184838806480c3023c03085cb009a079431581e91ae205aa0fbc00900b6049c1f9901f2696048c1a881912046023c3448685011e0bc41ad41cb8b060b4a0c8ce150532084c10580611fb61bc47d5415d9e6237741038f3680c3018470a410f801203247dc8211024637ca064c009040a080c0918e2a80c3023c7bb820d040608447ed8fab2046172489d405b942a023c03084cd0db20be402d8c3f00ca195433682d522ca043c37c40619446019432a8a27082a029202dc32100f10146003832115190026047805b00a2172c0048f6d00c203240ec8bb081930184517407583b228ba030c08f000e016c02885c900123db403a8061202501d6047805b00a217240048f6d00ea03160ec8770813717240fd4075811e016c02885cb0b9201d4042901280eb023c003805b00a217240048f6d00c342247ea82011e26000a028d011000e00247b6820f042208147ea8e0b211e000a004c08f00b636e40048cb3011e016c02890110b9644dc31584cf201a018440c900e80c3000c76e849d03e62d5a028c007001232cc89b800304123f5490985e50fb90026047805b1b7201448088009226e000c03082091fa90186047800700b636e42678051001244dc00184df0c8240441539089048e484c80983072436164c51e8ff48013023c02d8051202236e47b6820f040a00247ea4051811e01447b6805b0b9636e43089013010a07645324051811e016c2e58d710c5644e40f28051095a009c0d781bb03723f3403083d500b50186003823100b63c1c70592fd1faa484c12a921b1d1a3fd405a802b0f3e1d2402f4051811e016c267900d1e0e01840288049009a382c7ff8e8d02ba3af405a8b7680b7023c00380c50006)))) (q (q (ReplayFast.packedGroup 6 0x45c70a404984b20dec13c4041822e1bcc06b401f80320024002812306a2002c0d481c70056173c2cd82330b4a007c896802d077a0192016ce1b08c63ec200fc00900320014091835104661e9c0058103061e007c0cd8169014a1a7c85d8153224e12b40e882b10a3e01dc01690df00c100b638a934f144100ae002838f00160bb400dc0052219002e002801900121adc02c81df0386002c00d80bf084e08c200dc00500321adc004805903be070c005801b0652048c0cc8b8d163e06b450e825d20e2082c713401b8012048c7159047022e109c819400b8012048c1a8810701fe02fc0058e2b208e045c819836121e6227424380a9015e07b40f3400b865206248a28a1d0332187c0d64005800a0064016802b037e011c00d824f037e37cc0058037087638a405281f30941002e6f98351037e002c004810f0436032435b86bb1bd2010404d4037808e0ea43ef836a80570064004812304ce00b400c8005035637cc35182e5001600240158e01040237a40268bcd0c5644e46b881e5009244b425681af0376386c0aa81651bf600dc6e141ab800a0a840168df30032002408c82d50356371a133c02d00320014004801b1be604646e381b103570b3c70a401b8036006206bc0091f0e03bc7c1402d80320024091802c80ef06ac818402d8032001400593831bd200b4700820f00ee38aa016c02d00164e0c141913b259a035c10d402d801600b489d810f03820a0c9c192cd0496035e35b86bb02160b041334007800e035a065c00701950bfe003835e8307001c1a24057800e015a014c0070051023e0c1808e85f71304047415382a6023a0b0c161011d0906120808e8457001c11542f9800e35d217bc35b011d0bb617c808e85cf0df404742e1800e145216fc88d011d0b761f7808e85b70ed404742d5800e1792169c43f011d0b4600389dc859b001c47442c9800e2732163ca5f011d0b060038354855b001c53842a7800e254a152c00712890a8e003894c8543001c9094299904e023a14ad323011d0a4e475808e8523001c9fc41a7800e069a147c007135d0a3600388e48517001c45d42878b8e023a142d1fb011d0a06905808e84f726340474279800e28ea13ac007147909ae003911684bf001c2f34259800e0c6a12bc0072111094e968808e84a3001c52d424fa5aa023a00fc007003d02e600380b8849726f404742498aa6023a123d32d011d090e0038b0484734c540474231a132023a114cc8f011d087663b808e8437181404742158bc2023a109c5dd011d0846267808e840b133404741f9a126023a0f1c58d011d077e344808e83971b6404741c78d0a023a0e1c681011d070633a808e837f130c04741bd800e242a0dcc007151906ce003890e8363001c19841ad800e2aaa0c6c007055905be00389d082db001c4e74159800e2aca0a2c007155d04762e2808e821f1724047410b800e0a9a079c5cb011d03be346808e81cf138c04740dd89be023a06ac4dd011d02ee003897080ff001c5534075800e2ae202fc687011d0166345808e80a712fc047402f800e2902016c08f00164e0c6f48e01041e38ac2e4811d01aa023c00380090b9207fc12f81fb004a37ec7008d6f023230fc9c5815502ca2fe4033833103fa371c6e98e2d1c2a02ac0578055080a037452c85272079002e04785cb0b8e002c01781b923a60a242fe83511c56111c378802c805f001c047801b1c5637a41078e0105060a9c1aa8dfd087e07e200dc1230011002e04785cb0012002c08781231bd1002e04780070b96002400582a7005d002e047800b0012172c00d802f824600ae7158df30412380200dc009024601fa005c08f0012171c2e58123223244b41a88e2b1be6133c10483eb1c0215f4029868104650016003808f0032002402c8005005600bc00d805f00ea095c03f82530136171c4a2912d099e0fac721857d035a002a04dc08f009a2f3431591391ae206fc0858127008e0fac0cd86811cd101fe003808f1aea01fc0ef84cf01fa22641f5407f8012049c0204075821e3d541058f86808304141f5804f0081017e00382a70035014e0478007128a1e3a028c00711f9006e00d802f1f2a00ac1058fea805f00ac00d8019005e023c003800500b244ec62186750042070c4de84cf0d6e1aec15381c107d500be0478feb000a08447b193830372474c22385c70bfa00b6016882d00e900ae00d80190136023c00385c90b96002434486850d1a001408c80531f2a3cc44a282a7017600ac11f805101e600bc02f86fd23460cbc04780bb00121a24002807f1ade05b40b78259033501fe04782310b9239e403f815522320ea2015c0071f2a0a9c11880bb000a039c077895304aa094c0cd8e79008e00ac896805f02aa1c22077c0071f2a0a9c11880bb128a484c079802f00be1bec37e8745234605147c780ef036225941729211210a09e47dd41458462092473c807f02aa05640a68efa81df3eac32682311f1e4abc0d8879f01de3bea029c08f0b92172c0048685000a014c89d938317f208dc72681fd1ec63b6c7e38fed04d600bc0c6805f0df60c9c5ea842b1fca0dbc7f440f39eaa44ec7b1409b8136023c2e48356816b001c15381e51ec5026e04780070b92026c0f98aae8137023c00d82030b9207cc4058bb68037081c00c801b0136023c2e3800927062f340f284c3037e) (q (ReplayFast.packedGroup 6 0xa400683cd007900fe6c684a8807b02d41ec803d016a0034394887e807b00fc0854029801a02d49b7400d807e00340e08213021e035408580bc801b00a401f803d0216003201ec029102a150a014c03f007a042c02782150b6603cc0f2808b06ce018c3748f5b0052418c64d87cd20c2453c2b58078811700fc0f2810b01ca0a8c7ad404f809e0022031c2cd1dd606b2027c03f02160f6402783a922163f5c1ea8a06809f10f421d828d07b200fc085804f01e607e406e86b70c7a161c79d887e809f211c01f803d03ca091412f80fb064214b47fc4043808e124201fc0d101ae00fc0278043015a0a9408a8a0710fe03cc89c4043808600fc06b80d1016a0ea443f8a0701e618aa027c03f0261010e01f82a1237d00fe01f8063019a035c15282f9016a1f7c1ea81f900860b4201fc063054a0a8405a8217016a3cec06b806304aa0a0402780dd0b66033401f82a1054a14a4045803d016a03440018095056d013e0318255016a095c15082d5007a0a942948245019a1d9432092af009e0314042408b84524572031c0d707aa018c0688fd680c702d403181f90d763a8c79d8043842a211c06e863d0c7e07e435b8043039a02d401e869b0b0e0ba404592d90c2218ac89c81bb10320ea489380af015a0a340b18115009e02143b880b71189018e02180d701e60f840f480630d6e1aec0e584b3018e035c07985b301a2000c05a803d22ba025611c87a70129018e02180d701e607a40dd83e107ce018c07086f501fe1b0c363826481ff035c1f383e10a96038606a863f05d2035c07985b301a2000c05a803d012b449c04a406380c6035e05a80d7238a038400681cb042a0b7418c83f907f60aaa070c061081620d406a81f90c7a0d1c2e740d7821202d60e08213021e03540e580b501ad034606892cd01c20f640e0829901aa107458d40e981e64712070c2a1054a4142068d2cd0916070414c80d50d6e1aec52981ee812b0d5c04a81d901a1025634d8357012a03460c581ac812b2284637854f1445018615280d0807b00f404a80612276000c034c1f3176d00f601e8095108e072c06a81c1054a0e9a01ec095007a457c004403d83e208540708095007a01a2070c1c101aa072c0f84095812a035e0e08213021e035405ec1cb001902565db817f073207f40bf4061821e084a006c84700c21134004833b012a02f4030844d238a0032030c061089a0024034832c80c3035c109829900c2054431584d481af113400440b5854a115400480b501a3033420591c505a102d68798060814f2e848388b3081370c8403f4077851a471a034c0e900c30184068829f1c0d018680083051c19013e7fd815f04a101360dc80f70379010632b931d0d561bac3a8881f0da6250c9908f08803b009400e801702d617fc0a9402d83961512015c1cb0899007e1f98a2e803701a447b401993ce2e82005c0a3277d00160048019000a049c00581cb00b6150c97791191021002e00c8009024e00140918351001606a42d981c70082285400f8371009e006c2f7804d0afe08b4975802b00ae079c15882c30ebe1c4c9428b8c8037006400f804f008200240028123024e002c0d481c706a2006c08e80a7045a4bac02380c90056015c0f581e7057e06c414581d71f5638541018f76805703ec05a862700fd006e00d801f80120064093801f0032002409380050246002c0d4804d0b4a00b401580090032049c2f78041142a1e9c58b80611b3212da016ce1b1f6200b410382a71fc1018602087a7000a002400c81230bde285408b80608083010404d8005188a01da053c009000a00640918127001606a408e838e813701dc00280090032048c093800b035200ac00481c7003200140918351090e032404d8f2910260ff204dc019090e001413e81f70012071c09180a701ae026c2d2814881af0d446ee8e0104020cf46f9823d1c29029e00c8487000a09f40fb81050012071c08c812306a20a5c154809b1b8e377422c81a111de3a5416788088137080c798852f014e3eda03bc009000a00640918127001606a40e383511c4e026c8178077090e03247c1820d04063f9c1548fb48193160c11f409b800a002400c8123024e002c0d4837100560194020c005001200640918127001606a42d9846d20e2389c03b902f003e01342d28a1f054e010203bca291f0608341018fe71f6a310c89d811d0a7101360048019000a048c1a886c50d6e06a40e3804d058a16cc04d8077008228547138df3025e41c40f989ec8137002409186b703520b14668802c80ef0014004801902461adc0d482c5038e16cc36285ef06a204bc02687a700820186602934e809b07fc0fe8e4d22a60c040578178803f001400480190246002c0d4801f005700240e3812306a2011c082848f025e126432680a50b4a09b428f80ad054a136c50f8077022e038200fc00500120064091802b0016007c17681a9038e1e9c1a88119009203f4081804d1b2205dc0bc82f10a3602a41528a11039a16d450f815d082e29dc98e852f135a2852026c1550012048c63c835105ca0c3c033819b02d20134030809b19963c5c08b8dd28137371c08b8ee280c30e9c40a82a5143e105c08b849d1b8d0136187819b014a05a428f8076809344641d2401f8056002400c80050246007c0d88049205e407412c9071051501260d88049203e) (ReplayFast.packedGroup 6 0xac023852b0a3e143401b80530f6a0274005804480a7000c128827d0a1a14ac28f802b006e36940318047025a21bc05682d6806f000c128827d1b4a018c03884870192452c2d282368057018c02380030a5606c424784970c8a193405280710a3e00ac128827d0a1a38bc81a830505c64112015c2e31e79000e001828b0037141400d8086800700dc0158002806f021c001cb47000600dc01cc3cd037e011c00081e30c7e0f0c247403780061134015c5050037014c01680530002447c17b8467190d000e0438a15010e299c0d8846d0566147c09b80a50006006c09c813b027a2e8428b836d204a3cfc810881f21f211941e080391832200200dcf0b1e1a48dc24d849d21a21dca001c047010e000409a800301e22f9424b8491048e3b441e380ad0741000e79e814a8003000c35d86b900ce1adc02c8001006e02a405180ad051a0a94217839b0aca0034088801b004212cc0b5802b179e26e418440018d761adc00081a7001900060068003073e0a1c35c806700be0164088801b0ac6004400b85b10002185c05080ab22ba21bc87a40018056005c00186bb0d721ab402f86b700b212cc150886f182a04b424380008057000c35d86b900ce072c35b80590472125c1f5828f0f8612ca001c6bb0d72019c02f86b700b200340d380030132158c008919f25e9000e01586b70d7600340d386b900ce0164196800300c247141a4409980ce1adc1438e0320d60b1a04acb4f011f07644d0832100120acc9e281d90c3e1d6407c880b085643b40c282730182430c01882091dfe182a046c7a900f1002600485910ee1022e2ba9292811302343f9400983e6002404585b70111023622d81f680130024045c60302b1002619080090566378a004c2b30c06181c304859103e60564190899b0ece1da487c91a50efe4a4c19f81cd039e08341078085053a0a5c30f832103a6061412e80090bfa022c172834b061a232c1308269065645640ad808d05fa030c0748efc811b37c40748fae8117232c5398d2905dd02262a782b3064219a416c876b0e4a1662001c0bf000501ee1f8800280e3048c001406f8252000a033c1df0005018e0e3800280bf070c001405d81de000a02cc059000501560dc829b1309013e0ec893a809b03e496087af1342202c0c2805500dd01260e583ac807b08140b94023800604dc02383e10cf1006e0018137008e0f2433c400d8036029434f808f001a02ec03f807909e20a445a4400d8036023c0068023135228540ea880b1741008e00d800d014a008c4c9850d1dd6270a011c01b001a029401189ff0a1a3bac51740238036003405284f10d3e07545a4880b21cd006e011801b007a012414d81d5064a202c0d089488093006c32b81b300ea4c8427e869b219a0a44371403d8036008c01e807f2642072c3af87130092086c1438145227e06b2024c03d016201fa01ec0230536006c0ea932110161d7c4a4814f0e21008e473899312b202ec09b80471386187c723850b005a26a2006c29b001a023c4d4400d814a0a8c14d87a90a1a187c4e140098c3e0d9c151400380060034108803d000600340e0800901ce32cc356804f0422061c1028137009a012401190ad00be0452004c00d000608141088cb3009a01748568115089e00240318499038a0292031c00d0422000c02e8115009a0a8409b804f1452281a02ec04d0286000c07580ed055d013e02785a5001a000c08d8205042232cc026805d215a0454046805f815a12645e8819d01490176001804f0382039c35680eb01da096a027c17500050136001811f0019008e24c802301d603b41ca8811014a0abc0ce40498006003408d880d0046023201ec3a5074e008c056811480530c3412140158d3627fc5a781f7132617e41a14013835a24ec5a78e471761000e00682110005004635d86b7259a07bc14186f105fd000e00a80030052003400982930aba047400886b7142e161a009c00d026e2c5c3d38a1509462e340098b46802b00f4014844d021a0022009c37b027e4f12008c2412222061a001c00d0422004c0088029089a002400a80031c9a44ec89b8067013e04341454013801a00a410880130142033c0fe80090006005608681dc8023003409b8011007a00540e082930aba09040c386b70d5a0a241c5812a802b01940068029002a000c1ab81dd0092049404c80f71d4a06848da81f6809300f4024812a802b00f40fd8089009d004601487a7002200f40268065001a128c02e82b300be46d400a808a80bf2d5c02f833900f62d4a02fc1f702ae2d5a02ec00d0946285402f805d00c60dec23f87a10f561eb43aa807101b223ba038c00d09464a82031c8f302da391c4fd405f944a280c51081f30ce2326426b8998809b00f4008802901e2013c00181f316ae076c11a8513009a05bc72388f4809b187c026404f83fa07ec0508017232900f6108800c80230034108800d0022017c01e8065143a0dec19490050a060e545c7812a807b0034014801100be00f4194804f0a06489a01ec7a7001a128c032807100c6022c5d88b4f1c8e06b2008c1c100521e9c00684a301ce16cc008803d009e019404591b5169d022e94e8b4080c724848da892e809f1e9c03d8064802300a4008803d942a27fc03c88f71c8e28ba008c0b3001a00a43d384a300ca0dec07b8011148a1eaa014c205001b))) (q (ReplayFast.packedGroup 6 0x4c00283290422194c2b4800b00521a6c17382490f4e008c01281d91eba3de400b8011002a015405b84a51219009600080230026001419482490f4e08441738569001600a434d807913e228544ff854d094a2564008806c8047004c0028329049200a414b82a50542149c0118079142a473c4ff40238026001419482490422002c01481d91e463de47bd852f101601fa00bcf5d04123d42009c0010016001400981c1002e380c16d82d30d6e042c12581e328024dac037916d1295005e00981c105be00a450e81ad228a187a009c001100e002c014869b002606e403c814502b20acc336824d0aae02243b340138002201c00580290cda004c4f88a270ee217cc27f9104802700a4002861f0a16004c0c580170e4e083c4d04017805200249fd4013800213bc3d382050059002e009800b0002005c014869b035a008c0a2816105a61e9c018402382b200a4004855703ee020c052400b8002004c002801700521a6c9e283290b6e1d440a282490f4e025a002c0050016005e03c8013864200a2005c00b000a001c16f863d038200a45118079143a00241388f990f51001e16f81c10052197c5118357001211842cb4005800e006c003831700160b7c32081c1040a001473e92af0696088c009801700462134890818c80470814131826b063200b200bc1970ed9004e02d8229028e456a002c01300160b7c0e082050216005c0389073278e001200bc001109a07ec00b8025072e05ca002c0010026002c831810b05be197c32081c1039600a434d807120e600149668ce303fa034c3638905044201949a7850b01ee0102002c00102160b7c0e0800500ca03dc7598ead04023aea002c04f000a060c7ab40078026002c16f81c1000e008c7be81d9006e3ebc1008fdf04ae00ca01bcf1300670214814402385be070410281cb036201441868023044e1b0c283806a800f0b7c0e0810b004641cc3088033014a00dc1468077235e001c0db8092806f00fc7be403380020f241c7401380160b7c31e81c1040a072c7cc821d052a042c36192db0026008e2af89508027002c0e58205052a087416f863d1f3200a41908001037213fc00081b906e217bc29e81b306e217bc1028a4b2391002e000800b02aa004c3d380290d3619b40118037064200e44f88a1d06f600ca01cc0290c3e144c04a403780021e9c014869b00f206b40068c6e804700043d380290d36008c03c803105a637f40a2861103f607cc0048fc280630a445a480ba8047000400581550026201c3d380290046289ca0282cb1466288c169808c8047280430f40138052285404d807f056601346f181d913522e341698cab03ba1b52005c0010052002c58b8a15013601fc49a82b301ee378c12e8023135207741698b8c801700c40098029001600dc26c8924806f4b9c01440138002019401888070f4e00a434d877d0efe43e43d186eb0eee17bc00982530b160dc4938893f0646250a009d3c5002500c6014807911ee391c4ff4029945e2fb400080310f4e00a45d881d90bee4b8a018c00116620b7c0e0802916c62edc5d8845b07ad00a60008029006217f401b81cb05be087431d863d039a0a1496b806506e24a4c3b0872d16c625242808090806f2e8403a803700422d8c7908948806f00c401b80390042068c11d8ba11bfa07ec0148b63176e12940f9803b041e4a4c3ac8f3321da0cf4126403b9bfa07ec5db81f3005234644b08f9714f60a940288171032100e60008031174237f401b81fb00522cc45b184a500d23efa01bc5fd00520bb416982310d760d840d38a11058e003e2ae82ed0d5a070411989e9025a044c007403193860754873800125261d4401d8064805701d45db8a4d138500a60008211040a07d2013c0c106420acc3b3881f15ea430c914914f030209bc21583630d1e1022011c3211d2a09743ac90f920c243b43be9229229e2bd419f8341001210ac139818f018208040188a310c1500860008b30803b00740fb401b803608aa00ecb6313260724004810080370c844cb400d8bee06b2005c00100ca07dc03c8f210365001630982ac80070194000c001000a000c0e0800a8007006c0108003026e01c40214003800600140008137089a06a2001c021000a000c0df8047091e431c2488381003a0034721401d804206fc023848f070212448638003003a003605480ad051a06945448005037e00040f180ad0c820034001401d803a06fc000800503c619040018b69001b00a4006401d804206fc023848f070212448638287000601cc071802716d2114c0a680b90039008600280010c7e002e09b81e2800b01740238005004601c400582f5092d001602e80470056000c002800d00ae044400b8021004a0aec0cf8225095a221c9ef90f502990016058805d008e00ac00680570006012c078844d006e0434002403780ba011c015800d00ae000c000804b020a03c40f585ef0b6606d450a869b171a4d3c1598eff0ad900ae00186a300020034a048140803f043403f400b826e011c0388045092e002c3da4003800619f4052802b0002086c1438003036200dc128827904ea117c276801e806f06fc01c8f3c805704dc000802b03c60704097402b808e000c29581b1006e147c79e802b00f604b4227886e805700ac001852b006e06c428f8f3d07fe0b84031822f05d500de052800304a2) (q (ReplayFast.packedGroup 5 0x640118011129100660008017003a0044002805d0bfa001c2c8831505e607cc13b8285089a00640538fb4804f41c47da402580022c7a011c00f0002019407b81f324ae09743ac8bbb17da155c2018852803b0074008c0050b66004200ec0131761006e10c81f6802f005c00780050b6616440154017801e002415981f3241e00142d9801724fa155c0ac4017801e002415981f3241e02ea009c001002606e400b85b70021005e0098020802b019c0024013801e153c2db81d9011613b40f981d90ce211c47a387db1331004600481f30642004a007c0050022003a009d2290daa20843168c4a802328bc08e85b300f2288c1658a26801f287400089f1000a0dec2d984ff0e96289a005c10f0009001e0798005801e00a403c8321000a002c0088a1505be001c0e080168023003c4ff8001001e00a403c832113e20014090800a801f0004002800b0052003c04781b8801f003c002800b00521a6c047807f05be07dc0e0845b07ae0512007c029000a002c34d808f03ee116c2528922800b4c74000800f0f4e201c00281cd00521a6c37190cd252601e43d48a32801f0004002910b03ca201c014820502c244dc00785ef0d861b142c28611007a01c4839817b00ca13fc02481b30176051403e80091cf5003e000800503ca058489b82df0c7a14ac885810b100e0734014858704fe0dc41c8801d001e019427f845b0022004c3d493711465004e06d804c80230004032807901b606ca007c2050396141c17d92db0362006c4b6400b800200140e68029001e05540058a1d035a230458f929310161ebc07c92c1009a13fc3b090f9004e14bc39680de80170c5400280290bfa37f40f081a70016004c008807914460d5c19080091a1e1b54410862d05721ddc3a089c906724fa407e82bc80270b7c31d82848023001418a85fd034e002c00087a7100e00140e680290d364a4c3ac875121da1aac00880ca801f00044038005039a00a434d806509fe003c94987510026070416f86ab002a233c0054015800a073401481ad059203e2009c001000a073400792930eb243b403284ff002206cc07b8005039a4a4c3ac90ed002200a434d80cb1359004615980290316266c9fd400f8002019427f80290cda201c0028079143a2194190800b14460024a029104801700040f085fd04620d841c88a110422003a002c00100260014194801704921e9c10882e70ad2002c014869b002a01440ca802300f227c450a89ff0a9a12942898959002225d2011c001002600141948017049200540ca82110052076401181b900fe07dc25285131f11008e009808f0051005e2db80291446023c0a240158002) (ReplayFast.packedGroup 4 0x800b000600240a2800f000a023c5d24005800e000600780090002001408e800d028a00445db861f0a1608a449f80f724ae1d84396821f014900360008005023a00240068b950002001408e8009028a0004002811d001e0024099861e801b0004002811d000700245db400197da0034007800100062ec4893818a8007001402e800d001e13bc009802d0a16187c5d840018002003c00285b306f6076400186a90af229143eb4003800a16cc8938c6e80030084012800500ba003c001800d0002141c0be802c8003076407a8001162d004e00087a68023000459240038002000c032800f002208645a74011800224ec03292570ec21cb407b850109ee11ea001c0050b66003c006800306f615840478948801b00240068005021e0512006c001002a06b40dc800f06f60044002800d0b66017427f81d90aaa064c15a8035036603c401787d70a0e0c3c3a8854b06664a540bd8451010202ea008c001071e06b40dc837b000206e4002807f003e1134838827a8013004c00881ad0002005c0048315002206e42c88005000e17f402e82f303e609dc142801f089a009c03f40098032005c0078011003a0004004800500ba001c0f981b90b22008c1a5861100363f02011c00103e619c40dc81b30456059a00ec01100e9006600981ad0023)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37216 : (runProg 6 (evenMask 217) (s37216,get4 s37216 0) p37216).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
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
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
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
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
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
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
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
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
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
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5875 := (m.poolC false [3] [57, 60] 1 0 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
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
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 39] [60] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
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
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 23] [57] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6389 := (m.poolC false [17, 46] [57] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [39, 43] [57] 0 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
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
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h20 h27 h28 h30 h38 h56 h64 h76 h80 h84 h90 h91 h99 h102 h107 h109 h117 h120 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u35 := (R u99 Z1765 99)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have good : Claims4 f s37216 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3861,(R Z7744 u28 28),(R u1 Z4 1)⟩,⟨(R u20 Z971 20),(R (R Z5388 u90 90) u107 107),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R (R (R Z1921 u102 102) u109 109) u117 117),Z6008,(R (R (R Z1921 u102 102) u109 109) u117 117),(R (R (R Z1921 u102 102) u109 109) u117 117)⟩,⟨Z2825,Z6834,Z2825,Z2825⟩⟩,⟨⟨Z287,(R Z4467 u127 127),Z287,Z287⟩,⟨(R u71 Z1158 71),Z5591,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2164,Z6212,Z2164,Z2164⟩,⟨Z3104,Z6980,Z3104,Z3104⟩⟩,⟨⟨Z473,(R Z4975 u117 117),Z473,Z473⟩,⟨Z1495,(R Z5759 u107 107),Z1495,Z1495⟩,⟨(R u62 Z2367 62),Z6408,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3355,Z7337,Z3355,Z3355⟩⟩,⟨⟨(R u7 Z710 7),Z5271,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1740,(R (R Z5833 u109 109) u117 117),Z1740,Z1740⟩,⟨Z2599,Z6614,Z2599,Z2599⟩,⟨Z3617,Z7544,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3883,Z7788,(R u65 Z31 65)⟩,⟨Z1049,(R (R Z5407 u90 90) u127 127),Z1049,Z1049⟩,⟨(R u7 Z1981 7),Z6048,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2940 57),Z6861,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4620 u107 107) u127 127),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1210,(R (R (R Z5629 u56 56) u109 109) u120 120),Z1210,Z1210⟩,⟨Z2212,Z6276,Z2212,Z2212⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z7068 u80 80),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u76 Z582 76),(R Z5023 u107 107),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R u27 Z1560 27),Z5777,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R (R Z2449 u107 107) u109 109),Z6446,(R (R Z2449 u107 107) u109 109),(R (R Z2449 u107 107) u109 109)⟩,⟨Z3422,(R (R Z7401 u28 28) u80 80),Z3422,Z3422⟩⟩,⟨⟨Z774,(R Z5290 u109 109),Z774,Z774⟩,⟨(R (R u99 (R Z1813 u67 67) 99) u107 107),(R (R (R Z5851 u56 56) u120 120) u127 127),(R (R u99 (R Z1813 u67 67) 99) u107 107),(R (R u99 (R Z1813 u67 67) 99) u107 107)⟩,⟨(R u99 Z2647 99),Z6688,(R u99 Z2647 99),(R u99 Z2647 99)⟩,⟨Z3707,(R Z7592 u28 28),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4224 u109 109),Z7837,(R u65 Z63 65)⟩,⟨(R Z1097 u30 30),(R (R Z5518 u56 56) u120 120),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z2030,Z6104,Z2030,Z2030⟩,⟨(R u121 Z2957 121),Z6890,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4681 u56 56) u120 120),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R Z1310 u28 28) u30 30),Z5667,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u76 Z2281 76),(R Z6330 u80 80),(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨(R u126 Z3206 126),Z7140,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z621,(R Z5050 u127 127),Z621,Z621⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5796 u107 107),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2501,Z6502,Z2501,Z2501⟩,⟨Z3512,(R Z7466 u80 80),Z3512,Z3512⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z5310 u56 56) u120 120),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1844,Z5874,Z1844,Z1844⟩,⟨(R u20 Z2682 20),Z6725,(R u20 Z2682 20),(R u20 Z2682 20)⟩,⟨Z3754,Z7629,Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u76 Z182 76),(R Z4291 u90 90),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1124,(R (R (R Z5563 u56 56) u109 109) u120 120),Z1124,Z1124⟩,⟨(R u57 Z2097 57),Z6160,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u57 Z3019 57),Z6923,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u65 Z415 65),Z4931,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u76 Z1439 76),Z5691,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2310,(R Z6363 u28 28),Z2310,Z2310⟩,⟨Z3318,(R Z7256 u28 28),Z3318,Z3318⟩⟩,⟨⟨(R Z676 u30 30),(R Z5227 u109 109),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨(R u99 (R u65 Z1689 65) 99),(R (R (R Z5814 u56 56) u107 107) u120 120),(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,⟨(R u121 Z2542 121),(R Z6555 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3569,Z7516,Z3569,Z3569⟩⟩,⟨⟨Z909,(R (R (R Z5360 u56 56) u90 90) u120 120),Z909,Z909⟩,⟨Z1860,Z5964,Z1860,Z1860⟩,⟨Z2732,Z6794,Z2732,Z2732⟩,⟨Z3803,Z7707,Z3803,Z3803⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3866,(R Z7755 u28 28),(R u1 Z12 1)⟩,⟨(R u20 Z977 20),(R (R (R Z5393 u90 90) u109 109) u117 117),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨(R u38 Z1926 38),Z6014,(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨Z2843,(R Z6842 u28 28),Z2843,Z2843⟩⟩,⟨⟨(R Z296 u102 102),(R Z4555 u107 107),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u71 Z1167 71),Z5610,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2175,Z6226,Z2175,Z2175⟩,⟨Z3115,(R Z6993 u28 28),Z3115,Z3115⟩⟩,⟨⟨Z484,Z4985,Z484,Z484⟩,⟨Z1499,(R (R Z5764 u109 109) u117 117),Z1499,Z1499⟩,⟨(R u126 Z2393 126),(R Z6412 u28 28),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3375,(R Z7359 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R u7 Z719 7),(R Z5276 u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1753,(R (R Z5837 u109 109) u127 127),Z1753,Z1753⟩,⟨Z2608,Z6656,Z2608,Z2608⟩,⟨Z3656,Z7561,Z3656,Z3656⟩⟩⟩,⟨⟨⟨Z35,(R Z4060 u90 90),Z7796,Z35⟩,⟨(R Z1072 u117 117),(R (R Z5413 u90 90) u117 117),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u7 Z1993 7),Z6056,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2944 57),Z6875,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4636 u109 109) u117 117),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5637 u127 127),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2245,(R Z6294 u80 80),Z2245,Z2245⟩,⟨(R u62 Z3191 62),(R Z7077 u80 80),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u76 Z592 76),(R (R Z5032 u109 109) u117 117),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1577,(R (R (R Z5783 u56 56) u117 117) u120 120),Z1577,Z1577⟩,⟨(R (R (R Z2453 u107 107) u109 109) u127 127),(R Z6456 u28 28),(R (R (R Z2453 u107 107) u109 109) u127 127),(R (R (R Z2453 u107 107) u109 109) u127 127)⟩,⟨Z3430,(R Z7406 u80 80),Z3430,Z3430⟩⟩,⟨⟨Z782,(R (R Z5295 u56 56) u120 120),Z782,Z782⟩,⟨(R (R u99 (R Z1817 u67 67) 99) u107 107),(R (R (R Z5857 u56 56) u117 117) u120 120),(R (R u99 (R Z1817 u67 67) 99) u107 107),(R (R u99 (R Z1817 u67 67) 99) u107 107)⟩,⟨(R u99 Z2655 99),Z6698,(R u99 Z2655 99),(R u99 Z2655 99)⟩,⟨Z3713,(R Z7596 u28 28),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4240 u117 117),Z7846,(R u65 Z67 65)⟩,⟨Z1105,(R Z5528 u117 117),Z1105,Z1105⟩,⟨Z2061,Z6118,Z2061,Z2061⟩,⟨(R u121 Z2961 121),Z6895,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4700 u56 56) u120 120),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u27 Z1352 27),(R Z5671 u127 127),(R u27 Z1352 27),(R u27 Z1352 27)⟩,⟨Z2285,(R Z6338 u80 80),Z2285,Z2285⟩,⟨(R u126 Z3210 126),Z7163,(R u126 Z3210 126),(R u126 Z3210 126)⟩⟩,⟨⟨Z631,(R (R (R Z5055 u56 56) u120 120) u127 127),Z631,Z631⟩,⟨(R Z1653 u80 80),(R Z5800 u107 107),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R Z2505 u80 80),Z6518,(R Z2505 u80 80),(R Z2505 u80 80)⟩,⟨Z3521,(R Z7480 u80 80),Z3521,Z3521⟩⟩,⟨⟨(R u65 Z856 65),(R (R (R Z5337 u56 56) u90 90) u120 120),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u99 Z1848 99),Z5898,(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨Z2700,Z6765,Z2700,Z2700⟩,⟨Z3762,(R Z7643 u28 28),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4375,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1128,(R Z5571 u127 127),Z1128,Z1128⟩,⟨(R u121 Z2119 121),Z6172,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z3029 57),(R Z6932 u80 80),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u65 Z424 65),Z4935,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1459,(R (R Z5699 u56 56) u120 120),Z1459,Z1459⟩,⟨Z2319,Z6380,Z2319,Z2319⟩,⟨Z3322,(R Z7294 u80 80),Z3322,Z3322⟩⟩,⟨⟨Z685,(R Z5238 u107 107),Z685,Z685⟩,⟨(R u99 (R u65 Z1698 65) 99),(R Z5818 u109 109),(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,⟨Z2560,(R Z6562 u28 28),Z2560,Z2560⟩,⟨Z3575,Z7521,Z3575,Z3575⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z5375 u90 90),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1864,Z5976,Z1864,Z1864⟩,⟨Z2741,Z6801,Z2741,Z2741⟩,⟨Z3823,Z7724,Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3875,(R Z7761 u28 28),(R u1 Z18 1)⟩,⟨(R u20 Z986 20),(R Z5397 u90 90),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R u38 Z1937 38),Z6028,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),(R Z6846 u28 28),(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4580 u56 56) u120 120),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u71 Z1174 71),(R Z5618 u107 107),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2185,Z6240,Z2185,Z2185⟩,⟨Z3119,Z7014,Z3119,Z3119⟩⟩,⟨⟨(R Z515 u12 12),(R Z4990 u127 127),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u126 Z1541 126),Z5768,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2406,Z6428,Z2406,Z2406⟩,⟨Z3384,Z7375,Z3384,Z3384⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z5281 u107 107) u117 117),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1760 u102 102),(R Z5842 u127 127),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2613,Z6668,Z2613,Z2613⟩,⟨Z3675,(R Z7578 u28 28),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4108 u117 117),Z7809,(R u1 Z39 1)⟩,⟨Z1076,(R (R Z5417 u90 90) u127 127),Z1076,Z1076⟩,⟨(R u71 Z2012 71),(R Z6064 u28 28),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z2948 57),Z6879,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),(R (R Z4648 u109 109) u127 127),(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨Z1235,(R Z5646 u127 127),Z1235,Z1235⟩,⟨Z2253,(R Z6306 u80 80),Z2253,Z2253⟩,⟨(R u126 Z3198 126),Z7102,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R (R u76 Z597 76) u80 80),Z5037,(R (R u76 Z597 76) u80 80),(R (R u76 Z597 76) u80 80)⟩,⟨(R (R Z1601 u91 91) u127 127),(R (R (R Z5787 u56 56) u120 120) u127 127),(R (R Z1601 u91 91) u127 127),(R (R Z1601 u91 91) u127 127)⟩,⟨Z2463,Z6480,Z2463,Z2463⟩,⟨Z3446,(R Z7418 u80 80),Z3446,Z3446⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z5300 u56 56) u120 120),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1831,(R (R (R Z5861 u56 56) u120 120) u127 127),Z1831,Z1831⟩,⟨Z2661,Z6705,Z2661,Z2661⟩,⟨Z3722,Z7607,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4251 u127 127),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1112,Z5549,Z1112,Z1112⟩,⟨(R (R Z2079 u102 102) u120 120),Z6126,(R (R Z2079 u102 102) u120 120),(R (R Z2079 u102 102) u120 120)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6899,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4720 u117 117) u127 127),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u27 Z1359 27),(R (R (R Z5677 u56 56) u107 107) u120 120),(R u27 Z1359 27),(R u27 Z1359 27)⟩,⟨(R Z2289 u107 107),(R Z6348 u80 80),(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨Z3231,(R Z7173 u80 80),Z3231,Z3231⟩⟩,⟨⟨(R Z650 u109 109),(R (R Z5200 u90 90) u109 109),(R Z650 u109 109),(R Z650 u109 109)⟩,⟨(R Z1657 u80 80),(R Z5805 u107 107),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u57 Z2512 57),Z6528,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3531,Z7492,Z3531,Z3531⟩⟩,⟨⟨Z869,(R Z5347 u90 90),Z869,Z869⟩,⟨(R u99 Z1852 99),Z5918,(R u99 Z1852 99),(R u99 Z1852 99)⟩,⟨(R Z2716 u84 84),Z6771,(R Z2716 u84 84),(R Z2716 u84 84)⟩,⟨Z3778,Z7674,Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4399,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1137 7),(R Z5580 u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2145,Z6184,Z2145,Z2145⟩,⟨(R u57 (R u27 Z3033 27) 57),Z6953,(R u57 (R u27 Z3033 27) 57),(R u57 (R u27 Z3033 27) 57)⟩⟩,⟨⟨Z440,(R Z4945 u90 90),Z440,Z440⟩,⟨(R Z1470 u30 30),(R (R Z5705 u56 56) u120 120),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u62 Z2351 62),Z6389,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3331,(R Z7302 u80 80),Z3331,Z3331⟩⟩,⟨⟨(R Z699 u80 80),(R (R Z5244 u56 56) u120 120),(R Z699 u80 80),(R Z699 u80 80)⟩,⟨Z1712,(R (R Z5822 u109 109) u127 127),Z1712,Z1712⟩,⟨Z2581,Z6584,Z2581,Z2581⟩,⟨Z3591,(R Z7528 u28 28),Z3591,Z3591⟩⟩,⟨⟨(R u27 (R u20 Z922 20) 27),(R (R (R Z5379 u56 56) u90 90) u120 120),(R u27 (R u20 Z922 20) 27),(R u27 (R u20 Z922 20) 27)⟩,⟨(R u38 Z1874 38),Z5986,(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R u62 Z2777 62),Z6809,(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3833,(R Z7733 u28 28),Z3833,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3879,(R Z7767 u28 28),(R u65 Z23 65)⟩,⟨Z1032,(R (R Z5402 u90 90) u127 127),Z1032,Z1032⟩,⟨(R u38 Z1948 38),Z6040,(R u38 Z1948 38),(R u38 Z1948 38)⟩,⟨(R (R Z2876 u120 120) u127 127),Z6857,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4596 u107 107),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u20 Z1187 20),(R (R Z5624 u107 107) u127 127),(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨Z2193,(R Z6256 u28 28),Z2193,Z2193⟩,⟨Z3124,Z7054,Z3124,Z3124⟩⟩,⟨⟨(R u76 Z575 76),(R Z5017 u117 117),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R u27 Z1554 27),Z5772,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2417,Z6436,Z2417,Z2417⟩,⟨Z3390,Z7389,Z3390,Z3390⟩⟩,⟨⟨(R u71 Z748 71),(R Z5285 u109 109),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1764 u102 102),(R (R (R Z5847 u56 56) u117 117) u120 120),(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨(R Z2637 u35 35),Z6675,(R Z2637 u35 35),(R Z2637 u35 35)⟩,⟨Z3692,Z7586,Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4120 u127 127),Z7815,(R u1 Z43 1)⟩,⟨Z1083,Z5514,Z1083,Z1083⟩,⟨(R u71 Z2019 71),Z6086,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2953 121),(R Z6886 u80 80),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 Z337 7),Z4665,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u57 (R u27 Z1248 27) 57),(R (R (R Z5651 u56 56) u120 120) u127 127),(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨(R Z2264 u12 12),(R Z6316 u80 80),(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨(R u126 Z3202 126),Z7123,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z609,(R Z5043 u117 117),Z609,Z609⟩,⟨(R (R Z1605 u91 91) u127 127),(R (R (R Z5792 u107 107) u109 109) u117 117),(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,⟨(R Z2478 u64 64),Z6492,(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3470,(R (R Z7451 u28 28) u80 80),Z3470,Z3470⟩⟩,⟨⟨(R u65 Z840 65),(R Z5306 u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1835,(R (R (R Z5869 u56 56) u117 117) u120 120),Z1835,Z1835⟩,⟨(R u20 Z2675 20),Z6713,(R u20 Z2675 20),(R u20 Z2675 20)⟩,⟨Z3737,Z7625,Z3737,Z3737⟩⟩⟩,⟨⟨⟨Z141,(R Z4276 u90 90),Z141,Z141⟩,⟨Z1118,(R (R Z5555 u107 107) u117 117),Z1118,Z1118⟩,⟨Z2083,Z6136,Z2083,Z2083⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6919,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4921 u90 90),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R u27 Z1363 27) u28 28),(R (R Z5683 u109 109) u117 117),(R (R u27 Z1363 27) u28 28),(R (R u27 Z1363 27) u28 28)⟩,⟨Z2302,Z6357,Z2302,Z2302⟩,⟨(R u126 Z3302 126),(R Z7228 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z654,(R (R (R Z5205 u56 56) u90 90) u120 120),Z654,Z654⟩,⟨(R u1 Z1668 1),(R (R Z5810 u107 107) u127 127),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u57 Z2524 57),(R Z6538 u28 28),(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3563,Z7510,Z3563,Z3563⟩⟩,⟨⟨(R u20 Z879 20),(R Z5353 u90 90),(R u20 Z879 20),(R u20 Z879 20)⟩,⟨Z1856,Z5954,Z1856,Z1856⟩,⟨Z2723,(R Z6780 u80 80),Z2723,Z2723⟩,⟨Z3784,(R Z7696 u28 28),Z3784,Z3784⟩⟩⟩,⟨⟨⟨Z247,(R (R Z4412 u56 56) u120 120),Z247,Z247⟩,⟨(R u7 Z1145 7),(R (R Z5584 u56 56) u120 120),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2157,(R Z6196 u28 28),Z2157,Z2157⟩,⟨(R Z3092 u64 64),Z6966,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨Z460,(R (R Z4951 u90 90) u127 127),Z460,Z460⟩,⟨Z1484,(R Z5755 u107 107),Z1484,Z1484⟩,⟨(R u62 Z2360 62),Z6400,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3341,(R Z7322 u28 28),Z3341,Z3341⟩⟩,⟨⟨Z703,(R Z5254 u117 117),Z703,Z703⟩,⟨Z1726,(R (R Z5828 u109 109) u117 117),Z1726,Z1726⟩,⟨Z2586,Z6594,Z2586,Z2586⟩,⟨Z3613,Z7535,Z3613,Z3613⟩⟩,⟨⟨(R (R Z966 u67 67) u84 84),(R (R Z5383 u90 90) u107 107),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨Z1885,(R Z5992 u28 28),Z1885,Z1885⟩,⟨(R u62 Z2790 62),Z6823,(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3854,(R Z7738 u28 28),Z3854,Z3854⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3862,(R Z7745 u28 28),(R u1 Z5 1)⟩,⟨(R u20 Z973 20),(R (R (R Z5389 u90 90) u107 107) u127 127),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R (R (R Z1922 u102 102) u109 109) u117 117),Z6010,(R (R (R Z1922 u102 102) u109 109) u117 117),(R (R (R Z1922 u102 102) u109 109) u117 117)⟩,⟨Z2836,Z6837,Z2836,Z2836⟩⟩,⟨⟨Z290,Z4473,Z290,Z290⟩,⟨(R u71 Z1161 71),Z5592,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2167,Z6216,Z2167,Z2167⟩,⟨Z3105,Z6986,Z3105,Z3105⟩⟩,⟨⟨(R u76 Z477 76),(R (R Z4976 u56 56) u120 120),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1496,(R (R Z5760 u107 107) u127 127),Z1496,Z1496⟩,⟨(R u62 (R u38 Z2368 38) 62),(R Z6409 u28 28),(R u62 (R u38 Z2368 38) 62),(R u62 (R u38 Z2368 38) 62)⟩,⟨Z3359,(R Z7353 u28 28),Z3359,Z3359⟩⟩,⟨⟨(R u7 Z713 7),(R Z5273 u117 117),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1741,(R (R (R Z5834 u109 109) u117 117) u127 127),Z1741,Z1741⟩,⟨Z2602,Z6622,Z2602,Z2602⟩,⟨Z3619,Z7557,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3884,Z7789,(R u65 Z32 65)⟩,⟨Z1051,(R (R (R Z5409 u56 56) u90 90) u120 120),Z1051,Z1051⟩,⟨(R u7 Z1986 7),Z6050,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z2941 57),Z6869,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4624 u109 109),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1222,(R (R Z5631 u109 109) u127 127),Z1222,Z1222⟩,⟨Z2242,Z6284,Z2242,Z2242⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z7070 u80 80),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u76 Z586 76),(R (R Z5025 u107 107) u117 117),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R u27 Z1564 27),(R Z5778 u127 127),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R (R (R Z2450 u107 107) u109 109) u127 127),Z6448,(R (R (R Z2450 u107 107) u109 109) u127 127),(R (R (R Z2450 u107 107) u109 109) u127 127)⟩,⟨Z3424,(R Z7402 u80 80),Z3424,Z3424⟩⟩,⟨⟨(R Z779 u12 12),(R (R Z5291 u109 109) u127 127),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u99 (R Z1814 u67 67) 99),(R Z5852 u127 127),(R u99 (R Z1814 u67 67) 99),(R u99 (R Z1814 u67 67) 99)⟩,⟨Z2648,Z6690,Z2648,Z2648⟩,⟨Z3708,(R Z7593 u28 28),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4236,Z7842,(R u65 Z64 65)⟩,⟨(R Z1101 u30 30),(R Z5520 u127 127),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u38 Z2041 38),Z6108,(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨(R u121 Z2958 121),(R Z6891 u28 28),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4683 u56 56) u120 120),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5668 u117 117),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2282,(R Z6332 u80 80),Z2282,Z2282⟩,⟨(R u126 Z3207 126),Z7146,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z623,(R (R (R Z5051 u56 56) u117 117) u120 120),Z623,Z623⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5797 u107 107),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R Z2502 u80 80),Z6512,(R Z2502 u80 80),(R Z2502 u80 80)⟩,⟨Z3515,(R Z7474 u80 80),Z3515,Z3515⟩⟩,⟨⟨(R u65 Z851 65),(R (R (R Z5311 u56 56) u120 120) u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u99 Z1845 99),Z5875,(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨(R u20 Z2686 20),Z6726,(R u20 Z2686 20),(R u20 Z2686 20)⟩,⟨Z3756,Z7632,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u76 Z185 76),(R (R (R Z4303 u56 56) u90 90) u120 120),(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z1125,(R (R Z5565 u109 109) u127 127),Z1125,Z1125⟩,⟨(R u57 Z2099 57),Z6162,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u57 Z3020 57),Z6926,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u65 Z418 65),Z4932,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R Z5692 u127 127),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨Z2313,(R Z6364 u28 28),Z2313,Z2313⟩,⟨Z3319,Z7283,Z3319,Z3319⟩⟩,⟨⟨(R Z677 u30 30),(R Z5231 u117 117),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨(R u65 Z1692 65),(R (R (R (R Z5815 u56 56) u107 107) u120 120) u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2547 121),(R Z6556 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3570,Z7517,Z3570,Z3570⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5361 u90 90),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1861,Z5968,Z1861,Z1861⟩,⟨Z2735,Z6795,Z2735,Z2735⟩,⟨Z3806,Z7710,Z3806,Z3806⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3868,(R Z7757 u28 28),(R u1 Z15 1)⟩,⟨(R u20 Z980 20),(R (R (R (R Z5394 u56 56) u90 90) u109 109) u120 120),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R u38 Z1927 38),Z6020,(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R Z2848 u56 56),(R Z6843 u28 28),(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R Z297 u102 102),(R Z4559 u109 109),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R u71 Z1169 71),Z5611,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2177,Z6228,Z2177,Z2177⟩,⟨Z3116,(R Z6995 u28 28),Z3116,Z3116⟩⟩,⟨⟨(R Z491 u90 90),Z4986,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u126 Z1530 126),(R (R (R Z5765 u56 56) u109 109) u120 120),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2401,Z6416,Z2401,Z2401⟩,⟨Z3376,Z7366,Z3376,Z3376⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z5277 u107 107) u109 109),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1754,(R Z5839 u117 117),Z1754,Z1754⟩,⟨Z2610,Z6660,Z2610,Z2610⟩,⟨Z3663,Z7564,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4084,Z7803,(R u1 Z36 1)⟩,⟨(R Z1073 u117 117),(R (R (R Z5414 u90 90) u117 117) u127 127),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R u7 Z1997 7),Z6058,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z2945 57),Z6876,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z330 71),(R (R (R Z4639 u56 56) u109 109) u120 120),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1232 u120 120),(R (R Z5640 u56 56) u120 120),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨Z2247,(R Z6296 u80 80),Z2247,Z2247⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),Z7090,(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨(R (R u76 Z593 76) u80 80),(R (R (R Z5033 u56 56) u109 109) u120 120),(R (R u76 Z593 76) u80 80),(R (R u76 Z593 76) u80 80)⟩,⟨Z1581,(R Z5784 u117 117),Z1581,Z1581⟩,⟨Z2454,Z6460,Z2454,Z2454⟩,⟨Z3441,(R Z7408 u80 80),Z3441,Z3441⟩⟩,⟨⟨(R Z783 u12 12),Z5296,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1818,(R Z5858 u117 117),Z1818,Z1818⟩,⟨(R u99 Z2656 99),Z6700,(R u99 Z2656 99),(R u99 Z2656 99)⟩,⟨Z3715,Z7600,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4243 u56 56) u120 120),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1106,(R (R Z5529 u56 56) u120 120),Z1106,Z1106⟩,⟨Z2074,Z6120,Z2074,Z2074⟩,⟨(R u121 Z2962 121),Z6896,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z364 71),(R (R (R Z4709 u56 56) u117 117) u120 120),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u27 Z1353 27),(R Z5673 u107 107),(R u27 Z1353 27),(R u27 Z1353 27)⟩,⟨(R u76 Z2286 76),(R Z6340 u80 80),(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3228,Z7164,Z3228,Z3228⟩⟩,⟨⟨Z637,(R Z5195 u90 90),Z637,Z637⟩,⟨Z1654,(R (R Z5801 u107 107) u127 127),Z1654,Z1654⟩,⟨(R Z2506 u80 80),Z6520,(R Z2506 u80 80),(R Z2506 u80 80)⟩,⟨Z3522,(R Z7483 u80 80),Z3522,Z3522⟩⟩,⟨⟨Z859,(R Z5342 u90 90),Z859,Z859⟩,⟨(R u99 Z1849 99),Z5902,(R u99 Z1849 99),(R u99 Z1849 99)⟩,⟨Z2706,Z6766,Z2706,Z2706⟩,⟨Z3763,(R Z7646 u28 28),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4383,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1129,(R (R Z5574 u56 56) u120 120),Z1129,Z1129⟩,⟨(R (R Z2131 u107 107) u109 109),(R Z6176 u80 80),(R (R Z2131 u107 107) u109 109),(R (R Z2131 u107 107) u109 109)⟩,⟨(R u57 Z3030 57),(R Z6934 u80 80),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4936 u127 127),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1461,(R Z5701 u127 127),Z1461,Z1461⟩,⟨Z2320,Z6382,Z2320,Z2320⟩,⟨Z3323,(R Z7295 u80 80),Z3323,Z3323⟩⟩,⟨⟨Z687,(R Z5239 u109 109),Z687,Z687⟩,⟨(R u99 (R u65 Z1700 65) 99),(R (R Z5819 u109 109) u117 117),(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,⟨Z2570,(R Z6568 u28 28),Z2570,Z2570⟩,⟨Z3577,(R Z7522 u28 28),Z3577,Z3577⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z5376 u90 90),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1870,Z5978,Z1870,Z1870⟩,⟨Z2744,Z6804,Z2744,Z2744⟩,⟨Z3824,Z7725,Z3824,Z3824⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3876,(R Z7762 u28 28),(R u65 Z20 65)⟩,⟨(R u20 Z989 20),(R (R Z5399 u90 90) u117 117),(R u20 Z989 20),(R u20 Z989 20)⟩,⟨(R u38 Z1940 38),Z6030,(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),(R Z6847 u28 28),(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4587 u127 127),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u71 Z1175 71),(R Z5619 u107 107),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2186,Z6244,Z2186,Z2186⟩,⟨Z3120,Z7036,Z3120,Z3120⟩⟩,⟨⟨(R u76 Z520 76),Z4995,(R u76 Z520 76),(R u76 Z520 76)⟩,⟨(R u126 Z1542 126),Z5769,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2407,Z6430,Z2407,Z2407⟩,⟨Z3385,Z7383,Z3385,Z3385⟩⟩,⟨⟨(R u71 Z742 71),(R (R (R Z5282 u56 56) u107 107) u120 120),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1761 u102 102),(R Z5843 u117 117),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2620,Z6672,Z2620,Z2620⟩,⟨Z3677,Z7579,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4111 u56 56) u120 120),Z7810,(R u1 Z40 1)⟩,⟨Z1077,Z5511,Z1077,Z1077⟩,⟨(R u71 Z2013 71),Z6068,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z2949 121),Z6881,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z334,(R Z4660 u117 117),Z334,Z334⟩,⟨(R u57 (R u27 Z1239 27) 57),(R (R (R Z5647 u56 56) u117 117) u120 120),(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,⟨Z2254,(R Z6308 u80 80),Z2254,Z2254⟩,⟨(R u126 Z3199 126),Z7105,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R (R u76 Z598 76) u80 80),(R Z5038 u117 117),(R (R u76 Z598 76) u80 80),(R (R u76 Z598 76) u80 80)⟩,⟨(R (R Z1602 u91 91) u127 127),(R (R Z5789 u107 107) u109 109),(R (R Z1602 u91 91) u127 127),(R (R Z1602 u91 91) u127 127)⟩,⟨Z2472,Z6484,Z2472,Z2472⟩,⟨Z3451,(R Z7419 u80 80),Z3451,Z3451⟩⟩,⟨⟨(R u1 Z823 1),Z5301,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1832,(R (R (R Z5863 u56 56) u117 117) u120 120),Z1832,Z1832⟩,⟨Z2666,Z6708,Z2666,Z2666⟩,⟨Z3732,Z7618,Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4252 u127 127),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1113,(R Z5550 u127 127),Z1113,Z1113⟩,⟨(R (R Z2080 u102 102) u120 120),Z6128,(R (R Z2080 u102 102) u120 120),(R (R Z2080 u102 102) u120 120)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6900,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R Z386 u80 80),(R (R Z4723 u56 56) u120 120),(R Z386 u80 80),(R Z386 u80 80)⟩,⟨(R u27 Z1360 27),(R Z5678 u107 107),(R u27 Z1360 27),(R u27 Z1360 27)⟩,⟨Z2297,Z6350,Z2297,Z2297⟩,⟨(R Z3232 u64 64),(R Z7178 u28 28),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R Z651 u109 109),(R Z5201 u90 90),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨(R Z1658 u80 80),(R (R Z5806 u107 107) u127 127),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u57 Z2515 57),Z6530,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3534,Z7493,Z3534,Z3534⟩⟩,⟨⟨Z873,(R (R Z5348 u90 90) u117 117),Z873,Z873⟩,⟨(R u99 Z1853 99),Z5930,(R u99 Z1853 99),(R u99 Z1853 99)⟩,⟨(R (R Z2717 u84 84) u120 120),Z6774,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,⟨Z3780,(R Z7688 u28 28),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4405 u117 117),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1139 7),(R (R (R Z5581 u56 56) u117 117) u120 120),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2147,Z6188,Z2147,Z2147⟩,⟨(R u57 (R u27 Z3034 27) 57),Z6957,(R u57 (R u27 Z3034 27) 57),(R u57 (R u27 Z3034 27) 57)⟩⟩,⟨⟨Z446,(R Z4946 u90 90),Z446,Z446⟩,⟨(R Z1471 u30 30),(R (R (R Z5706 u56 56) u120 120) u127 127),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u62 Z2354 62),Z6390,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3333,Z7307,Z3333,Z3333⟩⟩,⟨⟨(R Z700 u80 80),(R Z5246 u127 127),(R Z700 u80 80),(R Z700 u80 80)⟩,⟨(R u38 Z1718 38),(R (R Z5824 u109 109) u117 117),(R u38 Z1718 38),(R u38 Z1718 38)⟩,⟨Z2582,Z6586,Z2582,Z2582⟩,⟨Z3593,(R Z7529 u28 28),Z3593,Z3593⟩⟩,⟨⟨(R u27 (R u20 Z926 20) 27),(R Z5380 u90 90),(R u27 (R u20 Z926 20) 27),(R u27 (R u20 Z926 20) 27)⟩,⟨(R u38 Z1876 38),Z5988,(R u38 Z1876 38),(R u38 Z1876 38)⟩,⟨(R u62 (R u38 Z2780 38) 62),Z6813,(R u62 (R u38 Z2780 38) 62),(R u62 (R u38 Z2780 38) 62)⟩,⟨Z3835,(R Z7735 u28 28),Z3835,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3880,(R Z7768 u28 28),(R u65 Z28 65)⟩,⟨Z1044,(R (R Z5404 u90 90) u117 117),Z1044,Z1044⟩,⟨(R u38 Z1949 38),(R Z6042 u80 80),(R u38 Z1949 38),(R u38 Z1949 38)⟩,⟨(R (R Z2877 u117 117) u127 127),Z6858,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4607 u107 107) u117 117),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u20 Z1193 20),(R Z5625 u109 109),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z2195,Z6260,Z2195,Z2195⟩,⟨(R u62 (R u57 Z3125 57) 62),Z7055,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u76 Z576 76),(R (R Z5018 u56 56) u120 120),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1557,(R Z5773 u127 127),Z1557,Z1557⟩,⟨Z2423,Z6440,Z2423,Z2423⟩,⟨Z3413,Z7390,Z3413,Z3413⟩⟩,⟨⟨(R u71 Z749 71),(R Z5286 u109 109),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u99 Z1792 99),(R Z5848 u117 117),(R u99 Z1792 99),(R u99 Z1792 99)⟩,⟨(R u99 Z2642 99),Z6678,(R u99 Z2642 99),(R u99 Z2642 99)⟩,⟨Z3694,(R Z7588 u28 28),Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4199,Z7817,(R u1 Z44 1)⟩,⟨Z1086,Z5515,Z1086,Z1086⟩,⟨(R u99 (R u71 Z2021 71) 99),Z6092,(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,⟨(R u121 Z2954 121),Z6887,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u7 Z339 7),Z4667,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u121 Z1279 121),(R Z5663 u107 107),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2267 u12 12),(R Z6318 u80 80),(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨(R u126 Z3203 126),Z7126,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z615,(R (R Z5044 u56 56) u120 120),Z615,Z615⟩,⟨Z1606,(R (R (R (R Z5793 u56 56) u107 107) u109 109) u120 120),Z1606,Z1606⟩,⟨(R Z2480 u64 64),(R Z6494 u28 28),(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3471,(R Z7456 u80 80),Z3471,Z3471⟩⟩,⟨⟨(R u65 Z843 65),(R (R (R Z5307 u56 56) u117 117) u120 120),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1836,(R (R (R (R Z5870 u56 56) u117 117) u120 120) u127 127),Z1836,Z1836⟩,⟨(R u20 Z2676 20),Z6717,(R u20 Z2676 20),(R u20 Z2676 20)⟩,⟨Z3738,Z7626,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u20 Z157 20),(R (R Z4279 u90 90) u107 107),(R u20 Z157 20),(R u20 Z157 20)⟩,⟨Z1119,(R (R (R Z5556 u56 56) u107 107) u120 120),Z1119,Z1119⟩,⟨(R u57 Z2086 57),Z6148,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6920,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u1 Z396 1),Z4927,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R (R u27 Z1364 27) u28 28),(R (R (R Z5684 u56 56) u109 109) u120 120),(R (R u27 Z1364 27) u28 28),(R (R u27 Z1364 27) u28 28)⟩,⟨Z2304,Z6358,Z2304,Z2304⟩,⟨(R u126 Z3303 126),Z7243,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z656,(R Z5206 u90 90),Z656,Z656⟩,⟨(R u1 Z1669 1),(R (R (R (R Z5811 u56 56) u107 107) u117 117) u120 120),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨(R u57 Z2525 57),(R Z6548 u28 28),(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3564,(R Z7512 u28 28),Z3564,Z3564⟩⟩,⟨⟨Z881,(R (R Z5354 u90 90) u107 107),Z881,Z881⟩,⟨Z1857,Z5956,Z1857,Z1857⟩,⟨Z2725,(R Z6782 u80 80),Z2725,Z2725⟩,⟨Z3786,Z7700,Z3786,Z3786⟩⟩⟩,⟨⟨⟨Z261,(R Z4453 u117 117),Z261,Z261⟩,⟨(R u7 Z1146 7),(R (R (R Z5585 u56 56) u120 120) u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2159,Z6200,Z2159,Z2159⟩,⟨(R (R Z3093 u28 28) u64 64),Z6970,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R Z462 u12 12),Z4966,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1485,(R Z5756 u107 107),Z1485,Z1485⟩,⟨(R u62 (R u38 Z2362 38) 62),Z6402,(R u62 (R u38 Z2362 38) 62),(R u62 (R u38 Z2362 38) 62)⟩,⟨Z3351,Z7327,Z3351,Z3351⟩⟩,⟨⟨(R Z704 u80 80),(R (R Z5255 u56 56) u120 120),(R Z704 u80 80),(R Z704 u80 80)⟩,⟨(R u38 Z1729 38),(R (R (R Z5829 u56 56) u109 109) u120 120),(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨Z2590,Z6596,Z2590,Z2590⟩,⟨Z3614,Z7536,Z3614,Z3614⟩⟩,⟨⟨(R (R (R Z967 u67 67) u84 84) u91 91),(R (R Z5384 u90 90) u107 107),(R (R (R Z967 u67 67) u84 84) u91 91),(R (R (R Z967 u67 67) u84 84) u91 91)⟩,⟨Z1888,Z5996,Z1888,Z1888⟩,⟨(R u62 (R u38 Z2792 38) 62),Z6824,(R u62 (R u38 Z2792 38) 62),(R u62 (R u38 Z2792 38) 62)⟩,⟨Z3858,(R Z7740 u28 28),Z3858,Z3858⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3863,(R Z7746 u28 28),(R u1 Z6 1)⟩,⟨(R u20 Z974 20),(R (R Z5390 u90 90) u109 109),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R (R Z1923 u109 109) u117 117),Z6011,(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨Z2839,(R Z6839 u28 28),Z2839,Z2839⟩⟩,⟨⟨Z294,(R Z4483 u109 109),Z294,Z294⟩,⟨(R u71 Z1163 71),(R (R Z5595 u56 56) u120 120),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2169,Z6220,Z2169,Z2169⟩,⟨Z3106,Z6990,Z3106,Z3106⟩⟩,⟨⟨(R u76 Z479 76),(R Z4978 u127 127),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1497,(R Z5761 u109 109),Z1497,Z1497⟩,⟨(R u126 Z2386 126),(R Z6410 u28 28),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3372,(R Z7354 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z5274 u56 56) u120 120),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1746,(R (R (R Z5835 u56 56) u109 109) u120 120),Z1746,Z1746⟩,⟨Z2605,Z6624,Z2605,Z2605⟩,⟨Z3620,Z7558,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3885,Z7791,(R u65 Z33 65)⟩,⟨Z1054,(R (R Z5411 u90 90) u127 127),Z1054,Z1054⟩,⟨(R u7 Z1987 7),Z6052,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z2942 57),Z6872,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4627 u109 109),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1229 u84 84),Z5632,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2243,Z6286,Z2243,Z2243⟩,⟨(R u62 Z3181 62),(R (R Z7072 u28 28) u80 80),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u76 Z587 76),(R (R (R Z5026 u56 56) u107 107) u120 120),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u27 Z1565 27),(R (R Z5780 u56 56) u120 120),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R (R Z2451 u109 109) u127 127),Z6450,(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,⟨Z3425,(R Z7403 u80 80),Z3425,Z3425⟩⟩,⟨⟨(R Z780 u12 12),Z5292,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R (R u99 (R Z1815 u67 67) 99) u107 107),(R (R Z5854 u56 56) u120 120),(R (R u99 (R Z1815 u67 67) 99) u107 107),(R (R u99 (R Z1815 u67 67) 99) u107 107)⟩,⟨(R u99 Z2649 99),Z6692,(R u99 Z2649 99),(R u99 Z2649 99)⟩,⟨Z3710,(R Z7594 u28 28),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4237 u117 117),Z7843,(R u65 Z65 65)⟩,⟨(R Z1102 u30 30),(R Z5524 u109 109),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u38 Z2045 38),(R Z6112 u80 80),(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨(R u121 Z2959 121),Z6892,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4684 u56 56) u120 120),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1312 u28 28),(R (R Z5669 u56 56) u120 120),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u76 Z2283 76),(R Z6334 u80 80),(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨(R u126 Z3208 126),Z7147,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z625,(R (R Z5053 u117 117) u127 127),Z625,Z625⟩,⟨Z1637,(R (R Z5798 u107 107) u117 117),Z1637,Z1637⟩,⟨(R Z2503 u80 80),Z6514,(R Z2503 u80 80),(R Z2503 u80 80)⟩,⟨Z3517,(R Z7475 u80 80),Z3517,Z3517⟩⟩,⟨⟨(R u65 Z853 65),(R Z5327 u90 90),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u99 Z1846 99),Z5878,(R u99 Z1846 99),(R u99 Z1846 99)⟩,⟨Z2694,Z6743,Z2694,Z2694⟩,⟨Z3759,Z7637,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),(R (R (R Z4304 u56 56) u90 90) u120 120),(R (R Z190 u67 67) u84 84),(R (R Z190 u67 67) u84 84)⟩,⟨Z1126,(R Z5568 u117 117),Z1126,Z1126⟩,⟨Z2105,Z6164,Z2105,Z2105⟩,⟨(R u57 Z3021 57),Z6930,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4933 u117 117),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1447,(R (R Z5695 u56 56) u120 120),Z1447,Z1447⟩,⟨Z2316,Z6368,Z2316,Z2316⟩,⟨Z3320,Z7284,Z3320,Z3320⟩⟩,⟨⟨Z683,(R (R Z5232 u56 56) u120 120),Z683,Z683⟩,⟨(R u65 Z1694 65),(R (R Z5816 u107 107) u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2548 121),(R Z6558 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3572,Z7519,Z3572,Z3572⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R Z5373 u90 90) u107 107),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1862,(R Z5972 u80 80),Z1862,Z1862⟩,⟨Z2738,(R Z6796 u28 28),Z2738,Z2738⟩,⟨Z3808,Z7718,Z3808,Z3808⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3873,(R Z7759 u28 28),(R u1 Z16 1)⟩,⟨(R u20 Z982 20),(R (R Z5395 u90 90) u109 109),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R u38 Z1928 38),Z6022,(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R Z2850 u56 56),(R Z6844 u28 28),(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R Z298 u102 102),(R Z4560 u109 109),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u71 Z1171 71),(R (R Z5614 u56 56) u120 120),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2180,Z6232,Z2180,Z2180⟩,⟨Z3117,(R Z6996 u28 28),Z3117,Z3117⟩⟩,⟨⟨Z493,(R Z4987 u117 117),Z493,Z493⟩,⟨(R u126 Z1535 126),(R Z5766 u109 109),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2402,Z6418,Z2402,Z2402⟩,⟨Z3378,Z7367,Z3378,Z3378⟩⟩,⟨⟨(R u7 Z722 7),(R Z5278 u107 107),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1758,(R (R Z5840 u56 56) u120 120),Z1758,Z1758⟩,⟨Z2611,Z6664,Z2611,Z2611⟩,⟨Z3670,(R Z7568 u28 28),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4088 u107 107),Z7806,(R u1 Z37 1)⟩,⟨(R Z1074 u117 117),(R (R (R Z5415 u56 56) u90 90) u120 120),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u71 Z2007 71),Z6060,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z2946 57),Z6877,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z331 71),(R (R (R Z4640 u56 56) u109 109) u120 120),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z5642 u127 127),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2248,(R Z6300 u80 80),Z2248,Z2248⟩,⟨(R u126 Z3195 126),Z7093,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R (R u76 Z594 76) u80 80),(R (R Z5035 u109 109) u127 127),(R (R u76 Z594 76) u80 80),(R (R u76 Z594 76) u80 80)⟩,⟨Z1582,(R (R Z5785 u117 117) u127 127),Z1582,Z1582⟩,⟨Z2459,Z6472,Z2459,Z2459⟩,⟨Z3443,(R Z7412 u80 80),Z3443,Z3443⟩⟩,⟨⟨(R Z784 u12 12),(R Z5297 u127 127),(R Z784 u12 12),(R Z784 u12 12)⟩,⟨Z1829,(R (R Z5859 u117 117) u127 127),Z1829,Z1829⟩,⟨(R u99 Z2658 99),Z6702,(R u99 Z2658 99),(R u99 Z2658 99)⟩,⟨Z3716,Z7601,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4244 u56 56) u120 120),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1108,(R Z5547 u117 117),Z1108,Z1108⟩,⟨(R (R Z2077 u102 102) u120 120),Z6122,(R (R Z2077 u102 102) u120 120),(R (R Z2077 u102 102) u120 120)⟩,⟨(R u121 Z2963 121),Z6897,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z366 71),(R (R (R Z4711 u56 56) u117 117) u120 120),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u27 Z1355 27),(R Z5674 u107 107),(R u27 Z1355 27),(R u27 Z1355 27)⟩,⟨(R u76 Z2287 76),(R Z6342 u80 80),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3229,Z7165,Z3229,Z3229⟩⟩,⟨⟨(R Z647 u109 109),(R Z5198 u90 90),(R Z647 u109 109),(R Z647 u109 109)⟩,⟨(R Z1655 u80 80),(R (R Z5803 u107 107) u117 117),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2507,Z6524,Z2507,Z2507⟩,⟨Z3524,Z7490,Z3524,Z3524⟩⟩,⟨⟨Z864,(R (R Z5343 u90 90) u107 107),Z864,Z864⟩,⟨(R u99 Z1850 99),Z5906,(R u99 Z1850 99),(R u99 Z1850 99)⟩,⟨(R (R Z2714 u84 84) u120 120),Z6768,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,⟨Z3775,(R Z7647 u28 28),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4387 u107 107),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1132 7),(R Z5576 u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2136,Z6178,Z2136,Z2136⟩,⟨(R u57 (R u27 Z3031 27) 57),(R Z6937 u80 80),(R u57 (R u27 Z3031 27) 57),(R u57 (R u27 Z3031 27) 57)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4942 u90 90),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1464,(R (R (R Z5702 u56 56) u117 117) u120 120),Z1464,Z1464⟩,⟨Z2321,Z6384,Z2321,Z2321⟩,⟨Z3325,(R Z7298 u80 80),Z3325,Z3325⟩⟩,⟨⟨Z695,Z5241,Z695,Z695⟩,⟨(R u99 (R u65 Z1701 65) 99),(R (R (R Z5820 u56 56) u109 109) u120 120),(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,⟨Z2573,Z6572,Z2573,Z2573⟩,⟨Z3579,(R Z7526 u28 28),Z3579,Z3579⟩⟩,⟨⟨Z917,(R Z5377 u90 90),Z917,Z917⟩,⟨Z1871,Z5980,Z1871,Z1871⟩,⟨Z2745,Z6807,Z2745,Z2745⟩,⟨Z3825,Z7726,Z3825,Z3825⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3877,(R Z7763 u28 28),(R u65 Z21 65)⟩,⟨(R (R u20 Z992 20) u28 28),(R (R (R Z5400 u56 56) u90 90) u120 120),(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,⟨(R u38 Z1942 38),Z6032,(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R (R Z2874 u117 117) u120 120),Z6851,(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z4591 u107 107) u109 109),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1177,(R (R Z5621 u107 107) u117 117),Z1177,Z1177⟩,⟨Z2187,Z6248,Z2187,Z2187⟩,⟨Z3121,Z7037,Z3121,Z3121⟩⟩,⟨⟨(R (R (R Z545 u67 67) u91 91) u107 107),(R (R Z4999 u56 56) u120 120),(R (R (R Z545 u67 67) u91 91) u107 107),(R (R (R Z545 u67 67) u91 91) u107 107)⟩,⟨(R u126 Z1546 126),(R Z5770 u117 117),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2411,Z6432,Z2411,Z2411⟩,⟨Z3386,Z7384,Z3386,Z3386⟩⟩,⟨⟨(R u71 Z745 71),(R Z5283 u107 107),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1762,(R (R Z5844 u56 56) u120 120),Z1762,Z1762⟩,⟨(R Z2634 u35 35),Z6673,(R Z2634 u35 35),(R Z2634 u35 35)⟩,⟨Z3689,Z7583,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4112 u56 56) u120 120),Z7812,(R u1 Z41 1)⟩,⟨Z1079,(R Z5512 u107 107),Z1079,Z1079⟩,⟨(R u99 (R u71 Z2016 71) 99),Z6080,(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,⟨(R u121 Z2950 121),Z6884,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4663 u56 56) u120 120),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u57 Z1242 57),(R (R Z5649 u117 117) u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2256,(R (R Z6310 u28 28) u80 80),Z2256,Z2256⟩,⟨(R u126 Z3200 126),Z7112,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z599,(R (R Z5039 u56 56) u120 120),Z599,Z599⟩,⟨(R Z1603 u127 127),(R (R Z5790 u107 107) u109 109),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R Z2475 u64 64),Z6486,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3458,(R Z7428 u80 80),Z3458,Z3458⟩⟩,⟨⟨(R u1 Z828 1),(R Z5302 u127 127),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1833,(R (R Z5866 u56 56) u120 120),Z1833,Z1833⟩,⟨Z2668,Z6710,Z2668,Z2668⟩,⟨Z3733,Z7623,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4267 u90 90),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1114,(R (R Z5551 u107 107) u109 109),Z1114,Z1114⟩,⟨(R Z2081 u120 120),(R Z6130 u28 28),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6901,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z387,(R (R Z4724 u56 56) u120 120),Z387,Z387⟩,⟨(R u27 Z1361 27),(R (R Z5679 u107 107) u127 127),(R u27 Z1361 27),(R u27 Z1361 27)⟩,⟨Z2299,Z6352,Z2299,Z2299⟩,⟨(R Z3233 u64 64),(R Z7217 u28 28),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z652,(R Z5202 u90 90),Z652,Z652⟩,⟨Z1659,(R (R Z5807 u107 107) u117 117),Z1659,Z1659⟩,⟨(R u57 Z2516 57),Z6532,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3545,Z7496,Z3545,Z3545⟩⟩,⟨⟨(R u20 Z875 20),(R (R (R Z5349 u56 56) u90 90) u120 120),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨(R u99 Z1854 99),Z5942,(R u99 Z1854 99),(R u99 Z1854 99)⟩,⟨(R (R Z2718 u84 84) u120 120),Z6777,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,⟨Z3782,(R Z7692 u28 28),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4408 u117 117),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1141 7),(R Z5582 u117 117),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2149,Z6190,Z2149,Z2149⟩,⟨(R u121 Z3046 121),(R Z6961 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z450,(R Z4947 u90 90),Z450,Z450⟩,⟨(R Z1472 u30 30),(R (R Z5753 u107 107) u109 109),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u62 (R u38 Z2356 38) 62),Z6392,(R u62 (R u38 Z2356 38) 62),(R u62 (R u38 Z2356 38) 62)⟩,⟨Z3337,Z7308,Z3337,Z3337⟩⟩,⟨⟨(R Z701 u80 80),(R Z5249 u107 107),(R Z701 u80 80),(R Z701 u80 80)⟩,⟨(R u38 Z1723 38),(R (R (R Z5825 u56 56) u109 109) u120 120),(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨Z2584,Z6588,Z2584,Z2584⟩,⟨Z3596,(R Z7530 u28 28),Z3596,Z3596⟩⟩,⟨⟨Z956,(R (R Z5381 u90 90) u127 127),Z956,Z956⟩,⟨(R u38 Z1877 38),(R Z5990 u28 28),(R u38 Z1877 38),(R u38 Z1877 38)⟩,⟨(R u62 Z2781 62),Z6816,(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3837,(R Z7736 u28 28),Z3837,Z3837⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3881,Z7771,(R u65 Z29 65)⟩,⟨Z1046,(R (R (R Z5405 u56 56) u90 90) u120 120),Z1046,Z1046⟩,⟨(R u38 Z1950 38),(R Z6044 u80 80),(R u38 Z1950 38),(R u38 Z1950 38)⟩,⟨(R u57 Z2938 57),Z6859,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4608 u107 107) u117 117),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u20 Z1199 20),(R Z5626 u109 109),(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨Z2196,Z6264,Z2196,Z2196⟩,⟨(R u62 (R u57 Z3129 57) 62),Z7056,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u76 Z580 76),Z5019,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R u27 Z1558 27),(R Z5775 u117 117),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2425,Z6442,Z2425,Z2425⟩,⟨Z3415,(R Z7398 u80 80),Z3415,Z3415⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z5288 u109 109) u117 117),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u99 Z1794 99),(R (R Z5849 u117 117) u127 127),(R u99 Z1794 99),(R u99 Z1794 99)⟩,⟨(R u99 Z2645 99),Z6680,(R u99 Z2645 99),(R u99 Z2645 99)⟩,⟨Z3696,(R Z7589 u28 28),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4203,Z7834,(R u1 Z45 1)⟩,⟨Z1088,Z5516,Z1088,Z1088⟩,⟨(R u99 (R u71 Z2022 71) 99),Z6094,(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,⟨(R u121 Z2955 121),Z6888,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4671 u127 127),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u121 Z1280 121),Z5665,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2279,(R Z6320 u80 80),Z2279,Z2279⟩,⟨(R u126 Z3204 126),(R Z7132 u28 28),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z618,(R Z5046 u127 127),Z618,Z618⟩,⟨Z1614,(R (R Z5794 u107 107) u109 109),Z1614,Z1614⟩,⟨Z2482,(R Z6496 u28 28),Z2482,Z2482⟩,⟨Z3472,(R Z7457 u80 80),Z3472,Z3472⟩⟩,⟨⟨(R u65 Z845 65),(R Z5308 u117 117),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1837,(R (R Z5871 u117 117) u127 127),Z1837,Z1837⟩,⟨Z2680,Z6719,Z2680,Z2680⟩,⟨Z3739,Z7627,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),(R (R Z4284 u90 90) u109 109),(R u20 Z160 20),(R u20 Z160 20)⟩,⟨Z1121,(R Z5559 u109 109),Z1121,Z1121⟩,⟨(R u57 Z2089 57),Z6152,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6921,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4929 u109 109),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R u27 Z1365 27) u28 28),(R Z5689 u117 117),(R (R u27 Z1365 27) u28 28),(R (R u27 Z1365 27) u28 28)⟩,⟨Z2306,Z6360,Z2306,Z2306⟩,⟨(R u126 Z3306 126),(R Z7252 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z657,(R (R Z5207 u90 90) u127 127),Z657,Z657⟩,⟨(R u1 Z1677 1),(R (R Z5812 u107 107) u117 117),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u121 Z2535 121),(R Z6550 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3566,Z7513,Z3566,Z3566⟩⟩,⟨⟨Z882,(R Z5356 u90 90),Z882,Z882⟩,⟨Z1858,Z5958,Z1858,Z1858⟩,⟨Z2729,(R Z6788 u80 80),Z2729,Z2729⟩,⟨Z3787,Z7701,Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u38 Z267 38),(R (R Z4459 u56 56) u120 120),(R u38 Z267 38),(R u38 Z267 38)⟩,⟨(R u7 Z1148 7),Z5588,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2161,Z6202,Z2161,Z2161⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z6972 u28 28),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u76 Z467 76),(R Z4971 u109 109),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1487,(R (R Z5757 u107 107) u117 117),Z1487,Z1487⟩,⟨(R u62 Z2364 62),Z6404,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3352,Z7330,Z3352,Z3352⟩⟩,⟨⟨Z705,(R Z5257 u127 127),Z705,Z705⟩,⟨Z1732,(R (R Z5831 u109 109) u127 127),Z1732,Z1732⟩,⟨Z2596,Z6600,Z2596,Z2596⟩,⟨Z3615,Z7537,Z3615,Z3615⟩⟩,⟨⟨(R (R (R Z968 u67 67) u84 84) u91 91),(R (R (R Z5386 u90 90) u107 107) u117 117),(R (R (R Z968 u67 67) u84 84) u91 91),(R (R (R Z968 u67 67) u84 84) u91 91)⟩,⟨Z1897,Z5998,Z1897,Z1897⟩,⟨(R u126 Z2816 126),(R Z6829 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3859,(R Z7742 u28 28),Z3859,Z3859⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3864,(R Z7754 u28 28),(R u1 Z7 1)⟩,⟨(R u20 Z976 20),(R (R Z5391 u90 90) u109 109),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R u38 Z1925 38),Z6012,(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨Z2842,(R Z6840 u28 28),Z2842,Z2842⟩⟩,⟨⟨(R Z295 u102 102),(R (R Z4504 u56 56) u120 120),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u71 Z1165 71),(R Z5608 u107 107),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2171,Z6224,Z2171,Z2171⟩,⟨Z3114,(R Z6992 u28 28),Z3114,Z3114⟩⟩,⟨⟨(R u76 Z481 76),(R Z4983 u109 109),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1498,(R Z5762 u109 109),Z1498,Z1498⟩,⟨(R u126 Z2390 126),(R Z6411 u28 28),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3373,(R Z7357 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R u7 Z716 7),Z5275,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1752,(R (R (R (R Z5836 u56 56) u109 109) u120 120) u127 127),Z1752,Z1752⟩,⟨Z2607,Z6628,Z2607,Z2607⟩,⟨Z3635,Z7559,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z3886,Z7792,(R (R u65 Z34 65) u67 67)⟩,⟨Z1070,(R (R (R (R Z5412 u56 56) u90 90) u117 117) u120 120),Z1070,Z1070⟩,⟨(R u7 Z1992 7),Z6054,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2943 57),Z6874,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4635 u109 109) u117 117),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R Z5635 u56 56) u120 120),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2244,Z6292,Z2244,Z2244⟩,⟨(R u62 Z3182 62),(R Z7073 u80 80),(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R u76 Z588 76),(R Z5029 u109 109),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R u27 Z1566 27),(R Z5782 u127 127),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R (R Z2452 u107 107) u127 127),Z6452,(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3427,(R Z7405 u80 80),Z3427,Z3427⟩⟩,⟨⟨(R Z781 u12 12),(R Z5294 u117 117),(R Z781 u12 12),(R Z781 u12 12)⟩,⟨(R (R u99 (R Z1816 u67 67) 99) u107 107),(R Z5856 u127 127),(R (R u99 (R Z1816 u67 67) 99) u107 107),(R (R u99 (R Z1816 u67 67) 99) u107 107)⟩,⟨(R u99 Z2651 99),Z6694,(R u99 Z2651 99),(R u99 Z2651 99)⟩,⟨Z3712,(R Z7595 u28 28),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4239 u117 117),Z7844,(R u65 Z66 65)⟩,⟨Z1103,Z5527,Z1103,Z1103⟩,⟨(R Z2055 u56 56),Z6114,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u121 Z2960 121),Z6893,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4699 u56 56) u120 120),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1314 u28 28) u30 30),Z5670,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u76 Z2284 76),(R Z6336 u80 80),(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨(R u126 Z3209 126),Z7158,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z628,(R (R Z5054 u56 56) u120 120),Z628,Z628⟩,⟨Z1650,(R (R (R Z5799 u56 56) u107 107) u120 120),Z1650,Z1650⟩,⟨(R Z2504 u80 80),Z6516,(R Z2504 u80 80),(R Z2504 u80 80)⟩,⟨Z3519,(R Z7476 u80 80),Z3519,Z3519⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z5336 u90 90) u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u99 Z1847 99),Z5886,(R u99 Z1847 99),(R u99 Z1847 99)⟩,⟨Z2695,Z6759,Z2695,Z2695⟩,⟨Z3760,Z7641,Z3760,Z3760⟩⟩⟩,⟨⟨⟨Z194,(R (R Z4311 u90 90) u127 127),Z194,Z194⟩,⟨Z1127,(R (R Z5569 u56 56) u120 120),Z1127,Z1127⟩,⟨(R u121 Z2117 121),Z6168,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 (R u27 Z3022 27) 57),Z6931,(R u57 (R u27 Z3022 27) 57),(R u57 (R u27 Z3022 27) 57)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4934 u56 56) u120 120),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1458,Z5696,Z1458,Z1458⟩,⟨Z2318,Z6378,Z2318,Z2318⟩,⟨Z3321,(R Z7293 u80 80),Z3321,Z3321⟩⟩,⟨⟨Z684,Z5237,Z684,Z684⟩,⟨(R u65 Z1695 65),(R Z5817 u109 109),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2556 u117 117),(R Z6560 u28 28),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3574,Z7520,Z3574,Z3574⟩⟩,⟨⟨(R Z913 u84 84),(R (R Z5374 u90 90) u109 109),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1863,Z5974,Z1863,Z1863⟩,⟨Z2740,Z6797,Z2740,Z2740⟩,⟨Z3809,Z7723,Z3809,Z3809⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3874,(R Z7760 u28 28),(R u1 Z17 1)⟩,⟨(R u20 Z983 20),(R (R (R Z5396 u90 90) u109 109) u127 127),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨(R u38 Z1931 38),Z6024,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨Z2851,(R Z6845 u28 28),Z2851,Z2851⟩⟩,⟨⟨(R u7 Z302 7),(R (R Z4579 u56 56) u120 120),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u71 Z1172 71),(R Z5616 u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2183,(R Z6236 u80 80),Z2183,Z2183⟩,⟨Z3118,(R Z6999 u28 28),Z3118,Z3118⟩⟩,⟨⟨(R u27 Z512 27),(R (R Z4988 u56 56) u120 120),(R u27 Z512 27),(R u27 Z512 27)⟩,⟨(R u126 Z1536 126),(R (R Z5767 u109 109) u127 127),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2404,Z6420,Z2404,Z2404⟩,⟨Z3382,Z7372,Z3382,Z3382⟩⟩,⟨⟨(R u7 Z723 7),(R Z5279 u107 107),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1759 u102 102),Z5841,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨Z2612,Z6666,Z2612,Z2612⟩,⟨Z3672,Z7573,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4092 u109 109),Z7808,(R u1 Z38 1)⟩,⟨(R Z1075 u117 117),(R (R (R (R Z5416 u56 56) u90 90) u120 120) u127 127),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R u99 (R u71 Z2010 71) 99),(R Z6062 u28 28),(R u99 (R u71 Z2010 71) 99),(R u99 (R u71 Z2010 71) 99)⟩,⟨(R u57 Z2947 57),Z6878,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4647 u109 109) u127 127),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R Z5644 u56 56) u120 120),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2250,(R Z6304 u80 80),Z2250,Z2250⟩,⟨(R u126 Z3197 126),(R Z7097 u28 28),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R (R u76 Z595 76) u80 80),Z5036,(R (R u76 Z595 76) u80 80),(R (R u76 Z595 76) u80 80)⟩,⟨(R Z1600 u91 91),(R (R Z5786 u56 56) u120 120),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨Z2461,Z6476,Z2461,Z2461⟩,⟨Z3445,(R (R Z7413 u28 28) u80 80),Z3445,Z3445⟩⟩,⟨⟨Z811,(R Z5299 u117 117),Z811,Z811⟩,⟨Z1830,(R (R Z5860 u56 56) u120 120),Z1830,Z1830⟩,⟨(R u99 Z2659 99),Z6704,(R u99 Z2659 99),(R u99 Z2659 99)⟩,⟨Z3719,Z7603,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4248,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1109,(R (R Z5548 u56 56) u120 120),Z1109,Z1109⟩,⟨(R Z2078 u102 102),Z6124,(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨(R u121 Z2964 121),Z6898,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u71 Z367 71),(R (R (R Z4712 u56 56) u117 117) u120 120),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u27 Z1358 27),(R (R Z5676 u107 107) u117 117),(R u27 Z1358 27),(R u27 Z1358 27)⟩,⟨(R u76 Z2288 76),(R Z6344 u80 80),(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3230,Z7166,Z3230,Z3230⟩⟩,⟨⟨(R Z649 u109 109),(R (R Z5199 u90 90) u107 107),(R Z649 u109 109),(R Z649 u109 109)⟩,⟨(R Z1656 u80 80),(R (R (R Z5804 u56 56) u107 107) u120 120),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u57 Z2509 57),Z6526,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3528,(R Z7491 u28 28),Z3528,Z3528⟩⟩,⟨⟨(R u20 Z866 20),(R Z5346 u90 90),(R u20 Z866 20),(R u20 Z866 20)⟩,⟨(R u99 Z1851 99),Z5910,(R u99 Z1851 99),(R u99 Z1851 99)⟩,⟨(R (R Z2715 u84 84) u120 120),(R Z6769 u28 28),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,⟨Z3776,Z7661,Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4392 u109 109),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1135 7),(R Z5577 u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2141,Z6180,Z2141,Z2141⟩,⟨(R u57 Z3032 57),(R Z6940 u80 80),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4943 u90 90) u107 107),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1469 u30 30),(R (R Z5704 u117 117) u127 127),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2348,Z6386,Z2348,Z2348⟩,⟨Z3326,(R Z7301 u80 80),Z3326,Z3326⟩⟩,⟨⟨Z696,(R Z5243 u117 117),Z696,Z696⟩,⟨(R u65 Z1703 65),(R Z5821 u109 109),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2576,Z6580,Z2576,Z2576⟩,⟨Z3589,(R Z7527 u28 28),Z3589,Z3589⟩⟩,⟨⟨(R u27 (R u20 Z919 20) 27),(R (R Z5378 u90 90) u117 117),(R u27 (R u20 Z919 20) 27),(R u27 (R u20 Z919 20) 27)⟩,⟨(R u38 Z1873 38),Z5984,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨Z2772,(R Z6808 u28 28),Z2772,Z2772⟩,⟨Z3830,Z7727,Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3878,(R Z7765 u28 28),(R u65 Z22 65)⟩,⟨Z1023,(R Z5401 u90 90),Z1023,Z1023⟩,⟨(R u38 Z1945 38),Z6036,(R u38 Z1945 38),(R u38 Z1945 38)⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),Z6854,(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4592 u107 107) u109 109),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1182,(R (R (R Z5622 u56 56) u107 107) u120 120),Z1182,Z1182⟩,⟨Z2188,Z6252,Z2188,Z2188⟩,⟨Z3123,Z7048,Z3123,Z3123⟩⟩,⟨⟨(R u76 Z574 76),Z5014,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1553,(R (R Z5771 u56 56) u120 120),Z1553,Z1553⟩,⟨Z2413,Z6434,Z2413,Z2413⟩,⟨Z3388,Z7388,Z3388,Z3388⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z5284 u107 107) u127 127),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1763 u102 102),(R Z5846 u127 127),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2635,Z6674,Z2635,Z2635⟩,⟨Z3691,Z7584,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4119 u127 127),Z7813,(R u1 Z42 1)⟩,⟨Z1082,(R Z5513 u109 109),Z1082,Z1082⟩,⟨(R u71 Z2018 71),Z6084,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2951 121),Z6885,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4664 u56 56) u120 120),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u57 Z1245 57),(R (R Z5650 u56 56) u120 120),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2259,(R (R Z6312 u28 28) u80 80),Z2259,Z2259⟩,⟨(R u126 Z3201 126),Z7113,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z606,Z5042,Z606,Z606⟩,⟨(R (R Z1604 u91 91) u127 127),(R (R Z5791 u107 107) u109 109),(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨(R Z2477 u64 64),Z6488,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3469,(R Z7439 u80 80),Z3469,Z3469⟩⟩,⟨⟨(R u1 Z830 1),(R (R Z5304 u56 56) u120 120),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1834,(R (R (R Z5867 u56 56) u120 120) u127 127),Z1834,Z1834⟩,⟨(R u20 Z2670 20),Z6712,(R u20 Z2670 20),(R u20 Z2670 20)⟩,⟨Z3735,Z7624,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4275 u90 90),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1115,(R Z5552 u107 107),Z1115,Z1115⟩,⟨(R (R Z2082 u102 102) u120 120),(R Z6132 u28 28),(R (R Z2082 u102 102) u120 120),(R (R Z2082 u102 102) u120 120)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6918,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u1 Z389 1),(R (R (R Z4727 u56 56) u120 120) u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R u27 Z1362 27) u28 28),(R Z5680 u109 109),(R (R u27 Z1362 27) u28 28),(R (R u27 Z1362 27) u28 28)⟩,⟨Z2300,Z6356,Z2300,Z2300⟩,⟨(R Z3234 u64 64),Z7222,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z653,(R (R Z5204 u90 90) u117 117),Z653,Z653⟩,⟨(R u1 Z1666 1),(R (R (R Z5808 u56 56) u107 107) u120 120),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u57 Z2518 57),(R Z6536 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3550,Z7499,Z3550,Z3550⟩⟩,⟨⟨(R u20 Z877 20),(R (R Z5351 u90 90) u127 127),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1855,Z5950,Z1855,Z1855⟩,⟨Z2722,(R Z6779 u80 80),Z2722,Z2722⟩,⟨Z3783,(R Z7695 u28 28),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4411 u56 56) u120 120),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1143 7),(R (R Z5583 u117 117) u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2151,Z6192,Z2151,Z2151⟩,⟨Z3071,Z6965,Z3071,Z3071⟩⟩,⟨⟨Z459,(R (R (R Z4949 u56 56) u90 90) u120 120),Z459,Z459⟩,⟨Z1476,(R Z5754 u107 107),Z1476,Z1476⟩,⟨(R u62 Z2358 62),Z6394,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3339,Z7309,Z3339,Z3339⟩⟩,⟨⟨(R Z702 u80 80),(R Z5250 u109 109),(R Z702 u80 80),(R Z702 u80 80)⟩,⟨(R u38 Z1724 38),(R (R Z5827 u109 109) u127 127),(R u38 Z1724 38),(R u38 Z1724 38)⟩,⟨Z2585,Z6592,Z2585,Z2585⟩,⟨Z3610,Z7534,Z3610,Z3610⟩⟩,⟨⟨(R (R (R Z964 u67 67) u84 84) u91 91),(R (R (R Z5382 u90 90) u107 107) u109 109),(R (R (R Z964 u67 67) u84 84) u91 91),(R (R (R Z964 u67 67) u84 84) u91 91)⟩,⟨(R u38 Z1879 38),(R Z5991 u28 28),(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R u62 (R u38 Z2789 38) 62),Z6818,(R u62 (R u38 Z2789 38) 62),(R u62 (R u38 Z2789 38) 62)⟩,⟨Z3840,(R Z7737 u28 28),Z3840,Z3840⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3882,Z7787,(R u65 Z30 65)⟩,⟨Z1047,(R Z5406 u90 90),Z1047,Z1047⟩,⟨Z1977,Z6046,Z1977,Z1977⟩,⟨(R u57 Z2939 57),Z6860,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4619 u107 107) u127 127),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1206 u56 56),(R (R Z5628 u109 109) u117 117),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R Z2210 u35 35),Z6272,(R Z2210 u35 35),(R Z2210 u35 35)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7059,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u76 Z581 76),(R Z5022 u107 107),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u27 Z1559 27),(R (R Z5776 u56 56) u120 120),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R (R (R Z2448 u107 107) u109 109) u127 127),Z6444,(R (R (R Z2448 u107 107) u109 109) u127 127),(R (R (R Z2448 u107 107) u109 109) u127 127)⟩,⟨Z3417,(R Z7400 u80 80),Z3417,Z3417⟩⟩,⟨⟨(R Z754 u80 80),(R (R (R Z5289 u56 56) u109 109) u120 120),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨(R u99 Z1797 99),(R (R Z5850 u56 56) u120 120),(R u99 Z1797 99),(R u99 Z1797 99)⟩,⟨Z2646,Z6682,Z2646,Z2646⟩,⟨Z3703,(R Z7591 u28 28),Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4219 u107 107),Z7835,(R u65 Z62 65)⟩,⟨Z1095,(R Z5517 u117 117),Z1095,Z1095⟩,⟨(R u71 Z2023 71),Z6100,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2956 121),Z6889,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4672 u127 127),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R Z1282 u90 90) u91 91),Z5666,(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨Z2280,(R Z6328 u80 80),Z2280,Z2280⟩,⟨(R u126 Z3205 126),(R Z7135 u28 28),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z620,(R (R Z5048 u56 56) u120 120),Z620,Z620⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z5795 u107 107) u109 109) u127 127),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2485,Z6500,Z2485,Z2485⟩,⟨Z3475,(R Z7458 u80 80),Z3475,Z3475⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z5309 u117 117) u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1838,(R (R (R Z5872 u56 56) u120 120) u127 127),Z1838,Z1838⟩,⟨(R u20 Z2681 20),Z6720,(R u20 Z2681 20),(R u20 Z2681 20)⟩,⟨Z3741,Z7628,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4288 u90 90),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1123,(R (R Z5562 u109 109) u117 117),Z1123,Z1123⟩,⟨(R u57 Z2095 57),Z6154,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3018,(R Z6922 u28 28),Z3018,Z3018⟩⟩,⟨⟨(R u1 Z402 1),Z4930,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R (R u27 Z1366 27) u28 28),(R (R Z5690 u56 56) u120 120),(R (R u27 Z1366 27) u28 28),(R (R u27 Z1366 27) u28 28)⟩,⟨Z2308,(R Z6362 u28 28),Z2308,Z2308⟩,⟨(R (R Z3315 u120 120) u127 127),(R Z7255 u28 28),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨Z663,Z5222,Z663,Z663⟩,⟨(R u1 Z1678 1),(R (R (R Z5813 u107 107) u117 117) u127 127),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u121 Z2541 121),(R Z6554 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3568,Z7514,Z3568,Z3568⟩⟩,⟨⟨Z897,(R Z5357 u90 90),Z897,Z897⟩,⟨Z1859,Z5960,Z1859,Z1859⟩,⟨Z2731,Z6793,Z2731,Z2731⟩,⟨Z3789,Z7703,Z3789,Z3789⟩⟩⟩,⟨⟨⟨Z268,(R (R Z4460 u56 56) u120 120),Z268,Z268⟩,⟨(R u7 Z1149 7),(R Z5589 u107 107),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2162,Z6204,Z2162,Z2162⟩,⟨(R (R Z3097 u28 28) u64 64),Z6976,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R u76 Z470 76),Z4973,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1490,(R (R (R Z5758 u56 56) u107 107) u120 120),Z1490,Z1490⟩,⟨(R u62 (R u38 Z2365 38) 62),Z6406,(R u62 (R u38 Z2365 38) 62),(R u62 (R u38 Z2365 38) 62)⟩,⟨Z3353,(R Z7333 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R u7 Z707 7),(R Z5268 u107 107),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1736,(R (R (R (R Z5832 u56 56) u109 109) u117 117) u120 120),Z1736,Z1736⟩,⟨Z2598,Z6610,Z2598,Z2598⟩,⟨Z3616,Z7541,Z3616,Z3616⟩⟩,⟨⟨(R (R Z969 u67 67) u91 91),(R (R (R (R Z5387 u56 56) u90 90) u107 107) u120 120),(R (R Z969 u67 67) u91 91),(R (R Z969 u67 67) u91 91)⟩,⟨(R (R Z1919 u102 102) u109 109),Z6000,(R (R Z1919 u102 102) u109 109),(R (R Z1919 u102 102) u109 109)⟩,⟨(R (R (R Z2821 u102 102) u117 117) u120 120),Z6830,(R (R (R Z2821 u102 102) u117 117) u120 120),(R (R (R Z2821 u102 102) u117 117) u120 120)⟩,⟨Z3860,(R Z7743 u28 28),Z3860,Z3860⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37216 ok37216)
