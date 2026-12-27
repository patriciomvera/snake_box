import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s31761 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 10470088732) (lf 286739) (lf 286739)) (node (lf 1400875) (lf 123152416636980) (lf 1400875) (lf 1400875)) (node (lf 121509793800333) (lf 1130507971080994852) (lf 121509793800333) (lf 121509793800333)) (node (lf 1657385143260479568) (lf 8191147084731138834454) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 1695883) (lf 123158725189728) (lf 1695883) (lf 1695883)) (node (lf 16040583343) (lf 126457259835494) (lf 16040583343) (lf 16040583343)) (node (lf 52232641470487) (lf 134704134553680) (lf 52232641470487) (lf 52232641470487)) (node (lf 1007707) (lf 6272640672762163413028) (lf 1007707) (lf 1007707))) (node (node (lf 85232590957989897410068490) (lf 774704903452196892) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 11732417495893935505438) (lf 126458467762266) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 1585320401054597152) (lf 6493929530858903093260) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3522861) (lf 8191327243009885143088) (lf 3522861) (lf 3522861))) (node (node (lf 6509830173) (lf 8043699245025388494892) (lf 6509830173) (lf 6509830173)) (node (lf 1026932878448541828) (lf 1130511268542185492) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 135805324288167) (lf 8560027921910960783380) (lf 135805324288167) (lf 135805324288167)) (lf 3490145))) (node (node (node (lf 1335443) (lf 102258474123275) (lf 1335443) (lf 1335443)) (node (lf 26941055131661) (lf 918836584202731578) (lf 26941055131661) (lf 26941055131661)) (node (lf 7449731143) (lf 1103486373450989606) (lf 7449731143) (lf 7449731143)) (node (lf 111830139851395718072385586) (lf 7969930271034297679894) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1812127763) (lf 5772050443) (lf 1812127763) (lf 1812127763)) (node (lf 1466419) (lf 1008918473831350348) (lf 1466419) (lf 1466419)) (node (lf 136904298930377) (lf 1103512763341062206) (lf 136904298930377) (lf 136904298930377)) (node (lf 2007229) (lf 8781442902787499622436) (lf 2007229) (lf 2007229))) (node (node (lf 15944730714125) (lf 105563585773596) (lf 15944730714125) (lf 15944730714125)) (node (lf 106115691389105) (lf 15301689444) (lf 106115691389105) (lf 106115691389105)) (node (lf 9445746397715736690848) (lf 828752500785184780) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 3350935) (lf 972891881070067792) (lf 3350935) (lf 3350935))) (node (node (lf 1335331) (lf 9150566939844758159404) (lf 1335331) (lf 1335331)) (node (lf 128106595147973) (lf 138001058545686) (lf 128106595147973) (lf 128106595147973)) (node (lf 8121032805) (lf 8191147083631627206676) (lf 8121032805) (lf 8121032805)) (lf 3211631))) (node (node (node (lf 352267) (lf 125353654517812) (lf 352267) (lf 352267)) (node (lf 97318390243469) (lf 126456320278586) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912858317001) (lf 138001058709546) (lf 114912858317001) (lf 114912858317001)) (node (lf 958565) (lf 7674611231267590848538) (lf 958565) (lf 958565))) (node (node (lf 46732801187861) (lf 125353386082390) (lf 46732801187861) (lf 46732801187861)) (node (lf 7986470935) (lf 119853881704532) (lf 7986470935) (lf 7986470935)) (node (lf 9224371956933029675162) (lf 1130525566220091472) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3482023) (lf 8560081975002093977638) (lf 3482023) (lf 3482023))) (node (node (lf 121506840682637) (lf 10469687324) (lf 121506840682637) (lf 121506840682637)) (node (lf 9445602264933327044768) (lf 1130491476795719692) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 59930162274341) (lf 6124994653782087483412) (lf 59930162274341) (lf 59930162274341)) (node (lf 3260747) (lf 8191327260602071187536) (lf 3260747) (lf 3260747))) (node (node (lf 1351717) (lf 1035930175722176564) (lf 1351717) (lf 1351717)) (node (lf 58829979623499) (lf 1130507970409906202) (lf 58829979623499) (lf 58829979623499)) (node (lf 109412288176133265261609002) (lf 8191327227616722354196) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 3424633))) (node (node (node (lf 112711552966797) (lf 12483354682) (lf 112711552966797) (lf 112711552966797)) (node (lf 7449485359) (lf 13691846732) (lf 7449485359) (lf 7449485359)) (node (lf 5704933443) (lf 1130511270421233712) (lf 5704933443) (lf 5704933443)) (node (lf 1693419988264583256) (lf 7969741125347505913888) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 188437) (lf 1117015861950873696) (lf 188437) (lf 188437)) (node (lf 105015911276699) (lf 1026943867054456918) (lf 105015911276699) (lf 105015911276699)) (node (lf 12913153249393756454942) (lf 6272559594774731063308) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3522841) (lf 8560289140584953397286) (lf 3522841) (lf 3522841))) (node (node (lf 4228112407) (lf 11543150636) (lf 4228112407) (lf 4228112407)) (node (lf 1613893) (lf 1103464382010146836) (lf 1613893) (lf 1613893)) (node (lf 1892455) (lf 6051252713483388846100) (lf 1892455) (lf 1892455)) (lf 3408215)) (node (node (lf 843815) (lf 125351037141044) (lf 843815) (lf 843815)) (node (lf 44535388921869) (lf 138001058627616) (lf 44535388921869) (lf 44535388921869)) (node (lf 15906480301) (lf 7969732112650693017622) (lf 15906480301) (lf 15906480301)) (lf 85765396856843)))) (node (node (node (node (lf 1106053) (lf 864785690750451723) (lf 1106053) (lf 1106053)) (node (lf 90068884532267570048622602) (lf 125351439925300) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 8707854109071898132620) (lf 1130517866685792292) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 958563) (lf 891813891356016662) (lf 958563) (lf 958563))) (node (node (lf 1433759) (lf 136352864723064) (lf 1433759) (lf 1433759)) (node (lf 401455) (lf 112155958083660) (lf 401455) (lf 401455)) (node (lf 103367511432038939215151126) (lf 118759604838488) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1007725) (lf 7305658340891777351716) (lf 1007725) (lf 1007725))) (node (node (lf 120407060603027) (lf 85767544537116) (lf 120407060603027) (lf 120407060603027)) (node (lf 105565935583406) (lf 8486529217773582450784) (lf 105565935583406) (lf 105565935583406)) (node (lf 123710025113761) (lf 7674521151578461880332) (lf 123710025113761) (lf 123710025113761)) (node (lf 3473717) (lf 891817192172601406) (lf 3473717) (lf 3473717))) (node (node (lf 106113677910173) (lf 9150503889449974857772) (lf 106113677910173) (lf 106113677910173)) (node (lf 1468220762757849154) (lf 1130525562193559572) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 9076870068535266394310) (lf 7231871355800711905300) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3424613))) (node (node (node (lf 10000375941) (lf 13422878772) (lf 10000375941) (lf 10000375941)) (node (lf 11068532859376786292772) (lf 102261695610938) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 14966989007) (lf 1130512369261789222) (lf 14966989007) (lf 14966989007)) (node (lf 2007219) (lf 8560262110191096102934) (lf 2007219) (lf 2007219))) (node (node (lf 12013707411) (lf 123154362794068) (lf 12013707411) (lf 12013707411)) (node (lf 417811) (lf 1035940071595622476) (lf 417811) (lf 417811)) (node (lf 16644776136) (lf 1130534361507938372) (lf 16644776136) (lf 16644776136)) (node (lf 9445858999802391134396) (lf 1044936279626416164) (lf 9445858999802391134396) (lf 9445858999802391134396))) (node (node (lf 1279039888305635340) (lf 13423050780) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 141300197744801) (lf 16643981418) (lf 141300197744801) (lf 141300197744801)) (node (lf 7181475939) (lf 8560036924712169029644) (lf 7181475939) (lf 7181475939)) (node (lf 3522881) (lf 1071975470918910040) (lf 3522881) (lf 3522881))) (node (node (lf 3422904355) (lf 123156845821996) (lf 3422904355) (lf 3422904355)) (node (lf 119311039013061) (lf 1130517865746268182) (lf 119311039013061) (lf 119311039013061)) (node (lf 136904835915977) (lf 936849887495585812) (lf 136904835915977) (lf 136904835915977)) (lf 3375473))) (node (node (node (lf 1400971) (lf 425995) (lf 1400971) (lf 1400971)) (node (lf 103915460010125) (lf 112163071557696) (lf 103915460010125) (lf 103915460010125)) (node (lf 114912724066449) (lf 1130514568553513002) (lf 114912724066449) (lf 114912724066449)) (node (lf 2007269) (lf 999900282681540634) (lf 2007269) (lf 2007269))) (node (node (lf 10000416900) (lf 136348502523990) (lf 10000416900) (lf 10000416900)) (node (lf 1573049) (lf 15033172052) (lf 1573049) (lf 1573049)) (node (lf 15101305051) (lf 1130525566756962392) (lf 15101305051) (lf 15101305051)) (node (lf 3244301) (lf 909828290939273254) (lf 3244301) (lf 3244301))) (node (node (lf 8117414157133615939732) (lf 125354795368476) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 5033730115) (lf 1130496974353940492) (lf 5033730115) (lf 5033730115)) (node (lf 107598678076773038304034852) (lf 7010438369321756573716) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3490125) (lf 8781695132953935151192) (lf 3490125) (lf 3490125))) (node (node (lf 6778429477) (lf 125357748158516) (lf 6778429477) (lf 6778429477)) (node (lf 99740291179273090748661770) (lf 1130522264061280282) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 893035) (lf 828747003898052630) (lf 893035) (lf 893035)) (lf 3187075))) (node (node (node (lf 7527046286980976582794) (lf 105562176651328) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 4228243495) (lf 13422641236) (lf 4228243495) (lf 4228243495)) (node (lf 119860928987282) (lf 1103496269726875696) (lf 119860928987282) (lf 119860928987282)) (node (lf 136905775456473) (lf 8560081971703559094304) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 5972959253) (lf 1035953267681312868) (lf 5972959253) (lf 5972959253)) (node (lf 9224227824150620029082) (lf 1035953265466703958) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 123160269373598) (lf 7231790286609372577804) (lf 123160269373598) (lf 123160269373598)) (node (lf 3277083) (lf 7674638261661448142890) (lf 3277083) (lf 3277083))) (node (node (lf 10805829783) (lf 8043618180232095678508) (lf 10805829783) (lf 10805829783)) (node (lf 1459221259950268482) (lf 1103469879568367636) (lf 1459221259950268482) (lf 1459221259950268482)) (node (lf 57731273252903) (lf 7010483405318030360596) (lf 57731273252903) (lf 57731273252903)) (lf 3391835)) (node (node (lf 126455045701766) (lf 688180) (lf 126455045701766) (lf 126455045701766)) (node (lf 12249124497688531386380) (lf 1130514567882424352) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 13503516619794991923246) (lf 7231871356900223533078) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 109961632866332)))) (node (node (node (node (lf 1597573) (lf 94567328809004) (lf 1597573) (lf 1597573)) (node (lf 102816082649251) (lf 136347495776308) (lf 102816082649251) (lf 102816082649251)) (node (lf 5436465227) (lf 1103512761596231716) (lf 5436465227) (lf 5436465227)) (node (lf 974931) (lf 999900282413105174) (lf 974931) (lf 974931))) (node (node (lf 10805715085) (lf 112159514853452) (lf 10805715085) (lf 10805715085)) (node (lf 532529) (lf 112157300260940) (lf 532529) (lf 532529)) (node (lf 5973401685) (lf 134706147819630) (lf 5973401685) (lf 5973401685)) (node (lf 2056413) (lf 828755800930730020) (lf 2056413) (lf 2056413))) (node (node (lf 6862900449933387776138) (lf 1035913683047710748) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 105015844126878) (lf 1035951066711900256) (lf 105015844126878) (lf 105015844126878)) (node (lf 141302345441489) (lf 7453178237092054122508) (lf 141302345441489) (lf 141302345441489)) (node (lf 3408183) (lf 1044939579503476798) (lf 3408183) (lf 3408183))) (node (node (lf 123705863938193) (lf 1026915279752036396) (lf 123705863938193) (lf 123705863938193)) (node (lf 127007486189767) (lf 1103472078725873686) (lf 127007486189767) (lf 127007486189767)) (node (lf 9076870068535266164902) (lf 8191102047635353419796) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3359079))) (node (node (node (lf 13221666949) (lf 9328820276) (lf 13221666949) (lf 13221666949)) (node (lf 97318390292645) (lf 12482953274) (lf 97318390292645) (lf 97318390292645)) (node (lf 16040714443) (lf 1103500667102363686) (lf 16040714443) (lf 16040714443)) (node (lf 2023603) (lf 6125039693076896153626) (lf 2023603) (lf 2023603))) (node (node (lf 14161207443) (lf 136348502523988) (lf 14161207443) (lf 14161207443)) (node (lf 1387172460461703204) (lf 136353133035596) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 50033349713947) (lf 1130525565549002822) (lf 50033349713947) (lf 50033349713947)) (node (lf 141303889002688) (lf 8560226089090658467876) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 88521223397517) (lf 1026906483659014172) (lf 88521223397517) (lf 88521223397517)) (node (lf 106115288670369) (lf 138000118751274) (lf 106115288670369) (lf 106115288670369)) (node (lf 15504023779) (lf 8191120057635816423436) (lf 15504023779) (lf 15504023779)) (node (lf 3227973) (lf 7969930296323065118788) (lf 3227973) (lf 3227973))) (node (node (lf 12013838499) (lf 1035922479409578028) (lf 12013838499) (lf 12013838499)) (node (lf 972891882211819716) (lf 1130534358420930582) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 136355080093896) (lf 7969849205141493235732) (lf 136355080093896) (lf 136355080093896)) (lf 3482023))) (node (node (node (lf 1206988891270258698) (lf 102260219002891) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 8707655931444491223180) (lf 123158187999296) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8265082710607389065360) (lf 1130531061228175402) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 7986798679) (lf 6125057710773940551712) (lf 7986798679) (lf 7986798679))) (node (node (lf 253975) (lf 1008926172627337306) (lf 253975) (lf 253975)) (node (lf 1531963) (lf 15435874388) (lf 1531963) (lf 1531963)) (node (lf 15101304989) (lf 1130534363252768862) (lf 15101304989) (lf 15101304989)) (node (lf 3162383) (lf 1044936279760633894) (lf 3162383) (lf 3162383))) (node (node (lf 1302559) (lf 109962705928236) (lf 1302559) (lf 1302559)) (node (lf 13624713411) (lf 1130507969470382092) (lf 13624713411) (lf 13624713411)) (node (lf 130307766132901) (lf 8191029990041315360788) (lf 130307766132901) (lf 130307766132901)) (lf 3342673)) (node (node (lf 94569074278532) (lf 112155958018100) (lf 94569074278532) (lf 94569074278532)) (node (lf 120410282221763) (lf 1103472079396962336) (lf 120410282221763) (lf 120410282221763)) (node (lf 893029) (lf 6493974572352735019030) (lf 893029) (lf 893029)) (lf 3416479))) (node (node (node (lf 1216014783430770698) (lf 1035933476472012864) (lf 1216014783430770698) (lf 1216014783430770698)) (node (lf 11879702695) (lf 136352864600150) (lf 11879702695) (lf 11879702695)) (node (lf 102762974708232082422267924) (lf 1103509463866605616) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 136904835801273) (lf 936849888300892192) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1269787) (lf 15435874315) (lf 1269787) (lf 1269787)) (node (lf 12685107373) (lf 136347495776342) (lf 12685107373) (lf 12685107373)) (node (lf 1843297) (lf 7969660049559096819724) (lf 1843297) (lf 1843297)) (node (lf 3178785) (lf 891813893100847152) (lf 3178785) (lf 3178785))) (node (node (lf 12819095707) (lf 8265006130714777223212) (lf 12819095707) (lf 12819095707)) (node (lf 125907840344261) (lf 1130494775867523092) (lf 125907840344261) (lf 125907840344261)) (node (lf 61029808136231) (lf 6125057704176870785044) (lf 61029808136231) (lf 61029808136231)) (lf 3539291)) (node (node (lf 319525) (lf 126450683002932) (lf 319525) (lf 319525)) (node (lf 130306155323595) (lf 1130534359092019232) (lf 130306155323595) (lf 130306155323595)) (node (lf 16040706222) (lf 8191102048734865047574) (lf 16040706222) (lf 16040706222)) (lf 85767544340491)))) (node (node (node (node (lf 1597575) (lf 94565113888779) (lf 1597575) (lf 1597575)) (node (lf 837764100167843978) (lf 8043645209526441345082) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 5302214727) (lf 1103478676869480486) (lf 5302214727) (lf 5302214727)) (node (lf 1007667) (lf 7453367393773962166294) (lf 1007667) (lf 1007667))) (node (node (lf 14027071633) (lf 112159515033676) (lf 14027071633) (lf 14027071633)) (node (lf 105564995961004) (lf 13690912844) (lf 105564995961004) (lf 105564995961004)) (node (lf 66526963769429) (lf 1130514569895690302) (lf 66526963769429) (lf 66526963769429)) (node (lf 2105565) (lf 7010555471708161441828) (lf 2105565) (lf 2105565))) (node (node (lf 8043618172539877081226) (lf 900822190524940316) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 175926223028256) (lf 1035953265735155812) (lf 175926223028256) (lf 175926223028256)) (node (lf 9445746397716005191888) (lf 6125039685380314759180) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3473723) (lf 972886383511928902) (lf 3473723) (lf 3473723))) (node (node (lf 1008894837821505680) (lf 1035922479141011500) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 1035941177416278150) (lf 1130496975025029142) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 7047274597) (lf 7969759133148945661972) (lf 7047274597) (lf 7047274597)) (lf 3359083))) (node (node (node (lf 1630343) (lf 119852807651339) (lf 1630343) (lf 1630343)) (node (lf 130303739125925) (lf 119859250413626) (lf 130303739125925) (lf 130303739125925)) (node (lf 8781650092566125297862) (lf 1103509463195516966) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1859763) (lf 6493992588950267789338) (lf 1859763) (lf 1859763))) (node (node (lf 1220629) (lf 119852807929867) (lf 1220629) (lf 1220629)) (node (lf 4228276263) (lf 7114244180) (lf 4228276263) (lf 4228276263)) (node (lf 122610245066907) (lf 1130534361642156102) (lf 122610245066907) (lf 122610245066907)) (node (lf 3227907) (lf 828759099599880230) (lf 3227907) (lf 3227907))) (node (node (lf 88521223348365) (lf 10469670940) (lf 88521223348365) (lf 88521223348365)) (node (lf 7121298999747529801888) (lf 1103463281961631756) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 1035953273856082082) (lf 8191264172823892541452) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3342663) (lf 8781560015069509140550) (lf 3342663) (lf 3342663))) (node (node (lf 15235080355) (lf 136350985551916) (lf 15235080355) (lf 15235080355)) (node (lf 1044953874766045380) (lf 765696606900404250) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 61030076801099) (lf 8191246162823429537812) (lf 61030076801099) (lf 61030076801099)) (lf 3506547))) (node (node (node (lf 112710479126669) (lf 981886982677020730) (lf 112710479126669) (lf 112710479126669)) (node (lf 1433647) (lf 136352327729216) (lf 1433647) (lf 1433647)) (node (lf 1008921229187940496) (lf 138001058758704) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 16645021926) (lf 8560027928508030550048) (lf 16645021926) (lf 16645021926))) (node (node (lf 10134634630) (lf 14630871130) (lf 10134634630) (lf 10134634630)) (node (lf 32439015923739) (lf 1008926169741606998) (lf 32439015923739) (lf 32439015923739)) (node (lf 53332690034775) (lf 5682263784414951669772) (lf 53332690034775) (lf 53332690034775)) (node (lf 3293455) (lf 7969930279830390702118) (lf 3293455) (lf 3293455))) (node (node (lf 6375612447) (lf 1008900880973856812) (lf 6375612447) (lf 6375612447)) (node (lf 14161600707) (lf 1130517865075179532) (lf 14161600707) (lf 14161600707)) (node (lf 9003074085041039229092) (lf 6125012668180596998164) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3473749)) (node (node (lf 1026915284114751620) (lf 13690830900) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 981896882577490058) (lf 1130496975696117792) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 7315693613) (lf 6125057705276382412822) (lf 7315693613) (lf 7315693613)) (lf 3539325))) (node (node (node (lf 1433745) (lf 13422878804) (lf 1433745) (lf 1433745)) (node (lf 12819226795) (lf 1035951073020133472) (lf 12819226795) (lf 12819226795)) (node (lf 52232775721031) (lf 138001461477438) (lf 52232775721031) (lf 52232775721031)) (node (lf 9187586568371679461560) (lf 8560226086891635212320) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 50031738740763) (lf 16644104312) (lf 50031738740763) (lf 50031738740763)) (node (lf 12684992669) (lf 1008926170412744794) (lf 12684992669) (lf 12684992669)) (node (lf 53332287299617) (lf 5682272791614206427148) (lf 53332287299617) (lf 53332287299617)) (node (lf 3244331) (lf 1044936280431722544) (lf 3244331) (lf 3244331))) (node (node (lf 14966841503) (lf 1035937877001551916) (lf 14966841503) (lf 14966841503)) (node (lf 1026932878649893058) (lf 134702523645972) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 135805726957799) (lf 7010501419716539875348) (lf 135805726957799) (lf 135805726957799)) (lf 3342687)) (node (node (lf 7046832165) (lf 119853881704500) (lf 7046832165) (lf 7046832165)) (node (lf 130306155323589) (lf 1103478676735262756) (lf 130306155323589) (lf 130306155323589)) (node (lf 7449944145) (lf 7969759134248457289750) (lf 7449944145) (lf 7449944145)) (lf 1008892084880637963))))) (node (node (node (node (node (lf 548883) (lf 10469212171) (lf 548883) (lf 548883)) (node (lf 58827831877675) (lf 1117015860944044084) (lf 58827831877675) (lf 58827831877675)) (node (lf 8707854109071898132676) (lf 1130512369127571492) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1657385143260479536) (lf 8560081966206000955414) (lf 1657385143260479536) (lf 1657385143260479536))) (node (node (lf 1302663) (lf 125357748445284) (lf 1302663) (lf 1302663)) (node (lf 8781505959783715651750) (lf 15436677222) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 65427317907527) (lf 114361558327376) (lf 65427317907527) (lf 65427317907527)) (node (lf 1007675) (lf 6494001601647080685604) (lf 1007675) (lf 1007675))) (node (node (lf 87421711769747) (lf 8043555121041219354652) (lf 87421711769747) (lf 87421711769747)) (node (lf 106115691405487) (lf 1117012562409242714) (lf 106115691405487) (lf 106115691405487)) (node (lf 123710025212113) (lf 828744804203675660) (lf 123710025212113) (lf 123710025212113)) (node (lf 3375413) (lf 8560262124484747264048) (lf 3375413) (lf 3375413))) (node (node (lf 53330676293661) (lf 8265060173910305767468) (lf 53330676293661) (lf 53330676293661)) (node (lf 1026932878649892996) (lf 1130512368053829652) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 128108608413863) (lf 6494001592850987663380) (lf 128108608413863) (lf 128108608413863)) (lf 3514795))) (node (node (node (lf 1597587) (lf 102263909990452) (lf 1597587) (lf 1597587)) (node (lf 24741897609229) (lf 918836585679126586) (lf 24741897609229) (lf 24741897609229)) (node (lf 7449862223) (lf 1130507971215212582) (lf 7449862223) (lf 7449862223)) (node (lf 2023669) (lf 8191291199919214952470) (lf 2023669) (lf 2023669))) (node (node (lf 5570256915) (lf 9328836692) (lf 5570256915) (lf 5570256915)) (node (lf 434227) (lf 123158993305676) (lf 434227) (lf 434227)) (node (lf 136354476007624) (lf 1130534361105285182) (lf 136354476007624) (lf 136354476007624)) (node (lf 1941725) (lf 855785095276511268) (lf 1941725) (lf 1941725))) (node (node (lf 18143888187405) (lf 918844285615964188) (lf 18143888187405) (lf 18143888187405)) (node (lf 106115691389089) (lf 136354743648356) (lf 106115691389089) (lf 106115691389089)) (node (lf 9445746396616225063072) (lf 7969732107153134878732) (lf 9445746396616225063072) (lf 9445746396616225063072)) (node (lf 3375425) (lf 999913478834339920) (lf 3375425) (lf 3375425))) (node (node (lf 2617548835) (lf 119858310889516) (lf 2617548835) (lf 2617548835)) (node (lf 119311039013063) (lf 1130507970141470742) (lf 119311039013063) (lf 119311039013063)) (node (lf 991337) (lf 8560081965106489327636) (lf 991337) (lf 991337)) (lf 3285391))) (node (node (node (lf 614411) (lf 126452897726516) (lf 614411) (lf 614411)) (node (lf 130304007577765) (lf 12483117114) (lf 130304007577765) (lf 130304007577765)) (node (lf 123709085573325) (lf 1130507971483648042) (lf 123709085573325) (lf 123709085573325)) (node (lf 958549) (lf 7674638252865355120666) (lf 958549) (lf 958549))) (node (node (lf 85771907383428) (lf 126452897726550) (lf 85771907383428) (lf 85771907383428)) (node (lf 1396180759832051750) (lf 14630469716) (lf 1396180759832051750) (lf 1396180759832051750)) (node (lf 9224371956933029609626) (lf 1103509466014089296) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3514795) (lf 855785095410728998) (lf 3514795) (lf 3514795))) (node (node (lf 121506572181645) (lf 981870487788011548) (lf 121506572181645) (lf 121506572181645)) (node (lf 9445602263833815416992) (lf 1130493675819008012) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 107598678076773038304280644) (lf 6272568606372032331796) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3293515) (lf 8560262142076933308496) (lf 3293515) (lf 3293515))) (node (node (lf 6778298403) (lf 12482723892) (lf 6778298403) (lf 6778298403)) (node (lf 58829979639883) (lf 1130512368456482842) (lf 58829979639883) (lf 58829979639883)) (node (lf 109412288176133265261412394) (lf 8560262109091584475156) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 3449251))) (node (node (node (lf 6346382602072256233604) (lf 12482723851) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 3154468903) (lf 13422477396) (lf 3154468903) (lf 3154468903)) (node (lf 6107619411) (lf 1103490772168654896) (lf 6107619411) (lf 6107619411)) (node (lf 1693419988130267224) (lf 8191102054232423186464) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 270359) (lf 15033491552) (lf 270359) (lf 270359)) (node (lf 105015911211163) (lf 123152416637014) (lf 105015911211163) (lf 105015911211163)) (node (lf 12913148743045081579550) (lf 6493920523659648335884) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3162395) (lf 8781650069469870669862) (lf 3162395) (lf 3162395))) (node (node (lf 6375596055) (lf 7084387488397454164012) (lf 6375596055) (lf 6375596055)) (node (lf 55531042021443) (lf 675621316220600340) (lf 55531042021443) (lf 55531042021443)) (node (lf 61029942616163) (lf 6125039689778361270292) (lf 61029942616163) (lf 61029942616163)) (lf 3424599)) (node (node (lf 127005338427555) (lf 126450682986548) (lf 127005338427555) (lf 127005338427555)) (node (lf 42336231399437) (lf 1130507970812559392) (lf 42336231399437) (lf 42336231399437)) (node (lf 130307430383788) (lf 8560027923010472411158) (lf 130307430383788) (lf 130307430383788)) (lf 85771235524636)))) (node (node (node (node (lf 1138821) (lf 109962706608172) (lf 1138821) (lf 1138821)) (node (lf 90068884532267569981440010) (lf 1117018059967332404) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 8707854107422429315212) (lf 1103500666968145956) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 958547) (lf 909828289865531414) (lf 958547) (lf 958547))) (node (node (lf 1695903) (lf 1638535) (lf 1695903) (lf 1695903)) (node (lf 4362477613) (lf 1008918473160163404) (lf 4362477613) (lf 4362477613)) (node (lf 1777753) (lf 138003608961118) (lf 1777753) (lf 1777753)) (node (lf 208915397509228) (lf 7674593222366639472676) (lf 208915397509228) (lf 208915397509228))) (node (node (lf 120409073885339) (lf 85767678754844) (lf 120409073885339) (lf 120409073885339)) (node (lf 105565935583390) (lf 1026943867457142880) (lf 105565935583390) (lf 105565935583390)) (node (lf 141302345490593) (lf 6051225687487578062860) (lf 141302345490593) (lf 141302345490593)) (node (lf 3506485) (lf 909831590682116158) (lf 3506485) (lf 3506485))) (node (node (lf 123705863954589) (lf 112161729380396) (lf 123705863954589) (lf 123705863954589)) (node (lf 1468229558850871362) (lf 1130534358286712852) (lf 1468229558850871362) (lf 1468229558850871362)) (node (lf 9076870068535266394278) (lf 7453232284685629177876) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3457381))) (node (node (node (lf 11074117765) (lf 112159514787892) (lf 11074117765) (lf 11074117765)) (node (lf 11068532859376786292748) (lf 12482936890) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 16040730831) (lf 1130514568285077542) (lf 16040730831) (lf 16040730831)) (node (lf 2056439) (lf 8781623039076013375510) (lf 2056439) (lf 2056439))) (node (node (lf 14161191059) (lf 123154631229524) (lf 14161191059) (lf 14161191059)) (node (lf 12550824099) (lf 126457528238156) (lf 12550824099) (lf 12550824099)) (node (lf 1794139) (lf 1130514570432561222) (lf 1794139) (lf 1794139)) (node (lf 17249018081) (lf 1071957877390688292) (lf 17249018081) (lf 17249018081))) (node (node (lf 1279038238836817932) (lf 918820091528314908) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 106115557171377) (lf 137999045009434) (lf 106115557171377) (lf 106115557171377)) (node (lf 7181492323) (lf 828755799320117260) (lf 7181492323) (lf 7181492323)) (node (lf 3547567) (lf 1044957171689521246) (lf 3547567) (lf 3547567))) (node (node (lf 6644129827) (lf 1026915280154820652) (lf 6644129827) (lf 6644129827)) (node (lf 128107132035269) (lf 1130522263792844822) (lf 128107132035269) (lf 128107132035269)) (node (lf 136904835899593) (lf 972878684514615316) (lf 136904835899593) (lf 136904835899593)) (lf 3408241))) (node (node (node (lf 1663115) (lf 864793392096739386) (lf 1663115) (lf 1663115)) (node (lf 130303739076749) (lf 12885590080) (lf 130303739076749) (lf 130303739076749)) (node (lf 123709085556881) (lf 1130517867088445482) (lf 123709085556881) (lf 123709085556881)) (node (lf 2023543) (lf 7674755346455666966554) (lf 2023543) (lf 2023543))) (node (node (lf 85771907383428) (lf 1106006) (lf 85771907383428) (lf 85771907383428)) (node (lf 16644571321) (lf 1117018059967332436) (lf 16644571321) (lf 16644571321)) (node (lf 14832853197) (lf 1103512765085892696) (lf 14832853197) (lf 14832853197)) (node (lf 3260685) (lf 936849888703545382) (lf 3260685) (lf 3260685))) (node (node (lf 8117414157133615939724) (lf 126454307012636) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 5033746499) (lf 1103478675124649996) (lf 5033746499) (lf 5033746499)) (node (lf 128108474425541) (lf 7305586274501646270484) (lf 128108474425541) (lf 128108474425541)) (node (lf 3178833) (lf 8781695136252470034526) (lf 3178833) (lf 3178833))) (node (node (lf 55528894341157) (lf 126457259802676) (lf 55528894341157) (lf 55528894341157)) (node (lf 99740291233317385855918090) (lf 1130525562596212762) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 7315742821) (lf 8191048005539336503318) (lf 7315742821) (lf 7315742821)) (lf 3219847))) (node (node (node (lf 7527046286980775231620) (lf 105562176667712) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 7449468967) (lf 1638484) (lf 7449468967) (lf 7449468967)) (node (lf 48933972254741) (lf 1130517867491098672) (lf 48933972254741) (lf 48933972254741)) (node (lf 136905775456441) (lf 882806692772347936) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 729109) (lf 15301927012) (lf 729109) (lf 729109)) (node (lf 9224227824150619963546) (lf 125351439925334) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1008928926708908190) (lf 7305577262904345001996) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3440925) (lf 7969786166841337839658) (lf 3440925) (lf 3440925))) (node (node (lf 12819112095) (lf 8412553061706957799468) (lf 12819112095) (lf 12819112095)) (node (lf 112713432342723) (lf 1130491477332590612) (lf 112713432342723) (lf 112713432342723)) (node (lf 61029808365639) (lf 7305631310497920057364) (lf 61029808365639) (lf 61029808365639)) (lf 3440987)) (node (node (lf 126455515504774) (lf 119852807929908) (lf 126455515504774) (lf 126455515504774)) (node (lf 12249124496039062568972) (lf 1130517866417356832) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 16040902862) (lf 7305658333195195957270) (lf 16040902862) (lf 16040902862)) (lf 109961632899100)))) (node (node (node (node (lf 1138823) (lf 94567328825388) (lf 1138823) (lf 1138823)) (node (lf 6862972516324592599178) (lf 868404) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 5436465223) (lf 1130534359360454692) (lf 5436465223) (lf 5436465223)) (node (lf 974899) (lf 1044936278686892054) (lf 974899) (lf 974899))) (node (node (lf 11879456909) (lf 112159246434380) (lf 11879456909) (lf 11879456909)) (node (lf 106114751783085) (lf 13690896460) (lf 106114751783085) (lf 106114751783085)) (node (lf 66526963769431) (lf 138004682702958) (lf 66526963769431) (lf 66526963769431)) (node (lf 2056381) (lf 7010528450110397169700) (lf 2056381) (lf 2056381))) (node (node (lf 8043492070650799079562) (lf 85769020932124) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1581121) (lf 126458870415456) (lf 1581121) (lf 1581121)) (node (lf 123709622460577) (lf 7969687071156861091852) (lf 123709622460577) (lf 123709622460577)) (node (lf 3473719) (lf 1071961177267748926) (lf 3473719) (lf 3473719))) (node (node (lf 123708011454621) (lf 94565114216492) (lf 123708011454621) (lf 123708011454621)) (node (lf 927851487757353094) (lf 1130493676490096662) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 9076870067985174806694) (lf 8560036929110215540756) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3408231))) (node (node (node (lf 13221798021) (lf 9060401204) (lf 13221798021) (lf 13221798021)) (node (lf 97318390292621) (lf 8265123232001670463546) (lf 97318390292621) (lf 97318390292621)) (node (lf 14966972615) (lf 1130522264866586662) (lf 14966972615) (lf 14966972615)) (node (lf 2056419) (lf 7305631313796454940698) (lf 2056419) (lf 2056419))) (node (node (lf 12013756563) (lf 1106004) (lf 12013756563) (lf 12013756563)) (node (lf 1387172460461703188) (lf 123151745466452) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 12765696389844703002698) (lf 1103509465343000646) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3187075) (lf 8191327236412815376420) (lf 3187075) (lf 3187075))) (node (node (lf 121506840682651) (lf 1035913683047972892) (lf 121506840682651) (lf 121506840682651)) (node (lf 141300197695665) (lf 138000521404464) (lf 141300197695665) (lf 141300197695665)) (node (lf 15369789635) (lf 828759097855049740) (lf 15369789635) (lf 15369789635)) (node (lf 3342661) (lf 8560262135479863541828) (lf 3342661) (lf 3342661))) (node (node (lf 15235063971) (lf 126455380754476) (lf 15235063971) (lf 15235063971)) (node (lf 1044949476249747652) (lf 1130491477735243802) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 136355080077512) (lf 7453367392674450538516) (lf 136355080077512) (lf 136355080077512)) (lf 3359091))) (node (node (node (lf 1207006483456303114) (lf 102263910203450) (lf 1207006483456303114) (lf 1207006483456303114)) (node (lf 8707709976289488486540) (lf 125357211287616) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 941365585509941392) (lf 1130534359763107882) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 974951) (lf 6493992592248802672672) (lf 974951) (lf 974951))) (node (node (lf 712727) (lf 119856096428122) (lf 712727) (lf 712727)) (node (lf 34638576115755) (lf 136347495776340) (lf 34638576115755) (lf 34638576115755)) (node (lf 14832738461) (lf 1103512766159634536) (lf 14832738461) (lf 14832738461)) (node (lf 3211535) (lf 1071957877524906022) (lf 3211535) (lf 3211535))) (node (node (lf 2214846491) (lf 918828887084269612) (lf 2214846491) (lf 2214846491)) (node (lf 14161584323) (lf 1130511268005314572) (lf 14161584323) (lf 14161584323)) (node (lf 128108474179749) (lf 8559964871516177481748) (lf 128108474179749) (lf 128108474179749)) (lf 3375445)) (node (node (lf 125355869642914) (lf 1026932871938015284) (lf 125355869642914) (lf 125355869642914)) (node (lf 8043708269824413548682) (lf 1130493677161185312) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 893005) (lf 828750302432985110) (lf 893005) (lf 893005)) (lf 3441021))) (node (node (node (lf 1187979) (lf 12886007872) (lf 1187979) (lf 1187979)) (node (lf 12819243183) (lf 1638486) (lf 12819243183) (lf 12819243183)) (node (lf 12544308434414017740820) (lf 1130531061630828592) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 9445854497302812360920) (lf 972878685319921696) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 32437539397651) (lf 1106026) (lf 32437539397651) (lf 32437539397651)) (node (lf 12685107357) (lf 868438) (lf 12685107357) (lf 12685107357)) (node (lf 53332690018385) (lf 8191020978444014092300) (lf 53332690018385) (lf 53332690018385)) (node (lf 3326241) (lf 909828291610361904) (lf 3326241) (lf 3326241))) (node (node (lf 14966579355) (lf 105564659515436) (lf 14966579355) (lf 14966579355)) (node (lf 112713432342661) (lf 1130496974890811412) (lf 112713432342661) (lf 112713432342661)) (node (lf 108203214782563847118798886) (lf 6272631656766815633428) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3244383)) (node (node (lf 401447) (lf 7114244148) (lf 401447) (lf 401447)) (node (lf 114912724082829) (lf 1103473179177041956) (lf 114912724082829) (lf 114912724082829)) (node (lf 131407076245678) (lf 8560036930209727168534) (lf 131407076245678) (lf 131407076245678)) (lf 85771235786780)))) (node (node (node (node (lf 1204363) (lf 94567328989228) (lf 1204363) (lf 1204363)) (node (lf 837765199679471754) (lf 864793390150582330) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 6375989323) (lf 1130500274633703462) (lf 6375989323) (lf 6375989323)) (node (lf 811091) (lf 7674728322658879438870) (lf 811091) (lf 811091))) (node (node (lf 14027202705) (lf 1117004866834595916) (lf 14027202705) (lf 14027202705)) (node (lf 97318457409680) (lf 119860458373196) (lf 97318457409680) (lf 97318457409680)) (node (lf 6510288981) (lf 1130517868430622782) (lf 6510288981) (lf 6510288981)) (node (lf 2105533) (lf 7305703376888051138596) (lf 2105533) (lf 2105533))) (node (node (lf 1286173) (lf 837755298235498524) (lf 1286173) (lf 1286173)) (node (lf 175926222913568) (lf 9150621013826612281444) (lf 175926222913568) (lf 175926222913568)) (node (lf 8302034753247350751392) (lf 828750301761896460) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3506491) (lf 999907981276201030) (lf 3506491) (lf 3506491))) (node (node (lf 1008911880453079196) (lf 11543429164) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 1035941177349128326) (lf 1103478675795738646) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 860263) (lf 828759098391920660) (lf 860263) (lf 860263)) (lf 3391851))) (node (node (node (lf 1138699) (lf 119856096297012) (lf 1138699) (lf 1138699)) (node (lf 103915460059277) (lf 123157785346106) (lf 103915460059277) (lf 103915460059277)) (node (lf 1712209) (lf 1130531060959739942) (lf 1712209) (lf 1712209)) (node (lf 1728691) (lf 7969732114849716273178) (lf 1728691) (lf 1728691))) (node (node (lf 3557007381) (lf 119856096297046) (lf 3557007381) (lf 3557007381)) (node (lf 4228276247) (lf 136347495612500) (lf 4228276247) (lf 4228276247)) (node (lf 122610245001371) (lf 1130517869235929162) (lf 122610245001371) (lf 122610245001371)) (node (lf 3252619) (lf 7305703377987562766374) (lf 3252619) (lf 3252619))) (node (node (lf 103914654638229) (lf 981870486714236956) (lf 103914654638229) (lf 103914654638229)) (node (lf 9445602264933595545776) (lf 1130484879725854732) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1876069) (lf 5682272796012252938260) (lf 1876069) (lf 1876069)) (node (lf 3162443) (lf 8191291226307494019142) (lf 3162443) (lf 3162443))) (node (node (lf 12013887651) (lf 109963645501492) (lf 12013887651) (lf 12013887651)) (node (lf 1663051) (lf 1130496975293464602) (lf 1663051) (lf 1663051)) (node (lf 61030076801067) (lf 7674755343157132083220) (lf 61030076801067) (lf 61030076801067)) (lf 3252619))) (node (node (node (lf 112711552868493) (lf 1008908580441292858) (lf 112711552868493) (lf 112711552868493)) (node (lf 3288719403) (lf 112163608494156) (lf 3288719403) (lf 3288719403)) (node (lf 1728595) (lf 1103486374122078256) (lf 1728595) (lf 1728595)) (node (lf 2039929) (lf 6494001599448057430048) (lf 2039929) (lf 2039929))) (node (node (lf 10604437638) (lf 1026943869403299936) (lf 10604437638) (lf 10604437638)) (node (lf 11585104751532957909018) (lf 1035947767908483158) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 53332690001951) (lf 5903624713299868942348) (lf 53332690001951) (lf 53332690001951)) (node (lf 3326223) (lf 8560226090190170095654) (lf 3326223) (lf 3326223))) (node (node (lf 2080595991) (lf 1026915279751774252) (lf 2080595991) (lf 2080595991)) (node (lf 15235342531) (lf 1130525561656688652) (lf 15235342531) (lf 15235342531)) (node (lf 9003056068993060733092) (lf 6493947549655459119124) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3490133)) (node (node (lf 125355869642884) (lf 5772050484) (lf 125355869642884) (lf 125355869642884)) (node (lf 981897982089117834) (lf 1103478676466827296) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7315497005) (lf 6272631657866327261206) (lf 7315497005) (lf 7315497005)) (lf 3383707))) (node (node (node (lf 1695889) (lf 13422911572) (lf 1695889) (lf 1695889)) (node (lf 16040452267) (lf 1117015866312949856) (lf 16040452267) (lf 16040452267)) (node (lf 52232775720983) (lf 134703329247300) (lf 52232775720983) (lf 52232775720983)) (node (lf 9445854496202495295672) (lf 8191327234213792120864) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 85231410240267290920763402) (lf 16643981323) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1564735) (lf 123159932829786) (lf 1564735) (lf 1564735)) (node (lf 1585320401457315920) (lf 6051207673089068548108) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3309867) (lf 1071957878195994672) (lf 3309867) (lf 3309867))) (node (node (lf 8191210140627843104918) (lf 109962706370604) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 918844288368394372) (lf 101165002874900) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 131407277777095) (lf 7305649324896429572116) (lf 131407277777095) (lf 131407277777095)) (lf 3375457)) (node (node (lf 860197) (lf 1117012562409111604) (lf 860197) (lf 860197)) (node (lf 114912724033677) (lf 1130500274499485732) (lf 114912724033677) (lf 114912724033677)) (node (lf 7449944113) (lf 8191120063133374562326) (lf 7449944113) (lf 7449944113)) (lf 1008892087766876188))))) (node (node (node (node (node (lf 548899) (lf 94561490010123) (lf 548899) (lf 548899)) (node (lf 90067113590792198824411146) (lf 15033172020) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 8117504253868195217548) (lf 1130514568150859812) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1657385143260282928) (lf 855785094336987158) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 1433735) (lf 126457260073062) (lf 1433735) (lf 1433735)) (node (lf 1450033) (lf 1638506) (lf 1450033) (lf 1450033)) (node (lf 52232641372183) (lf 138002669437008) (lf 52232641372183) (lf 52232641372183)) (node (lf 2056411) (lf 828753601907441700) (lf 2056411) (lf 2056411))) (node (node (lf 102815008792731) (lf 8412490002516081475612) (lf 102815008792731) (lf 102815008792731)) (node (lf 106115691405471) (lf 14630600794) (lf 106115691405471) (lf 106115691405471)) (node (lf 123710025212065) (lf 7231799293808627335180) (lf 123710025212065) (lf 123710025212065)) (node (lf 3391797) (lf 8781623053369664536624) (lf 3391797) (lf 3391797))) (node (node (lf 6510092321) (lf 8412634126500250615852) (lf 6510092321) (lf 6510092321)) (node (lf 1630279) (lf 1130514567077117972) (lf 1630279) (lf 1630279)) (node (lf 127008828350631) (lf 828753600833699860) (lf 127008828350631) (lf 127008828350631)) (lf 3375461))) (node (node (node (lf 1597603) (lf 105562176487476) (lf 1597603) (lf 1597603)) (node (lf 26941055082509) (lf 112162668904506) (lf 26941055082509) (lf 26941055082509)) (node (lf 14027448523) (lf 1103489671985922086) (lf 14027448523) (lf 14027448523)) (node (lf 2056437) (lf 8560226081394077073430) (lf 2056437) (lf 2056437))) (node (node (lf 10134659219) (lf 119852807913483) (lf 10134659219) (lf 10134659219)) (node (lf 3959857203) (lf 1026932872340865100) (lf 3959857203) (lf 3959857203)) (node (lf 15034163400) (lf 1130512371275055172) (lf 15034163400) (lf 15034163400)) (node (lf 1941693) (lf 936849888569327652) (lf 1941693) (lf 1941693))) (node (node (lf 10477894764999764770828) (lf 109961632448540) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 141300197744825) (lf 15435907174) (lf 141300197744825) (lf 141300197744825)) (node (lf 1859683) (lf 6494001588452941152268) (lf 1859683) (lf 1859683)) (node (lf 3408193) (lf 999917876880851032) (lf 3408193) (lf 3408193))) (node (node (lf 2885984291) (lf 8412724198492798189612) (lf 2885984291) (lf 2885984291)) (node (lf 128107132035271) (lf 1130512368188047382) (lf 128107132035271) (lf 128107132035271)) (node (lf 136904835916005) (lf 882806691967041556) (lf 136904835916005) (lf 136904835916005)) (lf 3309935))) (node (node (node (lf 1155211) (lf 9329000500) (lf 1155211) (lf 1155211)) (node (lf 103915728511117) (lf 136351925076026) (lf 103915728511117) (lf 103915728511117)) (node (lf 123709085573321) (lf 1130511270018580522) (lf 123709085573321) (lf 123709085573321)) (node (lf 958517) (lf 882806692369694746) (lf 958517) (lf 958517))) (node (node (lf 85771907383428) (lf 126453166162006) (lf 85771907383428) (lf 85771907383428)) (node (lf 1396180759832051734) (lf 1026943867054456916) (lf 1396180759832051734) (lf 1396180759832051734)) (node (lf 9224362949183415074970) (lf 1130531063778312272) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3178765) (lf 882806693175001126) (lf 3178765) (lf 3178765))) (node (node (lf 6936696433977169445004) (lf 119857237147676) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1597507) (lf 1103473177566429196) (lf 1597507) (lf 1597507)) (node (lf 107598678076773038304280612) (lf 6493929535256949604372) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3375437) (lf 8781623070961850581072) (lf 3375437) (lf 3375437))) (node (node (lf 3557138469) (lf 12885426228) (lf 3557138469) (lf 3557138469)) (node (lf 58829979607107) (lf 1130514567479771162) (lf 58829979607107) (lf 58829979607107)) (node (lf 109412288167125515646877738) (lf 8781623037976501747732) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 3506553))) (node (node (node (lf 7526974222789667537028) (lf 12483387450) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 4228243499) (lf 123158724870228) (lf 4228243499) (lf 4228243499)) (node (lf 14698569923) (lf 1130512369932877872) (lf 14698569923) (lf 14698569923)) (node (lf 141303956300009) (lf 8560036935707285307424) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 729111) (lf 15033171979) (lf 729111) (lf 729111)) (node (lf 102816351084699) (lf 1117015860944044118) (lf 102816351084699) (lf 102816351084699)) (node (lf 123160269373646) (lf 828743704692031500) (lf 123160269373646) (lf 123160269373646)) (node (lf 3195163) (lf 828759099868315690) (lf 3195163) (lf 3195163))) (node (node (lf 6375858207) (lf 900822191598682156) (lf 6375858207) (lf 6375858207)) (node (lf 55531042086981) (lf 1130485979774369812) (lf 55531042086981) (lf 55531042086981)) (node (lf 61029942616135) (lf 6493974571253223391252) (lf 61029942616135) (lf 61029942616135)) (lf 3490135)) (node (node (lf 95668720124038) (lf 7114227764) (lf 95668720124038) (lf 95668720124038)) (node (lf 44535388872717) (lf 1130511269347491872) (lf 44535388872717) (lf 44535388872717)) (node (lf 1957999) (lf 6494001593950499291158) (lf 1957999) (lf 1957999)) (lf 837755301926486044)))) (node (node (node (node (lf 1204357) (lf 918828891312324652) (lf 1204357) (lf 1204357)) (node (lf 102816082665643) (lf 15301640244) (lf 102816082665643) (lf 102816082665643)) (node (lf 8707854109071898083468) (lf 1130525563267301412) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1007735) (lf 936849887629803542) (lf 1007735) (lf 1007735))) (node (node (lf 1695919) (lf 1638411) (lf 1695919) (lf 1695919)) (node (lf 401453) (lf 1026932871938080844) (lf 401453) (lf 401453)) (node (lf 53332287348821) (lf 134705745166440) (lf 53332287348821) (lf 53332287348821)) (node (lf 2105595) (lf 7969741127546529169444) (lf 2105595) (lf 2105595))) (node (node (lf 102815008776339) (lf 981870486713958428) (lf 102815008776339) (lf 102815008776339)) (node (lf 864796144299262110) (lf 9150612004428334268512) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 123709890961617) (lf 6125012663782550487052) (lf 123709890961617) (lf 123709890961617)) (node (lf 3522869) (lf 972881985465417790) (lf 3522869) (lf 3522869))) (node (node (lf 123708011454623) (lf 94563772039212) (lf 123708011454623) (lf 123708011454623)) (node (lf 1468229559387799623) (lf 1130488178931875862) (lf 1468229559387799623) (lf 1468229559387799623)) (node (lf 8781695141208057757862) (lf 7674593213570546450452) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3506533))) (node (node (node (lf 13221601413) (lf 9060384820) (lf 13221601413) (lf 13221601413)) (node (lf 11068532857727317475340) (lf 1008908577555529786) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 13893198023) (lf 1103496269055787046) (lf 13893198023) (lf 13893198023)) (node (lf 2023651) (lf 8560289131788860375062) (lf 2023651) (lf 2023651))) (node (node (lf 10403111059) (lf 126452897726548) (lf 10403111059) (lf 10403111059)) (node (lf 12550824083) (lf 1117004865827848268) (lf 12550824083) (lf 12550824083)) (node (lf 52232909905947) (lf 1103496271203270726) (lf 52232909905947) (lf 52232909905947)) (node (lf 17249018049) (lf 7969849213937586257956) (lf 17249018049) (lf 17249018049))) (node (node (lf 1279039888305586188) (lf 85767679016988) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 106115557171361) (lf 137999447662624) (lf 106115557171361) (lf 106115557171361)) (node (lf 7181459523) (lf 7453250294686092181516) (lf 7181459523) (lf 7181459523)) (node (lf 3178821) (lf 1071978769453793374) (lf 3178821) (lf 3178821))) (node (node (lf 11208532131) (lf 9150611975841031946284) (lf 11208532131) (lf 11208532131)) (node (lf 128107668906181) (lf 1130525562327777302) (lf 128107668906181) (lf 128107668906181)) (node (lf 136355080093924) (lf 999900282278887444) (lf 136355080093924) (lf 136355080093924)) (lf 3441009))) (node (node (node (lf 1155085) (lf 109963646165050) (lf 1155085) (lf 1155085)) (node (lf 6936768500368374268044) (lf 12885606464) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 123709085524113) (lf 1130522265135022122) (lf 123709085524113) (lf 123709085524113)) (node (lf 8121147479) (lf 8560226083593100328986) (lf 8121147479) (lf 8121147479))) (node (node (lf 10470203524) (lf 704523) (lf 10470203524) (lf 10470203524)) (node (lf 2031801) (lf 15301640276) (lf 2031801) (lf 2031801)) (node (lf 14832853149) (lf 1130534362850115672) (lf 14832853149) (lf 14832853149)) (node (lf 3293453) (lf 972878685722574886) (lf 3293453) (lf 3293453))) (node (node (lf 8117414155484147122316) (lf 10469851164) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 6644359235) (lf 1130500272888872972) (lf 6644359235) (lf 6644359235)) (node (lf 128108474425509) (lf 7453160227091591118868) (lf 128108474425509) (lf 128108474425509)) (lf 3211601)) (node (node (lf 125905692565667) (lf 1638452) (lf 125905692565667) (lf 125905692565667)) (node (lf 99740291233317385788735498) (lf 1130531060154433562) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7315742797) (lf 6051252714582900473878) (lf 7315742797) (lf 7315742797)) (lf 3375485))) (node (node (node (lf 385035) (lf 981890280943468608) (lf 385035) (lf 385035)) (node (lf 7449600047) (lf 123158724870230) (lf 7449600047) (lf 7449600047)) (node (lf 12544308436063486623812) (lf 1103500667773452336) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 136905775325369) (lf 891813892027105312) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 729121) (lf 15301640203) (lf 729121) (lf 729121)) (node (lf 9224218816401005428890) (lf 15301640278) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 123160269275294) (lf 7453151215494289850380) (lf 123160269275294) (lf 123160269275294)) (node (lf 3490077) (lf 909828291207708714) (lf 3490077) (lf 3490077))) (node (node (lf 14966595743) (lf 102266124582956) (lf 14966595743) (lf 14966595743)) (node (lf 125907571876035) (lf 1103472078591655956) (lf 125907571876035) (lf 125907571876035)) (node (lf 56631493189671) (lf 7969714097152671875092) (lf 56631493189671) (lf 56631493189671)) (lf 3473755)) (node (node (lf 1035923583015338118) (lf 123151745466420) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 114912724082885) (lf 1130522264463933472) (lf 114912724082885) (lf 114912724082885)) (node (lf 16040902830) (lf 7674593214670058078230) (lf 16040902830) (lf 16040902830)) (lf 918820094950866972)))) (node (node (node (node (lf 1204359) (lf 981879286095626284) (lf 1204359) (lf 1204359)) (node (lf 783720904639398026) (lf 16643981364) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 6376005711) (lf 1103475378334548006) (lf 6376005711) (lf 6376005711)) (node (lf 1007715) (lf 1071957876451164182) (lf 1007715) (lf 1007715))) (node (node (lf 14026940557) (lf 1008918476045942860) (lf 14026940557) (lf 14026940557)) (node (lf 106114751766673) (lf 1026932871938097228) (lf 106114751766673) (lf 106114751766673)) (node (lf 6510288983) (lf 1130511271360757822) (lf 6510288983) (lf 6510288983)) (node (lf 2105589) (lf 7969759141945038684196) (lf 2105589) (lf 2105589))) (node (node (lf 8043618172539944263818) (lf 1116978477548339228) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 35738356162593) (lf 15033253984) (lf 35738356162593) (lf 35738356162593)) (node (lf 141302345441441) (lf 8191048000041778364428) (lf 141302345441441) (lf 141302345441441)) (node (lf 3359035) (lf 909834889216999492) (lf 3359035) (lf 3359035))) (node (node (lf 123708011454609) (lf 11543412780) (lf 123708011454609) (lf 123708011454609)) (node (lf 8486430125394151096454) (lf 1103473178237517846) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1908841) (lf 6494019607249497178132) (lf 1908841) (lf 1908841)) (lf 3424615))) (node (node (node (lf 1237127) (lf 5771788299) (lf 1237127) (lf 1237127)) (node (lf 130304007577771) (lf 8486484160886587736122) (lf 130304007577771) (lf 130304007577771)) (node (lf 16040714439) (lf 1103503965637296166) (lf 16040714439) (lf 16040714439)) (node (lf 2056371) (lf 7969714100451206758426) (lf 2056371) (lf 2056371))) (node (node (lf 14161240211) (lf 688139) (lf 14161240211) (lf 14161240211)) (node (lf 11363716796102272647188) (lf 125351037157460) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 12765696389844703002650) (lf 1130531063107223622) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3195139) (lf 8781695104366632828964) (lf 3195139) (lf 3195139))) (node (node (lf 86322065875085) (lf 85769021194268) (lf 86322065875085) (lf 86322065875085)) (node (lf 141300197695649) (lf 138001460928574) (lf 141300197695649) (lf 141300197695649)) (node (lf 15369789603) (lf 7969786150348663422988) (lf 15369789603) (lf 15369789603)) (node (lf 3211591) (lf 8781623064364780814404) (lf 3211591) (lf 3211591))) (node (node (lf 11476983971) (lf 1116987273641803820) (lf 11476983971) (lf 11476983971)) (node (lf 1044953874296258756) (lf 1130493676758532122) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 61030211084363) (lf 7674728321559367811092) (lf 61030211084363) (lf 61030211084363)) (lf 3391859))) (node (node (node (lf 1207006484530044938) (lf 102263910219834) (lf 1207006484530044938) (lf 1207006484530044938)) (node (lf 8707709974640019669132) (lf 126456722931776) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1008921229322190992) (lf 134702523875376) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 974935) (lf 828752502127362080) (lf 974935) (lf 974935))) (node (node (lf 86871553228934) (lf 14630838362) (lf 86871553228934) (lf 86871553228934)) (node (lf 34638576115739) (lf 868436) (lf 34638576115739) (lf 34638576115739)) (node (lf 1008927827197264028) (lf 1130534363923857512) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 3244303) (lf 7969885243834116915238) (lf 3244303) (lf 3244303))) (node (node (lf 2214846487) (lf 94563637559340) (lf 2214846487) (lf 2214846487)) (node (lf 15235326147) (lf 1130512367516958732) (lf 15235326147) (lf 15235326147)) (node (lf 130307497435301) (lf 8781325800401094754324) (lf 130307497435301) (lf 130307497435301)) (lf 3391829)) (node (node (lf 1026915284114751620) (lf 112157300195380) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 927853687049044106) (lf 1103473178908606496) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 892973) (lf 7969714098252183502870) (lf 892973) (lf 892973)) (lf 3473789))) (node (node (node (lf 1187975) (lf 12885426187) (lf 1187975) (lf 1187975)) (node (lf 16040468655) (lf 119860190068826) (lf 16040468655) (lf 16040468655)) (node (lf 12544308436063486509076) (lf 1103512762401538096) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 9445854497302812360888) (lf 999900283084193824) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 50029725442067) (lf 868363) (lf 50029725442067) (lf 50029725442067)) (node (lf 12953559213) (lf 16643981398) (lf 12953559213) (lf 12953559213)) (node (lf 53332690018337) (lf 8559955859918876213260) (lf 53332690018337) (lf 53332690018337)) (node (lf 3457321) (lf 936849889374634032) (lf 3457321) (lf 3457321))) (node (node (lf 12819095703) (lf 109962706190380) (lf 12819095703) (lf 12819095703)) (node (lf 125907571875973) (lf 1103478675661520916) (lf 125907571875973) (lf 125907571875973)) (node (lf 128108608643271) (lf 6493992585651732906004) (lf 128108608643271) (lf 128108608643271)) (lf 3277151)) (node (node (lf 860199) (lf 136347495612468) (lf 860199) (lf 860199)) (node (lf 130305886871749) (lf 1130494776941264932) (lf 130305886871749) (lf 130305886871749)) (node (lf 131407076245678) (lf 6494019608349008805910) (lf 131407076245678) (lf 131407076245678)) (lf 85770967367708)))) (node (node (node (node (lf 1335435) (lf 11543085067) (lf 1335435) (lf 1335435)) (node (lf 1417261) (lf 981894682412531770) (lf 1417261) (lf 1417261)) (node (lf 7449731147) (lf 134702523793446) (lf 7449731147) (lf 7449731147)) (node (lf 811059) (lf 7674755344256643710998) (lf 811059) (lf 811059))) (node (node (lf 1204243) (lf 13690830859) (lf 1204243) (lf 1204243)) (node (lf 105564995960976) (lf 8412724216084984234060) (lf 105564995960976) (lf 105564995960976)) (node (lf 8120901717) (lf 1130525565012131902) (lf 8120901717) (lf 8120901717)) (node (lf 2007277) (lf 7969786163542802956324) (lf 2007277) (lf 2007277))) (node (node (lf 18143888236565) (lf 8043618171436002656284) (lf 18143888236565) (lf 18143888236565)) (node (lf 106115691421881) (lf 126459138850916) (lf 106115691421881) (lf 106115691421881)) (node (lf 9445746397716005191840) (lf 7305631306099873546252) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3522875) (lf 1044943977549987910) (lf 3522875) (lf 3522875))) (node (node (lf 1008911880453079184) (lf 8486484153190006341676) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 114912455614661) (lf 1130500273559961622) (lf 114912455614661) (lf 114912455614661)) (node (lf 8121032805) (lf 7010555462912068419604) (lf 8121032805) (lf 8121032805)) (lf 3441003))) (node (node (node (lf 106507) (lf 123154362794036) (lf 106507) (lf 106507)) (node (lf 130303739125901) (lf 125356808634426) (lf 130303739125901) (lf 130303739125901)) (node (lf 6510223437) (lf 1130534359494672422) (lf 6510223437) (lf 6510223437)) (node (lf 9224480056518695862450) (lf 828753601236353050) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 5704491029) (lf 123154362794070) (lf 5704491029) (lf 5704491029)) (node (lf 4228177943) (lf 704596) (lf 4228177943) (lf 4228177943)) (node (lf 120410684874907) (lf 1130525565817438282) (lf 120410684874907) (lf 120410684874907)) (node (lf 3260675) (lf 7674638259462424887334) (lf 3260675) (lf 3260675))) (node (node (lf 121506840682645) (lf 1026906483659030556) (lf 121506840682645) (lf 121506840682645)) (node (lf 9445602264933595545760) (lf 1130485979237498892) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 55531981545509) (lf 5903633724897170210836) (lf 55531981545509) (lf 55531981545509)) (node (lf 3195211) (lf 8560289158177139441734) (lf 3195211) (lf 3195211))) (node (node (lf 15235113123) (lf 102260353220660) (lf 15235113123) (lf 15235113123)) (node (lf 50033081294923) (lf 1130500273828397082) (lf 50033081294923) (lf 50033081294923)) (node (lf 61030076604459) (lf 7969903248337021779988) (lf 61030076604459) (lf 61030076604459)) (lf 3375481))) (node (node (node (lf 112710479093893) (lf 1035930177937129530) (lf 112710479093893) (lf 112710479093893)) (node (lf 3288719399) (lf 112163608510540) (lf 3288719399) (lf 3288719399)) (node (lf 5839167571) (lf 1130507971886301232) (lf 5839167571) (lf 5839167571)) (node (lf 13872496543863466164312) (lf 828753601639006240) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 86871553228934) (lf 1035951068658057312) (lf 86871553228934) (lf 86871553228934)) (node (lf 11585104749883086422042) (lf 119853881704534) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 52232909938767) (lf 6051198665889813790732) (lf 52232909938767) (lf 52232909938767)) (node (lf 3408153) (lf 8191327237512327004198) (lf 3408153) (lf 3408153))) (node (node (lf 4228112411) (lf 94565113954348) (lf 4228112411) (lf 4228112411)) (node (lf 14161633475) (lf 1103512759985618956) (lf 14161633475) (lf 14161633475)) (node (lf 9003074083391570215076) (lf 7305604288900155785236) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3539285)) (node (node (lf 1368103) (lf 119852807913524) (lf 1368103) (lf 1368103)) (node (lf 1679437) (lf 1130500274231050272) (lf 1679437) (lf 1679437)) (node (lf 15906676941) (lf 6493992586751244533782) (lf 15906676941) (lf 15906676941)) (lf 774704907143184412))) (node (node (node (lf 1302667) (lf 13422878806) (lf 1302667) (lf 1302667)) (node (lf 12819226791) (lf 15034024032) (lf 12819226791) (lf 12819226791)) (node (lf 48934106488855) (lf 138001998348358) (lf 48934106488855) (lf 48934106488855)) (node (lf 2056315) (lf 8560262115688654241824) (lf 2056315) (lf 2056315))) (node (node (lf 85232590831888008332066826) (lf 16644137080) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 4362592315) (lf 125358956118106) (lf 4362592315) (lf 4362592315)) (node (lf 1585320401457315872) (lf 6124994649384040972300) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3440941) (lf 7969876242132420296752) (lf 3440941) (lf 3440941))) (node (node (lf 1318945) (lf 13423181868) (lf 1318945) (lf 1318945)) (node (lf 8412634141899923931268) (lf 138001058529300) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 131407277777063) (lf 7969732111551181389844) (lf 131407277777063) (lf 131407277777063)) (lf 3408225)) (node (node (lf 860209) (lf 14630469684) (lf 860209) (lf 860209)) (node (lf 121510062301325) (lf 134702523777060) (lf 121510062301325) (lf 121510062301325)) (node (lf 7449747505) (lf 828759098526138390) (lf 7449747505) (lf 7449747505)) (lf 85769020735499))))) (node (node (node (node (node (lf 1161964990027153418) (lf 94567328546860) (lf 1161964990027153418) (lf 1161964990027153418)) (node (lf 90068884478223274941366282) (lf 1035953265466703924) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8707800064226900869260) (lf 1103496268921569316) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1657384043480219696) (lf 882806692101259286) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 1695879) (lf 13422878826) (lf 1695879) (lf 1695879)) (node (lf 3288719405) (lf 16644636792) (lf 3288719405) (lf 3288719405)) (node (lf 65427317907479) (lf 134704671424600) (lf 65427317907479) (lf 65427317907479)) (node (lf 2056379) (lf 7010510435711887654948) (lf 2056379) (lf 2056379))) (node (node (lf 102814874558611) (lf 109961632186396) (lf 102814874558611) (lf 102814874558611)) (node (lf 864796144299262110) (lf 136354072559706) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 123710025179297) (lf 7453160222693544607756) (lf 123710025179297) (lf 123710025179297)) (node (lf 3424565) (lf 8781695110963702595632) (lf 3424565) (lf 3424565))) (node (node (lf 10625756967207516225564) (lf 918828889097732140) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 56630687883331) (lf 1130517865612050452) (lf 56630687883331) (lf 56630687883331)) (node (lf 131407143297191) (lf 7010510426915794632724) (lf 131407143297191) (lf 131407143297191)) (lf 3391845))) (node (node (node (lf 7158066364012550996100) (lf 105557411659787) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11068262641749675245580) (lf 1035930175722389562) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 14027448519) (lf 1103490771497566246) (lf 14027448519) (lf 14027448519)) (node (lf 2007267) (lf 8191327228716233981974) (lf 2007267) (lf 2007267))) (node (node (lf 10403094675) (lf 119856096297044) (lf 10403094675) (lf 10403094675)) (node (lf 483379) (lf 125358016593996) (lf 483379) (lf 483379)) (node (lf 16644833497) (lf 1103512763743715396) (lf 16644833497) (lf 16644833497)) (node (lf 1810621) (lf 972878685588357156) (lf 1810621) (lf 1810621))) (node (node (lf 10477894764999764770828) (lf 981894680399265820) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 106115691323553) (lf 136354877866086) (lf 106115691323553) (lf 106115691323553)) (node (lf 6913040483) (lf 828753600296828940) (lf 6913040483) (lf 6913040483)) (node (lf 3506497) (lf 1044953873154637912) (lf 3506497) (lf 3506497))) (node (node (lf 2886000675) (lf 1008900881645305900) (lf 2886000675) (lf 2886000675)) (node (lf 128107668906183) (lf 1130514567211335702) (lf 128107668906183) (lf 128107668906183)) (node (lf 128108608659657) (lf 891813891221798932) (lf 128108608659657) (lf 128108608659657)) (lf 3342703))) (node (node (node (lf 1269899) (lf 1105972) (lf 1269899) (lf 1269899)) (node (lf 130304007577741) (lf 13423345728) (lf 130304007577741) (lf 130304007577741)) (node (lf 123709085556937) (lf 1130512369530224682) (lf 123709085556937) (lf 123709085556937)) (node (lf 2040053) (lf 936849887898239002) (lf 2040053) (lf 2040053))) (node (node (lf 10470203538) (lf 9329000534) (lf 10470203538) (lf 10470203538)) (node (lf 1396180759026647062) (lf 1117015860944044116) (lf 1396180759026647062) (lf 1396180759026647062)) (node (lf 9224371956382669815962) (lf 1130534362313244752) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3195149) (lf 891813892429758502) (lf 3195149) (lf 3195149))) (node (node (lf 8117288054694580748428) (lf 123155772080156) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 4765294659) (lf 1130494775330652172) (lf 4765294659) (lf 4765294659)) (node (lf 107598678076771388835266596) (lf 828744804740546580) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3457357) (lf 8560289168072744091736) (lf 3457357) (lf 3457357))) (node (node (lf 6778363941) (lf 13422460980) (lf 6778363941) (lf 6778363941)) (node (lf 99739700883462732043010058) (lf 1130517866014703642) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1941613) (lf 8560289130689348747284) (lf 1941613) (lf 1941613)) (lf 3539321))) (node (node (node (lf 7527046280383705464964) (lf 109964048785472) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 7449468971) (lf 126457259802708) (lf 7449468971) (lf 7449468971)) (node (lf 14698569875) (lf 1130514568956166192) (lf 14698569875) (lf 14698569875)) (node (lf 141303956299993) (lf 7969786161343779700768) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 270357) (lf 15033524320) (lf 270357) (lf 270357)) (node (lf 9224227824150620029098) (lf 15033172054) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1008928926708908190) (lf 7010429357724455305228) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3244315) (lf 7453277332776530870314) (lf 3244315) (lf 3244315))) (node (node (lf 10805829787) (lf 837764094328520748) (lf 10805829787) (lf 10805829787)) (node (lf 1459212463857246274) (lf 1130488178797658132) (lf 1459212463857246274) (lf 1459212463857246274)) (node (lf 61029942616103) (lf 828750302298767380) (lf 61029942616103) (lf 61029942616103)) (lf 3359067)) (node (node (lf 1035923583015338118) (lf 136347495596084) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12249124497688531386436) (lf 1130512368859136032) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 7449960551) (lf 828753600967917590) (lf 7449960551) (lf 7449960551)) (lf 864776899422322716)))) (node (node (node (node (lf 1335429) (lf 94563637493771) (lf 1335429) (lf 1335429)) (node (lf 102815948431523) (lf 15435874356) (lf 102815948431523) (lf 102815948431523)) (node (lf 1695823) (lf 1103509463061299236) (lf 1695823) (lf 1695823)) (node (lf 974947) (lf 972878684648833046) (lf 974947) (lf 974947))) (node (node (lf 7600842271574581133446) (lf 112159246417996) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 4362477613) (lf 1035940071327039564) (lf 4362477613) (lf 4362477613)) (node (lf 66526426882133) (lf 127555697860712) (lf 66526426882133) (lf 66526426882133)) (node (lf 2056429) (lf 8560036937906308562980) (lf 2056429) (lf 2056429))) (node (node (lf 120409073868947) (lf 1026906483658752028) (lf 120409073868947) (lf 120409073868947)) (node (lf 105565935485086) (lf 125359358771296) (lf 105565935485086) (lf 105565935485086)) (node (lf 123709890896033) (lf 7305604284502109274124) (lf 123709890896033) (lf 123709890896033)) (node (lf 3359031) (lf 999903583229689918) (lf 3359031) (lf 3359031))) (node (node (lf 106113677893777) (lf 981879282807242796) (lf 106113677893777) (lf 106113677893777)) (node (lf 12027736550504854511682) (lf 1130491477466808342) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 9076843046387410583718) (lf 7969741118750436147220) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3539301))) (node (node (node (lf 11074183301) (lf 5637570571) (lf 11074183301) (lf 11074183301)) (node (lf 11068532859376786243596) (lf 1035930175722405946) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 14966972619) (lf 1130517866820010022) (lf 14966972619) (lf 14966972619)) (node (lf 2023635) (lf 6051252716781923729434) (lf 2023635) (lf 2023635))) (node (node (lf 12013723795) (lf 9329000532) (lf 12013723795) (lf 12013723795)) (node (lf 102266595197074) (lf 13691076684) (lf 102266595197074) (lf 102266595197074)) (node (lf 52232909840411) (lf 1130517868967493702) (lf 52232909840411) (lf 52232909840411)) (node (lf 17248821441) (lf 7969930278730879074340) (lf 17248821441) (lf 17248821441))) (node (node (lf 88521223397525) (lf 981870486714220572) (lf 88521223397525) (lf 88521223397525)) (node (lf 106115557105825) (lf 137999850315814) (lf 106115557105825) (lf 106115557105825)) (node (lf 7181459491) (lf 7969759128750899150860) (lf 7181459491) (lf 7181459491)) (node (lf 3195205) (lf 1071984267011932264) (lf 3195205) (lf 3195205))) (node (node (lf 11476967587) (lf 125355869110316) (lf 11476967587) (lf 11476967587)) (node (lf 128107668971721) (lf 1130531059885998102) (lf 128107668971721) (lf 128107668971721)) (node (lf 128108541542600) (lf 1044936278552674324) (lf 128108541542600) (lf 128108541542600)) (lf 3457393))) (node (node (node (lf 42334217805837) (lf 918836587893719098) (lf 42334217805837) (lf 42334217805837)) (node (lf 8707709976289488486564) (lf 119859653066816) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1008921229322191048) (lf 1130525563669954602) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 991351) (lf 8781587012478017601562) (lf 991351) (lf 991351))) (node (node (lf 1237015) (lf 1138774) (lf 1237015) (lf 1237015)) (node (lf 16644571321) (lf 126450951569492) (lf 16644571321) (lf 16644571321)) (node (lf 15101305037) (lf 1130531064717836382) (lf 15101305037) (lf 15101305037)) (node (lf 3326221) (lf 999900283486847014) (lf 3326221) (lf 3326221))) (node (node (lf 8117414157133615890572) (lf 837764092583641132) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 13356277955) (lf 134702523580428) (lf 13356277955) (lf 13356277955)) (node (lf 130307497681061) (lf 7969669061156398088212) (lf 130307497681061) (lf 130307497681061)) (lf 3244369)) (node (node (lf 125905692565637) (lf 112155823800372) (lf 125905692565637) (lf 125905692565637)) (node (lf 120410416455883) (lf 1130534358689366042) (lf 120410416455883) (lf 120410416455883)) (node (lf 7315742765) (lf 6125039690877872898070) (lf 7315742765) (lf 7315742765)) (lf 3391869))) (node (node (node (lf 647215) (lf 1026926277217255488) (lf 647215) (lf 647215)) (node (lf 11879702699) (lf 13422641238) (lf 11879702699) (lf 11879702699)) (node (lf 12544308436063486623764) (lf 1130525564072607792) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 141303956185273) (lf 909828290536620064) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1261056276323024916) (lf 15436144742) (lf 1261056276323024916) (lf 1261056276323024916)) (node (lf 12953559227) (lf 15435874390) (lf 12953559227) (lf 12953559227)) (node (lf 122610177917086) (lf 7674512144379207122956) (lf 122610177917086) (lf 122610177917086)) (node (lf 3522845) (lf 855785096081817648) (lf 3522845) (lf 3522845))) (node (node (lf 10671579287) (lf 900825490133614636) (lf 10671579287) (lf 10671579287)) (node (lf 125907840311491) (lf 1103473178103300116) (lf 125907840311491) (lf 125907840311491)) (node (lf 65428391780423) (lf 8560009907512451268628) (lf 65428391780423) (lf 65428391780423)) (lf 3490139)) (node (node (lf 3288653861) (lf 125351037157428) (lf 3288653861) (lf 3288653861)) (node (lf 121510062301387) (lf 1130525562998865952) (lf 121510062301387) (lf 121510062301387)) (node (lf 131407076245678) (lf 7969741119849947774998) (lf 131407076245678) (lf 131407076245678)) (lf 85770967351324)))) (node (node (node (node (lf 1335431) (lf 1008900883859898412) (lf 1335431) (lf 1335431)) (node (lf 837765199746654346) (lf 900825491073138746) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 7449747535) (lf 1130496976098770982) (lf 7449747535) (lf 7449747535)) (node (lf 1007699) (lf 7305766419586253045782) (lf 1007699) (lf 1007699))) (node (node (lf 11879587985) (lf 112157300195339) (lf 11879587985) (lf 11879587985)) (node (lf 864788446912544912) (lf 1035940071327055948) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 8120901719) (lf 1130512370872401982) (lf 8120901719) (lf 8120901719)) (node (lf 2105581) (lf 828759099465662500) (lf 2105581) (lf 2105581))) (node (node (lf 8043618171440365453450) (lf 10469408796) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 175926223028272) (lf 136354475212896) (lf 175926223028272) (lf 175926223028272)) (node (lf 141302345375905) (lf 6051252709085342334988) (lf 141302345375905) (lf 141302345375905)) (node (lf 3440955) (lf 999906881764573252) (lf 3440955) (lf 3440955))) (node (node (lf 864779649745649808) (lf 1026915279752052780) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 1035937878814244998) (lf 1130494776001740822) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7047274597) (lf 828755799856988180) (lf 7047274597) (lf 7047274597)) (lf 3457383))) (node (node (node (lf 1368199) (lf 9328836660) (lf 1368199) (lf 1368199)) (node (lf 95119232770189) (lf 981886980462428218) (lf 95119232770189) (lf 95119232770189)) (node (lf 16040845519) (lf 1130525563401519142) (lf 16040845519) (lf 16040845519)) (node (lf 1859795) (lf 6272631660065350516762) (lf 1859795) (lf 1859795))) (node (node (lf 7748434236364146507923) (lf 1138772) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1387172460461588500) (lf 126450683002964) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 12765696388194831515674) (lf 1103512763877933126) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3219847) (lf 828755801064947750) (lf 3219847) (lf 3219847))) (node (node (lf 121506572230797) (lf 1116978477548601372) (lf 121506572230797) (lf 121506572230797)) (node (lf 141300197630113) (lf 138002266234954) (lf 141300197630113) (lf 141300197630113)) (node (lf 15504007331) (lf 8560081960708442816524) (lf 15504007331) (lf 15504007331)) (node (lf 3227975) (lf 8191264204709729747014) (lf 3227975) (lf 3227975))) (node (node (lf 12013854883) (lf 11543593004) (lf 12013854883) (lf 12013854883)) (node (lf 1044953874766045382) (lf 1130494776270176282) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 61030211084331) (lf 7969885233938512265236) (lf 61030211084331) (lf 61030211084331)) (lf 3424627))) (node (node (node (lf 9887797121271134789642) (lf 981886982408585274) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 8707709976289488437388) (lf 12885770304) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1008921229322158224) (lf 101166881923120) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 16712130791) (lf 7969732118148251156512) (lf 16712130791) (lf 16712130791))) (node (node (lf 86871553228934) (lf 14630469643) (lf 86871553228934) (lf 86871553228934)) (node (lf 34638576050203) (lf 16643981396) (lf 34638576050203) (lf 34638576050203)) (node (lf 1826911) (lf 5534689831825006821388) (lf 1826911) (lf 1826911)) (node (lf 3260687) (lf 8191246172719034187814) (lf 3260687) (lf 3260687))) (node (node (lf 4228128799) (lf 94563771777068) (lf 4228128799) (lf 4228128799)) (node (lf 13624729795) (lf 1130514566540247052) (lf 13624729795) (lf 13624729795)) (node (lf 9003074085041039229124) (lf 6051225691885624573972) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3424597)) (node (node (lf 125355399856260) (lf 1117004865827602484) (lf 125355399856260) (lf 125355399856260)) (node (lf 981897982156300426) (lf 1130494776672829472) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 7315693645) (lf 8560009908611962896406) (lf 7315693645) (lf 7315693645)) (lf 3506557))) (node (node (node (lf 1302673) (lf 112163608911948) (lf 1302673) (lf 1302673)) (node (lf 11745452199) (lf 14631370842) (lf 11745452199) (lf 11745452199)) (node (lf 48934106587159) (lf 1130534360165761072) (lf 48934106587159) (lf 48934106587159)) (node (lf 9445854497302812229816) (lf 1044936279357980704) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 50031738724379) (lf 1138794) (lf 50031738724379) (lf 50031738724379)) (node (lf 12953559197) (lf 8486511200076538052698) (lf 12953559197) (lf 12953559197)) (node (lf 53332689952801) (lf 8781316788803793485836) (lf 53332689952801) (lf 53332689952801)) (node (lf 3195179) (lf 972878686393663536) (lf 3195179) (lf 3195179))) (node (node (lf 14966579351) (lf 1026930677746794540) (lf 14966579351) (lf 14966579351)) (node (lf 125907840311429) (lf 1130500273425743892) (lf 125907840311429) (lf 125907840311429)) (node (lf 128108608643239) (lf 828752501322055700) (lf 128108608643239) (lf 128108608643239)) (lf 3318163)) (node (node (lf 401445) (lf 704564) (lf 401445) (lf 401445)) (node (lf 112713566560397) (lf 1130496975964553252) (lf 112713566560397) (lf 112713566560397)) (node (lf 7449976913) (lf 828755799991205910) (lf 7449976913) (lf 7449976913)) (lf 85771235803164)))) (node (node (node (node (lf 1597579) (lf 11543863340) (lf 1597579) (lf 1597579)) (node (lf 26941055131685) (lf 13423296570) (lf 26941055131685) (lf 26941055131685)) (node (lf 6375989319) (lf 138001058676774) (lf 6375989319) (lf 6375989319)) (node (lf 679987) (lf 7969903249436533407766) (lf 679987) (lf 679987))) (node (node (lf 1812111379) (lf 9060401236) (lf 1812111379) (lf 1812111379)) (node (lf 105564995944592) (lf 8486511192379956658252) (lf 105564995944592) (lf 105564995944592)) (node (lf 8120967257) (lf 1130531062570352702) (lf 8120967257) (lf 8120967257)) (node (lf 2007261) (lf 8560081973902582349860) (lf 2007261) (lf 2007261))) (node (node (lf 18143888236557) (lf 900825489059872796) (lf 18143888236557) (lf 18143888236557)) (node (lf 106115691421857) (lf 1117018059967381604) (lf 106115691421857) (lf 106115691421857)) (node (lf 9445746397716005126304) (lf 7969714092754625363980) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3277119) (lf 1071965575314260038) (lf 3277119) (lf 3277119))) (node (node (lf 1008911880453062800) (lf 981879283881033772) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 119310502125765) (lf 134702523662358) (lf 119310502125765) (lf 119310502125765)) (node (lf 860261) (lf 7969786154746709934100) (lf 860261) (lf 860261)) (lf 3457387))) (node (node (node (lf 221195) (lf 123154631229492) (lf 221195) (lf 221195)) (node (lf 103915728511141) (lf 1035930175990972474) (lf 103915728511141) (lf 103915728511141)) (node (lf 1513262256791076940) (lf 1130500274902138922) (lf 1513262256791076940) (lf 1513262256791076940)) (node (lf 991349) (lf 828755800259641370) (lf 991349) (lf 991349))) (node (node (lf 5704687637) (lf 123154631229526) (lf 5704687637) (lf 5704687637)) (node (lf 7986470951) (lf 1008926169741606996) (lf 7986470951) (lf 7986470951)) (node (lf 9224371956933029675210) (lf 1130534361910591562) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3350935) (lf 7969786164642314584102) (lf 3350935) (lf 3350935))) (node (node (lf 103914654638221) (lf 1035913683047989276) (lf 103914654638221) (lf 103914654638221)) (node (lf 9445602264933595480224) (lf 1130488178260787212) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 57731139018789) (lf 6051207677487115059220) (lf 57731139018789) (lf 57731139018789)) (node (lf 3244363) (lf 8781650087062056714310) (lf 3244363) (lf 3244363))) (node (node (lf 8338730055520019054755) (lf 1008908577555300404) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 50032947060803) (lf 138001058578458) (lf 50032947060803) (lf 50032947060803)) (node (lf 109412288176133265261609034) (lf 7969930269934786052116) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 3408249))) (node (node (node (lf 112711552835717) (lf 102263910383674) (lf 112711552835717) (lf 112711552835717)) (node (lf 4228259887) (lf 1035940077903855692) (lf 4228259887) (lf 4228259887)) (node (lf 6107603027) (lf 1103489672657010736) (lf 6107603027) (lf 6107603027)) (node (lf 1693419988264583272) (lf 7674593220167616217120) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 2214780949) (lf 123154631311456) (lf 2214780949) (lf 2214780949)) (node (lf 105016045559979) (lf 14630469718) (lf 105016045559979) (lf 105016045559979)) (node (lf 105784551419033653416149022) (lf 6124985642184786214924) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3490073) (lf 8560262118987189125158) (lf 3490073) (lf 3490073))) (node (node (lf 6375596059) (lf 1116987273641361452) (lf 6375596059) (lf 6375596059)) (node (lf 15235375299) (lf 1130534357749841932) (lf 15235375299) (lf 15235375299)) (node (lf 9003074085041038983332) (lf 7969687075554907602964) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3359063)) (node (node (lf 385063) (lf 123151745450036) (lf 385063) (lf 385063)) (node (lf 44535388921925) (lf 134702523744288) (lf 44535388921925) (lf 44535388921925)) (node (lf 15906676909) (lf 828752501456273430) (lf 15906676909) (lf 15906676909)) (lf 85770967089180))) (node (node (node (lf 1433739) (lf 13422911574) (lf 1433739) (lf 1433739)) (node (lf 16040452263) (lf 15302459492) (lf 16040452263) (lf 16040452263)) (node (lf 52232641470535) (lf 138002266783818) (lf 52232641470535) (lf 52232641470535)) (node (lf 1007723) (lf 8560289137286418513952) (lf 1007723) (lf 1007723))) (node (node (lf 85232590957989897477251082) (lf 774704901304713244) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 4228341807) (lf 1035947768177016922) (lf 4228341807) (lf 4228341807)) (node (lf 1585320401457250336) (lf 6272568601973985820684) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3457325) (lf 7969930285327948841008) (lf 3457325) (lf 3457325))) (node (node (lf 4362346525) (lf 918828887621337132) (lf 4362346525) (lf 4362346525)) (node (lf 1026930679425286276) (lf 1130507970007253012) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 135805324288199) (lf 8191093040436098662420) (lf 135805324288199) (lf 135805324288199)) (lf 3440993)) (node (node (lf 1333122667527847972) (lf 1026943867054456884) (lf 1333122667527847972) (lf 1333122667527847972)) (node (lf 130306155323533) (lf 138001058660388) (lf 130306155323533) (lf 130306155323533)) (node (lf 7047094321) (lf 7969786155846221561878) (lf 7047094321) (lf 7047094321)) (lf 85771235967004))))))
set_option maxRecDepth 524288 in
private def p31761 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x41345a4505f81160234188505d83e60c22810c68518923e546234fdf8d0a0f5c82883dd00a53f46112822117ed250e0ba86b3806a036a184cfcd04c2076c34390211fa200d40ba8fdf06120c44189807f011a09e460b80d51fba2edc5eb815320ae1a4c3488685004602941ed8b71029230ac08e85bd128601c425786d1186e1acc27586f109e2061a810c687007600fc0208bb7182e05c48104fd183b62e5c34380e31fa22f5a82dc5bd1855416610d81af03ee2fd282bc685083a108482acc2b1f2a30a2829c7db0e294146342804b1f2a0f5c5aa83f3195d413e08d80fca09b087c5a1504b985615c465550498f961b1a823c685176e2f142b88f9517853d86310868b1ec21eca822ccaf20723302821c5e71609410604a903f8056018a81ec7cb0ded40ee0c98342a07310cc812503782a6047c0388053206b1b443e486c4a0671a1c5204fe1884a3f82818c41d084232aa35fc73900e21afc36d502f8daa01c2816c07107161b54815c7bb0e6d3f8602286851fc140a61a59027890a0e3a812c68509dd408e2b8838aa0433f0413c901f8042086a80ec685083a10847fecc671f2a31927f4c5bd069612bc1e64fdd808e3f72481cf9519611d0634284170846312c2848c4e83b73f343a081db20391ade343816b0621076e7fe81db04fa00dc34986910d0e1a147f4831103ca01f4045815102f205c401281a1035a052c1ed86b717ba2ef45a68bfb187e31bc633811f095e088c48146b7a03e408435b821f04422d0a810c1f71809407e349869102961a145a48bf717762f646248c4f044a047c25789028e8309f401b8fc90e814076349868d0d0e405c0b583430611406e2fe8bc6a03316f45d35015807e01045dd5013808a04e47eb47418e823fc613e8fe5806e07923a0c6930d1e09f40229011049e3f34342800f004200947f2901700ee022c0a8817900ce018c1ed83dd02361d040ba90128e8300847f2804104ce40547f881f7177a31bc63380a1084612bc2de83cb0e8203f2374c7a30dd11ade1338041083a16f410386b70ded3fc65da8c0d1fe2301280bc27d1fcd4056349868f04fa40441278687062200847f280250d0a022c0bc817507b62e745c98b8d174e2eb410f85bd095e267a809cb99187e2eec6278c4904c200fc7f8c0a1084612bc7f850118d0e06d410d500f834a01041fd83f3195232fc1a48006a01b15841c7500b83922b82804c68706420c22803c279062140161398fe6a00709f4188500182623faa7ffc7cb0dc93ff6349868f0d0e094c12b804904f23fe27fdc2571ff306bc10d4ff787ba1a147ca83f707e632e46548cc7068e1aec6688ff5885e13ba35dc41302be01c436886d50d661aec3a58737087e13641c44ff38dca1f2c3694ff181fa1b9435bc6b71fdf1b4c0384fed82d61a1c139832706191d0637487a30e813f6e0388fdb0de13fae3438685008e04527eccfd9023e01145af4fe98d0e05ac191830c9fcf1a1c1884fe582e23f027f1c0a501a9076e343804903b53f861f983d68f371f443cd4fdd8d0e1a147ee41db84f2085a0e9c1d3001e076a7efc6871fa30c8c1844fcd9fa23f327eec0ad02313f6e3e486d09fb3046c08e811f17162d7c7ebc02900c53f56342841f08363f4e65c8f95197d3f463438083010a0c427e6cfcd04fa09cc7e7cfc718793f36343830919260c8463b81f303ee30f47e5cc131f9306b40f24fc783e631da3d7c03704fa06b40f346c18d821eba7e2c039069e0e5a7e1c011004a07423e6c7cd0d153f0634386851f7f011c08c430b886613ba184c30b01120c227dacfb50e293ef60db81b90c793e9617b84d31f493eee0698fb783c237ba382c7d10e0913fe34584ff1f6e1f3a7dccf81004d1c8e391870f8fb61c3a7dbc7d10ef93ed63ed87029f070acc383c68b1f061c1a330c63f0cc13ece06982c48f6f1edc31047578f861d5a36fc09906851b0e36186de8ecf1f6c3b34fb18326148a7d7c7530ebf1f6c3af4fad8d0e0ba417582ab04293eae3758fa98f861c1a7d3c021004614e27d2c18f00b2052a7d1c655092a034c2444f678c66189c7b34fa185ee1aa27cfc27904253e7613b821488b31f043e1877e889f113c03d84589f370034011837a9f3306c40d78f909f2f0ba47c88049035e09e410a451786ae145a7cac04b085a0d5c1ed467b8d5619ea7c9c0c30042075a176c68705e20bb27c8c68705d93e3e03b807b09cd3e3617a86a89f1701ec0458198872700e41c945758aea15fc31e4f8982ee03727c3c081010e009a7c2c68b0f123e0e3e187d29f0306c40d9863c9eff00e421683929efb00e43398657073536e621b808e9aa337046a8847d1b713dee32b86789ef3008c0654f77814a03120cfc4cf0819066e0cf807703353dd6323867a9ee71a1c5214f71812e3dbe198829c9edb09d42f94517809610b41e945058a2e143c35444e982da065c0cc86af0a0a1aa2272c4e901161392284c16d0a1210a42754f6b8c9e127c3304f6989a60be43544f6785ee3d9626986a889671a041e085cd09663d8e34587671ec31f6c3e64f5f8c7e197c2a287878f7e1f443c34f5d8d161bfc3d887d49eb7133c3544f598d020f0425b4f57888a11340474f5584fe07927a9c63f0c9e19827a8c1b504ee07b27a7c68109b2118c25943e78ba60f9a7a6c28f0baa08a232ec63f0cb9) (ReplayFast.packedGroup 6 0x436c5d385bd1762434c5d790b703fa2e7286dc08b0112020c03e86851f2a0f6c5d290d9804a0d140f685610715435e2b081e6a1ab0c4c14e50d3811602242be85f4a16f3f7408b8b97215a2e6407880df01160224041807d0d0a423c84c81eb172600940fd83db175e2e9c2be85bd1761409e2118fd498b32fa47ca8be683bf2f648508bd2822f03c406f817302e20544045808900fa1a1408b82bd193a07cc0f881df03c2317460090a1188601042f88ca3084616f40388c990daa3e541ed87bb192e0d1439b90269793022414e411782e23f7408b813583e6316208bcfdd02e62eb48428171174609a40b380f101be0544045808900fa1a1434390b700e21b443e486c5026a2cf45e48b65014e045c08d805300a20f7410e83d720ee2e9c5cc85bd212142e610e8296826b3f740b38b8f026a039c5b250b7808200f45cc90bf16794216342841b083e2e9c7ca8ba49ff305c40b38c9381c62f8a62ccc5d057a2e7250dc27320d503563428687217207cc0f890b717fe31648508c411ff201fc0428089011a09cc13a8c7919260af45d0908501aa0b5c010800d00460f6c63f81d10b7a0a4c83e8a1a9ff342846208263034e3fe45f08fed012e31e486982bd1741434e02080cf006a05a484280d502ba0b5c010801b001a023c20781d100e2087436c82050df71ddc37d4ff981ce038c5be909517412fee3438bfb187e01247fc50d1814a3e22866d0cd179d42860d790a0a19f0f6c6024f89806a3e22866c2d718a5432e01a80a521891cc63dd8730a19309bc60b50c7814a419206cc03501b143160b480d6a1871c8439c50c186420a7285fc0450d0e08cc10b50bd814a032285dc2750be142e660f90b78cb60b3285ad03500e142ce0158237216306bc0e84ff385ae01c47f980faa15f30fc16b8c5ca15b012438a50a18d0e01241188218979303848504bab97922eaa855c2d701f542a616b8204896b118c26c84b4a14f136458750a5806e423a84fc089213d428e02082048e2b1a1c38a50a181ce2e3a84fc07705394276049909ca13719c4167503f812e0a72808c751179b1c843674bbf805e0322366c6fb0eee1b325b3c097122709c414e47a1808a024c120903e8e2b06d413b821a89bb0bfc4f280bd12250bfe05d80bf1269037e3498bcd02fa1a4426e80df029225345df8b6681bf1c545e684dd01be3dca08ac4f109c9037e7ee80470d1a1a4c83e907f05f605f419f88f30d0a0bfc47a80df022a02240458173175a426c5cb81eb2022423c0f2856117322e4c01281a1142607141ed8207174e1bdc20d85f10f961e845d8509b9fba037c08a80770112011c346869320fa41fc17d817d067e1a4434286872136045c0a78bed0d1a1a4c83e907f05f605f419f909d84820a6a84dc0771fba2d94023800d02062fb44a68123167a090403141159fba037c346869320fa41fc17d817d067e23cc7e0802121322e5c08a8bed83e22e4a06fc68d0d2641f483f82fb02fa0cfc47982bd17da3f0401080df213309c40f250978cbe3f6e34587bf0fa21f3a5f6c089057a2fb406fc0df16e12fb6346869320fa41fc17d817d067e23cc0f58a130c8a23cc84782bd054e0a145f68b210392167c15881ff0deb1c243d886f497db1894319868f0ab2169c5424bcd89ba1c547b988f320fa41fc17d86930d221a14346868705fe2c1447b88f5179a0cfc5d98fdd171e0af45eb827103d6404484781e50ac22f645e98021004a068450981c5022e04644db8207029e022c03086f707b617c455787cb17d22fc41de87a18f4217a25e6c4dd0e2a23cc83e907f0d261a3c5e68b671fba059c7e0900116ca008459d82bd16fa2dc419881e504ee2ddc5f68b72979b1c54479907d20fe2f347ee81671f824004010800d1fb60cc407090849fb71a4c34780e1173a07cc0fb81fd172e2e4c5d78a8503ca09dc0f485a704a607525f6c253044226da5e6caf3179a034c0b48b8c979b23cc06d8af301a62e325dfca1301822b5226ec7151ee61a143438bbf008e3f7409a80a7022e3f0408d812f02a205cc26e80d315e5137659e8b8f175a00f4579907d0d0a0bfc58284d909ba3f6c0c34bc981ca03b45c74bab9756038c5f64bbf8e2a41f483f9095171a038c0728bbf17662f241988bbd03fa2f3433882cca12b00d405280d8a12709d483950918be22ec2847c2711f91116622c84fca11b07dc5da47158e2a3dca08ac0470d0a1a1c08c81150d261a44010800d014e0744120814e86130c2460d47698fa21da2845c3a508a51c561538a130c8a19f416d87150fb61c0c50982b3017e2b523e0c7c30f81422636c8070a10f2f047ee8ba2a10b2e847ee8bbe8eab1f443aa50838c8a0a94159508187b6326283ec31320fa3dca83fc687143641f617e8a56a0f70a941585079993210746515077808e1a1c10c8217004202247e0507582ce40027eec16f1fb904d602386850d0e029c09a8116a02702448095073885617c2838cbbb0b7a2f12826c1db209a07cc60f506f886e17c2836c42b011d415620f841b20a941ae0b88310a0d30a042f84fd780ee01f47eb5067a0ce41a459d811d167d41a6091811f16cd419e5b58bb302422d02826d04d20c70a0434383110502418a832c03502ea0352831c08b0be1418620785f0a0bb05445ec815302aa2eec7ee8b98a09b0a1482e4fd19fa2)) (q (ReplayFast.packedGroup 6 0x32fa88ccc9d02ee2e8a88bc6d100e144567f08c9892c70c5416b8962a21f437460051059ff2097c62146b7811602242f886b6a1d731cc2bd8c6494670b5c5194fdf8d0a106c20f8c991f2a325a35bc6b702ea3f7c82ad05504d609b46115055987a09a46514fdf8d6e05a40ba9055011201f43438fdf187a2fc46518cd121d6314c10d81af03e2304a875c117179e00fc0a88fd500e21b4c3e586f70dca022c03b807d0d0a0b5c0d38205043a3f6407d80ff000612bc65f8f9507ae32e41ee903716be3f8435d8cc69fbf1adc0ba9055022e1a147ef8c37193a2f2c8758c4f05ae441420e84211207240c65e5105a1d6313c0d38117179600fc0a8808b00fa1a1403886d30daa1f2c3dd86f70e6e082c2de8cbd1f2a0f6c6588345204543ae044807d0d0e086c848c1af03e230327efc6b702d205d40a886930d0a1a3421190eb067e3f7c882803f00e21b543dd8737212244545eb8c231856443c60d5115811207cc889c1f117f5443e18a84af149d441608b90fc9fbf43ac08b8fdf21fb2edc0f98bbca1d7108c08b8151011601f434290eb01be2edc87e9015177641c403885bd1f2a0f6c36a904717860d143dd8737071543f608b8bb5a14207c45da50eb8d6e05a47ef90eb17ae07c40ef50eb8846054401f80710daa1eec39b8fdf21221b5c3d187750da21f2436286b702d2045c044807d0d0e441488790fd095e312410b90bf043a43ac5ab50fd8d6e05a40a8808b00ee138427884f509ee444c6238c4d21fa312a889c11701121a4c3488685217e42840a58945023e44460f88b42a21f1a4c34886851856305c25790bf02962d1c08f8944a20b108c0a8803f00e21b543dd87371fbe424436b87a30eea1b4c3e5873d0d6e05d434286330c5619f434383850b2644145978c23185612bc1a583cd1472138c580852b0b6a0b54886c48308fe3d82882c42302a200fc03886d10f921b14044807d0d0e15c48828217217e428410e81f121d62d0a882c685189212bc58050918116022403e86850d0e0eec1ed8025068a086c60b902320413f7e2118151007e01c436a87bb0e6e1b443e486c50d6e05a40ba808b00fa1a14319862b21223e541eb83db0b260f741a2910508763f84886910f20462d5408f8fdea21f00fc5a3811f00a5441603e808b0d0a1adc0ba81690846054401f807121220f6c1a28f950daa1eec39b9105221b2f5c8118be6a20b415435b81690d1a1a4428f807d0d0a022c0ba842302a200fc03886d70f461c7c84883d707ba1b443e4874b0d8a1a1c88282d70602290451d818309ee3f7c2b88c2ea20b326c27b843ea1231a1415f910b19310afe342867d0d0e0b5c51c8a43095e12b42dd85b718562cdc15cc2bf05723d825f6c6850d0e2fb45f150858b7a28da5f6cbe905ae16f42578a368d6f1adc044807d0d0e2e5c8428b99043606bc5f650858d6e022c04490910d6e2e5c1319055175a421408b8b8d0d0a44145d3910b895e44262de8b04a20b045c5c6803f02a2022c03e86851f2a0f6c5d283450ae240b282ac6b702ee2e5c0f086b702ee2e5c0f98b9d21e6045c5c68179174607c45c990a117320b5c82a803f04d205443439109220a2902884cbb10d0a18cc3158687041628fc37b85930f963e543698ba7083a01c2882c6850c6618ac5d885930b7a3e545d35055811201f434381a1034e086c5cc46b7a0aa0af435b4c598d0a10742108c5897ff31048508bfe8d6f415407186b717c607cc63c8c5d06624412860c5bd18851ade04480e320aa1adc03b808903e62f848608bdca20f05b40bc8be2a20b01dc044829d18b91ed63e887b50c41440e0d382d72203087410250ff979605b45d950fd8746115a82ac0e3022e022c044807d0d0a1a1c5db8bd70d6e05b46118c3720aa43ec2578c2b1f2a0f6c6148025090a086c60b82d7146143ee342868705fa28e287cc685149d41560718bd701121adc6118117176e1a1c82a8c1705ae43de0698a30a0ab038c5eb816d186e022408b8bb7011601f43428687043600940d783db17ea30ac2578a4f183e0cc482a50f5869e0dea879c08b011217c2878c3fb00c943b62b085f4a1d7047c02850e398a642846094ff984ca096c62e4ccf8116022420c841d196233445d7c5870be9045e5d78173022e30dc86e8c0d215a313c07880df01160224041807d0d0a07ec0f28ccf004a434c1ed8cd10b7a32f25d7cbaf022e059c7fc80e317ad41560fb8c1aa01b1a1482a4ff9811602247fc84230be23f527fccbaf1ff243b480687370f761b54856815121d607ec8718c510086434c03890ef84da314a875d00d0e6e1eec36a815121d543b680687370f761b540b8815121ba42dc60090eb8082099403850e9811601f43428c051f2a0f6c60190e7868a43962428388a16f42b486e8bf6a01b42dc87141ed81160224041807d0d0a32647ca83db192e00941a28485201a07b2871cbaf02ce022c044808300fa1a140f2802507b6038c5f450e185fa437e2428a30a16f42b45d780f101be022404190b70b7a43745fb81fb03d631442b085832052311a86ec08901063f2285bd0b7175d3f2e04480831f9542de044808303ca07ac0d68561205232d465c8c130b0607ec66a4cb58b0e434c60181fb19692ebe08b80f101be05cc0b88fdd02a22e5c5d18bad215a42145cc804104ca01c436a87bb0e6e) (ReplayFast.packedGroup 6 0x1a3c8478be5226244dc8998c0d043a3f5c5a990b70811303608b86b7215a40541028209034a304c60685bd21d12f9604180890d6e0b048798117215a405483f8151219e01c45c781c3211e01dc349868f009a09545f2818d052d2f9608b86b7215a405483f815121e6433c0388b8f03861b5c3d1871f03360c4c1804bd38d0e2e6486f8c4e971f41fc87986b701160224041807d0d0a443c5c0d08d07b5070e05181170d6e42b480a907f02a243cc86780710dae1e8c3ba81c318962f645c090e7189e13dc27041c38386045c35b90ad202a41fc0a890f3219e01c436987cb0dee1b94160807701120b5c07d8001040a087414d4b818146045c35b90ad202a41fc0a890f3219e01c436887c90e96022c03e868518962f648738c4f095e13dc624843f16d70f741eb41c3822e1adc856901520fe054487990cf00e21b4c3e586f70dca01dc044808300fa046c0e18b6b20ce2e3c16b91290202000404f8205170208740168062971f2f6408e8b7296d7070c08b86b7215a405483f815121e6433c03886d30f961b945b582d70202000c8954b6b8236028c08b86b7215a405483f815121e6433c03886d10f921d2c03b807d18962f6408f8b49005201941ee8181087d070e05186910d1a2f9428f8177038644d45c780e116d5070e051868d0d222f9428f81770d6e42b408b901521e6433c83f815100e21b4c3e586f701ee070c7bb811b17a544ee1ee843ea27316dc2dd82ba97cb1a142728be4a26b04740718b6497a7045c35b90ad202a44dc0718b4117b244d45e9513797322cf45c991359fae44060d291009eef047c5ec8bd3034a088c1024be5822e028c07b811b05f605ec5f2811d023e44d48988f76a26b1a1c5c38b89147713dc51d5133811601dc03e868507ae01945ab84af16b544c635b90ad21e6433c83f8117202a05440448083006200a48948b5297cb1adc85690f3219e0bec83f8117202a05440458089010601f43428bf117b22fbc8948bed17ca42de1a883da8387437435b40a3822e1adc856901520fe054487990cf00e21b5c3d187750da61f2c39e86e50d0a19f434390b7221e44c46298b3118920d2c86c8bd921de070c8738c4f095e0f3451c80fd09c616e42da82d5014643c62418f6083870d2c36987cb0e7a1ad436887c90e5a41fc16081170d6e42b480a807700fa046c08e87a116e62fdc01490f100ca31141ee83c706d203d40e18006a26343cc85b910f022e1adc856901520fe054486780710da61f2c37b82d72266081410e9130a2671adc044808303420792898c2c1225f01dc896c089053544ae08b86b7215a405483f815121e6433c03886d50f761cdc0448083224d44a603886d50f761cdc1a39127871644962b081eaa2470c4c14b5121801e079a88fcbad17122d6c050812101f544763428687147228c42578485174d443e35b90ad022e442e06f9071179d43fe2de83cca1e301dc03e90f0a1cf1adc85690e6a1df1adc8568bd9022e2eec34986911692052c08f90db189e439e0bb90e181c62e6286dc685095e251286cc15102d205b45cc8c4f090a12bc27150cf84ca43ba85bc08b00fa1a141ed8025219d423636a87bb0e6e436283fd0f30842107c668816d02ee2fc40718bb0a0fb0f6c6244fcba20e32740b58bee991740246454741a0122e82160c2c10e8231740b581751f962f7248cc11f12311d0635b90ad058230fc08b8bbd05ae022c04486850d0e1d046328f9518ce2ebc63b8fd58b7a290a62cc26505ae000c0028101078a082a3a0c11705822ef435b90ad187e0b5c0458089010601f43a08bdd18b231bc0bb8fcb81c62e7262cd0ad187e0b5c3428687147212bc6338bb387b600940f247418d0e05a40b68b9d21be31ba160c08b011217c483f81170d6e42b480a868503b64414885907f0e820b04312c41d0c490b0608b86b7215a40540ed910502a201c436b87a30e3e0b041808bb303ee42da5d9c1170d6e0b5c86e908c8e831adc0fb8fca85831adc85681db220a41fc08b901502a2022c03e8685221e0b045e78bf1219a05a40b68bb119a202847ea80710da61b543e587bb0dca1cdc08084af197e3e541ed90e719710b0608b86b720fe076c8569105221e40540a8808b00fa1a1483e87410b6e16f42dd862500e21b543dd873705822ecc87f8bc502d23e541ed8b8d21ce2f0a312c68518b2108c88e42c185ae1a1c3428a3920fe045c35b90ad202a054433e80710daa1eec39b862521b605a416082bb08c628c286dd0ad0d261a3c34390dd17a6093c10f896c85831adc86d8ba685770b0415d8f608c4b022c03e86250d0a18cc34786870c822cdc51e90dd07ae0f6c1b7855c8e8340540a8867d0d0e2f645dd8b310e8205a40b680711732313c36986d70f961e8c3728775090e43848104487814212bc2dc85b50202138c16a848709023d8288ec42102da240a88dcf951979443e85690150d0a442e8838be31782328c6218c9d02d22e8c88581ed82a23f7c03886d50f761cdc0f650818d6e42b46218117202a022c03e8685034a001c10383450b7a420283fc2910d6e022c04485f103b61a34349817d067e0a3485681170d1e1a1c887907f179e314c4b1824f035a433e35b80890106079283fc6b701160224041807d0d0a07dc0f290b720fe00940d685bd219d443e35b81f7221d40c68188cb90832))) (q (q (ReplayFast.packedGroup 6 0x22c342868702362f8416084f51f2a1b6e5c4907889eb32e45f39031082e047c82842c182362f84879808901161adc05183bd02f20f0c0bb806f0582045c856901502a201dc34280710da61f2c37286f70e7a1b6c27a8f951742028408082d719252e865d18ba71707316487f44f5992e0b5c5c143bd8d6e42b41de90f30112022c05183c31f9a099c1608451a01231021ded0f30d6e0b04051874100de045c856901502a201c41de900902ea2e821dec6d70f461dd436987cb0e7a1bdc372901502a2022c03b8685077a03fc07e800308a20b5c64b8ca31f2a43fc64c44518dae1e8c3ba86d30f961cf4623902117b2313c1e383dd09c213c427b84f5189631341d18450877b054403b807d0d0a046c1de86db171e325c5f18f95023a047c64c8b7f16a216f401483cb07ba01925c7c6850d0e2e2616b8a388db72fc46518fd905ae0874080800104090ef65ec8c4f030213820f6c6db00e101be05186b7215a022c044808300fa1a14037816902d605b40bd80f321e607b47ca83bd14460b5c33e8b3d197a2cdc25691391ee52cf616b8add8d0e3f52511cbad095e2e9a1deccd1095e070a0f6c685196212bc5d98caa80df028c35b808b01121a140f6817902ee0f0c03786f91f2a2ebc51180e30779288e5d8841d174d1be60bb8adc87870f0c1328267192e2ebc65143c3a15a310c6238baf219d01be03781ed02ee05e405181170d6e42b480a81510116022434280710da61f2c37286f707863e545d786250df203ec00080a1041640645d846f983da18940bc84d705ae3ddc5f146258d6e42b48738bd887872e946238c97014242aa037c1ed02ee2cf4879806f077b18945f8406f8d6e42b40518b8f0582045c80a808b00ee047c0378417083a41445c4406f823e01bc07a80f70d0e070c7ec8b5f08220f0c1de821d0482331c51182091826403c37c87bb0d712e3e810841d18a52cf60f681790d6e42b45c78b3d16cb433c8404b3d83da2e3c07b811b01460b0408b86b7215a40540a8807700fa1a1403886d30f961b9437b873d17c22e0c7ca8b3d17e2441c5f48c590b7a0f2410483dd009e08740348b40967b03dc08d81770582045c35b90ad202a047408f80e316ca2cf43d091369707046c5f3811d023e2e0c5aa87a11fae44046014be18d6e42b405182c10112020c623902121de1e845fb81fb03d6160c6284b8f8236028c16086b7011602242fa8baf17ce047c5aa87a1196907b60f68b8f175a038c5f74b8f83da1a142578add1f2a2fa45c4c0e3174d2b760518be701c62e920f6c6b701461d0485680f3022e40540a8817502f60b5c132807103da1b4c3e586e50dee03ec0008205043a045c35b90ad202a054403886d70f461c7c16080770112448c18047418116022434285f1204e32c4667911a83db046c35b90ad014603cc0ba817b04ca0b5c08b901502a21a1403886d30dae1f2c3d186f70e3e43cc0f68cb119a22fbc7ca811d023e32f45c48b5b0b7a3f5c10e820883db05ec13282d70d0a12bc0e1830102fe2f9c7ca8bec83871a147e9417b8d0a325c64e8f95095e3262079d021095e313a051c1170d6e42b480a815121e641fc0518bcf17762e3c133807081471a140bd80f30d0e28e40f680a3038605e488380e31745070e0bd81ed20fe43cc08b86b7215a40540a881c320ce01c20e1cbe102f707b405190f30d6e42b4342817d02d63f2c6218ca303862e8c2428c990b7a12bc56e40f381e607b4051907f21e6045c35b90ad202a05447f4874100e24234342817b181a3f323a0c1ed01460b0408b86b7215a40540a886d30f961b9407e80a10e822e8a7f4c1ed014641fc87981170d6e42b480a81511fd201c4833908d82f2420662182671945419e35b90ad022e05ec7e6826721c22f627f4c0a317c2135c0bc91071eef038c88c4be183da0b0408b817b20122f8407181ed20fe1adc0458089010601f43428bad095e2e045d341ed814641fc87981170d6e42b480a8151019e05d488c8c431946099c03886d30f961cf40e18fe91931070e08b86b7215a405483f8151014643cc6518c4304ce01c40458089010601f43428b8081e7028c87981170d6e42b480a868501ee03cc0e1817d02d205ac7e58ba31886328c242826715ba16f40f64c0d84ce2f965cc8c4f17a7121456f41c3838605d4160900917432f840718ba08387046c051907f21e60b0408b86b7215a40540a88c4319462f8c133811d023e01c45bf8b510da61e847eb87cb1802087435a86f72101028e83f90f30582045c35b90ad202a054404190cf00e21b4c36a86d70f961eec3d186e50dee1cdc3ba8b8f038605a40b68b5301462f9407d8bd30002027c050820516ca087484790131726088c59e4be582da05a435b90ad011601f434282d721b22e646278c49090a0f6c1a2838896a71a143438a3905ae2e64627848509c5028e08d81170d6e42b480a907f02a243cc8678071171e070c0b6816901461b543dd87370da61f2c37b86e50582020c07b8bd316a62f948478f7720ce08741028c0d034a2e4a833c08b00ee01f434886850d1e018c0348011005a0f6c2014f778d0e447c86f8b3c97cb1a1c0268121223e437c5b24b53810602240a886b7022e42b480a82c120fe43cc8678071171e070c0b4816d17a644a405186d50f761cdc36987cb0dee022c03e86910d0a) (ReplayFast.packedGroup 6 0x1a1c2068061166e252a1a6c6bb069a314a15dc2b900961aec813815f007e1a1415d8037215a03cc86780711fae10945c04fd7a15a433c02584ad0d0a312c7fb807b1fad3fde8568c4b204e00fc0af90cf00e21b5c3d1871f18a63fdc4a6907fa15a433c86a83009fef42b4813803f02be433c03886d90eee1e9436a87bb0e6e314c598867d05aa0b042b081ea929b17f461f41eb806e07aa160c2c10bd10aee35d82fb20aa18ac34282b91f2a18cc2c9804b204e057c01f868700e21b443e486c505760d3410b821b004a06bc1ec894d166f03dc511ca430bce29024a6c3dd043a01c436887c90d8a18ac319859300ae258c030894b929a179c4a54963a2222d1a1a6c6bb204e00fc0af82fb20aa01c436a87bb0e6e18ac34282b91f2a18cc2c984ad0cfa1a1c0798b31182e15c45928a4105aa0b062e482bf87160e341a690f08577012c01f806f0d0a1a1c62982170436087401283d907ba3fdc02a8b5e857312bc15c907f095e0afc62482b9010a1aec65f8b37095a01bc33e868705ae290c2db85bb0576036c51142bf857212bc1378c6700fe1c5460642b9857212bc0378687057e0b045f08c490d0e0b5c4328861011e026c4b142c1895e0afc62482b900de1a1c5f084271956021c16b80db05811b6e03d829c857f12bc5d042b98d7612bc15c86db18920afc83fcc9904fa09cc64942bf895e32ec65f82bf04e242aa15fc4af057e32fa36dccbb197e09bc85542b9895e1aec65f84ad204e057c01f806f0d0e1b6c5d08c4904ce01c436987cb0dee0ae401b8be1197632fc34382d710ca023c83f8097215717f4633507f99761a4434686870a3e28ec5f442b980de1a1c5f08c2b034e099c59b803f0cfa0b5c102820b0b9e16ec15c4ba18d0e2e8236dc4af0d7632fc813815f007e01bc343807b08720e1436d8c4904ce01c436b87a30e3e41fc188817aa0ff12bc65f82671976057c16b8301062617f414e8c668db7020425786870db51aee35d907f21562fba83fc6bb215641cc35d907f215709d413f8c6f212307cc61b507fa0fe17c2846c41106960e2a83fc6bb197a330483f8c9d210301bc7f3507f8d7610d4658834b0102104401f815d1826313c13280710daa1eec39b907d8716419e2b085ec98271a1c38a8c128d771aec13f827504b2023403f84af02be00fc3428fd91f2a0f6c1a285eb0ac23f2c81bc41f2059403e61f8fe983e6305a7ecc27f04ea324a7ebc3d707b60f741a28bb29fab30bc7e9c1f318d53f2e6148f7383e63192649cc67181b07cc61546bb8be21aec257806f0d0e10c45f0c31119311aee83986ba96af1a1c024821b002e303235dcbef17c209945ab84af02be1aec01f8a231976028420a80710da61b543e587bb0dca1bdc39b80fb0be232ec20a8081010e01ec21a8cab1eee3dcc1024be1895e1a146498be1009610c400c83da96af41cc7e5496398ce312417d86930d1a1a3c3438099012a2fa419f8b5704a608844b14c0d8d261a3c3438049042e086c04781af18193f2e01a86bb17c209945f785f1007e12bc65d815f082a01c436a87bb0e6e1b4c3e586f70dca00d4037808100f610d46558f77040a3dcc07d809d01ad3dde0d08005034e0e2c86b8c2a9ee7046c348868f043a3dcc0318069005a100a7b9c6910d1e1a1c2048b57009e28925f0c4af19262fdc5f0902099271a1c6248ba180921b6e38a86da8d771aec5d08281192632725d0c06f0d0e324c1888c9c8d7703dc07c803f17421aec21d8f7304b209d4140827b022e310c7ef8c5d044242d40284ccf8032023a35dcba1007e1a44342868f199e012c21883d707b60f741a28351081a01347b982590502045c35d817a9ee72fbc667cba1095e01bc3438c99196b0a041884ba1895e1a1434382d71742005c0098019010a021c10d907c99271a1c16b8c4f00921c5413d8c138436424461b4bef886217c25d0c4af0d0e0b5c5d080f300921c5413d821b035e2fdc5f74c0d812a095a5fbc687009209ec10d80250d0a10c41ed4bef8d6e30aa5d0c2d7095e03dc07c803f00de1a1420f8bef174210ec04c842b17da3124051804b07ae023c1ee805304b242d25d0c4af00de1a44342868f0e82012c21883d707b60f74012834506a210345d080911766023c13d8c4a97df107c257803f0d0a2f8421d842b17da31245ec80a300960f5c1ee903704b217c25f6c42b17cb09ec2f84be1895e01bc34886850d1e1a1c3a0804b08620f5c1ed83dd004a0d141a8840d009a2e845d980a304f6086a5d9c03f0d752e86343825904be023c10d8093187d1d063438c4900921c5413d86db843630ac0d786b783e23012312c51308ad0ef63428be48583447465e4117993a326c5a884af2229028e6278b49189612bc7f08c4880df1adc08b808b01121a14051806f17863e545d7910e80df028c08b86b7215a40540a8808b011201bc160816902d605b41e1874100e21b4c36b87cb0f461b9437b873d0eea18945d786850c4a3e5436d83bd1742028408082d70df3442464c43bd97620ef465146db8d0a19f45988c4320422e646278c53090e2c12312cba5188e325c1dec0a105ae0402160c06f0146045c35b90ad202a054404580890d0a1a1c1de817902ee0f0c87982c10df23e543128bb30dca1f2c36986db00e12ece07e80ff01420b5c5d142c1a1e60ef40bc806f0146)) (q (ReplayFast.packedGroup 6 0x52c13a8bd9067e047c61f8315123d17de342806f1fe90efe051806f022e17dc1df826d02ba028c01f806f0d0a01c436a87bb0e6e288c8568c490db228ee8568b33085228ec4a6c94d18952cce0379024947709c485680370852312c892908c94470efc136815d01461bc40798a2314750c2e1858caa9477028c51d8b2d80de1a141858c28947701bc342830b1ee5288e136815d192603d601f806f0d0a03d460d885d12c70234277485d80921a1c82c40f580e21b543dd873700de1a142b8908d09de10a47e940f3809200fc03880a300de1a1c13790a1057e085c10d821d034203cc81c8cab0da61f2c35a86d10f921b1401f80f516a903ce01f80710da61f2c35a86d10f921b1442e81f1185603cc5a3485d8da61f2c35a86d10f921b1401f8c05168603ce1a580f300a11bc6136803f02ba01c436a87bb0e6e01bc3428c49182e1aec36cc30b188d1aee03786850ae24234625842909dd0efe0518117077d17de81c9030877f314c0248715187a3f1c184cc5300921c5461e81f121c50ae620c841318922fb465d417b84be09a460d41178d0a01bc21b84ee81471aec051811702f60d3464e82b906110d3601f815d05ae334413386851f2a32c4210804b00e21b443e486c5069a31bc2fe8cc11fc210941808b5a869b1a147ca8cd11962108413380710daa1eec39b834d006e1b5c3d1871f04e2449c138804b0d0a0d141ed807b20fd0d366688cb100de18cc3158687186e164c2b8885d057a036c5d6417b8146045c627804b0e2a30dc0bd804b04de304a15fc26f217d045e35d80a3197a045c64e82bf061330dc64581da857f028c15ccc8b02f5045e35d80a319a2045c8568b3d189d045e35d80a319a2107401f815d04da01c436987cb0dee30dc08b8c4f0b7a0b5c0d3820a822f028c61b86bb19a2107401f815d04da01c408b817b83e631ba08bc0490da61f2c35a86d10f921b14051803f0d0e09bc85f821704362d6c10e81a101eb015402883bf01e703d400340a381461aec15c80f3057e0864133804b204e057c01f868500e21b443e486c502f6076c62e85fd19360d3408b430184420c220bdc6bb204e00fc0af80a3057203cc15f821904ce01c436a87bb0e6e1b443e4874b00de09c415d817b060201bc15d86851f2a1a443468687148628ec2b5c5e7095b012c3428a2282f701bc13882bb007e057c13384ad01ee0b640bd830199364024642417b84e201c436887c90de21a147ca806f176609c40bd82c18ade15ac33e85e70bee3d843218ad482f701c436887c90de21b543dd87370db21ddc3d2867d02f60b041c68313166a13640c38fed16590afe0af803f05ae012c34282bf011a0f6c1a2802504e209941008f95204e1a4c347868700e2258c36886d50dae1f243dd87a30e961cdc38f8b3306022dac7f0825312da328c1c5828f18c9328e01b856103d10afe132803704021a14025902700de1a1c03886d10daa1b5c3e487bb0f461d2c39b871f057e258c1808b3316d610941eb808f0892287a5b5c29118d52cce3438a430d0a3e5402590270bce17f46328a2387160e341a284d922760f624b1d02704ca01c436b87a30e3e31dc1488300869b0884212830996d6015215fd02700e21b5c3d1871f06020c4c01b86930d1e0a74049908f04aa0a620bdc0710daa1eec39b804b0d0a0e2c1a286db07b503ce35d82b901460afc079821900961a1404683db068a09647ca902702be00fc03886d50f761cdc0bd82731f9640dc2b8830882f71aec10c817b2046308a079c6851f2a0b5c31586330b261a1c511862b0c66164c0798c3c857f028c35d89630c561a1415c8f950c66164c1a68fcb204e00fc0af821904ce01c436c87770f4a1b543dd8737095a19f43438ca30ae229042f481f30b920b6459982be9947308c184c309183d0d3635d90270146258c10c862b0d0a0ae47ca86330b2601bc34382bb19460d345114a3b992e3fb45f3851f14750d3601f815f04ce01c425680f705b2333c1a64c7d992e0c341908c7c999f1b443e486f100de333c5d9cc9717663fb427b8be6869b01bc3438c23069a0c32667c6d90eee1e9436a87bb0e6e099c037867d0d0e15c4160831116690aee02586850575328e03786870622326a5d9c687192e0c347f68313030e2f9a4b1c6bb0c561a1415c8f950c66164c051868705ae288c4b14b3786a2024c2064963987a18ac3428f950c66164c07942bb884a026c66783da81e71a1c0f08a40814701bc34380a301e642b48018c4281e7028c07982bb04f209bc4a5cc230e5b07cc62e42bb81e61aec0518219057201bc34382bb20aa0984135830d18360d361908c1e85771a140258687043600941ec83dd07b610940d78217043a18ac7ca86330b26409c0af803f00e21b443e486c500aa258c1fb894a84333f3465140f38146310c84080a3188609cc80740a38572012c35d902702be00fc34986850d1e0aec046825907ae0f6c1ee802500220d141a88219215a09c40798c45187e2ecc0518071009a1b4412987c90d8a1cb402a83691fa214ec0ea42198572012c34282bb011a0f6c01282590d0e0d341378219043a1aec315868505723e54319859300960f6c1a883d7204e057c3438fcf12963f8459b8a229faf13645184b37807e01c436887c90d8a012c34283d707ba03dc02b8b4703e62d324a5c6910d1e) (ReplayFast.packedGroup 6 0xb5c1c34a3382ba103c0468081007e1a1c2188435195630a413480710da21b4c3e487cb0d8a1b9437b873d143a0f1c62c8c47057e085c5aa821d00a92876134807b010200fc1ee83df07c232945aa82bf005a311c88180668d8f057401f8c59070f311c0f890a11805037605186850c6618ac1c286c72176164c06e8c23144a086206ec6c72176415420980a3007e01bc342815d00e21b5436b87bb0f461cdc3ba87391466025c1c3804b07b60064011808f04de03745a943878daa1eec39b86d30f961cf431583850c66164c20980a3007e0e1c1c58a1d209615c41e38af7a1fe0f8460b82bf168d287636a87bb0e6e104c051862b070a18cc2c9838707161b4c3e5873d007e1a143438cd1197e30f41848479078e15a416b8ccd07be335450e83ad19510e1e3428387160128ce209838521761b543dd87370e721b4c3e5873d0dca057431586330b26028c3428a3315ee012c1ed834520860e2a57bc43b0d1a1a4428f8413070a028c01f8af70716412c2f383cc946710ec34686910a3e028c342868719a22fc418484f714652bde051803f0d0a000c1a5838701fa2fa40c08af68e730e141c4838d068a0d2c0d4904b197d1b1e1c280a30d0a18cc31586c7193a308c0af873915bb0864521c593144b15c45804739811a104c051803f086232641a5873920ce423239cc7350e6e1f2c3dd873d0daa0f1c03883e104c62d4415f8c428d8f104c1c2843b007e01bc0ae86c720aa10e403887390e8200fc0ae80710dae1e8c3ba808d0102028c5a98c13214212145c981f1172d1ce636a87bb0e6e1b4c3e586e50da21f243a5815d00f6020420980a3007e01bc3428389071a0d1400183d9020203f41ee82d7023610fc18484f1030215c40cc8bd68d8f057404680870102104c01f806f0d0e1ce4363807104ca09a461b8c17090a086c5cb894d8042035a3a0c08701b51ce6218815d011a0204209803f0d0e2534038826504d21d0460b834b057e085c1c48b47043a1ce41f08bcd00a9253636986d50f961eec37287370d760e22363c431011a104c36986d50f961eec372873720fa1aee0ae80a3007e000c1a5810105ae1d02079d0690431028e051868500de03cc27744518d0a326c2848be2861b1a1c0a9831117c50b6634285091fda326a0d4c68501eb012c1ed40f38352028c2198437043203cc59a80f5058317f463240f580de023434381a9014610cc63e80f38352028c21b842901e6326c07a8c6b03b603e60f98c2e81eb01bc04686870352028c21480f319360c341908c8481e706a40518437043203d407981db0bfa3172079c0a3086e03d40d4821901e6099c217840f007e1a1c64985bd058201c407c8a4285831b543dd873708a2423207ac1a9014610bc07a8c99201231fa07ac0f50352028c21b821915ba03ca07ac0a3085e02340d4806f0d0e2f84207803f0352028c21b821901e6099c07c80710daa1eec39b82d909620b0484640f3814610dc0d480f301ea42b40ed8c4281eb028c21b842901e606a410c842f0866103c319862b0b26253407a80f9206611462b885fd183503d60d580f5215506ae130826b183503ce0d480f3215a114462140f38352028c21b8219085e10cc214840f007e18cc31585930d8e06ac51280f3057e310c60b8fed04d61aec82e86be81e706a45a880f31fda054c5a04a258d221a3c02683e108121a1c51246c78352028c207808d007e01bc34380f901ee2d0c36380f3057e310c1868321188103ce0d480a3086e0864217840f169203cc5a34b438352028c21b8219085e103c6248c2b01e709ac07946c787c2014c36387cb0e9a045259ed03917cd2cd62148433195d28fe01b8271011d285e5ac82bf189524660258685085e01bc27583d705ae080417d86930d1a1a3c34390bb1faa3f84284844704a60cfc48c8965051e285a48cc6930d2203c40a58687169a24645ee41a98d0a028c0378ff50351288e025868507b60d4400c83d70d1e09c415d808f0126067a0d4c0a300de1a140d4840f09dd0efe13f8bae86170e1420c8413206232ec7ec907283530efc051806f0d0a06a45118b3d0615288e0d480a300de1a142b784ee923f09c42f8485f83e607d4875456f886610dc65c41a9814601bc34284ef077e099401f815d00e21b4c3e586f710be2cf40d480370daa1eec39b82d7014602342148cbb1eee081410e90ab041701ec104c08d053506a642f85e5070a0efc132803f02ba01c436987cb0e7a1bdc37282d70c6618ac2c981a90357412c81941a98bca18ac1c286330b260b5c132815d007e19f434384b118b216f41e4820b147e08242ed81a7035606a42b78b2f1ec1217e051891f10be32fc21b896384fe17c242fc0a300de1a144b1885e923f247c5118c92923f028c59a827110be41bc65f485f806e0efc132803f02ba01c436a87bb0e6e1b4c3e586f70da21f243a582d7014601bc3428687123e423408a856107ba0f041f0912110be0824277821d00f610dc0338b5e966b028c5118cbf086e42ea511c3bf04ca00fc0ae80710da61f2c37b86d10f921d2c16b80a3123e01bc34281150782082c27781a7086e30f248fc06f0d0a13bc2fbc429086e331a08ac685022a10fa1dfc0a30bee0efa36cc04b0d0a10bc03784eb07ae0eec17d80f10d261a4434690210842104c6298c4b1fc22fbc28484471692)))) (q (q (q (ReplayFast.packedGroup 6 0x310c10c894d1932012c5c04af7890e03741388037014601bc3428af7012e2cbe46c808e95ef1b5c3d1877501ba42b405186850d0e28e427082d709ee2f62519c487123f247c06e448781ba09c403786870622121a4a6c34b21fd1bc634286871471121e4a6848702ba290c2198c96890f253406e90ad0de2028c34284870df3310c64b82191f2a1be2243c0dd215a1bc45b2803f00e21b5c3d187750da61f2c372894d00f6028c03786850d0e2cbc2438b89189e10cc6234487a15a00dc01f86850cfa1a1c51c8b0509c20b5c27884f720422cc42438bd91732035c0cc809d209d253606e806f146605740ad894d174528ce06e90ad0de22d94051803f00e22bdc36987cb0e7a2cd464e8219085e32641a58a32966b037485686f116ca00fc03886d50f761cdc36987cb0dca2bdc1388037014628ec16b81010006449a51dd0ad189e10bc36a87bb0e6e42b41848a3b18912bde37880dd014601bc57b894d0d0a2f4c5d14af7807e01c403d80a30d0a1a1c5c48af6960f00c40624af78dae1e8c3ba843b01ba09c405184e308fe3fda4a6c037129a4262378c0dd215a028c3428687086e10d452186f115bb325c5c48c46948705740af8c9c8de300fc378807114862b741328c7895bb03748568a4318811bc621886f0948710c421b807b01ba09c4856803f14861bc40388f6f17c609945ec4a438876037485680a3007e1a44346817d0a3e1bc40388a4309ee32741328c4e94871a1457d46f181ba09c435dd067070f1b543dd87370da61f2c372908d07161aec64c40dd81ba0456037900481bb037408a8c9b0136028c0378685070e42ec10c86f1192e00e47ca8c99142e023c1378b54942f1a1402490c111a51bc610c8c230d0a18cc315838514850e1e06e81151936308c05186850c6618ac213842b15ba325a08ac0a300de1a1408a840f09de0e1a27ac685081e01bc27580a301e21a4c3489031195e012c1eb8fe10a12111c0a584f5124d0e1e3428387204e3344210841d22362daa1c3c40f2175045608a80dd1666028c34286330c5610a421984370bee2cd45218c2e822b0374051806f0d0a1a1c08a8387185e026c51c88d511b2023c16b90c8870f057401f80dd022a42ec82a80710dae1e8c3ba86d30f961cf405186850d0e0e1c5c486851f2a0e1401c806f142e1bc4810826f1741285e6608c4f0e83026c1be46f18072057485d80a300de1a1446c84e10de2023c1378c4b09e2028c01f80d5078e0f7422a46f181e21a4c348809b0126025c50b8beb0296047c86d40d58d0a29dc01c86330c560d141cd858b0b520354583438781461a14319862b0b261bc45b5411581ba028c3428687022a41543a08387084e30bc51c82d7189642840f88c088e83057401f80710dae1e8c3ba80a30d0a18cc31583850b261d0461b8c2f187a28762718b0108f215946198a77075e30ea3a0c0a30d0a1bc651280a30d0a1a1c5c48308822b0234043815d01ba00fc0378431085610d465d8cc1185e32bc13480710daa1eec39b90672052036c5d440dd81ba04542078b32822b045461180dd00de1a1427780a3007e10cc21b842f192e086464c85710696423451986c78e6a1ade3e5873c822b04542078413082e104485d81c2822b03740378685022a13ba1bec04904de023a0efc04b07ad04560ae80dd014600fc2198437085e415403886d10da61f243e5874b0e7a077c6148c2b187a0d2c57b811483bf00fc0ae80710da61f2c39e86f70dca18ac21b86330866164c21780870146077c6558a1d0d8e0f1a0efc03f02ba01c436987cb0dca028c03786850d0e077c16b8101146a0274050857101ae2ec20efc03f02ba01c436a87bb0e6e0c2437885712142423435b40dd8876028c01f868501ba1d045a081df193a308c64b815f1f2a326485d9055043201c436987cb0dca1cf41be8a3296831a1420a84111205077e0ae874101ba028c01f806f0d0a1a1c85d905500e21b5c3d1877516d600e40ef8c371472236427082d709ee305c5eb826f012e023a0efc03f02ba01c434280a30d0e077c5c486851f2a1b5c3d187750da61f2c39e815d014600fc5a684e114ee13cc5a0826f174210f41e34b41a04231341e3839f07be31120efc6d30f961b940ae80a3007e01bc001810101fa07c416b811b17fe077c04b8b4096d71a14319862b1972164c8218b009687025c0cc474181ba028c01f8685010202342078741193a325c0af8f95086a326482a821900e21b443e486c516862d568848c4296871a1c15f821716a208741f08054946743fc1e38c4307c20afc5a8437d8d0a3e5464c80a3007e1a44347834500060d2407e8c9503ea07c408d8c9f18020e842a980330f4210241be4741881e0374051803f00de1a140ae8a3320aa01c436986d70f961e8c3728775070e3e545a18740969b32f462783c7057e0f845ad4b2f8da61f2c37b86e502ba00fc0e1830918b22d323a0c15d081e00fc342867d165e30dc6158c3d160a121c3a08b9696871a140518b43169a2c1453b83910bce2c025a6c6d30f961cf4372815d081e01ec04080a3007e070c18483c705ae0f741ef83e101fe32a45af811b005a01925a1c6d30f961b940ae807b014600fc0378003020203f40f882d702362ffc0ef8b418662065a0efc43b0d221a14346851f03be060457d438781461a143438c291472) (ReplayFast.packedGroup 6 0x1bc16a8c3d1852305c5968c2f084e0c3461b42c181e60b0437c80a30de10b0605180d501f20b043158633070a164c0a9803f20aa01c436b87a30eea03cc34282d5187a305c1a68b33143a30da1a6c08d10b90b560f980f2858318ac31983850b261a146178a25198d03e606a80f902a705740a98451148503e616080f901ba3fe407980a3007e1a1434380710da61f2c37286f703e6308c16b8859020203fc000811b040a0874110821f168e41045fa42c181e603e45f68fe881f303cc06a80f881e7035406e80a300de1a1463582c101e631dc0ed8c1b05aa31940d58427069a30fc2de81f518e60e9453a434d84f22d5a16ac1db183631dc34986850c6618ac3478687070a15c42c98aff146a07c416a82010b7a080c633899d1fc2094a16acc3f04f22fea079c2c105f6035406e8c6b0bca10ac07942c181aa037463580a3007e31740ae82d518ee09b403886d30dae1f2c3d186e50dee1cf43ba82c118ca06ac1a690ad170630fa1a6c42718ba31dc0ae80a300de2ccc6378487187e0c362708b5709e201e43428b05084e18cc31584570bce0e942c58b008583037462e815d05aa028c42b90ad05810b5606e8c5d02ba03546358bed05830d3461f40d581aa104c20b84111682045c0e141ab8d0a3ff206ac30d01aa3f342fe82d501ba0c3406a81db1f9a0b040d5803f00de306c1e1807102be16d681c8c6e878701bc34386d30f961cf41e19007187d0f0e3428f9518ce028c01f85bd21fe0d240fa8c6118e60e8453a40d581aa17f418685b5215a2d9401f80d50d76057403886d30f961bdc37280f1078516d606a830d12950f0e62990cd0b69035606e830d05aa028c3428c5d18ca31dc1e18f9500921c54633891f166631bc0ae803f04da01c436b87a30eea1b4c3e5873d061a028c270843d01aa0f1a48fc0dd00921c5460d8201011a444a186c06f0d0e32d416a80a30d0a1a1c18690ad12c610d456e430d85aa0c3403786851446247c16a830d1446037451982d9184528ce01f82d5061a097c03886d30f961bdc3728a3305ae16d2519c2d5061a288c2f8827b1fd1288e21a83bf83e630a2186c0dd18ca10d41df8c1b05b3217c2f542d581ba028c34286330c560e1418682d503b63f342c985fd144a306a16ac2d500de1a1448f830d144642b405180dd05b1288e06e830d0146215c4a5c5fd0b71215e1c2862b0c66164c3428c1b144a31da186c2d520d20b544b1806f0d0a247c06e803f061a3fe403886d30f961b9437b834d0b6a1be616b838783e6308a1a6c03f01ba3fe403886d30f961b9410080a300de1a1434390af10ae040404e80a101ae2e72186c0dd061a0d340bd825d18450d3618682d5007e01c47f48bf704f643b41c3430d81ba317461f8bf704f60c3216ac0dd01460d3485682d503b60f0c37c815d0d751be605180dd069a42b416a81db05b30f0c5b2803f00e21b4c3e586e50dee0b642da82d70d7717f410c45b5814600fc0808001051a08121e1c6850d0e42bc51c42d9987e17f462942d5811a01bc3438437078602340378687062210c404680dd007e0b64218834d215a023406e803f188630fc12f82d4869b0234037868706220d3406e80a3090e07cc5c78c22890f2e3c62e41aba0aa06ac7e6434d81ba02341a685b5090d16e60f98c3c8b6b17f47e74487a226306a1a6c08d00de1a1c21b834d07870c44521434d811a01bc34383110862023406e894b061b037401f817b05a90b667fc82d58d7601c206ec0a300de1a1406e8037215a09c416a840f05b20f0c2f89027090e086420e834d0619121e81380a300de1be423fd03909e90f0e16c840f04e20e1420c841f061a0aec85d9030861b1a146608cbb144613aa16cc40f0d0a104c20b84111682070c27583bf144632aa16ac0dd04e201bc1e182d502ba0c347f682d914850b5606e827100de1a1c18882d50786037413890ad006e028c03783090be2121c5c7847e890f326c10c809b05762bdc047447f8d0a312c1a6c09b165d0c261848b8f1936109c64b43099896109c62342d581ba09c4037868706220f0c06e8271215a028c01f806f061217c45b280710da61f2c39e847f169a00fc06e90ad04e20c242f88b6505a90c261e180dd215a00fc184848316ca01c41a68c9b085232721a6c6d30f961cf41e1848301ba42b4051803f14760d34214842f0bee253465d4483886e10ac66043098786037413890ad014600fc037848716ca01c436987cb0e7a0c2423fcc431936086415d894d19310c2601f82d580e2028c342868717121b5c3d187750786037413890ad014601bc342867d0d0e0c246258b3109c60aec51c8b05090611fc62482d50b7216d47b044878d0a1a1c2158c9b1712312a1e1c0dd04e201bc3428487078605741868fed123f13bc52143c38786037403782711fcd0f0e24380dd00de247c1e189631466327481c8c9695ef285c64c4a33a15a028c037868509de1be634286871962313c6688f9505ae421465e43c3807e121c06e8271123e0f0c03890ad01461a145198af70df1247e24380dd215a028c01f806f0d0a2cd448f8b6500e21b4c3e5873d169a310c10c8c9d129a13ac5118c98969b1b4c3e5873d01ba42b4037868509de0d36051803f19a2313c1a6894d19792cd624380dd04e242b401b80a3007e1a145198b6500e21b4c3e5873d15ee)) (q (ReplayFast.packedGroup 6 0x464010821b061a3e5461482bd17490c3600180df05a60c2c2de8056857f103c04680810006037c342868717862f3c7ca9071178a0afc10b8043167e087403883e1206a0152180c40f01460ae615c8ba6858303cc1608005010e045e3428687010201bc16a40058d0e0234040868500de0464010821b1fba000c06f8005085e045c0b08bb1174e076e2de8b98822f433c00180df022e0c041868571057a2ec208bc40f0146015e08b8c2a800b3f7431583850c66164c343808d01021a1403781190042086c86780231fd6046c21d840f0006037c06d843907b20f7418a81db077a010403886d10f921b143a5843f09ee1bc41018057000a179c5f8900116bd0c5661b82bd1759076e867800301be076c180804100e21b4436a87c90f761d2c39b856b06172ec415e8c3c8603314c2b88c1683b7433c169804103b50b4e60b82bd17310b06207807b011a000c06f867d16562f3c13682c1215a40545dd90710b7616dc21780db179601c436886d50dae1f243dd87a30e961cdc38f87750ad641fc27182d322190b060018bcf070a037c34286330c56164c5db8571060241c421782c116010c060018bb48583000c5e78bb70ae20e1431586330b2609b421d840f01b610e45e588f103b701c436886d50f921eec3a58737095903ce16082750be203cc84980030d0a0c040ed8bc709063f745e98ba88603000c21a808701022f0c7ee8ba506020af461441db800610dc21880f30d0a076c5e28cbd1fba2f4c5d341db83b642b4001843701b6103c043808104ea01bc342868706163f7408c8021014e079c2b080a304ca03e45cc430b83b642b4001843701b6103c13a8bbb04ca03520edc0030862076c001843701b6103c040827500de1a14343830b0232008410d831504ca09a460b431584ea0352185c003086e036c2078275176e09a406a40f381e60b06001908717821a14343804700de054e08c80a701c22dfa07fc0471fd6046400a80a702a6023a079c2750be2000c21b80db086a10c42078087010203cc132909304ea01bc342868701fe0c041608bc71fba04645d480a7061303845c34301800601bc342868717860b5608c802121310b06001806f0d0a1a1c06a8bc51fba04645d380a7057303845c240ff81e601041328003086e036c20780710da61f2c35a843508620204849827505820ae407f8cba8583010400180df00de1a143438bc3185232ac08c81a7078a027400342b9800610dc06d8431081e03540edcbc518563f7408bc2bd174d03ce84980f3215a045a0a9c093012e053a08bc00317763f745cc86850d0e011c0378119014e03e60708b7281e742ec13a8003010210c421b843501f2037407980db04d203fe021840f04ea000c03886d50f761cdc06a8bc70906419c7ee902917510376001806f0d0a1a1c5e180dd188d03e6001806f0d0a1a1c5db80dd182d03ce001806f0d0a1a1c5e28c4901bb407c08c40db82c205945d68fdd1795035683380a380861afc84640058d0a2c02001c0dd000600140518fcd03b6036c0f9905681470014001840f20d1001605186850d0e00145c4800301e6409c06a868520f2086464e8f95084213d2079c00301e609fc83040f38006103c037868501e63f7c2778c9c81e703fc07c80f3000a0374051806f0d261a14346868705ae045c284833f14320c5459e4117822e42440794117800603cc0f9900c81ff03e407980050006103c06a80a301e201bc34986910d0a106420f80ff193a326427584510a12012c7f083d7088e052c5a8811f124d03fe001841f0832035406e80a305ae03fc48c830a81ff080434986850d1e1a1c65e8fe104a62d6c110896881f3001400180d500de1a1464d80f9195e3e5465d841b208903e6001840f12c6035420c841f1976246466040f38006103c4b180dd18ba0014001806f01e631940d5841b0b6903ce00180d501ba106420f8c67123231ba002c00301aa03740378005204e036c0798421083a11fc342890281e7314c02487150b71036e80e8c76800b000c0028c4301b6408420d8117189d036e20f82b90db2313a002c40f17c9000e06e80f300064134831800381e6035406e80a3007e1a140a980f9215a441403886d30f961b9437b873d01fe036c1608b8f1936086464b8f951932285c2de90ff0796000c00283dd01fa081c08d821d04422d4404a80688583036c07f80d502a600fc07980dd01f242b488280710da61f2c39e86d10f921b1405186850582326c10c894d1932012c7f0842506022d42160c0db0d0e1a140518b8881b703fc06a80f301f242b40518c531896036c1848c47040a17ec6284205806e0e942c1839881b703e485680d51896310c0a9803f01e6037488280710dae1e8c3ba8037014601bc34986850d1a43ec87c833f0a12036c5a940ff81aa054c01f80f301ba03e4856910500e21b4c3e586f70dca09fc16080ff193610ac2fa857d03fa327a07fc27f01aa028c01f86850d0e0b5c42c810101fe000404f811b040a0874110821f20e62e1c5ac8c0912c600bc03d8062858309fc8568c4b085617d42be81fd18a103e606a815301e600fc07c905500e21b4c3e586e50dee0b0416a838701460354100830920aa054c01f86850d0e0b5c51b810100020814110905103e60c3682d8c3c85ab0b0406a8153007e03e482a80710dae1e8c3ba80dd0146) (ReplayFast.packedGroup 6 0x13d63ea868a89d71f4c34544e38f721882270c7b30c41001e35e8006898f1ae400344c5805e030a102c4270409130e01b90988983191483d44b58d0212d225fc0491f3912b60248f9e890f191c33d44838c8e3dea1e9c04b07a501ae022806a80cf0114033447f8c9215621eac04b07a90f6602583d883d300dc0f441e7806e079a10dc0490435084e0248212842b012410a42178092085a174c68705d11146323867287b71a1426043d78d0a130a1e5c68509890f1634284be872b00e41ca4065808a0192031c04500c501a6022806881af00d406b43c38c92155a1dfc6490abd0ef6324855a873719242ae43998c8e19d21cbc6470cf10e1e323867685d71a1c17542e78d0e0b9a089c047022504460238110870b1a14263434d80720e5a1a0c03907310ce61ab8f7e862b00dc7a8430d8bba1aa2185c0351fc50c2638483018f621bfa16cc5e105ea093a16ac1690d65051e01a90c4828b051c353814485a7178412742c1827200a406642bf82da141c0cc42bb80720e6a15cc507043305b427641e59f1613b20edc1f31de5070e1a0869b067106ae76482bd1c1505ee36287c90dc5054e01b802103c904d612a8093053904660118380822f00dc7e44115806e431207fc1ad01f309fc7f240f382d2023a06fc27101bb15f42f640db835a075a06ac27b0be901c602486930d1e1a1c7fd821680df026c214808e80af42d402a400584ea0a72001c005000601bc80b40038006012c03786850d0e01c408c802307b6023406a4003800a01bc34390030006037c02b800501aa09e414081351f9a403c2de8c0c81ab1a1c0378311000901c606e8057822a0016001806f0d0a1a1c02b8005178231740238fdd0232008c053807119320f6c218842502f60862038c003000a2f043428687008e01bc08c80150042037c0388c23215a310c2de8f55043101c602b872d000b015c001806f0d0a03540028037215a03fc07980db0d0a3e5402583bb000601bc3438071038606ac5e1811900460f6c21285fd195d01c6342804b00de1a1c08b80710232008c05383db084a03e40a9817b8bfa0c245d4415382f62ec207ccb9d01c22dda038c00300de1a145c69015179e108403886d50f761cdc07c81a9068a0e2424284ef1795045e0378fdd01f206a401180d681f3000c5e78bbd084a406a079c43112c5036e7fa80da800b015c34280d51f2a0eec00283bf0355001602b80d501e61a14025806f0d0e03747ee811900460f6c002842517520af461740f3800601bc21881a900463f0487e40d581aa03cc85681170d0a1a1c023806f0232029c7ee800301be0ae40a980f90b7a05ee0708b8a82a7076c5d8413598ce30fc2de8c7681e7015c06e80471fba1a14343806f0232029c15d805701ba3f7409a40d581aa258c02b80d501e6054c023806f0d0a1a1c08c8015004605ec60d8c29073615ec0fe8c3a82f7015c06a80f302a6011c03786850d0e046400a802303e6015c632885f0735054e00182d9176d03ce06a896301aa03cc0bd80570be209ec0a98c9282f7000c037868509de036a0a9c34b0832010c0bd86850d0e011c0378119014e3f7403886d30f961ad4807815305772e5c0708b7082a71a14343804700de046404e81a7000d03ce06a896300ae037600190fc81ab015c03786850d0e0204043808d086a037408c802101aa31940f981e51851035602b8687011a0204342806f01ba0464010821b01fe029c7ee8003086e036c215808701aa079c2b0857d01e503fe7fc9105187d03ce1808cc503fa31aa06ac05708563f54649840f00ae05ec001843701b6023406a40dd800610dc06d842b086a103c0468bbd178a2f1c5e1825f01a9015e001806f0d0a1a1c02b8bc1210e011c0a9405781e601bc34886850d1e037402b90ad04e203fc15d81170876012c1eb83db166e28fa02bc0dd000601bc34286870582015c0258f9507b62f0c011811880af03cc06e806f057e03fc1378fdd0616015c7ee800301be16f416942c181ba01bc34284ef0c5603cc31983850b26415406e800300de1a1406d82c10776012c1ed8023068a3f045e7904708420e2c47886be858318ac0798633070a164c06e800301be01bc160830d1fba03fc13782d3061616f48258cbd05aa2e9a185cfdd06150c363158633070a164c001806f178e2f3c5db8117013615c4024826f11de023a160c0f3070a40c400180db20aa037406f806f05823f7407f826f05a60c5402080710daa1eec39b87390616121480c42c1870a40c40018bcf176e2f142b880a281ff1a4c34886850d0e03fa08bc0032215037606e82c1011a021c07990ad022e0aee00180df00de2f1c5e782bb20e10b0600180dd069a023404080f300de1a1434382c1070e3f7408c802104360c347ca82bb195d0e1e5e3842717850d3604680810006037c03786850d0e10a42fb842f178e32ec08c85bd0042086c62542c18c5603cc31983850b260374046800300de0b0415d8cc7178e30bc66085711fba2ea416ac48515dd0b06079808d010201bc3428687057e3f7408c802104360c3215fc00301be2f3c5db8bb520e10376043808101e6000c03786850d0e0b0406e80db069a42b486782d5057d0d3600182c101ba036c07990550699037604680810006037c037856f207210bc06e85bd19550d36046808100de1a1434382bf1fba))) (q (q (ReplayFast.packedGroup 6 0x128441b8d4103e6351241bc83701ca0af46c74855808a011c5fd80d310a92fa642d8b5110a90b6e00d800b018601fc00e8fe5179a2fa416d4bff830235b25fdcd3b19ae047c69e4bf597e2352241bc0e51b610b6e1538049008e20dc159870305b62fc406982bd117603dc6ac4bf19a860b5c69d4837808e20ec41b80f701a634ea16dc2a70e1e414c16d80f711762fbe32a8fb297d3012c0238be907ae0f2c26b845b17ce233a5f6cbe7117d2fa6153801b0016030c03e8073099206645f4883f05661c2c33a88bf17d71174248846e97d301fc00e8fe5093606046b68d630ce207d46b74be78caa034c24880bd09123ebc2374be388de2f861598bdd8d6a1d725ecc0450036002c02380c902892f5e0228049008e342c71b82211c712f4e17b80450092011c126825506621a8c0a54bcd80fa006c06b4bb989ea1b0430047398d06012402382dd17721ce25e5c7d304a92f26005801d03ad234e07b88d2978f1a0c2844bc18b92175440d4bbd88ae10225dac07f00e60a6a51dca3b09d52ece597846c9763048468f4baf84e22ea25d6c02d00cd06ee0dd81bd0c792ea60d681e6879b01dc22a438f88320d2c1c786c707992e9e04d8454974b10741a58571071d2e8e2b8838c974307f47684b9d84d205948174b99812e05ac0474b97812e2e4e0b6808e971f10d41a04b8d884e114a5c5c1af04252d4e2e88b52971314a42a34b8787c20f7c6744b859fb63d4a3d8c7b1170a03840758e2b0b7a37e25c2cb8501ca350c2de8d54970b36642de8dc4970733c40728cd697030f8402946cd8442014436690a296ff19ec2ab4b77809209e404740b381663efa5b9c0330aa6075a5b5c4210aca0e2a5b2c16f015a035a5afc247053f024c0334299853e01e414c4b5b867a04f43544b59849e094c0a0800304912d5e2698061029d2d562d1859f14151dbe3b78342924f0bec493476f8ede148a5a9c5270a892d4622e848d08dd2d362db8784968f1ab435440c7819a00340634b4184f20c3a59fc09508a90e0e32284f486f30de40088382967b13d43608606966f02540334b35805a0fdc1a8837a96671144316847e96630a8c35a82b0965f19d42ab4b2d821605322e1c5cf0f9a16e42e14b2b8d5e146257fc4f50bee17121a9c63708fe0f0c019835306f51c5e38b8fa921052bde0c9833c94eb133453a4add8efa13ea53ac10b07b5290e29a802694771d5c2374a378ab61d3251ac7bf0cc128ce3e0846f0c221982512c43d0ba60fa2511c5350a66009a50ec28f04552866060812a942f123c4a5499d8bee13d2306c5590c1a19824b4c5e50ed9258e15282dc929b06bc10a491f8086010448f494b9fb61982094c03f007a060c094492782fa0cf248fc5290b89246622f84b6920709e4171906a90bf0114048808e90bb00340e8485989960f2a42bc34f073e0e4a3edc02d00c91f660ef80f506a2067a3ebc02f03ad1f5682487348fa719240eb47d189a2053a3e7c0ad028d14862f0840a8a37148434c851a8f9709cc14d47c987ca01523e1c29b0f77023422947b9805203223dbc42909d91ece190830e8a7314e431e47b18f6203840758e1e8f6335340728dbc8f4f09cc1874245848a1aa23d2c08901ad1e8e5e4819686b70d6c1ac863c8f3f01041328ff2835706ac785479984e60c843ca4797866e0cbc354479581360a723bbc0970eed1e461938e6e8f171054368478986561aa23c1c275053503ce01a80f28f030c9c3bcc273207d1dde193829c8eeb0c84139829c8edf09cc0bc806e8eb705e43ad4765868e0e223b1c43305751d6e1408db88ea310cc1c94749804203223a3c3e500a51cf62138392862f0ac43828725062d092e2a986710b65092612582490d511cee19286a88e73414c3e64737869e0e4a399c2810be51cbe1a782ba8e5b005c0e8472b89c21c0a394c3470715094621382ba849b0944352824c827f04fc031467786e217747b383c289c719dc27140cb8042032a390c6fb040d0d561aa83530c791c7e0af86d08e3b0a0418747158e1e1c0a386c5570cf613ea380c6730aad1bfe1d383408df319c42d846f780223de202bc03d00ad028e20c80a28de3010485446ef8c8e3df2376c02f1f251b963438f968dc7104c1c546e1805e07422e1c67f0b85171633f85c48b8319fc2e045bf8cfe16fa2a3c6410a8d03ee01f80fa80ab00f402a42078082081a07ec03f01f9040601f810080a300f402843c980860f221e3c043078d014e01e805287cf10f41f342b58c8a0ad2159c64505650ade32282b688e3190c23844758c8611d2239c64308e511be321846e8563191415843cd80860f3232fc63f0cbd12de34084b685bb1a0c16e42db8d060b6a331c63f0cc511b6321846c8a9319042a445438c82150a2a2c6410a891b663e187b68daf1f0c3ca46d58f861d8a369c7c30f1114263e88508898f1eec26346d18f92445a35ec7c90e751aee39587288d731cac38e46b58e561c32349c72b0e011a2e39586ee8cfb1cac370467b8f061e0233cc7830edd19de3c187648ceb1e0c3ad46738f061d22310c7830dd917de3d8879e8beb1ec43cb45e58f621d1a2ddc7b10f1513863ed84e08b731f6c3cc45b78fb61e422dac7210f4d15be39087788ad71c843a8455f8e421cca2aec7770f49156e3e5872e8ab31f6434545578fae1a2a284c7cf0d15) (ReplayFast.packedGroup 6 0x39b246fc0371d7207dc74248d983e607c474b48d383c22212467c039006e231e298858e918b00e445fc1f31de122ee004801703ad1dee3af877a916f3c8c451c08700ea115a44ac45d10fe3ebc7d1487f817e2d4243dc6a1179521963918318905b0bc4174417b82be0484257874702f620b21cac4350729211673481f31cc92106045807b033920fe03d80790be520b604f812101f912e625c8fbe8d9b3ef47f2400185ae088441680fb00021b32416c6e90d960142411c2f31ec9207e25781008d9b096c366435f86be18f240dc03107011db6218835f07a917de2fb876c8fdf1fbc05d80bf12611fbe48780bd13c11f7e40d87df017e1fba40dc0bd017620b240bcd7b1afa11f469f4815806e079c00e808e90271a1c17786a890231abc7c64251876a09441dc480d89a2147a403c16b16ed1ffe2e881c9056a1c2438585bb0cea151430d846e8e031a94351814b029200a403345a78a62169a1f3c70107cd16fe2f3852b0b7d1fde17c85e100c2094a1bac36d06ea009a08cc00d02311f96016806a8e0f191438341ab979a0b6c0d5807f10ca01f40248047118a034c6fb8dc905ae0c4470241ab85b601fc00e8fe5179a020403f85ef03c2012c02481ab1d6e379c76985bd10891f7675b8ec90b7a3b4a3c8c65703b71ab41cc41ab9c163b240d581db01c61e4207bcdfd1d720af4777401f90ca007c40f82db10762f3407b87f70ffe080c02480d31bed03de16d87dd01ee1f9410188f68fcb01240238e3e8fbb2364264804b008e0f5c1e588cf116e135c22d8be68c2302f45f5401f8c22007c47e45a78b4e0f0a386c6530a563d82062c2251a55007e356801f0fba031417b86470d06000c40988bf11461f9424d8643008a011c38684fd08be05f445d84cd02951f962e38f6510451c363218045008e13f42ab817d0cea051405c846e818b007c3fb87dd003e0b6c062808100fa011c45d84e70e19031616d880701891f7600f82db09ae1f7440387fb018b204c062887e8fbb007c16d87dd118e22ec4098049008e080c3fb80f71c7d1f7617b86ad05b601fc03e807306220a6c19d401f803e1f7426b87e50ff7012c02384cd07ad1f8e3f18d0907be34123f1c3e107c6386a3eec2db179a020403f807d062213b402480471c923c3c16b80d31bf51c3607b8e48803f0b6c00f870d0fba020403e84e70fc61f9647384d911b11f8e5e687e50fc63b3a3f2c049008e372c6fd8203107d1f8e03f807d057a0c4478747dd80fe1ce600e8fe48e1b020403e84e7008e205c3ee881501ee1364724401f8d5a1a0c16d804b008e201c1cc838709161ce41eb83cb09ae116c00f87e3102e20444068643103610f438647e38d5a0e641c380c510f6007c41186830fc61fea062c6ad0732006c005801d0b56075406287e5108235da00fc04b008a007c1d783ad0809007e04080730096011400f800b112a0204039804b008a17745de47fb97da1fea44ac45706fe101239cc2db0d4e1ab403f807d00e6066439c47e38c862cbc3f14807810201f402580470c5e13b41c247e38fca2d4227ecb7f09f91ce614d83428c23184440382db112a1f8c46982030b9e0a9c022801b0016012439c8d2b024203146cb48d3915e1a0c327863f178214243df849d0cc123462238522912b20ec025804911a6134c266889511a2237c10183c11dd9234e17b80450036002c02388ab81920532415c4d30811208e2ed8822900f184431f86830baa20aa308cbcd100e0a9c00d800b0092011c40880c9017e0acc381870f0c22204a453c2b30d6a1f1c330481b8b9a206a418c0b9106122662dd870891230a8c05d82b290b70a8c159483b85ee0114023883a90ab358408f8cdc8e0f1c1c260484581a6231a3f1c7e30c9e071426086b50f8e2112420c1c5038e210216dc2db0599214e2948544908b168c32f483f91a61ffa41dc4d10326052a418c63f0932155c2758675146520ae7ed8f6a9047173c44c42db979a01fc02580450016012400e86470d5a3f9416d82f717b20cc41918193000620c4411885503a2201c42981c710822114101883f0d52134c266882b10760f0469682251dcd20fe41f808100e601242ee882b08aa10f41468ee890a70124429485586620bdc024885516b120c617b8bd90646064c198883090ab002c00e8bd30bbe075a429cbd710a60b5c74381f31d31214e7498ddb057a3a02426c59f0a8920c6022801b0016012400e80470192053435184d3099a094c0e88831114e205405f81c51a7e35c415e8d7890630a8c418885310b620de05f82b317ba1fca418c2a3106e1c2c41886751156205c05f845f038a11bc0728d3e906f420c15880bf038a2042418c6810c8a1ad441880bf112220442ed855890631c2c33a87030e1e0124023861111461fce24d87eb88be11ba308c2a70c210b6e16d87e58fca02f405d88308fcb1f8c05f87f285b70b6c00d800b01862f34024804710a620c415382b30e061c3c45186118caa034c5f882c485b7006c00580c300fe00747f28bcd0092011c16d87e50fc60a9c15987030e161c3c33a87eb106e0a9c07180ed17e20b14308846e906f358c69e82bd03e635a41908d648fd7006c00580c300e601f40248047064606643f584a1106e2fd216dc01b0016030c03f801d1fca2f3416d882305460acc385867517d221541988323109a)) (q (ReplayFast.packedGroup 6 0x9c40f54c95804200340eb413f812204fa649c1ad03d1322e04a8068990b10c406a4c7f86ca2e2263ec5c90ba617445524c658baa264a5d8cc65176238d263cca830bce2a1229bcf9104621b9225cc0b509710d5631e83550a6e009a629c34907be0f1a5e6c311061e0bbc7c843958af60e5225fc1b5097d2b1e62981f31799241656388ff03922412563c1c5038e243a2f6c175061d17ae2f5808d0bd928de1f28413068e28dc3b287352056156c3a78367093610fa51bc3e5092212541b38a37087d22f62488495092e2b1a2a1c5d70a8522a645e88a90926227a45ec499091e22f263bc2a31ec131ce269814e98df117c2364c6b8ba215225bfcb7f0a01144625d81128a1b14342884c6783a20e6a288c5110d513196091811d1a2531861f684528e5b00243964c5d8246014a628c22500a9310e29883c2987b07cc6714c29985200dc61bc1f303ee35c2614c0371837360c0f88d748f1307cc6a0433386661e22600c64d0cc12fd60f98ef697db37fc0f98dee979b07c474d4bc186561e52519c5290b9615122c8c53108fd16362c8862d0b1923a670380e31cd5237646e8e330242347246ec123023a343a122c4010489236e2f080610819234e3df88c18e0a0ac227cc08300ea0674421448989f223043388489010601d400a8009033a230e06488429183230407080e30106122403a819d002a00240648bc09183020c2448075033a00dc01a88c11bae07d46e748c1806e00d400a800901ce03246a981f51a81210e01a89308913122446084f9094a16a460b8bf111ba225442148c189f212243388037006a00540048de701c203246c248ad8faa014a451c5d109f9122635684f9114610ec01c8037006a005400488c107660d84244866d0192230c46981fd115a37ca469c037006a234c6a08de501ce0cc46e748d3806e038c0708bc10662360a461c4f911821ab401c88a308760ecc1b084890cda005400480c9006a07d40f988ad1c06354c19880e71bad22b600a8009019222b401b80e11b2522b600a80090192005c45688cf03ae03840f88d80915b034c60b448989f2122c1cc864b0cae30245f68c01091215a47954489915a230c22e80d30911230625284f89103075c438c5df0d5113e6451843b007200d427c8871076e302443e80d31c4d21c627c8037006a220443888d3146637ba440c5ab10e321c427c80370012005c5fa81d7110230f461b8e8c910307c40f98c4306623a72438c4f905922f32433c45d08d920f601b803501ca03b46e744f989f2228c21d8039107a306c1db866b17e920f63568451183630a446d44f9914610ec01c8009002e20f427c83b70b5616a40eb884311d221c40e48075010a0a7401c80351d36377423e8c16862f0a8c18b44f9907a228c46088671052220444184f905460724158870518471c9446fc2910635230646981e1110a195c467483d914600e401b88df107a0b24763483d887600e462883b70b56230441e848d10652306004801703ae01d4042829d006e00d46118de51d0611f44604c23806e00d40fb8c2318b311f46ec48df914610ec04280750072002400b8879076e16ac0eb829d0592237a629ce8903ee3aea628c881091a21f2460c1c91181313e14888668e571cac15848d38b4a16ac469487183c20a4443848e983c223a2421c1e1108531365a98c4b91320ac2623c075010a0a7401b8c3398663a32622ced903e63bfa621c035188337840718e56987f07cc0758d74987b00dc01a8c3b9bde038c7304c37866230ce0fb8ebe985f00dc01a80e501d63502615c037006a30aa46dcc1b0b5630bc004801703ae00dc01a8495107a236c06981c91bb130be004801703ae00dc01a883311820724615c0e51bb130a62d48c29182d306e43e849511012fc60f088ac9147302445180370012005c5f88edd03ea07c47a38eb303ae16ac60d4bf1806a03947118bf1006a00dc6f8808503e61e547004bf1806e00d40728df111462fc43568c290cae11442d48c1a9853125446ec1e111b92fc64518c290072021c042803703c221f446186570b522fc2614c035006e3b740728df098470a444354c1b806a00e4043807508ae3d047118f3b08fa21f260bc1e111853026043808309d92fd60438083006a2f3407284ed1c212f36043808309da3c92451c087010613b445149319262038c0738d469263359c0708dd2916f005400480c891472fd40418075116e19c43368bcd033a228c4984bcd916e19c401b8035179a30246f848b797ea22da609c0e31ce930360418075033a0bdc0cc4bcd81c62f32604c0351811301670880e11b592fd6041808709da2fd46008035180a30260fa8e2c980b020c04384ed17ea3004070801500120324601c1f51b8d300601b8035002a00246f880e1019236425fdcbfb1dc23b5c2b28ee297f72fec79e85671e7d2fee2b485711e952fd633883af1e452fc62f8859097db00e478d4b5785f22d5a5f4c70505651dee3bd8fa29467034c43e49318012005c49881d7119e00dc01a888503c23b6c6f681fd01c63af41988a3297af021403a829c97a707d40fe8e5a979b00dc73181f51cfd2f2e26686a8978300dc6b781f51ac52d666d181f51b052cbe5ee9082946700dc72f81f51cf112262448faf08d924c601b893103f607d47454931806e3b6c0f88eb091ef00e401a8e0901c6) (q (ReplayFast.packedGroup 6 0x17741798c671a9a1da4206877f00ba19647bb8aad002a032416681d1073618e413c813110853dde26985dd081a1dfc022805d155a3cea633cc670bba1da2633c5dd09a61034022805d00b2333c79d8c6705e63c9475d86b105ce0ca4192802101b203244984ccf810e182422b840298cf333c04282111e751dfe17986370c7611a41cd81070dc91da601280110a66319a36ac4d90ed213ec1e0877f0daa27cc7bb8f7d88c63e8a7bdc6810cfe27e24fac4d913e93dde4fc84d913e53dce21784ec9ed727f426c89f69ebf00e403a80871ebd3d9e04282149ecb0bcc13c8149029a003c0c780669ebf11541d94f5585e63bb4174816b0291314e31f8c529ea3176c4ea4f4b85d20bac0248f249e8f0a8c7794f41808e01241754f3d80e601f40ce8bd89e770bcc7928027020e09e2792c2ab055a009a785c047008a0532779c6451f053bb60a4814d01220672581c6810cfe2c0a774c4d909653b9e1e087688c1b1f1c306440d881a102a73fc6451cfe2be2771c35107a92ab63248687055614d431e476989b21da47a74989955a17342e78988955b26d42ed8aac930f17244c34ee1831e0cfa702c3c31c0a0efa76dc1c505613b5e2c7858b086a0e4a75ec08902f23eb26a6c5dd1a993aee32485dd10453a6e0e0867285f7080417d4e998d022c12749c0b902fa05226e5cdcb10b53a2e0e286729b93193c6e44e1f8d02387a744c28f0c093a1e060885a9d0313341af8ca30bba043a73fc68117090d56343802705560d52737c76b0daa3e8a4c3c5d30baa261a734c6d50ed5398e3268dc891833d7c3df861d118139863098c4a9663072c5984e5f936e17645904e499e9e2bd213ccf9105d209e410a4e3f8c7e2e122f2c1f31d950bee17d82ea82570a8c05d85e5025538e605c885a9c6f07144d44e358c8a2cc2705c645159a382c4ca4ccf999e0852719cf4f13b504de09b82549c5b1c345554e2b817e11ba667c535199d208e34388229c4700cc1bf4e1f88be2eca51ac2a30f6a28d270dc0d31335382e0e58dc69bb3188c3138588948737643c643eb8cfe0faa455c2a30ca61382403c3bf08fe0ddc52143f791320ada087c2f30996043c1e7810b06be0f6c31b863b0dca0ba41cd827907ee0ddc10a814b1156005c4034e058c721b926e2c1c108fd326e2478a6c9767190c5d94c7f9b8a3d4a469c2a311a61982455c05911552f9e5f08c988cfb034c3ae867d01dd2e260e5867385460ac2235c46b17110fae1b285cd0c86155c2758c7f0ce61b4c1f5822317cd0d7e26682f319350d761ae835e9c030bbc5a34ca5891e126457049858b9626124a9c5cf0b9a254a651cca3194a32a4179810b11552cc659885589bf7072c15b4aa5954a17642eb8986954b26ac2ed8aa4930b173c2e68984994700840118ca29bf300ac0324df78f1a1e3c35a8675056a187c2394df1812a01926ecc67508e9043e233810f07b5373e21283d49b971c2c35a86750ab2185c2394dc98c8a252a6e3c67f0a52172c7c285449b8b0a8c4694dbd884a115a6dcc6570b25103607a8425081936c60c08b7e9b33008c07a4d9785ea2d1a5fbc64d17ed35ee137821a9aab0084011821b011a03d256ec089011635523b4c76915b935a601180110191359e22e86d8889311240474c9f817e0aca304c0190c112bfe32386ab0d512ad62498ab48c170b3c5fe4609810e03d22fbc6750f1912de57f86090c1617142fb84b695ff1f3457f8767193d06f60de81af08fd355610d802501e92b8e2478ae29a9b0dc42d34be389162f8a6a4c1c106c20e6a6a1c09908ad34ee2d285311a3932d665a846e988716946214d2b8a52213268fcb0515aa2bcc26c88949a3b195c2c44d138022075a684c6230d51341600b808504352d1e3238b468e1b0a8c3864cd5811206724b1c9631f6a1302668c5e715a1333e0d7839a8a33111c2508518999b00cc2064cc786e61032662c377039e0e6a660c63f0c86279a65fc61d05b932f61bb840c95ff19fc57f4cbb84de0a7265cc475196b2f7415b4cb18c8231fa657c3af07461632538c499091a29c263fc67f0b9631fa655cd6d1b7e13dc6e04c9d88de187c1594c7f8a522bfa629cfdb0cc5313633f8a1297ef124c4a54bd38b2e31323cfc15d0f3d21ee34e887a908b2f4c422484d8ba221325f3c5cb18fd207e0af881e974710845d14b8d81362e325ccc27317312f3e22e8be68de309943784bc5899a32725e1c1b703d12eee2088c528a2305cc28848db89a6236a5dbc2751ee12e262e58b888b7f17242df4b538b2e2d4a40cc03f0d0a010c5e28f95178601045dd90ad176e2fdc5e786330c56206225cc173097132a64788067194b003c0088ca3842a02341ea4c9f8c3612da64ec10b07ad326e085899d87b618ec7c8491f807e01044b148f180f201ec10a802507a9225e21b827b011d20662b8859311e11bf621988568bcb3eac159422b845621222e1c6450d0613d2115c22b11e90fa631882e6845b064c406422b8b8e08b411583e9123e20742ef88ec87d3171c33f8645133908ae33f8645008601042e18043007a01047ae822b0bfa13d42f283e8845b08b42ee889c845b23b42e3822d1032178464d8896845b171c020803d039608b437e8fa90d26191415886190ab120662e388191937247c294879d0da6213264cc0bf17d521360e4884c992f) (ReplayFast.packedGroup 6 0x3a2c4db45b18262195c467853105e6177426986091a9a0ddc23f83c3042204141b78f3b0b6206b438e858a8ac7252c32288f3130e14243d58ad514ae26dc5578b25160a0a3c21e865308be181c302856318ed23ce2ee8609064a011c4798a84864b1774179832491e70dc41e188f31581260e4a9863b12e33dcc1e5495d95262b0c56883c10b7d254e7c88b4105d1239e09885ab0b2a169447385c912fa19fc32285090f56291c1478c790c050d56007802106a9239e09885ab150920c6010802508d11f0605f8be6813f191404f47a98c76119c13c800f06a916de5df83bc86371914098831b0d5a3aec4d38b150cfe156435a82a31c6e0ac21ddc5b70f510c6e17983bb0afe191409887c1134e294458a89a90cfe14242ac87250d6a0a3c41882b3854619cc18d82b3038205f405c847f0d460522418c5ab14f91f061dd864502622c5433f85c90a121eac52888e313520ddc14785950b4a180c296c5e716250c96702837706de020c042830f06490dde26985dd05e638141b8837704222ab227fc28d052225c21ddc13101e2042c57c83bb0d5a3aec4d38b1509fe03c432285570cf214b227fc6450aae19e427f43bb82162be407886450776269c2ab8679162a13fc296caa3166a2bea27fcabf15163d642318ab28777042c57c864502622b2458a85c90a1215642ab87ab0d2619e4085860909a61774078804714a2238c4d48afb051e2b0448c83bb09fe179c2de8b131e9a16946e244ff8baa1774302860308761654204847f009a070411741318262001c4c382ab198213fc4eb89e71406284421e867f0936254a27fc4ff05e6001c085813105563304266860d09ae31344c389e9106231344f4849909f913fe09882ab140219fc4ef8cc1130e14b2155c131000e0aac58b87f30c8a261c56b8ab1087a254c2468af48557001c30684d702620aac179810b130e13343e084fe906305f441881488f83126432782a3017e229a27fc64515262b5433f843d0546257427f42ab85e6001c0858131130e19142bf8b150cfe142427587bf1f52238c47382a30c9e1f0432f82b105560ab42ca81c114fa0dd41de495d9d263bca4a9c5090efa042c26682f316fe13ec0be84d70296267465483d68fe719fc594477f885e0f52306c10b099a3a041eb40078262001c66089530c1a27ec4ee8f7b0c9a27aa306c0070c1a279c09889d71406330422f8a1113ea12ca306c131000e33043068f7b0efe1fcc24c89531ef62e123f9c953139e0f042ab86791c651dfe4a98f7b1e1a2792306c9df12a63dec296c64d13d903ee05f87f2800f04c4003898901f61914581809f134103ee3228b031312155c33c8b29162e2ac41e08e48800f04c4003898701f614b424c8c6f130e19144cf82a30c1a1ad476d452d930e19143bf809f131d03ee57c8abf0c8a193456c4007826214b407d80068a5f14c41de40079306269c4ae864f0c8a1a042ab867908be3d6401f84eb02360b441518f611de614bc003464d8c9a285a4aec645134e1a044ae4983934e2b8c73f495d89d63ea474589828f830bcc13c800f0c8a13ac3e0865f1de6165405c895d154114b663286810c8a265404fc4eb1f523a2a003c68109661b647ac815f0a5a027c0034c6f8cfe372207dc4990d0231bc2e3864f01f531be34084991b9103ee22f8645054619843df87050eaa1ed41588c6f0a4a3522003c0fb0dd2001a632cc650bb617344c94c659522173c4bf495d8d462ef24a9c9531ea225725dec149029a02440334b3588be3d621bdc00f004a0dea57cc6810cfe2be2550c57f0dca11fa4a5c67f1d31184e30686b505621864309894a934f269c2e685cf1305269e55085db134d2b0629a85331e752ab6179857f0bba0f0c23f836f1f323cea538c5c918c91dfe340867f1581196626985dd00ba32f2304c4d30bba004402e8377081916c685881d105560b9a2bfc6390a6a09e2192c2f305d20bac19282ab1ecd152e042830e86ab03247aa413185e604c4085810f07d2134c2ee84ed0102021c1e78433086e0d5442c836f06e20ddc31786370c76119c0138f91097e06f42c985b087d301f475e435588520f3c201410f8bba043c5e24211808a012c0398081177904c63bf821102610c9602380131e9508461bb82f304220c9413c810701910c9615680c884230ddc3a441319efe1dfc1bb837106de3aec26985dd05e63c2c1aa84a304220cd419483e9026108462ee877f06de0ddc17984d31e160d542518f7f1d76084419282e70c720aac0e8847e894706f47b3413185e6134c78585dd1d762ab479d8f6700ea021c30484570812210c098832905d50d5617984d31e163dfc272877f06ee0dc41b78ebb0a96154c2518335064a05240a78c9b020a016459a83fb06aa18c432c85790afe0b9c21c81bf1ecd0d562a583550b61128e3bf854b05e6134c7858f7f06e20ddc1b78ebb14e208441948c9b0b620d5431882e9020e128a1aacaad1e7600542348354955b00842348aac993700dc25f8a7b9e4a0b9a108c2f309a605245b28930837f005c0df8211011d0d563248aad06aa3e1c01b8039010a17c42c94a7194f629c424f88bd157529ee5328c9b14f5128e3bf8371094603646674f679ece3cea7bfc6b11d753dde023801d04f13c3624c8b84999f383c76682bd1e192fd65fa8ecc98cf01d4667477f89a6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x26e40df83eb0c821fcc2ac86b5171228521f5c5d90b9626d21f4c6410bb2072c6fd846b0c250f1e808843e86ef176432085090f9a371c3d585b90c06087c2e0427984f2198a1b1c64f14690c160e58612860719045c242798f0e214a100cbdd08e506fe10081bf000e2b1410081bf000e269458585cf0cfe190c2758fa91d1627fa100c1bf162a0804294867f037e190457d827913510aa63aa8bea84f32b9c50281cb0546118c32a872a8403133408585290b9619fc32081bf0c8e001c17983e90d5a204c47385e308b618dc31d8fa51eee0ba47c88279060a0c0c10084bf002e023c1e78bc5086e10cc6dc852d0b822b9c50284fd0f390a861518c9e837f001c15481bf12962bb457e8b21135e283423184d90b9e191428487611f4506fe15482a10d5a191c00382f302161334473881308b618dc31d88cf0bc63ddc17486e51f2209e47d28305097e06fc1e78bc5086e10cc6dc8b21141a2c7433f870c85530aa400383631296190446784eb0eae0ddc579887f15a90dde32085090ec213ac2948377078e1d5c07d83ea89fb0a8c32a86d887d73df455e43778c8213ac3ab8376878f2b7c56182a30caa359a1bbc37709b203ec55e437795be21fc561436385520a8400388e70c5e18ec23382f3021609e400b8f9105d20c1432386ad099a204c2f18fa516ee0f3c5e284d706c62bcc44a8ad486c7190433f86470d5a204c2e382f307d60f9c1c3817d091613f2154c641189a27dc50985cb055227f423185090ec20dda154c9f70caa284c29485cb1092313432082f30956042c473845b0c763e4413c89e9040206842468bb319621f347b0836506c616e415485c1098e107439f83c68cf3167c3ff460d9f4a0a6a259c1c912c10fae17982e904f20c8c01083e685430fa400382a107d62bf45538b2115da283423184d90c8a12ca1f5c007054218341f4894b0cf219041f5898b136e1b544cd43eb8c82156435a88a307d62e2450943eb8c821f343b383c11e9e0fac55e48a39712276233cc00707d20a8430686791345226621e8b7e8543001c46782a08cf319044a58b3113f90d560708dfe85430d5400383e912960a840788aed15fa12d433c85570ed3191450643558c820a8407883e912960d544cd876913450d56320894b09d61f347d48767171227f425a89f68543001c467800711320fa41aa84d30542283244cc00710b2228a150cf3d113202e4150894b1de5228e26983551e7a226405c82a107d2252c77989f7092a228a44cc2f30292226477648a38c823dac4e2818511452266044816b1f590d5626983548b8314a42e0457f839222621f4c57f02160bcc473863b1f2223cc1f4895291e713340858ca307ad239e266810b05e629d41e583e91ee5233e2e48e5e90b3172c72f457f8afe042c179885914ea0f3c1f484ec913319cc44c88528f53312c429477b8e0a1b723b4cf6309691d7e29586530bce139e0f0857286ab0bcc1aa8278889310bc2734441888211223a4c0bf1e8d1c760e482a317a51c0621e8b3c8dab118c774460d930a2a922dbc46309b239bc25a45b186b60aea2b1c6411b8d15262fb854889f702fc5f043e782921ee40a5437793ee3dac7d142ab854620da098c49514c5043e2488a6c800f001c08582ab02620f9c08784d709120ddc2d589cc87cf001c179810b099a18341f489830c1a04c4266868705e62d1c356810b07d213b4040808d00f610bc7d6870107960c8c3178399070e16ac252431b81620362159c77b09f50ab67348f4e800f0aac1598a01055a0aac00382b3055627e415589d513ca10f44f9849b0da90ace15982ab13f90ace15982ab14090ace15682ab0566001e1b886090bba001c17985ab1c0a0f0c0238ac11ed61222159c2ab13d20aac321845f13b23dac25942ad939a0aae17982ab05661ab475d831b0216133430682ad04f23d94192c00f0e910ab6266810b05e618ec15683cb085e0f5400880c917790c6e18d8d1f12960c9418d86450b9a1f342ac87670d6a0f9c1e08f4f1d16266a192c2ab056616c418d86ad1d762abc3568ebb0b6e252c32286ad1d76261c27587570ab21ad43e6875f0cae1144192848b0ac6117c71545b79296261c32285590d6a2a4c192864508be38b22d8c13105661ab475d831b0c8a16542d585a514c2261c542867f0a121eac21e8c790c0115fe08584cd05e61ea22b1ca890947118c26c8fa2864b3a2c4c042b382620bcc47382b3099a042c306857f09ae0fa4244837712a618ec15683cb085e0f5400883510b6e2ef2159c94b11ce0c6c3228563064a16c44c385590d6a0acc1f3ce8b13450ace29886451296261c2ab86790ab21ad4284872505e60acc1e083e706c23a6c1de42b39492262c14782b301e21c72192c5631296239c18d8645064a261c28487cd0f5616e44ae84a30c8a261c2ab86790ab21ad4284872505e6117c3868aab1366295459a828f01e215fc159470d8c8a1c322a5c3750785128e54d8b011346293c21e85e71d110c962b188e705e617743048325008e041446783710ed20f0c25186391582152c17348cf9296182419285c9008e233c1b78107020a17744c4863911e611fa4c4c94b0bba182425182f305ce0c3c042880711e7070471a48cf8c12134c2ee8c6715820f0a38ec4b515322cd455e45639296239c18d86450ac616c44c385590d6a) (ReplayFast.packedGroup 6 0x192432385b291d7064c28e43fb876a0edc47583fb0fb523e62e885d3152923be49b80bf122923ae04a83b685bb080c16e44e78ca6139a37aced11c260af478841ff8dea07fa471c27d0d990c0e0e4830289d71a0427548d38bbe11fa465c4371311230646081f303e23a7a460ce8f03ee3b020c3c4f7030d22ce35186a5029522c6012801d002e003c1798a7a91531a8c3538252914f00ac59b489592d607244a7488b8bba0efa43fc123023a3432437c27b043521b6213834090d721ac675486990d2337a08fccf11abe047c6b6486b9ad6047c6ae48699ab2047c6b148618b462182433c1c5038e282a430c59f0b362c6a39cc739011d212e0f98d28908f03b40718e0e904b03b40718dfe891303b4244480185ee052a3f3c1bb04251f3613486d08f8f17542e889768f7b01dc04584528f6b05dc35947a59d8e0af4784455f8abe1b3a39fc5310b4a11fa395c1b504ee3f92386c4e103d602c43d246bb8cae19860f580890d65197e21683570575196e32d8a510302248232dc18502fe251a326c2750db63db2325c27f03d5183e05f8be88607192c30783028c97230432f456d8d2e310a2a0c03310a50fce1f98b3e8a43148438640ad806a3d2c05680268a7b15c42b38f1c8a23083400344f98bc20a62270cfbd03d1130615d802503d112fe0568510863f0ca418f86a88927039c0718d448913038c6f04459a1062f745a843f58192204a19ac1c917a50c1619a83050cb6129a182c8cb108e22dc19a830511c600e401b80350c8a195415180d311f222cc22e80bf10fe351c5b18d4b1a821d4c33884e10a4a15b42c788ee866b0c144718035116e0cd41fa8459092a261222cc8c9070e1ab427c43f5806a127c4c24335916e0c1442388cb11c6020c03a8035092a204c0ce833507ea12fc47c43f59116232c24484510b52124a182c3050e56238a182c8cb07ea0c1447c43f587ea1164439449391de00dc01a89a31f6d1166471808300ea00d40ce818501a6374c3368dd4860b0fd4249882508b2135c471864b0c5a18bc260886b18fe070433087bf0eaa0a8c63f88a710d2030443387e706c229d44258683060a171c2a0839b10dd1306471886d09b221aa249c493030a238a249c64b0cc21f1c35d88de8903304c708445987ea238c32588730cc2061422c43f587ea211c47188cb112a22ca1fac8cb0f7a120447183f50926211c31f864b0c5a30043df87050eaa1cfc4308683054a13043da81c11166219c32683610a7a171c1cd88ea8e7f0fd4471849318021efc3aa873f09ae211c3178a7510021f345a888b28f9b030445947bd908e238c1fa864b1196124c60087bd0e1e0a8c16381f111a512fe60087bf0eaa21fc45943f5908e0fd446488a9116200d400a80090192129c06980bf1a9d0fd631788e30006020c03a8019002a002400b84891812269c334866d0e7e222c0648843181a066426684bf168e26a41fa87cc935300e41d983f11ebd269e32b8037002a00244d3889f182e032424d80bf1b1d269e01b803513461cac7db88ee934700e401b848508f623bc0f08ed491c3350401a81f51aa514b62988039006e14b2454c8a9116212344704519899e146227ec06109f90d8e26783628b83172c2e0422d8d5e08b24d0c5e11989267e1d28b8c8933133424c495d8bbe25724cec2f716b5101e0f88c3e880b101c3518404931f0a54149808e89f7326415284fa93173e6c36a498984ea2e5a4c2cdab01c2383a4c1c25704aa0a4c10d4981808a012c20549638c5e18c405b47d185ee064c3e8495d8a6a073423f41bd837a086a4a9c07919a9252e0b38fbe91e7053c0a588e7814e2efa3f9c7f314b123660f88ec291ab009c0838f4a8453080c11448d18d021a0c51c48a38d36053a062cee5018a3a42429c04b10a5217642e8eeb1a6a088c74e485d90ba087c1128d2e90bb348c1108e9487af1edc1eb44998212126242cc02110b9214e1a880269027204c6b680e31a9d204e07080e71ba9081e2de82068fff09f40f34103820605240b480b68fe70bf452247cd899a12fc1ed83d502123e1a3cec1c512c51b6636c88d91d0907fe0e281fe8f0f07142604767816218f236cc1f70db11d8676681f11d4d1cfe47188d509b2232a395c8b3091a232a386cef903e63b42372c061105504c624d81308db3236475c46d580620322369c4d115fd198e05480ab0c79184e16483988a5b169432b858e8a4307f40fa8eb889fb134c29044bf899a0f1224cc46707b511ae2e98b3c88b729ac2488a72889710cc1db444387e21aa21f5c6b70e990fa632b86ab09420dde2d4845086c71aac25088d084f3165c2f38376837f112c221808e800f0fa413c800706c606fc5868ca515890fa613c800706c62c2c33f89a50b9e06fc58689ff1cc62b821b1c279037e001c1b18b1f07d2124c57543e9800e06fc13c8363163e26ac50481c518fd0d8e003827907d60d8c33f88cf1c7d0d8e6528ab4860b18fc5fb43039cc2151213cc279162a09e418183eb0b9619fc3208ac9135213ac7d486d307d10c0e502827987d6001c235885904f2252c24c830284f3001c42c83eb08d6126431f8279060a26da13cc8e708b6001c42c83eb093219fc29484bf04f218fc1b1896084f3071c13c44bf8b420faa235c3eb000e2b544f485a11c150c161828a1287d706fc0038b23037e)) (q (ReplayFast.packedGroup 6 0x8c0bb8321060e0b4408084ab053a1e5403d8cef01ea131e8468cec816f02dc256c02103d102de0108ff119ce02dc67a857d034233ac67b84210346335c0ad803f00da0274011802102ee3f943958fef011a33847ff82d7020212ac07a8ced103e13bc67940b7834606840788595016e09fc0a940b792c621542c48637016d06860d18cd70342337c67282bd19ce05dc10d81f30f66338a10dc2731879068610d80210b0e160c26181a08437008c15d81a30046008404681e719be0d3410d8b8285bf1e64672425d81ea0f5426583da834705dc359406d84b200847f28023001a005400d8cdf04d209741318ce719c633840368f2505c60b7c29b81f119b901b666f825d19c605dc00d825900da09a46738015011e098c6708021095a0a54183406d99be09a4673825902ee0c441358cf7086233b421a8ceb069610dc679801504c6338412e8ce304d2339c036809d0046003400d82d11e4a0b8c16f8cd9103e1b9c29b8cdd0346131a0f1c26b19ee05dc21581e294c70e9439e47cf8f9e339a3dec0ed19b51e0e2bd865e8ef309d483646ff848608fc282819c8df31be40b2815919ce336c52787788df3108413380410f061bfc2b886f88dff0104133842103da430c0bb86fe8f0707b486181770ac21bfe55186b319ad081e13382068df3325c66f4625857a335a0d0cce319ea17ec67b417794c6337c0d0817719d6189467b857b19ca1bfc1d386f88497078466f421b874e06860fa8cf482ef086c6778a6319be0544209878319ae05d40b7817719ce33646798269007e40bc81581a1049611e467881e1071607d41a38cf5075a33a2125ca6319be1e0c66b817519ce09a40a8816f19b200fc10d8cef082640bc81587bd049615c45368cf684970e2c0f881f5068e33746728cf5049633a2536c08b011243b20d0ca6319be1e0c66b817519ce09a40a8816f19b200fc10d8cef082640bc815808b011206823dec21b19de1e0c66b816919b605dc67984f719e2146c23c8a6c83430e345d1856103411e0e3bb8a6319be05ac524450d83e6337a10dca6319be086c67a8b3b1672189437f8cf719ca30f41d787bd011601dc22b808917821e0c2f0850c8437298c0fa8cde837706ec10d4a6381123f940d6862519ee33740fd90d319e929067f28cde8c4b189437fccf1170603b40b48cda8c4b1bfc3128cda8dff02240718cd70dfe298c66f46ff81162a945508cf501c6335c6728671155633ac0a8817519ce09b40b78cd9007e40bc81586ff09520eb4520838a95570e9c25446ff8ac215c437f8cea8c4b2a8467a862519c92a962118aa519e605dc5c14aa1811207d466f8aa114c6335a552c421082e10746758cef19da0e8c19c4aa181c6336c67280cf15422e0a551c48507192a865508cf50c4b022c03b80891ee2338c2fe8cef075e1892550c077011217ec7b78ce2953708c414d4a8b885e33ca531cfe50042036252cd0a519b903ce04b80f294af10441a483c894a3158413b8ce104e2338c13f8cf705da40ac2fd8cf50b060e346754a49857a339a3b3c0af0ecd284604b877781c6336a3a0c0e3148d0e3e2428a4685db0104132902e83c709741318ce30e8233820d0c5f319ed044e0b1815f1421037e0f181b7036a06b412682f105ce1ddc0da81ad05e209542f086a3036e0bb41268ce103c615840128021003a00dc0a781130956037c677809b00de373c39c8cf319da10ac06b8cf719ae16f4242838e81bf06d40108cdb043a338416881a10826037c67b82671491037e0da81ad049a337406f81fb19e9293e1908ce494930104851903d1fde0554523c0d719ad29161988ce494830d1c6744a398bfa33ba3e7c15702c2057466d8cd70f9e3362508ca1119ad28d62fd8cf4942f07dc66e4a1196ca33621d0c1510d650e561d083949417295417e8a4092db25cc17e896c941339cc0728dd29407039407580ed1a7928065008223043e3402500ccfb04423772480c6831de523fe5008901017e23fa500c0bb017a25524ffcb871b6927ee4fd8dbb07c633ba4fdc3e507be33b24fcc34716d5036e32480da93eb129c64349f3801e01921c0c0330701182e323860a93db191c1678b7893d7279475481f11da127960fa81fb1d09277e49980bf1221212e42581f503fa3492425c84b1a6d275e05f80bd122d26ae0fd81f51ca126a65ac89a903e6364a460c9ab1181275651882fd149926de17b80c6936b00c485e439d873a0f0a4d9c43d0a01123e22e848f08dd047e5d8811e8027168c00949a983ea07f46c14981844608846ba48fd8bc23da242ac6310c72162200fc2f505de007a009c01311f906ae42a8d568243345c71781211ac1004e00981ab0591004e009807d010201cc03f87390356165403f8073130106ae2ca89a905b61e440d549a9802601f4040807300fe165439c800b0092007402389a7179a18c40ed8321135207444d5c1f503fa07ec74149a9808a002c024801d049a26a40eb4981853a1482108c5dd04220dc44c048dd82423462435c8dd10d526a602280490bbe0bc412949a78092011c17782ea900f177440349a58bba0f0a2bfc5cb0afd168612a82571a0a0df2181c5a10605268e049806492431924490498993ce0d944eb496b947e162a4afca0b038e257a4acc9ff038e256249bc1c9038a2692490c24103a5187630e82b0922b) (ReplayFast.packedGroup 6 0x16ec4a885950aba169428687c70392213430a84c68abb16542a287090bea25e43af897a8a8b38e44a843f783920fdc42645439cba038c6f345378c8628ea161c723058514362d285a912ed13e6327863f212d11ae21e846a89eb072426344e78f5a1b5c27344c78c8a13d42ac85bb0d6a18742a244bb817e2642188c4ef02160c4224fc57d0c9511b61b8888a886b1f8c70c442d809a28046ed82251be91066456908c87f3013411080c486b70d6c1c940cb801e032a1f8c9df017a02ec4f14069812201a21e6c517076210941e943a181160f321cac14b005205221c7c02f0056053206ac0d50e660b9a1bec0291be10c1e0148064860702ec077877b10b50b7e16f81f703e2396a16fce5303e63942158c9f908421afa13bc021001a0752135c43d0c01099e1b2854284c71744181424b817a28ea11fc23f125e02ec4ee423f817a02fc4864207917a081c24e849f1565089e025842f1725082634b86a50675081e45e820715c9067e223819e840f22f424d8aba83c7261407280eb1a8d069e35782f715ed06962f084528347211c50441a1844e05de18482b082b7177c1cd415588ba0d942364153831204cc35989628227178400341018bc21b9207ec41502ca1b4206fc0c71261037617b833e813b0f8425780fd0dd21b2c029406f8d32228a036c06f19c601b40d18a1119ad01be0fb81f300de33740d68cde80df01b403c81f3148101b6037850d00de027413f8cf71472027413f8cf700de28d4036820519d501b6036806f1926285a036c09d04fe33dc13b8ce1008209f46738259011a037467681e319d20d1c03640dd99ee3384020834b00db1584210806d02ee0e2c81580d7205e058466b409d813a01be671858919ea01bc06e8cdf0b06325a06ec0dd19de338c037803902ee040406f8417082233dc67682750096023a06fc10119ca338c037803902ee037c67b8275000a023c16d8321134d037e671810100de00e4036817701be33b40258209011d037e671824b01be33841318113008207b42da85bd0bd1044e6728ce30eea1f3a080c0df19c2069c1318ce300de02342078433085a10d46798ced19ee044c02090890df6106206fc1f10975037667181770b1233d4037842701be337c06e83a508ae054c4cf84f905322cec0f88cdd047e339457f82ca81bf09c42c1881481bb162467a806f084e0e9406e8cf702ee00e41be8ce104ce054c4cf83dd049618941f883f919da33a420e85bd06920f243a1855d0bd101be125858919ea2cec59c8ceb00de037c06e8cf702aa0404229815302b606841ee842104de338431283f119da16f41e486c70715056e1a5834719da078c6744101875e04046784155860e33ac2c48cf500de037c0aa8ced03c633a41a380dd19ee1084125838b20560b7c0d2829d19ce336c137815a83c70eac63041a581be05dc59d8b3903e20a6437f8cdc82ab010c2c480df01ba33dc1358ceb08420b7c14e829904de08743e78ce1211216f40d3872081bf01bc675824b02ee33bc06f8ced034a3384024837d147e337c0f1803519ae05540518269071d05560aa81610a6d0696675824b19de037c6768207072a337c13181a501460e8466b439580de05dc01b82710e71081e06f8ced19d633bc10383079226337a103c24b211a1cd481e81a704c6028c0028cf70f9e081c13990b881bf01bc0368177009628fc66f80df053a08261398ce7057a291a0f1c17717ae0df20d2cce50642292206fc06d02ee3394198874119b501be675808d01be0a74104840f049616240d28cdf00de33bc0f18cf7086e10c41838cf319da40ac0218b9d071f293c67341e384d607c466e8ce504620c8467087cf0df2028c1ca406f948a336c207808d010e0204036817701ba01bc21281e319ee33cc6768159008640bc815838f17490c1e06e8431098e33ba0d2c2090d4e1a8c0abc72b214a095206fcceb011a0a6c207808d00da05dc10e86e70d4a0a7411a824319c2337402081a503e2337c6728f710642336c0a78ce702ae09948448c9709861bec06f86f1060d1b9e046829d0c4b2cec59c833319c914de29b8ce6820303b4080424b8496158464b458983ea07ec52c8cde8a6f0c9c66d44bb99c63374256c26f1535106614d821d040d0e565458cec860f044466c428188261ca20adcce102ae0bb206ec28102b6338c67a850d00f20372140c15b19c633d421581770a1a09fc2be881484370d3c1ca415b99ea10ac59d8b39013609d40ad845302a60686672809b0f2a0ccc2f0829a82b70ebc6788ce5176e1ef20a9c453099e115a080ca4519b502de04d8778813b045c50b406d80460684675806d19b20274207841f0832054c679409d8346335c3bb810102b6338c0d18cd7016e027466f415b816e1432080c0b719be068c0808cd682a733b425d80f4816f054c25681a319ae09f4673816101a6294204ec2bd19ce3394190903e80db02dc673801b043600540bb806d013a33dc0788023001a2f9414040b7816e337c0d1862480db027467b81a319ae056c01f81a119d601b42078431086e07b46768cf321860d2c872428186223c945e6421b813a33dc05b8cdf0346335c1408a48813b02dc66f81a319ae0274080c2bd0436339a04ec0b719be30f40d18cd7016e337c67282bd19ce0684675842102b601b401f81ed21863fbc7ff8571013a))) (q (q (ReplayFast.packedGroup 6 0x7444c180750d5a03dc2678065116e1f7c0368087003213241e980c3038200dc41487e910f221dc15181e101820f8c6c540c3860a021400180150012005c0e881d71306030c042852d185e2fc42488c1686cf0d1c1b341e3810600d40f183311025123e22e853687eb0b341fa44619e323b342b88f2887eb1abc17b903a810b0214444808510f2127404184a910fa30043df8755091e1fa41fa819306090fd601a801500120fd2116ceb303e23b7210ac1f31be5067e5f981f317f103de004801701ee0742042c085060903de04182f50006002400b87d311010216166808481a302f46a04085810a01d401b80350346085406888c901a6379c0f981f103ea37f46ef8e13053609041d783ad033e340c7068e0707ca226a068c48b006e00d47a980d101ee034c0fa8de6842b00540048507118503de2458f530f7e1d54041808500ea00dc01a80d101a6379c70981f303e20ebc1d68dfd1bbe08b47068e07053609040cf8d0307ca0852068c7c50d861efc3aa84f1007200d444f876508c2034407b8e09057a1dca068c0d11c2205640774461810600d405c80bd1262064c3fa40f789e2020c01a8015001211846d680f709011dce04188f70f4a0c9c4624765807200dc01a8de71d8e3b3c06880e108c3107c23041a38106002401a81e3002a03dc0d1472d90f221f40418075007200d400a8009019220a4182884303c602fc0c982bf130111c65f88471113d17be01b8c2f1b1d11c60418037006a005400480d31bde30bc41e80f78326030a041c0f708e2426c0414215911e224c24787ec8107020c10a428b86aa367a10ac28b03e62f5c10a428b988e02141458083207e08540f981f71855075607580e51a89020e00b80830012075c23881d501ed0a2e041847101ee005c2f7828b13ad17be5eb8037052f03b416f428b8fae07562d582ce81070c145eb808301ee000c00a801703aa0a2c0708c4f042a367c26287d713060b3a145c037006a2fb20eac08310e60a4407280ed01d603dc01a8017042a35146e887d70eca0b3a041c873010a01d401a829710160a2c41280831ba20394733408383aa21cc405828b00ea021414b801701061b8410ac037042a039474e81f11d7d085601b8035042737740f88de483ab21cc405828b00ea021414b80350012005c0ea8883038e37740728e9c8107020c03a81971016021414b80350012005c396821505e604fc109842d90ba0394216421581ee02140018087006a006400b82cf0a5a1b4c2ee83d5042a17bc3d8888688e3005c0048471006e01d404282971309124e4d58e5903e23992238c037010a01d414e80f710e600d41488471059e1d9442288b709251d96001808300ea06744c1819688e300dc0428075053a22ec46044618fd6137c3b9902b0eca0e24230847093af00d4501499f85461f024c5c2f900c2178412b498583a223024c1c2f90bbe1b4a4c0cd471b4e12146d647a5807200dc01a87a492f3195c1c3497789420c1207bc08500ea0a744398083006e00d4187829101ed1e963d28e169157149c320884d11561e124acc1dd058d180e1b889a4877716241dd86028eeb114431683bc891f02f424747158e2a0b1a0d5c535035a11fa091c93712b1047608e81aa824317e42ff8f04823b0484091811d1a151a4e7b58a0488eb1a4c114421f843e3482060c47501821dd24b1c03d0086344248dc2f105cd16f62de8742922710441f0843f20220152486c34711df108481647e38d0a18f4232c46708ca009a21ac7e3086a341c1f28e1c833f17840cf48eb9de211f46fe48d586a20dc41ea48bd8056075a456c43107a91f563a087d50f91225e02488968e3f00fc38f48a980ee022c22b48a389b229ca445c2ef05cd12ce0e384b28a7b3cbc29e8ed090e3260403648559e8a17ec77f48478082096c817482386ca290c133463982e610bc7e080230351162e31886390b15207e03085e1081920562e883188b270d6c2c943198b3e13d2161c2c306311f6e5ee87ea8c0f10f430347cf93ae24e405d89e88f8f174427a454b92ba152a1cec3a5073909a613489c28f7b2cbc3f547b391de02f405d89e68f5b0bf44e147a99c26377c29f8e068f3335bc0fe8d648ef735bc0708dd68e470a940e487228ef317245484777849a0c544604269817602fc48d426584d2099475b477597ba0ad23b7c0af20c9173e17b8ee08453173c114400182ba00023afc1f317411d0e1ef8a568c4b1abc312474188261d921f9c42507e51ce62188be48a331aac28c44b78d0212da399c2f311a91ca617a89828e47172c3d442798cfe09e2390c1d303ae06bc45446ff81221f6a37dc02f1f7109ee13d894c8df309f40f546f1800e178441146e98a7616b22c8c28501b903fe32b8d3b118e03fc2c846e787721cbc1db46e58b521e420f2ce790ce239c20b6c16d03c909ae2e9826a8daf0a9c5f746cb9ad203d2363c6af09a20bdc3b781a68d7f13447d8424b8c86092a31fc0d30922353a312c4d111d51876324887088eb030423a4601964e179c59443d1899617741e8836f081517a60278f5d045d04c624e8abc821f04c40878a6486ff00c41bf442d885a280467f45b5812e06722aec1e10a8b034c163430381a60c0a286c50d0a8a1c242fa85bb12a225ec69589770aba25e42c4c59b0ebd157639f852f0bba262a286c5450e12) (ReplayFast.packedGroup 6 0x260e77781f71d4526066cc8fbe92f3029c36a440d9ad21b54206459d8c56342227cc0251a25092612488f284c7167427c8262920f1a04483426384c6284a239c36508e5017e008805e847f046c11f497786ca29aa117c28d045d25c648b804f13b1258e00781e892970bdc39647ed85f21fb243cc8790a4524ee341867f145118ce6c081f71b450b76324847f0c661aa2078c0f105b924be0f08ad08c0f174c303491d9d4e07dc77b49078d06247247bcd8703e235e246cc8d91d4512f63ca84bd0201238622a879491bb01a464585228b83170451945399f0214e216ec2a705b9037664b80dc8b7f167c56544e38caa138a14fc02b053d0f062e98a9c84d70f04135445f88be24b4231892e84d716fc135858888bf117c22e893a91871d4c38782c689c7138c251481f9cb2038c6f140d183c2034c068444b89a6207a1bec44b0dcd0c1e183837d00f6230a465c0e31a7d23264388d728ae7149c2b948938922092a21ac89301c210d2463c08d03cd102e6de840a8e5b1a145e541df80220094025872d03bd23166688ad49133226458948c385760ec245dd0a715f922de2f38b1c914725c41ed489f9cee038c709489b8d0628f244ccb0109b22bba214c5230a3a026c2148452912f31040f88c3a8ef71dec07380e31aa5224e4fd89ff1b6520a671380e11b81130e0fe81f51e02130c76e411d823a07c441447af8f5e2ebc19d488f83c616ca2b4c6ad12f1159e76680e51bcd15962b285670ad23c7a2b2cec70aca3b4a444ce7d01c638a2443c4c31fe20cfa442cc3303e207cc74e428b910a07cc14548859b1e03846f748839e1e384415e8ece910301e4044819890ff44b40cc487d94ee228c53e4879885214723e1c09b0f8504860908f491e0617f47a14877890a3c7a412c5a50f21208e0188f7906fd165e2cb852710451fb634284cd0c391efe08480268cbb262c3fb88db020206bc024803306a2150427384991aa9186e30d84728c9f209420245cb8b92142227cc67f0b9613e2098c1310fda284c2d1864f0cba1efc38287ed05422b523f6c5a30b921fb2439c55311b521a64c5801701ed21961d785b290bf09546bd825690bb03846d747fb83e63bba254c8db095204023f6c67f18a5043605e80bf120d040e06c86b3015e040a00dc01b021900e63fd803888eb14cc23a46bf8d5e1afa042c4cd010914ce29987ec90ab00fc4b1478b827a031a0a9c13d02a5184e355861281ff169407f43f9850a0fe220cc3e10831057e0ac878a813b057c04e418782b2061a056cf4101591c1e34187068b2718bc2c948539e623bf42fe8f3480b30164639412182422152421c19309a21f440538800907b1a5c34d824e853f090414f46cd8d66250c0b4833c8bef17ec78940199cea39c468d8e6b1cda00646e9458b8c7618c4366858a821b0bc4011800d0bee1274106810d011d20ce1ea8384905321a443f88dd1c612096008806289db322c276480b8326001a403c2f90c391fd605388b28fdb0dbc4d247798ba61de23f5c531118e0d3c76b47e989a21abc7d047e58bbe204239dc5c90baa26c22a5c5df0a95115603c808d08a90c7618e873a8dbf2e9c36f84548fc701ec373411f96ca047a3efc07900c91f5e32f84048f97136458944ed8fca0ee2176d02b05d9017e1ec837300be10321e5c4ed02e60f2a3e3c0e31c19125e12788bd04a504c624b81308bd3109c1ad45db8bb617a2275c5d309d5047e052811e8183030452d47c5887a297a100c45f0402420a3d2c2f90f370184269814a8d8f064c41d86c70c490c0e0c0849506051e3e21e8e0c8f0b034c70945c18f0a16e42e044898912395c0728dcc8ee707140e389c88ecf1f2c19e47659bfa07dc6ef475b859a069a01bc03702991b5e17e818510ca1b5a07bc2f901ed04d609a824e8b2718dc31d85928e67018c202424b88ba092a33cc2a30cf1002600488968e5b00243f144658012119237dc0090df5152e004854a8d8f002436342278012089a2a0c0090a8102de00480b68d87002451145f7801229ea2f7c009131d14b600488ca89cf002439944a98012214a0dfc009037d11060048440893b00247a544758012201a1bac00906e911c60048b9887c7002442f435f80121d6a047c009011d0c160048f56804f0024013426b8f361e4a133c5d31131078e2f08d968347174404383188187030c5194155810e1f1a07bc5e100c20952061c4750f1d030621e8a64810f19fc509867f14d218643e08a6e810b0bcc596408384ce17dc0aa407589ce09aa01cc00906be29d41078464806f252c0a7403582ce04bc0cb4019890a1f5200bc097197500563b380d6801300dc00c8085060a005400480c9002e30bc01a849108e216a443c4035860a021443e83e9182d005e0048083002a032400c8305002e00d440981e303261f7c61440378032020c04283050d5a005400484510cae032423880371066305c05f85ee806f006400b8037002a002424880c903c6230200cc019010a00dc01a8015001225dc3388879105221f406480bf01a6238200cc01903460c1200cc08512ee1cb200bc305002e002404281d103ae14b40618003006e260c45b87df003222144bb85ab03c626a200cc0850006005c00481d703a2260c3ef88b7018600e401b801912ee16ac6db8d8f0ad2370a00cc0090006005c041808503ae)) (q (ReplayFast.packedGroup 6 0x3ae404b81ba83530264765841500ee07343a7874d0e621adc82481ed1d72024c04b8d271cba0f8462e81a883db098412d82850a423b4c04c8ecb0b2a086c76283df06921d0c1b481f70b81073604c8ecb087e0f841ef8d271d8a024c75c8261041d03ce04c8ecb1d9e03cc693809301223ae40e685fd0bfe057c7698ed11d92086c2088ec4839b026476584150e96058e38f82110a85057e04c8ecb0bfa17fc76987831da103ce04c8ecb1d9e105403d803d01e6379c0b186d103da1d2c2b7843f07ba0f941f08ec51d92145c25584df08f6215c76640f381323b2c767841500f601e4039815f1cba03cc75c81cd0e3e08465b28e3c841f17fc769821b1da1073604c8ecb0e9610fc2fe875f07ca3b4c10d8ec483573ae401e80991d96105403c83e1122610fc10e82210e961b6475b871f01fa2e2c71e82e31d85057e01e80991d963b3c20a815f01323b2c03d874b087e0f947628857035506fe13d8eb6831701dc0c541bd8a86039c8688d84813302640ddc077031d06ae0768ecc8353056c2a141919c7a2d946f3418f9cba062e2a180e702b70c2c6c240f9835603e2086c6490619030e14681c70b3e030a080c6ad0b5619da07ac671021e2212059c39b12ba16ac1bd40ab804e1f3a053c65708a1020608689250176271a013c649004e00e600188fc804f00e45ab82f90f36029c0138bbf01ed009e040868d00722d5c17c879b014e011c0308649004e29241b783d109fa0d741728add0165009e01c8b5705f21e6c053804700e2262c05586090d86056c1b78027041e03d2055c98b04de0be401c879b01021a340388649021612f40dd408180722d5c17c879b014e011c038862d13420204055847502b619941b78027041e06d448181310fe60b2c46c40f5a13e3efa055c08100722d5c17c879b014e011c0308a4906de0f4427e80ab15ba3efa055c03916ae0be43cd80a7008e2924299866500c20f440408071020a06fc35840818c5a2684318803916ae0be43cd80a7008e01c403080f70fee0734524909f09520f443ca8a091f7d00e603084d305f2177c324808100720094011801107a212a4282868701e900e604082f90bbe192401c80030a0900e603085df1056020432c84d3081200e4217808d031601c436d830f0cb900e60c8818b05f2177c32487d90e5a142c24c803914921682040c071108202ac269806105f2192404086b10de223f43f681a90c12008c07ac0c9006d020603888410156063c29980808157040404c81bc8103134c10880ab00e2210404080f4831f01c42d58d4310e621a2055c071149221a2040c0711082086424c407180c2134c17c808100e20b740e781cd0aa613f446d8425063e063c0c485ef011e1fdc1068329029a02ac01180c881570be4269806101020b740e781cd00e2154c27e88db084a0c7c0c485ef0fee063c047820d065205340c98027089602ac451432993020f443df431f85ba0be45ab88e70f350b76269898b05ba2d5c17c879b014e018426985df12f210341cd810b13b90b762ef8649063d01c6040806109a60be42ef895d0a6614d4038800d0e520efc16e84e7065225e2040c04b00e6020441d81bc80e314cc17c853500e22d5c053879a80e3134c32485df00e21fdc18fc0030f2d01c60c4818f00c214cc29a8843039e257426985df046201c404681bd01ea119408489fe837b040427e837108ad01c63248071037a0c7c273461b8c86372a220c5e108822614254454788820402096c0bb11220604096422f8baa08ba15ac2b51bee1c2c2a386750c3508be74581c50e120c0411748779e5a21dc70a4249800609240e942638fde098c3d948c98aa60de2109c21311091da62508519088e0df2320c6410ed121c643888c894af12ac2724a51816e10dc28f49ad831e023a4afc1d3181e219e4af88671359257e0e4895e837f08341078609037e12a24fcc65713f11c5615181e10e2a3a2a527c5310b4a195c76b8117011a09fc1c98d3a8e0b1c143aa8c9c83ff166c14681e103fe3a2a3c3c645178d0c2614681c5045308a418487869493073c0e68026948f1f3c5bd497192e22582522ced508f637aa521cec303ea3c42520c0911bf128fe2a68c948dd31b24398902b068e0a041b485610dd128ee2d288d2947326440e289e09407001c10b4409808a012c20448bb91762bb24f3c6af086b192421a43eb88220fac5dd48138af62e3a208c41107be10fa221c8311f010fbe1f784428427084c56381f703e63162203c0eb080e17a60728d4088fb280c4094213958e11f41094297852e22121adc35b0bd2279a36dc08d0db525de53f897714c128d62da8089207d288e4d48a1781d60a2a508c72b192e09321e9c35d07a52826139891a924721046a144358bba3d6a068c4351246296c52f80d114b928060f080d31a81108621184211e3527fe26688a293f73b1c20f8ece93f316941cc49e78866147a459cb65219622ca4efc48b0d8e081a12ac255002e095a4eec5df10bd14d64ae8027039e11d21cdc5df0a6a07341cd49d78d0a132c0f1430d89a60c32096cfab025927260e481c712a1196e32d85008817102c227487180da21c41128d94802b00547d380d693631a5c3528342935701240228252931f083c45845638ac6284a02ec4d300ba33324bcc06105f2134c5ab897902952616269805d198d) (ReplayFast.packedGroup 6 0x2832081d0950636040a01ac14b072a025401a414782f20c4209dc6490fc903fe0f0800881fb35fc0f88d9081eb133c57f40f383e63bea06ac5f50b1103362ef80b798861cfc07f803321e902c6621839f01fd02a62ea809e8147072418c861917a502862f3829107750276069871481332d943da831b07b50246263856280ff303c03ec1f718e101c646086d90b5203d202bcddf01c6395202acd7703ee366a029c05303fa07dc75a40539e0e07ec750404b8d4a1a5c3b389b0808f01e413a896a806b0ffc0d28b36802f0f2c2724013884e422a004c0991cba012c00b8d27007a002476580991cba015c289801303320afc0a8816b02d23b3c7618de7006a0ebc1d183a91da23b1c4fd8ec5090a0d1c1c4902b205e097c1328eb9095a279201ac0991cba015c0048ecb0a26004c45481988027026472e80091d96144c00b8d2700ae307c08d80131246115c227808d081e109c212842b07ba134c7638ec91da6014c1a586c90d8a40ac35e8b6b07923b443ee8a0300e2223a009c0091d960ea476283a31d8e0d1c1d78ed10026026472e8513002e349c01e80570ebe3ae44f28a350f0200d425681891d8638f413280b7025e3b4c6c282b101c2024201ac0131d8e005c693803d00123b2c04c8e5d146a1e040c48ec3016e0574769856504da23ba004c009002f026472e80170582361200bc0991cba038403f40098132397400481671c7a028c6f380e11b0a02840b58ec300aa01f405480c7023606243cf80171d6d00260518567008e3b1402a80a31bce349c04c8e5d00ae307460f80e11b0a00c43c08ec30012065c2da8035023604ec09e85070a2a38f43548ecf0142105404e879f1d923adc1a8826f046a127410b4009813239740238ec500aa028c6f380e11b0a1e040188009034e0332004c0550132397419b80a31bce307402b80471d8a03846c287811d8605846938c1f0332046c097899d1c7a02840048ecf082a1e7c75b826f046a280a004c03d00ae1bf476384130f3e3adc1378009044e3b4c764826d216a2e02051c09905aa397202ac0991cba012c04c8e5d00aa01fe16a8de680ab015408d80471d8a03846c2852100fe3ae410d80a280ff0eb46938ec701620dfc2d783510ac210647644055808e3b1475c85ff1da201541d6807f1bce03846c288230163154c36c407f875a26d40408d8480ab3b342b380eb1b0a0294583404b9d9a159c07590cb1b09011e69383e506c210ec04c8e5d00aa012c03f8781008e40fa025c0991cba02a41f2803d183a307c3c08ec3009608743e486cf209215ac21f84f1146a0cdc19780b1168605440b48fef1bce099407082351b0a1e2c35440b1813239741978337043a1f243628ec30152307460f81890bde02c4132826d046a3b4c354899d0a5a10c40998d851d9e3b240bd8e3c81633b0c01e80b08097026472e87811d8602a401e80570096046c3a386c505360964058c6d102c202460ae81908097026472e87811d8602a41f2803d00ae012c3a6874b0d6e0a6c12c826f04ea1b4407e8eb71da605840ae8ecf0b7a379c71e84bf1d91012e21f84f110fd011e76180470092012c4d38e3d1d6e101416b884e80ab349c75c80550e623ae4693809100ab0f94364805518a217f410e82211d0a06fc76940919d720f9404c8e5d20561d7c0fe86d9012236140588ec72196159c1d385fd10263b4a058c34708260e2c1b3874106d2194415487930bfa15ca048c0991cba307460f80eb01c23b346f380d51d8e0e9c0488147004602c42ba834c81ab0d1c1b4853b192a051a054c417082a3b4c2968ece813305f40738d85212a150a02bc077031e02646c2805701c202446f3409980ee01e403d83e31a4e025c02b86310c7602647658073183a307c05480d501e606c437d83450a42075c0e8853b0aa6087476283e50f92157c1b440f3812e1b6206ac097005e1b62048c0af028d016e1f283c70e8d015e02b8ecd00ee159c075815a80af015c03d805b0572397202dc17d037a397202bc0991d9601ec60e8c1f1d9e016c27b84f31cba3b3404b8eb900ae3b1c04883a710260d042c985748123026476585ff1da1015e04c8ecb1d9e10f403b807900f6026476584f71cba0f8c69380971d72015c10e822504423a1475b827b0145015e03b807900f6026476584f71cba0f8c69380971d7213cc766841500aa1b24815875f0db20a2402b84db0e820e3476285610aa60eb42d7405b81323b2c767805b1a4e035472e80971d72024476481ab050e244a048c0971d72024404c8ecb082a03cc21f874d0db2412402a821d044206fa079c0991d9601ec1ee83e502bd03560be818a81233b4c0dd80990bfa3b2a02dc0f31d8e3b3c04c8ecb01263ae402d8091014717f476940919d9e3b240488e5d02b2024c75c80991d9601ec03c80d51d6e096c87680a281ab024c03c86d9046e253202dc0911cba05640498eb901323b2c20a807b183a016c21f85ff0bfa0f747688ed303523adc4238163205603520d4c76d115a32142bc81de82c701ec1a3815f9dc63b1206ac0991d96024c75c85fd1da61b8c2b0883e80b7024404c8ecb082a1d3c3a5902b02c6024c75c80991d9601ec130825b1da63adc02d83d511e200941a2823b10de1b8c2b080d480b7024c75c825b1d6e0984769805b04f61b62079cecf01e606a4764815f0377)))) (q (q (q (ReplayFast.packedGroup 6 0x7140e48937112a11644c842db818e191c35682d909a6043c00181e3056e000216cc0c7177e00e442c42b7838a143215ac2b70e121c0c2dd870f05620ad4519849516210ad624a8b0885630a8c32a855c8003015484a8de10236038c72b8323066204e40978ead110a3a746918e3b0e56000474a42ad86060a5e4cf8ac8841f0bdc2688103032611f2100c2f70d5a000c08641d5910207aa0a0c04f025902ce146895080d71f3c4b8806c805b00b4356865708a216a4539402d80aa0504059802d192a036464986ed00d611f41988a1680d701ac0a080b3005a078464a80d919261bb42f48d8e80d702cc0a0806b127e27c454b8ae901760a8c15a8ab6805b05040638055028200b4035820106620cb40ea890b13a2083c05e89da841f242c036804f05a6255a0eac055028200b403580b303aa0804191820f065a0cc438e893d152a02ec0f0889100da1c2402785f5132e074412b8b710d460b72107c93f13e22a5c57480bb039201b469f8d79009e0af44cc81d11ae108060a0802d08fa07565b2909501b20b5401081e9023a2502059ca730d5a16ac228862d0166234c23f86a503aa1acc897816683ab29cc35685ab08a218b4059805511a60504063802d03aa0cc4156824483ab05040d9c0c708f902ce02a80b310b20364649814114e6031c2d581b3039f0cc423e41b3818e288a059c0551926050453980c70b5602cc19882d5144502ce53986ad0b56114431685df07860db41b081cf00d602cc17a8c930c5e0504063847d12862d9435987b5015a022c46a83850f9e0c340f089f1156e2b6c1008a2e80d729cc356806b01d316ac107845080d7050407486ed192a036423e805501d2325406c81410dda00b403583310f9e0752074c055005a01ac0a080e905ea17844eb825706620c840d98b65212a073408e82e9121624fc49e845f120e22aa074c02d00d603a40d4829681d300b403581b3212a0b5407441b3805a0a5c035c31503d2324c64b81d10042036421689990562255a016ca7302821ab4035802d062a07a464981eb192e003c03c806505b2018a035c5ab08a20fec316860309da177c469839d0fc637e2016c141005a1bb40e98c9509f21e8401581d701b206c40d9806b148211f2035c05501b2191c4eb8469144619ac001863c805b29cc0a0802d00d60a5e0a08055018e091616d847c80d71ab432380d90d66003401180770116018c15d800305ea17840f18167048a0ff41d8402d82821ab401680d9063e003417a806a805b050418386ff005a268c14b430780aa29cc0a0830706520b6e19882da86530c1c23e431f81b2059c00689a28633008c188c0d908f90c1e37b830680a3014418687cd0d890c366c780ed1ac507560ea828b01ca1e22177c1d503e60c32169c255062a07a40f581d105a6003c3ef42df862a2f0c37c888a81d303a416f42eb85de3e443b782ea861f15442d7430d9b12363c6c68d8b1b2203942798d4107d62d942578d5885bb1ab430e858915d50ad60e485d706ca0ad2074c88501d2095216dc40711090b2e0c98362857f10f4280860702fa16420a0ca7302820afc2d48aee857f050435684510cae2bba12dc1c904b503d600180f4856701e40a34141828229ca06ec6f901b905060a089f703fe266a158c71d132d0ab618a842d1335080e6b4825110361b543fa847e82a73d0416d4141828216ac0a989f6828327dc0a085df02a72bb45798527109a2d342c441418d5a1144315856105ee1b4c0a08c97157a2b9c2cd81e109363b7a0a0c6ad08a218ac17b8647168e23f4316856102ce26ac0a0877703a20aa42a58153108a166c10142a989f20e0412841418286050423e420381da222209fc05506460c844428c95177e419423e4055840604fc2b486ad01fe0a1c0f4805505ee032a02acc93192e0152144cc95177d0a161a68341004a231a101c2030ad209a6577899f15a109961b2854908e5080e2b48a0e827f15a409f8a0f027e15a405f8ad0827f15a4132813f0d5a276c0f081ff0012263417a8286827f0a1408d82650d5a0e1c318856903c2002418a86f9192607a464b82871116003c0e182f504d204fc4ca80c504062b52142c26505121b1c564849505090a261328938850f1be464b833a84cb02fc13242858ad209ee0f080091926325c48e42658d5a0e1c4fb827b140a1234132427b8d8e1f3a132c0d301fe1aec707426193ae139212fc0d31a9d096e0e2899684b313644a241bb8b6e05a425881ba83ab07541454255986e306a11dc12f018d08de24a82b2826f0be43518136846b14cc27c42278cae0dda110c67f0b9502862e4859b0141086e066873e842f14c40d2418b9c4203840c5421189a2201a0efc5ab03bd083e316860280df1a5c12a806e83db1f6c42d41df87d21da207cc49f01f107466498a10839b02bc06c41bf8a6228ea0dec6871c0106ee34084e280eb166c03a41ab8baa2872066c5a5149e14cc0668fc2835344bc35941a58cae16943f583bc833317441e041978c8a17542ab41919c0603846d14179937e0a8c0bc418f87ee185440a418b9b5219c46df417b817e2b220bcca2d0f822b220b5c8590db105a615684a2814f1694053416785aa250c19f416382c6106c2118f3882c73cdc20e8f3e82bf2fac539415d9df607dc755415b83e229120acc5650a79054625989af038a) (ReplayFast.packedGroup 6 0x35a4035c6ad025e11f2029c6ad006e04bc05580230022032423e403787d201543568331065a00dc2d584510c56187402980ab01323f0c46040538d5a015401b801703260cb42d584510c56187446e859d06620fa41da836d0bd6031c2d58017005a09442aa8053118a267c0354037813a00da055c3e90d5a02aa04ec19300aa0cc4356802d025e0fa437b80cb0dda07a410988c1056a298c59540378d5a04bc1f4803701320274055c2b505761114595409d80aa13e4122409983d602342604037832a064c02a83310d5a00b409783e9002e00dc6fc806512c6084a01bc3e900aa00dc0e886ad066200b4097821300aa0cb41918153031a0cc41f4801709f20e0400183b11b2e0c1411c85eb050500de0c9805506621ab4016812f07d2005c46e81d3006e026440b88ff07e2195404e409985b207bc069825f08f2352a01bc1d3006e205c06980eb1bc100de06981a900da097c6a28491044a255200bc0f50d5a015404c84cf025e11f41968017000610d200bc0f500aa005c356802d0132133c097847d032a0cc401b80ab048a1cac10780b307d207a44b0800f00c610b2059c0e9016503d607a80c68167034c0598ddc81eb1ab404c84cf025e00dc055801705ee0b2c0c98bab0912279c074c77312a1026602a80990f6a005c01b8647000603a423e832d01ea2d1c50985dd03a609143958219086e10bc3d840f58d46134c2658f8f09d103a60748201018d03a600b8a0501321ed40ef4099805a005c502849501d2132c04c80f50402073c0efc037002e258401b81d3005a12540ef81e382a212220efc03700aa0cc480988850e5610b20e7c055006e005c016847d04be0cc41aa828d12c103d607484cb005a02643428017140a125401b80c701ea2d1c2ee81d304be073c0d4c8ff038e1fba07ac02d00aa125419687cf17fe245a074c02d002e281424a80e909a60bdc08180d30d26389a074c02d002e281424a803703be0364359802110b202243498fe5045900de00b802d13ae00dc502849501d2134c06380f50352077c16a8cab0d26039c73d41df818e00b450284950d2620a20d4c03704c103d607484d3006e275c00b84e5087600b40638a05092a1a4c6e0823f046d03a60168017006e281424a89d703c61a4c2728cc8806f178417a80f4802f005c26780370d5a00b400b84cf025e02ac07481a903be0fa428c8363088e135c0ca81ef040a197c3b1801106d61cca102c0c7076e205c2ca82da83bf077c0d480e9002e02ac356802d099e04bc063808102a2205a0f7c1c9120a2f3c51c41df8352005c26786ad0672077c595852308661d440ca87370c9d077e02a81a9002e02ac35684cf025e21b439e86570dee1144102824483531ab400b84cf025e02ac16581930d7e191c00187e907fe1f4415b848881d3005c32385dd00061fa4074412f85aa1ed428e40e980aa005c05580c70bba133c0ef864700060ccc22d8303046902ae32381d310b2177400187e900aa131406c89e7065a11f200bc6ad015606a400b80e903a5005e35681a9044e02ac00b81ef025e015464b8321005a094c89786b3060e3ab474682bd1bc1073e3e78d7c825f1ab40d482270156005c097802d060e073a0f7c5dd0b562cca0e7c02d046a071447f8d9f03f207bc6e18d8f0b560b7c16e41a98156005c097810f039e06a418180811af90c0e0e288ff03ee367a129c905060624da11acd7d1d3a0a3447f41a9825e02ac02a8331035211f20e7c05510b203640e786ad03a6029c649810f10b2036414540ab825e1ab417a832f0692094c2288657192602ac0b38a228157275c356845109ca18b402a8235021e0cc41a58e23015621f46e0434b934a0c4664a831084a70d240978037065e1a4417a80550d5a191c3358253014e1534649834b066211f41a8c31b039a18f21a5c10f0d5a059c1454253825e0cbc2f080370692015434889d70c8e19ac22181d70056325406c810f05ea073c129872b05150d261a485a9065e00dc34889d70c8e015433584430b5632545b981d700560d4406c812f0382005c1a54351874a1f5a1a5c02d09ca0ec421d847d02fa0d2c45d889916a61e3433a867b19322b2424a850086971f3c6a84349825e00dc19780550d5a114411a862d0cae180c1288c9508020dcc06c81cf0e410cbe2f089d7002e04bc27282f50d5a0cbc0538b330b56043c19b83458e56325c127433790fa08b211fc463047e117a197c3370cae0cbc3f782db0b320fc2197c65705ea0cbc16981c9192e22ec07e43378d5a11442ca82db065e072445d8dc101fa043c0fb85a9192e3682197c02d1afa0c1e248849515910b6e3f7857f09b900de00181e2802f04bc02a86ad0c8e0bdc26986f10402005c5ab89d700c20cc401b8c951315005e10086ad005a04bc26986470de20bdc081801705b2074c05f8ac9092a034c6f042d9838a072425d401783a60b746be88171a7e043c23d8d7f08660ad41ac8357002d0ad621987630b521bba097c2d9018e080432386ad065202e437888cf025e23447a3412f818e04bc0c484d30c8e1ab401680b90de2080419482dd060e0b6c451862f08a216542d482b485b3031c10086470d5a0b64194802d01721bc416e909509110ca6356864700710c1e06384d30402191c35686f1017200b4001830703c60b72183c6470d5a0b6400080c685bb)) (q (ReplayFast.packedGroup 6 0x8ac096894b0fe100d63228db08053018420588da802f026c22785e10815004e5bc8b7d0d510046166800180261ab432b8451005215dc02a849f0002005c0088227089e029c1bc810f0c8e000c53f835108fa062c19880c110a60d94530402d835a22f2014c6ad0026029c0148c9501b2089c0008011021e0142014c029000200b402a80110d5a004c113810f002e01c4198803706362d9406c86b30f6a051408e8023011608b44198034806f015400082448053000402a802901b20912014c011002601c400b86ad044e043c323800d13462d7c4a584e5066d000600886ad0026089c08780a7002e26dc06380030512000409c81430f7200a45a3802116be221c4424001806e1ab400980a70512089c008810f018e000c32b84510c8e1cac2bb866314fe000406489c9001e09341498fe4806f01543568013014e0a2411390950022043c0388331112d004e008802d002600dc2d589cd00d22b2464c87530e1e0ac453c4069805a005c0088013006e16ac4e6810f0546195422780d300d2078416387110e26183c2fa858914d101a63e28a671c4202fc84a8dbe806f0154009866b0b2a004400b802d0c8e00dc034806b060e000c04c8083140e02744e9409993c602744e7408380d6283c016806b00220c1c00b80130b2a149c04189d880d701ac38e806b00aa00b400b80110026165403480370cd6191c183800301322a3404ec0d303c210f4710870d1db1026601684fb147a00b40088c990eaa1df43ac86c1002e004c2ca8069060e1ab416f813f154e0afc156894880d72c7401680170022004c2ca80690ba207243838037060e01ac5478a2701a610f416f8e21188a3abc5b286b305d608c4897406b817e19e2034ca051592066422e806916122a7c0e480bf04c901a63288c990546034c0f088c2806f004c2ca8011002e00b422a81eb07421acc01b8a0515920c1c64c87590b763eec5848a9f03920d946354037805a125401b8c95177e005c00883a10d6611540f5805180aa11f4198828a806f00b402a801700220e84359845503d6004c2d783a504260cc418388968027004400b80550d5a00dc009805105522304195809900d22e9c21383b502321b5412240698d5a015400b8011006e004c02882a911820cac04c83b707720d3c40d824480a3043c1bc8a7f0b3e25dc7994013992e192c00981eb08aa0edc0878120806f1ab4008801700a200dc00981eb08aa0eda01bc0170022014401b806b00d22302035c20b00d500de02886ad08a218b431582f50bbe234c4ae8d97192600dc04cc011002e1ab43598167011601ae5d386e6806f00b40088307006e031c09e84cd09ca2224261859b1131014635684510c5a005c0288c9300d2177c1e18f9b0daa036401b405180aa005c35687751f360dec36a80d900a101a6649885901b22efc01bc05508fa0cc4511403584b2251a009c0990cae160c22840118026004426886ad032621e417b86bf0c4a005c32380030fd210a4229803505660cfa008c013002e004435982d50f6a01dc04584530a3500460098081005a004c00886ad014e195c2288595018e29fc0aa863f138d00460098017006e0ce41a082851f8a0d34436807b0022019406380d0806f004c016803700a7272c4cf8a66806f015400980370006031c323847d06620cb42828053061e324c511405380aa031c009803708fa065400b82450f7607aa028c1e9048900de02a80c70026005c01b808108fa0cc41968a4105a601a201bc0c70026005c01b837b03d2015400b847d048a0cc44648a22806f0144063802d192600da028c055018e004c016824501021cac64b81d110e225444cf8974806f28041f881e101a637bc6f58de919fa28dc6f64013806e1344063806b00261ed423e401380d6014c01b84c909a21a9c34886a307d2005c01680550a36111422680510642250c37c821300262302028c0c700a20c6415d40518d5a0cfc7b68c97018e005c0168051013a2ccc1da87cf0156046406c40518d5a0cfc7b68055192e031c33587cf0d5a0cfc00b802d0c8e23dc07e816501562d940e686b3063e04741e9912f00da215410e8051083e058a055c81702b6121423c8d4e80d7014c01b84c909a21a441f480550c8e143c03581e9178602640dc8831076e19ac31e406b80aa0cc406387cf04a9014e02a803709a2031c26483e9002e1ab464980ab00a60cc4287806b0f9e26a2035cc93018e16ac27c8c95070203641e687cf05dd014e356802d002e00dc05586a700a601ac19f40ab87d2140c1be85ab09f20e0415a83b080d70a7c26880c70d460fa428d84451eda0c4428d83e91926070406385ab08a218b41ce83c306c206cc5b280d9013a01ac05587cf018e078418640ab87e224cc4888491197102760638bfb07e2300c6c8406b823e11e44354053806e1344063894308f900de356812f006e02740298c950155014e04e80530d5a00dc28e802d10f2015409783e9019602cc109832b0642054c03581e30bde05cc40080c681671ab4059806a81971ab401b8523089a0fa400b80cb01ba27cc0f440cb80aa027402986ad005a000c09780170c8e084c19982470bc502ce06e80cb03d102763568037000604ec097809d10b202ae5df847c813b005c35680370a461134001813b0b5602741f48251175a1144316812f08fa080c063409d806e) (ReplayFast.packedGroup 6 0x23cc06b80c90f66034206ec69f0c921a543238c0f18162184253839114a23762060c0c101ab191c324807700f6025c07a829501ba04c44338bd101aa039c1858b6c81ef191c1668bfc81eb025c03b8647059e2f7c07380b3061627b2074c5a31919030632486270c46191c897820b05360304023886081bb19245e485ef03a5035632480e701c62d841448b90816702cc5cf40d181c62da2066c69f0d421a5434e80e701c6004c1858b9e80a71a7c32486a10d2a191c34e80c700a5032e5df80bf00250326324864704c62d82062c6290d42191c139826f04ea0b9c3f9860119410306324864712bd02ce0718bde813f179c5904087916e2c62029c2630025013e0438053009e02cc10d8a7f03462732043c9cd150a172404380d5070501460f080ff0ce2364a027c9cd009e01440d18a7f0d4a1a5c34786a30c3a25bc2e38087013d014635186a50d1e068c53f86970c3a25f40e286a30d4a1a3c0d18a7f0d2e18744be828f0bba29845428645010e08a42ed8673143e24a47d4805109d602060858042809f013c2ef80c114fd013e0278081018229fc4bd81ff05463a2c54087030e1e02cc53980cd01a619544ac82168183068c040ca13009f013c040859f0e462732040c04f05a21a9435186970d1e29fc30e80c0809f013c040859b00a7014c5394081809e165405986a50d461a5c34785c70b3e29fc30e85dd0a6202040628193019a0694443837b0a5d03160438007018902062e380b30002122c0438a730102123c7a389c6818b26ec04f8964809f03142ee86a50d2e1a3c351861d0166171c04389cd12fa2984322822f03fe0a340e28701009e2a0c53e89290b4a064c08180cd103d031653f857f1399030654289cd143e0c244be40b382622a1a056c6af00060842055c2991d2d029e1c781d8814722ac34480a2813b26a40708215032100fe062803f043e34ca04dc5ed015901560e580548133169432b8612810b136411b40839de6187c29b4017802e2432037c28d052225ca014c5d30c8a10f4014406b99260d12028c2a3051e0c5c17d805080d3079c18a81b71799018613e82710385017e2d58371134a18b41cb405d93f21a5c39f40558bb2131a028c1771e99010e4fe8adf133e2b0a020c0bf0e0900fe06283f904463a5a01ec3e7018d00de17a86ad0f2200dc14381f5001100ee14389ea806f00dc17a86ad0f220a1c366889f064e1bd201bc2f50d5a1e44143852080631a0c40a40298e0e1e1c5dc87ab03f21812013c6430ab1005e0988027006e209c00b8809007a08ba013c017004e201401d803f007a05fc05d81250c421c9c46f4027804e0714424402790921914147803d0082068430c8082802f009c00b803f008600f446b8803116a24643b8868b0051009e424803b006e21d4018802711c900c609486eb1f523a1c45a40278062218c17888fb0006009a01dc017100500c600b868300621f84322891f0d72156400b85c90ff900c601f803d116a026438d8621005328644244027899208ac57f401791f600dc0288017000e005c01e804110ea207443180551091005e0218017007a01840358027005234e200bc017007a018402080271a6201ac0144017802e01ac034802700d6018401f803d1a2a00a646688e509b2235a013c06b09c9005e0358061010a026c0138449002d009e17c809b09a6022c08286cb0299005e030806b010a0be404d84d3007e00f400b8d150f4a05347ca8d0f219633e424288cc802f021400b82e30f4e1fda00bc98f020e018403580850136009c2698113002e01e428880f70a82075c02f8028802f041c030806b010a0be432386f10226005c46d84a900ba00c403740178076041c22086870136134c32386f1007a0fb400b87f705ca112c1ae86570cca0c54425409b8076010c01e80411a5a215410681050a8e2232042c09b00d7018417c84cd00d6042c0a588410076042c42a80a7007602140858855045635a43bf809c814f133417c810b0296044c1e78219013b133417c810b0296021424c83db177e18ec12b8471105901ae0358027008601044768cb111e901ae472806b1139026648f884880c3018404c809b91ca026c44e40998132018426688e5013a0184053843d1139029e17c8647007e010c0208e4b1c8208f411987390e5a390c72785fb1c8e19bc726409d87e60e841eb409b807e010c01e88d7119a28944b484b48133018401f80430082239444e809911ae23d42e984b681332274085806b91ea010c01e8a250e8a16e482985d3007e01042e28cbf10c50146028800305f201aa034cadd1aaa3efa028c6ab008600f40208051103241dc5a48c4920ea3f8431c880c80a300dc424806b05e601a4179805080d301a4413880510421a0c3218083807a01040d585d51eb901a605f806910c5015648f8719060206aa028c03f0082203c3ce8850806f00dc47d803f007a0144417808302561fc2028c84900a20152041c2f7000601ae11586d280ab000405f84a102bd00de472803700aa01ac0218169114101c6252800080d701ac0218169106901ae021803f12321dac3ab80fa80ab015445c40698e2e247a02ac839133e2292028c75d0d6a0a8201bc8fb0d5a191c01b822b12960144401803f007a060405e81270dd61d5c5a8812d1069014601f803d140a04ac3fc403795921ab4323803d105e))) (q (q (ReplayFast.packedGroup 6 0x167c0278ac9017e01ec241848b011e004e0098b0a811f012432b83990d2e120c2988c43073e163c07c8d1c80f72b2405f8aef060e004c588404d8092195c2d289f90fd615b2024c0dd0cfe027c026804880f302d4084403385ee03f401940738bbe18dc082854b06a501666ef80e11aed005e03d807900e60bdc00b8058810b125c0d6883c80fb1f2c57740678ad610fa026c5c901b901263a480e88057118c0424017831226b2008c0830c2e32d2007c7cf000602e400880170d5e064c26882f70fa2147c04a862500fa012c1ff8067114e003c01580d50ce21f0c44388c0805702e43e88017009a036c117809e802302e40c984d105ee05243e886af002201e403d8093028e173a008c0b90326134417b814901da00445b280b280230bdc0c987d109a21abc00880030095004606a84d10022064c41d835f002e1f4435783210ce219b4001807d0056230437c804904fa023c31b80c11a3900ae0e9802b0bba019a076c0b90022064c26882f7029205cc00b86af034e0cfc5b2820b0536000c138807d0eb619c43368113021612e4076811501ea153c0e941158172064c01782af036203d2089c17302160202008c0110d8d012e1a180330126091c025410f89561352085c4ab09dd04262558468820f12ac1ec404387b6010a082c467008503f6266804281f71a14021406984fa01a200fc01f02a503de0638a46811f18d404740f589261dec07381fb119503b6084804281d304c456b40dd8262284c1518af10f822b4a06dc1311371027e0988a14810f027c04340d78e5607a437c88b081a3088456a40ad878a010a01cc20b20be082200bc0ad009e005c06a83f4802f000c02784d10072091c3e8824301aa005c45980d70fa2210c0c986d500ae034447440d7809e0b3406ac4a1000103460988b2303922622066c0bd0c22124433e40cb8aee160401740c98942013a062cf171e2a12bc72240138cfe004a002c00504910306002835a814b00141f74015800a005204bc0050a71023e002858a80ff001418e407d800a1fa202dc0050de1014e00287e6809300144714047800a1382022c0050b6100f60028332807300144084033800a1aa2017c0050c7900b632a8544803b132c0214017800a1abc01c40138b92020a005c48b01050016002801d0026002c00b80490c9232542b0864703fa07cc6168c39001230542d98289059e2dbc07580e701c230c45ea8b95075a0e9c1918f89184a309c6108c3508260a040b282ec800b004c00580050c92191c01681d3035e42cc10e87d3006600bc01e8c6918322d2c62f8b7503ea1f241f28c710dd2013c63180eb074e31b201ec02d035e1f4c01780330c92074c10e90b3003a004c005864703fa07cc6168b45184a2dbc61c87c907ca16cc3748c2701d617f42bd83a7199500b60098016803b004c00286490c8e16b4430801c802700143248647002616b4430831518e2011400286490d421a740d6803c8027011c01680130092002c32481d300a615f402240538c92074c029402d8092011c00585830b0e330c2fe8cd280270124023800b002632b4659857d0bfa32da009c049008e002c016857d009e0ecc0098044805b087402485610016192402d807d00fe329c140873520921f240fb8b5d005a304203fc5fd009101f632382cd1901016e009805380a607dc60340538bfa07dc6084049800a023c62a4047800a07f40058c69009e16542fc8c750b0e0ecc0028047002700cc06d400b8026002c00281fd008f07ec5fc400b8026002c00bc005033e00140fb81f11831002e0098017001606d47f8400b800a1a8434e824f01ee1924323800a802f005c002804700920ebc03e4049808e24540294047802e004c324864710ca303a00bc01301ee011c002805b009e001400b83ab00f9005e0248047009e01fc00283b5002e07dc62f40178ac200140fb8c5b03e230642be8c7501da2f6c1368005002e05840758b9b16ea029408a407f800a07dc636405b83ee318a023c013008e192432383a50b65014e002807c8093004c002807f0c92191c2d64047800a01fa022c1f7181d00f624b81d2803b31c40f98c388027023c00286490c8e315400e8c8d0b660ebc643801303e60022009c69f0d421a5434e803d01d6004a00ec00503fa3152005c13110cd001602780050016012400e804510f62ed201ec02f01b5001601e8005008e0cc40294047812e1e8a002c03d008e030408d80970c8e427c167819d000a324402d8b4f1242182c0f88b670011016e32382cf00b60314643405b89e20e9c1d783ad0a0e1084640805b18f5031634f86a10d2a1a7407280eb173e432c00940c18c8e0cc4060403d8c8e0b3401e80c881670b34498403d97be1a7c35086950d3a02cc073816f0026029401e40c18326277c4fa4047808e023c0744047808e427c06083310312014a060c047213e1a8434a808f067a05d4059408f8c8e0b32023c64701aa19240608867008e023c14e80c5059a03260668bde818b191c34f86490c4e188c35086950d3a0cc4646886116aa16fc1c880bf0b1e004c16081568183191c06a869f0c921a8434a869d0182011c14e80c5066232345fe8b550b7e325406540c581aa0304023808f0c8e1a7c34a80c9091621e410340478c4e188c0468293008e0312064c64701aa1a7c32486a1011e037484e8c95177e) (ReplayFast.packedGroup 6 0x156c0168d77039207dc805846b06d100b60248005018e005c35687af0f4200240f98d9a80330014063802703a6096c6bb401780921b94027401580c207aa002c049000a064c00084a5005a012400c8017000a0b5437286ad0326016c343801502fa0bdc013800109162af45778a99017e10f44d985971b5219ec6418e0d15da04f40cb861d1c3500b60248019002e001416a86ad0326016c00a82f7004e0254069878f15250066002819305ee009c564809515cd005e01380170062005c01c8a2a802f012400b8005032600b400c8b0e805b012400b802d003320942f540178092009c15180170b2a00140c9817d0c8a0004245801900761a0c01c8ac900aa099c4ca80bd152500ee0138a2b0f8228c201cc027017e063a00cc049002e00140c9803900322c3a01cc049002e0064016c049004e1ab444d8acd055601ec3a440198b56013a00bc04900060bdc0138037002e2af400c85c7168e134c4c34019854628c405f8900802f012400b81dd006e009c3228019127629c42848711054600b200cc2f7012a009a00bc049006e000c00a800500021ab400c80330076005c01c82b88077012407e800503b60b543178791002a135c056865f02b22bbc43b80d31c1a17e47094019802a00140c98a57002e00647eb81788033009c1528019007620dc55e403b8092009c000848b01661ef45644019804e136427d8ac8802f3cac79185f91e59005602482f7000a064c35680190dbe000400a83af006e076c00b81330b3a202c01c40198092000400a83af000a005c099823b03b618bc0c481930f6e0b5400183a30dca0bdc35680a50bd602b41438c0502b201f200bc049000200541d483af03b618b400b86a30786134c17b800503261ab436f8425085631f422a813d01fa06243db82d507461b9421d817d018a00640ac8ba900b200ec3d4853f10b900ee0248681004e1914000848b16fe2c3a00cc049002a00140c980fd027a06243db82d50dca01f460240178092000400a83af03b600140c986e505ee1ab42ce80170dbe02f408083ff029a0c94053803a802f01240008015075e076c31780050312064c3db804305ee1ab42ce863105aa0e8c372808d085600641748017029a0c940f3815900fa220a00cc049000200541d786e5000a06243c080690a41005e02482f70d5a417c19d8247007100560248005032601c2002c04f0092005400282f70dca1ab419e834304e60a6c0498145064a431c3708056802b012400282f70d5a000c00a804b1001005602482f70d5a00dc2d580010cd2000c372833d002e24c40ba8014802f012406a80fd14ae000417b86ad006e0ebc1d683a7043a0cf408d90c70286006402480d514ae00041d685ab062602d424088e909ee061c20a8ac9161e1bcc1b28066800b012437282f70d5a0cf400080170d0e020417082e3007a00dc33485ab000a04dc27c8079012d00160248001007a0bdc3568343006e0ebc1d3833d02e22f642f780d5002e020452b86870dca001402585eb029e10e46b48106807b012400b80d5000d005e02486ad05ee0cf450d8342800b012435682f7067a0d0c13984d3017a013c3728101007a2d9414d8005002e0c9402bc7ff001207c402b403d80920bdc356833d068609cc05e860c804f00f401389d8816b16541d780b4804f030402489e90c86284c2e6867f13ee273406a8a050002122c21e8ee712c2224c247802716fe245c05c86b902fa0bdc00380fd029203c44e140c1809227a40618a1313ee273406a8a050002122c356843d1dce283407d85df018200cc48b40c393d2284c02489f70002122c1b2845d0b9a19fc5d940758a56179c03a403d939a012401e8a13017a0404061895b0a5203344aa845d0d5a035402d894f119e190433f8655054e3d82061c049007a0404506804901aa0334356803d00b6040405e8a1309a60bdc13c80c3138216a40e981c70b3e040c0698de2819b012401e86ad01aa016c08080bd142627bc4de80c312ad02f61948048807b0124000803d139a031c06d80cd0b5611b46498a1301ba276c4858aef017a03862cd805081bb012406a8a0501ba24244f181810b36034c0f08e6505aa37ca06ec917009219fc000848b0b92092a066c04901aa033450240db8092273406a8a05007a3534066c9ef13c20304487403d8092013c0638001091617444f4803d122e02f45bd824b13ed03060c080cc807b012406a8a05122e02f401e40b5809207943e3867101c63892059c17b1409027e02480010ce201fc3cc81f5214a358a03fc049000219c41988881022e26a201ec04909e2031c00086710b3e00f40c08d6f0662220416a8117013900f60c08049000219c46b783310c65007e0248003000201fc01e81bd1b2e2d1c19684a5018e027c3e7801f02f206043cc401f8f9e007c06389a9016602d40fe8632816b324c0e98859035a0dd42d340b393521cac6d18d9d1b2a07ec16b8d751ab6216486e8110813f1f3c48b80c70546216c381870f013e24b401681dd1351027e024885b0e1619d4000848b08de11744a040958092195406982a30002122c35680bf0c1e1b7438880ef124e0b1203dc0fb0b8e00ca020c59b00f602545778a0f0b36295424a818511be1c940208ad0812b01242ca804f0b3e120c047848b141a167c529818511be1c940208acc80f701242ca8a050b36)) (q (ReplayFast.packedGroup 6 0x2814003848b0026004430d80830a7e323a000c00b0062006401b8001004a00ac047801f0d361a6401680350a4227ac03d824111e500d634d86970e56021413890a500fd00ce42b8058805b00a40e9812301023a5a000c0070016000425240158092045c0264001801600640158015005a01ec000889e805b06140008e7700fa148477c81f7022e3aa200ac0190016013c000802b0f0a005200cc00b00322b9c14b8a04803300cc00a8035005a0a8c32a80d30c1e1c4416381e1003100ce0188033141e27dc07f86d701ae270a019c18504d20a8c018865303c203fc1618c971926035c17e90f70ec900c6005803301bd0096005801d894a001a005c0070096013a004c0090ff601b403340078016013c0038051003a015464b800903c22c4c577848d125d007602780270b2a001c0288c9700120784012400b801600742ca8054803b013c793802700a20074012cb1d164a15fc507401d800e013c0288c9700b601e40308460800f017c027801d0b2a001c5078019004e2c7414885d118ae13d200ec00700aa2c4c0058aef091a2b42003c031011a0094023801d0d2e18b400383c308fe1cbc64985eb02b1001e01280470d361a5c003806b01fd009607f803104fa02340208025012216ba012ceef1dee07a40db8025062a009c003891b057619844758068808300c413e81e9036e0c54037891b009e009c3308c93006209f413f891d02ba260c3b2808700d2010423b80a280db00240798571117d001e0e98151000d014601580508017002c02fc0510056013a005cc8904f6024c03c804f012e002c036805f0129025e21d8097004e1b9a04bcc89012b283c40a8b1c81272fd4649891c8123009c027406186820aec01384f90ec100fe048803f00c23bba048c03f00c217dc78840418f5a00b2007c6430c8a003a000c0010081020600084fe80ff000409a405d8002026a024c05d0091017e02f804880fb00044a9406f800201ba03dc001146901e600086da80eb000484f407393f20122038c0010cb501b600088e080d300044ea40678002282a030c00112d9016e000864c80b334ec02440579886012202ac4870091014624180488097128402440479eea012201ec6ab009100ee33480488073199c02440378cae012201ac001149500ce000819a805b00044e2402b8b520122014c0010531009e2d58048803f0e64024401d872e012200cc00114a9005e00082c8802b0004526400f800a2422005c001002a39c40058953146a003c77a401581ce1f1c84a8da8801f17940fb81171d49002e02480c91e4203ac6d4909501ca3832003c00100de02aa002c00113d2292c0028ac9030600045258c230c8a0342002c9e9009200045258005159a026456880a115a9001602482a3066a2b441f4804e80030124001800100661ab417b810d00162a4c0248003000200cc35682f7021a005400280070bbe003c40380fd00162b2421e802b002e2ae2002c0490006000401986ad05ee043400580151592009c49d8005144228a4054843d12ce201c2ef80fd001e00ac00bc26b15dd001602480270016000c00080330d5a0bdc08687790e0e07042e185f5127602a40028a9112fe16240df8a8e800b0124005893b002a2b2401380a90006000401986ad05ee04343bc8707038200a446281bf1329000602480150002129402480170016009c00c80bb1256005401985dd003e00741518ac9000a000433886450c0600d401640198092009c1518017000a00cc0058015159200043388645003224ac2ee801f003a013c301892d006b14940dd40198092005c00280c70066002c00a8ac9000219c40138181055a013c544846d00fe027c6b740178ba6009c00c80350cfe005c7a340358016005456480271326050449a401987ba00cc2ef800f006a012400a82f50002001433880030d5a00cc30e810f0bbe003c063800b004e0bfc4578acf00e6006201ac04900160054564843d0ba6009c000848b0cfe00d403a8932806700cc01380370392167c01c80270f9e063a01cc0490ba2002c00a86ad00b624ec048403780162b32019c00b152600cc0058abc8067002c566800b002a2b2421e80d30092167c01381c9002a0014000867100660a2464a80d91c4a11543bd811706620272019c049002a001400086711d62378c1d086b2803f012400080050ce2007a00cc04900020014001866d0ac2166c02380508017009c00580bf0092186430b802717c60002005c027017e002a00bc027015223fa005c00b002a005c02485c7000200143388003004e122c35681ed0066261c00e801e802f012400280010ce2000c2e38d970916009c2e485d303da03f4063801d133e23e44ae800f03d20384554401580920354027400b809200040058026801f012405b804901620002002c017000a00641f8800f002a03fa00cc0390092001406380371b4e013c06a8019019e12146d6816d01bd00e60248005018e013c06a801500121ab46a386cd01b207c417a88591aed005600b800503aa005201bc0490002005c00280c7009e0e9c6d781fd03ea366c64b8008806307ac07f401980322af2016c027017624b200cc027017e012400b8a7315de001406380190b56166c6d740198092009c53980d5000a03dc06386450002006410e82f5006e16541d783a7075a36a46d38da50e821f541a3873500da) (q (ReplayFast.packedGroup 4 0x1c000831b015e000c01d802f00ea28fc36c40058002036401186b30116003403b8089000e1ed418d8b6500221a5c34c869b0206004c2f8825d002a0194002858d0726215c6578402800b013c009800101b202bc00180070636004401c802f0b0a14c434d869902061ed45b280430d0200f4004848b001e002c284877d00e210ec1d983611c3e001449c401580020364011800d00421acc044800700221a6c02e80af1286022c001831b007200bc0098699020614c42f880150d2e325442f4015804600340008021011201740018077063644bc031805304ee00fa009c00101b2008c00680210d66022400380110d36017401c89430116000c05781e70be601140ac80671485004600086b301b2007c01b80890042079c03a85208013000406c80210d6602240048c9500ea3f9436c40098022000400480270d66257404480751fca1482004c5c70012015c003804d002a03e404680328013004c0088019192600044a186b301b2022403b808b0be60d0400d80088033006400040138002004c00cc0750d65004e0248013000100460008011007a03643598021011244bc467807303ce05aa008c0010022013c01580270052074c009c6610db1004600e88cf130e0004359808b0112036401180211a9a079c15d85f302b21cea005cac90166) (ReplayFast.packedGroup 1 0x1700020c6c35980d9011200840578003000a001c06581e6800f000435980d9000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31761 : (runProg 6 (evenMask 217) (s31761,get4 s31761 0) p31761).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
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
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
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
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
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
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2614 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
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
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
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
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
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
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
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
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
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
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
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
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 10] [60] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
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
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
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
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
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
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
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
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h4 h12 h20 h27 h28 h30 h46 h56 h63 h64 h68 h76 h84 h90 h91 h106 h107 h117 h120 h127
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u20 (R u12 (R u4 Z155 4) 12) 20)
  have u8 := (R u20 (R u12 (R u4 Z158 4) 12) 20)
  have u36 := (R u20 (R u12 (R u4 Z161 4) 12) 20)
  have u7 := Z300
  have u71 := Z301
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R u7 (R u4 (R u1 Z89 1) 4) 7)
  have good : Claims4 f s31761 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4118 u63 63) u127 127),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1023,(R (R Z5399 u90 90) u117 117),Z1023,Z1023⟩,⟨Z1968,Z6368,Z1968,Z1968⟩,⟨(R (R u56 Z2899 56) u64 64),Z7245,(R (R u56 Z2899 56) u64 64),(R (R u56 Z2899 56) u64 64)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4486 u36 36),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1175 71),(R (R Z5698 u36 36) u117 117),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2202,(R Z6550 u28 28),Z2202,Z2202⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7489,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z625,(R Z4927 u106 106),Z625,Z625⟩,⟨(R Z1577 u63 63),(R (R Z5831 u63 63) u127 127),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6906,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3534,Z7727,Z3534,Z3534⟩⟩,⟨⟨(R u12 Z771 12),Z5260,(R u12 Z771 12),(R u12 Z771 12)⟩,⟨(R Z1763 u106 106),Z6140,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2648,Z7093,Z2648,Z2648⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4259 u90 90),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1079,(R Z5532 u106 106),Z1079,Z1079⟩,⟨(R u7 Z1996 7),Z6414,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z2948 57),Z7283,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4555 u106 106) u107 107),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1235,(R Z5734 u117 117),Z1235,Z1235⟩,⟨Z2285,Z6598,Z2285,Z2285⟩,⟨(R u126 Z3206 126),Z7521,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z657,(R (R Z4990 u63 63) u127 127),Z657,Z657⟩,⟨Z1637,(R (R (R Z5859 u63 63) u117 117) u127 127),Z1637,Z1637⟩,⟨Z2505,(R Z6949 u28 28),Z2505,Z2505⟩,⟨Z3613,(R Z7759 u28 28),Z3613,Z3613⟩⟩,⟨⟨Z811,Z5290,Z811,Z811⟩,⟨Z1847,(R Z6196 u28 28),Z1847,Z1847⟩,⟨(R u20 Z2681 20),Z7125,(R u20 Z2681 20),(R u20 Z2681 20)⟩,Z3820⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4292 u90 90),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1114,(R (R Z5580 u63 63) u127 127),Z1114,Z1114⟩,⟨Z2057,(R Z6456 u28 28),Z2057,Z2057⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7338,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z459,(R Z4598 u107 107),Z459,Z459⟩,⟨(R u27 Z1360 27),(R (R Z5764 u106 106) u117 117),(R u27 Z1360 27),(R u27 Z1360 27)⟩,⟨Z2344,Z6680,Z2344,Z2344⟩,⟨Z3335,Z7586,Z3335,Z3335⟩⟩,⟨⟨Z693,(R (R (R Z5028 u63 63) u107 107) u127 127),Z693,Z693⟩,⟨Z1657,Z6044,Z1657,Z1657⟩,⟨Z2579,Z7040,Z2579,Z2579⟩,⟨Z3666,Z7843,Z3666,Z3666⟩⟩,⟨⟨Z864,(R Z5335 u90 90),Z864,Z864⟩,⟨Z1879,Z6260,Z1879,Z1879⟩,⟨Z2741,Z7167,Z2741,Z2741⟩,Z3860⟩⟩,⟨⟨⟨Z293,(R (R Z4418 u63 63) u127 127),Z293,Z293⟩,⟨(R u7 Z1139 7),(R (R (R Z5662 u36 36) u63 63) u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u57 Z2091 57),Z6504,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R (R Z3094 u28 28) u64 64),Z7419,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u12 (R u4 Z548 4) 12),Z4666,(R u12 (R u4 Z548 4) 12),(R u12 (R u4 Z548 4) 12)⟩,⟨Z1485,(R Z5796 u107 107),Z1485,Z1485⟩,⟨(R Z2425 u63 63),Z6889,(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3439,Z7630,Z3439,Z3439⟩⟩,⟨⟨(R u7 Z722 7),(R (R (R Z5207 u63 63) u90 90) u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1712,Z6102,Z1712,Z1712⟩,⟨Z2613,Z7068,Z2613,Z2613⟩,Z3718⟩,⟨⟨(R u27 (R u20 Z926 20) 27),(R (R Z5376 u90 90) u106 106),(R u27 (R u20 Z926 20) 27),(R u27 (R u20 Z926 20) 27)⟩,⟨Z1928,(R Z6312 u28 28),Z1928,Z1928⟩,⟨(R u126 Z2818 126),Z7211,(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R Z4059 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4203,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1047,(R (R Z5404 u90 90) u117 117),Z1047,Z1047⟩,⟨Z1974,Z6384,Z1974,Z1974⟩,⟨(R u57 Z2935 57),(R Z7250 u28 28),(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4506 u36 36),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u56 (R u20 Z1189 20) 56),(R (R Z5708 u106 106) u107 107),(R u56 (R u20 Z1189 20) 56),(R u56 (R u20 Z1189 20) 56)⟩,⟨Z2212,(R Z6555 u28 28),Z2212,Z2212⟩,⟨(R u62 Z3181 62),Z7494,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z632,(R (R Z4942 u90 90) u106 106),Z632,Z632⟩,⟨(R (R Z1601 u91 91) u127 127),Z5838,(R (R Z1601 u91 91) u127 127),(R (R Z1601 u91 91) u127 127)⟩,⟨Z2489,Z6912,Z2489,Z2489⟩,⟨Z3568,(R Z7734 u28 28),Z3568,Z3568⟩⟩,⟨⟨Z787,Z5266,Z787,Z787⟩,⟨(R (R Z1787 u3 3) u36 36),Z6160,(R (R Z1787 u3 3) u36 36),(R (R Z1787 u3 3) u36 36)⟩,⟨Z2660,Z7099,Z2660,Z2660⟩,Z3778⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4266 u36 36) u90 90),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1098 u30 30),(R (R Z5547 u106 106) u117 117),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u71 Z2012 71),Z6424,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z2953 121),Z7288,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4562 u106 106),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u57 (R u27 Z1251 27) 57),(R Z5743 u117 117),(R u57 (R u27 Z1251 27) 57),(R u57 (R u27 Z1251 27) 57)⟩,⟨(R (R (R Z2292 u76 76) u106 106) u107 107),Z6628,(R (R (R Z2292 u76 76) u106 106) u107 107),(R (R (R Z2292 u76 76) u106 106) u107 107)⟩,⟨(R u126 Z3210 126),(R Z7529 u28 28),(R u126 Z3210 126),(R u126 Z3210 126)⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R (R Z5001 u36 36) u63 63) u127 127),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1642,(R (R (R Z5871 u63 63) u117 117) u127 127),Z1642,Z1642⟩,⟨(R u57 Z2512 57),Z6969,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3619,(R Z7765 u28 28),Z3619,Z3619⟩⟩,⟨⟨(R u1 Z828 1),(R (R Z5297 u63 63) u127 127),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1855,Z6216,Z1855,Z1855⟩,⟨Z2700,(R Z7132 u28 28),Z2700,Z2700⟩,Z3826⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R (R Z4311 u63 63) u90 90) u127 127),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1119,(R (R Z5607 u63 63) u127 127),Z1119,Z1119⟩,⟨Z2069,Z6472,Z2069,Z2069⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7359 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R (R (R Z490 u76 76) u90 90) u106 106),(R Z4614 u107 107),(R (R (R Z490 u76 76) u90 90) u106 106),(R (R (R Z490 u76 76) u90 90) u106 106)⟩,⟨(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),(R (R (R Z5773 u63 63) u106 106) u127 127),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91)⟩,⟨(R u126 Z2377 126),Z6692,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3375,(R Z7591 u28 28),Z3375,Z3375⟩⟩,⟨⟨Z701,(R (R Z5046 u63 63) u127 127),Z701,Z701⟩,⟨(R u1 Z1666 1),Z6056,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2586,Z7044,Z2586,Z2586⟩,⟨Z3677,Z7851,Z3677,Z3677⟩⟩,⟨⟨(R u20 Z879 20),(R (R Z5357 u36 36) u90 90),(R u20 Z879 20),(R u20 Z879 20)⟩,⟨Z1894,Z6280,Z1894,Z1894⟩,⟨(R u62 (R u56 Z2774 56) 62),(R Z7178 u28 28),(R u62 (R u56 Z2774 56) 62),(R u62 (R u56 Z2774 56) 62)⟩,Z3866⟩⟩,⟨⟨⟨Z297,(R Z4430 u106 106),Z297,Z297⟩,⟨(R u7 Z1146 7),(R (R (R Z5668 u36 36) u106 106) u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R Z2131 u106 106) u107 107),Z6514,(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨Z3105,Z7442,Z3105,Z3105⟩⟩,⟨⟨(R u12 Z559 12),Z4674,(R u12 Z559 12),(R u12 Z559 12)⟩,⟨Z1496,(R Z5802 u107 107),Z1496,Z1496⟩,⟨(R (R Z2450 u107 107) u127 127),Z6893,(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,⟨Z3446,Z7638,Z3446,Z3446⟩⟩,⟨⟨(R u71 Z736 71),Z5227,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R (R Z1735 u2 2) u36 36),Z6110,(R (R Z1735 u2 2) u36 36),(R (R Z1735 u2 2) u36 36)⟩,⟨Z2623,Z7073,Z2623,Z2623⟩,Z3735⟩,⟨⟨(R (R Z967 u84 84) u91 91),(R (R (R (R Z5381 u63 63) u90 90) u106 106) u127 127),(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨(R Z1948 u46 46),Z6328,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R Z2851 u63 63),Z7219,(R Z2851 u63 63),(R Z2851 u63 63)⟩,(R Z4074 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4216 u106 106),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1060,(R (R Z5413 u90 90) u117 117),Z1060,Z1060⟩,⟨(R u7 Z1981 7),Z6398,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2940 57),(R Z7254 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4516 u106 106),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u56 (R u20 Z1200 20) 56),(R (R Z5713 u106 106) u117 117),(R u56 (R u20 Z1200 20) 56),(R u56 (R u20 Z1200 20) 56)⟩,⟨(R u12 Z2246 12),(R Z6566 u28 28),(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨(R u126 Z3198 126),(R Z7502 u28 28),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z646,(R Z4947 u90 90),Z646,Z646⟩,⟨(R (R Z1605 u91 91) u127 127),(R Z5843 u117 117),(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,⟨Z2497,Z6926,Z2497,Z2497⟩,⟨Z3574,(R Z7739 u28 28),Z3574,Z3574⟩⟩,⟨⟨Z799,(R Z5271 u106 106),Z799,Z799⟩,⟨Z1797,Z6178,Z1797,Z1797⟩,⟨Z2664,Z7104,Z2664,Z2664⟩,Z3784⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4276 u90 90) u106 106),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1103,(R (R (R Z5558 u63 63) u107 107) u127 127),Z1103,Z1103⟩,⟨(R u71 Z2019 71),Z6434,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2957 121),Z7294,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4582 u106 106),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R Z5752 u63 63) u127 127),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2313,Z6644,Z2313,Z2313⟩,⟨(R (R Z3315 u120 120) u127 127),Z7559,(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨Z680,(R Z5015 u106 106),Z680,Z680⟩,⟨Z1649,Z5906,Z1649,Z1649⟩,⟨(R u121 Z2535 121),Z6979,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3635,Z7808,Z3635,Z3635⟩⟩,⟨⟨(R u65 Z845 65),(R Z5303 u117 117),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1866 u68 68),Z6232,(R Z1866 u68 68),(R Z1866 u68 68)⟩,⟨(R (R Z2717 u84 84) u120 120),Z7141,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,Z3830⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u8 8),(R Z4383 u106 106),(R (R Z268 u2 2) u8 8),(R (R Z268 u2 2) u8 8)⟩,⟨Z1125,(R (R Z5637 u63 63) u127 127),Z1125,Z1125⟩,⟨Z2078,Z6488,Z2078,Z2078⟩,⟨(R u57 Z3032 57),Z7398,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u27 (R u12 Z499 12) 27),Z4624,(R u27 (R u12 Z499 12) 27),(R u27 (R u12 Z499 12) 27)⟩,⟨Z1447,(R (R (R Z5782 u63 63) u106 106) u127 127),Z1447,Z1447⟩,⟨(R u126 Z2390 126),Z6708,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3382,(R Z7595 u28 28),Z3382,Z3382⟩⟩,⟨⟨Z705,(R (R Z5196 u36 36) u90 90),Z705,Z705⟩,⟨(R u65 Z1692 65),Z6068,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2599,Z7050,Z2599,Z2599⟩,Z3696⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z5364 u90 90) u107 107),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1902,Z6294,Z1902,Z1902⟩,⟨(R u62 (R u56 Z2783 56) 62),Z7191,(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩,Z3875⟩⟩,⟨⟨⟨(R (R u7 (R Z317 u3 3) 7) u8 8),Z4450,(R (R u7 (R Z317 u3 3) 7) u8 8),(R (R u7 (R Z317 u3 3) 7) u8 8)⟩,⟨(R u71 Z1161 71),(R (R Z5678 u36 36) u107 107),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2160,Z6526,Z2160,Z2160⟩,⟨Z3117,(R Z7448 u28 28),Z3117,Z3117⟩⟩,⟨⟨Z599,(R (R Z4707 u63 63) u127 127),Z599,Z599⟩,⟨(R u126 Z1535 126),(R (R Z5812 u107 107) u117 117),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2454,Z6897,Z2454,Z2454⟩,⟨Z3469,(R Z7690 u28 28),Z3469,Z3469⟩⟩,⟨⟨(R u71 Z745 71),Z5240,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1750,Z6120,Z1750,Z1750⟩,⟨Z2632,Z7082,Z2632,Z2632⟩,Z3741⟩,⟨⟨(R u20 (R u4 Z973 4) 20),(R (R Z5385 u90 90) u107 107),(R u20 (R u4 Z973 4) 20),(R u20 (R u4 Z973 4) 20)⟩,⟨Z1953,Z6348,Z1953,Z1953⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),Z7224,(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩,(R Z4083 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4239 u117 117),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1074 u117 117),Z5513,(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u7 Z1990 7),Z6406,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2944 57),Z7266,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4540 u117 117),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R (R Z5724 u63 63) u107 107) u127 127),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2254,Z6580,Z2254,Z2254⟩,⟨(R u126 Z3202 126),Z7513,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z651,(R Z4967 u36 36),Z651,Z651⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5853 u117 117),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2501,Z6933,Z2501,Z2501⟩,⟨Z3594,(R Z7750 u28 28),Z3594,Z3594⟩⟩,⟨⟨(R Z806 u76 76),(R Z5280 u107 107),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R Z1816 u107 107),Z6188,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u20 Z2670 20),Z7114,(R u20 Z2670 20),(R u20 Z2670 20)⟩,Z3801⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4283 u90 90),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1109,(R (R Z5565 u63 63) u127 127),Z1109,Z1109⟩,⟨Z2024,Z6442,Z2024,Z2024⟩,⟨(R u121 Z2962 121),Z7309,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z440,(R Z4591 u107 107),Z440,Z440⟩,⟨(R u27 Z1352 27),(R (R (R Z5757 u106 106) u107 107) u117 117),(R u27 Z1352 27),(R u27 Z1352 27)⟩,⟨Z2334,Z6652,Z2334,Z2334⟩,⟨Z3321,(R Z7578 u28 28),Z3321,Z3321⟩⟩,⟨⟨Z689,(R (R (R Z5020 u63 63) u106 106) u127 127),Z689,Z689⟩,⟨Z1653,Z6030,Z1653,Z1653⟩,⟨(R Z2556 u117 117),Z7024,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3651,Z7822,Z3651,Z3651⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z5312 u63 63) u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1870 u68 68),Z6245,(R Z1870 u68 68),(R Z1870 u68 68)⟩,⟨Z2731,Z7155,Z2731,Z2731⟩,Z3840⟩⟩,⟨⟨⟨Z288,Z4392,Z288,Z288⟩,⟨Z1129,(R (R Z5652 u63 63) u127 127),Z1129,Z1129⟩,⟨(R Z2082 u120 120),(R Z6496 u28 28),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R (R (R Z3069 u91 91) u107 107) u127 127),Z7409,(R (R (R Z3069 u91 91) u107 107) u127 127),(R (R (R Z3069 u91 91) u107 107) u127 127)⟩⟩,⟨⟨(R (R (R Z543 u76 76) u91 91) u107 107),(R (R Z4648 u63 63) u127 127),(R (R (R Z543 u76 76) u91 91) u107 107),(R (R (R Z543 u76 76) u91 91) u107 107)⟩,⟨Z1464,(R Z5789 u107 107),Z1464,Z1464⟩,⟨Z2402,Z6885,Z2402,Z2402⟩,⟨Z3388,Z7623,Z3388,Z3388⟩⟩,⟨⟨(R u7 Z714 7),(R Z5201 u90 90),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1700 65),Z6084,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2608,Z7055,Z2608,Z2608⟩,Z3712⟩,⟨⟨(R Z915 u90 90),(R (R (R Z5372 u63 63) u90 90) u127 127),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R Z1922 u117 117),Z6304,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u62 Z2790 62),Z7202,(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z3879⟩⟩,⟨⟨⟨(R u71 Z321 71),(R (R Z4474 u36 36) u106 106),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1169 71),(R Z5688 u36 36),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2194,(R Z6536 u28 28),Z2194,Z2194⟩,⟨Z3121,Z7481,Z3121,Z3121⟩⟩,⟨⟨Z615,(R (R Z4730 u63 63) u127 127),Z615,Z615⟩,⟨(R u126 Z1546 126),(R Z5819 u117 117),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2472,Z6901,Z2472,Z2472⟩,⟨Z3521,(R Z7695 u28 28),Z3521,Z3521⟩⟩,⟨⟨(R u71 Z751 71),(R Z5253 u36 36),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1759 u106 106),(R Z6130 u28 28),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨Z2644,Z7086,Z2644,Z2644⟩,Z3757⟩,⟨⟨(R u20 Z983 20),(R (R Z5393 u90 90) u117 117),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨Z1962,Z6358,Z1962,Z1962⟩,⟨(R u56 Z2884 56),Z7234,(R u56 Z2884 56),(R u56 Z2884 56)⟩,Z4095⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4119 u63 63) u127 127),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1032,(R Z5401 u90 90),Z1032,Z1032⟩,⟨Z1971,Z6376,Z1971,Z1971⟩,⟨(R (R u56 Z2900 56) u64 64),Z7246,(R (R u56 Z2900 56) u64 64),(R (R u56 Z2900 56) u64 64)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4490 u36 36),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1177,(R (R (R Z5701 u36 36) u63 63) u127 127),Z1177,Z1177⟩,⟨Z2206,(R Z6551 u28 28),Z2206,Z2206⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7490,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z626,Z4929,Z626,Z626⟩,⟨Z1581,(R Z5833 u117 117),Z1581,Z1581⟩,⟨Z2482,(R Z6907 u28 28),Z2482,Z2482⟩,⟨Z3563,Z7728,Z3563,Z3563⟩⟩,⟨⟨Z774,Z5261,Z774,Z774⟩,⟨(R Z1764 u106 106),Z6144,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2649,Z7096,Z2649,Z2649⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4260 u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1082,(R Z5538 u117 117),Z1082,Z1082⟩,⟨(R u7 Z1997 7),Z6416,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2949 121),Z7284,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u1 Z405 1),(R (R Z4556 u106 106) u107 107),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u57 (R u27 Z1239 27) 57),(R (R Z5737 u63 63) u127 127),(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,⟨(R (R Z2289 u106 106) u107 107),Z6600,(R (R Z2289 u106 106) u107 107),(R (R Z2289 u106 106) u107 107)⟩,⟨(R u126 Z3207 126),(R Z7522 u28 28),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z663,(R Z4991 u36 36),Z663,Z663⟩,⟨Z1638,(R (R Z5862 u63 63) u127 127),Z1638,Z1638⟩,⟨Z2506,Z6955,Z2506,Z2506⟩,⟨Z3614,(R Z7760 u28 28),Z3614,Z3614⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z5291 u63 63) u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1849,Z6200,Z1849,Z1849⟩,⟨(R u56 (R u20 Z2684 20) 56),Z7126,(R u56 (R u20 Z2684 20) 56),(R u56 (R u20 Z2684 20) 56)⟩,Z3823⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4294 u90 90),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1115,(R (R (R Z5583 u63 63) u117 117) u127 127),Z1115,Z1115⟩,⟨Z2058,Z6460,Z2058,Z2058⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7348,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z4602 u107 107),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R (R u27 Z1363 27) u28 28),(R (R (R Z5767 u63 63) u106 106) u127 127),(R (R u27 Z1363 27) u28 28),(R (R u27 Z1363 27) u28 28)⟩,⟨Z2345,Z6682,Z2345,Z2345⟩,⟨Z3337,(R Z7588 u28 28),Z3337,Z3337⟩⟩,⟨⟨Z696,(R Z5032 u117 117),Z696,Z696⟩,⟨Z1658,Z6048,Z1658,Z1658⟩,⟨Z2581,Z7041,Z2581,Z2581⟩,⟨Z3668,Z7844,Z3668,Z3668⟩⟩,⟨⟨(R u20 Z868 20),(R (R (R Z5339 u63 63) u90 90) u127 127),(R u20 Z868 20),(R u20 Z868 20)⟩,⟨Z1885,Z6268,Z1885,Z1885⟩,⟨Z2743,Z7168,Z2743,Z2743⟩,Z3861⟩⟩,⟨⟨⟨Z294,(R (R Z4419 u63 63) u127 127),Z294,Z294⟩,⟨(R u7 Z1141 7),(R (R (R Z5663 u36 36) u106 106) u107 107),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u57 Z2095 57),Z6506,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R Z3097 u28 28) u64 64),Z7420,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R u12 (R u4 Z551 4) 12),(R (R Z4670 u63 63) u127 127),(R u12 (R u4 Z551 4) 12),(R u12 (R u4 Z551 4) 12)⟩,⟨Z1487,(R (R Z5798 u107 107) u117 117),Z1487,Z1487⟩,⟨(R Z2427 u63 63),Z6890,(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3441,Z7631,Z3441,Z3441⟩⟩,⟨⟨(R u7 Z723 7),Z5222,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1720,Z6103,Z1720,Z1720⟩,⟨Z2614,Z7069,Z2614,Z2614⟩,Z3719⟩,⟨⟨Z956,(R (R Z5377 u90 90) u106 106),Z956,Z956⟩,⟨Z1931,Z6316,Z1931,Z1931⟩,⟨(R (R Z2821 u117 117) u120 120),Z7213,(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩,(R Z4060 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4206 u36 36),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1049,(R Z5406 u90 90),Z1049,Z1049⟩,⟨Z1975,Z6386,Z1975,Z1975⟩,⟨(R u57 Z2936 57),(R Z7251 u28 28),(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u71 Z331 71),(R (R (R Z4510 u36 36) u63 63) u127 127),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u20 Z1193 20),(R Z5710 u106 106),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z2242,(R Z6560 u28 28),Z2242,Z2242⟩,⟨(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),Z7496,(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩⟩,⟨⟨Z635,(R (R Z4943 u90 90) u107 107),Z635,Z635⟩,⟨(R (R Z1602 u91 91) u127 127),(R Z5839 u117 117),(R (R Z1602 u91 91) u127 127),(R (R Z1602 u91 91) u127 127)⟩,⟨Z2490,Z6918,Z2490,Z2490⟩,⟨Z3569,(R Z7735 u28 28),Z3569,Z3569⟩⟩,⟨⟨Z788,(R (R Z5267 u63 63) u127 127),Z788,Z788⟩,⟨(R (R Z1788 u3 3) u36 36),Z6168,(R (R Z1788 u3 3) u36 36),(R (R Z1788 u3 3) u36 36)⟩,⟨Z2661,Z7101,Z2661,Z2661⟩,Z3780⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4272 u90 90),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1100 u30 30),(R (R (R Z5550 u63 63) u106 106) u127 127),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u71 Z2013 71),Z6428,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z2954 121),Z7289,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4564 u106 106),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1279 121),(R (R Z5746 u63 63) u127 127),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2295,Z6632,Z2295,Z2295⟩,⟨(R u126 Z3302 126),(R Z7530 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5002 u106 106),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1643,Z5890,Z1643,Z1643⟩,⟨(R u57 Z2518 57),(R Z6972 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3620,(R Z7766 u28 28),Z3620,Z3620⟩⟩,⟨⟨(R u1 Z830 1),(R Z5299 u117 117),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1856,Z6220,Z1856,Z1856⟩,⟨Z2706,(R Z7133 u28 28),Z2706,Z2706⟩,Z3827⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4370,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1121,(R (R (R Z5616 u63 63) u106 106) u127 127),Z1121,Z1121⟩,⟨Z2071,Z6476,Z2071,Z2071⟩,⟨Z3018,Z7383,Z3018,Z3018⟩⟩,⟨⟨(R (R Z491 u90 90) u106 106),(R (R (R Z4618 u63 63) u107 107) u127 127),(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R Z5777 u106 106),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨(R u126 Z2382 126),Z6698,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3376,(R Z7592 u28 28),Z3376,Z3376⟩⟩,⟨⟨Z702,(R (R Z5050 u63 63) u127 127),Z702,Z702⟩,⟨(R u1 Z1672 1),Z6058,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2589,Z7046,Z2589,Z2589⟩,⟨Z3689,Z7852,Z3689,Z3689⟩⟩,⟨⟨Z882,(R (R Z5358 u36 36) u90 90),Z882,Z882⟩,⟨Z1895,Z6284,Z1895,Z1895⟩,⟨(R u62 Z2777 62),Z7185,(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3868⟩⟩,⟨⟨⟨Z298,(R Z4434 u107 107),Z298,Z298⟩,⟨(R u7 Z1148 7),(R (R (R (R Z5671 u36 36) u63 63) u106 106) u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2151,Z6516,Z2151,Z2151⟩,⟨Z3106,(R Z7445 u28 28),Z3106,Z3106⟩⟩,⟨⟨(R u12 (R u4 Z561 4) 12),(R (R Z4690 u63 63) u127 127),(R u12 (R u4 Z561 4) 12),(R u12 (R u4 Z561 4) 12)⟩,⟨Z1497,(R (R Z5803 u107 107) u117 117),Z1497,Z1497⟩,⟨(R Z2451 u127 127),Z6894,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3454,Z7639,Z3454,Z3454⟩⟩,⟨⟨(R u71 Z739 71),Z5229,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1739,Z6112,Z1739,Z1739⟩,⟨Z2625,Z7075,Z2625,Z2625⟩,Z3737⟩,⟨⟨(R (R Z968 u84 84) u91 91),(R (R Z5382 u90 90) u107 107),(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨(R Z1949 u46 46),Z6332,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),Z7220,(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩,(R Z4076 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4220 u107 107),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1070,(R (R (R (R Z5414 u63 63) u90 90) u117 117) u127 127),Z1070,Z1070⟩,⟨(R u7 Z1984 7),Z6400,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z2941 57),(R Z7255 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4518 u107 107),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1210,(R (R (R Z5716 u63 63) u106 106) u127 127),Z1210,Z1210⟩,⟨Z2248,(R Z6568 u28 28),Z2248,Z2248⟩,⟨(R u126 Z3199 126),Z7503,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z647,(R (R Z4948 u90 90) u117 117),Z647,Z647⟩,⟨Z1606,(R (R Z5846 u63 63) u127 127),Z1606,Z1606⟩,⟨Z2498,Z6928,Z2498,Z2498⟩,⟨Z3577,(R Z7740 u28 28),Z3577,Z3577⟩⟩,⟨⟨Z800,(R (R Z5273 u106 106) u117 117),Z800,Z800⟩,⟨(R Z1813 u107 107),Z6180,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2665,Z7105,Z2665,Z2665⟩,Z3786⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4278 u90 90) u107 107),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1105,Z5559,Z1105,Z1105⟩,⟨(R u71 Z2021 71),Z6436,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2958 121),Z7300,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4586 u63 63) u106 106) u127 127),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R Z5754 u106 106) u107 107),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R Z2316 u46 46),Z6646,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3318,Z7561,Z3318,Z3318⟩⟩,⟨⟨Z682,(R Z5016 u106 106),Z682,Z682⟩,⟨Z1650,Z5910,Z1650,Z1650⟩,⟨(R u121 Z2541 121),(R Z6982 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3641,Z7813,Z3641,Z3641⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z5306 u63 63) u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1867 u68 68),Z6236,(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨(R (R Z2718 u84 84) u120 120),Z7146,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,Z3833⟩⟩,⟨⟨⟨(R (R Z269 u2 2) u8 8),(R Z4384 u106 106),(R (R Z269 u2 2) u8 8),(R (R Z269 u2 2) u8 8)⟩,⟨Z1126,(R (R Z5642 u63 63) u127 127),Z1126,Z1126⟩,⟨(R Z2079 u120 120),Z6492,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u57 (R u27 Z3033 27) 57),Z7400,(R u57 (R u27 Z3033 27) 57),(R u57 (R u27 Z3033 27) 57)⟩⟩,⟨⟨(R u27 (R u12 Z503 12) 27),(R Z4636 u117 117),(R u27 (R u12 Z503 12) 27),(R u27 (R u12 Z503 12) 27)⟩,⟨Z1458,(R (R Z5784 u106 106) u117 117),Z1458,Z1458⟩,⟨(R u126 Z2394 126),Z6710,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3384,(R Z7596 u28 28),Z3384,Z3384⟩⟩,⟨⟨(R u7 Z707 7),(R Z5197 u90 90),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1694 65),Z6072,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2602,Z7051,Z2602,Z2602⟩,Z3707⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z5367 u90 90),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1919,Z6296,Z1919,Z1919⟩,⟨(R u62 (R u56 Z2786 56) 62),(R Z7192 u28 28),(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩,Z3876⟩⟩,⟨⟨⟨(R u71 Z318 71),(R (R Z4466 u63 63) u127 127),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1163 71),(R (R (R (R Z5679 u36 36) u63 63) u107 107) u127 127),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2161 u46 46),Z6528,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3118,(R Z7449 u28 28),Z3118,Z3118⟩⟩,⟨⟨Z605,(R (R (R Z4718 u63 63) u117 117) u127 127),Z605,Z605⟩,⟨(R u126 Z1536 126),(R (R (R (R Z5813 u63 63) u107 107) u117 117) u127 127),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2459,Z6898,Z2459,Z2459⟩,⟨Z3475,(R Z7691 u28 28),Z3475,Z3475⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z5246 u63 63) u127 127),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1751,Z6124,Z1751,Z1751⟩,⟨Z2635,Z7083,Z2635,Z2635⟩,Z3753⟩,⟨⟨(R u20 (R u4 Z976 4) 20),(R (R (R Z5386 u90 90) u107 107) u117 117),(R u20 (R u4 Z976 4) 20),(R u20 (R u4 Z976 4) 20)⟩,⟨Z1954,Z6350,Z1954,Z1954⟩,⟨(R (R Z2876 u120 120) u127 127),Z7225,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩,(R Z4084 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4240 u117 117),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1075 u117 117),(R Z5517 u117 117),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R u7 Z1992 7),Z6408,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2945 57),Z7267,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z370 71),Z4546,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R Z5731 u63 63) u127 127),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u12 Z2255 12),Z6584,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨(R u126 Z3203 126),Z7515,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z652,(R Z4969 u106 106),Z652,Z652⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5855,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2502,(R Z6936 u28 28),Z2502,Z2502⟩,⟨Z3595,(R Z7751 u28 28),Z3595,Z3595⟩⟩,⟨⟨(R Z807 u76 76),(R (R (R Z5284 u63 63) u107 107) u127 127),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R Z1817 u107 107),Z6190,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u56 (R u20 Z2673 20) 56),(R Z7118 u28 28),(R u56 (R u20 Z2673 20) 56),(R u56 (R u20 Z2673 20) 56)⟩,Z3803⟩⟩,⟨⟨⟨Z194,(R Z4284 u90 90),Z194,Z194⟩,⟨Z1110,(R (R Z5571 u63 63) u127 127),Z1110,Z1110⟩,⟨Z2030,Z6444,Z2030,Z2030⟩,⟨(R u121 Z2963 121),Z7316,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u12 Z452 12),(R Z4592 u107 107),(R u12 Z452 12),(R u12 Z452 12)⟩,⟨(R u27 Z1353 27),(R (R Z5759 u106 106) u107 107),(R u27 Z1353 27),(R u27 Z1353 27)⟩,⟨Z2336,Z6656,Z2336,Z2336⟩,⟨Z3322,Z7581,Z3322,Z3322⟩⟩,⟨⟨Z690,(R Z5021 u107 107),Z690,Z690⟩,⟨Z1654,Z6032,Z1654,Z1654⟩,⟨Z2560,Z7037,Z2560,Z2560⟩,⟨Z3661,Z7824,Z3661,Z3661⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z5328 u36 36) u90 90),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1871,Z6248,Z1871,Z1871⟩,⟨Z2732,Z7158,Z2732,Z2732⟩,Z3854⟩⟩,⟨⟨⟨Z289,Z4396,Z289,Z289⟩,⟨(R u7 Z1132 7),(R (R Z5653 u36 36) u106 106),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2083,Z6498,Z2083,Z2083⟩,⟨Z3071,Z7412,Z3071,Z3071⟩⟩,⟨⟨(R (R (R Z544 u76 76) u91 91) u107 107),Z4650,(R (R (R Z544 u76 76) u91 91) u107 107),(R (R (R Z544 u76 76) u91 91) u107 107)⟩,⟨(R Z1470 u30 30),(R Z5791 u107 107),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2408,Z6886,Z2408,Z2408⟩,⟨Z3390,Z7625,Z3390,Z3390⟩⟩,⟨⟨(R u7 Z716 7),(R Z5202 u90 90),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1701 65),Z6092,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2610,Z7057,Z2610,Z2610⟩,Z3713⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R (R Z5373 u90 90) u106 106) u107 107),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R Z1923 u117 117),Z6306,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u62 Z2792 62),Z7203,(R u62 Z2792 62),(R u62 Z2792 62)⟩,Z3881⟩⟩,⟨⟨⟨(R u71 Z322 71),(R (R Z4476 u36 36) u106 106),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1171 71),(R Z5691 u36 36),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2196,(R Z6538 u28 28),Z2196,Z2196⟩,⟨Z3123,Z7483,Z3123,Z3123⟩⟩,⟨⟨Z620,(R (R Z4731 u63 63) u127 127),Z620,Z620⟩,⟨Z1553,(R (R Z5822 u63 63) u127 127),Z1553,Z1553⟩,⟨(R (R Z2475 u46 46) u64 64),Z6903,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3524,(R Z7696 u28 28),Z3524,Z3524⟩⟩,⟨⟨Z754,(R (R Z5254 u36 36) u117 117),Z754,Z754⟩,⟨(R Z1760 u106 106),(R Z6131 u28 28),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2645,Z7088,Z2645,Z2645⟩,Z3758⟩,⟨⟨(R u20 (R u4 Z986 4) 20),(R Z5395 u90 90),(R u20 (R u4 Z986 4) 20),(R u20 (R u4 Z986 4) 20)⟩,⟨Z1963,Z6360,Z1963,Z1963⟩,⟨(R u56 Z2885 56),Z7235,(R u56 Z2885 56),(R u56 Z2885 56)⟩,Z4096⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R Z4191 u90 90),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1044,(R (R (R Z5402 u63 63) u90 90) u127 127),Z1044,Z1044⟩,⟨Z1972,Z6380,Z1972,Z1972⟩,⟨(R (R u56 Z2902 56) u64 64),(R Z7248 u28 28),(R (R u56 Z2902 56) u64 64),(R (R u56 Z2902 56) u64 64)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4494 u36 36),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1182,(R (R (R (R Z5704 u36 36) u63 63) u117 117) u127 127),Z1182,Z1182⟩,⟨Z2207,(R Z6552 u28 28),Z2207,Z2207⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z7491 u28 28),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z628,Z4931,Z628,Z628⟩,⟨Z1582,(R (R (R Z5834 u63 63) u117 117) u127 127),Z1582,Z1582⟩,⟨Z2484,Z6909,Z2484,Z2484⟩,⟨Z3564,Z7729,Z3564,Z3564⟩⟩,⟨⟨(R u12 Z777 12),Z5262,(R u12 Z777 12),(R u12 Z777 12)⟩,⟨Z1765,Z6148,Z1765,Z1765⟩,⟨Z2655,(R Z7097 u28 28),Z2655,Z2655⟩,Z3775⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4262 u90 90),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1088,(R (R Z5541 u63 63) u127 127),Z1088,Z1088⟩,⟨(R u71 Z2007 71),Z6418,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2950 121),Z7285,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4559 u106 106),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u57 Z1242 57),(R Z5739 u117 117),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R (R Z2290 u76 76) u106 106) u107 107),Z6604,(R (R (R Z2290 u76 76) u106 106) u107 107),(R (R (R Z2290 u76 76) u106 106) u107 107)⟩,⟨(R u126 Z3208 126),(R Z7526 u28 28),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R Z673 u30 30),(R (R Z4992 u36 36) u106 106),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨Z1639,(R (R (R Z5865 u63 63) u117 117) u127 127),Z1639,Z1639⟩,⟨Z2507,Z6960,Z2507,Z2507⟩,⟨Z3615,(R Z7763 u28 28),Z3615,Z3615⟩⟩,⟨⟨(R u1 Z817 1),Z5292,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1850,Z6208,Z1850,Z1850⟩,⟨Z2694,(R Z7129 u28 28),Z2694,Z2694⟩,Z3824⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4300 u90 90) u117 117),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1116,(R (R Z5586 u63 63) u127 127),Z1116,Z1116⟩,⟨Z2061,Z6464,Z2061,Z2061⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z7354 u28 28),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R (R Z488 u76 76) u106 106),(R Z4604 u107 107),(R (R Z488 u76 76) u106 106),(R (R Z488 u76 76) u106 106)⟩,⟨(R (R u27 Z1364 27) u28 28),(R Z5768 u106 106),(R (R u27 Z1364 27) u28 28),(R (R u27 Z1364 27) u28 28)⟩,⟨Z2346,Z6684,Z2346,Z2346⟩,⟨Z3372,(R Z7589 u28 28),Z3372,Z3372⟩⟩,⟨⟨Z699,(R (R Z5035 u63 63) u127 127),Z699,Z699⟩,⟨Z1659,Z6050,Z1659,Z1659⟩,⟨Z2582,Z7042,Z2582,Z2582⟩,⟨Z3671,Z7845,Z3671,Z3671⟩⟩,⟨⟨(R u20 Z875 20),(R (R (R Z5351 u63 63) u90 90) u127 127),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨Z1888,Z6272,Z1888,Z1888⟩,⟨Z2744,Z7169,Z2744,Z2744⟩,Z3863⟩⟩,⟨⟨⟨Z295,(R (R Z4420 u63 63) u127 127),Z295,Z295⟩,⟨(R u7 Z1143 7),(R (R Z5665 u36 36) u106 106),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2126 121),Z6508,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3102,Z7421,Z3102,Z3102⟩⟩,⟨⟨(R u12 (R u4 Z555 4) 12),(R (R Z4671 u63 63) u127 127),(R u12 (R u4 Z555 4) 12),(R u12 (R u4 Z555 4) 12)⟩,⟨Z1490,(R Z5800 u107 107),Z1490,Z1490⟩,⟨(R (R Z2448 u107 107) u127 127),(R Z6891 u28 28),(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,⟨Z3443,(R Z7633 u28 28),Z3443,Z3443⟩⟩,⟨⟨(R u7 Z725 7),(R Z5223 u36 36),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1729,Z6104,Z1729,Z1729⟩,⟨Z2619,Z7071,Z2619,Z2619⟩,Z3722⟩,⟨⟨(R (R Z964 u84 84) u91 91),(R (R (R Z5378 u90 90) u106 106) u117 117),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨Z1937,Z6320,Z1937,Z1937⟩,⟨Z2825,Z7216,Z2825,Z2825⟩,Z4068⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4212,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1051,(R (R (R Z5407 u63 63) u90 90) u127 127),Z1051,Z1051⟩,⟨Z1976,Z6392,Z1976,Z1976⟩,⟨(R u57 Z2938 57),(R Z7252 u28 28),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u71 Z332 71),(R (R (R Z4511 u36 36) u63 63) u127 127),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u56 (R u20 Z1195 20) 56),(R Z5711 u106 106),(R u56 (R u20 Z1195 20) 56),(R u56 (R u20 Z1195 20) 56)⟩,⟨Z2243,(R Z6562 u28 28),Z2243,Z2243⟩,⟨(R u126 Z3195 126),Z7497,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z637,(R Z4944 u90 90),Z637,Z637⟩,⟨(R Z1603 u127 127),Z5841,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2491,Z6919,Z2491,Z2491⟩,⟨Z3570,(R Z7737 u28 28),Z3570,Z3570⟩⟩,⟨⟨Z794,(R (R Z5268 u106 106) u107 107),Z794,Z794⟩,⟨(R (R Z1790 u3 3) u36 36),Z6172,(R (R Z1790 u3 3) u36 36),(R (R Z1790 u3 3) u36 36)⟩,⟨Z2662,Z7102,Z2662,Z2662⟩,Z3782⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4274 u90 90) u106 106),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1101 u30 30),(R Z5552 u107 107),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u71 Z2016 71),Z6430,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2955 121),Z7290,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4570 u106 106),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1280 121),(R Z5748 u117 117),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2308,Z6634,Z2308,Z2308⟩,⟨(R u126 Z3303 126),Z7535,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R Z5012 u106 106) u107 107),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1644,Z5894,Z1644,Z1644⟩,⟨(R u57 Z2524 57),Z6976,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3632,(R Z7767 u28 28),Z3632,Z3632⟩⟩,⟨⟨(R u65 Z840 65),Z5301,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1858,Z6224,Z1858,Z1858⟩,⟨(R (R Z2714 u84 84) u120 120),(R Z7134 u28 28),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,Z3828⟩⟩,⟨⟨⟨Z247,(R Z4376 u36 36),Z247,Z247⟩,⟨Z1123,(R (R (R Z5624 u63 63) u107 107) u127 127),Z1123,Z1123⟩,⟨Z2074,Z6480,Z2074,Z2074⟩,⟨(R u57 Z3021 57),Z7390,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R (R (R Z492 u76 76) u90 90) u106 106),(R (R (R Z4619 u63 63) u107 107) u127 127),(R (R (R Z492 u76 76) u90 90) u106 106),(R (R (R Z492 u76 76) u90 90) u106 106)⟩,⟨(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),(R (R (R Z5778 u63 63) u106 106) u127 127),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91)⟩,⟨(R u126 Z2384 126),Z6700,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3378,(R Z7593 u28 28),Z3378,Z3378⟩⟩,⟨⟨Z703,(R (R (R Z5053 u63 63) u117 117) u127 127),Z703,Z703⟩,⟨(R u1 Z1675 1),Z6060,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2590,Z7047,Z2590,Z2590⟩,Z3690⟩,⟨⟨Z897,(R (R (R (R Z5362 u36 36) u63 63) u90 90) u127 127),Z897,Z897⟩,⟨Z1897,Z6288,Z1897,Z1897⟩,⟨(R u62 Z2780 62),Z7188,(R u62 Z2780 62),(R u62 Z2780 62)⟩,Z3873⟩⟩,⟨⟨⟨(R u7 Z309 7),Z4438,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u7 Z1149 7),(R (R Z5673 u36 36) u107 107),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2157 u46 46),Z6518,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z3107,(R Z7446 u28 28),Z3107,Z3107⟩⟩,⟨⟨(R u12 (R u4 Z564 4) 12),(R (R Z4691 u63 63) u127 127),(R u12 (R u4 Z564 4) 12),(R u12 (R u4 Z564 4) 12)⟩,⟨Z1498,(R (R (R Z5806 u63 63) u107 107) u127 127),Z1498,Z1498⟩,⟨(R (R Z2452 u107 107) u127 127),Z6895,(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3456,(R Z7646 u28 28),Z3456,Z3456⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z5234 u63 63) u127 127),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1741,Z6114,Z1741,Z1741⟩,⟨Z2629,Z7078,Z2629,Z2629⟩,Z3738⟩,⟨⟨(R Z969 u91 91),(R (R Z5383 u90 90) u107 107),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1951,Z6336,Z1951,Z1951⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),Z7222,(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩,Z4078⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4224,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1072 u117 117),(R (R (R Z5417 u63 63) u90 90) u127 127),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u7 Z1986 7),Z6402,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z2942 57),(R Z7256 u28 28),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u71 Z364 71),Z4528,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1222,(R Z5719 u107 107),Z1222,Z1222⟩,⟨(R u12 Z2249 12),Z6572,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R u126 Z3200 126),Z7508,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z649,(R Z4950 u90 90),Z649,Z649⟩,⟨Z1614,(R (R (R Z5849 u63 63) u117 117) u127 127),Z1614,Z1614⟩,⟨Z2499,Z6929,Z2499,Z2499⟩,⟨Z3589,(R Z7742 u28 28),Z3589,Z3589⟩⟩,⟨⟨Z804,(R (R (R Z5276 u63 63) u106 106) u127 127),Z804,Z804⟩,⟨Z1814,Z6182,Z1814,Z1814⟩,⟨Z2666,Z7107,Z2666,Z2666⟩,Z3787⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4279 u90 90) u107 107),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1106,Z5561,Z1106,Z1106⟩,⟨(R u71 Z2022 71),Z6438,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2960 121),Z7303,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u65 Z431 65),(R (R (R Z4587 u63 63) u106 106) u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1312 u28 28),(R (R Z5755 u106 106) u107 107),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R Z2318 u46 46),Z6648,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3319,Z7566,Z3319,Z3319⟩⟩,⟨⟨Z683,(R (R Z5017 u106 106) u117 117),Z683,Z683⟩,⟨Z1651,Z5918,Z1651,Z1651⟩,⟨(R u121 Z2542 121),Z6988,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3644,Z7814,Z3644,Z3644⟩⟩,⟨⟨(R u65 Z849 65),(R Z5308 u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1868 u68 68),Z6240,(R Z1868 u68 68),(R Z1868 u68 68)⟩,⟨Z2722,Z7147,Z2722,Z2722⟩,Z3835⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u8 8),(R Z4388 u107 107),(R (R Z270 u2 2) u8 8),(R (R Z270 u2 2) u8 8)⟩,⟨Z1127,(R (R Z5646 u63 63) u127 127),Z1127,Z1127⟩,⟨(R Z2080 u120 120),(R Z6494 u28 28),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u57 (R u27 Z3034 27) 57),(R Z7401 u28 28),(R u57 (R u27 Z3034 27) 57),(R u57 (R u27 Z3034 27) 57)⟩⟩,⟨⟨(R (R Z540 u76 76) u91 91),(R (R Z4646 u63 63) u127 127),(R (R Z540 u76 76) u91 91),(R (R Z540 u76 76) u91 91)⟩,⟨Z1459,(R (R (R (R Z5785 u63 63) u106 106) u117 117) u127 127),Z1459,Z1459⟩,⟨(R Z2396 u106 106),Z6712,(R Z2396 u106 106),(R Z2396 u106 106)⟩,⟨Z3385,Z7614,Z3385,Z3385⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z5198 u90 90) u106 106),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1695 65),Z6076,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2605,Z7052,Z2605,Z2605⟩,Z3708⟩,⟨⟨(R Z913 u84 84),(R (R Z5369 u90 90) u117 117),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R Z1920 u117 117),Z6298,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u62 (R u56 Z2787 56) 62),Z7198,(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩,Z3877⟩⟩,⟨⟨⟨(R u71 Z319 71),(R (R Z4467 u63 63) u127 127),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1165 71),(R (R Z5683 u36 36) u117 117),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2162 u46 46),Z6530,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨Z3119,(R Z7450 u28 28),Z3119,Z3119⟩⟩,⟨⟨Z606,(R (R (R Z4719 u63 63) u117 117) u127 127),Z606,Z606⟩,⟨(R u126 Z1541 126),(R (R (R Z5816 u63 63) u107 107) u127 127),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2461,Z6899,Z2461,Z2461⟩,⟨Z3512,(R Z7692 u28 28),Z3512,Z3512⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z5248 u36 36) u106 106),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1754,Z6126,Z1754,Z1754⟩,⟨Z2642,Z7084,Z2642,Z2642⟩,Z3754⟩,⟨⟨(R u20 (R u4 Z980 4) 20),(R (R Z5388 u90 90) u107 107),(R u20 (R u4 Z980 4) 20),(R u20 (R u4 Z980 4) 20)⟩,⟨Z1956,Z6352,Z1956,Z1956⟩,⟨(R (R Z2877 u117 117) u127 127),Z7227,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,(R Z4086 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4251 u63 63) u127 127),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1076,(R Z5524 u36 36),Z1076,Z1076⟩,⟨(R u7 Z1993 7),(R Z6410 u28 28),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2946 57),Z7278,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z387,(R (R Z4551 u63 63) u127 127),Z387,Z387⟩,⟨(R (R Z1233 u84 84) u120 120),Z5732,(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u12 Z2258 12),Z6592,(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨(R u126 Z3204 126),Z7518,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z653,Z4971,Z653,Z653⟩,⟨Z1633,(R (R Z5856 u63 63) u127 127),Z1633,Z1633⟩,⟨Z2503,Z6939,Z2503,Z2503⟩,⟨Z3596,(R Z7752 u28 28),Z3596,Z3596⟩⟩,⟨⟨(R Z809 u76 76),Z5287,(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1845,Z6192,Z1845,Z1845⟩,⟨(R u56 Z2677 56),Z7119,(R u56 Z2677 56),(R u56 Z2677 56)⟩,Z3805⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4286 u90 90),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1112,(R (R Z5576 u63 63) u127 127),Z1112,Z1112⟩,⟨(R u56 Z2044 56),Z6448,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u121 Z2964 121),(R Z7322 u28 28),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u12 Z453 12),(R Z4594 u107 107),(R u12 Z453 12),(R u12 Z453 12)⟩,⟨(R u27 Z1358 27),(R (R (R (R Z5760 u63 63) u106 106) u107 107) u127 127),(R u27 Z1358 27),(R u27 Z1358 27)⟩,⟨Z2339,Z6664,Z2339,Z2339⟩,⟨Z3323,Z7583,Z3323,Z3323⟩⟩,⟨⟨Z691,(R Z5023 u107 107),Z691,Z691⟩,⟨Z1655,Z6036,Z1655,Z1655⟩,⟨Z2570,Z7038,Z2570,Z2570⟩,⟨Z3663,Z7830,Z3663,Z3663⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z5331 u90 90) u107 107),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1873,Z6252,Z1873,Z1873⟩,⟨Z2735,Z7159,Z2735,Z2735⟩,Z3858⟩⟩,⟨⟨⟨Z291,Z4402,Z291,Z291⟩,⟨(R u7 Z1135 7),(R (R Z5654 u36 36) u107 107),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u57 Z2086 57),Z6500,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R Z3092 u64 64),(R Z7413 u28 28),(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R (R Z545 u91 91) u107 107),Z4654,(R (R Z545 u91 91) u107 107),(R (R Z545 u91 91) u107 107)⟩,⟨(R Z1472 u30 30),(R (R Z5792 u107 107) u117 117),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2412,Z6887,Z2412,Z2412⟩,⟨Z3433,Z7627,Z3433,Z3433⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z5204 u90 90) u117 117),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1703 65),Z6098,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2611,Z7061,Z2611,Z2611⟩,Z3715⟩,⟨⟨Z917,(R (R Z5374 u90 90) u106 106),Z917,Z917⟩,⟨Z1924,Z6308,Z1924,Z1924⟩,⟨(R u126 Z2815 126),Z7204,(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z4056⟩⟩,⟨⟨⟨(R u71 Z324 71),(R (R Z4478 u36 36) u107 107),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1172 71),(R (R (R Z5692 u36 36) u63 63) u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2198,(R Z6544 u28 28),Z2198,Z2198⟩,⟨Z3124,Z7484,Z3124,Z3124⟩⟩,⟨⟨Z621,(R (R Z4732 u63 63) u127 127),Z621,Z621⟩,⟨(R u27 Z1554 27),(R (R Z5827 u63 63) u127 127),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6904,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3530,Z7708,Z3530,Z3530⟩⟩,⟨⟨Z758,(R (R (R Z5257 u36 36) u63 63) u127 127),Z758,Z758⟩,⟨Z1761,(R Z6132 u28 28),Z1761,Z1761⟩,⟨Z2646,Z7091,Z2646,Z2646⟩,Z3759⟩,⟨⟨(R u20 (R u4 Z989 4) 20),(R (R (R Z5396 u63 63) u90 90) u127 127),(R u20 (R u4 Z989 4) 20),(R u20 (R u4 Z989 4) 20)⟩,⟨Z1965,(R Z6362 u28 28),Z1965,Z1965⟩,⟨(R u56 Z2888 56),(R Z7238 u28 28),(R u56 Z2888 56),(R u56 Z2888 56)⟩,(R Z4107 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u3 3),(R Z4192 u90 90),(R (R (R u1 Z18 1) u2 2) u3 3),(R (R (R u1 Z18 1) u2 2) u3 3)⟩,⟨Z1046,(R Z5403 u90 90),Z1046,Z1046⟩,⟨Z1973,Z6382,Z1973,Z1973⟩,⟨(R (R u56 Z2904 56) u64 64),(R Z7249 u28 28),(R (R u56 Z2904 56) u64 64),(R (R u56 Z2904 56) u64 64)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4498 u36 36) u117 117),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u20 Z1183 20),(R (R (R Z5707 u36 36) u63 63) u127 127),(R u20 Z1183 20),(R u20 Z1183 20)⟩,⟨Z2208,(R Z6554 u28 28),Z2208,Z2208⟩,⟨(R u126 (R u121 Z3157 121) 126),Z7492,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z631,(R (R Z4940 u36 36) u90 90),Z631,Z631⟩,⟨(R Z1600 u91 91),(R (R Z5837 u63 63) u127 127),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨Z2487,Z6911,Z2487,Z2487⟩,⟨Z3566,Z7732,Z3566,Z3566⟩⟩,⟨⟨(R Z782 u8 8),(R Z5264 u117 117),(R Z782 u8 8),(R Z782 u8 8)⟩,⟨Z1779,Z6152,Z1779,Z1779⟩,⟨Z2658,Z7098,Z2658,Z2658⟩,Z3776⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4263 u90 90),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1097 u30 30),(R Z5546 u106 106),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u71 Z2010 71),Z6422,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u121 Z2951 121),Z7287,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4560 u106 106),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u57 (R u27 Z1248 27) 57),(R (R Z5742 u63 63) u127 127),(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨(R (R (R Z2291 u76 76) u106 106) u107 107),Z6626,(R (R (R Z2291 u76 76) u106 106) u107 107),(R (R (R Z2291 u76 76) u106 106) u107 107)⟩,⟨(R u126 Z3209 126),(R Z7527 u28 28),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R Z674 u46 46),(R Z4994 u36 36),(R Z674 u46 46),(R Z674 u46 46)⟩,⟨Z1640,(R (R Z5868 u63 63) u127 127),Z1640,Z1640⟩,⟨(R u57 Z2509 57),(R Z6961 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3618,(R Z7764 u28 28),Z3618,Z3618⟩⟩,⟨⟨(R u1 Z823 1),(R Z5294 u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1852,Z6212,Z1852,Z1852⟩,⟨Z2695,(R Z7130 u28 28),Z2695,Z2695⟩,Z3825⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R (R Z4310 u63 63) u90 90) u127 127),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1118,(R (R (R Z5597 u36 36) u63 63) u127 127),Z1118,Z1118⟩,⟨Z2067,Z6468,Z2067,Z2067⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7357 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R (R (R Z489 u76 76) u90 90) u106 106),(R (R Z4608 u107 107) u117 117),(R (R (R Z489 u76 76) u90 90) u106 106),(R (R (R Z489 u76 76) u90 90) u106 106)⟩,⟨(R (R u27 Z1365 27) u28 28),(R Z5772 u106 106),(R (R u27 Z1365 27) u28 28),(R (R u27 Z1365 27) u28 28)⟩,⟨Z2347,Z6688,Z2347,Z2347⟩,⟨Z3373,(R Z7590 u28 28),Z3373,Z3373⟩⟩,⟨⟨Z700,(R (R Z5041 u63 63) u127 127),Z700,Z700⟩,⟨(R u1 Z1663 1),Z6052,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2585,(R Z7043 u28 28),Z2585,Z2585⟩,⟨Z3675,Z7849,Z3675,Z3675⟩⟩,⟨⟨(R u20 Z877 20),(R (R (R Z5353 u36 36) u90 90) u106 106),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1893,Z6276,Z1893,Z1893⟩,⟨Z2772,Z7170,Z2772,Z2772⟩,Z3864⟩⟩,⟨⟨⟨Z296,(R Z4422 u36 36),Z296,Z296⟩,⟨(R u7 Z1145 7),(R (R Z5667 u36 36) u106 106),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2128 121),Z6512,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3103,Z7440,Z3103,Z3103⟩⟩,⟨⟨(R u12 (R u4 Z557 4) 12),(R (R Z4672 u63 63) u127 127),(R u12 (R u4 Z557 4) 12),(R u12 (R u4 Z557 4) 12)⟩,⟨Z1495,(R (R (R Z5801 u63 63) u107 107) u127 127),Z1495,Z1495⟩,⟨(R Z2449 u107 107),Z6892,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3445,Z7637,Z3445,Z3445⟩⟩,⟨⟨(R u71 Z733 71),(R Z5225 u106 106),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R (R Z1734 u2 2) u36 36),Z6108,(R (R Z1734 u2 2) u36 36),(R (R Z1734 u2 2) u36 36)⟩,⟨Z2620,(R Z7072 u28 28),Z2620,Z2620⟩,Z3733⟩,⟨⟨(R Z966 u84 84),(R (R Z5380 u90 90) u106 106),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z1945 u46 46),Z6324,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u56 Z2826 56),(R Z7217 u28 28),(R u56 Z2826 56),(R u56 Z2826 56)⟩,Z4070⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4215 u106 106),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1054,(R (R (R Z5411 u63 63) u90 90) u127 127),Z1054,Z1054⟩,⟨Z1977,Z6394,Z1977,Z1977⟩,⟨(R u57 Z2939 57),(R Z7253 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4514 u106 106),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u56 Z1197 56),(R Z5712 u106 106),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨Z2245,(R Z6563 u28 28),Z2245,Z2245⟩,⟨(R u126 Z3197 126),Z7499,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z644,(R Z4946 u90 90),Z644,Z644⟩,⟨(R (R Z1604 u91 91) u127 127),(R (R Z5842 u63 63) u127 127),(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨Z2495,Z6925,Z2495,Z2495⟩,⟨Z3572,(R Z7738 u28 28),Z3572,Z3572⟩⟩,⟨⟨Z798,(R Z5269 u106 106),Z798,Z798⟩,⟨(R Z1791 u3 3),Z6176,(R Z1791 u3 3),(R Z1791 u3 3)⟩,⟨Z2663,Z7103,Z2663,Z2663⟩,Z3783⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4275 u90 90) u106 106),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1102 u30 30),(R Z5554 u107 107),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u71 Z2018 71),Z6432,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2956 121),Z7293,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4576 u106 106) u117 117),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1282 u90 90) u91 91),(R (R (R Z5749 u63 63) u117 117) u127 127),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨Z2310,Z6636,Z2310,Z2310⟩,⟨(R u126 Z3306 126),Z7557,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z679,(R Z5013 u106 106),Z679,Z679⟩,⟨Z1646,Z5902,Z1646,Z1646⟩,⟨(R u57 Z2525 57),Z6978,(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3633,(R Z7768 u28 28),Z3633,Z3633⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z5302 u63 63) u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1861,Z6228,Z1861,Z1861⟩,⟨(R (R Z2715 u84 84) u120 120),(R Z7135 u28 28),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,Z3829⟩⟩,⟨⟨⟨Z267,Z4380,Z267,Z267⟩,⟨Z1124,(R (R Z5631 u63 63) u127 127),Z1124,Z1124⟩,⟨(R Z2077 u120 120),Z6484,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u57 (R u27 Z3022 27) 57),Z7391,(R u57 (R u27 Z3022 27) 57),(R u57 (R u27 Z3022 27) 57)⟩⟩,⟨⟨Z493,(R (R (R Z4620 u63 63) u107 107) u127 127),Z493,Z493⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R Z5779 u106 106) u117 117),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R u126 Z2388 126),Z6704,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3380,(R Z7594 u28 28),Z3380,Z3380⟩⟩,⟨⟨Z704,(R Z5194 u90 90),Z704,Z704⟩,⟨(R u65 Z1689 65),(R Z6062 u28 28),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2593,Z7049,Z2593,Z2593⟩,Z3691⟩,⟨⟨Z909,(R (R Z5363 u90 90) u106 106),Z909,Z909⟩,⟨Z1899,Z6292,Z1899,Z1899⟩,⟨(R u62 Z2781 62),Z7189,(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3874⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4446,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1158 71),(R (R (R Z5676 u36 36) u107 107) u117 117),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2159 u46 46),Z6524,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3115,(R Z7447 u28 28),Z3115,Z3115⟩⟩,⟨⟨(R (R u12 Z569 12) u28 28),(R (R Z4706 u63 63) u127 127),(R (R u12 Z569 12) u28 28),(R (R u12 Z569 12) u28 28)⟩,⟨(R u126 Z1530 126),(R (R (R Z5810 u63 63) u107 107) u127 127),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R (R Z2453 u107 107) u127 127),Z6896,(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨Z3458,(R Z7688 u28 28),Z3458,Z3458⟩⟩,⟨⟨(R u71 Z742 71),(R Z5235 u36 36),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1744,Z6118,Z1744,Z1744⟩,⟨Z2630,Z7080,Z2630,Z2630⟩,Z3739⟩,⟨⟨(R u20 Z971 20),(R (R Z5384 u90 90) u107 107),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1952,Z6340,Z1952,Z1952⟩,⟨(R (R Z2874 u117 117) u120 120),Z7223,(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩,(R Z4082 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4228,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1073 u117 117),(R Z5509 u36 36),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R u7 Z1987 7),Z6404,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z2943 57),Z7258,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4539 u117 117),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1229 u84 84),(R Z5720 u107 107),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u12 Z2252 12),Z6576,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨(R u126 Z3201 126),(R Z7512 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z650,(R (R (R Z4951 u63 63) u90 90) u127 127),Z650,Z650⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5852 u63 63) u127 127),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2500,Z6932,Z2500,Z2500⟩,⟨Z3593,(R Z7745 u28 28),Z3593,Z3593⟩⟩,⟨⟨(R Z805 u76 76),(R Z5279 u107 107),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R Z1815 u107 107),Z6184,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u56 Z2667 56),(R Z7108 u28 28),(R u56 Z2667 56),(R u56 Z2667 56)⟩,Z3789⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4280 u90 90) u107 107),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1108,(R Z5562 u117 117),Z1108,Z1108⟩,⟨(R u71 Z2023 71),Z6440,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2961 121),Z7308,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z436,(R (R (R Z4588 u63 63) u106 106) u127 127),Z436,Z436⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R Z5756 u106 106) u107 107),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R Z2320 u46 46),Z6650,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3320,(R Z7568 u28 28),Z3320,Z3320⟩⟩,⟨⟨Z687,(R Z5019 u106 106),Z687,Z687⟩,⟨Z1652,Z5930,Z1652,Z1652⟩,⟨(R u121 Z2548 121),Z6990,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3645,Z7820,Z3645,Z3645⟩⟩,⟨⟨(R u65 Z851 65),(R (R (R Z5309 u63 63) u117 117) u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1869 u68 68),Z6244,(R Z1869 u68 68),(R Z1869 u68 68)⟩,⟨Z2723,Z7154,Z2723,Z2723⟩,Z3837⟩⟩,⟨⟨⟨(R Z271 u8 8),Z4390,(R Z271 u8 8),(R Z271 u8 8)⟩,⟨Z1128,(R (R (R Z5649 u63 63) u117 117) u127 127),Z1128,Z1128⟩,⟨(R Z2081 u120 120),(R Z6495 u28 28),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u121 Z3046 121),Z7407,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R (R Z4647 u63 63) u127 127),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨Z1461,(R (R (R Z5788 u63 63) u106 106) u127 127),Z1461,Z1461⟩,⟨Z2401,Z6884,Z2401,Z2401⟩,⟨Z3386,Z7615,Z3386,Z3386⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z5199 u90 90) u107 107),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1698 65),Z6080,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2607,Z7054,Z2607,Z2607⟩,Z3710⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z5371 u90 90),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R Z1921 u117 117),Z6300,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u62 Z2789 62),Z7200,(R u62 Z2789 62),(R u62 Z2789 62)⟩,Z3878⟩⟩,⟨⟨⟨(R u71 Z320 71),(R Z4470 u36 36),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1167 71),(R (R (R Z5686 u36 36) u63 63) u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2193,Z6532,Z2193,Z2193⟩,⟨Z3120,(R Z7451 u28 28),Z3120,Z3120⟩⟩,⟨⟨Z609,(R (R (R Z4720 u63 63) u117 117) u127 127),Z609,Z609⟩,⟨(R u126 Z1542 126),Z5818,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2463,Z6900,Z2463,Z2463⟩,⟨Z3519,(R Z7693 u28 28),Z3519,Z3519⟩⟩,⟨⟨(R u71 Z749 71),(R Z5252 u36 36),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1757,Z6128,Z1757,Z1757⟩,⟨Z2643,(R Z7085 u28 28),Z2643,Z2643⟩,Z3756⟩,⟨⟨(R u20 (R u4 Z982 4) 20),(R (R (R (R Z5389 u63 63) u90 90) u107 107) u127 127),(R u20 (R u4 Z982 4) 20),(R u20 (R u4 Z982 4) 20)⟩,⟨Z1957,Z6356,Z1957,Z1957⟩,⟨(R u56 Z2881 56),(R Z7228 u28 28),(R u56 Z2881 56),(R u56 Z2881 56)⟩,(R Z4088 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4252 u63 63) u127 127),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1077,(R (R (R Z5531 u36 36) u63 63) u127 127),Z1077,Z1077⟩,⟨(R u7 Z1995 7),(R Z6412 u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2947 57),Z7279,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4554 u106 106) u107 107),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1234 u84 84) u120 120),Z5733,(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R u12 Z2261 12),Z6596,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨(R u126 Z3205 126),Z7520,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z654,(R Z4979 u36 36),Z654,Z654⟩,⟨Z1635,(R Z5858 u117 117),Z1635,Z1635⟩,⟨Z2504,Z6942,Z2504,Z2504⟩,⟨Z3610,(R Z7753 u28 28),Z3610,Z3610⟩⟩,⟨⟨(R Z810 u76 76),(R Z5288 u117 117),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1846,(R Z6194 u28 28),Z1846,Z1846⟩,⟨(R u56 (R u20 Z2679 20) 56),Z7124,(R u56 (R u20 Z2679 20) 56),(R u56 (R u20 Z2679 20) 56)⟩,Z3806⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4288 u90 90),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1113,(R Z5577 u117 117),Z1113,Z1113⟩,⟨(R (R Z2052 u8 8) u36 36),Z6452,(R (R Z2052 u8 8) u36 36),(R (R Z2052 u8 8) u36 36)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7333 u28 28),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u12 Z456 12),(R Z4596 u107 107),(R u12 Z456 12),(R u12 Z456 12)⟩,⟨(R u27 Z1359 27),(R Z5761 u106 106),(R u27 Z1359 27),(R u27 Z1359 27)⟩,⟨Z2342,Z6672,Z2342,Z2342⟩,⟨Z3328,Z7584,Z3328,Z3328⟩⟩,⟨⟨Z692,(R Z5024 u107 107),Z692,Z692⟩,⟨Z1656,Z6040,Z1656,Z1656⟩,⟨Z2576,Z7039,Z2576,Z2576⟩,⟨Z3665,Z7831,Z3665,Z3665⟩⟩,⟨⟨Z859,(R Z5333 u90 90),Z859,Z859⟩,⟨Z1876,(R Z6256 u28 28),Z1876,Z1876⟩,⟨Z2740,Z7163,Z2740,Z2740⟩,Z3859⟩⟩,⟨⟨⟨Z292,(R Z4408 u117 117),Z292,Z292⟩,⟨(R u7 Z1137 7),(R Z5658 u36 36),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u57 Z2089 57),Z6502,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R Z3093 u28 28) u64 64),Z7418,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u12 Z547 12),(R Z4660 u117 117),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨Z1475,(R (R (R Z5795 u63 63) u107 107) u127 127),Z1475,Z1475⟩,⟨Z2423,Z6888,Z2423,Z2423⟩,⟨Z3437,Z7628,Z3437,Z3437⟩⟩,⟨⟨(R u7 Z720 7),(R Z5206 u90 90),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1704 65),Z6100,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2612,Z7064,Z2612,Z2612⟩,Z3716⟩,⟨⟨(R u27 (R u20 Z922 20) 27),(R (R Z5375 u90 90) u106 106),(R u27 (R u20 Z922 20) 27),(R u27 (R u20 Z922 20) 27)⟩,⟨Z1925,(R Z6310 u28 28),Z1925,Z1925⟩,⟨(R u126 Z2816 126),(R Z7205 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R Z4058 u90 90)⟩⟩,⟨⟨⟨(R u71 Z325 71),(R (R Z4480 u36 36) u107 107),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1174 71),(R (R (R Z5697 u36 36) u63 63) u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2200,(R Z6548 u28 28),Z2200,Z2200⟩,⟨(R u62 (R u57 Z3129 57) 62),Z7486,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z623,(R Z4921 u90 90),Z623,Z623⟩,⟨(R u27 Z1564 27),(R Z5828 u117 117),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R (R Z2478 u46 46) u64 64),Z6905,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3531,Z7723,Z3531,Z3531⟩⟩,⟨⟨(R u12 Z770 12),(R Z5258 u106 106),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨(R Z1762 u106 106),Z6136,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2647,Z7092,Z2647,Z2647⟩,Z3760⟩,⟨⟨(R (R u20 Z992 20) u28 28),(R Z5397 u90 90),(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,⟨Z1966,(R Z6364 u28 28),Z1966,Z1966⟩,⟨(R u56 Z2897 56),Z7244,(R u56 Z2897 56),(R u56 Z2897 56)⟩,(R Z4108 u117 117)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31761 ok31761)
