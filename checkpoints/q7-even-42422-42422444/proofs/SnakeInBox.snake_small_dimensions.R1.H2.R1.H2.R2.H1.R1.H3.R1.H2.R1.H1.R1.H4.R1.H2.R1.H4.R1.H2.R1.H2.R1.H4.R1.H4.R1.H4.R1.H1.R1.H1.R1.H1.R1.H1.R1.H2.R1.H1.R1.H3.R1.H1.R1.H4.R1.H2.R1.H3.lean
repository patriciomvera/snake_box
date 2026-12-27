import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1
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
private def s21851 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 119858310889524) (lf 90117) (lf 90117)) (node (lf 12819259543) (lf 1103509461987557396) (lf 12819259543) (lf 12819259543)) (node (lf 141302345441489) (lf 936849887898239002) (lf 141302345441489) (lf 141302345441489)) (lf 3342673)) (node (node (lf 5570207763) (lf 125358956036148) (lf 5570207763) (lf 5570207763)) (node (lf 9445602264933595545776) (lf 1130512369261789222) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 17047609574) (lf 891820490707484740) (lf 17047609574) (lf 17047609574)) (lf 102266124582923)) (node (node (lf 103914386186389) (lf 139650862661696) (lf 103914386186389) (lf 103914386186389)) (node (lf 972891882211819716) (lf 1130534361507938372) (lf 972891882211819716) (lf 972891882211819716)) (lf 2056379) (lf 15302230040)) (node (node (lf 161635054706722) (lf 1144034160575987798) (lf 161635054706722) (lf 161635054706722)) (node (lf 12618104422856248672278) (lf 972862191839690772) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3326231) (lf 837764099160358940))) (node (node (node (lf 106501) (lf 1671340) (lf 106501) (lf 106501)) (node (lf 105015911211163) (lf 1130525562327777302) (lf 105015911211163) (lf 105015911211163)) (node (lf 125909316706469) (lf 999917875270238240) (lf 125909316706469) (lf 125909316706469)) (lf 3408225)) (node (node (lf 46732801187861) (lf 109963645616186) (lf 46732801187861) (lf 46732801187861)) (node (lf 14161633475) (lf 1130511270018580522) (lf 14161633475) (lf 14161633475)) (node (lf 679987) (lf 1044949475108126800) (lf 679987) (lf 679987)) (lf 102260353220619)) (node (node (lf 2214846491) (lf 119860189937736) (lf 2214846491) (lf 2214846491)) (node (lf 114912724082829) (lf 134705745428584) (lf 114912724082829) (lf 114912724082829)) (lf 141304358953183) (lf 981890277923356696)) (node (node (lf 1342104577679573002) (lf 9371981937213971415130) (lf 1342104577679573002) (lf 1342104577679573002)) (node (lf 122610379350171) (lf 828759098391920660) (lf 122610379350171) (lf 122610379350171)) (lf 3244321) (lf 918836589034422300))) (node (node (node (lf 598033) (lf 136354744074360) (lf 598033) (lf 598033)) (node (lf 69823350956063) (lf 1130534358689366042) (lf 69823350956063) (lf 69823350956063)) (node (lf 131407277777095) (lf 828759099599880230) (lf 131407277777095) (lf 131407277777095)) (lf 3424633)) (node (node (lf 2214797333) (lf 9371927876426256826426) (lf 2214797333) (lf 2214797333)) (node (lf 1026932878649892996) (lf 1130514568956166192) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 2040053) (lf 8560199085085080240196) (lf 2040053) (lf 2040053)) (lf 123151745466379)) (node (node (lf 53328528744465) (lf 119860458373206) (lf 53328528744465) (lf 53328528744465)) (node (lf 7449731147) (lf 7231790286609372577804) (lf 7449731147) (lf 7449731147)) (lf 3219847) (lf 126457528238104)) (node (node (lf 1450155) (lf 139653412798566) (lf 1450155) (lf 1450155)) (node (lf 53332690034775) (lf 8560226080294565445652) (lf 53332690034775) (lf 53332690034775)) (lf 3522869) (lf 8265042150715703230492))) (node (node (node (lf 112161729912964) (lf 1035937872303685684) (lf 112161729912964) (lf 112161729912964)) (node (lf 35738356162593) (lf 138001058660388) (lf 35738356162593) (lf 35738356162593)) (node (lf 991337) (lf 882806693846089776) (lf 991337) (lf 991337)) (lf 102258473893899)) (node (node (lf 1286173) (lf 13691781184) (lf 1286173) (lf 1286173)) (node (lf 57729259987013) (lf 134706147819630) (lf 57729259987013) (lf 57729259987013)) (node (lf 206716307161192) (lf 8560226109981379395658) (lf 206716307161192) (lf 206716307161192)) (lf 900805692213133336)) (node (node (lf 11476967587) (lf 704596) (lf 11476967587) (lf 11476967587)) (node (lf 5839167571) (lf 7231844329804901122060) (lf 5839167571) (lf 5839167571)) (lf 3244301) (lf 1008926169741606936)) (node (node (lf 1532083) (lf 1103512759985618956) (lf 1532083) (lf 1532083)) (node (lf 53332689952801) (lf 999917874599149590) (lf 53332689952801) (lf 53332689952801)) (lf 3178821) (lf 8265123215508996046876)))) (node (node (node (node (lf 286739) (lf 102266124795962) (lf 286739) (lf 286739)) (node (lf 1107989974287270054) (lf 1130491477466808342) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 9445746397716005191840) (lf 8560226083593100328986) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3490133)) (node (node (lf 12013707411) (lf 15033172020) (lf 12013707411) (lf 12013707411)) (node (lf 9445602263833815416992) (lf 1130517866820010022) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 7449944145) (lf 999906881764573252) (lf 7449944145) (lf 7449944145)) (lf 123156845821963)) (node (node (lf 103914654638229) (lf 1117004871196672072) (lf 103914654638229) (lf 103914654638229)) (node (lf 1044953874766045380) (lf 134704671539270) (lf 1044953874766045380) (lf 1044953874766045380)) (lf 2105589) (lf 109955995041816)) (node (node (lf 319525) (lf 139653278580822) (lf 319525) (lf 319525)) (node (lf 16644833497) (lf 828750302298767380) (lf 16644833497) (lf 16644833497)) (lf 3195163) (lf 94568469676060))) (node (node (node (lf 1409392645) (lf 1409108) (lf 1409392645) (lf 1409392645)) (node (lf 9224227824150619963546) (lf 1130491477735243802) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1099004218327990436) (lf 8560036937906308562980) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3539297)) (node (node (lf 10470203538) (lf 102260353433658) (lf 10470203538) (lf 10470203538)) (node (lf 112713432342723) (lf 1130525563669954602) (lf 112713432342723) (lf 112713432342723)) (node (lf 2007267) (lf 130856380727406) (lf 2007267) (lf 2007267)) (lf 105558753935371)) (node (node (lf 2080595991) (lf 9371954905720602493000) (lf 2080595991) (lf 2080595991)) (node (lf 121510062301325) (lf 1130534363252768862) (lf 121510062301325) (lf 121510062301325)) (lf 9445881521099734106334) (lf 12885426200)) (node (node (lf 102266125508770) (lf 1035953273654001760) (lf 102266125508770) (lf 102266125508770)) (node (lf 9224371956933029675210) (lf 882806691967041556) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3227943) (lf 102265050841116))) (node (node (node (lf 221195) (lf 17047060606) (lf 221195) (lf 221195)) (node (lf 1432213955031851038) (lf 1130500274231050272) (lf 1432213955031851038) (lf 1432213955031851038)) (node (lf 131407143297191) (lf 882806693175001126) (lf 131407143297191) (lf 131407143297191)) (lf 3539321)) (node (node (lf 85231410240267290920763402) (lf 9371981919621785370682) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 56630687948871) (lf 1130525564072607792) (lf 56630687948871) (lf 56630687948871)) (node (lf 8121147479) (lf 999917877686157380) (lf 8121147479) (lf 8121147479)) (lf 14630469643)) (node (node (lf 87046200935750735069642768) (lf 125358956970074) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 1712209) (lf 972858892767887372) (lf 1712209) (lf 1712209)) (lf 3350935) (lf 119852807913496)) (node (node (lf 1400999) (lf 1130488178260787212) (lf 1400999) (lf 1400999)) (node (lf 69825364451407) (lf 6125012669280108625942) (lf 69825364451407) (lf 69825364451407)) (lf 3506491) (lf 1035940074951065628))) (node (node (node (lf 2214731789) (lf 126457528238132) (lf 2214731789) (lf 2214731789)) (node (lf 175926222913568) (lf 1103509463061299236) (lf 175926222913568) (lf 175926222913568)) (node (lf 128108608659657) (lf 999900284157935664) (lf 128108608659657) (lf 128108608659657)) (lf 196619)) (node (node (lf 18143888187405) (lf 8265123235300205346880) (lf 18143888187405) (lf 18143888187405)) (node (lf 5436416069) (lf 1130514569895690302) (lf 5436416069) (lf 5436416069)) (lf 136905775456473) (lf 981870486713761816)) (node (node (lf 8338730055520019054755) (lf 14630469716) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5839151123) (lf 828755799320117260) (lf 5839151123) (lf 5839151123)) (lf 3162383) (lf 125359358738456)) (node (node (lf 12550824083) (lf 1130488178797658132) (lf 12550824083) (lf 12550824083)) (node (lf 193520556703776) (lf 7231844337501482516506) (lf 193520556703776) (lf 193520556703776)) (lf 3211591) (lf 9371927859933582409756)))) (node (node (node (node (lf 1204357) (lf 981890283426496576) (lf 1204357) (lf 1204357)) (node (lf 1107989973884518550) (lf 1130496975025029142) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 6913024035) (lf 828753601639006240) (lf 6913024035) (lf 6913024035)) (lf 3490135)) (node (node (lf 14161207443) (lf 15435874356) (lf 14161207443) (lf 14161207443)) (node (lf 5033746499) (lf 1103509463195516966) (lf 5033746499) (lf 5033746499)) (node (lf 860209) (lf 118760544862278) (lf 860209) (lf 860209)) (lf 5637570571)) (node (node (lf 103914386137229) (lf 1117002666804412488) (lf 103914386137229) (lf 103914386137229)) (node (lf 1486237360290619402) (lf 1103512763877933126) (lf 1486237360290619402) (lf 1486237360290619402)) (lf 2007229) (lf 126450682724376)) (node (node (lf 7046832165) (lf 1026943874973302874) (lf 7046832165) (lf 7046832165)) (node (lf 1794139) (lf 972865490374623252) (lf 1794139) (lf 1794139)) (lf 3326235) (lf 900805692213329948))) (node (node (node (lf 10000375941) (lf 1008926174841929818) (lf 10000375941) (lf 10000375941)) (node (lf 12685107373) (lf 1130500273828397082) (lf 12685107373) (lf 12685107373)) (node (lf 61029942616103) (lf 8560081973902582349860) (lf 61029942616103) (lf 61029942616103)) (lf 3457393)) (node (node (lf 1237015) (lf 12482936890) (lf 1237015) (lf 1237015)) (node (lf 112713432342661) (lf 138001058758704) (lf 112713432342661) (lf 112713432342661)) (node (lf 2023635) (lf 972885284402790462) (lf 2023635) (lf 2023635)) (lf 13690912779)) (node (node (lf 6375596055) (lf 9371981927318366765128) (lf 6375596055) (lf 6375596055)) (node (lf 990904631520952460) (lf 5682263784414951669772) (lf 990904631520952460) (lf 990904631520952460)) (lf 17249067233) (lf 981894675969933336)) (node (node (lf 103915728511141) (lf 136354475212896) (lf 103915728511141) (lf 103915728511141)) (node (lf 9224371956382669815962) (lf 118759605043220) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3195179) (lf 864776896133988380))) (node (node (node (lf 9887580933094851559428) (lf 981886979388424244) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 1581247) (lf 138003206111264) (lf 1581247) (lf 1581247)) (node (lf 9076843046387410583718) (lf 118759605190694) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3359103)) (node (node (lf 102814874558611) (lf 8043681241621995257920) (lf 102814874558611) (lf 102814874558611)) (node (lf 12027736550504854511682) (lf 1130534360165761072) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 17114800375) (lf 972891882009526342) (lf 17114800375) (lf 17114800375)) (lf 1117015860944044043)) (node (node (lf 12886220956) (lf 1117015866581385312) (lf 12886220956) (lf 12886220956)) (node (lf 12396644407632502259728) (lf 6272568601973985820684) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 3383707) (lf 688152)) (node (node (lf 1958055) (lf 1130496974353940492) (lf 1958055) (lf 1958055)) (node (lf 105785658223678075989245982) (lf 972865490508840982) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3309887) (lf 1035913683047972892))) (node (node (node (lf 401425) (lf 15301509172) (lf 401425) (lf 401425)) (node (lf 141300197744801) (lf 1103478676869480486) (lf 141300197744801) (lf 141300197744801)) (node (lf 128108541542600) (lf 972886382974910512) (lf 128108541542600) (lf 128108541542600)) (lf 837755296490422283)) (node (node (lf 1279039888305635340) (lf 1026943873228472384) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 119310502125765) (lf 1130531062570352702) (lf 119310502125765) (lf 119310502125765)) (lf 136904835801273) (lf 10469212184)) (node (node (lf 125905692565637) (lf 1867860) (lf 125905692565637) (lf 125905692565637)) (node (lf 14698569875) (lf 1044953870201847820) (lf 14698569875) (lf 14698569875)) (lf 3293455) (lf 126459138850840)) (node (node (lf 169328347742228) (lf 1103473178103300116) (lf 169328347742228) (lf 169328347742228)) (node (lf 123710025179345) (lf 6494019610548032061466) (lf 123710025179345) (lf 123710025179345)) (lf 3342663) (lf 15302098972)))) (node (node (node (node (lf 1597587) (lf 109962706190408) (lf 1597587) (lf 1597587)) (node (lf 34638576050203) (lf 1130507970141470742) (lf 34638576050203) (lf 34638576050203)) (node (lf 15504007331) (lf 1071957877122252832) (lf 15504007331) (lf 15504007331)) (lf 3539291)) (node (node (lf 1220629) (lf 8043645209526441345082) (lf 1220629) (lf 1220629)) (node (lf 15235326147) (lf 1103478677137915946) (lf 15235326147) (lf 15235326147)) (node (lf 974931) (lf 936859785516154954) (lf 974931) (lf 974931)) (lf 139646432870411)) (node (node (lf 8117414157133615939732) (lf 13422477384) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 13691871426) (lf 1130525566220091472) (lf 13691871426) (lf 13691871426)) (lf 69826438225983) (lf 12482723864)) (node (node (lf 1400875) (lf 15302606938) (lf 1400875) (lf 1400875)) (node (lf 1558297154224209946) (lf 8560027921910960783380) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3490077) (lf 1035913683047710748))) (node (node (node (lf 13221666949) (lf 125359359361120) (lf 13221666949) (lf 13221666949)) (node (lf 12684992669) (lf 1130514567479771162) (lf 12684992669) (lf 12684992669)) (node (lf 108203214782563847118798918) (lf 1044936279626416164) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3506547)) (node (node (lf 1237138) (lf 8265123232001670463546) (lf 1237138) (lf 1237138)) (node (lf 918844288368394372) (lf 1130511270421233712) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1859795) (lf 7674737355146901635140) (lf 1859795) (lf 1859795)) (lf 688139)) (node (node (lf 53330676293663) (lf 15302492244) (lf 53330676293663) (lf 53330676293663)) (node (lf 6376005711) (lf 6272559594774731063308) (lf 6376005711) (lf 6376005711)) (lf 17248821441) (lf 13690912792)) (node (node (lf 792728653582860428) (lf 1144040764491153510) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 15101305037) (lf 8560145015501272629268) (lf 15101305037) (lf 15101305037)) (lf 3375413) (lf 9371810766343270563868))) (node (node (node (lf 112710479093893) (lf 12885426228) (lf 112710479093893) (lf 112710479093893)) (node (lf 17114325179) (lf 1130494776941264932) (lf 17114325179) (lf 17114325179)) (node (lf 8121032807) (lf 8781695105466144456742) (lf 8121032807) (lf 8121032807)) (lf 3506559)) (node (node (lf 102265051635858) (lf 112163071623232) (lf 102265051635858) (lf 102265051635858)) (node (lf 15436677319) (lf 16443441336) (lf 15436677319) (lf 15436677319)) (node (lf 2089207) (lf 1044953874094161990) (lf 2089207) (lf 2089207)) (lf 16643981323)) (node (node (lf 123158188531868) (lf 136354744336504) (lf 123158188531868) (lf 123158188531868)) (node (lf 14027423944) (lf 7305604284502109274124) (lf 14027423944) (lf 14027423944)) (lf 3260681) (lf 123151745466392)) (node (node (lf 12953460909) (lf 1130507969470382092) (lf 12953460909) (lf 12953460909)) (node (lf 139653010940122) (lf 118759605059606) (lf 139653010940122) (lf 139653010940122)) (lf 3440961) (lf 1008892084881113116))) (node (node (node (lf 1204243) (lf 119852807929908) (lf 1204243) (lf 1204243)) (node (lf 106115288670369) (lf 1130507971215212582) (lf 106115288670369) (lf 106115288670369)) (node (lf 8523735143) (lf 8781695110963702595632) (lf 8523735143) (lf 8523735143)) (lf 981870486713761803)) (node (node (lf 88521223397517) (lf 15302393920) (lf 88521223397517) (lf 88521223397517)) (node (lf 128107668906183) (lf 134704671522884) (lf 128107668906183) (lf 128107668906183)) (lf 9187586568371679461560) (lf 13691617304)) (node (node (lf 125355399856260) (lf 17046683732) (lf 125355399856260) (lf 125355399856260)) (node (lf 1531270608053633044) (lf 8559964871516177481748) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3162391) (lf 1144040757645852696)) (node (node (lf 12819308711) (lf 134702523645972) (lf 12819308711) (lf 12819308711)) (node (lf 141302345490593) (lf 8781415875692177211418) (lf 141302345490593) (lf 141302345490593)) (lf 3342667) (lf 139648446742556))))) (node (node (node (node (node (lf 155653) (lf 126455380754484) (lf 155653) (lf 155653)) (node (lf 12819161239) (lf 1130531059751780372) (lf 12819161239) (lf 12819161239)) (node (lf 123709622460577) (lf 1044936278955327514) (lf 123709622460577) (lf 123709622460577)) (lf 3375445)) (node (node (lf 1812127763) (lf 1035947767908483124) (lf 1812127763) (lf 1812127763)) (node (lf 9445602264933595545760) (lf 1103492970520854566) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 909417) (lf 909834889216999492) (lf 909417) (lf 909417)) (lf 105564659515403)) (node (node (lf 103914386186381) (lf 112163608494152) (lf 103914386186381) (lf 103914386186381)) (node (lf 1044949476249747652) (lf 1130514570432561222) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 2105595) (lf 126455380754456)) (node (node (lf 15503515811) (lf 125359358738518) (lf 15503515811) (lf 15503515811)) (node (lf 136904298930377) (lf 6051252713483388846100) (lf 136904298930377) (lf 136904298930377)) (lf 3408153) (lf 864785696924631068))) (node (node (node (lf 172037) (lf 11543429204) (lf 172037) (lf 172037)) (node (lf 102816351084699) (lf 1103509462121775126) (lf 102816351084699) (lf 102816351084699)) (node (lf 128108474179749) (lf 6494001601647080685604) (lf 128108474179749) (lf 128108474179749)) (lf 3440993)) (node (node (lf 83417800140907063963435012) (lf 981896881435787322) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 15235375299) (lf 1130512369530224682) (lf 15235375299) (lf 15235375299)) (node (lf 1666396739890462770) (lf 1071971072872398928) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 981886979388424203)) (node (node (lf 2214846487) (lf 9371927884122838220872) (lf 2214846487) (lf 2214846487)) (node (lf 112713566560397) (lf 134706148081774) (lf 112713566560397) (lf 112713566560397)) (lf 141304358953151) (lf 1008911876090232856)) (node (node (lf 12550774955) (lf 136354072559706) (lf 12550774955) (lf 12550774955)) (node (lf 122610245066955) (lf 972874286467776532) (lf 122610245066955) (lf 122610245066955)) (lf 3277089) (lf 8043618171436002656284))) (node (node (node (lf 598041) (lf 139653278957694) (lf 598041) (lf 598041)) (node (lf 69823216705567) (lf 1130493677161185312) (lf 69823216705567) (lf 69823216705567)) (node (lf 131407277777063) (lf 972874287675736102) (lf 131407277777063) (lf 131407277777063)) (lf 3449251)) (node (node (lf 1261025489527685140) (lf 123157785346106) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 1630279) (lf 1103496269726875696) (lf 1630279) (lf 1630279)) (node (lf 2007269) (lf 972891881875308612) (lf 2007269) (lf 2007269)) (lf 704523)) (node (node (lf 53330676293657) (lf 15302492246) (lf 53330676293657) (lf 53330676293657)) (node (lf 6375989319) (lf 7305577262904345001996) (lf 6375989319) (lf 6375989319)) (lf 3227907) (lf 1671192)) (node (node (lf 1450151) (lf 139654620758136) (lf 1450151) (lf 1450151)) (node (lf 69825498701915) (lf 999917874464931860) (lf 69825498701915) (lf 69825498701915)) (lf 3359035) (lf 8486403079600620503068))) (node (node (node (lf 253969) (lf 13422362676) (lf 253969) (lf 253969)) (node (lf 175926223028272) (lf 1130507971080994852) (lf 175926223028272) (lf 175926223028272)) (node (lf 860233) (lf 891813893100847152) (lf 860233) (lf 860233)) (lf 13690404875)) (node (node (lf 18143888236565) (lf 12885590080) (lf 18143888236565) (lf 18143888236565)) (node (lf 4899528773) (lf 138004682702958) (lf 4899528773) (lf 4899528773)) (node (lf 25233924214) (lf 1044953874765250640) (lf 25233924214) (lf 25233924214)) (lf 112160655245336)) (node (node (lf 12013838499) (lf 139646433149012) (lf 12013838499) (lf 12013838499)) (node (lf 6107603027) (lf 7305631306099873546252) (lf 6107603027) (lf 6107603027)) (lf 3260685) (lf 125358956036120)) (node (node (lf 1466531) (lf 1130534357749841932) (lf 1466531) (lf 1466531)) (node (lf 193520556818512) (lf 6125039693076896153626) (lf 193520556818512) (lf 193520556818512)) (lf 3195205) (lf 1026940572277620764)))) (node (node (node (node (lf 548883) (lf 125356809224250) (lf 548883) (lf 548883)) (node (lf 1107989974287270038) (lf 1130493676490096662) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 9445746397716005126304) (lf 1044953871141371930) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3539285)) (node (node (lf 14161191059) (lf 126459138850868) (lf 14161191059) (lf 14161191059)) (node (lf 1597507) (lf 134704671277094) (lf 1597507) (lf 1597507)) (node (lf 7449944113) (lf 1071964475802632260) (lf 7449944113) (lf 7449944113)) (lf 1409035)) (node (node (lf 121506840682645) (lf 981894675970031688) (lf 121506840682645) (lf 121506840682645)) (node (lf 1663051) (lf 138003206422598) (lf 1663051) (lf 1663051)) (lf 2105565) (lf 5771788312)) (node (node (lf 401447) (lf 15435874390) (lf 401447) (lf 401447)) (node (lf 16644776136) (lf 7231844334202947633172) (lf 16644776136) (lf 16644776136)) (lf 3244315) (lf 125355869569052))) (node (node (node (lf 2483134469) (lf 119858310889558) (lf 2483134469) (lf 2483134469)) (node (lf 9224218816401005428890) (lf 1130493676758532122) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1099005867796758692) (lf 8781397866791225835556) (lf 1099005867796758692) (lf 1099005867796758692)) (lf 3424615)) (node (node (lf 10000416900) (lf 981886979388637242) (lf 10000416900) (lf 10000416900)) (node (lf 125907571876035) (lf 1130531061228175402) (lf 125907571876035) (lf 125907571876035)) (node (lf 2007219) (lf 1044957171689521246) (lf 2007219) (lf 2007219)) (lf 981890277923356683)) (node (node (lf 4228112411) (lf 15302459464) (lf 4228112411) (lf 4228112411)) (node (lf 121509793800333) (lf 1103512766159634536) (lf 121509793800333) (lf 121509793800333)) (lf 9445881521099734106302) (lf 1144019866924613656)) (node (node (lf 97318390292645) (lf 15302656096) (lf 97318390292645) (lf 97318390292645)) (node (lf 9224371956933029675162) (lf 891813891221798932) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3260711) (lf 9371783744745506291740))) (node (node (node (lf 352267) (lf 900822184887795764) (lf 352267) (lf 352267)) (node (lf 1432213954964701214) (lf 134702523744288) (lf 1432213954964701214) (lf 1432213954964701214)) (node (lf 9076870068535266394310) (lf 891813892429758502) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3187075)) (node (node (lf 85232590831888008332066826) (lf 136351925076026) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12027664488512367419458) (lf 1103509463866605616) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 8523800679) (lf 1044953873959944260) (lf 8523800679) (lf 8523800679)) (lf 1117012562409111563)) (node (node (lf 87046201075363972919820304) (lf 1035947774753685594) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 6510223439) (lf 8191020978444014092300) (lf 6510223439) (lf 6510223439)) (lf 3449251) (lf 123151745450008)) (node (node (lf 1564843) (lf 1130491476795719692) (lf 1564843) (lf 1564843)) (node (lf 69825364451359) (lf 6125039690877872898070) (lf 69825364451359) (lf 69825364451359)) (lf 3522875) (lf 85767679016988))) (node (node (node (lf 3288473613) (lf 1671220) (lf 3288473613) (lf 3288473613)) (node (lf 106115691389105) (lf 1103512761596231716) (lf 106115691389105) (lf 106115691389105)) (node (lf 136904835915977) (lf 1044936280431722544) (lf 136904835915977) (lf 136904835915977)) (lf 136347495104523)) (node (node (lf 10477894764999764770828) (lf 1026940574693539904) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 7047028805) (lf 1103496270666399806) (lf 7047028805) (lf 7047028805)) (lf 141303956185305) (lf 1008892084880637976)) (node (node (lf 1351717) (lf 1117012562409111636) (lf 1351717) (lf 1351717)) (node (lf 6107586627) (lf 7453250294686092181516) (lf 6107586627) (lf 6107586627)) (lf 3211535) (lf 1035951066443415576)) (node (node (lf 169328347856932) (lf 1103469879568367636) (lf 169328347856932) (lf 169328347856932)) (node (lf 123710025212121) (lf 7305631313796454940698) (lf 123710025212121) (lf 123710025212121)) (lf 3227975) (lf 1026943870812553244)))) (node (node (node (node (lf 1335429) (lf 125357211877440) (lf 1335429) (lf 1335429)) (node (lf 16711688377) (lf 1103478675795738646) (lf 16711688377) (lf 16711688377)) (node (lf 15504023779) (lf 8560036935707285307424) (lf 15504023779) (lf 15504023779)) (lf 3359067)) (node (node (lf 12013756563) (lf 16643981364) (lf 12013756563) (lf 12013756563)) (node (lf 13356277955) (lf 1130531060959739942) (lf 13356277955) (lf 13356277955)) (node (lf 663601) (lf 999907981276201030) (lf 663601) (lf 663601)) (lf 119852807651339)) (node (node (lf 121506572181645) (lf 1144024264971288648) (lf 121506572181645) (lf 121506572181645)) (node (lf 12175256455500754599946) (lf 1130534361642156102) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 1810621) (lf 426008)) (node (node (lf 860197) (lf 123159932829786) (lf 860197) (lf 860197)) (node (lf 52232909840411) (lf 8560009907512451268628) (lf 52232909840411) (lf 52232909840411)) (lf 3375389) (lf 112160655441948))) (node (node (node (lf 11074117765) (lf 125358956707930) (lf 11074117765) (lf 11074117765)) (node (lf 12685107357) (lf 138001058578458) (lf 12685107357) (lf 12685107357)) (node (lf 57731273252903) (lf 8781442902787499622436) (lf 57731273252903) (lf 57731273252903)) (lf 3482023)) (node (node (lf 1252017190694215698) (lf 1144016568389894202) (lf 1252017190694215698) (lf 1252017190694215698)) (node (lf 125907571875973) (lf 1103486374122078256) (lf 125907571875973) (lf 125907571875973)) (node (lf 2023603) (lf 972886383914434622) (lf 2023603) (lf 2023603)) (lf 1671179)) (node (node (lf 6375858207) (lf 136352864600136) (lf 6375858207) (lf 6375858207)) (node (lf 990906280989720716) (lf 5903624713299868942348) (lf 990906280989720716) (lf 990906280989720716)) (lf 17249067201) (lf 13422362648)) (node (node (lf 97318390243469) (lf 139653010145376) (lf 97318390243469) (lf 97318390243469)) (node (lf 15101305051) (lf 999900282278887444) (lf 15101305051) (lf 15101305051)) (lf 3244331) (lf 8043645193033766928412))) (node (node (node (lf 9887580933094851559428) (lf 12482723892) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 17114341567) (lf 1130531060557086752) (lf 17114341567) (lf 17114341567)) (node (lf 9076870068535266164902) (lf 999900283486847014) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3383707)) (node (node (lf 120407060603027) (lf 8265042170506912530496) (lf 120407060603027) (lf 120407060603027)) (node (lf 13423403202) (lf 134703329247300) (lf 13423403202) (lf 13423403202)) (node (lf 16712130791) (lf 8191291226307494019142) (lf 16712130791) (lf 16712130791)) (lf 1144037459110920203)) (node (node (lf 15033704604) (lf 1144037464345657440) (lf 15033704604) (lf 15033704604)) (node (lf 123709085556937) (lf 6272586616372495335436) (lf 123709085556937) (lf 123709085556937)) (lf 3178761) (lf 136347495596056)) (node (node (lf 1958079) (lf 1103478675124649996) (lf 1958079) (lf 1958079)) (node (lf 140202833862875) (lf 8560009908611962896406) (lf 140202833862875) (lf 140202833862875)) (lf 3350935) (lf 10469670940))) (node (node (node (lf 663569) (lf 126450682986548) (lf 663569) (lf 663569)) (node (lf 106115557171377) (lf 1130500274633703462) (lf 106115557171377) (lf 106115557171377)) (node (lf 136355080093896) (lf 8560181059691454447664) (lf 136355080093896) (lf 136355080093896)) (lf 864776894657298443)) (node (node (lf 1279038238836817932) (lf 123158187999296) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 128106595147973) (lf 1130534361105285182) (lf 128106595147973) (lf 128106595147973)) (lf 9445854497302812360920) (lf 1144000075715018776)) (node (node (lf 94569074278532) (lf 139653278580820) (lf 94569074278532) (lf 94569074278532)) (node (lf 119860928987282) (lf 6493929535256949604372) (lf 119860928987282) (lf 119860928987282)) (lf 3326223) (lf 1867800)) (node (node (lf 12819308723) (lf 1130494775867523092) (lf 12819308723) (lf 12819308723)) (node (lf 141302345490649) (lf 7010528444612839030810) (lf 141302345490649) (lf 141302345490649)) (lf 3162443) (lf 1144039660147687452)))) (node (node (node (node (lf 1597603) (lf 1035937877001551944) (lf 1597603) (lf 1597603)) (node (lf 1414164371814629402) (lf 1103496267982045206) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1035953273856082082) (lf 7674737335355692335136) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3277151)) (node (node (lf 29139004497941) (lf 900822185693216826) (lf 29139004497941) (lf 29139004497941)) (node (lf 13624729795) (lf 1130500274902138922) (lf 13624729795) (lf 13624729795)) (node (lf 974899) (lf 1044946176573243466) (lf 974899) (lf 974899)) (lf 864793387331960843)) (node (node (lf 8117414157133615939724) (lf 1144024264971305032) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 14631403723) (lf 1103509466014089296) (lf 14631403723) (lf 14631403723)) (lf 1720444884563640414) (lf 1144016568389681176)) (node (node (lf 1342104577679573002) (lf 1117018066544164954) (lf 1342104577679573002) (lf 1342104577679573002)) (node (lf 1558295504352788506) (lf 6494001592850987663380) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3522845) (lf 10469408796))) (node (node (node (lf 13221798021) (lf 15033794656) (lf 13221798021) (lf 13221798021)) (node (lf 864795044787617948) (lf 138003206062106) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 108203214782563847118798886) (lf 1071957877390688292) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3252619)) (node (node (lf 18143619768341) (lf 1026940574290886714) (lf 18143619768341) (lf 18143619768341)) (node (lf 8412634141899923931268) (lf 1103490772168654896) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1859763) (lf 972886384317087812) (lf 1859763) (lf 1859763)) (lf 136347495596043)) (node (node (lf 35736342732825) (lf 126457528238164) (lf 35736342732825) (lf 35736342732825)) (node (lf 7449747535) (lf 6493920523659648335884) (lf 7449747535) (lf 7449747535)) (lf 1157564758855778496) (lf 119860458373144)) (node (node (lf 846773498580123788) (lf 16644866168) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 15101304989) (lf 7674737328758622568468) (lf 15101304989) (lf 15101304989)) (lf 3391797) (lf 918844285615931420))) (node (node (node (lf 112711552966797) (lf 112163608395828) (lf 112711552966797) (lf 112711552966797)) (node (lf 17114325179) (lf 1103478676735262756) (lf 17114325179) (lf 17114325179)) (node (lf 7047274569) (lf 828759099868315690) (lf 7047274569) (lf 7047274569)) (lf 3539327)) (node (node (lf 119857237680274) (lf 1008918479602712640) (lf 119857237680274) (lf 119857237680274)) (node (lf 15436669122) (lf 138003608961118) (lf 15436669122) (lf 15436669122)) (node (lf 2023655) (lf 1071975471858434118) (lf 2023655) (lf 2023655)) (lf 17046683659)) (node (node (lf 1335331) (lf 139653279219838) (lf 1335331) (lf 1335331)) (node (lf 15034097868) (lf 972862191302819852) (lf 15034097868) (lf 15034097868)) (lf 3326217) (lf 15301525528)) (node (node (lf 12886352044) (lf 1130512367516958732) (lf 12886352044) (lf 12886352044)) (node (lf 17047486687) (lf 1044936278686892054) (lf 17047486687) (lf 17047486687)) (lf 3506497) (lf 125354795253788))) (node (node (node (lf 1543675923) (lf 15301525556) (lf 1543675923) (lf 1543675923)) (node (lf 141300197695665) (lf 1103489671985922086) (lf 141300197695665) (lf 141300197695665)) (node (lf 7449927759) (lf 936853188446388286) (lf 7449927759) (lf 7449927759)) (lf 10469212171)) (node (node (lf 103914654638235) (lf 1144039662563606592) (lf 103914654638235) (lf 103914654638235)) (node (lf 119311039013061) (lf 138003206406212) (lf 119311039013061) (lf 119311039013061)) (lf 9445854496202495295672) (lf 11543412760)) (node (node (lf 1026915284114751620) (lf 1008926169741606998) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 186922681532436) (lf 828747003763834900) (lf 186922681532436) (lf 186922681532436)) (lf 3211543) (lf 16643981336)) (node (node (lf 12819308695) (lf 138001058529300) (lf 12819308695) (lf 12819308695)) (node (lf 123709890961617) (lf 828759098794573850) (lf 123709890961617) (lf 123709890961617)) (lf 3178833) (lf 109962706092084))))) (node (node (node (node (node (lf 286725) (lf 1409076) (lf 286725) (lf 286725)) (node (lf 16577454231) (lf 1130488178931875862) (lf 16577454231) (lf 16577454231)) (node (lf 141302345441441) (lf 7674728324857902694426) (lf 141302345441441) (lf 141302345441441)) (lf 3391829)) (node (node (lf 10134659219) (lf 14630469684) (lf 10134659219) (lf 10134659219)) (node (lf 9445602264933595480224) (lf 1130514568285077542) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 909393) (lf 936856486981271620) (lf 909393) (lf 909393)) (lf 11543412747)) (node (node (lf 121506572230797) (lf 1035940077903855688) (lf 121506572230797) (lf 121506572230797)) (node (lf 1044953874296258756) (lf 1103496271203270726) (lf 1044953874296258756) (lf 1044953874296258756)) (lf 2056413) (lf 1409048)) (node (node (lf 1892519) (lf 15033172054) (lf 1892519) (lf 1892519)) (node (lf 136354476007624) (lf 6125039689778361270292) (lf 136354476007624) (lf 136354476007624)) (lf 3522841) (lf 900814493943660572))) (node (node (node (lf 303109) (lf 119858310889556) (lf 303109) (lf 303109)) (node (lf 9224227824150620029098) (lf 1130531059885998102) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1099005867797004484) (lf 828753601907441700) (lf 1099005867797004484) (lf 1099005867797004484)) (lf 3490145)) (node (node (lf 85771907383428) (lf 125358017298490) (lf 85771907383428) (lf 85771907383428)) (node (lf 1613893) (lf 1130514568553513002) (lf 1613893) (lf 1613893)) (node (lf 2023669) (lf 122060287705182) (lf 2023669) (lf 2023669)) (lf 12482723851)) (node (node (lf 4228128799) (lf 8486511190180933402696) (lf 4228128799) (lf 4228128799)) (node (lf 121509793849485) (lf 138004682965102) (lf 121509793849485) (lf 121509793849485)) (lf 141304358756543) (lf 125357210992664)) (node (node (lf 102815948431523) (lf 139652607492186) (lf 102815948431523) (lf 102815948431523)) (node (lf 122610245066907) (lf 8560081965106489327636) (lf 122610245066907) (lf 122610245066907)) (lf 3326241) (lf 1026922980091314204))) (node (node (node (lf 1188989885655154692) (lf 15436447846) (lf 1188989885655154692) (lf 1188989885655154692)) (node (lf 1432179870104240158) (lf 1130494776672829472) (lf 1432179870104240158) (lf 1432179870104240158)) (node (lf 135805324288199) (lf 8560081975002093977638) (lf 135805324288199) (lf 135805324288199)) (lf 3473785)) (node (node (lf 1269787) (lf 15302344762) (lf 1269787) (lf 1269787)) (node (lf 56630687899719) (lf 1130517867491098672) (lf 56630687899719) (lf 56630687899719)) (node (lf 8523817079) (lf 8191291225207982391364) (lf 8523817079) (lf 8523817079)) (lf 139646433148939)) (node (node (lf 53330676293649) (lf 1671254) (lf 53330676293649) (lf 53330676293649)) (node (lf 7449731143) (lf 7453151215494289850380) (lf 7449731143) (lf 7449731143)) (lf 3252619) (lf 139651667968024)) (node (node (lf 1564849) (lf 1103463281961631756) (lf 1564849) (lf 1564849)) (node (lf 69825498701911) (lf 1044953870738718740) (lf 69825498701911) (lf 69825498701911)) (lf 3391803) (lf 109961632350236))) (node (node (node (lf 1216014782356914186) (lf 1144024264971190324) (lf 1216014782356914186) (lf 1216014782356914186)) (node (lf 175926223028256) (lf 1103496268921569316) (lf 175926223028256) (lf 175926223028256)) (node (lf 8121032777) (lf 936849889374634032) (lf 8121032777) (lf 8121032777)) (lf 5637341195)) (node (node (lf 18143888236557) (lf 981890277923536960) (lf 18143888236557) (lf 18143888236557)) (node (lf 5436416071) (lf 1130511271360757822) (lf 5436416071) (lf 5436416071)) (node (lf 25233924200) (lf 8560289163674697580624) (lf 25233924200) (lf 25233924200)) (lf 85767544340504)) (node (node (lf 15235063971) (lf 125358956036180) (lf 15235063971) (lf 15235063971)) (node (lf 5704933443) (lf 972865489837752332) (lf 5704933443) (lf 5704933443)) (lf 3293453) (lf 14630469656)) (node (node (lf 1466515) (lf 1103464382010146836) (lf 1466515) (lf 1466515)) (node (lf 193520556818464) (lf 6272613645666841002010) (lf 193520556818464) (lf 193520556818464)) (lf 3227973) (lf 119857237147676)))) (node (node (node (node (lf 548899) (lf 12483657786) (lf 548899) (lf 548899)) (node (lf 1107986675349635222) (lf 1103473178237517846) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 9445746396616225063072) (lf 6125057710773940551712) (lf 9445746396616225063072) (lf 9445746396616225063072)) (lf 3359063)) (node (node (lf 10403111059) (lf 1867828) (lf 10403111059) (lf 10403111059)) (node (lf 4765294659) (lf 138003206160422) (lf 4765294659) (lf 4765294659)) (node (lf 7449747505) (lf 909835988728627270) (lf 7449747505) (lf 7449747505)) (lf 139649520484363)) (node (node (lf 103914654638221) (lf 1035937872303784008) (lf 103914654638221) (lf 103914654638221)) (node (lf 12175256455500754599946) (lf 1130525565549002822) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 2105533) (lf 119852807651352)) (node (node (lf 860199) (lf 16643981398) (lf 860199) (lf 860199)) (node (lf 136354476007624) (lf 7305631310497920057364) (lf 136354476007624) (lf 136354476007624)) (lf 3277083) (lf 1035922482765021212))) (node (node (node (lf 4630618117) (lf 15302230102) (lf 4630618117) (lf 4630618117)) (node (lf 9224227823600260169882) (lf 1130494776270176282) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1892455) (lf 828759099465662500) (lf 1892455) (lf 1892455)) (lf 3457383)) (node (node (lf 85771907383428) (lf 125356808503354) (lf 85771907383428) (lf 85771907383428)) (node (lf 125907840311491) (lf 1130534359763107882) (lf 125907840311491) (lf 125907840311491)) (node (lf 2056439) (lf 1071978769453793374) (lf 2056439) (lf 2056439)) (lf 12885426187)) (node (node (lf 6375596059) (lf 1117018065336205384) (lf 6375596059) (lf 6375596059)) (node (lf 990906280989769924) (lf 1130534363923857512) (lf 990906280989769924) (lf 990906280989769924)) (lf 9445881521099733975230) (lf 112163608395800)) (node (node (lf 97318390292621) (lf 1144039664711090272) (lf 97318390292621) (lf 97318390292621)) (node (lf 9224371956933029609626) (lf 909828289731313684) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3309863) (lf 7379562406379015110684))) (node (node (node (lf 614411) (lf 102260219002932) (lf 614411) (lf 614411)) (node (lf 12953575611) (lf 1130507970812559392) (lf 12953575611) (lf 12953575611)) (node (lf 9076870068535266394278) (lf 909828290939273254) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3219847)) (node (node (lf 85232590957989897477251082) (lf 139650460008506) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 12027736546106405347394) (lf 1130531061630828592) (lf 12027736546106405347394) (lf 12027736546106405347394)) (node (lf 8523800663) (lf 1071975471724216388) (lf 8523800663) (lf 8523800663)) (lf 1144034160575987723)) (node (node (lf 87046201075363972919787536) (lf 14631403610) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 6510223433) (lf 8559955859918876213260) (lf 6510223433) (lf 6510223433)) (lf 3482023) (lf 15301509144)) (node (node (lf 1958059) (lf 1103473177566429196) (lf 1958059) (lf 1958059)) (node (lf 69825364418639) (lf 6493974572352735019030) (lf 69825364418639) (lf 69825364418639)) (lf 3162431) (lf 981870486714220572))) (node (node (node (lf 5435957261) (lf 136353133035572) (lf 5435957261) (lf 5435957261)) (node (lf 106115691389089) (lf 1130534359360454692) (lf 106115691389089) (lf 106115691389089)) (node (lf 136904835899593) (lf 1071957878195994672) (lf 136904835899593) (lf 136904835899593)) (lf 94568469200907)) (node (node (lf 10477894764999764770828) (lf 119859653066816) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 7047094345) (lf 1130517868430622782) (lf 7047094345) (lf 7047094345)) (lf 141303956185273) (lf 125354794778648)) (node (node (lf 3557072931) (lf 15033172052) (lf 3557072931) (lf 3557072931)) (node (lf 6107586579) (lf 936849886958714892) (lf 6107586579) (lf 6107586579)) (lf 3244303) (lf 15033171992)) (node (node (lf 169328347856916) (lf 1130491477332590612) (lf 169328347856916) (lf 169328347856916)) (node (lf 123710025212113) (lf 972865490777276442) (lf 123710025212113) (lf 123710025212113)) (lf 3260743) (lf 123155772080156)))) (node (node (node (node (lf 1597573) (lf 1035933478955040832) (lf 1597573) (lf 1597573)) (node (lf 16644571321) (lf 1130500273559961622) (lf 16644571321) (lf 16644571321)) (node (lf 15369789635) (lf 936849888300892192) (lf 15369789635) (lf 15369789635)) (lf 3391835)) (node (node (lf 14161240211) (lf 17046683700) (lf 14161240211) (lf 14161240211)) (node (lf 13624713411) (lf 1103512761730449446) (lf 13624713411) (lf 13624713411)) (node (lf 7047094321) (lf 1044943977549987910) (lf 7047094321) (lf 7047094321)) (lf 425995)) (node (node (lf 6936696433977169445004) (lf 981894675970048072) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 120410282221763) (lf 1130525565817438282) (lf 120410282221763) (lf 120410282221763)) (lf 1153058959936684220) (lf 139646432870424)) (node (node (lf 860209) (lf 9150593986731289870426) (lf 860209) (lf 860209)) (node (lf 1558297154224275530) (lf 8781370836397368541204) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3391773) (lf 981870486713958428))) (node (node (node (lf 13221601413) (lf 14631141466) (lf 13221601413) (lf 13221601413)) (node (lf 12953559213) (lf 1130507970409906202) (lf 12953559213) (lf 12953559213)) (node (lf 61029808365639) (lf 936849888569327652) (lf 61029808365639) (lf 61029808365639)) (lf 3359091)) (node (node (lf 10256777031044749778962) (lf 981886979388653626) (lf 10256777031044749778962) (lf 10256777031044749778962)) (node (lf 125907840311429) (lf 1130507971886301232) (lf 125907840311429) (lf 125907840311429)) (node (lf 2056419) (lf 999917877283504190) (lf 2056419) (lf 2056419)) (lf 5772050443)) (node (node (lf 1318945) (lf 139651399532616) (lf 1318945) (lf 1318945)) (node (lf 5436465227) (lf 6051198665889813790732) (lf 5436465227) (lf 5436465227)) (lf 17249018081) (lf 1144024264971190296)) (node (node (lf 103915460010125) (lf 15436906598) (lf 103915460010125) (lf 103915460010125)) (node (lf 14832853197) (lf 1044936278552674324) (lf 14832853197) (lf 14832853197)) (lf 3260715) (lf 1026926278626246684))) (node (node (node (lf 1206973497100812292) (lf 900825483422728244) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 17114341567) (lf 1130534359092019232) (lf 17114341567) (lf 17114341567)) (node (lf 9076870067985174806694) (lf 1044936279760633894) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3408255)) (node (node (lf 120409073885339) (lf 8486403099391829803072) (lf 120409073885339) (lf 120409073885339)) (node (lf 126457260597442) (lf 134704134553680) (lf 126457260597442) (lf 126457260597442)) (node (lf 2040055) (lf 8560226107782356140102) (lf 2040055) (lf 2040055)) (lf 1867787)) (node (node (lf 123158188531868) (lf 126459139686502) (lf 123158188531868) (lf 123158188531868)) (node (lf 123159329734856) (lf 828747003226963980) (lf 123159329734856) (lf 123159329734856)) (lf 3211529) (lf 139646433132568)) (node (node (lf 1450033) (lf 1130500272888872972) (lf 1450033) (lf 1450033)) (node (lf 15034212570) (lf 828753600967917590) (lf 15034212570) (lf 15034212570)) (lf 3375425) (lf 1144000075715477532))) (node (node (node (lf 3288604689) (lf 688180) (lf 3288604689) (lf 3288604689)) (node (lf 106115557171361) (lf 134702523793446) (lf 106115557171361) (lf 106115557171361)) (node (lf 136355080077512) (lf 999917876343980080) (lf 136355080077512) (lf 136355080077512)) (lf 112160655245323)) (node (node (lf 1279039888305586188) (lf 9371954901322555981888) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 119311039013063) (lf 1103490773510832196) (lf 119311039013063) (lf 119311039013063)) (lf 9445854497302812360888) (lf 11543150616)) (node (node (lf 125355869642914) (lf 15435874388) (lf 125355869642914) (lf 125355869642914)) (node (lf 186922681647172) (lf 828744804740546580) (lf 186922681647172) (lf 186922681647172)) (lf 3195157) (lf 139653278580760)) (node (node (lf 12416606375) (lf 1130496974890811412) (lf 12416606375) (lf 12416606375)) (node (lf 123710025179297) (lf 7453250302382673575962) (lf 123710025179297) (lf 123710025179297)) (lf 3195211) (lf 126454307012636)))) (node (node (node (node (lf 106663500726404) (lf 13423181896) (lf 106663500726404) (lf 106663500726404)) (node (lf 1414164371814563866) (lf 134704671146006) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 128108474425541) (lf 8560181050895361425440) (lf 128108474425541) (lf 128108474425541)) (lf 3318163)) (node (node (lf 46731190542357) (lf 8043681238323460374586) (lf 46731190542357) (lf 46731190542357)) (node (lf 14161600707) (lf 138001058709546) (lf 14161600707) (lf 14161600707)) (node (lf 811091) (lf 118761215950928) (lf 811091) (lf 811091)) (lf 112162668757003)) (node (node (lf 8117414155484147122316) (lf 8265123239698251857992) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 14631395522) (lf 1103512764549021776) (lf 14631395522) (lf 14631395522)) (lf 1720444884563640382) (lf 105558753935384)) (node (node (lf 163830118498314) (lf 1144039664308437082) (lf 163830118498314) (lf 163830118498314)) (node (lf 12765570287405265141786) (lf 828753600833699860) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3178785) (lf 1144000075715215388))) (node (node (node (lf 204805) (lf 1144037462198173792) (lf 204805) (lf 204805)) (node (lf 1564735) (lf 1130525562596212762) (lf 1564735) (lf 1564735)) (node (lf 128108608643271) (lf 8781695104366632828964) (lf 128108608643271) (lf 128108608643271)) (lf 3375481)) (node (node (lf 1677910037) (lf 119859250413626) (lf 1677910037) (lf 1677910037)) (node (lf 1026930679425286276) (lf 1130512369932877872) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1728691) (lf 8560181070686570725444) (lf 1728691) (lf 1728691)) (lf 139646433132555)) (node (node (lf 53328528777241) (lf 1671252) (lf 53328528777241) (lf 53328528777241)) (node (lf 5302214727) (lf 828743704692031500) (lf 5302214727) (lf 5302214727)) (lf 3162371) (lf 123158993305624)) (node (node (lf 846771849111306380) (lf 17047519358) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 14832738461) (lf 8560181044298291658772) (lf 14832738461) (lf 14832738461)) (lf 3424565) (lf 900805693018800156))) (node (node (node (lf 94568470126724) (lf 109956800512052) (lf 94568470126724) (lf 94568470126724)) (node (lf 2089151) (lf 1130500274499485732) (lf 2089151) (lf 2089151)) (node (lf 860263) (lf 1044953872215113770) (lf 860263) (lf 860263)) (lf 85763786211339)) (node (node (lf 119859250954395) (lf 125358017347648) (lf 119859250954395) (lf 119859250954395)) (node (lf 1646665) (lf 134705745166440) (lf 1646665) (lf 1646665)) (node (lf 2039929) (lf 8560289158177139441734) (lf 2039929) (lf 2039929)) (lf 94568469200920)) (node (node (lf 2886000675) (lf 16644669560) (lf 2886000675) (lf 2886000675)) (node (lf 15034097864) (lf 6272613637970259607564) (lf 15034097864) (lf 15034097864)) (lf 3178765) (lf 704536)) (node (node (lf 1466419) (lf 134704671064076) (lf 1466419) (lf 1466419)) (node (lf 17047478490) (lf 972886381230080022) (lf 17047478490) (lf 17047478490)) (lf 3522881) (lf 10469687324))) (node (node (node (lf 1812111379) (lf 704564) (lf 1812111379) (lf 1812111379)) (node (lf 141300197630113) (lf 1130511269750145062) (lf 141300197630113) (lf 141300197630113)) (node (lf 8523735119) (lf 118760007991358) (lf 8523735119) (lf 8523735119)) (lf 1144000075715018763)) (node (node (lf 121506840682651) (lf 126456722931776) (lf 121506840682651) (lf 121506840682651)) (node (lf 128107668906181) (lf 1103509465208782916) (lf 128107668906181) (lf 128107668906181)) (lf 2089211) (lf 11543429144)) (node (node (lf 125355869642884) (lf 125358956036182) (lf 125355869642884) (lf 125355869642884)) (node (lf 52232641372183) (lf 7231817312605183361044) (lf 52232641372183) (lf 52232641372183)) (lf 3227927) (lf 17046683672)) (node (node (lf 12416508055) (lf 1130507970007253012) (lf 12416508055) (lf 12416508055)) (node (lf 123709890961569) (lf 882806692369694746) (lf 123709890961569) (lf 123709890961569)) (lf 3211601) (lf 11543412788))))) (node (node (node (node (node (lf 548869) (lf 900822191598796858) (lf 548869) (lf 548869)) (node (lf 855785096216887446) (lf 1103469879702585366) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 141302345375905) (lf 8560172040397571784730) (lf 141302345375905) (lf 141302345375905)) (lf 3424597)) (node (node (lf 10403094675) (lf 1117012562409111604) (lf 10403094675) (lf 10403094675)) (node (lf 9445602264933327044768) (lf 1103496269055787046) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 909361) (lf 118760410644548) (lf 909361) (lf 909361)) (lf 11543429131)) (node (node (lf 88521223348365) (lf 13691846728) (lf 88521223348365) (lf 88521223348365)) (node (lf 1044953874766045382) (lf 1130517868967493702) (lf 1044953874766045382) (lf 1044953874766045382)) (lf 2056381) (lf 139649520484376)) (node (node (lf 3288653861) (lf 1867862) (lf 3288653861) (lf 3288653861)) (node (lf 15034163400) (lf 6493974571253223391252) (lf 15034163400) (lf 15034163400)) (lf 3162395) (lf 94568469659676))) (node (node (node (lf 565253) (lf 15302230100) (lf 565253) (lf 565253)) (node (lf 9224227824150620029082) (lf 1130534358420930582) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1099005867797004452) (lf 972868789983297572) (lf 1099005867797004452) (lf 1099005867797004452)) (lf 3514795)) (node (node (lf 85771907383428) (lf 13691732026) (lf 85771907383428) (lf 85771907383428)) (node (lf 1459205866317692932) (lf 1130517867088445482) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 2056437) (lf 127557845844072) (lf 2056437) (lf 2056437)) (lf 1144016568389681163)) (node (node (lf 6375612447) (lf 123158724870216) (lf 6375612447) (lf 6375612447)) (node (lf 114912724033677) (lf 1103509466953613406) (lf 114912724033677) (lf 114912724033677)) (lf 140203773386943) (lf 1035933474257109016)) (node (node (lf 12550758563) (lf 9372063002007264231514) (lf 12550758563) (lf 12550758563)) (node (lf 122610245001371) (lf 855785094202769428) (lf 122610245001371) (lf 122610245001371)) (lf 3211559) (lf 8486340029205837201436))) (node (node (node (lf 106507) (lf 16644407416) (lf 106507) (lf 106507)) (node (lf 11732696719620923932702) (lf 1130496975696117792) (lf 11732696719620923932702) (lf 11732696719620923932702)) (node (lf 128108608413863) (lf 855785095410728998) (lf 128108608413863) (lf 128108608413863)) (lf 3506553)) (node (node (lf 50031738724379) (lf 126456320278586) (lf 50031738724379) (lf 50031738724379)) (node (lf 56630687883331) (lf 134704671359024) (lf 56630687883331) (lf 56630687883331)) (node (lf 8121147495) (lf 8560226106682844512324) (lf 8121147495) (lf 8121147495)) (lf 1008926169741606923)) (node (node (lf 87045020344130017658339344) (lf 1008926176989413466) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 7449862223) (lf 7674512144379207122956) (lf 7449862223) (lf 7449862223)) (lf 3318163) (lf 5772050456)) (node (node (lf 1958065) (lf 1130484879725854732) (lf 1958065) (lf 1958065)) (node (lf 69825364451415) (lf 1071975468502990868) (lf 69825364451415) (lf 69825364451415)) (lf 3440955) (lf 9371846795140289593372))) (node (node (node (lf 139277) (lf 15302492212) (lf 139277) (lf 139277)) (node (lf 1441187619047604256) (lf 134704671260708) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 136904835916005) (lf 118759605272624) (lf 136904835916005) (lf 136904835916005)) (lf 119852807421963)) (node (node (lf 15944730714125) (lf 12885606464) (lf 15944730714125) (lf 15944730714125)) (node (lf 7047028807) (lf 1130512370872401982) (lf 7047028807) (lf 7047028807)) (node (lf 141303956300009) (lf 1071984269159415912) (lf 141303956300009) (lf 141303956300009)) (lf 85767678558232)) (node (node (lf 15235113123) (lf 1035947767908483156) (lf 15235113123) (lf 15235113123)) (node (lf 6107619411) (lf 828753600296828940) (lf 6107619411) (lf 6107619411)) (lf 3326221) (lf 1144034160575987736)) (node (node (lf 12550824099) (lf 1130485979774369812) (lf 12550824099) (lf 12550824099)) (node (lf 1585320401457250336) (lf 828750302701420570) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3162439) (lf 9150566931048665137180)))) (node (node (node (node (lf 9518817198302440800260) (lf 105564659695680) (lf 9518817198302440800260) (lf 9518817198302440800260)) (node (lf 1107989974287171734) (lf 1130494776001740822) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 1859683) (lf 8560027928508030550048) (lf 1859683) (lf 1859683)) (lf 3424599)) (node (node (lf 12013723795) (lf 139653278580788) (lf 12013723795) (lf 12013723795)) (node (lf 5033730115) (lf 1130525563401519142) (lf 5033730115) (lf 5033730115)) (node (lf 860241) (lf 936857586492899398) (lf 860241) (lf 860241)) (lf 105557411659787)) (node (node (lf 121506840682637) (lf 13422461000) (lf 121506840682637) (lf 121506840682637)) (node (lf 1486230763019452426) (lf 1103509465343000646) (lf 1486230763019452426) (lf 1486230763019452426)) (lf 2007261) (lf 15301247000)) (node (node (lf 401445) (lf 17046683734) (lf 401445) (lf 401445)) (node (lf 136354476007624) (lf 7674566191972782178324) (lf 136354476007624) (lf 136354476007624)) (lf 3293467) (lf 11544002588))) (node (node (node (lf 4630683653) (lf 1409110) (lf 4630683653) (lf 4630683653)) (node (lf 12953559227) (lf 1130496975293464602) (lf 12953559227) (lf 12953559227)) (node (lf 61029942616135) (lf 972874287541518372) (lf 61029942616135) (lf 61029942616135)) (lf 3285391)) (node (node (lf 10470203524) (lf 1035930175722389562) (lf 10470203524) (lf 10470203524)) (node (lf 125907840344261) (lf 134702523875376) (lf 125907840344261) (lf 125907840344261)) (node (lf 2023651) (lf 1071984267011932264) (lf 2023651) (lf 2023651)) (lf 1144019866924613643)) (node (node (lf 4228112407) (lf 126457259802696) (lf 4228112407) (lf 4228112407)) (node (lf 990906280989769868) (lf 5534689831825006821388) (lf 990906280989769868) (lf 990906280989769868)) (lf 17249067257) (lf 109956800512024)) (node (node (lf 95119232770189) (lf 126458870415456) (lf 95119232770189) (lf 95119232770189)) (node (lf 9224362949183415074970) (lf 936849887495585812) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3457321) (lf 864776895999770652))) (node (node (node (lf 1155085) (lf 102260353220660) (lf 1155085) (lf 1155085)) (node (lf 140200686117051) (lf 134704671227936) (lf 140200686117051) (lf 140200686117051)) (node (lf 8781695141208057757862) (lf 936849888703545382) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3416479)) (node (node (lf 85232590957989897410068490) (lf 900825484228100160) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12027736550504854519879) (lf 1103512762401538096) (lf 12027736550504854519879) (lf 12027736550504854519879)) (node (lf 7986798679) (lf 8560289157077627813956) (lf 7986798679) (lf 7986798679)) (lf 15033171979)) (node (node (lf 123708011454621) (lf 1117012568046501978) (lf 123708011454621) (lf 123708011454621)) (node (lf 5436416017) (lf 8781316788803793485836) (lf 5436416017) (lf 5436416017)) (lf 3514795) (lf 126450682986520)) (node (node (lf 1564839) (lf 1130494775330652172) (lf 1564839) (lf 1564839)) (node (lf 105785658228184424664121374) (lf 828750302432985110) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3277119) (lf 125354795237404))) (node (node (node (lf 270353) (lf 119852807913524) (lf 270353) (lf 270353)) (node (lf 106115691323553) (lf 1130496976098770982) (lf 106115691323553) (lf 106115691323553)) (node (lf 136355080093924) (lf 972885283463266352) (lf 136355080093924) (lf 136355080093924)) (lf 85765396856843)) (node (node (lf 1279039888305635348) (lf 9150566950839874437184) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 114912455614661) (lf 1130525565012131902) (lf 114912455614661) (lf 114912455614661)) (lf 141303956054201) (lf 1035913683047514136)) (node (node (lf 125905692565667) (lf 126459138850900) (lf 125905692565667) (lf 125905692565667)) (node (lf 14698569923) (lf 8560181039900245147660) (lf 14698569923) (lf 14698569923)) (lf 3260687) (lf 1144037459110920216)) (node (node (lf 1387137825643986964) (lf 1130493676355878932) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 123710025212065) (lf 828753601236353050) (lf 123710025212065) (lf 123710025212065)) (lf 3293511) (lf 9371954881531346681884)))) (node (node (node (node (lf 1335443) (lf 12886310976) (lf 1335443) (lf 1335443)) (node (lf 1531963) (lf 134702523662358) (lf 1531963) (lf 1531963)) (node (lf 15369789603) (lf 1044936279357980704) (lf 15369789603) (lf 15369789603)) (lf 3440987)) (node (node (lf 7748434236364146507923) (lf 864793388674187322) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 14161584323) (lf 1130534359494672422) (lf 14161584323) (lf 14161584323)) (node (lf 1657385142991847472) (lf 1071965575314260038) (lf 1657385142991847472) (lf 1657385142991847472)) (lf 136347495333899)) (node (node (lf 8117288054694580748428) (lf 1008916274136924232) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 119860459299010) (lf 1130534361910591562) (lf 119860459299010) (lf 119860459299010)) (lf 2089087) (lf 1035930175722176536)) (node (node (lf 1333122667527847972) (lf 1035953273251348570) (lf 1333122667527847972) (lf 1333122667527847972)) (node (lf 1558297154224275482) (lf 828752501322055700) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3440925) (lf 125354794975260))) (node (node (node (lf 11074183301) (lf 1117012565899018330) (lf 11074183301) (lf 11074183301)) (node (lf 12953559197) (lf 1130512368456482842) (lf 12953559197) (lf 12953559197)) (node (lf 61029808136231) (lf 118759605174308) (lf 61029808136231) (lf 61029808136231)) (lf 3424627)) (node (node (lf 1252047977422446610) (lf 12482953274) (lf 1252047977422446610) (lf 1252047977422446610)) (node (lf 1026932878649893058) (lf 1103489672657010736) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 2056371) (lf 1044953873557291070) (lf 2056371) (lf 2056371)) (lf 119852807913483)) (node (node (lf 53328528793625) (lf 9372062992111659581512) (lf 53328528793625) (lf 53328528793625)) (node (lf 5436465223) (lf 6124985642184786214924) (lf 5436465223) (lf 5436465223)) (lf 17249018049) (lf 13690896408)) (node (node (lf 846773498580123812) (lf 1117019166726881382) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 14832853149) (lf 1071957876316946452) (lf 14832853149) (lf 14832853149)) (lf 3309867) (lf 105563585773596))) (node (node (node (lf 1206980094371930122) (lf 981890277923356724) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 1564859) (lf 1103473179177041956) (lf 1564859) (lf 1564859)) (node (lf 1908841) (lf 1071957877524906022) (lf 1908841) (lf 1908841)) (lf 3441023)) (node (node (lf 120409073868947) (lf 109964048269376) (lf 120409073868947) (lf 120409073868947)) (node (lf 126457260597442) (lf 138002669437008) (lf 126457260597442) (lf 126457260597442)) (node (lf 17114783975) (lf 999917877820375110) (lf 17114783975) (lf 17114783975)) (lf 15435874315)) (node (node (lf 15033958561) (lf 1867980) (lf 15033958561) (lf 15033958561)) (node (lf 123159329734856) (lf 7231817308207136849932) (lf 123159329734856) (lf 123159329734856)) (lf 3227913) (lf 119852807929880)) (node (node (lf 532529) (lf 134702523580428) (lf 532529) (lf 532529)) (node (lf 139653010940122) (lf 936849887629803542) (lf 139653010940122) (lf 139653010940122)) (lf 3408193) (lf 981870486714236956))) (node (node (node (lf 5436088337) (lf 139646433132596) (lf 5436088337) (lf 5436088337)) (node (lf 106115557105825) (lf 138001058676774) (lf 106115557105825) (lf 106115557105825)) (node (lf 1957999) (lf 1044953872617766960) (lf 1957999) (lf 1957999)) (lf 85767544340491)) (node (node (lf 88521223397525) (lf 1035953271506518080) (lf 88521223397525) (lf 88521223397525)) (node (lf 128107132035271) (lf 1103496271069052996) (lf 128107132035271) (lf 128107132035271)) (lf 9445854497302812229816) (lf 105564659515416)) (node (node (lf 1026915284114751620) (lf 16643981396) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 186922681647124) (lf 972859992816402452) (lf 186922681647124) (lf 186922681647124)) (lf 3227925) (lf 15435874328)) (node (node (lf 12416606359) (lf 1130500273425743892) (lf 12416606359) (lf 12416606359)) (node (lf 123710025113761) (lf 7674611231267590848538) (lf 123710025113761) (lf 123710025113761)) (lf 3244363) (lf 136349911810076)))) (node (node (node (node (lf 1089541) (lf 13691617364) (lf 1089541) (lf 1089541)) (node (lf 1414162721943142426) (lf 138003206029334) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 128108474425509) (lf 8560226086891635212320) (lf 128108474425509) (lf 128108474425509)) (lf 3375457)) (node (node (lf 46732801155093) (lf 8486403096093294919738) (lf 46732801155093) (lf 46732801155093)) (node (lf 15235342531) (lf 1130507971483648042) (lf 15235342531) (lf 15235342531)) (node (lf 811059) (lf 999913478834339920) (lf 811059) (lf 811059)) (lf 102260219002891)) (node (node (lf 8117414157133615890572) (lf 8486484168583169130568) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 114912724082885) (lf 1130534362313244752) (lf 114912724082885) (lf 114912724082885)) (lf 1720444884563509310) (lf 105558888153112)) (node (node (lf 163831125205002) (lf 126458467762266) (lf 163831125205002) (lf 163831125205002)) (node (lf 122610379350227) (lf 8560036929110215540756) (lf 122610379350227) (lf 122610379350227)) (lf 3211553) (lf 7379535384781250838556))) (node (node (node (lf 204817) (lf 1867948) (lf 204817) (lf 204817)) (node (lf 69823350956091) (lf 1130531060154433562) (lf 69823350956091) (lf 69823350956091)) (node (lf 128108608643239) (lf 828755801064947750) (lf 128108608643239) (lf 128108608643239)) (lf 3408249)) (node (node (lf 2214797335) (lf 9150566947541339553850) (lf 2214797335) (lf 2214797335)) (node (lf 1026932878448541828) (lf 1103492971191943216) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 9224480056518695862450) (lf 7674755369545411149892) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 119852807929867)) (node (node (lf 53330676293661) (lf 136353133035604) (lf 53330676293661) (lf 53330676293661)) (node (lf 6375989323) (lf 7010429357724455305228) (lf 6375989323) (lf 6375989323)) (lf 3187075) (lf 15302492184)) (node (node (lf 846773498580074636) (lf 136354877866086) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1826911) (lf 972891878654083092) (lf 1826911) (lf 1826911)) (lf 3506485) (lf 8043681221830785957916))) (node (node (node (lf 112160656171140) (lf 981894675969933364) (lf 112160656171140) (lf 112160656171140)) (node (lf 1581121) (lf 134702523777060) (lf 1581121) (lf 1581121)) (node (lf 8121032777) (lf 855785096081817648) (lf 8121032777) (lf 8121032777)) (lf 11542921227)) (node (node (lf 119859250946194) (lf 1035940077366984768) (lf 119859250946194) (lf 119859250946194)) (node (lf 44535120453701) (lf 138004280049768) (lf 44535120453701) (lf 44535120453701)) (node (lf 206716307161192) (lf 8191291228506517274698) (lf 206716307161192) (lf 206716307161192)) (lf 864776894657298456)) (node (node (lf 11208532131) (lf 15301525588) (lf 11208532131) (lf 11208532131)) (node (lf 1728595) (lf 828750301761896460) (lf 1728595) (lf 1728595)) (lf 3195149) (lf 139646433148952)) (node (node (lf 3959857203) (lf 1130525561656688652) (lf 3959857203) (lf 3959857203)) (node (lf 1843297) (lf 8560181045397803286550) (lf 1843297) (lf 1843297)) (lf 3547567) (lf 1144000075715493916))) (node (node (node (lf 3422724115) (lf 139646433148980) (lf 3422724115) (lf 3422724115)) (node (lf 7121298999747529801888) (lf 1103490771497566246) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 17114718439) (lf 999903583229689918) (lf 17114718439) (lf 17114718439)) (lf 11543150603)) (node (node (lf 86322065875085) (lf 136352327729216) (lf 86322065875085) (lf 86322065875085)) (node (lf 128107668971721) (lf 1103512763743715396) (lf 128107668971721) (lf 128107668971721)) (lf 2056411) (lf 119858310889496)) (node (node (lf 1368103) (lf 14630469718) (lf 1368103) (lf 1368103)) (node (lf 12618104422856248672326) (lf 7305604288900155785236) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3277079) (lf 94568469397532)) (node (node (lf 16577405079) (lf 134704671129620) (lf 16577405079) (lf 16577405079)) (node (lf 123709890896033) (lf 891813891624452122) (lf 123709890896033) (lf 123709890896033)) (lf 3244369) (lf 11543429172))))))
set_option maxRecDepth 524288 in
private def p21851 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x141c28185c3146215f4514818b146628b40fc81fd146a0a1450280bf1bc915f62e18a31146615f40ca8a3f09fa140451d84f1145622dc4c6898f10fa354e2708a3d83be354a515c5c31462065451f8a33147613c40c58a2d03fa281427f84fd14560f5c1c68a3d05f20df451b4a2b8b8628c4519857d13d2063c5158195147e13c410a8037029e02ba2e1cdef0b8637bc2be84b7095a13f42808df5140a082c1098279145202fc3be87190ef61c4c0ef81ed0b82177c3248dc09beb15f44f48df1810a02e26f7ca3b038a37bc6f884b7095a0824516818d147e37ce27882149be307f45194def838a070c6e745678c02174c2b34de589fa14046f24ded85260b4a6f3c037015515962db861d0ac937660d98da48afb15f451946418c8217622becde70afa13f42808853112a2164389823f017a376451a4de79466379c2be82151bd602f45028a3b03fa13c4516818d147d37ae27e85010efa1c643948de9847e34f26f3c57d09fa14045198189145a07e40fe8a35140a02f46f2c77d0e3208fc394457d9466084c04c84fd0a0237943be87190cd21c4c3bd857d0c9e18fc6e0c46109c115f60ef85bb0b8a07ac10d821f02da0624121819d145a16cc0fe863b140a15f46e04de5817a03045028a2903fa09e4516818b1461378e6f1871310ea02743cd4de39bc6026c04f87d29bc71d4405086f09443288428c8a268b5f18cc2d74a1f943e02fc5284d5986c635622a7c54f0c11378669783e48f531ea405088b089c3131427045458a8a29ca6efc6551bbb193c30a4ddb89fe22141e3887c9bb307ec5024dd789fe13f43be8765078e1d726eac1d704c5190632186408ae315c40324dd38c22189c32c46058c9e18126e8c1df03d9373e25b84ad0421170e1358a328aa3098c2a885c29b9b13341e2851e9b97077c0f54dc995d20d045794dc78a0206a46e2c0171ab9370e32986511aa915d62ba864d0aa936ce2308cf49b0b04c46c249cb86860cfc6d949c99396370c4e380e31391370e07480e513d1272e4f68a2901ce272a69ec1df1a793706059808300f627a26dfc04b033936f627f8aa51a462a8a6ddc15d086e06026dcc15d033936ae2d085578c76155a2a2c1fb039e36ac0388d5b09fe13f45078545024604c45228a8f19fe36e26d5c04b039629ba2a2c1cf141e356c6da80650ada15142be8dab148a09b40ab8a8d080636e62468a889b5702fc6d580b29b6f02fc0a34db589fe0d041a28db3950a348c5404db180ca363405b4dab80f2020c6d54d3d83d634f410d4daf8ca6170a6d6c40302ad36ae6ae8a2c93b713fc691831b13b60c845834b03950a10dc5814da98c9a157a6d3ca890b5a273a6d2c03300b9368e32685b09b43019402985690c9615722a4c5f100ca15242b94d9f8a8a36762b680649b370194166856d1b3318ec2f545ad89fe16b26cbc4ff09fa0f726cac4ff06820d146c9cac11a462af26c8cd231619362e6c580649b1f18ec2be4d8d8afa18ec2b64d8b8ade346c0594d898092012c5174b2d820e2cb26c3c64b0af1358e0328d630aa536161be80b68b1b18bc2c64d7f831e2ac2422c4791089356e6ad84a7894e29b40c48a96894f35fc25381b315a2356c6b64d83825202ca6b7c0f91add36060c58ad09aff129c6bdc1c51af535f632685889af7141c0e581ba8bcf192c2f3453f866e04b403285690ada14fc2a285fb0bd60d441e082ca9af3032c6bbc5890a8315046bac56b00c935ce2ce81489ae3358c2ce4d6f8a0213fc06e4d6d83162a5a2d5c57f0c5e16aa6b5c5790c96154a2d6c3210635151e2a385ac9ad316b403285470ae105f628084ff1acd05d60ba801302f9359e04680de9ac7192c2b44b2d80620172592c4ff06860cfc318cb131a462c5a253c6310a0612b42538b25165a13d40fc818d152d2c963188b2509e22b8a318cd631ace211a2a6c54d0c61359e22b823d19ea13f44244d6599e6137a6b1c84708c22cb26b0c0151abf006c0b94d5d8a0213fc06f4cf5898a33d26adc1f915c534f669e85c29ab30ddc30484e30a9f153c3234d57827a0f926aac4c50a3d354e0f68d518c7e353e32785ba8a9719042a585d904c535361b083769a97133c162837e9a9313542608537042613da6a3cd19003935160a183e48aa315442ea462387ca0d843118d438c0e0dda6a0c14304c934fe302864f0c4116f62de82650a96176269ec6530b7134ee2cb86078c86181a309c6130ca6164a69cc4fd09a214aa69bc6530c2518de25186170c8618da306c6530c1934d632185bc8837005c00c841a9a6708dc28a4d3187c634be32086430c4534b629784f49a570d841ba4d298022006415c4d2782c605846904d25844e072c690431785360c5a691c29b063908ae280823104553486280822a8b9b192c2e64d1f89fa14cc68ec2350a29346e317857e888b10f422284be9a33058c0b284be9a2f13cc26982da9a2b13c41c74d1381160dca688c3b9065d343e26984f89a1b00640564d0b810a029a684c3b9066513ee1c184fa9a0f130427d4d058982134427b4d0387ee0d72203c4fd0a0223321ffc40707fe1452680c29305a933fe1fb83d899fb0ef411c851499f70ef428a4cf98772145267bc3c9073a0d0428d4cf589c21474679c63d19e3194c3284cef8992138a676c09501b533ae1e08ce986ce0e524a8c34d12a1) (ReplayFast.packedGroup 6 0x29740e381d115922a4e0c58a8e951b0cd41488a6d85ca0b3252eca5d03a2071c1c9812d009213fc5368d23063616b418f831d05162a2427e8481085a296453ec3431b3e29f2544c07100ce275253ec5eb059a0b8c53e818b15712a1654d8a81831629ba536c1d1038e294a52ec1d1038e0e4c27f8a531a460c741458a5d14c32a240c58ac494bb14fc52cca8103162af2529cac114a3062c542453f809201cc172853e9423100c1ae498189fe13f454f8a1115522ab41be8519130129264ef85ad1631278e4f185ad163d27d65778aed13b20e4c4fa4a439552274455383930b5a2a92513ca2714862bca522c5191349290e0418219019d06860d08312947f0b740224a3b94762b9c691831115d128ee27f8501146b086445e45738ae601920cfc219033d18c627f8630946713fc5738aef1a460e4c5744a219b7a0e4c55443d19b1213fc27e850107a22304067808314410f462a0821914222aa428c837d07a128c610c819b819e00240cd4a29817e02d250fc1f915b528662ab85fe8343086400681a0941701942b7862f0b9e0912504c56f0c5e173c12549fd9a462c524fbc56900c927d62d68ae893e72b342208abc9173086445c49ef9a462b9a4f6c21902ba066a4f4cd911629272e14883128b6f10dc2db45b5953a16d453049c985ea0d72426c2930571029601b80a48f432ab42da8a6c8ca3009c0224615804e0bac02245c389fe272a2dbc2e3059916be1a38b248b17291c2da8a42829b01946b8814c896f363c2c540518c2a062c0288ab1096e12b42afc1c5041105f630e85b680a318540c584dd0a0e140c028817d149202fc50a81fb13d905f626e84610c2a01440c4817d0abe298c52181fb0b5d157e2af80c10b5e07ec32889fc8b5f02fc50f8a1904d6170a2afca4d04d608520bec4dd08c2185402881890086141c28285010abe026406085af14a2294c521817d0b6a04645148a471bb208644e4879f05fa0bfc19987a08abf137410a855f09ba1854028825f0b6a08f42838505096e12b4108817d109a19444f481190432376405c89c900f22822426cdf113e9194601b88b68a83150452045b582c216d22afc4dd0c2a01440c489ef148602fc6f88a0a80a306240c5803d007e1944028454184322ab2028ca5d00a22ad4136821480a327cc4fb80bd142a05f4518807d047a140410a825f00a2275433485c51412027404d884c80a304ac03e8049047a039c50485c5039a0144568855f1b2a1502504c12b009228224f9c23d13e5179631d85e4944b05840dd4a0f838229ba30aca770c2a07140e985448c2b18544f9cdf11b9d27b614282148be3174c2f848b7810a02aa30aca7708c22a4c01e803f008613744f98615017a03045468a0f148a05f40fd8a2d14f2012409588b70136085412f827914e6063c52c89ed0cd229bc10c8a09848a03242e8861d0b1d27b651680491526141c28289cf023a282417f89ed1511282627e85010f8e1e7c4f3c4e11aa2372a45bc9f3017a283c0be8a2d151a010c2838505116e273c08e80e713cd27b617c8a81066e36824f3c5050f220bf417f83330f2522de4f980bd141e05f451680c1148a07ec53c812b00922a3401f80430a021944539818f14b2085412f866914de0864425824505fe0be42e88a891502187419b85708cd300cc0d7816102e5194613c82148aeb008c03780e3008a15d4051461580fa01ec516817d141d171654d8219156916ee32082688b6b14040d581a88b5f02f4504457d80ce014402285518aae15822a1c219033511961b383c1072d0db61e089ac8487012c0cd416d8afa05b41218464832f065c2d78644848705f428384b7095a35bc6bd824286d73574043811e82db15f40be816d06d6282c23284ff0a02037407b89ef017a1c121b5c57d06d637140b9436b89fe140400880de848708440e481c3037505b62be84fd02d605b42328d6f0b6621220b6c16d08c9067611f826282db15f40b58d6f0b6613fc280819306da138431e86530ca218fc32786150b8a13140128805106a1a2c406816d03be086c10f8243033a0dac01f870486db063c0b5857d02fa13f42808465026a35bc2a185510b662124406884706da084c40b45b38a0e15fe0df81c10379154627e8501112a224c4298ddb04262164134823f0bae177432785df0b8a196c10d849b0a3d150e25b84ad041607146bf436d847e15421b5c5b30b6218ec32685430ad6019467b836b06da003a2a8c1df1a7a086c0c7855088cb279c512821304be15f40be84ff096e12b427e850101ba35740708079010e22dc3be87190cd21c4c3bd81df146a28ec4f6857f016611940388a33149115fe098812f1aaa086c32a85798c9e1712232c02303be15e42bf864b0c5e154c2da804508ca138431f864f0b7617140f5821f02da067251dc06f0246051c0598d8f0b4128d64f38a250afa22dc38985010e3205f42838503146a2854142818f047a34f251ac57d02fa12dc2568a3384d628ae0e18210944b279c2838503144a0a22504c0c11411289625b84ad0afa05f40e2820a940b082c0e7820c93cf15f445b8de50e52279c131818f1bd61c4a4f3c5010e3213f43be85d70bba193c2ef85c50cb6086c24d8dd70a3d22de0be84ff0a02281406080bf116e279a502c17d09fe140450480bd13da22de04380de8b8702fc6f98a248afb)) (q (ReplayFast.packedGroup 6 0x14161ee830c87b313fc27e8a4487a300e4053430d825604b4577428b866e365c2b640cd838a010427f80cd061a071c6e4828b13dd0c3606684ff09fa0c341ee8aee861b033453c8049025a01942b5864d0b6207046dc8a9e8517270453c81a189fe12d425682c3118d033602084ff09fa03341ee81a0835313fc27e83d9160e0fc458541a189fe071c2d78b29068a0d044fe899e819b365c02084ff09fa14040e383d10256012406681c700ca15bc317861b0ad619342fa85690c96154c02084ff0a02141416181a1146a0b0c14581a90b150a2e0e08aa8835304ac0e380410a320f3c1ef81c1154e06a416e835c835301040248051861a13f427f8923096a12b4145800705b60114226846b00a2269a0d0c12b009201942b5864d0bea16c402081a9034218c2282c04109fe12d42568455133e201c02084ff0a0228d40d442cf8c9a17d2066cd970692010402484ff059e15b40668aef14f22b9c0968d2315d201942b5864d0b1217d4282830c8adb13fc19c833513d10336167804109fe13f428081c7133e03341e8ca8f152e14644608219141d033627f8d23009204ac032856b0c9a17d402084fd0a0203341e885b5043223042f5812b009201042b5864d0b12086406780790172289a1e8c2dd05160b4a066c4ff1a4615ac32685f50b1204ac020804909fa14041e885b50432230406680e10ada17ae18988c88adb22e42b68ae28b6b15ac32685f5008201242f543d18ad619342c485690c96154c09580410092001c0058045019e032c0c4821901c216d42b683d0933f13fc27e8b0d148a2c4a282c4ff1a462ba402080490a0a0a2c005828f01962b940c6818901c22bc453182f3084600ec6ec832f0575232628c8b148bd70c342c5c1c11b7915b613c815087a30d2428284ff0a06102c2c5813d13250b3e02084ff096a12b416181c708aa0b3c53c880713810b3e0e382e5066e010402480c509fe04ac032856b0ada15bc326863b0c5e16242f5861b059e232418e8019038202e41e848c98ada18ec2f5856b0c9a17d425682c3096a115419b80410092267c53688c9066e010425682c3096a11544cf856b0c9a17d4024830d162d267e27f84fd05220b1c58a8b170a322682464c313160522e61a485030a0a102c02084ff0a022ca452a81a907c222e2167c2c305960b3c14582910b522c0c58b48c788aa201e21b899e8f43074c4e0471b80ca363405a40419b2e01022e7c045000e0b2a2dbc4ff09fa2bb467f8a4c8b5313fc18e453f891a2af2283c4ff063a0a5427e83d9063608640cc85070a02071c53085ad07e20d4c0dd880705c62bea203c2e906a1092e0c5818d13e5091e27f831d052a13f41ec831b061608f406285070a0a140c6de8aa1068a0cdc1718aad154e16b467f835313a2046c0e38a47050a039454d82610f5906a655681c9152e06243d0419f867a0734552404194ba06a4020819f048e2bbc12585b6848f101c024812b048d101e03380731491091e59484ff1a462c341a280650ad2192c2ae84071592123458c85ad048d101e27f8d2316522c341a280650ada18ec2d481c316522c346dd8a8e833f06a455481c9080d010652e81a9033e01c456481c515de07045548219038613f428088cd00e62c64594853f08f212d42568501118e010422682f7114114fe5478b29096a12b42808b0d08aa10dc463419f83522c540cf8aef0a7e16de50f8a8e8a7f06a4125c1c50495067e52e81a916520d04024812b00ca15ac32685b10a7e07240cf8aa88a7f29740d48b290682012409580650ad619342d88a8f0a7e27b4554453f8352101e54781c10497062c56442479412277a0d4ca5d0e3606a41258247080e019c03981cf13e9101e0d48a5d0e36092c12389c10b5e04b402480650ad2192c2ae8407039e2ad42468a0913e9101e0e1824a848f04b40248219038629440e182470a32101a123c5af00ca15bc31785cf0ad2192c2fd855d09fe348c5898ad10b6e14fc0eb82468b6f28244f1424b83521c6c52e824b0b6e01c4033807313ea07144ea45b794ba1c6c0d4824b138213fc18e82950516348c2d7812d009201942b6863b0bd616dc0e28a5914fa10dc2a245b794ba27045198a790b6e2b92125c4ff063a0a5414584ad1a4612d422a85af025a012427e85010432092c032806700e6276c4f18519119210dc6d3424b825a13f428089cf0ade18bc2e7856d0c7617ac2d78b131602092c17183c7059515162a28a76939f1464466453f85ca0f0c1a841a9835214fc0e481cf153d14fe0d4853f0396070453c818b156927066ad8af28a7f06a454f81c5150906a638d8a5d0b5e04b402484ff063a0a2c14a81a90392070c5108aa1153614fc0138071148601942b4864b0aba01520d4c71b09fe0c7400d8501138207040d489cf14a301c403989d5951216b456249cf94ba13fc38d831d052a0c6c2d7812d09fa1404529851914a216b4466804900ca15a4325855d018e015c4e7818b13a9294628284fd0a020ccc02d8a5109fa1fe2529cd81152d270652e89c11559294606388cc9413008402a49c18a32297425684ff0e36348c25a845509fa2884537843713811c6e1c98a5314ba0e4c58b851914a22a9410c85af025a0124504806509fa140401f871a9413146410c812d141129461c981c1158207245284a5395d2073c0e28a5294bb) (q (ReplayFast.packedGroup 6 0x12402689d113e70d8c6a1861693df130c28a49ed82860fa24f4c417082a00724f1c37706ea0264152811f066604d41a483e893bf08c428a49db814203ca4eccdaf0b25087e0ef821e93ab0124023813f01e127461b1839a939f00440b949cb876a0eba4e0c29305e20b4a4d3c03500bd268618d831d052a34224cfc03702f126060148069130206646c3855c930303a402948c984c20912463c4c302f123061308a0a91730eec08f4807804e0b8c16687a1819a0112329cc7105c631ba327c08d01b10e961d28cec80ab01b401680548c9b036406e80950751192e01880aa84df09bc0ab4643880a145231dc39107a90a7e14f829d097d09f614c82b884ef09f413b8514872b0d8c1ca463985e60b5231ac3390b5d18ce211847484e709cc28a463180420ba4317c0450aa2014a316c4031a2918ae10c812b0191189e14682ca8b3f014c6d4859e8c4b005c055461d803605e22fcc4230bf1186e0da85148227044c194805e8c2316bc6b9460f9a4e05ca304c29305b5180614682cc8bf30a4c17982bc8beb00cc0da810d00b9128e2c384a28a57361c29545f3884605d22f5c2930579178e2d1826485330a6414b84be8bbf14bc682420f8b120f8a103c2070966083a2eec04d1af1014619e80508a87012c2a1440780e6101a2e9c04d139515d603e85748afb011c2be45d18982345a2e5c5011a49066609181988b8b048c51445c3866e29b22e0c047141116de01b817289f7130427d40c98092032202ac04700a9032e02480ca819f0124067430f809a0c3a029c04700a5015e02380568627013418945b58c8618aa2d8c6430c1d165632785948aef18ec2bb45af8c9627da007c64b001d16b632585f28b47177c2ee459b8bbe172a2ccc5df0b81162e2ef859a8b0b177c2c245898c4e18922c3c6270c2115be31386088ad7189c2cc45698c6618b229ec6530a7915162e986008a8318bc2d1453f8c9a178a251c639094514f631a84a2801f14f4007452d843204ac122452b8106360a08bc121022d14a62608d2c8a0f130468744278986109a282c4fd0a55089e280822689f313f429444f789fa14b2279c4c109e50eae27f83aa875b13fc1d643af89fe0eba1d4c4ff0751109626184248857130c2154429898610a227ac4c109e9129e26084f887b3130427b422d8a0208b2114c501045108962808224876313fc1d843cf85360b4a188c5310a29045e024807d01c6032208ac1170a260452145c3f707a90a1e201815884ff0fd40a9424b87ea0562123c3f507b506a630e85d083430a1c286827e833f174c2fc419b8c96161a0ccc07b017602ca0b6c15f02f101962b78064808301040b640cd8bce154a028c04d0a922a32020c04100a213fc01f876480a303340cc80510336356c0e781a1031636d20cdc1d300a3010427f8501033e28d40cc819b0b5e014427f8dc913822bbc69183450351066e0e88d97048e2a4c0cd42478332066c0c585c2833707440668ab5033e0664123819b067e0c42123c19900a2033419e83431582141c564419f833203340cf85af0342091c1a283411b2e13fc4f44247955a07246b641a19b2a2b420cfc199039a2a7c0cf8dbd067e365c554419f8686067c1238aa8833303340cc81a1118e073c1e741a180a2010402484ff034201942b5864d0bea092c51d805103420124032856b0c9a17d42b4864b0aba01041458aed13962ba42d68a0913b10a2e125805103420124032856b0c9a16c42c480411461092e45c80510332092c0e48aad154e2a741458aa307b2122c55543d985ee0c3622382d88517092c45c8041039213fc27e81fd07ba2602125c1990b161714020824b152e365c1ec8a8e8497062c0cc41a1825604842db830c83330144066804109fe2b140cc824b039e29cc0d08abd031a2b3417b892100861d920d0c1cf14e60684568424b833208f423b87a0833303340cc8ab515a201046cb83d9159106660668ab5025607340cc8a9a80a30a2c028419b89fe364a028c24b00a2073c253848d03350f3e0c58544833716d4066824b00a2073c253853f0092066c032812d0623365c564419b8ad619342fa84ff1a462b04020804906210146028848d04960f3c0e4804900a2201c09580650ad619342d88589018a066a1e7c0510496267a0cdcaad0a82066a028c0cd049616d402084ff156a2af456886311a4607245608d97159204ac02480650ade18bc30d856b0c9a17d42b4864b0aa6092c0208519079e0d34028424b83a6074427f84fd0a0a16d406684fd0bd6092c53c45eb809201942b5864d0b6216242f58219033517ae2da88c1019a13f40e88a730497092c24045b5819a010427f84b5095a0b0c46385eb039e129c22a85b48bd713fc27e8505118e23240e48041019a17aa464c0cd118e010427f84fd07ba23244cfc48d1ad9232616184ad096a115427f84fd156a29cc5688ac90a3210dc4d048c783a622e60e885c589fe13f42828049117201942b5864d0b1216c40cc819b0432162e0c58a788333012406680650ad619342c481990082171406780790106162a45cc8b91183073454048b9819a073454d45eb8c620124032856b0c9a16242d885eb03360864403c48d1381066e0208049033518c627f85010b8a22f22f5ca9b091a2ab22dac48d100e29ca2c5c0b9142903360e180cc8adb01944e582cf0ad5) (ReplayFast.packedGroup 6 0xd8454b49fd8856109c15a89fc9a4308cc1da80d51a420eac25e81cb044d38de26d820c9c6b0e1c27946e1813e1b82719c1c91b4d2a6e54d85ce9c6304d41344e2f89a213e2716cd2b10f934861db82331a412b961508ae49c5708bc0f0824d044d38a60508e049c4f00cc02f4e0589323812712c25909b213da1bccd9506f1188e1e286228bc7178c32d4e239b2e06da4efc50113bd388609f813b0ed1387e22984e29c3b146c24283e29bb7376c3da4e1b827e1bc270cc0190639385e1e2897c9c2b08d40574e138a5e371267bccf7085535ae6b58268941337745044e11803200540554e0f898214d428a45bb8b76138a6acc09f1ab1297e10a8a5e9c1b0264062811c93c70ef431f86470c0a16244f142a385460a54212416782ce05842134e0b88be137a704c2af1559381e04680da9c0b138c6dcc63f1a9e18146dc4a97952e0dda594cb2909c9380e11e851c9c03119c2098e009a87375c1bb4b0788ce350a21dc4cb160d061e0c3843a9c03134c22548fd88f223f26ffc47912e937f6050809f0de5114e229863e9bf7028404f86de9bf32924134461f9a6e187a6fbc01502f137d62528514815f13040574d2f9a5e1392519c3c5047e04fc5194df38142353222ac455089a37be23582d29bd70abc2144de5856a05c42144ba7974e2edc28c8bb294db11e453646eb813e02843754ddf88b211e46b24ddb827a1c926ebca9703e1373e17b8dc988aa11ba6e2c4d109ed370e04380ac9b7b05840bc4db986ee365625081ec9b270f146b2458f80e6163a028c07300a1354625d8d9496eb0d246c94a4180da014a1cec367073918c603686308ba70cf42e94575818215d251cc0210af928de0148d50945f0ef45ba4a2d811a02e22e0c0670b8113ee29a84fa896b012427f804d1472348c51b804b145e072451681cd148212d42568db89b3f14cc6cf4d0f8a5e343a089c031022534e62978d389a4303541d584bd1a41087e024804b043d36e621b84550dad03ce07980a10d7136d64e886b89b4f07841044da18992137a6cfc2530011365e00b801102f136560e6822c97db05740c04b5b8a6213da544cb5b15122fb26c9c2e51975345649a8479125d336668a8cd8925b118c230892c9acb13146b2851a9b23110416a44b7896e033a6c6c03500b936260a98a9d02a1360e1b1837499e7146c67984e284e709cc10a4d8187e218ea6bfc3a701b535ee6a5835c9af305cc2144d7389862a726b8c373097d2d6e07480e316b535be2c483e89adb09a41f48d6b8b12176a6adc4b1097a0842668c13106fa02d265dccbb05d20bac66a4cbb99720bb465e4af599760ba466849f785d62bd22c3c4c906fe161c4fb4d4b87f6352a6a8c0e900d2014a6a5c4010a29350e209842494c3298424b4d2d966e09ee0c58b3a84e709ec1394d278466036a692c59903e12dee1c98b7a9a3b31440c58c669a2f32441728c9c9a2b0b941738ce294c7298c2704d0f89a213ca66cccd105da3362682c4db08a933fe209842699ef11d42398c2d882610a25f5c2cf0b4d114e6a781f0889f114c257844e97c7048c5f14b6385c632125accb5917d6039c5b14b5981d2038c5ac4bcf898a146a5bac05b06652d9611f8d54965318fc6a781ea947b28f4272452989a214a2592c027008a0a9c29f8554963f0d846a54b1985ca0ba46404abd89aa084c55e4b179a9e2c562eb8b1383ae09a2403c28d100d2c3658680bf01822dd2586cb89017a2f3a51dca3b0c3d2c2e107851e960f11e428d420f841e1962581c2631603168c32d4a458472291257dcd4f03d92bce1db851495e32e940c68b9a95df027c2e78aed952e3742574c18b031230b2464c41308a1173e04f8d4c8b1f15642f682e50b9d159609288c88a8707840bec231044d03262f285f680131364282400584320014064800300121592002c58f0b1a05f42b18543000a014a573c23319f502de0948083016d2b9615184be95c70e9c18b4a47806e10a2438c6070bb11e5e1178a468e1f1c3c3cb86ed013e1f3a3cbc09b01421d32387c70f0f2e027443846138c2603c256dc4c709bd2a7629c8d1c8933126424d8a9c95a31364549c25315252ab62098aac959b08e402d81ba95930aac159801c958b31241718c4a9583134c55ec53709e92ae6301860d07012ad604e8d4c955b11a42124aab86a61032554c3bd065d2a9e5c48b7b01ca2cf2551cd4f1ba12a8604f81ed152e2a7e1b18376953b0ddc54dc1ed152f16643054a938a6613da547c3c3072d154601080450aa217022a7c54f06ed2a260738b64950b35ac0594a81806a018253ec50d0a12140c0f384bf02ce348253cc0610472017a31cc2930c7129ce026833f0b5d29be0ca8c5494db132c28e4a639b8618f2530c54d0c891e863d082ca94bb377c1cb4a5987260c4a2b2c0530aca090a52ac09301bd294e01d801c94a3136c25f4a4d868a10bc1664a499a6a1762523c24d03c20892522c3bd00b6047a521c603147733c428d4a35878a28ce6e683e51463162432c4a298c0e195a057c5370a2902a6057801101510b0614d82d4856f0adc00a82c0944f00d41918295057128861e183e4873b0f1c1ce4a1f86c218141ba4a15847e0872507c4b9084e109401d82970571171e2e38d351ba1282e11e8226941318841f149fd882e00721ccc3c3073127de32384e293eb)))) (q (q (ReplayFast.packedGroup 6 0x30a6614818b031230c2614cc29031e31124cfc15f133d2fa62668dd30a3d2f9e1d983bb01b52e0628981ba819303241534b5597022f9c5aa4b8181d22d525b0c12500ee15ca5abcb5701ce038c5b04b5796ae03a45f44b5f96be2d0a5bfcb49170203945c84b5f971a03945bf4b5596be038c5aa4be781ce2f9a4dbc46108ba26da77fc025008902d604180b49dfb34644cf4efb8106032a77cc23702352f065e082e51779051e09180bf028d3bde1c880da9deb137423a42ef85de37b2779c291067a0b325a9c021008905ee025804916a5014e210817a8057039401580529607104c233842685370a6c16d48f594da075c58147b1878a1c7e38f8143027e1b9a38fc71f027a1ec23dccef311ea1cac09e87b89de73bcc3f7813b0edd3bce0a1813f0de505ee01d817a9de3135427a4eef8a6a0e0c2794eed888e18e2775c02300fa038c0378ed781963b5c0224ee9867a0a441654ee780fa04840654ee5811a35fa5b9c0c1017e2dca54bca971ba12a3e11e8a8e9dc72c0465a438189c619242d18b1286d301ec1b483809dc308cc1134dab818e119210dc1df04352e160c48b84828f01bc0a38dab00893b7e1718cc69dbb11e46564ea7897612bc106453d83be14f22a7c54f09bd163e19b858e9d47016c7534aab87722aaa6e2c2f706b123062978dc48f430edc7514651824a23022e2c2e90ca1000e05f858f05ca346c2e2800b00061e826fccdf91ba1371626884f903a6371226bcd291d6911fe26b847f0a090ae60508dd0845300e415c40938a0a073453e82290126036a76dc1c705013a267448cb497b304fc1f24bb1976202f45ec406b83b206fa002c06b00093b6625d84af04153b5e6be8554917308dc0a788b89dab136c2284ed3882e05bc2134ed1823e046c767c0871bcd3b3600e80d11cf107fe0ff84be999b077c6664cc9999232c2666c23f04353326664851919993a8e0698ea286d714541b5811a9cf700ec2124a41805a29020b1c4bb02c639ea4e7c017139d2f4614a801c96ef2f445c880bf16ed3b2e03d80b497a302f40608bd09d9302e410645bd8b7a07aa65ac23f04c931d66108cb504c231d263ecc7d194a14646544ec789623982762c4db1d7e12fa75bc02300892ba675b8ae918493b0e1068ec1812212fa75fc1e31d7d3ade0c78eb69d7f079400e4cf3898a33ca61bcc51031230da635cc6b0316315275ec3bf1ac93aee02d8aa88eaf1d5c3b083c70eb11d9e3b38eb987821d7a75bcae918813ad601c80aa9d6713547554eb18776383a757c089011612fa756c09f0c453aae0f282089d5306540c68c409d4f0ef41984ea5847e29b2751c37107553a860e385049d3f26846884e9d899a374c28d4e9b9602147274cc4d30a6a0e0c74bc46b09e5297626683c706ce297428d4aab8a6a0e0c5554a7d84b629f41124a0b878e282a6e9cdd307013a561b18a0b8c7e18f46ee8cf114160e5a749c0d51c55159e2b383509d2313341b383c714ba147a747c52f07aa3712746c3871a1d3a2e062811880b3016441f4a3b94760f923abc3c3078a1d5a6b7c1431add3a2652481ec8c4b004c3124e8795ca0c72742c09906f53a0e1e083e49d030a7c16d4e7f8232192c08d4e7b884a00ec0b94ab986c22ae273bc46d1a1d39d605d83e482cf0f1421d405982ce38ec0b38d7900b139ae01a811c80b30164731c0d5046607842e54ac9959210926afcd5f0571016673180591075069e0e481f904490166410823303c2172c06280591052212441a85210c2e069c3038425054a360a731c82102ce076c72f84eb09da205c0eb8c669caf005c00d83729537027c54d4d7984b2395a698c09f153d059e0b388209a4317841534a8f877e13da528c14304d1291e69884e28a77004c00d82b88a4b130c2098a508a430d8c54741a7882e105473b4059877a005402c82b51ce1059e72f83bd0466059c06a8d21034e149411384bd097607a41d7852100b20ad4523811c834f059c1ed8d2082cf059c0d382b5055a39dc26c801706e639aa291c1e70449059e29181a7055e0ad41568e2b0f2e03440e48e6309b639dc23981668a4714ec72f41a79cf635e472f83bd046639c473a80590966148c0d382249ceb0ef47388e7500b239ac73b4e7b9af239ea73ec0b9040d39ee72f853b077a39c402c8797034f069c73b4e75846612f473a83729af3006c00a84151af1282623283c11411117e22f88629cf3079c1134e778466079c00e8e7581a2172a0f3c1e703d20072739c157023139c618e833094fb0734282452181aa397c18a852114fa0072737c1cd044939b614a83189cd7130c28081e7082e12fa6cacd95072d39a623384a69ccf0f141078bce9ccb2c0c28e4e63849a07847234e6185a6114272fc4c315cd397668c81729caf13540f082331cad396e0f08259044d39660f082590449395e113822501a207247234e558f2e09347194e53878a355a717c52f1c5d3946101822c88a7114c2724e4f9b9a25fa726c13d01dd385e1e18e169c97062c6274de19bc2138a6aac1e104ae0892505cd55018a282a724c4c10a02078426a84be9c8f02e4108454b8a96137a722cd3109c1390e0f0822c9c6307547184e41813e0dda71fc09f1c3d2b9e2808ae693070f1c4c14e3d813e381238ac09d0e2938ee0f08797049a135410981c9041138e61e2851a952f) (ReplayFast.packedGroup 6 0x384415e429f853e0b4a3ccc017003614ec4fe82bc8e231e64439809d01421c42439c74f013621ca51dc33f14b1282e01b80330239271e018805e938b0a7c16b486f878628ea38bc4a5095a2a722a4ca4d068a152237dc6fb18b2062461e46fb831a064c61546518276026c6fc4635852a0c72316c4c912fd18ae69382248c0318043e6809b10dd180604e809f0f2917361a98d088b572f5c05e8bae8b4f1214249848f18f116760f08a548ae728b4105445988b222422b2c0a115da0dea2a3c367141514b625d84af0411122e5168e4286330ce409985ae858302a4586427b86420184125c0150631092603b863483030fd4785415d82be294a047c3f106b900360478f2f011e07445a78f01011e00340ca8f2d169900360e88b4f011e122c0e48b39039e2cfc0068b33167a18b45a4408f9676070c59b81c1167205740478bed0b4e368c6df408f83862cdc2168181169a071c5a781c5086e2d0c31c8b41049211cc1608d3904962d1c6e2808f0661092e1748d14849327140c0c18d03862cda067c33705be1802006c62b0096033c790806f001a06540c78b3d169a2cd40fe859d02be2cbc0c0827b008a09245a0803b049509ee006801f004e2d04125cbd11dda2d1419e8b42830309842a981810b9a085c2b2424985ba0b8c1868b42830300342a985590b9a150429686fb1e3a2cc2067c0bf1b6d02de1498b54811f0d641dc835c807f049c539400d80321c5c5a1800d166200fc1a1833d04922d2a01fc0b7166e023c5a5871716862d2401f807300e22d1c59d83f1038e07041ea8b4f167210dc5f68beb019d00fe01f8b2f1692023c5a5800d16620604091812f16662cfc1fa824707aa0954069815484932d141d3831c8303060459d80b71e5d060605b8b370e2e2d0c0e381c1169e2ce421b804b1ad22fb205bc08f1696072459c804b03862cec038803f165e073c59f812f0ae6067c0678571035202dc5998261025e0f7428b8248819f0034598871716860e441d385d3168902de0e48b390096070c59d8071007e2cbc0e78b3f025e15cc0cf808f16960034598871716862d241fa8f0b07aa2d141c885d2811f1c5c5a18079007e2cbc6c28d8f011e2cdc09886511e323c9a047c18b16761c5c5a1808f169e10dc38b8b43007e2cbc03c81c1167216ac6c2400d84962cdc13d800d038e2d3a006c0b7167601c400640b78e2e2d0c1258b37007e2cbc09480790382071459c8b3f02ba086405b8dbb001a2d2c5a485a700e635f45a38d81019d003638b8b43068a00fc5978129009215cc2f885710a8e092c59b843700f2362c0c0800d00860b32125c651138e07240e781c316722cfc1258b3a938f1c5c5a1834503a22d3a328c0710c57070c59d424b8e2e2d0c01f8b2f009204a403c8db116920df45a58571035235d46be862b043214b4070865104be092c599471780320b4c4e38b3703862cec5a482f90e2d271e0c689c59e6a2d322d5c5ab17d91c5e0ca8b4c807f00fc5a781d1166e023e0e3827a807f34b40468b310092024404789c7138a3c5459d81c3166e3ce401f8b3d031a2d3438b844516851c5e1a28d7500e601bc5a38b3304f236b45a4403f9e723c5459d81c3166e023459881c5167e070459c8219011e08b469680491e3e35d479d8b43086e00fc38b4f3b80320b6a79cc08d16623c5459d81c5167e070459c821903862cdc0ae8da304853c560c58f149a5b0234598812b167e07140e78d2c9e3f0d141a08f1e9e6f07241164f3585f22d2205bc37d086e02da0ffc1e5012207fa799c54717d93cc616f8626800701dc19b80029e5f062c59b4f2d85fe2d22795c2f505b13ca617a83ce9e4f072459c4f258a7e0a9a791c335051e0c3a05bc1810b5602da2cec2610b5e16742b881a903fa15942968b2f042e2cc405f8d8b0df601e478e4f2182463c82760c08f1d813c86597812504062cfa78fcb4505362d0a78ec0e101b13c6e09285ae9e33012c6ce4f178a4e0fc41ed4f15967a07f459b4a538532294a6dbcdb716793c062468b469b6f07f4597448b89162d326c8c3a71a452d561798d90954f0b8c1728cc28eff2d5455346fb80de36da37ac7150ea91b7636e86f50f0e027c3bf46f5813602743fe46dd8df61b7405086f49d530ef41964a4d851a29320b6c4c302d937f61c48ad898d700ec15f455180ce154252fc4c114bd30e601a84c3052a3c02614c4c1042a27e22f5c0350bd50b2e00582ca981b303461c818918a930360c6819318491e6637787d1013e1e623cecea918d51c566fe87150f39058e0b181749737064c0c68c0c95e32bc45cd818b173d2d7e5af8c289ad7050c6b583e49e2708dc0544f118026006c15e48b7807222da5bfc363013a0dda544ca8916fd3c3e1df8ad0973706340ca8b9a9d13077c7444cbb88ae0b9c65d4c238276026c5c34b5f831a06540c98c2296b32d645af4e7981ca0522188c4fd0621035e11880d7034a148a06bc01d01ae39e274dc23f1d3632d2783c4c31e0d3c3658d82e5161d3c2e1d383d49e1301cc0388ac28c3b00ec30e82bc9e0f06cc0ba4f058986209a781c4c3098211d2066c0cd1dd13c0619182be8ecf0c9c4d345c580e617122f5c4c30bd51c2e38586e701421d1a3abc7570ece1dba151c2a3063139be1278d39045e14cc76d4dd3844639ba622c20d1d8602e2618c1a50455)) (q (ReplayFast.packedGroup 6 0x278e792857a93070a34491c3451b35225644a83d4922b13fc48a491b8a6211fa48ac4bf06df0dc41b7801c912b0f74298850487a3074c5ad40a5814a0f442144893806605e2315c62b024204a45e5462b97c62f22116c62b045922464c189ac911b0f0c1e0891a9113076c63245e38bc629b22d4cd5d003216a2442c4b30976113243ec05b1ce10f4e26c83d316b521de12e847e8937126c57d487588d233fa431c6210bae050c6a08a8f07c91f560c282108c83099432084e08e2b071443146f58e2a1bd43ea809b10ed1d2655185d68e1b3b4c56445f9807617e2002c0e700091806300874901421c32077c0ef0b2e164c69a8d371b2921ae5768a9e90c7072c0dc4859827e32d2429cb93032a2e1a3f6cb93017a2f4a3e0c4bb14091eb625d81e515911ea611f88f48f371ea400540ed81da23cc3f6813b0ed91c5e3d681430f811c4e0b58de88d2b038c65a436582420d92304c121149916ee2668e38805701a40154439897210e2002c12b000915de0c58a6e8ad30ee438b4165866e3cc2029c16500a5153e0338b5289c7038c773417b808e05ea263cdcf08e9024e12d8092893b08cc766447b83ca3b0a035c23500d51156269845488730dbc7634405922a248c1e2891c86f700dc6a3436580d239e205ac1290169060e5538af4828b2c64647413987720d4c157832c81db03b409e81430f6d03b670d8728814734bc6ab400b911a002c09a80ec8017028c00540ed911a21d44028b45080a224c076888910ea138c0c184e50c7e181442c80a3001604fc3cd83770132291443540a389c6101469788928017002c44880ed11120fa41a6886b1c12218a005c18310b203b444485bb014604e40a2800a814703b4444818310b21014449887509c616ec435813f0f362b6c32385890c8a15a4263834b08f60f8c40283430472016c21c849d13c5002e34a8d9d0bca15dc202889309c603b4444818310b221d456d86470b1218240058863069a0fa44358805027e1e6c11c805b10fa0d844f1400b880a224c27180ed1112060c42c8875098e0b742dd8143027e0dec153800b06ca028c2a7437b880a224c43a84e315b618fc302802f06f51826202889309c621d456d863f0c0a38b22ddc0ed1112060c42c84051126138c56d86470b120fa426384930b75169e09f8d6c89c71014615445f878a2c2a202c71301da22240c1885910fa1014200c1d71ad5060e076888910fa100444a83c50306224c4358b4d1aca11662428e448307084c0c18b4f1581060e43e80ed1112100444a83c5030622442408edc880321ac22c88930982117c1de83b50f36221443a84e30802214a271c87d01da22246d586170c0e2dfc38944599b3e09540e3886b01da2224299887d08b20efc1e084f7110a12941da845f9a3e201222cc0ed111221f42648de1026a2d2a202c0ed11120efc1e288c111290c262468268860f0c243048306874b11ac560418381da0f6a0b4c18302d103b6076889308b2218c20283a51ddd11660218712880b03b426a88928803084c73743a588da22321cbc4cd047e0674580851e83570ee418840ed900a03b40d5889507a6221443e8367099214c427e83bf08c2137c31f8ddd072e223443584c30772277c67e8853018e1e6a0d5c46101da0efc53181ab10a608fc62c8858835703b41df8d6508f22244531823d09c214040f081ab111a201429283a502f906ae0f08233044e03540d5888484cf0d8c54f839704c7026474541ab8a8e21f2076c86b01da123c24984850692201444682670a62225429a8893098a14e442c850d0a16140c1ef869509c633d46b28649047a08fc19c85a310a609a40f0807716c205f41128545034a0d4416e81ab082614946f28095003a0a5c150832c8357121424081c908e6169c0d586fa81db22341338531112a14d444984c50a7221640768e091122116423c81d714c2138a076c80504ce14c444a853511261314431845f10ea03b4705879b0c7e191432486050a9a168c1318401080a28bc52282a51d0903b613385351126117c4318531112a131470586450c9215342d180ed04c7099c29888950a6a224c262853910b214340eb85bb092e0674131813510a608f428c81e118ea070411240ed90c6099c29a88930a6222542628e0b0c7e18142ca853910b2142c2008713027603b2133c87d04ce224c3898b49112a0104402888d098621ac1dc89df10a62d1c67e885916861e6a133cc5910b22d2444a887d099a21d42608713100a21ac1dc89df10a608fc0208cfd0f3604ec04e8d4d0c06182c67885a304cd31660208b47911a130c4028b47153930ae230889297db0a945564beb898633e25aac3b913bd2d3e233888c969b117c22c8e0911192d2e14282351009121e243826284cf1474243826686f7353443e40ed813a0ddc54f837b06be221415283ab0666031402780ec96932d244608892969321f4389846110ea13f46d0863f0c0a22346a6880510d6130c04e8cfd0f352d1e1dc886a968b0d8443e4b43827633bc3208cb4968309740044b3f88ce2af259ec45d0f852cee05080ee96730adc15e80351a210c561da8315055a0cc259bc40306ad2cd601c82bc9667175c0ce4b31982202fc5ea4b2f8a5a1132539c23f1b9929661b084c90a9d294e0918148949b030477547af8136027c3d742818a663a8414048738072) (q (ReplayFast.packedGroup 6 0x382e26a821494932c640224a1f878a0e5a4f1c04d067a3672448c2df1121262620f8d96912315842f285b1851a0a9a1b6c36d112226221bfc1d7149106661b084cb078a16ec50f8e9d0caa195c32c86050b6216246a6837f07ca00bc0cc82c713c537fe1e283610b763a7432a86590c0a162473a8d4c9bf714e45f54df788820b626fac335080d0b2e6c385e706fa0d0c1658cd09bd3395c68c436d91220db26f0c1d70ded376e38f87588f07075c3c1480f83ae203a613c011184d2e2e0e28a4c91a7071469c472d8e5a06543f647178e2e04f409d88d2868f13545c54345868e0d146494dd79bda324239ac7350ef20b143af4dd383c228b47284dcf89b2094c6214dc5876e2de26dfcc4b0686314a6ddc6f508f21c420d2c46709e905a60d281689b73073c0e88d38844b07240e7822492bf0f0c4af4db79da600740b889fc9b2711b455e445988b2364a6d8c4ff076a38526d3ca211a7e2a7a66fc4c11b4d28be66f84be8237046c5174da789fa14bc67e4da180ba004401989fc9b37135429a84f4893b38241a98139055e12720d0c1a1050308dc1404d95878628c26c5c3c514630f8c518843a9b0b04ec3ec457383c215cc11349738fe625cc4474d81855a0ad475f49bd88f226f24b9c0a112e52f465e8832e8c3f1fdc050897688cb119430f8e829afb08d41404bcd9d92073c5e6443f887e3a9a5a3cdf1168d06866cf8253038e054c0d0441b95da106c05c4d719d6639f26b6ca2d16f1287e50f85ba94fb07841188a7c9ad30f3c6f68330985f136461742639a9e15e4131411b80b608e41de8a451aae046a6aece1901bd355e0438eb494730bf417f8a2e93bb28e44ee44ad895a37d26a8c0851cfd303e00d8df684c73744131821a8f1f1e3c26f882892bf0f143eb47098142257a20cc09f0e1105a620c816881a3005c06847ad8a72303a2a4c2e10a91093e1278e2a88bf133422f41e383c61eb23cbc1a30f2d351e71e89709a770ae449c4ce383a60a1266cc23712a1332e11c8d4698eb2f4463a4b7583c22dd41134cc388c2137465dc38b08e632de10a8ca69967136411882591c66396229ec3610a79180630086e8996324f40058e3d0e8531de23c87f898bb18141ba893c8dc724f400584df1c7a1b8a052ceaf014905a60f1816898873aac73e428184a6136414044df814212646dc84de969f2d3c0be4b7d8a722df2617c3f1183f09745ad4c1d855a33da030c03300c111fe299825508fd0d8e1b183610fad21f61de887c981734ec55a4be3971a10a25e6c0b904152dce289850d08160bfc204472d96e62e1c05e8bcc886710cc3964b8d853235c21e9c25d07a528a65148a9e933b26746584af39bfe25e24a8c4ff15e524264a88908971714d41ec4b7d89fe2f8a4cec2e319650db61b6899c96f30f6c1d54b719a0233625accc1f05ca30723f6c7ed018202fc5bc400598ee302c62e8cb7178a00145b84b5796b20b8c5ab800d171603945be4b8b97160b8c5c64c2780320af2494c92905d20bac6714433869a1cf2218cc27086210cc64b4c27989610bc62b4b6398960b94627492999960bb46614917922e06240c58c2e922f310c0c78c26911b112416c414d80d20532202c917080a22344944b19804600840064a6f997629ba0a2c14516322d8a686c46715812cd601c8d0d1669351e27f83b713dd3336069801c8d2b333434a8dd09a831e3c05088289a672a9c0e081bc91e31c3c5c447af9bf61ebc38e46e1945e2f4475d409d813a1b843c847eb8fd638846ed88f0965f070c59749fd93fa349e20a8d268217042c054479980261e6203ac0751e35092609382488fd71ed437681430fd525361d983b9129922e60a783bb1172021c77c411f8466047a697c50d036d01860d980609123385c44845238462006400881a30a45127614d830281a3034424e81cb0455301e60381b69a5b08e44f74d27855a1092609c1c9182533e626182af035606d42e64cf5939e35840b983731a3133be26c8e4699bf024410548c9882623241498e60999f136428281d1042133061dd85391a6531d61b783a898cf06546334c5981163ad2615c4af097637c45024c13838606da607c2770815301e71381ba922738a44894be988363aba5f1c3b30a292f4e00d801502ed22464488990943f287c32a4bcb817e2f5a5e4c1e11b4e15cc79b4b9b836e224c0dd4b7f945a3542104c3c706ce0824106823d01622fa2597c4db038a071c5974a499b9629240ce4b75945a0842241c48f0906399a48bc40507860f1c48b4b6180b60ef408d4b53837634644494b4f9c0e0842127c24f045e367c6e987968c27184c1cd465183ae19425a6c1c705092d2e06f811c969302645a4491b84ba246a1e8c4d107a238ba5a4ca451c622a9a0dec23903792d1e5168e728dc302743704b45827e2c4a384cdd70b9d0276050809d0e112d0e09d8268961708cc7584b01839a072c28241bd80b606f257dcccf19820e4c6034af588ce3a32576cec1017110de6488c51086e32a22c7cd1b0b1d2b6e1c18d4895932e6c6078189182529e626a8eee8233046453c8114954f08e402d81be954708e4758406380c60112547c0391cd529be5ba8edf19a929861578424882f105c0af84268fdf1f843ec83c70fdd16764c08c1486830cec1a3834119bd08b61d3859d045a037a526c2310449) (ReplayFast.packedGroup 6 0x3842c68efb1aae2fba01cc0b705e2312c19b82fd0072304403b80a71b8601e4045808517de18ac5ea804900060df41c48c530a520f5c1c880650b1a032c0728b67134e0c8c4e54153989e02dc16e80f902a6312401c82f1189608b413f80a71a16314c03c8bd506fa163c668422d989e01cc07c80e1020e2d9c0e0c0210c5d054e05480f901c2041c3188b66826701dc07c85c50aa615642a08149069616ba05bc38718a102260458089052629d453b84448057158c0378049184a1e6401580b716ce315c1938a2706820192086c0f907ae1d5c62940b5816a2fba066c0cd0a9d03e6628810d189e1134608840302a61134608810d189e100c07c835c821f16b418740fd85de312a07cc10d189e0bec62482f518960a3417f8c5505ba1134608840301f22d9c03380470aee31040ab81c5021e311c5f781c701ee03f462b8b9d0a9202f40998bd504de314a087cc4b01f22d9c0338047038a311c0e3812b18ae10c449140f9821a313c1388321189a07042268c11045a03e45f78107173a01f408780e114ea29dc05e8bd518a236b418c826f04ee314c620833f072601c42ee427183820434627835518a2043462782ff04e201846064271821a313c62882ff0f3907062268c11021a0704627422d821a313c2268c1102a607062018c50821b0704086844d1822054c1fe8c50838304340e0844d182208b4596805d173a004405e861c845b29dc53a844d18223624086c1c1089a304453a8a7718a208b40ab810d1ae20e22086c10f021a09c428a426f817202446e7826e863311346088157025a04ac6298c470172094c048826f9ada0f5a116c1c1089a3044628810d021e29d453b86428383070411681c5040d07060e08c4914ea29dc1378c5106320e2c05c8019002213a423d841d05790c661168c55038e122462b426f86321134608822d0382312462882fd18aa11840e38431089e26fc27d826f1ae10c660e08c49057737b414ac2f118a108b66288ae9045a07046248c410632313414a857700760bf42118175057636f45664319845a03845b381c11892310403680570ac212343ce8d9918ae0bf421180b708e2312c2168a8c845b07046248c410692123424a8c5718aa02dc5b18c5105fa08b45ea80bd173a2cd42118ae8845b0bf445b809d173907061748b670b620714623833b00da011c20380e1148215742d681c10b5e0c64097812b18a63c8c5ea8bef189a02341164407889a30440e28c47067601b402384070bfa17ec16785af063204bc0958c531e462f545f78ee51899101e20383df02a516c65b385c10bca16c45b345c18ac217022d8cc41005a15dc2d88c4b18a20be42468df718ad111622282d68c3b02e45ea433b8676071c62b444d826a11322b3c567148108060928123188e08045ea457f8c122fba19ac335189915966f88bd489cf0b3c18742498bfe17ec2ab82490002011221cc4391ae912ce211861c8963049c0928c531e2e311a226cb31018237c45ce44398242048c5f78417945a2f521ffc74b027e1b921fcca03140214520b8c46702e10dbe2618cfa86571204657431583be139451e8b290e261922131c655026a098a156c4f118e1088e5478428837b0734226417189aa130427f8b071c12104c15a8d81097e245420b843882ab134c279409d813a1cbc3de809b10b903b637d81c716bd02ae0358de30856010426180ed046a076405540ed80d602a421384bb008206f4118822517d605540768170837b33fc215806b01520a940de8b99031e06245d281c3173d06f6231845d167a243444f856510c105c65c28b82823b072c0e688948157145419581be80d7130c0358087808233f2035c06b148a08e45b0808700b602ac0de8e17062a355406f40ab8156140c0358a4504722d84043805b0986047470b82ad062a3a8c572822314a904760e08aa68157140c0358a4504722d8404384c3096212bc6f280ab13fa10a427382af055a3b1423940ab80d6291411c8b61010e016c70b831501be068c259806b148a08e45b0808700b606f45668e17062a2e2c06f406b80b60ef411c84c300d6047400d8019002a0c5437083ff0a0202aa08ec06b0472130c08e804107fd047602d8aa900d608e426189a112a20fe43d08e170afd01ae0358156815702ac5a5406b80b60ef411c806b1a6605c40b784231d46076456681a306de047443e8019015521f611c83bd00b634cc0b8816f00d6108c75180d303b22b340d1836f023a053c2618d1f003a21f40458b7886df357418a8ccc81a734cc11c8a451d9e2d82035c05b00d6016c6938db7117205c476983bd0986347c5a4831d06de034c6e24b499d763a8c157835c8e2705ac2d18b48843708fc02d87130bae353c2bc8dd11c1a086a389ccb5033a04d40ea8b61154e03143894bdf80de1842151ce0905452dc621182b692532dc449447bf9216217c05087be841f0f1410785ba812f12e425d809697bb2f7c2788bdc96b32d6417382ed183539061c883d681df04f41e180ee983b137460e8cb093b327644ed4e39846e130c27e853319f538ce2698e689be737cc48c41a589a60692718c1431d59218e04f88631c5b353c3028e2c8503084c1404e2f9dc629ca716c1ed09423902713c1e11c43069c5ba427d89b6130c28081e104f9386e0eb88129c33168c2cc859b0d29385e0b8816f0039))))) (q (q (q (ReplayFast.packedGroup 6 0x3e629805f00522d9c01a8039123200ac6258007189a0cf414880f900022e74011806f008a154c2f382cd099e013453a8a7700c20484100812517de311c04681d3040a315c14c8435003a056c007807f0102128c1b44061800e313419e804d0b5d00a60008b9d01d200a202fc05f007201841ae405f800e31340158c4b067a0a44624805f009a313c03b843880c331240038c4d01f20f7c1f88021189d017e29f8001173a00bc153403980720b740038c4d0056312c148833d00022e7407c82fb05fa313c62a80770046011400185530bce0b3421881d3188e049478c81cd187d00e60038c4d0056312c19e804d01f2312401c82ff18aa01bc40386150862154c25885ae807331240038c4d0056312c148833d01f2313c2e28037821e154a015c007189a03e44e08c49051e00ac6278077006e0b745924037819a00ae1f889c8800f00045ce8c51005630440038b6701d200a4794800716ce00ac6088001173a03a40448c49005e03e4562857c800f017c1908c4f0056304401b8c5307c20ce403b8065000e0d4201bc037189600ac6088001173a0f3c6c882dd17de18241c88d22806f00ac608805f0642313c0008b9d0112312401b8bef0092048416f8337051a01dc01785af1a4100de01b805f064a314453a8a770072040c28a83f31e1500e601b83a71afe0374008805d0a46096c1ee403780be0c84627808918920b7c19b802b182201dc0008b9d01f2314c01b812707c205241a880e30bfe2fbc6cc803902c9017e02f8061189e00ac6088001173a019403e8c4b062e2b8c1c8857e80fb0184627833701123124146806500be0efc0158c1100ee00045ce802f061603e42e288070aa6179c0cd8165099e029c1ef8f0b17de012403e812101c615d40658117001e33a41b381df082218da053c0f900c2313c19b805f005630440008b9d014e2fbc1d3831a814f012409080e317bd017e0158c1100c2313c03b80f918a6049c1f080370292038402f40378112312407c803680cb022462482dd05be0f3c6254061805630440308c50805731440538b6700560c84032402b98a2313c072802b1895039607c8089189217142ab807318a203945ea8a2d17de0124073812d0256314c623825d048d039e19b8d9c81cb0cdc62880b501f2022462485c50aa6361c2ab807319a2314c1fa8f0b17de01240948d9c816b00045ce807900f61872053c089014e0b741e78ac4814f00040448b9d014e2fbc0738c49005e03e42be40a7808e31440008b9d01f228b45ea807b0302314c09880a7016a312c6df837d00ce1c6a05acf2918a1029e6288a2d17aa0604629813100022e7403d80470112312407c8c4f005201b407080a70672312c1e782dd05f2358c05a40a785be0cdc045ccd106fa16042f88626811331440008b9d01f2029c5b3808b18960224627802900da03a40738c1117de2d8c5248553145a2f54165818118a5022662882fb0111029e1918e6c805303940008b9d005203e4053857c81cb313c62480f90c610336018838681170bc41e74089863e018459b8c1080cb100c1ad406180022e7403780610ab2150403280e101d22d9c02fc24b00bd01961ad80f907be0fc40a4812718a501860378001173a008c07c804505ba0d6202bca3716cd00e61be841680630aec6288c4907be313c07c8021189a00ae1e7829b05f22cbc3ce40218b8a28646fa4001815200041ef80f901c200845b3810701fe30445f78121005631240188c4f00ee052401bc5a10aae1712018c02116ce0444045402b80422d9c088800100ca00845b38107182203fc5f781210092038400083df01f2313c03b802b18960cdc308402b80422d9c0838c1101fe2fbc090800107be03e40708c4f00ee05242d285450b42155c08883bb14ee00ac77f8c251c1e00b4030879d05e618ca016c323066a0d42015c29300422d9c0838c1101fe2fbc090800107be03e40708c4f00ee05242a0803105ba015c1768c5518a20fcc11485f9011200ac00e402181c200b46248037182200846278039014f0b746f68b62804300845f7810101170004032ca7514ee352c6284021806e30440108067000203841ef80f90b3e0d9202bc3bb081a27045b1403781c203dc5f78565006e019c2ae8056806f03e4295402d80ce00046288df117aa00b407083df01f218c462784031822167c529400181f202dc16e80010116312401b806501c2029c1908b67005a15f2053c35b0001019601b800100ca0c844e34065816e0b745b380f90aa100de00080b700ca021462882ff019a029c01b8c0c819b022c6248027016e0b7407c80e1019a15f45b340cd98a2313400080b705ea312c19e82ff18aa022c62480f9020e3044037845d100d019600080b700ca0bfc628406597aa31346288001016e0b7407c82f5189603940668ee916ce17b43ce8c0d1a3601946ec40e5800202dc17a8c4b06fa314c1ed8529071102d607c854f0f3a30346ec8b668117000405b82fb18a1019607f80b480030004628403980ee03e40e0400780ee03e4124400398aa0b0c07c8d990aae0114003879d0b86071c2184001989e054c05480f90002312460880e10c622d9c07f8bef009204840994001982200e400088b717a9000605b82f118960cdc17e807705ba03e4091800306fa0e24629852901161564022800100c9022e1eb83910246) (ReplayFast.packedGroup 6 0x4c40a4847902ce19642c48e5303321d420a4ce09029216ec32c85891ca61dda0a4ce091466364c47e4131825604b470482dd026626fc23c81991c1204cc4df81670cb216247298752825b04cc1e2812d069a043c1f186211a9e04c400582b91b9605ac58189748263353c00582b912ed04b6096823f02660f1426685170262195428d88d712662cfc68a4131825604b411f81331a9e37746d5800b0572233c48589111b622062096cdcd0cb21624729845f069a1cca095c12d146604aa096c149025a04c40a6895508d62af20a6c14d14e623720a6c65b0b46216446e412d92560f141a683e30c42353c69d886682570524070812d11c204ac269846707be14dc71a412d829204c40968d931466237a096c14902a605346e686590b1204b20a6c23f1b2623620a4c1330292053409889bf127e054e1e284cd02a6188432a8e1c82a718145f68d2a829b04cc1e283df12120f8c3108d4f10da0ae449f414992b204ce1e2848308b104c616e847902ce19642c48199025b394c39b412b825604b448281670caa353c42d82b9120504b609583c5069a043c1f186211a9e21a415c893a82571f2408787ba824b134c74b4123870614d423684f31c16341a090c25d199d045e1dd8d2c82230e0c73b410f869a362a086c1431c5d041e25787c081bf0f4c06f40ff89862f8a07ec047029903e60fa81a681d3026c72640e7926e244c3e340e589be25b2071c2131af9035e29784d114f90336294832a8197130c68f40c986c2350a05bcbaf09e22efa05ac41912d902be58782e315f901b60368566814f14a429781f503f207f4667408f89a209640f0808f1a722dfc108408f9c9209640f08d5b012233ba046c46702a9022e0e88dce8113097469c4081882633fc0328cf4801314c412c81e1199e002451681cd00ad01fe04e8711058a1c2a03ec0a10dcd01a66af80659cf6109a031c1e1169d01860d8804113dd017e2658e6480bb31b40c78c3a80af095c72140459572173a01fc00b0073351c3b9403788c21392014c461005100c61dc8e0e805f267466482e319ae146466d402d831631b2015c25916e900a66d984e10c92168c243400f89fe0ef429982371c7202bc66c800f029e11fc23789b700470e24590400f8a6608dc00783bd046e14cc25680218a660954750400f84a60a12003cb97031e2e82001cb5f03a2000c0ca818f1879000e63c819318650006628800305ba00040038c4d01f20bd41788c4f189201cc1478b248007003c627800318222844628400f800e313400780291891003e05b800f00620002007c2ef0003314401080031822003c0038c4d00022e7407c80b9145a024413f8bef18a60ec41c986008043000c608800f000e31340008b9d01f203840118c51017202d4516809117de00841fa840318a6313c5b1812d072601cc76b4021800630440ab8dcf1b8a0432007cbd51896001c6268001173a03e401180210056003c774402b80022e745ea807b000e31346258291067a03e416e8b630056314c66884e70af500ae0018d03182100860158bd51896000c608837d18a6314401082dd1a062d8a010c001173a008c0038c4d18960a4419e80f90042313c03980370089008662580031822001c62680f9051600841c883270ba62d9c2fb85570a9d00ae0008b9d00462f5403d8007189a312c148833d0006304407c8c49158a022c629802b189e0a2c1c880c90ba500ae0038c4d005303e42e285530b5a3c8a010c00318220fd41ad400f8bda17c468d855b00c63b2a001c00f005a313c1f08077000e313419f8127009a00045ce80f91b3a35d43088d8f1b4603840718bef004200ac62482930052000c5ea4029805a00a45b3802b189200d402e808d1c0e193c00e80d7042e08840ad8243187d00860168b630aae00b4627807700022e7407c8eb6800700045ce807b00563124001800f01f233446f68c4a8007003c0168c4f07c2001c62680f900060084624400380060a546254003805631240018c508057001c626800f005a313c1f080f90041000e16e802d00522d9c0078c4f07c201dc09380f905fa000c2d085ff00560522016c00f024e001c6268001173a03e40168c49005e314401c82dd05ea017c6254039801e001c6268001173a00e45b38069146e00fc2ae4039805a00e46258ac500c100e602b803918a101860008b9d005a3124017800f024e001c62680f900bf01bc4f18557008900e653a8a7705a6005400c8359065235ec28681030071015e0038c4d005a3124147800f00022e745f7839309c616440cf8a3a807303644ef805c805b003c0168bd5007200045ce807b000e313419f8127009a03e4037871a80730df407e402d80720b740168007189a003c19f8127009a03e453a806f00ae2fbc02f8c5518a20bbc0308c4b07220a447038d6717be278c1ef83c11b320b44216847309d62b9c1aa406185de312c0038c4d00de003c19f8127009a15b202fc2e701f9015e0378001173a001c626800f067e049c02683931aee138a01cc007189a003c0008b9d01f2008c0378045007e154a016c001173a0384074876716cd00ae070802d134d003e6288c530056003c5b18c530072023a007cc53007200045ce80f900be008c03780450aaa36a400783f106ae0c9c02b400f81f200045ce802300de01142a98d87001e2f5403d81230165)) (q (ReplayFast.packedGroup 6 0x218c088846d014e023c10e88c28493265c74c89908487022c390824301162392121c96901162bbc297889902aa204210ec52f09a2218c577897a8013087442f890b0e6214bc2688863123a246457780091139087e2688db918850876468808b9b3e084c045417b83ae2042082c34d14a235bc2ed40f3813e38b2075c46f1bd611ca05dc3b50a2901366f58cb08097050c4b6404984c63a6a023c04b00921b6c6e080470c7d012605d863f0af203ac36a84c3017618fc2ca804d0d1608c402483110d9e275433d806b0d6503c66b0831c809b012c07880368093377402486c9076a1aca024c049009a36d2023c6b9009a01246ee89d10d9215e42ca8047001603ac4ed8e630cf503c607886ac81d703ac00540f1801618fc07887970d1503c62bc80eb843e1a9205dc037009705ec025867f04c2012c02480470cbe04ec04d80eb0ad6176c589404b8092013407885931a6e36bc6da86d9009614bc26880f301761a4c10f86a3012708c404940f181e602ec0248047020a03c433c869313b61ada082c0bb049201240238673020a1a3a078c0bb0092011c10e80f104aa04ec332421d8cde19dc12d865c809703cc05d8049009a011c02586cd0cfa1af44e886190b1609c2025c21d00960984079896d0d8e0124026804713a218642c5824a809703cc0258049009a1b241ce86c280971b5430c859b0db214d402082490092012c3568a150d4a08c45f586b2843b02ec33d824901e601240268047043a1b34357813f0c260d9c362421d81e60124026821d13aa164c69b83990d910876079824900920134023868f0d560e6430c858b020903ce00580f304860924357827f043a1b4c4ea85970d7a181c0508d4d0d89087610e80f30d4e08c436c8041044d090e10e83d30486230c13dc23103463962121c27f043a092413d869b0d3e275405085970c0e090a13dc6d90a5e130413d427f843a03cc36c84c1017619f4338852f04f708c44ef826f9cb60e84712421d843a098605d867a843b0874024804704c20f4c005826f12d909860798049008e1af413085c90ad609c64ed869884c303cc138421d81e6098436c8049009627542c98daf043e087411e869913aa162c3148e13077e2f62130c0bb0492012402382610ce509be4ec821e84c31a3c10f85c90ad604164ed86a881e7092408280bb0092011c025867b0d4a1ab450a85c90ad603cc0054105820a1aca113c3b31c1d05ee12486ac820b092435686d9076a02ec02082311c1e04140bd867b0d9e04fc4ea85930b1615ac67886290bb6146c18483e682f7132c36b86d902e21b52082c3b50db201041188e0f0d9e0f1436140bb8db2092413780ba8207140425f822715ca02541b94101813e25b205dc0bb04fe016205dc101017609fc024804b02061a3450a85790bae32d434481430cbd040e13f8680820309fc34140bb918202ec13f804900960404081810502ae2f92082c04b00922fcc024804b03b62fc413086828207012402580bb04fe0414080817b04f62fdc2938bf9038a12345f841018a5e134458040bb8a5e13445808105020609fc785852f0982011c0258e1316d207ec5a88d5d12a2040407d800d16ba02ec32f41058a5e1344024804d009604145808bf4820b0a3c081c52f09fa130408181050a290a3e29784d1009a011c0258b0116d509fe359806b0da909c610f869884df09bc0208aa284df0134025826f096a371c2d48aa484df3ac411986850cfe197c04f826f0d01092612486d904e209de11b80411d6109c612486d904e2002c0208277051e09fa13bc049008e19b432f82770d0d0a3e1dc8e1484ff012402386750cc61ac413bcc0b13b509c636c86910cca19dc04d826f04ed095602480470497276c00542498492092c12a866b0496092412a86cb0d2e1aec12dc09f13e9095612d82710d22095430c859b043e09de71d869e84e3002c026804913a218642cd86170c0e27d429b84c11a62028410f86610cba2b9c331425b84b61afa137c5c7043d096e33386930d6e2bbc71d86a284ab012402689d119d61ad2125c2490da21b1c3608367009201341cd800b0c32166c10f8e3b1185092636c8e3b04921a046d8869c849314dc26086b919b2002c0248047043e17242b589db0cea36c433642439a9a1a82116c143144108a60058dd10e31054e0a9800a84432d4c0db41e7944a06fa00ec01d03ce30c2102c8291c7a1c12100c9bb12ba01ac42341f593f227ec28a41c1912201520d8c15f1125069e22e877082371fbc1e2811a8337066c169419f898213f42688e8083370b6c23585d0833302a46f38087139d06066cb8de682b711e4087819882ab136453e41539ba2230a08dc3c10fd1008626c8531004213dc0e984f880430d4c1dc802107a6046c196815305520ac475f411b853618d4180402187ea054c1c183b906a612ac27e84bb15da26dc237802102362ed2010c4ab042a07d468f817500422d7a08dc15502361c3a0a9c1530a2213f420d85310241054e0a981aa82ab2f6c60b8bb501761c020a9c15302aa14c44db846f15ba085456882531b3e0fd45a6415586a611bc183415389fa00c20a6c1d70e4905260eb88168263071c46940f781ee02a2096c46d0a5104ae1ff871c818f04ac0968999018e28242428a5c825704b40958133137628cc47c8db1107d04b6095812d05ba) (q (ReplayFast.packedGroup 6 0x1ac495404988f2132c02441dd9d4a386432d4049847e012475241a992662074005892b120e00dc31f860500d61f146f9890e82df14e4020811682d308e410d40a397820b9c0b7402b83ba028c01580eb9c52002a051c0370c92168c051800511c600ac5a2896c8057029c00587d3014e11843c780a709b200dc31e863f035203ac1188cb301f200aa075cd4f1c0a07ac0b580eb081e1e6c3fa81690fb907ae6e5879a83bb029c3f8800b1c52001401b86490b46028c4b68b4511c506a604a803e814f029c01f806b1961028e05180a7035212ac12e8239077613f42988d2d09b2141466781cd038e388c05c41a9814e13f4051853119fa0eec078cd2d12ad029e102800a814700fc0538531000a028c27e8cb117d608ec71283bf012a00dc31e860d08c206a40ee87fb10062c7c3ff40a7814632c41e980a701e204e20eec4df0f1a1e2458f8784835320a4051c00508c2137401f802f0dc6028c65d40cb871632da051c3d319f2029a010c24b14dd00160108005046a14cc0f58d9e8043008400280a301960fbc56840eb89ba32c40758426801f20d46c18828800b008441081dd000a06a4213400583de003c01088211c72077426c8533049e2c0406e846109ba104c1298d9f0146071c05384731b420e2c00241ef8042208471c80a883bb05ac1278021104238e41474021804208dc2998d9f03ba053c0f541dd83ba00846cf81cd038e2b3465841dd806e191c2c48ad1077e00846cf82370a6620e40f5813507c90086051847f03ba008465841dd9b3e32c40ee81ef048a340c1ae8569152509160f7847f1dea24ac26e8ad112520fd41c641ef83ba08d429981eb838e338a0eecd9f038e367c77a8175035707445af40a395a20f54007c00f07a613740518cb1076a347c1c480a91bc627fa051c0a3107d003e0078cb0834313740a9c09508e5028e261853319b20f4c26e8389015206840b583d3098614cc27e81eb0356144c6f18461006e13641378ad1178a18fc1df839f083e353c25f81530452077405181ef0f2506ae06586dd08c2032c0d0816b035507ae0d0816b09860ed468f84610dba06ae22987fd14b21ffa0d0c3d309ba11846588e3901520684157838f0356378c5e241ab8342107465881a989ba025407541a1898632c41da853309ba13f41e98429095e06a4129850503420744139891683530f4c1c4416f97760bb45de4169899e14f208dc4c30306345c20e8d2903e62e32081c46d1ddd03fe1198e0e81cf06a412240e589fa397204ac4db0522025426e8215030a098a04ac24d1ca900be26d841304e20a4426181e101ca2454118850103d6002c658806b005e37ec0d583b901ce095c118850103c212fc081817d149a018c04a866902ba0cc2073c06b03c2140426184bf06be00dc32485a30c7e1814230842901fe0a9404a8543047a039c08d837512f1046e53183c712d2137c6ea87b281cf0dd415187ca81cb05bc0b4402f89ba0e14280806b014a0784118803708c20a64073802f0236039415187cb0fae257c74a42a389be2582072c0e50fb1046e3ef8e2912c500be1eb850100d60294230802f134a046c37a8bc282370f0408d402f87ae01ac230802f078a046e072811a805f132428084c303c212fc1af80370c7a33c42c3851f179e0b0c11e847702fa02545c6802e81cf0f5c26e8385123210140738bc30a8e1efa14cc06b0462140426181e1097e33b472d4295846e01046fd4291801632c4148806b052a00dc31f8d4f1b96104c0b58429054a18144148d2b105d0a561488cb100d62032148ccb100160a4414a829911620a8c41482a9877201046b942a3923600dc471863f1a9e19242d185790d2a25e214cc29503d600dc14886490b4625b414c889b11520d345a284c90266291c44b8f0f11650a6600580370c7e0a446a782951ba2026c3a842958fa60a46209828f02d610a415a82a503d6307400580370c7e181423084df0826130c1ba835f06c613fc762428f801600dc31f8d4f1b961e6c0f8424d83c209341178e2083d711a42098425054a002c02680370c7e353c0b581eb0942382462e42719bca32c203bc077008d06a60d48270814b130c0524047808e184213fc047130501d6023807484e3011c2b84079882611a421284690826096c03c846909b6130c209846105e2141c43a804105560acc75f852504e2385c423427181223abc5d8877a80f309c42098469192a329c212846905f6328403c82a3193501e619b846905ba10b477982910bd217b41678d1b03c611a456f84130986136c2928079171a0e44189407995be01e404880951d5e2f6c6018bb5025202f4059427188d2104c65382f10849098e26d841303c214042618c4484c30564610421997f6316c10c8c5e84b7061476a425588da0abc21284af094d092e278814484870ab4639421d801625fc4b4876515de22f2010c0a90041023e4b28e290fc500e641a808f007206de0058cb100d605563f28e2912d1029e0268cb1082a0c7409c4039934a20d40478039001623ac13d88bb12ca38a43f1894908c20c5201cc00b0072029c00581b702aa1e8c03588a2836f002c49081b702d6372c2cc8649006d06de2998235009a12bc58081d9036d055671488aa814f14cc0aa408f934a268c004c00b0012090c4b48765011e25f457788bb01ae20ca047c52f09a2) (ReplayFast.packedGroup 6 0x2fc011806d160a2c3c221848d162101b602880bf004601cc2218f0d00620c0c036806880e701442168023098612a425284c1089611d416e8073015e038c57f80cf0bd236a402a818f13c206c453540e3891a0142057c0251e122c7457b827f15aa07e40fe8aeb025e286a039c06d00e6063c5324073891a063c5354051817e10b4011802515962b0c223844300e62aec56782e501c6274c55781f903fa2acc509812f04fe01440578ab681c700945658ac301c60b94018850f09861444260804f037e2104658833302db0bf456340e3804a130c036816d03622adc00f81c113a502fe01281950046123c56140af98722afa036c03b02d9008e05f80230986130449682f50046115c26184a9094a1304036844b136d01b617a81d10046115c26184a9094a13040cb4023804602fc17f80ae8047008c01284c3098211d403640bf8046299c012818f158d02be011802500db2b2c034c18f14d1008e036802300d2115c26184a9094a13044db818508a101a601180af004a0bd40ca8ac6804702bc01182f705ea2c82011c0af05ba01a428785110a1202fc18280e307f2008c0ec8a22828f2e6c0ba407180e22b2a071c0251596130c4cf807183162a42011c025159601c458780bd1d6e154c1658b2707e2008a05fc069004a130c2888509098211bc05f80b1042a038c128828481c71294255826d0fa902fe03480af05fe287401281fd1516062c56340af80623c0c05784c30177303c169406d80760094261851102ea303c46382bf064e079a034c4c3098201a456e847505fe2b62034c025032a2aba012c0bf004a01a478182ef017501a601280bf079e143c034806d1ad101a6034802509860adc05d40bf804a3c0c01284c1017e0e2c59040bf804a00c426082e707162c2205dc025006213041c58af905d62c82057c0af05ce27da036c5eb065901a678180258a1e1444284802500d202a40a882791bc607d2034c025017601a407084c1042a055c0e38ae100da275c7838a5f013b06240e1800080db130410a8ad907be0b7417c82ff05fa0fd41a28ad500da2b4a034c4c104f206a2012c0bb004a01a426184c1137501a62608069042a32c404e800b006e18fc302802b08ae130c05f8f051086027c54f8d5310663a4c07140bf9472291452781eb017e287204ec0e105ba130c260877b0e0232c451c805b13b901a626184c1013a00fc3bd4025815202ec22b82dd098607bc034870f001613043bd817f03aa143c26185110a1227ac0fa8c2903fa097c0b889e5004a051c26f874c80d302a428785110a1201a44f581f5017e07f44f24069817a03040348a4a83df13040f7877b098600fa0f7c0a9098207bc1c48a4f018227fa0f7c0bb0a1e14240f7840d05f2071c26184a9094a13046e441ef8176130c25484a50982071c26341eb8a1e14445168d50813b292c28785110a1202740608df103e9008e26080228353053c6fe40bb817606a405d84c1094a12ac10a826b08c228ac0ecc4c303fa02e45488d97031229a20d4c46115b902ee26084c3108213040e181d9042a02ea0cbc451136d027604e8a1682e31dec0cb803681c7130c40540bb894a12ac2af409d817e292a034c1fd140d00c60d48069098202ec0f780e303d61ccc48c8031013a37442df856f02e2243455a87c282e302ec0b881a883d706a405d8e3b03d60274399891901c600c444f879f11362ad4305821b1a4907be0208cc081771ccc48c81ef044e02ec071822d04361062116c06903521ef407f889a83df02ec11681ef01c6086c1bf422d81c602ec399821b1b9616fc2b789190b9e233a113c8d701c602ec399809b0276086c58b81f0843706a40b58b03125503fe1dd80fe81c701a4018886101c6246c43240e381c621540d4803110c205c659f892a81c701a407183b9120d038e0eb891910ba1ccc0718791156a21c45a140e3835201a448c80ff10960e5c1e3885f09fe089c11c87fa81030f142004069925601a401881a901022494430890d123e1ccc698809f0c0a21ac310889f1036035c71d8931045a2352040c1a901020e1c71940818e6606a457a8467160e2cfc03484d509820e1c0468503119210141eb808103fa2f8412b80bf04c101a60d48069125614bc07183870119038e034892b035214bc0b88ccb00622494430890d01c6035c3e188d5113e028409f81d71bf105c60348387035224ac2978031011a206a034c21b049a06a44958b071606119c209817100d1086e12681a904361304129823912a213b4495825783522c1c209806b00ca213470081d11da9094e12681a904361ccc10980a902b2027438b892b08ce2e4c247835d171d09360d4821b0e66084c018892510c2243446a824b828609160798b14843706a449580bb160e2c0c0d2803b0a1605c429d8d2907b631d205dc92f0063241c0d4892b0062002c0f587c5103a08d429b81ef0982010415480bb124e248448783c3014228a421d403183d607bc40e81a900161f1446b81dd1142140411889070062249c47a8b45047a175c2a18595018a03a439941eb903a07ac48341ef83de24d2102cb4301e6175a02cc501161601620f7c1ef11ae06a448382050bae207406b8cdf0e66075c5a187910f3e077c48c8a9b0f79081640e89070352035c00581a919be353c3e288a10572243a0f7c08b035103fe28080fe83d7)))) (q (q (ReplayFast.packedGroup 6 0xf4c26884fd07a20a2c05c80a31a26051a051cb771bc1022627e85350352062c04481ab01590226044818b0352028c68783d309fa14d40cd81b507da03e40468111022e107c21180bf01ba071c01882d90bbe352426884fd06b20cc407180a503ee2ddc5ab865303ae1b7a07cc1b503160fb40cd80a303520f4c29a8d97017203e406d81ac81f308e407c41b58146066c29a840909a22d6c0e281cb1701066e0c583f71181062e0c580a3035206bc6078535033506be29a808d02220b620c5c0a3030606a401d80a31a1e108c0bc83d309a213f40c5418383060c0401840a3985e028a05dc2391da1028e1c180a305b237b458381a9070602ec051c0a307ea2302051c1a909fa14d405183bb047202b476840a3835213f429a80a3015a06d40d981af0772301a051c91b035213f41e984d103160e0c01880a3004206de15b803b184e0ee45e840a3815206a41c180310042108c210852916b2028c388845b03621fb403f8bdd13022dba0d8c4d109fa05520d4c131035104761e9811c835b02a45448b770de106ae26883ed183d06a60d48535035a06ac5a041ad89e2097410f40e581ca02220d4c535168203960e8891680cb104c2338b0700ca09f2009c01301c906660098be8832f004c0cc418d802608820c5c0131bd106260098a2e82ff004c20d417b802633620b8c01316f905b600989c482c3004c0ff415d80261eb20aac01315d9051e009837a828b004c14f41238026057208dc0130621043e0098efc820b004c67e4103802611ea07cc01306d503d60098eae81c7004c74340d780263a02067c01315cd02fe00989de817b004c6a540af80262a72056c0130c35021e0098d1880e7004c28a4071802612fa031c6211ca61fda02ac49b1c3d01461da8004808f0d3c023404f80263302012c0130a72021a004c14500610016002802500a2002402082370a6e013c1b7827700aa00c44a38281134a043c4a04055800a00940048041157a14dc11b804f06de119c4a54051804a013c6c98009801223b2027c009004a23ac4be876312ca22045778e3b11750026004800a806f0e0c1a34009804a13540048999020600c401b80430dfd00de0048025000a2a8c280821c801300144cc8009006e01ac4a389a5000a01ac39d800500d625a47188940806f269441886ff104a38c441540099332009412f8009006e20c40bd81050dfd00de012800905ba001457a84d505b201ac1aa84fd070e24a408d8e8e804b266441a81b7129e00144cd806b106d00163b2800519621f94031805500e600940028043006204ec02882af006e173431f804f0b2a03d2031c073000a18b43ca813b07010016021800500e200c40128a7908da20ca01cc46d14f100160218031004a01c400281230fc60014012804300623a641c18039015a215c441813b099611e42f18e9b047a214411884d5068e03e403140ad800a00940218031024614d401c83df049223ac0ee88bb00d22522038c99b106e00940218039000a23bc3f3813b129e00c470489bf0bc608f41a982af1a12221c04d8e89117e07841188a4d042a089433481ad15d1014671e8964804b0094002805110ae1ecc44c88e301422a5c4724051815a0094028879510a221e4063807080a3009405680510f4602bc3eb81d7143d02be01280ad00a202b401c81d7020a1ba2028c05100e300e41a681d70b4d014609f80af00a201c445f4051847e3a2405e864100a102f623089a2815f04fc45e8e2f03be08fc0ee8e890b7a02840b5897d1606259a056c00511d2009446187e1001619443b040258fca01cc4c98025015a269441a80af047a268c0f0817d1c0e08c426a806301f2082a057c13f04ca17546788e4e815b0094056899501ae20c2056c02500e61f9409f89a30a2e00e41a68259000a384c1df83e70c52168c13480d702f501ce00288ec804b0014012899311da145c01c80370c8e16241a683e9027e1f92012c993134a04cc4bf4005804a0014400406980262d52002c07300d2268c002808f855232c2039c07311010016002899280e701a404789a2800b00940024071826622d2012c06902aa268a002c0691346001401289a480db03cc310406980d202a40058abd042635241c3808b08da0f5c3b1805506da2eca034cadb0062010c3b1873b05521bfa02ac09b013e1f32028c0a112d500960998878804725b4375800a802701540348051004601b403880250a22130c0ba8b9b002606ec6078d9709823c240ca818b150e2a4423a8073030227c405e80b9141901ce16e8a91085a01cc53d85c50aa6179c0678a7f0882123454a4073898617e461c8c6b14fe2a0c02d8a8d015a17c403989f080e3015401284c300a201a401184c115862a64538818d159611d4038816d156d01ce2ad8eb680e310b401280711576033c79985ee80e30094057405580a2008c012807102c219a4463801f007601cc5618a7113a62adc0c6805505d22b2c4488031157602be17c8ac680e701c40b088c70076007c261866900d2014401184c1032a062c54389cd14f62a4402a8475112229fc246844105f22c8a038c05100db01b40c7818b14ad01b60128a5b031229c2034c051004a130c260846f136e01c2028c02509861304028846f136e07245658069004a130c288815f028d01460368051017e008c223844916361234595406d80a2) (q (ReplayFast.packedGroup 6 0x34ba09ccc9317fe0e4c64640e581aa039209bc0dd01be3202077c0ef175104ce71d800082433024672839319c1047e6428031191d04762d18a5082231364088411b838e301a088cebf00e103a60748c98803b015403b8233022200b400284b90542007470b8222822301dc02a809481f3322c0188c9681a303445da40ef80622eaa068c0d11752340406a8baa81a3034416c8baa81db36ec16c81c7192e008403f40eb9bc608dc1dd8539008201ca074cc9f07263002073c63b1c25039606f8ca081c70b74153403185c600c206fc2e500610376174803081b70bb401840d585ce00c2068c2e10061032e1758030815f0d3401840a7858a00c2052c4630061028e1c88372800b0eac0024095875a0012049c3af0009023e1d18004811b0e7c002407781aa0012031c371000901561db800480a70ef40b4404f8006055a026c01101a1011e7138572808707940c4403f8142188a017c2d9070e060a012cb010319000603b8047008600fc0f08055000208f40d18a4c8003013c0128053009a00bc0478d350c0e002c046837903e20a940b58c2d11ea0002021c00b009a00bc012805300c6013c0468e190c163534021408f804a014c2ec8dd4800300044df408d8002187a031c0010fed014e00088fe809f00044bb40438002263201fc001119500be00089c2804b000403b8025005e26c2012c001008e0092017c001007e0aa44dd40258fee0094465804d005e270a01fc00112b90096000800b0a0200fc0028077009a270c71580c50ef600943fb804f1362010c4ae404f813603ba012c0010ef638ac062821700ee00944d88001007e001412f804d13862634029846514ba050409b847d01cd00fe00089bb000225740008077001601ac3fb800100ee08d40b889b1007e38ac062877b0002038402689c301d21654031898c807f000403b8235009a232c02387f702e200fa026c001009e23fc026824f11950136000804c80ab00044dd404f8002002c027825903c201dc0be80c5008e1fdc02a89b1027e25dc59d856b0bb62d1203bc001108d0156000804f008e211c29883d309b2024a027c00111960136005804712ee187c54b898c808f0004100403f8002270c4d8802f818e2632016c7a1000900ae4de89b480531c243ed400f83ae2052000c00f005600044b6897902662582007c0a70016378c7024001805600044248cb1000200fc015806b12f203ac3fc400180522084014803f005a000400782af1b4a1732007c03f005e0232000c029007e000423084e10c7e181426e804719ee0a940074001996200fc26e80950002011e014803f10ea013401780ae800300bc014804f007e011c0d084690001013e01f8047084600a426e8033104217340a94047805e00a401f846109ba032c24e8820805f00a40168461005e20340058d411aa500be014803f0a0208bc6fd8820805300fc047802d08c2138432485a30052238c3e981d716861d42014c03f005a00bc230800b0052137c3db4029801638f4016846109c219242d186450a9a0f7c01581d700522c4c1208e290fea1f7463b8ddf092e0f3403b402d9962013c01880e1007e01ac01683bb07be0a5400280e108c2138432485a30c7a33c431f8ddd0c0a011c0a48829102e09a45b28135101a08cc1334047800a015428c83c90796118427086490b4619142a684c50292002c4148817092e09a46ac804680ab118426281490a96205a027c0e1007e01ac0168005005604e4704830b009e0f1c417404f88c2138431f8ddd19e60e54579402d814a0d4c01f82af1c1204e414d8303007e029415785cd01ba00cc70484ff0056013c000c1db02d600ac240846109c218fc26284dd02e608540af8001005a2bcc005805513ce38fc6dd80a30e31013e15785cd1c1211846fd804f045e17d406d8ebd16e50376052803f055e0d4c0158e0909020ecc27f8461085202bc6fd804f045e14e406d8d65077e102c0ae827500b9036e230800b1b76354c3c040af8056120426e81db042a2ba4615810700ba07240e78007145a374c579800b013e1c646f08218814b00fc26e809582a600fc27f846109ba032c6fd804f1e2600fc015846109ba02541c584730902339c6dd8bc481470edc06a82331416183a046c095198502260bd800480af0ea4002402582de0092029c9c31d222632012c02512ad010e1dc80ae806b000c3a283830043010c01840159912320c1c98bfc800702341c18031014a000c0108131011a0e0c04482d30036005401a852902e62d7c44681f91a7100d6046838305a6005400d82d9026202242788467088e05dc57440038112000c5408035000602341c184d71a5223041fa80a3022900d604688c100060e0c0448d2907a6036c268811d006a022c02b823a806b023446083eb0235000e0528089000600d46c68d11006a0f4c31a4035811a02941c188c107d600c401a832c8007000c04680a5070600c47548035879e0082001c4d1011a0e0c044853501ba00d400182bd17a609745a0847703a2310c27880ec800714d40468089026209746c08b41043e048423b84f10362014c0014097812e27a206ec0a507a63a7a052c08d07e22302046c0891a92076c04680e481470f4c5f380df023e036a046cd0f011205d4211808d035e060a046cd0f011235240ba81db022200c42118d610a6a023416a8653139e) (ReplayFast.packedGroup 6 0x24403e801f08d611b40a680e90059007e650801f032630d200fc001001a008c03e801f1d3211ac03c8ca1018228b46cb8bd71bce2ebc0ca8c650366055c2ce8b6c803f0004011807d009a04b4516801e809b008c516800100fa0134650846d003f2f5c00084d5181e365c0b58023018a01f456b809100162f3425e81e11d7e043c38c801f00662ebc69e8b6d00ce01ec0978a85147d0136000802300fa2b5c048845709f613540608a2d034e02dc0838a61028e078c038403789aa0002011c00100fa039401b80c1004611b4016c00d01221dd40a6877118ca11e40e38ca2804700b401b804d004608c42e5404d9942024403e84bb01161c340d340378046078400084d300fa11ac27a850b1d32300407280b70122022c011821702fa08ac00284b9037a080c5eb8083025212dc059402d8002039403e802d09a63a6423584f5016e142c031800587b60012016c001004607a400c80e5012213540458a05090202146518baf009a36ea011c001001a0394048807d018e135401b81e501d631940b480b707b6055c5028c9f005a305404287b100462eba075c001038a070c75940e580020394074c13118c903960008db91c95013e000800d009d031e03e8037016e003403e80370122022c38c80e9182a03946ed87b9018e075c11f8c65038a31ea063c00d0dbe031c39140e9801a01f40ab8037806e0002072c23900aa39fa03ecc9d070e024403e40c18122022a05bc09102be057204dceb5018221ca048cad7013602442d58c9d016e0f3c08f8eb510e60394060c00109d2107407a40b7816e305404885ab193a042c06083f501ee03a404a40c181360e1c64e4091945a02e40488c9d0002135456b81e500e202dc60a809b070e366c1fa83fd000a03a41e7811f083a309a04dc09b182a02de0608bcb1be22eba04dc00d000232741c1815681130d1c000407d8002000c0458089175e01f41a3408b801a37844444089800202a429a8ad7022e041439f407d800200341c1853515ae022c63281db011201f40828150811700340b48de115ae392c0ca818f194230d40458b71061a0022045c001001a002c29a8069020a1c641bf87ae811300340008099070e14d40ed807d0772291438780ed00c22c0a03ec0010a6a010403e81170e7d01f600080ed034a1c3a037c00d0002076c63084f118dd015e41e806b12a500f66f683cf05a60a740bb805680530034000800b11c602a4014896d02b2012c3a8809b17122e442788b9303ae123c2d340298ea20084000800d007224e40a88aaa801b000410980011a92003407583871b2600a2006c001007a0224006808b001601bc1b0807d00422b6c1bb8aef0c06182c6788585016e030c71d88c3027a1eac0b387a6816f000404480a9016e2eac03e802115b600f4045837d07b62eca05bc0011a9201f401082f9157901f6000803d00de0d841bb860b0b3238ec114406f800200f404480a9001a352403e874f016e2b6c03780a71756034631c8f2b175203745d740b78002022c03e875501121b9401e896d1c76031c38c407d80022af4000802108da25c201ec001001a022c005803d00fa262c4b180d1046a38ec4548dd10b7233c405b40d1807a208a03ec03d0112002c3a3809b0f9500f6044800b007a027c03e403d80020034068898b011202a401e845d176a11b43ad403d8002034404480a91a922af417f82f905fa2ebc5d58ba9007a059414685e90a7e038a068c0011a920e1c010875b0dfa0aa439c40b780020224054853708f229b45db823d1db500a6044870e801b00041d28133001a3434005802912e202dc05789ab01a2062c452894315de1cfa068c00b0e0220b4577880a816f00045608089015202da014c001001604cc686808b011203ac4b9802901a202844b680c71159034600080891a1a1fc2014c02900150036006800114223522037c08901d602a4068400d800202246a4825f06ba0f7c07583f107f602a45c48bb3024e053c5d580ef06861d9c006806f0c9e0b0407e406f8002022405480eb1a921d9c58c800d171201bc1f88bb3024e0f7c12f877f0b3e052a0a7cbb3079e0b4c5d68019053a03645bd8056802b005404a408b81160002044c0010116000471d80888203040423c8152826b132c266898a811306a409a80890356053c0d681a3033620a20d1c001035e24e20a7c1ab011200040d4814f03621dcc0d18d931a1a0f0c2198a310e8106c60cd870481131df44668001011206be6c980208113000400581df0a6e25c45508088835706a40a788c30352053c0d581a9029e1cf40d4814f033620ea0d5c0010a6e06ac04441ad8002002c29b809f1b4e02220d5c00b020221ac4b641a9800208dc29b8289038a0a0a0d1c0010a6e02220d0c0a71755066e0008537031b0104082418b877200040208e148313037c5d541018202002a0bdc03b002505de1e782d30242006477b412b81b604aa09cc03119a90486090813901b6032c65f8393180904e606d80cb1989048657d80dd024104ae06e80df1979005609c801481cb03940958c9482e701dc770417192da03cc2eb8b1311e505be07a8eb482bf057c75c876e82bf0f1c0af416983ae1caa095c0db191d012e471804b025504e6018813882bf0f0c3ac415d9c82327a0a9c4cd148635320a4cd3f1a89051e25c80630e1a283a0a0cb9b02be))) (q (ReplayFast.packedGroup 6 0x140dd801b02b2001c23880b9087e002400d800502b206ec0038471030a34140e982068013006c00281590376001c2388041006e111c21e844102ee303c57481c50091001e002801b02b2053c0d282d9000a053c0d28041000e06ec00d81590012108c00781171b7603b4240805c801f00140dd80090846053c0d2800701d2120402e8af3001e027c005400f81d2001400d81590396318c4228734801300140a781a50082001c04c81bb003605640048a11001e2c3400881af01d2072c05b806e8023006c0028007013205640048a11001e2c340058dbb00fe06cc07c81d7038e318a007c0b9001b001c04c80050376006c0ac814f00220064020800d034a0b5c0138107026e10740078a2d003e36ec1f88a1107f6045400a83210231009e01b8103039e010a007c019003600140ac814f001a069416b81bb083a120407c400d9b2e003457481c50329003600d8159037606142384007800a006c00780071c220564169801b000a003c006800701520564020823910e602f40044007803605640dd808d172e0274003400f801a00140dd801b02b2053c0d28041022e02a401080d1175603bc0c487350846007c24083f10ece1c545d3400d800a06ec00d8159029e00340d28041001e026c3128c2b0b6e10a2007c0e90376006c0ac8ba101a2003c0d081d0801b06ec00d815901d201f45588ba101363844630803105a6318a002c005011e01e4013800c809305541034027804e01040248037040e14b40aa4049830a0012013c005011e03ac0f4850d0a1606d40e98185110a38da00ec023037e069c6c2400d815204b40a04005800a00740068027001601241e28e3115e635ac249820e809304f40b48dfe804f1d440ad8776801b1df4002801d001625e40538084800b009c00580050ede003402b81a8800b0074013801b070e03940f4850b0902022406681e30092109400281c3092231b2002c4b9006e08341048a2d0009012600d82fb024100760138985004600743af887f028609144b1401d826a262c011803700360e1c07281e90a16143400e800b00b2069c02487190ae608f447a405988f200dc2f18e9b047a2f2438c401d80360e1c09a898b004600dc0a1801d00ea11e42f18e9b047a2f24454401d826a262c011801b08f221bc74d884f090230640968247003a016203ac0230286039404f80f30b06175c0618265128a02c411e8ed914c1009e4c383db004e01d41e289aa80eb1dd44d6808b12e2029c4474027804e1dd44d6808b12e2223c0a485ce804f03dc013896d02021da2013c0f7011e057464982c9058e006c0c782fd1912009c0b384790cb232b40718589038e074c2f08c6918fe01d41f2418f81ee023c0ae8c93195610bc2408cac82bb006c17c8f2b19560486247801e81ef262c44589a901ee26e43b88e3112dd02560908094826f11c420e8136828301ec478411d94a2124c4f640c19dc205cc0628464816f00c4631406d80da3512053c5cf0832182c0c7811c807f04fc01f408f870e006a046cc0f09660b4c077408988f226ba00dc08900360574075835d003e037c6eb808c8037068c00d83db1949006e0d183bf014e0304047801b016e007c1ad81c503be31f44dc40b793160d2405b80e5060d02de0d189a9078a26e200dc35d0036007a047c0b718ce329c047835d003d02de06083bf1a3a319c65381cf01ca31f405b40c183461202053c1a3090232a40ed8c91086e11e40608ca70346029c05bc1a3028200dc05b40a781ca029c4c741418a1a072442181c30281076e0608ca7077e068c01b80b70a1a0b6416d81db01ca303c0e78c1318fa210a0edc2d905b603946078c368183115c06040dd877e0f1c4a6814f0811023e04680df0c723242046c0dd190d006e06e80df190e340464840178036005c051808d011e0cba060c037018105c607481cb18de00c40ed416f80421c1209cc0290fa1032e0b780cb027105be66380d51971039e439841d02dd0036006817080970034025400181ce0002001c003000104c60988000807300e4000406580ca0002007c00d001d07ae0068782806b00d400041e99de2000207fc0ff0001016602c800083cf087c00041df84aa00020eec00d050d076e121800083b337bc000419f833e0002092c12500010336066800083ab337c00041d1801a203a0e5c00d1bc107064608000837f00346ed41bd9b7200020ddcd9b000106960d28000836b00345a341b3801a1eba0d8cd79000106be5518000835b00346d641ab960600020d4c00d0f71069e006871e8347177c000419b9dde00020caceb30001064e555800083173ac4000417d9cee00020bbc455000105a600688fc82cb343c000415f9a7200020aec507000105661c1800082af13cc000415389da00020a8c52f0001053e29a8000829b134c000414b801a23e209ec00d11c504ce00688da825f00343da412d801a0562094c00d0dbd049e0068722823f0034394410f801a1caa085c00d11e503f6006872681ef003447b40f588ce0002075c46b000103a600681da81cb11b400040c789e20002060c4a7000102de1ec8000816700344094091801a1bda045c00d11f502160068900810713bc000407d801a386a03dc00d0fd501de006815680cf00340a8406380d624f2026c0290f9d00b60f08ee1018a148403b4023801a239a00fc001001a) (q (ReplayFast.packedGroup 6 0x3c0108128801f007c01b801b001200a400087f311ea08f411f800f0f4900a64ab80050319007e004802300360084000801f0de601ac3a2401f800a23d411f8719017e1bc41de87428037002c07080290142004c00680a90002075c00d80231746071c5e3802108f21df200dc1d70002038405480290016028400b812d00f62e1c0e38b9508f2006c3ba4009805a00c400f800903d6004c00680e901521b745d14009803e0024009800d01d2002c05080a9005f075c5d1402d803e0024005878b014202cc03e80e901521c0400b812d1845007e000801f108600bc383401f800a11e4019801f0046075c02f823f00421c6472f86f8803f00cc016800b006a08f411f8701013e202c00f80ff107100d623c84cb00be147432a86570e02353c2da809f03da07c424f8191030d00ce0598031812200be0118020805b00b440f8809000a397c413402d8f5204f2002c0050025009e2388012804b03ac009402381ca004a00cc481178d004e00c800100460094013814f00261c1c01b803902ae029401a81d700d60ee405581970dea01845d2401380321c1400c875d004e004c02081af1bc5004e0118027004a006401c81d7014a01040d780a9174a004c38c81c5047e2ee2013c00100321df401380190e09009e00c800b004a008c3a8875d0eda00fc378806b0e85009600c811e80471dcc00cc0190016027c4b880230032002c04f80631bc5008e00c800b013e20a200ec1e10181006600c800a8027053c01b81570336140403481e1046202fc03280bd07d625340b683c70025006600e8018803f07840b989f30059006600f813d004a006407984990c42195470e83c500450096085801f803a009400f80191076261426680b515de03cc0b588c30caa08c401381ab1355009e01b80470112380a012c01f003a25b200fc019049602044b04019803200044bc40198032000400d801d806e066c010401b81e618842eb811d136500660008084802b02bc09940138026035406d8cd28027339406f8cdc8023053c034400f8462011a002c153000900360638004801300a43c34007801203d40038772801300240d6800f001a20fa007c0050012003c0968083031a00344ab400f829a066c00783cf001a00441498b38802300240a6819b001e0f3c1fe83f500820254008864d01f6062a008c19b03c20512007c005029a066c00680090022020c033883f1e220adc082805b036e16ca006c0090826003400782f104b5003e556800d80120e1c0068009000a020c0a683bb033605bc0208d2c801b104c004814d025a07740cd83f507fa00f412d4009829a055c0a78076800f03ac01040018002054443b400182620014006800702ca115c00780010be605d46b080e5001205c2000c00f00060004003816503aa004c072842306aa00ba009c00d0e7d003e0de8007122d0036027800d037a001c5bb8131122e00dc003816509fa02e44c48154800309740af81cd0026006c003815f000604b400681bd017200042898b77002a0064028811a800306f4009801b0172356c677800702ca0074072800f01b2000c000835d012600bc6c08e6c803b00dc0038003025a003427e817f16ee1dca00dc005037a13f401b81e502c20842009c1bd09fa00dc25d821101ae05fc00381650006039420e835d0305003e0de803703c209640af8211039a122a006c007001a05f40c08151024a13f401b81990c962c0400781310371003e003800d02fa03a40de8181122d00367088003000e059427e803701ce00241ae80108013001c0b281d905b5001e0988005018e007c00680070076000c0a884fd070e0bec00984b9052e006c0078d9702f2028c02880ad0011006e002800d000e000c1c38013052e09ec0b582a5018e31ac0a3801b00161c646e585bf0ade360c39b401b801a09ec005893d128a2bbc4534013807613f401b808702f210841558110801b001c00184fd006e05ec0ba89cf097a31640918387055e1be400280c701d22bc4402809f1279001e00280c7000e004c00d801d001a05d200ec005018e006c074801e8037000c012802702d6006c025801d0016378c064401b800a001c00980c70036003621284bb0826067c006401b804a04c400280a9000604b400d4027800a0094063842b000604b40de807b1591009600280c7004a06f40988b5e804b04c40028013000e031c181815109fa0414078823902a213f401b8055004e303c6cb80a30049009e0f18aad033d004e00280c702a213f401b8131002602a401381bd16be06046968b0102262e02013c0050c4a04c406385b7003f06f45af4013826206f4009401b818e1c3c4294013800a031c578801b1bc600140638b5f035a13f401b81b1003e004c08a8a2d0422006402a80bb02c5004e001803700660d6c0ea8012803f001401b808702d608f40f981fb00e21cb400587191a7a031408a8033012e05e200dc4fd006e12e40aa825d1ab500660018000802f00a400b8019027609a42eb86051a9a081443d4019803603a200bc0170032006e39f8003029e0ee405f87190452353c5998774803302a409d8067170d005e0148701027609a42eb86051a9a20b200ac0a901d2072c36e800515e2031c5d14011800a060c063812b0195003e0728a60801b00140c180c706050016002825d03cd002600b81c0800f000c1c34005801a) (ReplayFast.packedGroup 4 0x3004a0014004800700021dc2003c00512dd0006004898b00060014003800b013e0034000819312ad000600280070776052c02080010212003a000c003000a000400381590a2e00440e3802b178d0046001800702b200ba006c067000602a40058001099a001c0ac80dd16ee02c4022400780120004003898b001a004400289a8802300141e2800b00da052a006c13d027225b40a1810d146a22bc11e801c800f002400340018012001400089b8800f1dc4002c0230007001c0018005002603d40058009004203f43bc81d7001a1d04008806b0e321c4400a400d80121c0a003c005002603d4004800700421daa003c005002603d40048007004203f2003c0af000a004c07a800903ae169c0b780210dde01ac3a040058002009c003800d0016052c41f800501a6256a002c957000a014c46240158e920672002c005019d003e0028072801b003401086ec801b002c0a5804d004e008405081d7000e003409f80170ed10036005804d0142004c00680a917210026007814b000a002400c806b0046003c0008041035e34b400a80550042043c6ca81268033004c006801b001e0004216808b08f202a409e800b025e028400c401b8002006c005800f027a0284009800d004610b4054801908f20084087401b8046))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21851 : (runProg 6 (evenMask 217) (s21851,get4 s21851 0) p21851).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1.H3 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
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
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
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
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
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
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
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
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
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
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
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
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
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
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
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
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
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
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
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
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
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
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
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
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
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
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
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
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h4 h20 h28 h30 h44 h46 h54 h56 h64 h68 h76 h84 h87 h90 h91 h106 h107 h117 h120
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u87 (R u71 Z321 71) 87)
  have u69 := (R u87 (R u71 Z325 71) 87)
  have u67 := (R u87 (R u71 Z328 71) 87)
  have u79 := (R u87 (R u71 Z330 71) 87)
  have u103 := (R u87 (R u71 Z332 71) 87)
  have u23 := (R u87 Z1129 87)
  have u27 := (R u91 Z1341 91)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u3 := (R u7 (R u4 (R u1 Z89 1) 4) 7)
  have u53 := (R u62 (R u56 (R u54 Z2774 54) 56) 62)
  have u50 := (R u62 (R u56 (R u54 Z2783 54) 56) 62)
  have u38 := (R u62 (R u56 (R u54 Z2786 54) 56) 62)
  have u22 := (R u62 (R u56 (R u54 Z2787 54) 56) 62)
  have good : Claims4 f s21851 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z5200 u22 22) u90 90),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u91 Z1379 91),Z6162,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2497,(R Z7357 u28 28),Z2497,Z2497⟩,Z3696⟩,⟨⟨(R u1 Z396 1),(R (R Z5391 u50 50) u90 90),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1654,Z6424,Z1654,Z1654⟩,⟨(R (R (R Z2872 u103 103) u117 117) u120 120),(R Z7741 u28 28),(R (R (R Z2872 u103 103) u117 117) u120 120),(R (R (R Z2872 u103 103) u117 117) u120 120)⟩,(R Z4199 u22 22)⟩,⟨⟨Z684,(R (R Z5649 u53 53) u117 117),Z684,Z684⟩,⟨(R Z1866 u68 68),Z6628,(R Z1866 u68 68),(R Z1866 u68 68)⟩,(R u126 (R u121 Z3157 121) 126),(R (R (R Z4778 u22 22) u50 50) u76 76)⟩,⟨⟨(R (R (R Z943 u3 3) u23 23) u27 27),(R Z5795 u107 107),(R (R (R Z943 u3 3) u23 23) u27 27),(R (R (R Z943 u3 3) u23 23) u27 27)⟩,⟨(R Z2212 u44 44),(R Z7064 u44 44),(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3430,(R Z4923 u22 22)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R (R (R Z5264 u22 22) u38 38) u53 53) u117 117),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1487,Z6224,Z1487,Z1487⟩,⟨Z2596,(R Z7483 u44 44),Z2596,Z2596⟩,Z3759⟩,⟨⟨Z459,(R (R Z5528 u53 53) u117 117),Z459,Z459⟩,⟨(R u65 Z1703 65),Z6464,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u57 Z2947 57),(R Z7761 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4387 u107 107)⟩,⟨⟨(R u7 Z707 7),(R (R Z5683 u53 53) u117 117),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1954,(R Z6694 u44 44),Z1954,Z1954⟩,Z3243,(R Z4830 u76 76)⟩,⟨⟨(R (R Z1049 u23 23) u53 53),Z5831,(R (R Z1049 u23 23) u53 53),(R (R Z1049 u23 23) u53 53)⟩,⟨Z2325,(R Z7118 u28 28),Z2325,Z2325⟩,Z3471,(R Z4968 u38 38)⟩⟩,⟨⟨⟨(R u20 (R u4 Z160 4) 20),(R (R Z5301 u22 22) u50 50),(R u20 (R u4 Z160 4) 20),(R u20 (R u4 Z160 4) 20)⟩,⟨Z1563,Z6292,Z1563,Z1563⟩,⟨Z2645,(R Z7578 u28 28),Z2645,Z2645⟩,Z3860⟩,⟨⟨(R u4 Z557 4),Z5565,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R Z1764 u106 106),Z6512,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7806,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R Z4595 u107 107)⟩,⟨⟨Z776,(R (R Z5717 u38 38) u107 107),Z776,Z776⟩,⟨(R u7 Z1993 7),Z6893,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3320,(R (R Z4854 u38 38) u76 76)⟩,⟨⟨(R u87 (R u71 Z1158 71) 87),(R (R Z5865 u53 53) u117 117),(R u87 (R u71 Z1158 71) 87),(R u87 (R u71 Z1158 71) 87)⟩,⟨Z2402,Z7165,Z2402,Z2402⟩,Z3570,Z4995⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u72 72),(R Z5358 u90 90),(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨Z1614,(R Z6364 u28 28),Z1614,Z1614⟩,⟨(R u56 (R u20 Z2684 20) 56),(R Z7689 u28 28),(R u56 (R u20 Z2684 20) 56),(R u56 (R u20 Z2684 20) 56)⟩,(R Z3995 u76 76)⟩,⟨⟨Z652,(R (R (R Z5604 u38 38) u53 53) u117 117),Z652,Z652⟩,⟨Z1821,(R Z6566 u28 28),Z1821,Z1821⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z7835,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩,(R Z4739 u76 76)⟩,⟨⟨(R u65 Z843 65),(R (R (R (R Z5757 u53 53) u106 106) u107 107) u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u57 Z2086 57),Z6938,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3375,(R Z4876 u76 76)⟩,⟨⟨(R u121 (R u91 Z1274 91) 121),Z6098,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2463,(R Z7287 u44 44),Z2463,Z2463⟩,Z3632,Z5029⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5225 u22 22) u106 106),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u91 Z1389 91),Z6176,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2503,Z7390,Z2503,Z2503⟩,Z3713⟩,⟨⟨(R u65 Z421 65),(R (R (R Z5399 u53 53) u90 90) u117 117),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1658,Z6432,Z1658,Z1658⟩,⟨(R u56 Z2884 56),(R Z7745 u28 28),(R u56 Z2884 56),(R u56 Z2884 56)⟩,(R Z4227 u22 22)⟩,⟨⟨Z690,(R Z5661 u38 38),Z690,Z690⟩,⟨(R Z1870 u68 68),(R Z6638 u44 44),(R Z1870 u68 68),(R Z1870 u68 68)⟩,(R u126 Z3200 126),(R (R Z4787 u76 76) u90 90)⟩,⟨⟨(R u20 (R u4 Z973 4) 20),(R (R Z5806 u50 50) u107 107),(R u20 (R u4 Z973 4) 20),(R u20 (R u4 Z973 4) 20)⟩,⟨(R (R (R Z2291 u76 76) u106 106) u107 107),(R Z7072 u28 28),(R (R (R Z2291 u76 76) u106 106) u107 107),(R (R (R Z2291 u76 76) u106 106) u107 107)⟩,Z3443,(R (R Z4928 u22 22) u107 107)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R (R Z5273 u22 22) u53 53) u106 106) u117 117),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1497,Z6236,Z1497,Z1497⟩,⟨(R Z2611 u118 118),Z7499,(R Z2611 u118 118),(R Z2611 u118 118)⟩,Z3764⟩,⟨⟨(R (R (R Z489 u76 76) u90 90) u106 106),(R (R Z5542 u106 106) u107 107),(R (R (R Z489 u76 76) u90 90) u106 106),(R (R (R Z489 u76 76) u90 90) u106 106)⟩,⟨Z1739,Z6484,Z1739,Z1739⟩,⟨(R u121 Z2951 121),(R (R Z7765 u28 28) u44 44),(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R Z4431 u106 106)⟩,⟨⟨(R u7 Z716 7),Z5692,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1965,Z6708,Z1965,Z1965⟩,Z3258,(R (R (R Z4834 u53 53) u76 76) u117 117)⟩,⟨⟨(R (R Z1074 u69 69) u117 117),(R Z5838 u50 50),(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨Z2342,(R Z7129 u28 28),Z2342,Z2342⟩,Z3501,(R (R Z4975 u53 53) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z5309 u22 22) u53 53) u117 117),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1578 u23 23) u27 27),Z6308,(R (R Z1578 u23 23) u27 27),(R (R Z1578 u23 23) u27 27)⟩,⟨Z2658,(R Z7589 u28 28),Z2658,Z2658⟩,Z3864⟩,⟨⟨Z620,Z5580,Z620,Z620⟩,⟨Z1782,Z6524,Z1782,Z1782⟩,⟨(R u57 Z3021 57),(R Z7812 u44 44),(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R (R Z4635 u53 53) u117 117)⟩,⟨⟨Z780,(R (R Z5726 u38 38) u50 50),Z780,Z780⟩,⟨Z2030,(R Z6897 u44 44),Z2030,Z2030⟩,Z3328,(R (R Z4860 u76 76) u106 106)⟩,⟨⟨(R u87 (R u71 Z1167 71) 87),Z6040,(R u87 (R u71 Z1167 71) 87),(R u87 (R u71 Z1167 71) 87)⟩,⟨Z2415,Z7175,Z2415,Z2415⟩,Z3595,(R Z5007 u38 38)⟩⟩,⟨⟨⟨(R u7 Z336 7),(R (R Z5368 u38 38) u90 90),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6394,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2695,(R Z7694 u28 28),Z2695,Z2695⟩,(R (R (R Z4035 u53 53) u76 76) u117 117)⟩,⟨⟨Z663,Z5625,Z663,Z663⟩,⟨(R u4 Z1831 4),Z6580,(R u4 Z1831 4),(R u4 Z1831 4)⟩,Z3105,(R Z4743 u76 76)⟩,⟨⟨Z859,(R (R (R Z5764 u53 53) u106 106) u117 117),Z859,Z859⟩,⟨(R u57 Z2099 57),(R Z6972 u28 28),(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3382,(R (R Z4883 u50 50) u76 76)⟩,⟨⟨(R u121 Z1280 121),Z6108,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),Z7299,(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,Z3644,Z5035⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5239 u22 22),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u91 Z1393 91),Z6188,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u57 Z2522 57),(R Z7413 u28 28),(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3722⟩,⟨⟨(R u65 Z428 65),(R (R (R Z5408 u53 53) u90 90) u117 117),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u1 Z1672 1),Z6442,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u56 (R u54 Z2891 54) 56),(R (R Z7750 u28 28) u44 44),(R u56 (R u54 Z2891 54) 56),(R u56 (R u54 Z2891 54) 56)⟩,(R (R Z4275 u90 90) u106 106)⟩,⟨⟨Z695,(R Z5670 u106 106),Z695,Z695⟩,⟨(R (R Z1895 u38 38) u53 53),Z6650,(R (R Z1895 u38 38) u53 53),(R (R Z1895 u38 38) u53 53)⟩,(R u126 Z3206 126),(R (R Z4794 u76 76) u90 90)⟩,⟨⟨(R u20 Z983 20),(R Z5817 u50 50),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨Z2295,(R Z7078 u44 44),Z2295,Z2295⟩,Z3449,(R Z4940 u90 90)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5285 u22 22),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u126 Z1535 126),Z6252,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2620,Z7520,Z2620,Z2620⟩,Z3829⟩,⟨⟨Z493,(R (R (R Z5547 u53 53) u106 106) u117 117),Z493,Z493⟩,⟨Z1751,(R Z6496 u28 28),Z1751,Z1751⟩,⟨(R u121 Z2956 121),(R Z7772 u44 44),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R (R Z4519 u38 38) u107 107)⟩,⟨⟨(R u7 Z723 7),Z5701,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1975 u118 118),Z6885,(R Z1975 u118 118),(R Z1975 u118 118)⟩,(R u126 Z3293 126),(R Z4841 u76 76)⟩,⟨⟨Z1113,(R (R Z5848 u53 53) u117 117),Z1113,Z1113⟩,⟨Z2347,(R (R Z7133 u28 28) u44 44),Z2347,Z2347⟩,Z3519,(R Z4982 u107 107)⟩⟩,⟨⟨⟨(R Z268 u22 22),(R Z5332 u90 90),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R u91 (R u87 Z1584 87) 91),(R Z6336 u44 44),(R u91 (R u87 Z1584 87) 91),(R u91 (R u87 Z1584 87) 91)⟩,⟨Z2663,(R (R Z7593 u28 28) u44 44),Z2663,Z2663⟩,Z3880⟩,⟨⟨Z631,Z5590,Z631,Z631⟩,⟨(R Z1791 u3 3),Z6532,(R Z1791 u3 3),(R Z1791 u3 3)⟩,⟨(R u121 Z3045 121),(R Z7823 u44 44),(R u121 Z3045 121),(R u121 Z3045 121)⟩,Z4667⟩,⟨⟨(R (R (R Z805 u72 72) u76 76) u79 79),(R Z5736 u38 38),(R (R (R Z805 u72 72) u76 76) u79 79),(R (R (R Z805 u72 72) u76 76) u79 79)⟩,⟨(R Z2052 u38 38),Z6905,(R Z2052 u38 38),(R Z2052 u38 38)⟩,Z3341,(R (R (R (R Z4864 u53 53) u76 76) u106 106) u117 117)⟩,⟨⟨(R u87 (R u71 Z1174 71) 87),Z6056,(R u87 (R u71 Z1174 71) 87),(R u87 (R u71 Z1174 71) 87)⟩,⟨Z2427,(R Z7198 u44 44),Z2427,Z2427⟩,Z3611,(R Z5016 u106 106)⟩⟩,⟨⟨⟨(R u7 (R u4 Z340 4) 7),(R (R (R Z5376 u50 50) u90 90) u106 106),(R u7 (R u4 Z340 4) 7),(R u7 (R u4 Z340 4) 7)⟩,⟨Z1642,Z6406,Z1642,Z1642⟩,⟨(R (R Z2715 u84 84) u120 120),(R Z7714 u44 44),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,Z4067⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z5632 u50 50),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1846,Z6596,Z1846,Z1846⟩,Z3117,(R (R (R Z4747 u53 53) u76 76) u117 117)⟩,⟨⟨Z909,(R (R (R (R Z5775 u50 50) u53 53) u106 106) u117 117),Z909,Z909⟩,⟨(R u121 Z2128 121),(R Z7032 u44 44),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3388,(R (R Z4889 u50 50) u76 76)⟩,⟨⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z6118,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2485,Z7332,Z2485,Z2485⟩,Z3651,(R (R (R Z5043 u50 50) u53 53) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z5248 u22 22) u106 106),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1461,Z6200,Z1461,Z1461⟩,⟨(R u121 Z2548 121),(R Z7452 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3741⟩,⟨⟨Z440,Z5513,Z440,Z440⟩,⟨(R u65 Z1695 65),Z6450,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u57 Z2940 57),(R Z7754 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R Z4311 u90 90)⟩,⟨⟨Z701,(R (R (R Z5676 u53 53) u107 107) u117 117),Z701,Z701⟩,⟨(R (R (R Z1920 u69 69) u103 103) u117 117),Z6680,(R (R (R Z1920 u69 69) u103 103) u117 117),(R (R (R Z1920 u69 69) u103 103) u117 117)⟩,Z3231,(R (R (R Z4822 u53 53) u76 76) u117 117)⟩,⟨⟨Z1023,(R (R (R Z5824 u50 50) u53 53) u117 117),Z1023,Z1023⟩,⟨(R (R Z2319 u46 46) u61 61),Z7093,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3456,(R Z4947 u90 90)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5292 u22 22) u50 50),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u126 Z1546 126),Z6272,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2634,(R Z7529 u28 28),Z2634,Z2634⟩,Z3840⟩,⟨⟨(R (R (R (R Z541 u67 67) u76 76) u79 79) u107 107),Z5559,(R (R (R (R Z541 u67 67) u76 76) u79 79) u107 107),(R (R (R (R Z541 u67 67) u76 76) u79 79) u107 107)⟩,⟨(R Z1760 u106 106),Z6504,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u121 Z2961 121),Z7798,(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R (R (R Z4575 u53 53) u106 106) u117 117)⟩,⟨⟨Z768,(R (R (R Z5711 u38 38) u50 50) u106 106),Z768,Z768⟩,⟨(R u7 Z1986 7),Z6889,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u126 Z3306 126),(R (R (R Z4850 u38 38) u76 76) u107 107)⟩,⟨⟨(R Z1125 u118 118),(R Z5856 u50 50),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u126 Z2388 126),Z7143,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3563,Z4990⟩⟩,⟨⟨⟨Z291,(R (R (R Z5348 u53 53) u90 90) u117 117),Z291,Z291⟩,⟨(R u91 Z1592 91),Z6352,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u56 Z2671 56),Z7632,(R u56 Z2671 56),(R u56 Z2671 56)⟩,Z3885⟩,⟨⟨(R (R Z646 u69 69) u79 79),(R (R Z5598 u38 38) u106 106),(R (R Z646 u69 69) u79 79),(R (R Z646 u69 69) u79 79)⟩,⟨(R (R (R Z1816 u67 67) u103 103) u107 107),(R (R Z6554 u28 28) u44 44),(R (R (R Z1816 u67 67) u103 103) u107 107),(R (R (R Z1816 u67 67) u103 103) u107 107)⟩,⟨(R u121 (R u91 Z3057 91) 121),(R Z7828 u44 44),(R u121 (R u91 Z3057 91) 121),(R u121 (R u91 Z3057 91) 121)⟩,(R (R Z4715 u53 53) u117 117)⟩,⟨⟨(R (R Z810 u72 72) u76 76),(R (R Z5741 u38 38) u50 50),(R (R Z810 u72 72) u76 76),(R (R Z810 u72 72) u76 76)⟩,⟨(R (R (R Z2079 u72 72) u103 103) u120 120),Z6925,(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120)⟩,Z3355,(R (R Z4869 u76 76) u107 107)⟩,⟨⟨(R u87 Z1210 87),Z6068,(R u87 Z1210 87),(R u87 Z1210 87)⟩,⟨(R (R Z2451 u79 79) u103 103),(R (R Z7253 u28 28) u44 44),(R (R Z2451 u79 79) u103 103),(R (R Z2451 u79 79) u103 103)⟩,Z3616,(R Z5022 u107 107)⟩⟩,⟨⟨⟨Z387,(R (R Z5382 u90 90) u107 107),Z387,Z387⟩,⟨Z1649,Z6416,Z1649,Z1649⟩,⟨(R u56 Z2830 56),Z7732,(R u56 Z2830 56),(R u56 Z2830 56)⟩,Z4091⟩,⟨⟨Z680,(R (R (R Z5639 u50 50) u53 53) u117 117),Z680,Z680⟩,⟨Z1852,(R Z6614 u44 44),Z1852,Z1852⟩,Z3121,(R (R (R Z4773 u22 22) u38 38) u76 76)⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R (R Z5785 u53 53) u106 106) u117 117),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R (R Z2161 u46 46) u58 58),Z7051,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3422,(R Z4897 u76 76)⟩,⟨⟨(R u91 Z1372 91),(R Z6130 u28 28),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2490,Z7342,Z2490,Z2490⟩,Z3670,(R (R Z5053 u53 53) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5203 u22 22) u90 90),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u91 Z1384 91),Z6164,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2498,(R Z7360 u28 28),Z2498,Z2498⟩,Z3707⟩,⟨⟨(R u1 Z398 1),(R Z5392 u90 90),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1655,Z6426,Z1655,Z1655⟩,⟨(R u56 (R u54 Z2879 54) 56),(R Z7742 u28 28),(R u56 (R u54 Z2879 54) 56),(R u56 (R u54 Z2879 54) 56)⟩,(R Z4203 u22 22)⟩,⟨⟨Z686,(R (R Z5653 u38 38) u106 106),Z686,Z686⟩,⟨(R Z1867 u68 68),Z6632,(R Z1867 u68 68),(R Z1867 u68 68)⟩,(R u126 Z3195 126),(R (R Z4779 u22 22) u76 76)⟩,⟨⟨(R u91 Z958 91),(R (R Z5796 u50 50) u107 107),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z2285,Z7068,Z2285,Z2285⟩,Z3433,(R Z4924 u22 22)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R (R Z5268 u22 22) u106 106) u107 107),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1490,Z6226,Z1490,Z1490⟩,⟨Z2602,Z7490,Z2602,Z2602⟩,Z3760⟩,⟨⟨Z461,(R Z5534 u38 38),Z461,Z461⟩,⟨(R u65 Z1704 65),Z6468,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7762 u28 28),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,Z4391⟩,⟨⟨(R u7 Z710 7),Z5686,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1957,(R Z6698 u44 44),Z1957,Z1957⟩,Z3244,(R Z4831 u76 76)⟩,⟨⟨(R u87 Z1051 87),(R (R Z5833 u53 53) u117 117),(R u87 Z1051 87),(R u87 Z1051 87)⟩,⟨Z2332,(R Z7124 u44 44),Z2332,Z2332⟩,Z3472,Z4971⟩⟩,⟨⟨⟨(R u20 (R u4 Z161 4) 20),(R (R Z5302 u22 22) u50 50),(R u20 (R u4 Z161 4) 20),(R u20 (R u4 Z161 4) 20)⟩,⟨Z1569,Z6296,Z1569,Z1569⟩,⟨Z2646,(R Z7584 u44 44),Z2646,Z2646⟩,Z3861⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R (R Z5568 u53 53) u117 117),(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨Z1765,Z6514,Z1765,Z1765⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7808 u44 44),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R (R (R Z4607 u53 53) u107 107) u117 117)⟩,⟨⟨Z777,(R (R (R Z5719 u38 38) u50 50) u107 107),Z777,Z777⟩,⟨(R u7 Z1995 7),Z6894,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3321,(R (R (R (R Z4855 u38 38) u53 53) u76 76) u117 117)⟩,⟨⟨(R u87 (R u71 Z1161 71) 87),(R (R Z5871 u53 53) u117 117),(R u87 (R u71 Z1161 71) 87),(R u87 (R u71 Z1161 71) 87)⟩,⟨Z2404,(R Z7167 u44 44),Z2404,Z2404⟩,Z3589,Z4997⟩⟩,⟨⟨⟨(R u7 Z304 7),(R (R (R Z5359 u53 53) u90 90) u117 117),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6368,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u56 (R u20 Z2685 20) 56),(R Z7690 u28 28),(R u56 (R u20 Z2685 20) 56),(R u56 (R u20 Z2685 20) 56)⟩,(R (R Z4007 u38 38) u76 76)⟩,⟨⟨Z653,(R (R (R Z5613 u53 53) u106 106) u117 117),Z653,Z653⟩,⟨(R u4 Z1822 4),(R Z6568 u28 28),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R Z7844 u44 44),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩,(R (R Z4740 u38 38) u76 76)⟩,⟨⟨(R u65 Z845 65),(R (R Z5760 u106 106) u107 107),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u57 Z2089 57),Z6939,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3376,(R (R Z4877 u50 50) u76 76)⟩,⟨⟨(R u121 (R u91 Z1276 91) 121),Z6100,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z7294,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,Z3633,(R Z5030 u50 50)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z5229 u22 22) u50 50),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u91 Z1390 91),Z6180,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2504,(R Z7393 u44 44),Z2504,Z2504⟩,Z3715⟩,⟨⟨(R u65 Z422 65),(R (R Z5403 u50 50) u90 90),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1659,(R Z6434 u44 44),Z1659,Z1659⟩,⟨(R u56 Z2885 56),(R Z7747 u28 28),(R u56 Z2885 56),(R u56 Z2885 56)⟩,(R (R (R Z4239 u22 22) u53 53) u117 117)⟩,⟨⟨Z691,(R Z5664 u106 106),Z691,Z691⟩,⟨Z1871,(R Z6640 u44 44),Z1871,Z1871⟩,(R u126 Z3202 126),(R (R (R Z4790 u76 76) u90 90) u107 107)⟩,⟨⟨(R u20 (R u4 Z976 4) 20),(R (R (R Z5807 u53 53) u107 107) u117 117),(R u20 (R u4 Z976 4) 20),(R u20 (R u4 Z976 4) 20)⟩,⟨(R (R (R Z2292 u76 76) u106 106) u107 107),Z7074,(R (R (R Z2292 u76 76) u106 106) u107 107),(R (R (R Z2292 u76 76) u106 106) u107 107)⟩,Z3445,(R (R Z4931 u22 22) u50 50)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5277 u22 22) u107 107),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1498,Z6240,Z1498,Z1498⟩,⟨(R Z2612 u118 118),Z7500,(R Z2612 u118 118),(R Z2612 u118 118)⟩,Z3787⟩,⟨⟨(R (R (R Z490 u76 76) u90 90) u106 106),(R Z5543 u106 106),(R (R (R Z490 u76 76) u90 90) u106 106),(R (R (R Z490 u76 76) u90 90) u106 106)⟩,⟨Z1741,Z6488,Z1741,Z1741⟩,⟨(R u121 Z2953 121),(R Z7766 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩,Z4439⟩,⟨⟨(R u7 Z719 7),(R (R (R Z5694 u50 50) u53 53) u117 117),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1968,Z6710,Z1968,Z1968⟩,Z3259,(R Z4837 u76 76)⟩,⟨⟨Z1103,(R (R (R Z5839 u50 50) u53 53) u117 117),Z1103,Z1103⟩,⟨Z2344,(R Z7130 u28 28),Z2344,Z2344⟩,Z3503,Z4978⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5328 u90 90),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1579 u23 23) u27 27),(R Z6310 u28 28),(R (R Z1579 u23 23) u27 27),(R (R Z1579 u23 23) u27 27)⟩,⟨Z2660,(R Z7590 u28 28),Z2660,Z2660⟩,Z3866⟩,⟨⟨Z621,(R (R Z5582 u53 53) u117 117),Z621,Z621⟩,⟨(R Z1787 u3 3),Z6526,(R Z1787 u3 3),(R Z1787 u3 3)⟩,⟨(R u57 Z3029 57),(R Z7813 u44 44),(R u57 Z3029 57),(R u57 Z3029 57)⟩,Z4643⟩,⟨⟨Z782,(R Z5727 u38 38),Z782,Z782⟩,⟨(R u56 Z2038 56),Z6898,(R u56 Z2038 56),(R u56 Z2038 56)⟩,Z3333,(R (R Z4861 u76 76) u106 106)⟩,⟨⟨(R u87 (R u71 Z1169 71) 87),Z6044,(R u87 (R u71 Z1169 71) 87),(R u87 (R u71 Z1169 71) 87)⟩,⟨Z2417,Z7189,Z2417,Z2417⟩,Z3596,(R (R Z5012 u106 106) u107 107)⟩⟩,⟨⟨⟨(R u7 Z337 7),(R (R (R (R Z5369 u38 38) u53 53) u90 90) u117 117),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1637,Z6398,Z1637,Z1637⟩,⟨Z2700,(R Z7695 u28 28),Z2700,Z2700⟩,(R Z4043 u76 76)⟩,⟨⟨(R Z673 u30 30),(R Z5626 u50 50),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R u4 Z1834 4),Z6582,(R u4 Z1834 4),(R u4 Z1834 4)⟩,Z3114,(R Z4744 u76 76)⟩,⟨⟨Z864,(R Z5766 u106 106),Z864,Z864⟩,⟨(R u57 Z2100 57),Z6976,(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3384,(R Z4884 u76 76)⟩,⟨⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z6110,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2481,Z7300,Z2481,Z2481⟩,Z3645,(R Z5036 u50 50)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5241 u22 22) u50 50),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u91 Z1427 91),Z6190,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u121 Z2535 121),Z7421,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3733⟩,⟨⟨(R u65 Z430 65),(R (R (R Z5413 u53 53) u90 90) u117 117),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u65 Z1689 65),Z6444,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u56 (R u54 Z2894 54) 56),(R Z7751 u28 28),(R u56 (R u54 Z2894 54) 56),(R u56 (R u54 Z2894 54) 56)⟩,(R Z4283 u90 90)⟩,⟨⟨Z696,(R Z5671 u106 106),Z696,Z696⟩,⟨(R Z1897 u53 53),Z6652,(R Z1897 u53 53),(R Z1897 u53 53)⟩,(R u126 Z3209 126),(R (R (R (R Z4795 u53 53) u76 76) u90 90) u117 117)⟩,⟨⟨(R u20 (R u4 Z986 4) 20),(R (R Z5819 u53 53) u117 117),(R u20 (R u4 Z986 4) 20),(R u20 (R u4 Z986 4) 20)⟩,⟨Z2310,Z7080,Z2310,Z2310⟩,Z3451,(R (R Z4941 u38 38) u90 90)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5286 u22 22) u50 50),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u126 Z1536 126),(R Z6256 u28 28),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2623,Z7521,Z2623,Z2623⟩,Z3830⟩,⟨⟨(R (R Z514 u3 3) u27 27),(R Z5550 u106 106),(R (R Z514 u3 3) u27 27),(R (R Z514 u3 3) u27 27)⟩,⟨Z1754,Z6498,Z1754,Z1754⟩,⟨(R u121 Z2957 121),(R Z7778 u44 44),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R (R (R Z4539 u38 38) u53 53) u117 117)⟩,⟨⟨(R u7 Z725 7),(R (R Z5703 u53 53) u117 117),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1976 u118 118),Z6886,(R Z1976 u118 118),(R Z1976 u118 118)⟩,(R u126 Z3294 126),(R (R (R Z4845 u53 53) u76 76) u117 117)⟩,⟨⟨Z1114,(R (R Z5849 u53 53) u117 117),Z1114,Z1114⟩,⟨(R u126 Z2377 126),(R Z7134 u28 28),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3521,Z4983⟩⟩,⟨⟨⟨(R Z269 u38 38),(R (R (R Z5336 u53 53) u90 90) u117 117),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u91 Z1586 91),Z6344,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2664,(R Z7594 u28 28),Z2664,Z2664⟩,Z3881⟩,⟨⟨Z632,Z5591,Z632,Z632⟩,⟨(R (R (R Z1813 u67 67) u103 103) u107 107),(R Z6538 u28 28),(R (R (R Z1813 u67 67) u103 103) u107 107),(R (R (R Z1813 u67 67) u103 103) u107 107)⟩,⟨(R u121 Z3046 121),Z7824,(R u121 Z3046 121),(R u121 Z3046 121)⟩,Z4671⟩,⟨⟨(R (R (R Z806 u72 72) u76 76) u79 79),(R Z5737 u38 38),(R (R (R Z806 u72 72) u76 76) u79 79),(R (R (R Z806 u72 72) u76 76) u79 79)⟩,⟨Z2067,Z6920,Z2067,Z2067⟩,Z3351,(R (R Z4866 u76 76) u106 106)⟩,⟨⟨(R u87 (R u71 Z1175 71) 87),Z6058,(R u87 (R u71 Z1175 71) 87),(R u87 (R u71 Z1175 71) 87)⟩,⟨Z2430,Z7200,Z2430,Z2430⟩,Z3613,(R (R (R Z5017 u53 53) u106 106) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u4 Z341 4) 7),(R (R Z5377 u90 90) u106 106),(R u7 (R u4 Z341 4) 7),(R u7 (R u4 Z341 4) 7)⟩,⟨Z1643,Z6408,Z1643,Z1643⟩,⟨(R (R Z2717 u84 84) u120 120),Z7716,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,Z4071⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z5634 u53 53) u117 117),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1847,Z6600,Z1847,Z1847⟩,Z3118,(R Z4750 u76 76)⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z5778 u50 50) u106 106),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R (R Z2131 u106 106) u107 107),Z7042,(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,Z3390,(R (R (R (R Z4890 u50 50) u53 53) u76 76) u117 117)⟩,⟨⟨(R u91 Z1368 91),Z6120,(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2486,Z7334,Z2486,Z2486⟩,Z3661,(R Z5046 u50 50)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z5253 u22 22),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z1470 u30 30) u61 61),Z6214,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R Z2556 u117 117),Z7469,(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3754⟩,⟨⟨Z452,(R Z5522 u106 106),Z452,Z452⟩,⟨(R u65 Z1698 65),Z6452,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u57 Z2941 57),(R Z7757 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z4371⟩,⟨⟨Z702,(R Z5679 u107 107),Z702,Z702⟩,⟨(R (R (R Z1921 u69 69) u103 103) u117 117),Z6682,(R (R (R Z1921 u69 69) u103 103) u117 117),(R (R (R Z1921 u69 69) u103 103) u117 117)⟩,(R (R Z3232 u61 61) u64 64),(R Z4825 u76 76)⟩,⟨⟨(R (R Z1044 u22 22) u23 23),(R Z5826 u50 50),(R (R Z1044 u22 22) u23 23),(R (R Z1044 u22 22) u23 23)⟩,⟨(R (R Z2320 u46 46) u61 61),Z7096,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3458,(R (R (R Z4948 u53 53) u90 90) u117 117)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z5294 u22 22) u53 53) u117 117),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1547 u90 90),(R Z6280 u44 44),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨Z2635,(R Z7530 u28 28),Z2635,Z2635⟩,Z3854⟩,⟨⟨Z547,(R Z5560 u50 50),Z547,Z547⟩,⟨Z1761,Z6506,Z1761,Z1761⟩,⟨(R u121 Z2962 121),(R Z7799 u44 44),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4583 u106 106)⟩,⟨⟨Z770,(R (R Z5712 u38 38) u106 106),Z770,Z770⟩,⟨(R u7 Z1987 7),Z6890,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R Z3315 u120 120),(R (R Z4851 u38 38) u76 76)⟩,⟨⟨(R Z1126 u118 118),(R (R (R Z5858 u50 50) u53 53) u117 117),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u126 Z2390 126),Z7153,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3564,(R Z4991 u38 38)⟩⟩,⟨⟨⟨Z293,(R (R Z5352 u38 38) u90 90),Z293,Z293⟩,⟨(R u87 Z1594 87),Z6358,(R u87 Z1594 87),(R u87 Z1594 87)⟩,⟨(R u56 Z2672 56),(R Z7633 u28 28),(R u56 Z2672 56),(R u56 Z2672 56)⟩,Z3886⟩,⟨⟨(R (R Z647 u69 69) u79 79),(R Z5601 u38 38),(R (R Z647 u69 69) u79 79),(R (R Z647 u69 69) u79 79)⟩,⟨(R (R (R Z1817 u67 67) u103 103) u107 107),(R Z6560 u28 28),(R (R (R Z1817 u67 67) u103 103) u107 107),(R (R (R Z1817 u67 67) u103 103) u107 107)⟩,⟨(R u121 (R u91 Z3059 91) 121),(R Z7829 u44 44),(R u121 (R u91 Z3059 91) 121),(R u121 (R u91 Z3059 91) 121)⟩,(R (R Z4719 u53 53) u117 117)⟩,⟨⟨Z811,(R (R Z5742 u38 38) u50 50),Z811,Z811⟩,⟨(R (R (R Z2080 u72 72) u103 103) u120 120),(R Z6928 u44 44),(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120)⟩,Z3359,(R (R (R Z4870 u50 50) u76 76) u107 107)⟩,⟨⟨(R (R (R Z1234 u72 72) u84 84) u120 120),Z6076,(R (R (R Z1234 u72 72) u84 84) u120 120),(R (R (R Z1234 u72 72) u84 84) u120 120)⟩,⟨(R (R (R Z2452 u79 79) u103 103) u107 107),(R Z7255 u28 28),(R (R (R Z2452 u79 79) u103 103) u107 107),(R (R (R Z2452 u79 79) u103 103) u107 107)⟩,Z3618,(R (R Z5023 u50 50) u107 107)⟩⟩,⟨⟨⟨(R u1 Z389 1),(R (R (R Z5384 u50 50) u90 90) u107 107),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1650,Z6418,Z1650,Z1650⟩,⟨(R u56 Z2831 56),(R Z7736 u28 28),(R u56 Z2831 56),(R u56 Z2831 56)⟩,(R (R Z4107 u53 53) u117 117)⟩,⟨⟨Z681,(R Z5642 u50 50),Z681,Z681⟩,⟨Z1855,(R Z6616 u44 44),Z1855,Z1855⟩,Z3123,(R (R (R Z4774 u22 22) u76 76) u106 106)⟩,⟨⟨(R Z915 u90 90),(R Z5789 u107 107),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),(R Z7058 u28 28),(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,Z3424,(R (R (R Z4899 u53 53) u76 76) u117 117)⟩,⟨⟨(R u91 Z1373 91),(R Z6132 u28 28),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2491,(R Z7343 u28 28),Z2491,Z2491⟩,Z3689,(R (R Z5196 u22 22) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R (R Z5204 u22 22) u53 53) u90 90) u117 117),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u91 Z1386 91),Z6172,(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨Z2499,Z7372,Z2499,Z2499⟩,Z3708⟩,⟨⟨(R u65 Z415 65),(R (R (R Z5393 u53 53) u90 90) u117 117),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1656,Z6428,Z1656,Z1656⟩,⟨(R u56 (R u54 Z2881 54) 56),(R Z7743 u28 28),(R u56 (R u54 Z2881 54) 56),(R u56 (R u54 Z2881 54) 56)⟩,(R (R Z4215 u22 22) u106 106)⟩,⟨⟨Z687,(R Z5658 u38 38),Z687,Z687⟩,⟨(R Z1868 u68 68),Z6634,(R Z1868 u68 68),(R Z1868 u68 68)⟩,(R u126 Z3198 126),(R (R (R (R Z4780 u22 22) u53 53) u76 76) u117 117)⟩,⟨⟨(R u91 (R u87 Z961 87) 91),(R (R (R Z5798 u53 53) u107 107) u117 117),(R u91 (R u87 Z961 87) 91),(R u91 (R u87 Z961 87) 91)⟩,⟨(R (R Z2289 u106 106) u107 107),Z7069,(R (R Z2289 u106 106) u107 107),(R (R Z2289 u106 106) u107 107)⟩,Z3439,(R Z4925 u22 22)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z5269 u22 22) u106 106),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1495,Z6228,Z1495,Z1495⟩,⟨(R Z2607 u118 118),(R Z7491 u28 28),(R Z2607 u118 118),(R Z2607 u118 118)⟩,Z3762⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R Z5536 u38 38) u50 50),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1712,Z6472,Z1712,Z1712⟩,⟨(R u121 Z2949 121),(R (R Z7763 u28 28) u44 44),(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R (R Z4407 u53 53) u117 117)⟩,⟨⟨(R u7 Z713 7),Z5688,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1959,(R Z6700 u44 44),Z1959,Z1959⟩,Z3247,(R (R Z4832 u50 50) u76 76)⟩,⟨⟨Z1054,(R (R Z5834 u53 53) u117 117),Z1054,Z1054⟩,⟨Z2334,Z7126,Z2334,Z2334⟩,Z3475,(R Z4973 u50 50)⟩⟩,⟨⟨⟨(R u4 (R Z163 u3 3) 4),(R (R (R Z5303 u22 22) u53 53) u117 117),(R u4 (R Z163 u3 3) 4),(R u4 (R Z163 u3 3) 4)⟩,⟨(R (R Z1574 u23 23) u27 27),Z6300,(R (R Z1574 u23 23) u27 27),(R (R Z1574 u23 23) u27 27)⟩,⟨Z2647,Z7586,Z2647,Z2647⟩,Z3862⟩,⟨⟨Z599,(R (R (R Z5573 u50 50) u53 53) u117 117),Z599,Z599⟩,⟨Z1773,Z6516,Z1773,Z1773⟩,⟨(R u57 Z3019 57),Z7809,(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R Z4619 u107 107)⟩,⟨⟨Z778,(R (R (R (R Z5721 u38 38) u53 53) u107 107) u117 117),Z778,Z778⟩,⟨(R u7 Z1996 7),Z6895,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3322,(R (R Z4858 u38 38) u76 76)⟩,⟨⟨(R u87 (R u71 Z1163 71) 87),Z6030,(R u87 (R u71 Z1163 71) 87),(R u87 (R u71 Z1163 71) 87)⟩,⟨Z2407,(R Z7168 u44 44),Z2407,Z2407⟩,Z3591,(R (R Z4998 u53 53) u117 117)⟩⟩,⟨⟨⟨(R (R u7 (R Z317 u3 3) 7) u23 23),(R Z5362 u90 90),(R (R u7 (R Z317 u3 3) 7) u23 23),(R (R u7 (R Z317 u3 3) 7) u23 23)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z6382,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u20 Z2686 20),(R Z7692 u28 28),(R u20 Z2686 20),(R u20 Z2686 20)⟩,(R (R Z4011 u76 76) u106 106)⟩,⟨⟨Z654,(R Z5617 u107 107),Z654,Z654⟩,⟨(R u4 Z1825 4),Z6572,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),Z7846,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩,(R (R Z4741 u76 76) u106 106)⟩,⟨⟨(R u65 Z847 65),(R (R Z5762 u50 50) u106 106),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u57 Z2091 57),(R Z6942 u44 44),(R u57 Z2091 57),(R u57 Z2091 57)⟩,Z3378,(R (R (R Z4879 u53 53) u76 76) u117 117)⟩,⟨⟨(R u121 (R u91 Z1277 91) 121),Z6102,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z7295,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,Z3635,(R (R Z5032 u53 53) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z5231 u22 22) u53 53) u117 117),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u91 Z1391 91),Z6182,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2506,Z7398,Z2506,Z2506⟩,Z3716⟩,⟨⟨(R u65 Z424 65),(R (R (R (R Z5404 u50 50) u53 53) u90 90) u117 117),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u1 Z1663 1),(R Z6436 u44 44),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u56 Z2888 56),(R Z7748 u28 28),(R u56 Z2888 56),(R u56 Z2888 56)⟩,(R Z4251 u22 22)⟩,⟨⟨Z692,(R Z5667 u106 106),Z692,Z692⟩,⟨(R Z1893 u38 38),Z6644,(R Z1893 u38 38),(R Z1893 u38 38)⟩,(R u126 Z3203 126),(R (R Z4791 u76 76) u90 90)⟩,⟨⟨(R u20 (R u4 Z980 4) 20),(R (R (R Z5812 u53 53) u107 107) u117 117),(R u20 (R u4 Z980 4) 20),(R u20 (R u4 Z980 4) 20)⟩,⟨(R (R Z2293 u76 76) u107 107),Z7075,(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,Z3446,(R Z4932 u22 22)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z5279 u22 22) u50 50) u107 107),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1499,Z6244,Z1499,Z1499⟩,⟨Z2613,(R Z7512 u28 28),Z2613,Z2613⟩,Z3789⟩,⟨⟨(R (R Z491 u90 90) u106 106),(R (R Z5545 u50 50) u106 106),(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,⟨Z1744,Z6492,Z1744,Z1744⟩,⟨(R u121 Z2954 121),(R Z7767 u28 28),(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R (R Z4455 u53 53) u117 117)⟩,⟨⟨(R u7 Z720 7),(R Z5696 u50 50),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1971 u118 118),Z6712,(R Z1971 u118 118),(R Z1971 u118 118)⟩,Z3260,(R (R Z4838 u38 38) u76 76)⟩,⟨⟨Z1105,(R Z5842 u50 50),Z1105,Z1105⟩,⟨Z2345,(R Z7131 u28 28),Z2345,Z2345⟩,Z3505,Z4979⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z5330 u90 90) u106 106),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u91 Z1580 91),Z6316,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2661,(R Z7591 u28 28),Z2661,Z2661⟩,Z3868⟩,⟨⟨Z623,(R (R Z5583 u53 53) u117 117),Z623,Z623⟩,⟨(R Z1788 u3 3),Z6528,(R Z1788 u3 3),(R Z1788 u3 3)⟩,⟨(R u57 Z3030 57),(R Z7814 u44 44),(R u57 Z3030 57),(R u57 Z3030 57)⟩,Z4647⟩,⟨⟨Z783,(R (R (R Z5728 u38 38) u53 53) u117 117),Z783,Z783⟩,⟨(R u56 Z2047 56),Z6899,(R u56 Z2047 56),(R u56 Z2047 56)⟩,Z3335,(R (R (R Z4862 u50 50) u76 76) u106 106)⟩,⟨⟨(R u87 (R u71 Z1171 71) 87),Z6050,(R u87 (R u71 Z1171 71) 87),(R u87 (R u71 Z1171 71) 87)⟩,⟨Z2418,Z7191,Z2418,Z2418⟩,Z3606,(R Z5013 u106 106)⟩⟩,⟨⟨⟨(R u7 Z338 7),(R (R Z5371 u38 38) u90 90),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1638,Z6400,Z1638,Z1638⟩,⟨Z2706,(R Z7696 u28 28),Z2706,Z2706⟩,(R Z4055 u22 22)⟩,⟨⟨(R Z674 u46 46),(R (R Z5628 u53 53) u117 117),(R Z674 u46 46),(R Z674 u46 46)⟩,⟨(R u4 Z1837 4),Z6584,(R u4 Z1837 4),(R u4 Z1837 4)⟩,Z3115,(R (R Z4745 u50 50) u76 76)⟩,⟨⟨(R u20 Z866 20),(R (R (R Z5770 u53 53) u106 106) u117 117),(R u20 Z866 20),(R u20 Z866 20)⟩,⟨(R u57 Z2102 57),(R Z6996 u28 28),(R u57 Z2102 57),(R u57 Z2102 57)⟩,Z3385,(R (R (R Z4885 u53 53) u76 76) u117 117)⟩,⟨⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z6112,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2482,(R Z7303 u44 44),Z2482,Z2482⟩,Z3647,(R (R Z5038 u53 53) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5242 u22 22),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z6192,(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R u121 Z2541 121),(R Z7448 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3735⟩,⟨⟨(R u65 Z431 65),(R (R (R Z5414 u53 53) u90 90) u117 117),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u65 Z1692 65),Z6446,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u56 Z2897 56),(R Z7752 u28 28),(R u56 Z2897 56),(R u56 Z2897 56)⟩,(R (R (R Z4299 u53 53) u90 90) u117 117)⟩,⟨⟨Z699,(R Z5672 u107 107),Z699,Z699⟩,⟨Z1902,Z6664,Z1902,Z1902⟩,(R u126 (R Z3210 u118 118) 126),(R (R Z4798 u76 76) u90 90)⟩,⟨⟨(R u20 (R u4 Z989 4) 20),Z5821,(R u20 (R u4 Z989 4) 20),(R u20 (R u4 Z989 4) 20)⟩,⟨(R (R Z2316 u46 46) u61 61),Z7081,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3452,(R Z4944 u90 90)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z5288 u22 22) u53 53) u117 117),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u126 Z1541 126),Z6260,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2625,(R Z7526 u28 28),Z2625,Z2625⟩,Z3833⟩,⟨⟨(R Z515 u3 3),(R Z5551 u107 107),(R Z515 u3 3),(R Z515 u3 3)⟩,⟨Z1757,Z6500,Z1757,Z1757⟩,⟨(R u121 Z2958 121),(R Z7791 u44 44),(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R (R Z4555 u106 106) u107 107)⟩,⟨⟨Z758,(R (R Z5704 u53 53) u117 117),Z758,Z758⟩,⟨(R u7 Z1981 7),Z6887,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u126 Z3302 126),(R Z4848 u76 76)⟩,⟨⟨Z1119,(R (R (R Z5853 u50 50) u53 53) u117 117),Z1119,Z1119⟩,⟨(R u126 Z2382 126),(R Z7135 u28 28),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3522,(R Z4985 u50 50)⟩⟩,⟨⟨⟨(R (R Z270 u22 22) u38 38),(R Z5340 u90 90),(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨(R u87 Z1588 87),Z6348,(R u87 Z1588 87),(R u87 Z1588 87)⟩,⟨Z2665,(R Z7595 u28 28),Z2665,Z2665⟩,Z3882⟩,⟨⟨Z635,Z5593,Z635,Z635⟩,⟨(R (R Z1814 u67 67) u103 103),(R Z6550 u28 28),(R (R Z1814 u67 67) u103 103),(R (R Z1814 u67 67) u103 103)⟩,⟨(R u121 (R u91 Z3048 91) 121),Z7825,(R u121 (R u91 Z3048 91) 121),(R u121 (R u91 Z3048 91) 121)⟩,(R (R (R Z4679 u50 50) u53 53) u117 117)⟩,⟨⟨(R (R Z808 u72 72) u79 79),(R (R Z5738 u38 38) u50 50),(R (R Z808 u72 72) u79 79),(R (R Z808 u72 72) u79 79)⟩,⟨(R (R Z2077 u103 103) u120 120),(R Z6922 u28 28),(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,Z3352,(R (R Z4867 u76 76) u106 106)⟩,⟨⟨Z1182,Z6060,Z1182,Z1182⟩,⟨(R (R (R Z2449 u79 79) u103 103) u107 107),(R Z7217 u28 28),(R (R (R Z2449 u79 79) u103 103) u107 107),(R (R (R Z2449 u79 79) u103 103) u107 107)⟩,Z3614,(R Z5020 u106 106)⟩⟩,⟨⟨⟨(R u7 Z342 7),(R (R (R (R Z5378 u53 53) u90 90) u106 106) u117 117),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1644,(R Z6410 u28 28),Z1644,Z1644⟩,⟨(R (R Z2718 u84 84) u120 120),(R Z7727 u44 44),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,(R Z4079 u38 38)⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z5637,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1849,Z6602,Z1849,Z1849⟩,Z3119,(R (R (R Z4768 u22 22) u76 76) u90 90)⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R (R Z5779 u53 53) u106 106) u117 117),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),(R Z7043 u28 28),(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,Z3413,(R (R Z4893 u50 50) u76 76)⟩,⟨⟨(R u91 Z1369 91),Z6124,(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨Z2487,Z7337,Z2487,Z2487⟩,Z3663,(R (R Z5047 u53 53) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R Z5254 u22 22) u53 53) u117 117),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z6218 u44 44),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2589,Z7472,Z2589,Z2589⟩,Z3756⟩,⟨⟨Z453,Z5524,Z453,Z453⟩,⟨(R u65 Z1700 65),(R Z6456 u28 28),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u57 Z2945 57),(R (R Z7759 u28 28) u44 44),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4379 u38 38)⟩,⟨⟨Z703,Z5680,Z703,Z703⟩,⟨(R (R (R Z1923 u69 69) u103 103) u117 117),Z6686,(R (R (R Z1923 u69 69) u103 103) u117 117),(R (R (R Z1923 u69 69) u103 103) u117 117)⟩,(R (R Z3233 u61 61) u64 64),(R (R Z4828 u76 76) u106 106)⟩,⟨⟨(R (R (R Z1046 u22 22) u23 23) u53 53),(R Z5827 u50 50),(R (R (R Z1046 u22 22) u23 23) u53 53),(R (R (R Z1046 u22 22) u23 23) u53 53)⟩,⟨(R Z2321 u61 61),(R Z7097 u28 28),(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3469,(R Z4951 u90 90)⟩⟩,⟨⟨⟨(R u20 (R u4 Z155 4) 20),(R Z5297 u22 22),(R u20 (R u4 Z155 4) 20),(R u20 (R u4 Z155 4) 20)⟩,⟨Z1553,Z6284,Z1553,Z1553⟩,⟨Z2642,Z7566,Z2642,Z2642⟩,Z3858⟩,⟨⟨(R u4 Z548 4),(R (R Z5562 u53 53) u117 117),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R Z1762 u106 106),Z6508,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u121 Z2963 121),Z7801,(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4587 u106 106)⟩,⟨⟨Z771,(R (R (R (R Z5713 u38 38) u53 53) u106 106) u117 117),Z771,Z771⟩,⟨(R u7 Z1990 7),(R Z6891 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3317,(R (R Z4852 u38 38) u76 76)⟩,⟨⟨(R Z1127 u118 118),(R (R (R Z5859 u50 50) u53 53) u117 117),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u126 Z2394 126),Z7156,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3566,(R Z4992 u106 106)⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),(R (R Z5353 u90 90) u106 106),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R u91 (R u87 Z1597 87) 91),Z6360,(R u91 (R u87 Z1597 87) 91),(R u91 (R u87 Z1597 87) 91)⟩,⟨(R u56 (R u20 Z2673 20) 56),(R Z7683 u44 44),(R u56 (R u20 Z2673 20) 56),(R u56 (R u20 Z2673 20) 56)⟩,(R Z3975 u76 76)⟩,⟨⟨(R (R Z649 u69 69) u79 79),(R (R Z5602 u38 38) u50 50),(R (R Z649 u69 69) u79 79),(R (R Z649 u69 69) u79 79)⟩,⟨Z1818,(R Z6562 u28 28),Z1818,Z1818⟩,⟨Z3071,Z7830,Z3071,Z3071⟩,(R (R Z4734 u22 22) u76 76)⟩,⟨⟨(R u1 Z823 1),(R (R (R Z5748 u38 38) u53 53) u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R (R Z2081 u72 72) u103 103) u120 120),Z6934,(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120)⟩,Z3372,(R (R (R (R Z4872 u53 53) u76 76) u107 107) u117 117)⟩,⟨⟨Z1235,(R Z6086 u44 44),Z1235,Z1235⟩,⟨(R (R (R Z2453 u79 79) u103 103) u107 107),(R Z7274 u44 44),(R (R (R Z2453 u79 79) u103 103) u107 107),(R (R (R Z2453 u79 79) u103 103) u107 107)⟩,Z3619,(R (R (R Z5025 u53 53) u107 107) u117 117)⟩⟩,⟨⟨⟨(R u1 Z392 1),(R (R (R (R Z5386 u53 53) u90 90) u107 107) u117 117),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1652,Z6420,Z1652,Z1652⟩,⟨(R u56 Z2833 56),(R (R Z7737 u28 28) u44 44),(R u56 Z2833 56),(R u56 Z2833 56)⟩,Z4119⟩,⟨⟨Z682,(R (R Z5643 u53 53) u117 117),Z682,Z682⟩,⟨Z1858,Z6622,Z1858,Z1858⟩,(R u126 (R u121 Z3151 121) 126),(R (R (R Z4775 u22 22) u76 76) u107 107)⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R Z5790 u50 50) u107 107),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z2207,Z7060,Z2207,Z2207⟩,Z3425,(R (R (R Z4900 u53 53) u76 76) u117 117)⟩,⟨⟨(R u91 Z1375 91),Z6136,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2493,(R Z7354 u28 28),Z2493,Z2493⟩,Z3690,(R (R (R Z5198 u22 22) u90 90) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z5223 u22 22),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u91 Z1388 91),Z6174,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2500,Z7375,Z2500,Z2500⟩,Z3710⟩,⟨⟨(R u65 Z418 65),(R Z5395 u90 90),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1657,Z6430,Z1657,Z1657⟩,⟨(R u56 (R u54 Z2882 54) 56),(R (R Z7744 u28 28) u44 44),(R u56 (R u54 Z2882 54) 56),(R u56 (R u54 Z2882 54) 56)⟩,(R (R Z4219 u22 22) u107 107)⟩,⟨⟨Z689,(R (R (R Z5659 u38 38) u53 53) u117 117),Z689,Z689⟩,⟨(R Z1869 u68 68),Z6636,(R Z1869 u68 68),(R Z1869 u68 68)⟩,(R u126 Z3199 126),(R (R Z4783 u22 22) u76 76)⟩,⟨⟨(R u20 Z971 20),(R (R (R (R Z5803 u50 50) u53 53) u107 107) u117 117),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R (R (R Z2290 u76 76) u106 106) u107 107),Z7071,(R (R (R Z2290 u76 76) u106 106) u107 107),(R (R (R Z2290 u76 76) u106 106) u107 107)⟩,Z3441,(R (R Z4927 u22 22) u106 106)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R (R Z5271 u22 22) u50 50) u106 106),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1496,Z6232,Z1496,Z1496⟩,⟨(R Z2608 u118 118),(R Z7497 u44 44),(R Z2608 u118 118),(R Z2608 u118 118)⟩,Z3763⟩,⟨⟨(R (R Z488 u76 76) u106 106),(R (R (R Z5538 u38 38) u53 53) u117 117),(R (R Z488 u76 76) u106 106),(R (R Z488 u76 76) u106 106)⟩,⟨(R (R Z1735 u38 38) u50 50),Z6476,(R (R Z1735 u38 38) u50 50),(R (R Z1735 u38 38) u50 50)⟩,⟨(R u121 Z2950 121),(R (R Z7764 u28 28) u44 44),(R u121 Z2950 121),(R u121 Z2950 121)⟩,Z4419⟩,⟨⟨(R u7 Z714 7),(R (R Z5689 u53 53) u117 117),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1963,Z6702,Z1963,Z1963⟩,Z3257,(R Z4833 u76 76)⟩,⟨⟨(R u87 Z1060 87),Z5837,(R u87 Z1060 87),(R u87 Z1060 87)⟩,⟨Z2336,(R Z7128 u28 28),Z2336,Z2336⟩,Z3500,Z4974⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z5308 u22 22) u53 53) u117 117),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1577 u23 23),Z6304,(R Z1577 u23 23),(R Z1577 u23 23)⟩,⟨Z2649,(R Z7588 u28 28),Z2649,Z2649⟩,Z3863⟩,⟨⟨Z609,(R (R Z5577 u53 53) u117 117),Z609,Z609⟩,⟨Z1779,(R Z6518 u44 44),Z1779,Z1779⟩,⟨(R u57 Z3020 57),Z7810,(R u57 Z3020 57),(R u57 Z3020 57)⟩,Z4623⟩,⟨⟨Z779,(R Z5725 u38 38),Z779,Z779⟩,⟨(R u7 Z1997 7),Z6896,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3326,(R (R (R Z4859 u76 76) u106 106) u107 107)⟩,⟨⟨(R u87 (R u71 Z1165 71) 87),Z6032,(R u87 (R u71 Z1165 71) 87),(R u87 (R u71 Z1165 71) 87)⟩,⟨Z2413,(R Z7169 u44 44),Z2413,Z2413⟩,Z3593,Z5001⟩⟩,⟨⟨⟨(R u7 (R u4 Z335 4) 7),(R (R (R Z5367 u38 38) u50 50) u90 90),(R u7 (R u4 Z335 4) 7),(R u7 (R u4 Z335 4) 7)⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z6386 u44 44),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2694,(R (R Z7693 u28 28) u44 44),Z2694,Z2694⟩,(R Z4019 u76 76)⟩,⟨⟨Z657,(R (R (R Z5621 u53 53) u107 107) u117 117),Z657,Z657⟩,⟨(R u4 Z1828 4),Z6576,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z3102,(R Z7851 u44 44),Z3102,Z3102⟩,(R (R Z4742 u76 76) u107 107)⟩,⟨⟨(R u65 Z856 65),(R Z5763 u106 106),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u57 Z2095 57),(R Z6961 u28 28),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3380,(R Z4882 u76 76)⟩,⟨⟨(R u121 Z1279 121),Z6104,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z7297 u28 28),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3642,Z5034⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u3 3),(R (R Z5238 u22 22) u107 107),(R (R u1 Z18 1) u3 3),(R (R u1 Z18 1) u3 3)⟩,⟨(R u91 Z1392 91),Z6184,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2507,Z7409,Z2507,Z2507⟩,Z3719⟩,⟨⟨(R u65 Z427 65),(R (R Z5407 u50 50) u90 90),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u1 Z1666 1),Z6440,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u56 (R u54 Z2890 54) 56),(R Z7749 u28 28),(R u56 (R u54 Z2890 54) 56),(R u56 (R u54 Z2890 54) 56)⟩,(R Z4263 u90 90)⟩,⟨⟨Z693,(R (R (R Z5668 u53 53) u106 106) u117 117),Z693,Z693⟩,⟨(R (R Z1894 u38 38) u53 53),Z6646,(R (R Z1894 u38 38) u53 53),(R (R Z1894 u38 38) u53 53)⟩,(R u126 Z3205 126),(R (R (R Z4793 u50 50) u76 76) u90 90)⟩,⟨⟨(R u20 (R u4 Z982 4) 20),(R (R (R Z5813 u53 53) u107 107) u117 117),(R u20 (R u4 Z982 4) 20),(R u20 (R u4 Z982 4) 20)⟩,⟨(R (R Z2294 u76 76) u106 106),Z7077,(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,Z3447,(R (R (R Z4933 u22 22) u53 53) u117 117)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R (R Z5281 u22 22) u53 53) u107 107) u117 117),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u126 Z1530 126),Z6248,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2619,(R Z7518 u44 44),Z2619,Z2619⟩,Z3823⟩,⟨⟨(R (R (R Z492 u76 76) u90 90) u106 106),(R Z5546 u106 106),(R (R (R Z492 u76 76) u90 90) u106 106),(R (R (R Z492 u76 76) u90 90) u106 106)⟩,⟨Z1750,(R Z6494 u28 28),Z1750,Z1750⟩,⟨(R u121 Z2955 121),(R Z7768 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩,Z4467⟩,⟨⟨(R u7 Z722 7),(R (R Z5698 u53 53) u117 117),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1974 u118 118),Z6884,(R Z1974 u118 118),(R Z1974 u118 118)⟩,(R u126 Z3291 126),(R (R Z4839 u76 76) u106 106)⟩,⟨⟨Z1108,(R (R Z5843 u53 53) u117 117),Z1108,Z1108⟩,⟨Z2346,(R Z7132 u28 28),Z2346,Z2346⟩,Z3512,(R Z4981 u106 106)⟩⟩,⟨⟨⟨Z247,(R (R Z5331 u90 90) u107 107),Z247,Z247⟩,⟨Z1583,(R Z6334 u44 44),Z1583,Z1583⟩,⟨Z2662,(R Z7592 u28 28),Z2662,Z2662⟩,Z3875⟩,⟨⟨Z625,(R Z5588 u106 106),Z625,Z625⟩,⟨(R Z1790 u3 3),Z6530,(R Z1790 u3 3),(R Z1790 u3 3)⟩,⟨(R u57 Z3032 57),Z7815,(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R (R Z4659 u53 53) u117 117)⟩,⟨⟨Z800,(R Z5730 u38 38),Z800,Z800⟩,⟨(R u56 Z2049 56),Z6900,(R u56 Z2049 56),(R u56 Z2049 56)⟩,Z3337,(R (R Z4863 u76 76) u106 106)⟩,⟨⟨(R u87 (R u71 Z1172 71) 87),Z6052,(R u87 (R u71 Z1172 71) 87),(R u87 (R u71 Z1172 71) 87)⟩,⟨Z2425,(R Z7192 u28 28),Z2425,Z2425⟩,Z3610,(R (R Z5015 u50 50) u106 106)⟩⟩,⟨⟨⟨(R u7 (R u4 Z339 4) 7),(R (R Z5374 u90 90) u106 106),(R u7 (R u4 Z339 4) 7),(R u7 (R u4 Z339 4) 7)⟩,⟨Z1640,Z6404,Z1640,Z1640⟩,⟨(R (R Z2714 u84 84) u120 120),(R Z7708 u44 44),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,(R Z4059 u90 90)⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z5630,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1845,Z6592,Z1845,Z1845⟩,Z3116,(R Z4746 u76 76)⟩,⟨⟨Z897,(R (R Z5774 u50 50) u106 106),Z897,Z897⟩,⟨(R u121 Z2126 121),Z7020,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3386,(R Z4888 u76 76)⟩,⟨⟨(R (R Z1312 u28 28) u58 58),Z6116,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2484,(R Z7322 u28 28),Z2484,Z2484⟩,Z3649,Z5041⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R (R Z5243 u22 22) u53 53) u117 117),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1447,(R Z6194 u28 28),Z1447,Z1447⟩,⟨(R u121 Z2542 121),(R Z7451 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3737⟩,⟨⟨Z436,(R Z5511 u106 106),Z436,Z436⟩,⟨(R u65 Z1694 65),Z6448,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R u56 Z2903 56) u64 64),(R Z7753 u28 28),(R (R u56 Z2903 56) u64 64),(R (R u56 Z2903 56) u64 64)⟩,(R Z4307 u90 90)⟩,⟨⟨Z700,(R Z5673 u107 107),Z700,Z700⟩,⟨(R (R Z1919 u69 69) u103 103),Z6672,(R (R Z1919 u69 69) u103 103),(R (R Z1919 u69 69) u103 103)⟩,Z3211,(R Z4821 u76 76)⟩,⟨⟨(R (R u20 Z992 20) u28 28),(R Z5823 u50 50),(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z7085 u28 28),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3454,(R (R Z4946 u50 50) u90 90)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5290 u22 22),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u126 Z1542 126),Z6268,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2632,(R (R Z7527 u28 28) u44 44),Z2632,Z2632⟩,Z3837⟩,⟨⟨(R (R Z519 u3 3) u27 27),(R (R (R Z5555 u53 53) u107 107) u117 117),(R (R Z519 u3 3) u27 27),(R (R Z519 u3 3) u27 27)⟩,⟨(R Z1759 u106 106),Z6502,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u121 Z2960 121),(R Z7792 u44 44),(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R Z4559 u106 106)⟩,⟨⟨Z765,Z5707,Z765,Z765⟩,⟨(R u7 Z1984 7),Z6888,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u126 Z3303 126),(R (R (R Z4849 u38 38) u76 76) u106 106)⟩,⟨⟨(R Z1124 u118 118),(R Z5855 u50 50),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u126 Z2384 126),(R Z7136 u28 28),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3524,(R (R Z4987 u53 53) u117 117)⟩⟩,⟨⟨⟨(R (R Z271 u22 22) u38 38),(R Z5344 u90 90),(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨(R u91 (R u87 Z1590 87) 91),Z6350,(R u91 (R u87 Z1590 87) 91),(R u91 (R u87 Z1590 87) 91)⟩,⟨Z2666,(R Z7596 u28 28),Z2666,Z2666⟩,Z3883⟩,⟨⟨Z644,(R (R Z5594 u53 53) u117 117),Z644,Z644⟩,⟨(R (R Z1815 u67 67) u107 107),(R Z6552 u28 28),(R (R Z1815 u67 67) u107 107),(R (R Z1815 u67 67) u107 107)⟩,⟨(R u121 Z3055 121),(R Z7827 u44 44),(R u121 Z3055 121),(R u121 Z3055 121)⟩,(R (R Z4695 u53 53) u117 117)⟩,⟨⟨(R (R (R Z809 u72 72) u76 76) u79 79),(R (R (R (R Z5739 u38 38) u50 50) u53 53) u117 117),(R (R (R Z809 u72 72) u76 76) u79 79),(R (R (R Z809 u72 72) u76 76) u79 79)⟩,⟨(R (R Z2078 u72 72) u103 103),Z6924,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,Z3353,(R (R Z4868 u76 76) u107 107)⟩,⟨⟨(R u56 (R u20 Z1200 20) 56),(R Z6062 u28 28),(R u56 (R u20 Z1200 20) 56),(R u56 (R u20 Z1200 20) 56)⟩,⟨(R (R Z2450 u79 79) u107 107),(R Z7252 u28 28),(R (R Z2450 u79 79) u107 107),(R (R Z2450 u79 79) u107 107)⟩,Z3615,(R Z5021 u107 107)⟩⟩,⟨⟨⟨(R u7 Z343 7),(R (R Z5381 u90 90) u106 106),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1646,(R Z6412 u28 28),Z1646,Z1646⟩,⟨Z2825,(R Z7728 u44 44),Z2825,Z2825⟩,(R Z4083 u106 106)⟩,⟨⟨Z679,(R Z5638 u50 50),Z679,Z679⟩,⟨Z1850,Z6610,Z1850,Z1850⟩,Z3120,(R (R Z4771 u22 22) u76 76)⟩,⟨⟨(R Z913 u84 84),(R (R (R Z5784 u53 53) u106 106) u117 117),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),(R Z7049 u44 44),(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,Z3415,(R (R (R Z4894 u53 53) u76 76) u117 117)⟩,⟨⟨(R u91 Z1370 91),Z6128,(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2489,Z7338,Z2489,Z2489⟩,Z3665,(R (R Z5052 u53 53) u117 117)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R (R Z5258 u22 22) u38 38) u106 106),Z35,Z35⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z6220 u44 44),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2590,Z7481,Z2590,Z2590⟩,Z3758⟩,⟨⟨Z456,Z5527,Z456,Z456⟩,⟨(R u65 Z1701 65),Z6460,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u57 Z2946 57),(R Z7760 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4383 u106 106)⟩,⟨⟨Z704,Z5682,Z704,Z704⟩,⟨Z1951,Z6688,Z1951,Z1951⟩,(R (R Z3234 u61 61) u64 64),(R (R Z4829 u76 76) u107 107)⟩,⟨⟨(R (R (R Z1047 u22 22) u23 23) u53 53),(R (R Z5828 u53 53) u117 117),(R (R (R Z1047 u22 22) u23 23) u53 53),(R (R (R Z1047 u22 22) u23 23) u53 53)⟩,⟨Z2322,Z7105,Z2322,Z2322⟩,Z3470,Z4967⟩⟩,⟨⟨⟨(R u20 (R u4 Z158 4) 20),(R (R (R (R Z5299 u22 22) u50 50) u53 53) u117 117),(R u20 (R u4 Z158 4) 20),(R u20 (R u4 Z158 4) 20)⟩,⟨Z1557,Z6288,Z1557,Z1557⟩,⟨Z2643,(R Z7568 u28 28),Z2643,Z2643⟩,Z3859⟩,⟨⟨(R u4 Z551 4),Z5564,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R Z1763 u106 106),Z6510,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u121 Z2964 121),Z7803,(R u121 Z2964 121),(R u121 Z2964 121)⟩,(R Z4591 u107 107)⟩,⟨⟨Z774,(R (R Z5715 u38 38) u106 106),Z774,Z774⟩,⟨(R u7 Z1992 7),Z6892,(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3318,(R (R (R Z4853 u38 38) u50 50) u76 76)⟩,⟨⟨(R Z1128 u118 118),(R (R Z5864 u53 53) u117 117),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z2401,(R Z7163 u44 44),Z2401,Z2401⟩,Z3569,Z4994⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u72 72),(R Z5355 u90 90),(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨Z1606,(R Z6362 u28 28),Z1606,Z1606⟩,⟨(R u56 Z2683 56),(R Z7688 u28 28),(R u56 Z2683 56),(R u56 Z2683 56)⟩,(R (R Z3983 u22 22) u76 76)⟩,⟨⟨(R (R Z651 u69 69) u79 79),(R Z5603 u38 38),(R (R Z651 u69 69) u79 79),(R (R Z651 u69 69) u79 79)⟩,⟨Z1819,(R Z6564 u28 28),Z1819,Z1819⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),Z7834,(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩,(R Z4738 u76 76)⟩,⟨⟨(R u65 Z840 65),(R (R (R Z5755 u50 50) u106 106) u107 107),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z2083,(R Z6936 u28 28),Z2083,Z2083⟩,Z3373,(R (R Z4875 u76 76) u107 107)⟩,⟨⟨(R u57 Z1242 57),Z6092,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2454,Z7276,Z2454,Z2454⟩,Z3620,(R Z5028 u107 107)⟩⟩,⟨⟨⟨(R u1 Z395 1),(R (R Z5389 u90 90) u107 107),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1653,Z6422,Z1653,Z1653⟩,⟨(R u87 Z2869 87),(R Z7738 u28 28),(R u87 Z2869 87),(R u87 Z2869 87)⟩,(R (R Z4191 u22 22) u90 90)⟩,⟨⟨Z683,(R (R Z5648 u53 53) u117 117),Z683,Z683⟩,⟨Z1861,Z6626,Z1861,Z1861⟩,(R u126 (R u121 Z3156 121) 126),(R (R Z4776 u22 22) u76 76)⟩,⟨⟨Z917,(R (R (R Z5792 u53 53) u107 107) u117 117),Z917,Z917⟩,⟨(R Z2210 u44 44),Z7061,(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3427,(R (R Z4921 u22 22) u90 90)⟩,⟨⟨(R u91 Z1377 91),(R Z6154 u44 44),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2495,(R Z7355 u28 28),Z2495,Z2495⟩,Z3691,(R (R (R Z5199 u22 22) u90 90) u107 107)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21851 ok21851)
