import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s33291 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 105559156588551) (lf 57349) (lf 57349)) (node (lf 1333091880732508196) (lf 819749693805723692) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 130306155323589) (lf 1130494775062216712) (lf 130306155323589) (lf 130306155323589)) (node (lf 1153058409375531192) (lf 7674737324360576057356) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 95118293049477) (lf 125351036878872) (lf 95118293049477) (lf 95118293049477)) (node (lf 3959857203) (lf 918836583665713204) (lf 3959857203) (lf 3959857203)) (node (lf 6107521051) (lf 1130494776672829472) (lf 6107521051) (lf 6107521051)) (node (lf 3244315) (lf 1044925283570057238) (lf 3244315) (lf 3244315))) (node (node (lf 18143619768341) (lf 8264916049926136627228) (lf 18143619768341) (lf 18143619768341)) (node (lf 35738356244511) (lf 1035927976699150390) (lf 35738356244511) (lf 35738356244511)) (node (lf 128108474179749) (lf 1130534361910591562) (lf 128108474179749) (lf 128108474179749)) (node (lf 3547567) (lf 1071984265401319456) (lf 3547567) (lf 3547567))) (node (node (lf 35736342749213) (lf 1035922479140667432) (lf 35736342749213) (lf 35736342749213)) (node (lf 13758931077) (lf 1026926275271098432) (lf 13758931077) (lf 13758931077)) (node (lf 7449927759) (lf 828759097586614280) (lf 7449927759) (lf 7449927759)) (node (lf 3539315) (lf 891817192172601406) (lf 3539315) (lf 3539315)))) (node (node (node (lf 1597573) (lf 136347495612423) (lf 1597573) (lf 1597573)) (node (lf 26941055131661) (lf 819749697295401004) (lf 26941055131661) (lf 26941055131661)) (node (lf 647239) (lf 1130493675819008012) (lf 647239) (lf 647239)) (node (lf 17249018049) (lf 6125039689778361270292) (lf 17249018049) (lf 17249018049))) (node (node (lf 2214731789) (lf 1026922976333217816) (lf 2214731789) (lf 2214731789)) (node (lf 1387172460461588500) (lf 1008918473160097844) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 745503) (lf 1071946879120293924) (lf 745503) (lf 745503)) (node (lf 3260711) (lf 936849887629803542) (lf 3260711) (lf 3260711))) (node (node (lf 85231410240267290920763402) (lf 8412535038512355262492) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1441187619047604256) (lf 1116992771199942710) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 131407277777095) (lf 5682263782215928414216) (lf 131407277777095) (lf 131407277777095)) (node (lf 3293515) (lf 127555698196516) (lf 3293515) (lf 3293515))) (node (node (lf 123158188531868) (lf 100061329932328) (lf 123158188531868) (lf 123158188531868)) (node (lf 15638143175) (lf 9150593979034708475980) (lf 15638143175) (lf 15638143175)) (node (lf 974931) (lf 1044949471886704648) (lf 974931) (lf 974931)) (node (lf 3506557) (lf 130857454469230) (lf 3506557) (lf 3506557)))) (node (node (node (lf 9463472261) (lf 774704900767711256) (lf 9463472261) (lf 9463472261)) (node (lf 103915460010125) (lf 918828888023990316) (lf 103915460010125) (lf 103915460010125)) (node (lf 1728707) (lf 1130507970007253012) (lf 1728707) (lf 1728707)) (node (lf 3178761) (lf 7969741118750436147220) (lf 3178761) (lf 3178761))) (node (node (lf 5570256915) (lf 125351037157400) (lf 5570256915) (lf 5570256915)) (node (lf 9076653869361651925142) (lf 1026943867054456884) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 123709622460577) (lf 1130512369530224682) (lf 123709622460577) (lf 123709622460577)) (node (lf 3522861) (lf 6051252716781923729434) (lf 3522861) (lf 3522861))) (node (node (lf 18143888187405) (lf 918820091930968092) (lf 18143888187405) (lf 18143888187405)) (node (lf 1597507) (lf 1035930175722405946) (lf 1597507) (lf 1597507)) (node (lf 136355080093924) (lf 6493929528659879837704) (lf 136355080093924) (lf 136355080093924)) (node (lf 3490139) (lf 7969786164642314584102) (lf 3490139) (lf 3490139))) (node (node (lf 29139809902627) (lf 105559156588584) (lf 29139809902627) (lf 29139809902627)) (node (lf 1044953874766004360) (lf 125351439925334) (lf 1044953874766004360) (lf 1044953874766004360)) (node (lf 1126035161941164210) (lf 7674512144379207122956) (lf 1126035161941164210) (lf 1126035161941164210)) (lf 1116978477548142603))) (node (node (node (lf 22541666230281) (lf 136347495235608) (lf 22541666230281) (lf 22541666230281)) (node (lf 1958055) (lf 8412724198492798189612) (lf 1958055) (lf 1958055)) (node (lf 5839052823) (lf 1130534358420930582) (lf 5839052823) (lf 5839052823)) (node (lf 3293455) (lf 7453178242589612261398) (lf 3293455) (lf 3293455))) (node (node (lf 10182836929063844724740) (lf 136347495776280) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1414164371814563866) (lf 7527136373262611120182) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 15504023779) (lf 138002266783818) (lf 15504023779) (lf 15504023779)) (node (lf 3391803) (lf 7674593220167616217120) (lf 3391803) (lf 3391803))) (node (node (lf 720662262378037388) (lf 1116978477548650524) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 55530505150531) (lf 8265060184905422045248) (lf 55530505150531) (lf 55530505150531)) (node (lf 7315693645) (lf 7969714090555602108424) (lf 7315693645) (lf 7315693645)) (node (lf 3359083) (lf 7674638261661448142890) (lf 3359083) (lf 3359083))) (node (node (lf 125355399856260) (lf 126450683002920) (lf 125355399856260) (lf 125355399856260)) (node (lf 44535388921869) (lf 1026943867457142880) (lf 44535388921869) (lf 44535388921869)) (node (lf 16712130743) (lf 7453178237092054122508) (lf 16712130743) (lf 16712130743)) (lf 1116987273641295883)))) (node (node (node (node (lf 548869) (lf 105560230330379) (lf 548869) (lf 548869)) (node (lf 1400875) (lf 94563771777068) (lf 1400875) (lf 1400875)) (node (lf 1062963875027697860) (lf 1130507969201946632) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 2105595) (lf 5903633724897170210836) (lf 2105595) (lf 2105595))) (node (node (lf 94568470126724) (lf 864791188308672536) (lf 94568470126724) (lf 94568470126724)) (node (lf 3691405347) (lf 1026922976333217844) (lf 3691405347) (lf 3691405347)) (node (lf 6241869853) (lf 1130512368859136032) (lf 6241869853) (lf 6241869853)) (node (lf 3490077) (lf 7674593214670058078230) (lf 3490077) (lf 3490077))) (node (node (lf 48930482233367) (lf 864776894657495068) (lf 48930482233367) (lf 48930482233367)) (node (lf 4228341815) (lf 1026920777310224438) (lf 4228341815) (lf 4228341815)) (node (lf 1044961022799544484) (lf 138004683096174) (lf 1044961022799544484) (lf 1044961022799544484)) (node (lf 3293509) (lf 7969741127546529169444) (lf 3293509) (lf 3293509))) (node (node (lf 53330676293661) (lf 102258474123304) (lf 53330676293661) (lf 53330676293661)) (node (lf 12027664488512300269574) (lf 1026932871938097228) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 7449747505) (lf 891813890416492552) (lf 7449747505) (lf 7449747505)) (node (lf 3424633) (lf 1071961177267748926) (lf 3424633) (lf 3424633)))) (node (node (node (lf 106663500726404) (lf 125351037190151) (lf 106663500726404) (lf 106663500726404)) (node (lf 11068532859376786292772) (lf 837764094731173932) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 6510223439) (lf 1130507969470382092) (lf 6510223439) (lf 6510223439)) (node (lf 3187075) (lf 6125057704176870785044) (lf 3187075) (lf 3187075))) (node (node (lf 3288473609) (lf 105558888153112) (lf 3288473609) (lf 3288473609)) (node (lf 11437512784544503578646) (lf 1117004865827602484) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 6510321753) (lf 138001058676774) (lf 6510321753) (lf 6510321753)) (node (lf 3424553) (lf 7305766419586253045782) (lf 3424553) (lf 3424553))) (node (node (lf 102814874558611) (lf 837755298369716252) (lf 102814874558611) (lf 102814874558611)) (node (lf 106115691389089) (lf 8265006138411358617658) (lf 106115691389089) (lf 106115691389089)) (node (lf 135805726941383) (lf 6272559592575707807752) (lf 135805726941383) (lf 135805726941383)) (node (lf 3178833) (lf 8781532974780047196196) (lf 3178833) (lf 3178833))) (node (node (lf 2886000675) (lf 1035927976698888232) (lf 2886000675) (lf 2886000675)) (node (lf 15638077637) (lf 1035940071595622476) (lf 15638077637) (lf 15638077637)) (node (lf 679987) (lf 5534689831825006821388) (lf 679987) (lf 679987)) (node (lf 3408255) (lf 1071984267817238596) (lf 3408255) (lf 3408255)))) (node (node (node (lf 10000375941) (lf 85767946993688) (lf 10000375941) (lf 10000375941)) (node (lf 8707655931444491223180) (lf 9150503889449974857772) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14161584277) (lf 1130488178931875862) (lf 14161584277) (lf 14161584277)) (node (lf 3293449) (lf 7969759133148945661972) (lf 3293449) (lf 3293449))) (node (node (lf 14161191059) (lf 123151745499160) (lf 14161191059) (lf 14161191059)) (node (lf 136902151184567) (lf 1035953265466703924) (lf 136902151184567) (lf 136902151184567)) (node (lf 123709555343520) (lf 138004279935018) (lf 123709555343520) (lf 123709555343520)) (node (lf 3309873) (lf 828753601236353050) (lf 3309873) (lf 3309873))) (node (node (lf 10477894764999764770828) (lf 918820093004709916) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 5033746499) (lf 1026922976333479994) (lf 5033746499) (lf 5033746499)) (node (lf 13355938164705535475786) (lf 7969669054559328321544) (lf 13355938164705535475786) (lf 13355938164705535475786)) (node (lf 3318163) (lf 891813892429758502) (lf 3318163) (lf 3318163))) (node (node (lf 55528357437477) (lf 105560230330408) (lf 55528357437477) (lf 55528357437477)) (node (lf 99739700883462732043010058) (lf 136347495776342) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2023543) (lf 6051207673089068548108) (lf 2023543) (lf 2023543)) (lf 112155286634503))) (node (node (node (lf 9740061028098481635332) (lf 94563771711512) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 26941055115281) (lf 1026915280154820652) (lf 26941055115281) (lf 26941055115281)) (node (lf 66526426882073) (lf 1130496975293464602) (lf 66526426882073) (lf 66526426882073)) (node (lf 3195157) (lf 6493974572352735019030) (lf 3195157) (lf 3195157))) (node (node (lf 47830433718291) (lf 864776894657396764) (lf 47830433718291) (lf 47830433718291)) (node (lf 9224227824150620029082) (lf 8412580088802280210486) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 15504007331) (lf 1130511271360757822) (lf 15504007331) (lf 15504007331)) (node (lf 3211583) (lf 7969786161343779700768) (lf 3211583) (lf 3211583))) (node (node (lf 846764701413179532) (lf 9150593952646429409308) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 1459221259950268420) (lf 105559156768832) (lf 1459221259950268420) (lf 1459221259950268420)) (node (lf 15906676909) (lf 6493992579054663139336) (lf 15906676909) (lf 15906676909)) (node (lf 3506539) (lf 7969903260431649685546) (lf 3506539) (lf 3506539))) (node (node (lf 56628540153895) (lf 125351037190184) (lf 56628540153895) (lf 56628540153895)) (node (lf 51132727140421) (lf 1117018059967381604) (lf 51132727140421) (lf 51132727140421)) (node (lf 1693419988264583256) (lf 7969732107153134878732) (lf 1693419988264583256) (lf 1693419988264583256)) (lf 5771788299)))) (node (node (node (node (lf 286731) (lf 112157300195335) (lf 286731) (lf 286731)) (node (lf 10994736873683535806474) (lf 94565113954348) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 1062963875027648652) (lf 1130517864806744072) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 2105533) (lf 828744804740546580) (lf 2105533) (lf 2105533))) (node (node (lf 918828892453707908) (lf 1008906378532012056) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 12282388627) (lf 105559156588596) (lf 12282388627) (lf 12282388627)) (node (lf 12839366271999406604316) (lf 1130534359092019232) (lf 12839366271999406604316) (lf 12839366271999406604316)) (node (lf 3277089) (lf 7969759134248457289750) (lf 3277089) (lf 3277089))) (node (node (lf 48929945329673) (lf 1008892084880834588) (lf 48929945329673) (lf 48929945329673)) (node (lf 106115691405495) (lf 8412724203990356328502) (lf 106115691405495) (lf 106115691405495)) (node (lf 56631493189671) (lf 6051162634893771505672) (lf 56631493189671) (lf 56631493189671)) (node (lf 3227975) (lf 7305703376888051138596) (lf 3227975) (lf 3227975))) (node (node (lf 87046200935750735069642768) (lf 6040223784) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 15436669122) (lf 1008918473160212556) (lf 15436669122) (lf 15436669122)) (node (lf 1657385143260282928) (lf 1071957875511640072) (lf 1657385143260282928) (lf 1657385143260282928)) (node (lf 3539321) (lf 1071965575314260038) (lf 3539321) (lf 3539321)))) (node (node (node (lf 2483101701) (lf 7114276875) (lf 2483101701) (lf 2483101701)) (node (lf 97318390292645) (lf 864785692227010604) (lf 97318390292645) (lf 97318390292645)) (node (lf 15101206733) (lf 1130534357749841932) (lf 15101206733) (lf 15101206733)) (node (lf 3252619) (lf 7305649324896429572116) (lf 3252619) (lf 3252619))) (node (node (lf 5436219409) (lf 105560230330392) (lf 5436219409) (lf 5436219409)) (node (lf 101717107957911) (lf 126450683002932) (lf 101717107957911) (lf 101717107957911)) (node (lf 6510288929) (lf 1130517866820010022) (lf 6510288929) (lf 6510288929)) (node (lf 3195179) (lf 7969876227838769135638) (lf 3195179) (lf 3195179))) (node (node (lf 102265051635858) (lf 9150422815860589019164) (lf 102265051635858) (lf 102265051635858)) (node (lf 106115557105825) (lf 918836584605384762) (lf 106115557105825) (lf 106115557105825)) (node (lf 8781695141208057757862) (lf 7674512142180183867400) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3178841) (lf 1044949473765752868) (lf 3178841) (lf 3178841))) (node (node (lf 12013838499) (lf 102260353220648) (lf 12013838499) (lf 12013838499)) (node (lf 15637979273) (lf 126450683035734) (lf 15637979273) (lf 15637979273)) (node (lf 2023635) (lf 6124985642184786214924) (lf 2023635) (lf 2023635)) (node (lf 2684551179) (lf 1071984269159415896) (lf 2684551179) (lf 2684551179)))) (node (node (node (lf 13221666949) (lf 3489988632) (lf 13221666949) (lf 13221666949)) (node (lf 1450155) (lf 1035922479141011500) (lf 1450155) (lf 1450155)) (node (lf 118761350267028) (lf 1130496975025029142) (lf 118761350267028) (lf 118761350267028)) (node (lf 3244301) (lf 936849887495585812) (lf 3244301) (lf 3244301))) (node (node (lf 12013756563) (lf 136347495645208) (lf 12013756563) (lf 12013756563)) (node (lf 136352328261814) (lf 7084387493895012302902) (lf 136352328261814) (lf 136352328261814)) (node (lf 1859683) (lf 1130511270421233712) (lf 1859683) (lf 1859683)) (node (lf 3473717) (lf 936849887898239002) (lf 3473717) (lf 3473717))) (node (node (lf 88521223397525) (lf 1026906483659030556) (lf 88521223397525) (lf 88521223397525)) (node (lf 13624713411) (lf 8412724206189379584058) (lf 13624713411) (lf 13624713411)) (node (lf 1941613) (lf 7305604282303086018568) (lf 1941613) (lf 1941613)) (node (lf 3391845) (lf 127555698212902) (lf 3391845) (lf 3391845))) (node (node (lf 88253503491431971867082756) (lf 1008918473160097832) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 13691871426) (lf 1117015860944044122) (lf 13691871426) (lf 13691871426)) (node (lf 8121147447) (lf 7453160222693544607756) (lf 8121147447) (lf 8121147447)) (lf 136347495235591))) (node (node (node (lf 221195) (lf 94565113888792) (lf 221195) (lf 221195)) (node (lf 4362477609) (lf 864791188308672564) (lf 4362477609) (lf 4362477609)) (node (lf 1549304248956297240) (lf 1130511268944838682) (lf 1549304248956297240) (lf 1549304248956297240)) (node (lf 3162391) (lf 7969714098252183502870) (lf 3162391) (lf 3162391))) (node (node (lf 84023517438318590189256710) (lf 1008892084880736284) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12953559227) (lf 918834385582129206) (lf 12953559227) (lf 12953559227)) (node (lf 13134604257418382426180) (lf 138004280098878) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3326271) (lf 891813892027105312) (lf 3326271) (lf 3326271))) (node (node (lf 270367) (lf 819749693805658152) (lf 270367) (lf 270367)) (node (lf 125907840311491) (lf 1116998268757917760) (lf 125907840311491) (lf 125907840311491)) (node (lf 7449960551) (lf 1044925282630533128) (lf 7449960551) (lf 7449960551)) (node (lf 3408241) (lf 972878686393663536) (lf 3408241) (lf 3408241))) (node (node (lf 10847144912192639614982) (lf 1026943867054456872) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 51132458639373) (lf 138001460928574) (lf 51132458639373) (lf 51132458639373)) (node (lf 136905775456441) (lf 7969759128750899150860) (lf 136905775456441) (lf 136905775456441)) (lf 864791188308672523)))) (node (node (node (node (lf 548899) (lf 6040502283) (lf 548899) (lf 548899)) (node (lf 12550758563) (lf 819749695953223724) (lf 12550758563) (lf 12550758563)) (node (lf 7449747535) (lf 1130484879725854732) (lf 7449747535) (lf 7449747535)) (node (lf 974911) (lf 1044917586854330388) (lf 974911) (lf 974911))) (node (node (lf 253963) (lf 864793387331960856) (lf 253963) (lf 253963)) (node (lf 29140480991253) (lf 105560230330420) (lf 29140480991253) (lf 29140480991253)) (node (lf 794703) (lf 138001058660388) (lf 794703) (lf 794703)) (node (lf 3227941) (lf 7969786155846221561878) (lf 3227941) (lf 3227941))) (node (node (lf 10330573015638421438472) (lf 7527091322972686172188) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 1581121) (lf 8486529194683838267446) (lf 1581121) (lf 1581121)) (node (lf 13208400238163494748198) (lf 7231754255613330292744) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3162443) (lf 855785095276511268) (lf 3162443) (lf 3162443))) (node (node (lf 12886220956) (lf 136347495333928) (lf 12886220956) (lf 12886220956)) (node (lf 13356277897) (lf 1117004865827717196) (lf 13356277897) (lf 13356277897)) (node (lf 958563) (lf 7969885227341442498568) (lf 958563) (lf 958563)) (node (lf 3391869) (lf 127557308973136) (lf 3391869) (lf 3391869)))) (node (node (node (lf 4630618117) (lf 123152416636939) (lf 4630618117) (lf 4630618117)) (node (lf 103915728511141) (lf 8486367059599694495788) (lf 103915728511141) (lf 103915728511141)) (node (lf 5839151171) (lf 1130493676355878932) (lf 5839151171) (lf 5839151171)) (node (lf 3482023) (lf 828753600833699860) (lf 3482023) (lf 3482023))) (node (node (lf 1812111379) (lf 1035940071326973976) (lf 1812111379) (lf 1812111379)) (node (lf 135802102669479) (lf 125351037190196) (lf 135802102669479) (lf 135802102669479)) (node (lf 53332555735073) (lf 1130500274902138922) (lf 53332555735073) (lf 53332555735073)) (node (lf 3375405) (lf 7969930271034297679894) (lf 3375405) (lf 3375405))) (node (node (lf 18143888236557) (lf 8265006121918684200988) (lf 18143888236557) (lf 18143888236557)) (node (lf 9445602264933595545776) (lf 9150503897146556252218) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 136904835916005) (lf 5903633718300100444168) (lf 136904835916005) (lf 136904835916005)) (node (lf 3359067) (lf 828755801064947750) (lf 3359067) (lf 3359067))) (node (node (lf 12013887651) (lf 102261695397928) (lf 12013887651) (lf 12013887651)) (node (lf 15638143113) (lf 1035951066443415638) (lf 15638143113) (lf 15638143113)) (node (lf 2056371) (lf 7010429357724455305228) (lf 2056371) (lf 2056371)) (lf 918820090991050759))) (node (node (node (lf 188423) (lf 6040125464) (lf 188423) (lf 188423)) (node (lf 1400999) (lf 1026915279752085548) (lf 1400999) (lf 1400999)) (node (lf 5973401623) (lf 1130512368188047382) (lf 5973401623) (lf 5973401623)) (node (lf 3162383) (lf 7674755343157132083220) (lf 3162383) (lf 3162383))) (node (node (lf 29139004465171) (lf 1117015860944044056) (lf 29139004465171) (lf 29139004465171)) (node (lf 34638576050203) (lf 8264979114614571089974) (lf 34638576050203) (lf 34638576050203)) (node (lf 6778806307) (lf 1130517867491098672) (lf 6778806307) (lf 6778806307)) (node (lf 3408183) (lf 7969732118148251156512) (lf 3408183) (lf 3408183))) (node (node (lf 88521223348365) (lf 1008892084881145884) (lf 88521223348365) (lf 88521223348365)) (node (lf 14161633475) (lf 1026922976736215098) (lf 14161633475) (lf 14161633475)) (node (lf 7315742765) (lf 6493974564656153624584) (lf 7315742765) (lf 7315742765)) (node (lf 3359079) (lf 7969930279830390702118) (lf 3359079) (lf 3359079))) (node (node (lf 125905692565637) (lf 1117004865827602472) (lf 125905692565637) (lf 125905692565637)) (node (lf 1663170) (lf 126450951569498) (lf 1663170) (lf 1663170)) (node (lf 7986798679) (lf 6051225687487578062860) (lf 7986798679) (lf 7986798679)) (lf 837764092583575563))) (node (node (node (lf 42334217805837) (lf 112155286732824) (lf 42334217805837) (lf 42334217805837)) (node (lf 12953460909) (lf 1008906378532012084) (lf 12953460909) (lf 12953460909)) (node (lf 16711950553) (lf 1130522264061280282) (lf 16711950553) (lf 16711950553)) (node (lf 3293463) (lf 6272631657866327261206) (lf 3293463) (lf 3293463))) (node (node (lf 1237138) (lf 6715389547731715719196) (lf 1237138) (lf 1237138)) (node (lf 12953559197) (lf 9150503894947532996662) (lf 12953559197) (lf 12953559197)) (node (lf 13134604257418382180388) (lf 1130517868967493702) (lf 13134604257418382180388) (lf 13134604257418382180388)) (node (lf 3440961) (lf 7969849211738563002400) (lf 3440961) (lf 3440961))) (node (node (lf 4228112407) (lf 94563771711528) (lf 4228112407) (lf 4228112407)) (node (lf 13758931077) (lf 105560230543424) (lf 13758931077) (lf 13758931077)) (node (lf 7449927759) (lf 1044926382142177288) (lf 7449927759) (lf 7449927759)) (node (lf 3539313) (lf 7969930285327948841008) (lf 3539313) (lf 3539313))) (node (node (lf 26940786663461) (lf 1035953265466703912) (lf 26940786663461) (lf 26940786663461)) (node (lf 130306155323595) (lf 1130485978969063432) (lf 130306155323595) (lf 130306155323595)) (node (lf 1153058410315186392) (lf 936849886958714892) (lf 1153058410315186392) (lf 1153058410315186392)) (lf 102260621656075))))) (node (node (node (node (node (lf 90117) (lf 105559156588555) (lf 90117) (lf 90117)) (node (lf 1333088032240467976) (lf 837764092583641132) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 114912724033677) (lf 1130496974085505032) (lf 114912724033677) (lf 114912724033677)) (node (lf 2056379) (lf 8781541968785162420236) (lf 2056379) (lf 2056379))) (node (node (lf 112710479093893) (lf 7113965592) (lf 112710479093893) (lf 112710479093893)) (node (lf 3557187619) (lf 102260353220660) (lf 3557187619) (lf 3557187619)) (node (lf 12765561280206010400794) (lf 1130496975696117792) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3277083) (lf 8781388851895389683734) (lf 3277083) (lf 3277083))) (node (node (lf 13745439023113) (lf 8412490002516081475612) (lf 13745439023113) (lf 13745439023113)) (node (lf 4362592315) (lf 100062672371766) (lf 4362592315) (lf 4362592315)) (node (lf 130307497435301) (lf 138004280246352) (lf 130307497435301) (lf 130307497435301)) (node (lf 3178821) (lf 828753601907441700) (lf 3178821) (lf 3178821))) (node (node (lf 35736342732825) (lf 94565113888808) (lf 35736342732825) (lf 35736342732825)) (node (lf 125907840311429) (lf 1116998268758081600) (lf 125907840311429) (lf 125907840311429)) (node (lf 1958118) (lf 7305703361494888349704) (lf 1958118) (lf 1958118)) (node (lf 3252619) (lf 936853188446388286) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1335443) (lf 136347495612427) (lf 1335443) (lf 1335443)) (node (lf 24741897609229) (lf 7084387488397454164012) (lf 24741897609229) (lf 24741897609229)) (node (lf 7449731143) (lf 1130494775330652172) (lf 7449731143) (lf 7449731143)) (node (lf 17248821441) (lf 828750302298767380) (lf 17248821441) (lf 17248821441))) (node (node (lf 3288473613) (lf 1035930175722176536) (lf 3288473613) (lf 3288473613)) (node (lf 1499191) (lf 1026932871938015284) (lf 1499191) (lf 1499191)) (node (lf 712783) (lf 1130534359360454692) (lf 712783) (lf 712783)) (node (lf 3309863) (lf 972878684648833046) (lf 3309863) (lf 3309863))) (node (node (lf 85232590831888008332066826) (lf 819740901202378780) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 175926222913568) (lf 7527136375461634375738) (lf 175926222913568) (lf 175926222913568)) (node (lf 135805324288199) (lf 5903624711100845686792) (lf 135805324288199) (lf 135805324288199)) (node (lf 3342667) (lf 1071957877390688292) (lf 3342667) (lf 3342667))) (node (node (lf 1335331) (lf 100061598367784) (lf 1335331) (lf 1335331)) (node (lf 14564253833) (lf 8486529206778466173004) (lf 14564253833) (lf 14564253833)) (node (lf 974899) (lf 1044953869933281288) (lf 974899) (lf 974899)) (node (lf 3539325) (lf 7969885257028256448574) (lf 3539325) (lf 3539325)))) (node (node (node (lf 10000343173) (lf 85765396856856) (lf 10000343173) (lf 10000343173)) (node (lf 130303739076749) (lf 8265060173910305767468) (lf 130303739076749) (lf 130303739076749)) (node (lf 1728659) (lf 1130512368053829652) (lf 1728659) (lf 1728659)) (node (lf 3211529) (lf 1044926382947483668) (lf 3211529) (lf 3211529))) (node (node (lf 10134659219) (lf 126450683002904) (lf 10134659219) (lf 10134659219)) (node (lf 9076626847213796245654) (lf 1035951066443415604) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 141302345441441) (lf 1130514568553513002) (lf 141302345441441) (lf 141302345441441)) (node (lf 3178801) (lf 6125039693076896153626) (lf 3178801) (lf 3178801))) (node (node (lf 51129505521685) (lf 8265060165114212745244) (lf 51129505521685) (lf 51129505521685)) (node (lf 4765294659) (lf 102261695627322) (lf 4765294659) (lf 4765294659)) (node (lf 59930564976683) (lf 828744803935240200) (lf 59930564976683) (lf 59930564976683)) (node (lf 3178845) (lf 1044931881713664038) (lf 3178845) (lf 3178845))) (node (node (lf 55528088969251) (lf 1008911876090232872) (lf 55528088969251) (lf 55528088969251)) (node (lf 1663051) (lf 1117018059967332438) (lf 1663051) (lf 1663051)) (node (lf 991349) (lf 7969660049559096819724) (lf 991349) (lf 991349)) (lf 94560953106443))) (node (node (node (lf 79790579942186610048679940) (lf 94561490010136) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1958079) (lf 1008900881645305900) (lf 1958079) (lf 1958079)) (node (lf 1777753) (lf 1130491477735243802) (lf 1777753) (lf 1777753)) (node (lf 3326223) (lf 7969687076654419230742) (lf 3326223) (lf 3326223))) (node (node (lf 10537312403) (lf 774704900767809564) (lf 10537312403) (lf 10537312403)) (node (lf 1414162721943142426) (lf 864791189785149494) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 15369789635) (lf 138002669437008) (lf 15369789635) (lf 15369789635)) (node (lf 3440955) (lf 7969741125347505913888) (lf 3440955) (lf 3440955))) (node (node (lf 846764701413228692) (lf 8412724189696705167388) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 1459208065340948484) (lf 8412634137495366893632) (lf 1459208065340948484) (lf 1459208065340948484)) (node (lf 7315693613) (lf 1044923083607244808) (lf 7315693613) (lf 7315693613)) (node (lf 3391851) (lf 7969786166841337839658) (lf 3391851) (lf 3391851))) (node (node (lf 1026915284114751620) (lf 7114244136) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 51132458688581) (lf 1035951066711900256) (lf 51132458688581) (lf 51132458688581)) (node (lf 16577781943) (lf 8781343810401557757964) (lf 16577781943) (lf 16577781943)) (lf 102258474123275)))) (node (node (node (node (lf 155655) (lf 112156226453511) (lf 155655) (lf 155655)) (node (lf 58826892337187) (lf 94564040212524) (lf 58826892337187) (lf 58826892337187)) (node (lf 936861435992506508) (lf 1130511267736879112) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 2056429) (lf 6051207677487115059220) (lf 2056429) (lf 2056429))) (node (node (lf 112160656171140) (lf 918834384642424856) (lf 112160656171140) (lf 112160656171140)) (node (lf 3691405331) (lf 1116994970222805044) (lf 3691405331) (lf 3691405331)) (node (lf 6510321741) (lf 1130514567882424352) (lf 6510321741) (lf 6510321741)) (node (lf 3522845) (lf 7969741119849947774998) (lf 3522845) (lf 3522845))) (node (node (lf 48929945346057) (lf 918820090991247388) (lf 48929945346057) (lf 48929945346057)) (node (lf 4228341791) (lf 1035927976699183158) (lf 4228341791) (lf 4228341791)) (node (lf 1062975421309026468) (lf 5460866824533992112136) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3342661) (lf 1044926384021225508) (lf 3342661) (lf 3342661))) (node (node (lf 35736342700049) (lf 105557411659816) (lf 35736342700049) (lf 35736342700049)) (node (lf 12027736546106338197510) (lf 1035940071327055948) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7315529777) (lf 936849886690279432) (lf 7315529777) (lf 7315529777)) (node (lf 3449251) (lf 127556503666756) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1089541) (lf 125351037190155) (lf 1089541) (lf 1089541)) (node (lf 11068532859376786292748) (lf 8264979109117012951084) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 6510223437) (lf 1130512367516958732) (lf 6510223437) (lf 6510223437)) (node (lf 3195139) (lf 6272631656766815633428) (lf 3195139) (lf 3195139))) (node (node (lf 5435957257) (lf 105559156588568) (lf 5435957257) (lf 5435957257)) (node (lf 11437512780695877238806) (lf 6040502324) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 6510321745) (lf 1130507971215212582) (lf 6510321745) (lf 6510321745)) (node (lf 3457321) (lf 7969849206241004863510) (lf 3457321) (lf 3457321))) (node (node (lf 102265051635858) (lf 837755298638151708) (lf 102265051635858) (lf 102265051635858)) (node (lf 141300197744801) (lf 8412580091001303466042) (lf 141300197744801) (lf 141300197744801)) (node (lf 131407143297191) (lf 6493920521460625080328) (lf 131407143297191) (lf 131407143297191)) (node (lf 3211601) (lf 7674737337554715590692) (lf 3211601) (lf 3211601))) (node (node (lf 3422904355) (lf 100062672109608) (lf 3422904355) (lf 3422904355)) (node (lf 14027366537) (lf 1117004865827848268) (lf 14027366537) (lf 14027366537)) (node (lf 13651122103079349665842) (lf 5682263784414951669772) (lf 13651122103079349665842) (lf 13651122103079349665842)) (node (lf 3441023) (lf 1044953874094030918) (lf 3441023) (lf 3441023)))) (node (node (node (lf 11074117765) (lf 1026906483658555416) (lf 11074117765) (lf 11074117765)) (node (lf 8707709976289488486540) (lf 94564040491052) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14564237461) (lf 1130491477466808342) (lf 14564237461) (lf 14564237461)) (node (lf 3326217) (lf 828759098391920660) (lf 3326217) (lf 3326217))) (node (node (lf 10403111059) (lf 125351037190168) (lf 10403111059) (lf 10403111059)) (node (lf 12886417590) (lf 125351439925300) (lf 12886417590) (lf 12886417590)) (node (lf 140752589619360) (lf 1130534359763107882) (lf 140752589619360) (lf 140752589619360)) (node (lf 3375413) (lf 7453250302382673575962) (lf 3375413) (lf 3375413))) (node (node (lf 10478164982626875818004) (lf 9150503880653881835548) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 5570650179) (lf 1035930175722438714) (lf 5570650179) (lf 5570650179)) (node (lf 13355938164705535475754) (lf 1044917586049024008) (lf 13355938164705535475754) (lf 13355938164705535475754)) (node (lf 3490145) (lf 909828290939273254) (lf 3490145) (lf 3490145))) (node (node (lf 55528894308389) (lf 1116998268757737512) (lf 55528894308389) (lf 55528894308389)) (node (lf 99740291179273090748661770) (lf 1026943867054456922) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 991351) (lf 6272568601973985820684) (lf 991351) (lf 991351)) (lf 112155286634507))) (node (node (node (lf 9740061028098951421958) (lf 94564040146968) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 3288703017) (lf 9150611975841031946284) (lf 3288703017) (lf 3288703017)) (node (lf 66526963769369) (lf 1130500273828397082) (lf 66526963769369) (lf 66526963769369)) (node (lf 3227925) (lf 828750302432985110) (lf 3227925) (lf 3227925))) (node (node (lf 30238650343447) (lf 918820090991149084) (lf 30238650343447) (lf 30238650343447)) (node (lf 9224227824150619963546) (lf 8486367065097252634678) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1035953273856082082) (lf 1130512370872401982) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3244351) (lf 1044931881311010848) (lf 3244351) (lf 3244351))) (node (node (lf 2214846491) (lf 1026906484061798428) (lf 2214846491) (lf 2214846491)) (node (lf 1614019) (lf 1008911876090413120) (lf 1614019) (lf 1614019)) (node (lf 15906480301) (lf 828752500516749320) (lf 15906480301) (lf 15906480301)) (node (lf 3539307) (lf 882806693846089776) (lf 3539307) (lf 3539307))) (node (node (lf 10846928731713944436742) (lf 126450683035688) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 59928820162629) (lf 1117019159479009382) (lf 59928820162629) (lf 59928820162629)) (node (lf 206716307161204) (lf 8781388846397831544844) (lf 206716307161204) (lf 206716307161204)) (lf 6040223755)))) (node (node (node (node (lf 548875) (lf 112157300195339) (lf 548875) (lf 548875)) (node (lf 10994736881380117200906) (lf 1116987273641361452) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 5436465227) (lf 1130522262853320712) (lf 5436465227) (lf 5436465227)) (node (lf 1941693) (lf 7010438369321756573716) (lf 1941693) (lf 1941693))) (node (node (lf 139275) (lf 1026920777309929496) (lf 139275) (lf 139275)) (node (lf 12550824099) (lf 1008911876090232884) (lf 12550824099) (lf 12550824099)) (node (lf 6510305367) (lf 1130494776941264932) (lf 6510305367) (lf 6510305367)) (node (lf 3326241) (lf 8781415873493153955862) (lf 3326241) (lf 3326241))) (node (node (lf 48930482233353) (lf 1026906483658752028) (lf 48930482233353) (lf 48930482233353)) (node (lf 12953575607) (lf 8486511180285328752694) (lf 12953575607) (lf 12953575607)) (node (lf 61029808136231) (lf 6124949611188743929864) (lf 61029808136231) (lf 61029808136231)) (node (lf 3260743) (lf 7674638258362913259556) (lf 3260743) (lf 3260743))) (node (node (lf 87046201075363972919820304) (lf 123151745187880) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 14027382981) (lf 1026932871938129996) (lf 14027382981) (lf 14027382981)) (node (lf 202317522141232) (lf 7969849198544423469064) (lf 202317522141232) (lf 202317522141232)) (node (lf 3187075) (lf 972888582535184458) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4630585349) (lf 136347495645191) (lf 4630585349) (lf 4630585349)) (node (lf 95119232770189) (lf 864785692495446060) (lf 95119232770189) (lf 95119232770189)) (node (lf 15034097868) (lf 1130485979774369812) (lf 15034097868) (lf 15034097868)) (node (lf 3260675) (lf 7969732111551181389844) (lf 3260675) (lf 3260675))) (node (node (lf 82209907429036952849055752) (lf 112155958018072) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 105015777091751) (lf 7114244148) (lf 105015777091751) (lf 105015777091751)) (node (lf 6510223393) (lf 1130522264866586662) (lf 6510223393) (lf 6510223393)) (node (lf 3244331) (lf 1044943975268007958) (lf 3244331) (lf 3244331))) (node (node (lf 12483518610) (lf 7527136358968959959068) (lf 12483518610) (lf 12483518610)) (node (lf 106115288670369) (lf 8265060181606887161914) (lf 106115288670369) (lf 106115288670369)) (node (lf 9076843046387410583718) (lf 7969660047360073564168) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3227993) (lf 8781587017975575740452) (lf 3227993) (lf 3227993))) (node (node (lf 15235063971) (lf 102260621656104) (lf 15235063971) (lf 15235063971)) (node (lf 15638143185) (lf 7114276950) (lf 15638143185) (lf 15638143185)) (node (lf 2023603) (lf 6272559594774731063308) (lf 2023603) (lf 2023603)) (lf 94560952975371))) (node (node (node (lf 13221798021) (lf 100059182333976) (lf 13221798021) (lf 13221798021)) (node (lf 1450151) (lf 94565114232876) (lf 1450151) (lf 1450151)) (node (lf 14094467220) (lf 1130500273559961622) (lf 14094467220) (lf 14094467220)) (node (lf 3260685) (lf 972878684514615316) (lf 3260685) (lf 3260685))) (node (node (lf 14161240211) (lf 1026943867054456856) (lf 14161240211) (lf 14161240211)) (node (lf 16644571321) (lf 7527109351664846848054) (lf 16644571321) (lf 16644571321)) (node (lf 6913040483) (lf 1130512369932877872) (lf 6913040483) (lf 6913040483)) (node (lf 3506485) (lf 8781559990880253329434) (lf 3506485) (lf 3506485))) (node (node (lf 88521223397517) (lf 1035913683047989276) (lf 88521223397517) (lf 88521223397517)) (node (lf 13624729795) (lf 8486511182484352008250) (lf 13624729795) (lf 13624729795)) (node (lf 893035) (lf 7969687068957837836296) (lf 893035) (lf 893035)) (node (lf 3424613) (lf 1071957877524906022) (lf 3424613) (lf 3424613))) (node (node (lf 88255274378863047984037892) (lf 1026932871938015272) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 13691871426) (lf 1035953265466703962) (lf 13691871426) (lf 13691871426)) (node (lf 974951) (lf 7674521151578461880332) (lf 974951) (lf 974951)) (lf 136347495235595))) (node (node (node (lf 352267) (lf 1116987273641295896) (lf 352267) (lf 352267)) (node (lf 3288670225) (lf 918834384642424884) (lf 3288670225) (lf 3288670225)) (node (lf 1843417) (lf 1130512368456482842) (lf 1843417) (lf 1843417)) (node (lf 3211543) (lf 1044923084546768918) (lf 3211543) (lf 3211543))) (node (node (lf 84023517546408279848181766) (lf 1026906483658653724) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 12685107373) (lf 8265060179407863906358) (lf 12685107373) (lf 12685107373)) (node (lf 13134604257418382426148) (lf 1130534361105285182) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3350935) (lf 936849888300892192) (lf 3350935) (lf 3350935))) (node (node (lf 2080595991) (lf 837764092583575592) (lf 2080595991) (lf 2080595991)) (node (lf 15369543875) (lf 1008911876090445888) (lf 15369543875) (lf 15369543875)) (node (lf 909419) (lf 828753600028393480) (lf 909419) (lf 909419)) (node (lf 3441009) (lf 127555698294832) (lf 3441009) (lf 3441009))) (node (node (lf 127005875298467) (lf 1035951066443415592) (lf 127005875298467) (lf 127005875298467)) (node (lf 100344827939109294114947084) (lf 138004682154094) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 141303956185305) (lf 828759097855049740) (lf 141303956185305) (lf 141303956185305)) (lf 1008906378532012043)))) (node (node (node (node (lf 77978150488493595035746308) (lf 123151745466379) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 102266125508770) (lf 819749696221659180) (lf 102266125508770) (lf 102266125508770)) (node (lf 5302214727) (lf 1130485979237498892) (lf 5302214727) (lf 5302214727)) (node (lf 909375) (lf 6051225691885624573972) (lf 909375) (lf 909375))) (node (node (lf 647199) (lf 102260353220632) (lf 647199) (lf 647199)) (node (lf 1387172460461703204) (lf 1116998268757737524) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 794655) (lf 1130507971080994852) (lf 794655) (lf 794655)) (node (lf 3162407) (lf 855785094336987158) (lf 3162407) (lf 3162407))) (node (node (lf 1269787) (lf 819740899860201500) (lf 1269787) (lf 1269787)) (node (lf 35738356162593) (lf 1026920777712959542) (lf 35738356162593) (lf 35738356162593)) (node (lf 131407277777123) (lf 7453115184498247565320) (lf 131407277777123) (lf 131407277777123)) (node (lf 3195211) (lf 891813892295540772) (lf 3195211) (lf 3195211))) (node (node (lf 15033704604) (lf 837769590141796392) (lf 15033704604) (lf 15033704604)) (node (lf 14564335815) (lf 8412724216084984234060) (lf 14564335815) (lf 14564335815)) (node (lf 958547) (lf 7674755336560062316552) (lf 958547) (lf 958547)) (node (lf 3416479) (lf 1071971072872398928) (lf 3416479) (lf 3416479)))) (node (node (node (lf 2483200005) (lf 1117018059967332363) (lf 2483200005) (lf 2483200005)) (node (lf 97318390243469) (lf 864785693569187884) (lf 97318390243469) (lf 97318390243469)) (node (lf 5839151123) (lf 1130494775867523092) (lf 5839151123) (lf 5839151123)) (node (lf 3514795) (lf 7231871355800711905300) (lf 3514795) (lf 3514795))) (node (node (lf 5570207763) (lf 112157300195352) (lf 5570207763) (lf 5570207763)) (node (lf 135802102669463) (lf 126450683035700) (lf 135802102669463) (lf 135802102669463)) (node (lf 53332287299617) (lf 138001058709546) (lf 53332287299617) (lf 53332287299617)) (node (lf 3391789) (lf 1044953870872805398) (lf 3391789) (lf 3391789))) (node (node (lf 15944730714125) (lf 8412580074508629049372) (lf 15944730714125) (lf 15944730714125)) (node (lf 9445602264933595545760) (lf 102260621885498) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 15638257893) (lf 6051207670890045292552) (lf 15638257893) (lf 15638257893)) (node (lf 3391835) (lf 828759099599880230) (lf 3391835) (lf 3391835))) (node (node (lf 15235113123) (lf 1116994970222805032) (lf 15235113123) (lf 15235113123)) (node (lf 972891882010476680) (lf 123152416637014) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 1859795) (lf 7231790286609372577804) (lf 1859795) (lf 1859795)) (lf 85767678558219))) (node (node (node (lf 319495) (lf 123151745089560) (lf 319495) (lf 319495)) (node (lf 1564843) (lf 1035922479141044268) (lf 1564843) (lf 1564843)) (node (lf 48934106488855) (lf 1130514567211335702) (lf 48934106488855) (lf 48934106488855)) (node (lf 3211535) (lf 7969930269934786052116) (lf 3211535) (lf 3211535))) (node (node (lf 29139004497941) (lf 1035953265466703896) (lf 29139004497941) (lf 29139004497941)) (node (lf 32439015923739) (lf 8412553067204515938358) (lf 32439015923739) (lf 32439015923739)) (node (lf 7181492323) (lf 138004279984176) (lf 7181492323) (lf 7181492323)) (node (lf 3424567) (lf 1044925284241145888) (lf 3424567) (lf 3424567))) (node (node (lf 103914654638229) (lf 1026906483659063324) (lf 103914654638229) (lf 103914654638229)) (node (lf 15235375299) (lf 1035930175990972474) (lf 15235375299) (lf 15235375299)) (node (lf 893029) (lf 828750301493461000) (lf 893029) (lf 893029)) (node (lf 3408231) (lf 1044949473899970598) (lf 3408231) (lf 3408231))) (node (node (lf 94569074278532) (lf 6040502312) (lf 94569074278532) (lf 94569074278532)) (node (lf 1679437) (lf 1117019159478976602) (lf 1679437) (lf 1679437)) (node (lf 7986798647) (lf 6125012663782550487052) (lf 7986798647) (lf 7986798647)) (lf 864785690750451723))) (node (node (node (lf 80999653353768227677749252) (lf 5771788312) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12886352044) (lf 1026920777309929524) (lf 12886352044) (lf 12886352044)) (node (lf 6241869899) (lf 138004279803930) (lf 6241869899) (lf 6241869899)) (node (lf 3326231) (lf 6493992586751244533782) (lf 3326231) (lf 3326231))) (node (node (lf 12215050386) (lf 6862963500321660567580) (lf 12215050386) (lf 12215050386)) (node (lf 12684992669) (lf 100061598629942) (lf 12684992669) (lf 12684992669)) (node (lf 130307766132963) (lf 138004280164422) (lf 130307766132963) (lf 130307766132963)) (node (lf 3473729) (lf 7969930276531855818784) (lf 3473729) (lf 3473729))) (node (node (lf 253975) (lf 94564040146984) (lf 253975) (lf 253975)) (node (lf 1876165) (lf 1116998268757950528) (lf 1876165) (lf 1876165)) (node (lf 909391) (lf 6494019600652427411464) (lf 909391) (lf 909391)) (node (lf 3359091) (lf 1044949474571059248) (lf 3359091) (lf 3359091))) (node (node (lf 22542605918217) (lf 125351439925288) (lf 22542605918217) (lf 22542605918217)) (node (lf 114912724082829) (lf 1130488177992351752) (lf 114912724082829) (lf 114912724082829)) (node (lf 1153058410315186360) (lf 127555697999884) (lf 1153058410315186360) (lf 1153058410315186360)) (lf 1008908577555300359))))) (node (node (node (node (node (lf 155653) (lf 1008911876090232843) (lf 155653) (lf 155653)) (node (lf 1333091880732508168) (lf 864785690750517292) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 130306155323533) (lf 1130500272620437512) (lf 130306155323533) (lf 130306155323533)) (node (lf 893021) (lf 8781559983183671934988) (lf 893021) (lf 893021))) (node (node (lf 112711552835717) (lf 136347495333912) (lf 112711552835717) (lf 112711552835717)) (node (lf 3557187603) (lf 102260621656116) (lf 3557187603) (lf 3557187603)) (node (lf 6510321755) (lf 1130500274231050272) (lf 6510321755) (lf 6510321755)) (node (lf 3293467) (lf 6494001593950499291158) (lf 3293467) (lf 3293467))) (node (node (lf 48929945346069) (lf 774704904928591900) (lf 48929945346069) (lf 48929945346069)) (node (lf 4362592311) (lf 1116992771199778870) (lf 4362592311) (lf 4362592311)) (node (lf 1062977070778040516) (lf 1130534362313244752) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3195205) (lf 7305658340891777351716) (lf 3195205) (lf 3195205))) (node (node (lf 53328528777241) (lf 1116987273641295912) (lf 53328528777241) (lf 53328528777241)) (node (lf 15369543813) (lf 112156226535500) (lf 15369543813) (lf 15369543813)) (node (lf 7449976913) (lf 7969786148149640167432) (lf 7449976913) (lf 7449976913)) (node (lf 3375481) (lf 972881985465417790) (lf 3375481) (lf 3375481)))) (node (node (node (lf 1597587) (lf 123151745499143) (lf 1597587) (lf 1597587)) (node (lf 26941055082509) (lf 7527109346167288709164) (lf 26941055082509) (lf 26941055082509)) (node (lf 909391) (lf 1130496974353940492) (lf 909391) (lf 909391)) (node (lf 141303889002688) (lf 7969714097152671875092) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 5435957261) (lf 102261695397912) (lf 5435957261) (lf 5435957261)) (node (lf 34638307581975) (lf 1035940071326974004) (lf 34638307581975) (lf 34638307581975)) (node (lf 12913153246644708950046) (lf 1130496976098770982) (lf 12913153246644708950046) (lf 12913153246644708950046)) (node (lf 3326247) (lf 127555698081814) (lf 3326247) (lf 3326247))) (node (node (lf 85232590957989897477251082) (lf 9150404801462079504412) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 106115691421857) (lf 864793388808405050) (lf 106115691421857) (lf 106115691421857)) (node (lf 128108608413863) (lf 6051198663690790535176) (lf 128108608413863) (lf 128108608413863)) (node (lf 3375437) (lf 7969849213937586257956) (lf 3375437) (lf 3375437))) (node (node (lf 2617548835) (lf 1008906378532012072) (lf 2617548835) (lf 2617548835)) (node (lf 15637995657) (lf 1026932872340865100) (lf 15637995657) (lf 15637995657)) (node (lf 811091) (lf 8781623031379431981064) (lf 811091) (lf 811091)) (node (lf 3359103) (lf 1044943977952362558) (lf 3359103) (lf 3359103)))) (node (node (node (lf 11074084997) (lf 819740897712504856) (lf 11074084997) (lf 11074084997)) (node (lf 6936768500368374268044) (lf 8412634126500250615852) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14564352197) (lf 1130514567077117972) (lf 14564352197) (lf 14564352197)) (node (lf 3227913) (lf 6494019607249497178132) (lf 3227913) (lf 3227913))) (node (node (lf 10403094675) (lf 7114244120) (lf 10403094675) (lf 10403094675)) (node (lf 9076653869361651826838) (lf 123152416636980) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 141302345375905) (lf 1130517867088445482) (lf 141302345375905) (lf 141302345375905)) (node (lf 3211569) (lf 7674584209669826576410) (lf 3211569) (lf 3211569))) (node (node (lf 51129505521677) (lf 8412634117704157593628) (lf 51129505521677) (lf 51129505521677)) (node (lf 5033730115) (lf 1116994970223034426) (lf 5033730115) (lf 5033730115)) (node (lf 61030076604459) (lf 7010438362724686807048) (lf 61030076604459) (lf 61030076604459)) (node (lf 3277149) (lf 855785095410728998) (lf 3277149) (lf 3277149))) (node (node (lf 55528894275619) (lf 1026926274868150312) (lf 55528894275619) (lf 55528894275619)) (node (lf 58829979623499) (lf 126450951569494) (lf 58829979623499) (lf 58829979623499)) (node (lf 958565) (lf 1044916486805815308) (lf 958565) (lf 958565)) (lf 102258474024971))) (node (node (node (lf 9739988966106397196292) (lf 864785690750451736) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1450033) (lf 9150593961442522431532) (lf 1450033) (lf 1450033)) (node (lf 66526963769431) (lf 1130493676758532122) (lf 66526963769431) (lf 66526963769431)) (node (lf 3457297) (lf 6051252714582900473878) (lf 3457297) (lf 3457297))) (node (node (lf 10537312389) (lf 85765396955164) (lf 10537312389) (lf 10537312389)) (node (lf 105015911211163) (lf 864791190053584950) (lf 105015911211163) (lf 105015911211163)) (node (lf 15369789603) (lf 16846225592) (lf 15369789603) (lf 15369789603)) (node (lf 3473723) (lf 1044926383752790048) (lf 3473723) (lf 3473723))) (node (node (lf 846764701413228684) (lf 8486511165991677591580) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 11953940561512599404548) (lf 918839884214009920) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 7315497005) (lf 8781370829800298774536) (lf 7315497005) (lf 7315497005)) (node (lf 3441003) (lf 127555698245674) (lf 3441003) (lf 3441003))) (node (node (lf 125355869642884) (lf 136347495612456) (lf 125355869642884) (lf 125355869642884)) (node (lf 42336231399437) (lf 1117015860944126048) (lf 42336231399437) (lf 42336231399437)) (node (lf 136356019617974) (lf 6051252709085342334988) (lf 136356019617974) (lf 136356019617974)) (lf 105557411659787)))) (node (node (node (node (lf 286727) (lf 112156226453515) (lf 286727) (lf 286727)) (node (lf 58827831877675) (lf 1008900880973856812) (lf 58827831877675) (lf 58827831877675)) (node (lf 1062963875027697804) (lf 1130512367248523272) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 2056381) (lf 6124994653782087483412) (lf 2056381) (lf 2056381))) (node (node (lf 112161729912964) (lf 100061329932312) (lf 112161729912964) (lf 112161729912964)) (node (lf 12550856883) (lf 918839882200645684) (lf 12550856883) (lf 12550856883)) (node (lf 6510321693) (lf 1130522264463933472) (lf 6510321693) (lf 6510321693)) (node (lf 3178785) (lf 1044926383081701398) (lf 3178785) (lf 3178785))) (node (node (lf 18143619751945) (lf 85767678754844) (lf 18143619751945) (lf 18143619751945)) (node (lf 4228309023) (lf 100062672404534) (lf 4228309023) (lf 4228309023)) (node (lf 1062977070777794724) (lf 5682227753418909384712) (lf 1062977070777794724) (lf 1062977070777794724)) (node (lf 3162439) (lf 7969759141945038684196) (lf 3162439) (lf 3162439))) (node (node (lf 53330676293657) (lf 112155286732840) (lf 53330676293657) (lf 53330676293657)) (node (lf 12027736550504854511622) (lf 112157300277324) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 202317522370640) (lf 972878683709308936) (lf 202317522370640) (lf 202317522370640)) (node (lf 3473785) (lf 972886383511928902) (lf 3473785) (lf 3473785)))) (node (node (node (lf 872488965) (lf 126450683035659) (lf 872488965) (lf 872488965)) (node (lf 11068532857727317475340) (lf 8412553061706957799468) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 5436448785) (lf 1130514566540247052) (lf 5436448785) (lf 5436448785)) (node (lf 3219847) (lf 6493992585651732906004) (lf 3219847) (lf 3219847))) (node (node (lf 3288604689) (lf 1008911876090232856) (lf 3288604689) (lf 3288604689)) (node (lf 105015777091763) (lf 123151745466420) (lf 105015777091763) (lf 105015777091763)) (node (lf 6510321697) (lf 1130512369261789222) (lf 6510321697) (lf 6510321697)) (node (lf 3522857) (lf 7453367393773962166294) (lf 3522857) (lf 3522857))) (node (node (lf 10470252690) (lf 8264979100320919928860) (lf 10470252690) (lf 10470252690)) (node (lf 106115557171377) (lf 8486367067296275890234) (lf 106115557171377) (lf 106115557171377)) (node (lf 9076870068535266394310) (lf 828743704423596040) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3244369) (lf 8781541981979301953572) (lf 3244369) (lf 3244369))) (node (node (lf 11208532131) (lf 1116992771199516712) (lf 11208532131) (lf 11208532131)) (node (lf 15638143173) (lf 123151745499222) (lf 15638143173) (lf 15638143173)) (node (lf 2056439) (lf 5903624713299868942348) (lf 2056439) (lf 2056439)) (node (lf 3473791) (lf 1071984268219891786) (lf 3473791) (lf 3473791)))) (node (node (node (lf 13221601413) (lf 85769020735512) (lf 13221601413) (lf 13221601413)) (node (lf 8707709974640019669132) (lf 1008900880974135340) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14497235140) (lf 1130493676490096662) (lf 14497235140) (lf 14497235140)) (node (lf 3178765) (lf 7969786154746709934100) (lf 3178765) (lf 3178765))) (node (node (lf 12013723795) (lf 126450683035672) (lf 12013723795) (lf 12013723795)) (node (lf 136352328261814) (lf 1117018059967332404) (lf 136352328261814) (lf 136352328261814)) (node (lf 140752589553824) (lf 138001058758704) (lf 140752589553824) (lf 140752589553824)) (node (lf 3391797) (lf 828759098794573850) (lf 3391797) (lf 3391797))) (node (node (lf 10478164982626875817996) (lf 85767947468828) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 6644392003) (lf 102261695660090) (lf 6644392003) (lf 6644392003)) (node (lf 13355938164705535279146) (lf 8781325793804024987656) (lf 13355938164705535279146) (lf 13355938164705535279146)) (node (lf 3514795) (lf 936849888703545382) (lf 3514795) (lf 3514795))) (node (node (lf 55528894341157) (lf 112155958018088) (lf 55528894341157) (lf 55528894341157)) (node (lf 99740291233317385855918090) (lf 1035951066443415642) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 8121147495) (lf 6493929530858903093260) (lf 8121147495) (lf 8121147495)) (lf 123151745089543))) (node (node (node (lf 1122436) (lf 1008900880973791256) (lf 1122436) (lf 1122436)) (node (lf 4362477613) (lf 1035922479409578028) (lf 4362477613) (lf 4362477613)) (node (lf 1549291054346977304) (lf 138001058578458) (lf 1549291054346977304) (lf 1549291054346977304)) (node (lf 3277077) (lf 7010483406417541988374) (lf 3277077) (lf 3277077))) (node (node (lf 47832447000599) (lf 85767678656540) (lf 47832447000599) (lf 47832447000599)) (node (lf 9224218816401005428890) (lf 864791191127326774) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1876069) (lf 1130514569895690302) (lf 1876069) (lf 1876069)) (node (lf 3277119) (lf 8781442900588476366880) (lf 3277119) (lf 3277119))) (node (node (lf 2214846487) (lf 1035913683316555804) (lf 2214846487) (lf 2214846487)) (node (lf 15369543875) (lf 1026926274868330560) (lf 15369543875) (lf 15369543875)) (node (lf 130307430383788) (lf 7305649318299359805448) (lf 130307430383788) (lf 130307430383788)) (node (lf 3285391) (lf 891813893100847152) (lf 3285391) (lf 3285391))) (node (node (lf 10847144904496058220550) (lf 7114276904) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 44535388872717) (lf 137997837049864) (lf 44535388872717) (lf 44535388872717)) (node (lf 1693419988264583256) (lf 828753600296828940) (lf 1693419988264583256) (lf 1693419988264583256)) (lf 136347495333899)))) (node (node (node (node (lf 286739) (lf 1117004865827602443) (lf 286739) (lf 286739)) (node (lf 12550774955) (lf 7084369473998944649260) (lf 12550774955) (lf 12550774955)) (node (lf 5436465223) (lf 138004279656456) (lf 5436465223) (lf 5436465223)) (node (lf 140754267504828) (lf 7674521155976508391444) (lf 140754267504828) (lf 140754267504828))) (node (node (lf 253969) (lf 1035927976698888216) (lf 253969) (lf 253969)) (node (lf 12550824083) (lf 1026926274868150324) (lf 12550824083) (lf 12550824083)) (node (lf 794715) (lf 1130496975964553252) (lf 794715) (lf 794715)) (node (lf 3178789) (lf 828759098526138390) (lf 3178789) (lf 3178789))) (node (node (lf 10330320810210796666888) (lf 1116978477548339228) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 12819325111) (lf 1008906379203444790) (lf 12819325111) (lf 12819325111)) (node (lf 13208400242012121219142) (lf 6272523563778688778248) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3293511) (lf 7969786163542802956324) (lf 3293511) (lf 3293511))) (node (node (lf 87046201075363972919787536) (lf 125351036878888) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 14564253893) (lf 1035940071327088716) (lf 14564253893) (lf 14564253893)) (node (lf 202317387923504) (lf 7453367386077380771848) (lf 202317387923504) (lf 202317387923504)) (node (lf 3219847) (lf 127556906319946) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1409392645) (lf 136347495645195) (lf 1409392645) (lf 1409392645)) (node (lf 130303739125925) (lf 8265006130714777223212) (lf 130303739125925) (lf 130303739125925)) (node (lf 1728595) (lf 1130488178797658132) (lf 1728595) (lf 1728595)) (node (lf 3318163) (lf 1044925283435839508) (lf 3318163) (lf 3318163))) (node (node (lf 1204243) (lf 112156226453528) (lf 1204243) (lf 1204243)) (node (lf 105015777091735) (lf 136347495612468) (lf 105015777091735) (lf 105015777091735)) (node (lf 53332555800657) (lf 138004279902246) (lf 53332555800657) (lf 53332555800657)) (node (lf 3260715) (lf 7674755344256643710998) (lf 3260715) (lf 3260715))) (node (node (lf 1286173) (lf 864776896133988380) (lf 1286173) (lf 1286173)) (node (lf 141300197695665) (lf 8412634134196832010298) (lf 141300197695665) (lf 141300197695665)) (node (lf 9076870068535266164902) (lf 1044916486537379848) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3277145) (lf 8781623046772594769956) (lf 3277145) (lf 3277145))) (node (node (lf 12013854883) (lf 1008908577555300392) (lf 12013854883) (lf 12013854883)) (node (lf 14564335753) (lf 136347495645270) (lf 14564335753) (lf 14564335753)) (node (lf 2056419) (lf 6493920523659648335884) (lf 2056419) (lf 2056419)) (lf 6039994375))) (node (node (node (lf 7231862348606289805445) (lf 105557411561496) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1564849) (lf 1116987273641639980) (lf 1564849) (lf 1564849)) (node (lf 14497120404) (lf 138001058545686) (lf 14497120404) (lf 14497120404)) (node (lf 3293453) (lf 7969849205141493235732) (lf 3293453) (lf 3293453))) (node (node (lf 1220629) (lf 1035951066443415576) (lf 1220629) (lf 1220629)) (node (lf 1531963) (lf 837769592020877366) (lf 1531963) (lf 1531963)) (node (lf 7181475939) (lf 1130514568956166192) (lf 7181475939) (lf 7181475939)) (node (lf 3522869) (lf 6125057710773940551712) (lf 3522869) (lf 3522869))) (node (node (lf 103914654638235) (lf 85769021210652) (lf 103914654638235) (lf 103914654638235)) (node (lf 14161600707) (lf 1008908578226700346) (lf 14161600707) (lf 14161600707)) (node (lf 7315742821) (lf 6051252706886319079432) (lf 7315742821) (lf 7315742821)) (node (lf 3457381) (lf 1044939578295173158) (lf 3457381) (lf 3457381))) (node (node (lf 88255274414894044026257412) (lf 1035940071326973992) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1671371) (lf 125351439925338) (lf 1671371) (lf 1671371)) (node (lf 974935) (lf 7969669056758351577100) (lf 974935) (lf 974935)) (lf 94561490010119))) (node (node (node (lf 614411) (lf 102258474123288) (lf 614411) (lf 614411)) (node (lf 4362477585) (lf 100061329932340) (lf 4362477585) (lf 4362477585)) (node (lf 16711950553) (lf 1130514567479771162) (lf 16711950553) (lf 16711950553)) (node (lf 3227927) (lf 8781370837496880168982) (lf 3227927) (lf 3227927))) (node (node (lf 84023517546408279781031942) (lf 85769020833820) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12685107357) (lf 8412634131997808754742) (lf 12685107357) (lf 12685107357)) (node (lf 13134604253569890156580) (lf 1130534361507938372) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3375425) (lf 972878685319921696) (lf 3375425) (lf 3375425))) (node (node (lf 4228112411) (lf 864785690750451752) (lf 4228112411) (lf 4228112411)) (node (lf 1679557) (lf 1026926274868363328) (lf 1679557) (lf 1679557)) (node (lf 7449960527) (lf 7305658325498614562824) (lf 7449960527) (lf 7449960527)) (node (lf 3457393) (lf 1071957878195994672) (lf 3457393) (lf 3457393))) (node (node (lf 15503646887) (lf 123152416636968) (lf 15503646887) (lf 15503646887)) (node (lf 100344827939107644646129676) (lf 1130480481410842632) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 141303956185273) (lf 7969786150348663422988) (lf 141303956185273) (lf 141303956185273)) (lf 1116992771199516683)))) (node (node (node (node (lf 1204357) (lf 126450683002891) (lf 1204357) (lf 1204357)) (node (lf 1417261) (lf 8264961094718503436332) (lf 1417261) (lf 1417261)) (node (lf 647243) (lf 1130488178260787212) (lf 647243) (lf 647243)) (node (lf 210014640652350) (lf 6125012668180596998164) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 9961593097067841011718) (lf 102260621656088) (lf 9961593097067841011718) (lf 9961593097067841011718)) (node (lf 1387172460461703188) (lf 112155958018100) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 745559) (lf 1130511269615927332) (lf 745559) (lf 745559)) (node (lf 3211559) (lf 891813891356016662) (lf 3211559) (lf 3211559))) (node (node (lf 32437539397651) (lf 819740900128636956) (lf 32437539397651) (lf 32437539397651)) (node (lf 175926223028272) (lf 1035927976967716918) (lf 175926223028272) (lf 175926223028272)) (node (lf 128108608643271) (lf 7674476113383164837896) (lf 128108608643271) (lf 128108608643271)) (node (lf 3244363) (lf 936849888569327652) (lf 3244363) (lf 3244363))) (node (node (lf 123158188531868) (lf 864791188308672552) (lf 123158188531868) (lf 123158188531868)) (node (lf 15638077639) (lf 8486511192379956658252) (lf 15638077639) (lf 15638077639)) (node (lf 958515) (lf 7969903241739952013320) (lf 958515) (lf 958515)) (node (lf 3441021) (lf 127557845844056) (lf 3441021) (lf 3441021)))) (node (node (node (lf 4630683653) (lf 136347495776267) (lf 4630683653) (lf 4630683653)) (node (lf 130304007577765) (lf 9150449846254446313516) (lf 130304007577765) (lf 130304007577765)) (node (lf 6107586627) (lf 1130496974890811412) (lf 6107586627) (lf 6107586627)) (node (lf 3547567) (lf 7305658332095684329492) (lf 3547567) (lf 3547567))) (node (node (lf 1812127763) (lf 6040502296) (lf 1812127763) (lf 1812127763)) (node (lf 7010591510958326464662) (lf 7114276916) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12986944727638820388896) (lf 1130507971483648042) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3440941) (lf 8781623039076013375510) (lf 3440941) (lf 3440941))) (node (node (lf 51129237069845) (lf 9150449837458353291292) (lf 51129237069845) (lf 51129237069845)) (node (lf 9445602264933595480224) (lf 1008908577555529786) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 16712016103) (lf 6124994647185017716744) (lf 16712016103) (lf 16712016103)) (node (lf 3440987) (lf 7305703377987562766374) (lf 3440987) (lf 3440987))) (node (node (lf 8338730055520019054755) (lf 918839882200645672) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1044949476048404616) (lf 1117015860944044118) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 1859763) (lf 7305577262904345001996) (lf 1859763) (lf 1859763)) (lf 85767946993675))) (node (node (node (lf 581639) (lf 125351036780568) (lf 581639) (lf 581639)) (node (lf 1958059) (lf 94565114265644) (lf 1958059) (lf 1958059)) (node (lf 5839151175) (lf 1130522263792844822) (lf 5839151175) (lf 5839151175)) (node (lf 3244303) (lf 1044949472692011028) (lf 3244303) (lf 3244303))) (node (node (lf 29139004465157) (lf 125351439925272) (lf 29139004465157) (lf 29139004465157)) (node (lf 1414164371814629418) (lf 8486340043499488362550) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 7181459523) (lf 1130534360165761072) (lf 7181459523) (lf 7181459523)) (node (lf 3522871) (lf 6494001599448057430048) (lf 3522871) (lf 3522871))) (node (node (lf 103914654638221) (lf 1035913683048022044) (lf 103914654638221) (lf 103914654638221)) (node (lf 8338874188302428700867) (lf 918839882871832640) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 893005) (lf 7010483398720960593928) (lf 893005) (lf 893005)) (node (lf 3424615) (lf 1044953871946547238) (lf 3424615) (lf 3424615))) (node (node (lf 125355869642914) (lf 123151745466408) (lf 125355869642914) (lf 125355869642914)) (node (lf 44535388921925) (lf 136347495776346) (lf 44535388921925) (lf 44535388921925)) (node (lf 7986667575) (lf 6272586616372495335436) (lf 7986667575) (lf 7986667575)) (lf 1008900880973791243))) (node (node (node (lf 81000833945388945089052676) (lf 6040223768) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1466419) (lf 1035927976698888244) (lf 1466419) (lf 1466419)) (node (lf 6241869851) (lf 1130534358689366042) (lf 6241869851) (lf 6241869851)) (node (lf 3490073) (lf 7674584207470803320854) (lf 3490073) (lf 3490073))) (node (node (lf 1491095) (lf 7527046286976412385308) (lf 1491095) (lf 1491095)) (node (lf 1564735) (lf 1008906378532274230) (lf 1564735) (lf 1564735)) (node (lf 130307766132933) (lf 1130534361642156102) (lf 130307766132933) (lf 130307766132933)) (node (lf 3506497) (lf 1044949473497317408) (lf 3506497) (lf 3506497))) (node (node (lf 516127) (lf 1008900880973791272) (lf 516127) (lf 516127)) (node (lf 1613957) (lf 8412724209487914467392) (lf 1613957) (lf 1613957)) (node (lf 7449960551) (lf 7453250292487068925960) (lf 7449960551) (lf 7449960551)) (node (lf 3391859) (lf 8781623053369664536624) (lf 3391859) (lf 3391859))) (node (node (lf 26940786663433) (lf 1117018059967332392) (lf 26940786663433) (lf 26940786663433)) (node (lf 112713566560397) (lf 1130491476527284232) (lf 112713566560397) (lf 112713566560397)) (node (lf 1153058410315055288) (lf 7453340366678639755276) (lf 1153058410315055288) (lf 1153058410315055288)) (lf 1008908577555300363))))) (node (node (node (node (node (lf 286725) (lf 1026926274868150279) (lf 286725) (lf 286725)) (node (lf 1333091880732491784) (lf 918828887084269612) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 130305886822541) (lf 138001058430984) (lf 130305886822541) (lf 130305886822541)) (node (lf 208914994790492) (lf 1071984264059142156) (lf 208914994790492) (lf 208914994790492))) (node (node (lf 112711552966797) (lf 837769590141796376) (lf 112711552966797) (lf 112711552966797)) (node (lf 3959873587) (lf 1008908577555300404) (lf 3959873587) (lf 3959873587)) (node (lf 6241869901) (lf 1130507970812559392) (lf 6241869901) (lf 6241869901)) (node (lf 3440925) (lf 828753600967917590) (lf 3440925) (lf 3440925))) (node (node (lf 18143619768329) (lf 819740897712701468) (lf 18143619768329) (lf 18143619768329)) (node (lf 4362592287) (lf 1008906378532306998) (lf 4362592287) (lf 4362592287)) (node (lf 1062977070778040484) (lf 130857453920366) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3227973) (lf 7674593222366639472676) (lf 3227973) (lf 3227973))) (node (node (lf 35736342732817) (lf 100059182432296) (lf 35736342732817) (lf 35736342732817)) (node (lf 1630279) (lf 1008918473160179788) (lf 1630279) (lf 1630279)) (node (lf 7449976881) (lf 1044931879700398088) (lf 7449976881) (lf 7449976881)) (node (lf 3408249) (lf 127556101013566) (lf 3408249) (lf 3408249)))) (node (node (node (lf 1597603) (lf 123151745499147) (lf 1597603) (lf 1597603)) (node (lf 11068262641749675245580) (lf 837764094462738476) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 1712209) (lf 1130500272888872972) (lf 1712209) (lf 1712209)) (node (lf 3162371) (lf 1044923084412551188) (lf 3162371) (lf 3162371))) (node (node (lf 2214731785) (lf 918839882200645656) (lf 2214731785) (lf 2214731785)) (node (lf 11437512784544503578662) (lf 112157300195380) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1843297) (lf 1130500274633703462) (lf 1843297) (lf 1843297)) (node (lf 3408169) (lf 1071957876451164182) (lf 3408169) (lf 3408169))) (node (node (lf 85232590957989897410068490) (lf 7527109337371195686940) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 106115691389105) (lf 864793389076840506) (lf 106115691389105) (lf 106115691389105)) (node (lf 131407143526599) (lf 6124985639985762959368) (lf 131407143526599) (lf 131407143526599)) (node (lf 3490125) (lf 7969876235535350530084) (lf 3490125) (lf 3490125))) (node (node (lf 2885984291) (lf 1026920777309929512) (lf 2885984291) (lf 2885984291)) (node (lf 14564335813) (lf 9150611993433217990732) (lf 14564335813) (lf 14564335813)) (node (lf 811059) (lf 1071984263790706696) (lf 811059) (lf 811059)) (node (lf 3383707) (lf 1071984267414585406) (lf 3383707) (lf 3383707)))) (node (node (node (lf 13221568645) (lf 837755296490422296) (lf 13221568645) (lf 13221568645)) (node (lf 8707709976289488486564) (lf 918828889097732140) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14564352149) (lf 1130534358286712852) (lf 14564352149) (lf 14564352149)) (node (lf 3260681) (lf 7453250299084138692628) (lf 3260681) (lf 3260681))) (node (node (lf 12013707411) (lf 136347495612440) (lf 12013707411) (lf 12013707411)) (node (lf 9076653868811560468630) (lf 1117015860944044084) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 140752589619408) (lf 1130522265135022122) (lf 140752589619408) (lf 140752589619408)) (node (lf 3244337) (lf 7969732114849716273178) (lf 3244337) (lf 3244337))) (node (node (lf 51129237020685) (lf 8486421093999130017820) (lf 51129237020685) (lf 51129237020685)) (node (lf 5570601027) (lf 1008908577555562554) (lf 5570601027) (lf 5570601027)) (node (lf 58830516477995) (lf 7674521149379438624776) (lf 58830516477995) (lf 58830516477995)) (node (lf 3277151) (lf 882806693175001126) (lf 3277151) (lf 3277151))) (node (node (lf 29140078370853) (lf 1035933474257109032) (lf 29140078370853) (lf 29140078370853)) (node (lf 58829979607107) (lf 1117019159478976598) (lf 58829979607107) (lf 58829979607107)) (node (lf 958517) (lf 8781316788803793485836) (lf 958517) (lf 958517)) (lf 105557411561483))) (node (node (node (lf 9740061023700435124228) (lf 918828887084204056) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 35737416605737) (lf 8486529189186280128556) (lf 35737416605737) (lf 35737416605737)) (node (lf 53332287348761) (lf 1130494776270176282) (lf 53332287348761) (lf 53332287348761)) (node (lf 3178773) (lf 6125039690877872898070) (lf 3178773) (lf 3178773))) (node (node (lf 85771907383428) (lf 819740897712603164) (lf 85771907383428) (lf 85771907383428)) (node (lf 9224227824150620029098) (lf 8265006136212335362102) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 15504007363) (lf 138004682702958) (lf 15504007363) (lf 15504007363)) (node (lf 3522875) (lf 7453250305681208459296) (lf 3522875) (lf 3522875))) (node (node (lf 846763051944411276) (lf 1008892085552283676) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1459221259480481796) (lf 9150503900445091135552) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 15906676941) (lf 6272631650169745866760) (lf 15906676941) (lf 15906676941)) (node (lf 3457387) (lf 7453367404769078444074) (lf 3457387) (lf 3457387))) (node (node (lf 1368103) (lf 123151745499176) (lf 1368103) (lf 1368103)) (node (lf 51132458688525) (lf 1035953265735155812) (lf 51132458688525) (lf 51132458688525)) (node (lf 2039929) (lf 6125039685380314759180) (lf 2039929) (lf 2039929)) (lf 5771788295)))) (node (node (node (node (lf 155659) (lf 1026932871938015239) (lf 155659) (lf 155659)) (node (lf 10994520700901422022666) (lf 1026915279751774252) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 1062962225558880396) (lf 1130514566271811592) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2105581) (lf 6493929535256949604372) (lf 2105581) (lf 2105581))) (node (node (lf 112161730035853) (lf 100061598367768) (lf 112161730035853) (lf 112161730035853)) (node (lf 12282388643) (lf 105558888153140) (lf 12282388643) (lf 12282388643)) (node (lf 6241755165) (lf 138004279853088) (lf 6241755165) (lf 6241755165)) (node (lf 3244321) (lf 6494019608349008805910) (lf 3244321) (lf 3244321))) (node (node (lf 48930482233365) (lf 85767947190300) (lf 48930482233365) (lf 48930482233365)) (node (lf 11732417495893935570974) (lf 1116992771199811638) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 1892455) (lf 5903588682303826657288) (lf 1892455) (lf 1892455)) (node (lf 3211591) (lf 828759099465662500) (lf 3211591) (lf 3211591))) (node (node (lf 87045020344130017658339344) (lf 5771788328) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 15503777987) (lf 1117004865827684428) (lf 15503777987) (lf 15503777987)) (node (lf 202317522370608) (lf 127555697967112) (lf 202317522370608) (lf 202317522370608)) (node (lf 3506553) (lf 127556637884486) (lf 3506553) (lf 3506553)))) (node (node (node (lf 1409359877) (lf 7114276871) (lf 1409359877) (lf 1409359877)) (node (lf 11068532859376786243596) (lf 837764095804915756) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 12396644407632502292496) (lf 1071933684980760588) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 3227907) (lf 7010501419716539875348) (lf 3227907) (lf 3227907))) (node (node (lf 5436088337) (lf 1026926274868150296) (lf 5436088337) (lf 5436088337)) (node (lf 101717107957927) (lf 125351037157428) (lf 101717107957927) (lf 101717107957927)) (node (lf 6510288977) (lf 1130514568285077542) (lf 6510288977) (lf 6510288977)) (node (lf 3162411) (lf 7674728322658879438870) (lf 3162411) (lf 3162411))) (node (node (lf 12483526811) (lf 8412553052910864777244) (lf 12483526811) (lf 12483526811)) (node (lf 106115557171361) (lf 9150449853951027707962) (lf 106115557171361) (lf 106115557171361)) (node (lf 9076870068535266394278) (lf 7010429355525432049672) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3342673) (lf 7969930278730879074340) (lf 3342673) (lf 3342673))) (node (node (lf 11476967587) (lf 864793387331960872) (lf 11476967587) (lf 11476967587)) (node (lf 14564237449) (lf 125351037190230) (lf 14564237449) (lf 14564237449)) (node (lf 2023651) (lf 6051198665889813790732) (lf 2023651) (lf 2023651)) (node (lf 3539327) (lf 1071984268622544976) (lf 3539327) (lf 3539327)))) (node (node (node (lf 11074183301) (lf 94560953106456) (lf 11074183301) (lf 11074183301)) (node (lf 8707709976289488437388) (lf 1026915279752052780) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14497235092) (lf 1130494776001740822) (lf 14497235092) (lf 14497235092)) (node (lf 3195149) (lf 1044931880505704468) (lf 3195149) (lf 3195149))) (node (node (lf 14161207443) (lf 7114276888) (lf 14161207443) (lf 14161207443)) (node (lf 16644513974) (lf 136347495776308) (lf 16644513974) (lf 16644513974)) (node (lf 1153045214162190496) (lf 1130507971886301232) (lf 1153045214162190496) (lf 1153045214162190496)) (node (lf 3424565) (lf 7674638252865355120666) (lf 3424565) (lf 3424565))) (node (node (lf 10478164980977407000588) (lf 1008892084881113116) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 13356277955) (lf 1116994970223067194) (lf 13356277955) (lf 13356277955)) (node (lf 13355929156955920744490) (lf 5903651732698609958920) (lf 13355929156955920744490) (lf 13355929156955920744490)) (node (lf 3375461) (lf 972878685722574886) (lf 3375461) (lf 3375461))) (node (node (lf 55528894275589) (lf 112156226453544) (lf 55528894275589) (lf 55528894275589)) (node (lf 99740291233317385788735498) (lf 123152416637018) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 8121147479) (lf 7231799293808627335180) (lf 8121147479) (lf 8121147479)) (lf 123151745089547))) (node (node (node (lf 106507) (lf 1026915279751708696) (lf 106507) (lf 106507)) (node (lf 35737416572945) (lf 1116987273641803820) (lf 35737416572945) (lf 35737416572945)) (node (lf 1549304248486510616) (lf 1130507970409906202) (lf 1549304248486510616) (lf 1549304248486510616)) (node (lf 3326229) (lf 7674566193072293806102) (lf 3326229) (lf 3326229))) (node (node (lf 84022336846697872777953286) (lf 85767947091996) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 9224227823600260169882) (lf 918834385313693750) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 55531981545509) (lf 1130517868430622782) (lf 55531981545509) (lf 55531981545509)) (node (lf 3309887) (lf 882806692772347936) (lf 3309887) (lf 3309887))) (node (node (lf 4228128799) (lf 94561490010152) (lf 4228128799) (lf 4228128799)) (node (lf 13758931139) (lf 1035933474257289280) (lf 13758931139) (lf 13758931139)) (node (lf 1957999) (lf 7969732104954111623176) (lf 1957999) (lf 1957999)) (node (lf 3375473) (lf 936849889374634032) (lf 3375473) (lf 3375473))) (node (node (lf 10847144912192706764806) (lf 136347495645224) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 51132727140365) (lf 137999045009434) (lf 51132727140365) (lf 51132727140365)) (node (lf 206716307144792) (lf 7453250294686092181516) (lf 206716307144792) (lf 206716307144792)) (lf 864791188308672519)))) (node (node (node (node (lf 548883) (lf 6040502279) (lf 548883) (lf 548883)) (node (lf 102815948431523) (lf 7527091331768779194412) (lf 102815948431523) (lf 102815948431523)) (node (lf 663631) (lf 1130534357481406472) (lf 663631) (lf 663631)) (node (lf 974959) (lf 7969669061156398088212) (lf 974959) (lf 974959))) (node (node (lf 647185) (lf 100062672109592) (lf 647185) (lf 647185)) (node (lf 837769598262853778) (lf 1035933474257109044) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 794711) (lf 1130500274499485732) (lf 794711) (lf 794711)) (node (lf 3195173) (lf 7674638250666331865110) (lf 3195173) (lf 3195173))) (node (node (lf 10330573015638421454868) (lf 7084369465202851627036) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 105565935583414) (lf 9150593966940080570422) (lf 105565935583414) (lf 105565935583414)) (node (lf 13208400242012121219110) (lf 6493884492663606050824) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3342663) (lf 1044931881579446308) (lf 3342663) (lf 3342663))) (node (node (lf 123708011454621) (lf 126450682724392) (lf 123708011454621) (lf 123708011454621)) (node (lf 15637995717) (lf 112157300310092) (lf 15637995717) (lf 15637995717)) (node (lf 974965) (lf 7674728314962298044424) (lf 974965) (lf 974965)) (node (lf 3375485) (lf 972891881070067792) (lf 3375485) (lf 3375485)))) (node (node (node (lf 2483134469) (lf 1026943867054456839) (lf 2483134469) (lf 2483134469)) (node (lf 130303739125901) (lf 8412580083304722071596) (lf 130303739125901) (lf 130303739125901)) (node (lf 6107619411) (lf 1130491477332590612) (lf 6107619411) (lf 6107619411)) (node (lf 3449251) (lf 6494001592850987663380) (lf 3449251) (lf 3449251))) (node (node (lf 1543675923) (lf 1026932871938015256) (lf 1543675923) (lf 1543675923)) (node (lf 101717107859607) (lf 123151745499188) (lf 101717107859607) (lf 101717107859607)) (node (lf 53332555800609) (lf 1130534359494672422) (lf 53332555800609) (lf 53332555800609)) (node (lf 3309867) (lf 7969903249436533407766) (lf 3309867) (lf 3309867))) (node (node (lf 18143888236565) (lf 864776896402423836) (lf 18143888236565) (lf 18143888236565)) (node (lf 141300197630113) (lf 918836585679126586) (lf 141300197630113) (lf 141300197630113)) (node (lf 9076870067985174806694) (lf 5682272789415183171592) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3342681) (lf 1071984265669754916) (lf 3342681) (lf 3342681))) (node (node (lf 15235080355) (lf 1026922976333217832) (lf 15235080355) (lf 15235080355)) (node (lf 15638077577) (lf 1026943867054456918) (lf 15638077577) (lf 15638077577)) (node (lf 2056403) (lf 828743704692031500) (lf 2056403) (lf 2056403)) (lf 7113736203))) (node (node (node (lf 73735) (lf 5771690008) (lf 73735) (lf 73735)) (node (lf 1958065) (lf 1008900880974168108) (lf 1958065) (lf 1958065)) (node (lf 5973401671) (lf 1130507970141470742) (lf 5973401671) (lf 5973401671)) (node (lf 3326221) (lf 7674737328758622568468) (lf 3326221) (lf 3326221))) (node (node (lf 29138736029715) (lf 123152416636952) (lf 29138736029715) (lf 29138736029715)) (node (lf 34638576115755) (lf 837769592289312822) (lf 34638576115755) (lf 34638576115755)) (node (lf 6778806339) (lf 936845487368699952) (lf 6778806339) (lf 6778806339)) (node (lf 3359031) (lf 6493992592248802672672) (lf 3359031) (lf 3359031))) (node (node (lf 86322065875085) (lf 1116978477548617756) (lf 86322065875085) (lf 86322065875085)) (node (lf 15235342531) (lf 9150593969139103825978) (lf 15235342531) (lf 15235342531)) (node (lf 7315742797) (lf 6125039683181291503624) (lf 7315742797) (lf 7315742797)) (node (lf 3539301) (lf 7674737338654227218470) (lf 3539301) (lf 3539301))) (node (node (lf 125905692565667) (lf 112157300195368) (lf 125905692565667) (lf 125905692565667)) (node (lf 13691871426) (lf 1117018059967332442) (lf 13691871426) (lf 13691871426)) (node (lf 974903) (lf 8781325796003048243212) (lf 974903) (lf 974903)) (lf 94561490010123))) (node (node (node (lf 1155085) (lf 105557411659800) (lf 1155085) (lf 1155085)) (node (lf 11215908654132547092496) (lf 100061598367796) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 2040025) (lf 1130517866014703642) (lf 2040025) (lf 2040025)) (node (lf 3277079) (lf 6125057705276382412822) (lf 3277079) (lf 3277079))) (node (node (lf 12215050386) (lf 774704901304713244) (lf 12215050386) (lf 12215050386)) (node (lf 12953559213) (lf 918834386655871030) (lf 12953559213) (lf 12953559213)) (node (lf 107598678076771388835266596) (lf 1130514570432561222) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3408193) (lf 127555698163744) (lf 3408193) (lf 3408193))) (node (node (lf 253979) (lf 918828887084204072) (lf 253979) (lf 253979)) (node (lf 15369609413) (lf 1035933474257322048) (lf 15369609413) (lf 15369609413)) (node (lf 909415) (lf 7969741112153366380552) (lf 909415) (lf 909415)) (node (lf 3482023) (lf 7674701315354766327856) (lf 3482023) (lf 3482023))) (node (node (lf 126456052375714) (lf 1117015860944044072) (lf 126456052375714) (lf 126456052375714)) (node (lf 114912724082885) (lf 1130484879457419272) (lf 114912724082885) (lf 114912724082885)) (node (lf 136904835801273) (lf 8781442889593360089100) (lf 136904835801273) (lf 136904835801273)) (lf 864793387331960843)))) (node (node (node (node (lf 1335429) (lf 7114244107) (lf 1335429) (lf 1335429)) (node (lf 26941055131685) (lf 8412535047308448284716) (lf 26941055131685) (lf 26941055131685)) (node (lf 7449731147) (lf 1130491476795719692) (lf 7449731147) (lf 7449731147)) (node (lf 17249018081) (lf 6051252713483388846100) (lf 17249018081) (lf 17249018081))) (node (node (lf 1140957193) (lf 1008908577555300376) (lf 1140957193) (lf 1140957193)) (node (lf 11363716796102272647188) (lf 112156226453556) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 745551) (lf 1130514568150859812) (lf 745551) (lf 745551)) (node (lf 3227943) (lf 909828289865531414) (lf 3227943) (lf 3227943))) (node (node (lf 50031738724379) (lf 8264961085922410414108) (lf 50031738724379) (lf 50031738724379)) (node (lf 175926223028256) (lf 9150620988537844842550) (lf 175926223028256) (lf 175926223028256)) (node (lf 135805726957799) (lf 5534689829625983565832) (lf 135805726957799) (lf 135805726957799)) (node (lf 3260747) (lf 972878685588357156) (lf 3260747) (lf 3260747))) (node (node (lf 15033958561) (lf 918834384642424872) (lf 15033958561) (lf 15033958561)) (node (lf 14027382921) (lf 1008918473831350348) (lf 14027382921) (lf 14027382921)) (node (lf 974947) (lf 7969930263337716285448) (lf 974947) (lf 974947)) (node (lf 3473789) (lf 1071975470918910040) (lf 3473789) (lf 3473789)))) (node (node (node (lf 4630814725) (lf 85764591550488) (lf 4630814725) (lf 4630814725)) (node (lf 130304007577741) (lf 918828887755554860) (lf 130304007577741) (lf 130304007577741)) (node (lf 6107586579) (lf 1130500273425743892) (lf 6107586579) (lf 6107586579)) (node (lf 3383707) (lf 7674593213570546450452) (lf 3383707) (lf 3383707))) (node (node (lf 3422773267) (lf 123151745466392) (lf 3422773267) (lf 3422773267)) (node (lf 9076653869361651925158) (lf 136347495645236) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 141302345441489) (lf 1130511270018580522) (lf 141302345441489) (lf 141302345441489)) (node (lf 3457325) (lf 1071984264730230806) (lf 3457325) (lf 3457325))) (node (node (lf 51129237069837) (lf 918820091662532636) (lf 51129237069837) (lf 51129237069837)) (node (lf 9445602263833815416992) (lf 1026922976333447226) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 16712016101) (lf 6272568599774962565128) (lf 16712016101) (lf 16712016101)) (node (lf 3473755) (lf 7674638259462424887334) (lf 3473755) (lf 3473755))) (node (node (lf 1351717) (lf 105558888153128) (lf 1351717) (lf 1351717)) (node (lf 1044953874766020744) (lf 1035953265466703958) (lf 1044953874766020744) (lf 1044953874766020744)) (node (lf 1728691) (lf 7453151215494289850380) (lf 1728691) (lf 1728691)) (lf 1026906483658555399))) (node (node (node (lf 1122313) (lf 7113867288) (lf 1122313) (lf 1122313)) (node (lf 1564839) (lf 1116987273641672748) (lf 1564839) (lf 1564839)) (node (lf 5839151127) (lf 138004279771158) (lf 5839151127) (lf 5839151127)) (node (lf 3260687) (lf 1044953870738587668) (lf 3260687) (lf 3260687))) (node (node (lf 10182728842672787832836) (lf 126450951569432) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1414164371814629402) (lf 837769593363054646) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 7181459491) (lf 138001461477438) (lf 7181459491) (lf 7181459491)) (node (lf 3359035) (lf 828753601639006240) (lf 3359035) (lf 3359035))) (node (node (lf 103914386137229) (lf 85769021243420) (lf 103914386137229) (lf 103914386137229)) (node (lf 1613893) (lf 918839883140268096) (lf 1613893) (lf 1613893)) (node (lf 892973) (lf 7674566185375712411656) (lf 892973) (lf 892973)) (node (lf 3457383) (lf 8781623047872106397734) (lf 3457383) (lf 3457383))) (node (node (lf 1026915284114751620) (lf 125351037157416) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 51132727140427) (lf 8486529217773582450784) (lf 51132727140427) (lf 51132727140427)) (node (lf 16712130791) (lf 7010456379322219577356) (lf 16712130791) (lf 16712130791)) (lf 94565113888779))) (node (node (node (lf 81000834017446539126980612) (lf 123151745187864) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3691421747) (lf 100062672109620) (lf 3691421747) (lf 3691421747)) (node (lf 6107586635) (lf 1130493677161185312) (lf 6107586635) (lf 6107586635)) (node (lf 3195163) (lf 7969732112650693017622) (lf 3195163) (lf 3195163))) (node (node (lf 12215050386) (lf 774704903854850076) (lf 12215050386) (lf 12215050386)) (node (lf 35738356244535) (lf 1026920777310191670) (lf 35738356244535) (lf 35738356244535)) (node (lf 130307766132901) (lf 1130517869235929162) (lf 130307766132901) (lf 130307766132901)) (node (lf 3522881) (lf 8781623044573571514400) (lf 3522881) (lf 3522881))) (node (node (lf 1318945) (lf 1026915279751708712) (lf 1318945) (lf 1318945)) (node (lf 15369609413) (lf 1008911876761583680) (lf 15369609413) (lf 15369609413)) (node (lf 7449960527) (lf 7969759126551875895304) (lf 7449960527) (lf 7449960527)) (node (lf 3424627) (lf 1071984266475061296) (lf 3424627) (lf 3424627))) (node (node (lf 26940786647049) (lf 126450951569448) (lf 26940786647049) (lf 26940786647049)) (node (lf 130305886871693) (lf 1130493675550572552) (lf 130305886871693) (lf 130305886871693)) (node (lf 1121531562716496056) (lf 8781532961585907662860) (lf 1121531562716496056) (lf 1121531562716496056)) (lf 1116994970222805003))))))
set_option maxRecDepth 524288 in
private def p33291 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2b405880a90146320c6628c03184a0ca4020808d0862067a872c16d02e6318a871c21f18412c762bb8b1ca1c300bc0314cf7995e144c67b50df8f2a193a86ecc6718ea144c7fd8c729fa716ac3038fd30ef5436e7de874ea0cf16ac833874ea1b3012c04450d780e6016c0d490bd04221a7486ac7950d61427e84f869ea1a715cc53650d18cb21e4c32650cf80820222866c6030ae62d6a865c60d0082010c0b35099883e108c67b46358d361a8c31486350c821c5484c50c98c62431e32e809ca18b027432c865d0c5218c432087112133426403350c38f061c42860c6a30e921c5285fc05b00ba32b285ec1a903d942ee0ac8198a173144c1c550b7a0f6321285ac41f084642ce66a8ffb19a542c605a80bd206e31a2857cc731ff631d284ec0bd213942b6031800501dd42ae2c48ce2a15301ec13b864f214f1e5436250a5808601b284ed09d0139428e3c18674a14319d484fc7830cb9427632f852301dd426e2c48c108d9318d4364509980120e2a84bc07100e631a2849c0b10152304283ccc6902e6314283bc159209941ae3c98670a0d30274829d0530c81416e3b68682999b33340ff8c069303260c2be8980a0a3072c5db504387620ee4226411d823a095466e411d823a410c306860b04ca096c123411d84be41a409a8ce7023a324436ec3290331047684990430476337484b8c17015208cc6658cb70352016c8359069026a41fc63e804b011601cc10e860320b61b7418b831904ee41443618d050c52100c1fd86270d5e33d4680820f00660d1408e801aa0db41b434d506ba126410c11d8cdd0096097c65b81fd20f141a683482a32126410c11d8cdd212e305c054805720ee32441198ccb20d6066412f8159196e311c0fe9059005e1a6c314864100c6339c08182b518c141ae83b906aa0f7054c83f5069a0ee32443019069062d41de83b9097182d41de849904304be32dc11d8cdd0c061b7418b831920f51b768499043047633740fe8233199606a415190770db9425e849804b00d942563c9869aa127410c848c2552119421e2409086a11f1e5433f508d8c1a182c12d824aa1171e4c3865089882a01740bb809d0cb2197431486310e521c4421784930711421e091809d210b19fc841c7950cb5410e8218ce6a1031a340c8507f8c0604ba839c60d0c12180c18b8255067d410e821825b1996180c12f8255196e337410f8221194630c40258089026a41cc18b83190652324483c907ba0f604340838c4718c241f606180f6a0f707f4056905b00b6063c34786310c8a01aa839c25b1996410c12a8cdd043e328c1108c310096022412f8cb703520a8c15a907318c141de02d81eb0d3618a432080a920b641dc083800500c541ce02581db004640dc63e8173017a41cc0ac8c9120ee41e60368c16a0ef016c08381fd01de07ac83ac6770eda1a82839cc7d017a05cc02d8c4700da305c081802f03fa02a4838c0ef00c641be338906d8f261902823c7950cd1410e823904304be095465b8cdd03f20774651506b992241a61948ce6a0cf1e9c3bd506587f60f52831c6350d454186020806c8ec71e6c3b1505f856a03da82bc6a3013a18d433041e58c06415a0eec1dd003e079282ec603056a0ca418b505b8c0605ac0b68c7d20ae318282cc1a903d51b7636e8c60a0af032c099505584ee027436190538f261962828c0b104ee1b0c3148659013a104c20a9048a09f04d409b8139188e30c4826c0490111412e210841d209333f47fd8d00a087410c5f982fd04be095465b8cdd20923f044c2504983fa411460b504792f612744bc5045a08201b2821c53f1a111dd62c786398c721dd2820c60b0b6a0114023850aa07f172c30e8fbf0bd140f6010802703b51e9630e863f8f4a18fc3cbc7970c0d40ee1bd844ca073109c20450378c0604ca7e0c5cb1f811b7615a8ce68c7b18f436e5017a02e1b7a81ac1b5036e1702819c477206314f42fc502f8b9a17a2816c11f029540ae3c390298f361b32813c375089918de3c486370df20c72812c5e10c420b242fe50239fce00a2810c63f0de9407e0d7804b03bd40760c6831ea0371bd436bc7a70dad1b3e367831f0c6e1be280cc7a5202f1e9c3655015853a3fa63038fe90d9d1dfe07682a88cfb1dfc2d5463b8c7619f239cc7a70e71404e0cb84cea02340342e046878d0e403e3c586cea01b008c01284eaa01716d47ea418b84ea062c19150098ace0dfc204500788ea187c2fc500586c6006c38187930c4d400e2eb8305054d40060d881af1fe53ffe174825b1fe53ff606380e687a30d4c1e84ffb86a60f627fcc0c301cd3fde30f86009feb039c01181e085db180c17982ec9fe7180c1764ff185ee1852291c76d0ced147628e85230b813fbe2ad8fed8b8a13e47f5c6070ea63fa63c5879c9fcf06c40d985c09fcb177c2ff4fe388f218027f0c4c50c293f7e2408c0e9fbb0d441fb83d09fb7181c18e87990f361bda7ecc56b0b6e3f5e17d86149fab0be430a4fd38f4e1e5a7e8c557078a15327e7c5c30bd613cc7e6c7870ea31e6c3a84fcb890e15941148fc98c0e1afc3bb879e9f8f16dc7e2c56b0c293f0e24383c509053f062f5861d1f7f1e147dec7a70f4917b62e185cf08d217b27ddc5c30ba217b27dcc441088600a27dbc55f04da16527dac28705fe0b727d9c26d0abe08a22f4c5c30bd1) (ReplayFast.packedGroup 6 0x3ac894457f8b9617aa075d1250c060a1c36f81bf01d60c5c5f890f5153103ae36f80eb19be41cc6368255206e41ec011801d211a076a075c6df223616d42d690e1064e097c1318c8103d215fc67d9037004600740f082cf01d6237c29c852e8aff31ac0fe8bfb0dba15fa870c6df223631bc8988ccf0666180c099812f0c1a008c00e80c521c2076a898c60d0c12182c3018265067a04cc83d8023003a076c036824b181207f412c8caaa1c308ec0b44c819902329a39dc79b0e751b7e2eb82872236438488e85c705be1b7c37187a70f161b2c36d829b054e072c0f4912d0b6a182c898912f17b212745e2513197aa12745e0512f8a72141a88ecabd093a2aca870c5d70b8617ac3c3879b0dc24382075c1e50c1a180c1948327206e04bc00e816904c601b403b911d01d642ac2bf8c04a23b312c88e810d17f1449e022806ca24b446c8938287224944b65ee849d179144ae467849d118944a6586849d1605449e88d8a7f0502449616f86df0f4e1bd4891c271063944863c587888cc3198404e511f98de079462b511da23a079415a80f7018630d288ecc4919f630ca88dc9ed093a278a88cc5c705020a7288bc603169a12545aa51158c0628bc1818a3aa21f319c63785b90b5a180c62482c7054a443c56f5113864e31b2887c30906062bb2810c31d20421b7a883d0bd220b143c2c150fb85020a6a87bcced083e33ca878c603043643b60119036a1cb0824199907b1a06309c1118c96a1c7180c062815702614386143830905bd42ae0838103186e41ec60c46af84c60474357910699cb31a42a28c748d5f098c12f811d0d5e32a40fe8c0719ca0edc8554fdf9fbe2fea869c421083a43ea82fc1ff192533ee0629036993b171c64e46af84c61aba63fcc8b02da316a36ec06d003a432c36e905f18fd327614090f48d5f18c435784a114b931fe8728c4902d6312a610cc8302d605b463481e518a11abe2b9811c8c6309942bf462d81de02f405b8c348c531e4c357457f823a320402d825f0b6a16b463f80ad0afe10943168075013a1964314864d0c6214dc67d802b00820114023908d04b6340c4c081f9184232741f2807e9a0744148718c2499f701b42bf4631823a0e941cf8d028c5b15fc08e86310b1218b2318cc81023a18c467d907987b200840364cfb8b1233fa318c25f0b5a16d429b811d00da00840208045076e423467d90d307b243c2316cffb073e33fa2bfcc7f023a320487b857f0c5a107c211905c8c5b047464090f718fe15fc056805b04be096c6018073013a322432d862d0d6218c413581a900e616d42d682110a8a303c82e8ffb0a2614dc8694631835201cc10e908d042215146079065213515fe12d81fd015a016c83c86310832107c21190b121c218a432090ed18b6041c2bf885ea1db3fec6158c59005a041c03150b199863fec660507980e61ec40838c508c6307f4056805b013a196432e86290c62190434f8c8918a2041c031885f000e15f40f64c8980b6027432e86310d3e42c263fcc81023a097c2da85ad18fe41e48748bfd03fa43b46458ffb0a6e322428991098ae627fa876c05b00ea107c04e865d0c621a7c876825b190543b602d90b18aee42f283ccc7f21ee180c194825b062e06641518135084a41e4846808720f60f5485890ed0152300c5fd8fdf0a8a2de413789eca1db425c88450b1a12e31d462d8c0f017a02a485850798c060ca418b82a304b6016c83c83c31ff60f648768025206e425c04e865d0c621a7c88781fd18064174888c1a90a2607c2887c05b20b207bc2898cc0a0f3180c19483170546096c02d9079181e330c05481fd00e6027484f9058a1cf1e0c34f5079826a180c19483170546096c87b805b00ea443c83d90790a8a439c884d10903fa2fe45fd80bd2161439e0548bfb1fbe27b41348a5ca163016c04e91090cb607f43168bfb0cfe3f7c091507998a242c48739078a21f01d409a805b2216027432d865d0c5a18c435886750d3e444462890b120f20544887511180ea016c0d490590a8a07f4108822117e9443e6288c3d1806443608180eea21702a40518bf4a1e343c464f5109a12e016c04e865d0c621a7c82c8c51216241e466151078ae6260a882c2250442325263fcc7f06520664881c06d2196440600e903698ff01b4306801d008201140219037211a307c0b28c7f186e318c09d822503f2238a87bc2b501f943ae34786458f061912870c05b0cb21a6c04e841f084641740fe8581217941766078ffb181932ce02d81fd21c1320608e825f19660ad482e825b194a03dc0f28c671902183401280c307b230ec0b18caf026e1514240895e9967097c87590f7189e05ec65950eb80e6096c6524cb384be313c8758059023a43f4301809d0cb2197431486310d1a19d48808c8106520c5c15190f9033e116465984c10b1232c2880d101020e04246008cb3077232d2880d0eb00b2180c07780f105460c5c18c8497032943fe2a28caea1fb107c21190fb995e3fec65650f980b2027485080f4a1ef02a40518c0120c2308a875c0b5017a43aa87ac29b202e0b7a879c7a70dbd340e2c48d0299f7144c67d50f1843e096c66150ef8982067a876c0a90146424c8328bf4a1d740dc6334c2b9ff60f5461583fb19f143a605680a917f9421e2e3829b205617aa83cc07520f2421c63450e784b6)) (q (ReplayFast.packedGroup 6 0x330c66a8caf0152127e0fe81a90b06143c24f905699f3098412b848102ee01c48b18cff1ff60f541ec83db068244140bb807122da32c466c8cf903fa02a421090c4a2db05dc03880570156105c8448cad19a606a48b5c1fd20ad33fe02b8cff19aa32bc0558417035207f48b4d10520ad459e12a8cd4a2cb02d407c51638902097485884810c16458c1ea83d907b60d041a8841100ee422412e9158a11301c40559088a2c70974661516188c231828afc61b22bb30c48328d04a2b7186c680514199de30a42409140a2b33094662848120ca330a8abcc6119e602f416c8126a09f3244679904f05b208740938015041d45568108cbc8cc7198c04e51538c3633f28a8cceb1ff61204676514f890242c28a6c3db07a901960818064a297040c0785149838233966728c7c879f15141e751478c8a1cb21e3c2d9002e006409383c70425451630d8cdca18b015c8625099a13233f420d8d00a287196404e5141a0ca33b289fd09718d206a482b50af883a1084857513d99b61484669513b883a108467691399ff633aa89bc711071544d604e86590f2619040335057a0ae07b2386c70d0f261c0c1b151338bee0b323bec79b0efa16aa898c3031335446e394842ea2270c1456a5083860a420a887c60315ca0c245935101893a2c92876c0a721cb015c03550d185b20c3a363c6450d8d42b602b8064a1571824039806f00ea320c6128cc32162419423084cd198a12cc40d509f805a00bc61190e3187542461a08461071141c602b90910e921a8c0f58015000e41c2848c0570c9219e4856504b884a412a842d09f03dd420e301830315ad408630d8cca8ddb1db43764ccd883a027264ccccf054a314a64ac01b013a420c31546b78e921ada647cc7d05b2332a383c7830e0d32360f08c7b835e092a38bc6f30e2d31b6868809c98bf06bc0ed4c4b8cb6027261cc2d9013a42140904b4399720b6466746df991a1b7a452c057013e01ec03288838c8a19423c4c2d9041d199e039820e838303ac31681c10f12199a3dbc57f04021aac3c6478983ca18342dc85ad0c1641ec84887888aff170c2bf41c1914a070464c862d03ca07044528c4d0cce180c09781511872040c31690f1192a220c43890e50f6d2296316910121da076a3efc26706451e2616386e184b2094c12541c18382199a185c3030639070688d88a50b8615fc3c4878b0df207fc0df862d03ca03ac02f817f168641ec61b90f10382071c1918a9921ca0ccc65c41c18c5a06fc83d8c370c06446c45285c30afe1e1c3cd86e100ae284452e87df145e070414082df05c60c2c10888e100c221c2452d11b037e18b40f280eb00be180c333907b168644740e38c37145e29bc45282c9147530de306860b17df093c5e4c25104992d0e2dc85ad0582095466648a586062292470c6b10f2a196c24f809c914b0a0464e82df03fe4082333c0eb11c20c6402b862d0546180c0979037026a02d40628bc9114a2d0c61b817b0cce03ba338c79b0dc1199e01786710f26199c06f4b4380ae029c0b6818f01de428c34748a591c22d0c3168bc91106180c45281e5223618343048bef18a60cf40ff82fd19392fbe31681e501d616e42d6832704a60b1a5e4c60d0c0604bc81b80c502d201dc0f28bc896872384306860916860cfa5e4d0ab186604346254b438b7216b431681e501d6095416048e18c5a079407585b90b5a2384559c2c104be0b0a470c62d2256079402f8c8d0dbe23848998c8e91c3041c8998c5e8c5b18b461a88e1214a2fea470cc6d0c5a31ec5f78603221e17dc4708b43179244d455948e1a23623846358c7b18da443c07581fd18ce0adc62483a108c231ca887c8e118d6446c0ff8c6518f618b461a804f03fa319c0d681e10a0216dc22648e18c5a30d48528bfb221e444c887862d17de03ac2dc85ad0c0644c462482c105920ccc6318107114a2384441913585020a7436a87010f2215fa898c62d186a44a606180f8a21f03ac8948255221e44c42dc85ad057e31ec899c5f705a544c607582b718d9443e12a8253221d195e39786f30cad44a612a8c7b0c5a30d488d85b704a6319c88781fb0186319402780e7089a04d428081dd03c2087411d8231034630746349097013e00b4108807b0cab1adc3a48654a24b08ec86c504584aa31aa820d1210df11ede30188a511621b361818c9c8c5b18b463682d301aa16dc23b844e8c5b03ac88d8c6d0c5a2fec3db88830d9a319463d90410666318c0879044a08331ac0fc912518cd1ede3168bfb18da0354075911b0f6e036c3668c650396410463581f918ce31ec892c2b718920414822c3b918f14106306833302c601b4820896a8d9b18b43668bfa8f6f18b45fd87b70d9a31923dbd11b0396411446e46cda24a01b2316c0eb18da0b2406a8bef2236180c89488a50f6e220c470862d0f361e1c2bf462d8502015c5f780eb0546446c36686e105360b7c17181c1038e07ec185821118ce1acc15b8783189219d43165129820604346248c63056e0ccc63381fd18d5449606a85b700a6114a87ac5eb21c3181c3c3879b0f3141ce1bf850aa0a71b44355c7770d5533ee82980648dbb00740208169026103ae07586dd19f60c245814cfb861212745864c8d991a312c0898bf8991b042c0848bfc8dbf31746468107182503ae07586dd8c062d3424e8b4281d7) (ReplayFast.packedGroup 6 0x3422649c5ad0b6a0e1c29b8cb1229e341262bc17718ae2d0c24f807100ae027432d87950cfe1ac46648cab05b2049c0928015026a083c10e8221043e308c86c8c92999319743c1869f00ae07f48834c579686097465e817522092d0e03580c1093e33645a18c57191f323c669839d19b5323e12f8ca719ba18342da85ad0c16180c1c385130a6e2f645a58cc9041215141068cd514b641941254c5796860bf42b791409687030484280c1199e05d412e8b43197101ae20b806a871b0b641528ad680d70e3462b811d0b1201aa640c1fd190101ae03580c1071a315c08e913d00e2015c64781770139323e32d87950e36323c664c25b1971323e7fd8cd5093e01c41e7834519a20e5c66d4c5798ae16241c68cc904b201c402b8c5722a605d404e865b0f2a1ac433f86590f26190408d8c8e999305dc1c68c5722a6315c2c4838d00e2015c04e86590f2619040358c57209232dc0fe800980ce01c402b809d0cb61e5438d867f093e00ac0048005000e00b41e48123199230c41ed8135043a0242664c07100ae027432e87830d3e127c0fe905503d60a8c8414c8f9996323c89c4c57818242141c6c26304c205dc03580c100e2315c655825d071a32f262bc07100ae01ac62b809d0cb61e54358867f0cb21e4c3208cc905b244e2664c06b0b06097467c85211991315e0608071199e05d412e82611972329c1c6c1a9069b42e42c1406b8182127c2da85ad070e01ac1a6825f023a14dc2c4914f194d0d360bb806b071a096424f80c106990e36060806b00e2015c1c6809d02ea4314679438d8cb219743c987830c821c4434f838d210a162402b8cb722c207f4033800719fe07aa035c26304c205dc038805722b2027432c865b0cba1e4c3ca87830c8219fc35887110d3e2d0c89c82d9195607f482c806700d60a8c004838901da03f462b4b4380e2015c060809d0cb61e5433f8209093e2d0c09380b5017a413a8acd15904ba44160388ca503fa44148b15159818243de12e8cb8869b0d340388057013a196432d87930f2a190433f86b121ee44e416c91538b1233ca89cc49f00e2015c0938005002a019c135820e869b180c5a1834d19b943de65c8589199542262308c52a10b4514667504f81f2314a060c25301812fce1a483ce97e32f3c30bc4971765144624b8b3a869b15cc5a640c184aa030216dd0850139030624f80c105b6095c87b813f22710b6e0608bf11956127c03880570c0605dc12b8cf3013a196c3ca867f0d621c6c09f8ceb1ff633b41288cbd035215141e78b4d04220f3400b834b069a0b6c30b85650246123c7e9413f99e632ac2da85ad070e4562060c0c104ae412a060c25722be05d4038805704ae027406083870c3605d40388057013a196c3ca871b0d6219fc24f908920920b640d483c70792049410783db00f204d410e808f1861030624f85b50b5a14dc8a9914f0cb61e54358867f02ea127c038860317e6422416c81a9169a0494093820f1696186482780b9018202fc10e85590a223f4c623813f20ee30c28bbc61b1a0945d609281270792150c2a38619091e030405f8fd2a2e71e5438d438d80ae0e328b7c61b2111458e02b809d0cb21e4c3208067000e415a8afc61b196d4576655914f19e50e361c38389071a0d041a483d919ee34028acc537229f144c2b98bd8a29b094465e514184c633ca850c09d214203c289ec58919a543162c48ccea173015c287905703fa44f2844c251199533f6152907099f30974660449f893e33e484490b919fa431404f80ab04be4502862d089093e33e485c8cfd19e6412c0bb807100ae027432c87930c9a431412f8ccf0b1243248a050c584a642e267ec17700e2094c8bb82530c36412c02b809d0cba1e0c38886590f261ca43268ffb19fa3374862915d219308848a69136a17333e424f9159217202a404f80ab228209548ba50b9893e33e4844915919e60f641a08ffb209605dc0388057013a19743c18711217209548a790c90a26320285cc49f19e6015c8a890b9195545661ec83411ff6412c0bb807100ae456404e809f0156457a8acc61b0cba1e0c388904b00ae33f424e838899033204654514f99e632b46448cd2a18b015c24e8495071210bc1a083db07ad42268ac908904b2097c65e5089893e4564679904b02ee01c4844825b04a245446558ccf0a2602a40fe90c499e704746795089a2b232f48a78cf904aa0f541ec83db068242248b1515999f2127c825817700e2015c306860b07aa0f641ed802700420d041a8916f04b2094c8a78cbf1972422401980a922b2027403b865904961e4c326870300fe0d9468184ed03bd45be67c916f04a245cc8bbc0a9015645d68b6906519b145ce24f8cf907b20d44825817700e2015c04e86590f26190430d8cf580ae32dc66e8cf503fa45c60198066a2df127c810516784b2408289bc02d00fd33e6240849f209605dc0388d0122ce330c8b78ced04be095489b8cf8a2df120424f915aa2cf127c2408d0104b6186c67651378152459a67fc2a301f933e66578cd5191307f4644449f99f2109c12e826104ae12040bb807119fe3fec83283d90682458c8b680570b06143c8648cad093e334a864c0570842432489b516d8152027c613513780ae44da8b1c48102ee01c402b9159197242c4652809f005a10840fe913499ff0974130825700ae))) (q (q (ReplayFast.packedGroup 6 0x16b416381a3083a43c410e80750c0604cc06280b520fe04d482481e500ae027432c865d0f261e0c32686410cea32c424f81ef213e313c61d807b0206308c031823320bd07be03a8057013a19743c1869f0cb21e4c326821d001207040fe90550ae2420c82b81ef078a001c0d282a500fe31341198c1a893f015c6298c3f1902329a0d1cccb093d030e0048c7d199231ac63a8c6700ea107c0be81fd015200240e08057013a19643c986410d86030c62482a50ae20b6a061c1fd0152002430180f90046030c10d8c35043a32cc13b810d0222162418c8c6318f243bc63b40c1869a049400481c10346096466481e52092324c66486030266031405a81e5070e426400481c100ae316403a809d0cba1e0c33a8c61018215148b0914b188d030602b80c1187931866478c6098b3015c6618c5b188a01cc0818461214130ce66a8cb90a8a33720d1c17d069a04940d181e52092180c09980b5018a0e1c84c8057196a027432e87830cea33e41a681250346079465a8603026602d48248387213230cc62c90f1043a326265ac5ad070e16d429b80751a02316c67b8461103932660fe83870b5a16d429b805719a2415428990cd05fe0b6a62cccd51932314c844807521f130ce0d19049070e426402b8c332042127c66a8073035233dc8b5434d84c205f41a64bf392ea0c0c4b9434d824a33d41a68603026600945f98cad0722148465a4bf3824a33d41a681e52092180c09980c504ba00945f981fd2162310c1c88cd318b6413c6224c4398b2413c6214cd3835201cc20e90b897e7049466a8cd300ea2fcc1c850b1987a413c6284bf399722fcc0d490b8869b002463a8c670012097463481a900ea31ac054817d215e0d32842c47f08f63f4a67ac26119ea07940be81252092180c09980c504ba30cc66a9071995e316c62281fd209f0a940819070a093029c05490b722d930ce1a4841b00ea180c09980c5016a079402b809d0cb2196c32e87930f2a1e0c320862b0cea1a7c33b8c3319f3313c0608c3a9867180c09980c5016a079402b81a9003600bc61f8c3303fa0a9482c46778c0604cc06281e5197230f46288677194933d60048c7504c204940048c6b0012319c0fe825d18d206a420d80750152015c0be916880cb00bc0324677820632ca092c0090382180c12b812518de33cc09980250cee151466dc3d919d919de8a6812584a6002430181250cee3fec350c3d918e600940994677824a095c66d82510c0604cc06280b503ca00240e0805702fa127c66590b1195e316c62281a9054a040c07786770eda1a842b881f09997180c09980c5016a079400481c100ae01d420f8545194a30f46288103054a03bc33b876d0cbe0274053809f190641ec612449f82fa180c09980c5016a079402b8ccb196201cc82586770eda197c24f809c99b70944664412584ae002466d83d9004a40dc0924cdb84ae0e1c84c81a304a24084039861b19a3180c09980b503ca05f46309161196e0a9487c849f814e027c24f4cc980124522658c05718c2311c6408cb6992705e46308c5b191f15146284c81854a443224fcc9120f630c20d1c009024b186c63e40c188c2452a035d08b0c81002624f8009015202ac03580c119b2098c64740c184aa01ae00480a90182421412981a3093e002404f80ab018204940358c2919e6419467685451902030400480ab024a0e746784c81995633cc2da85ad0a6e33ac2898bd898af1de4615c7010dfe0c8a035c603093e01ac0d1c00901520304842914d018245ba092d17719dd030612b80090152180c24f90f7199e01ae16c89b30012127c30180611139002624f80c1001201ac615811d04be068c87e81fd024930ae131806a97e7107466a406b801201ac82543cd86362c9a035c261001244ec00483cd21a607f403582d90c06127c4d94b43844228a21e6c0c100120f3420e90b2879f420c88743cd88420022035c00900d6412a0d1d0b519b901ae004825d0842107485840098182127c5a1800900d6047412f8c81024b15cc4f6406b84c600265a1849f00e2015c0bb809d0cb61e5433f86b10e36068c004806b024a33cc6758ffb19da15141e783cd002e00641ed8123042204d410e8221011e30a2092c17700e20492035c009034601ac0bb807100ae2d0c04e865b0f2a1c6c32c87930c9a127c6158cef19e62fcc6769065219230a2615c009034605dc03880571686027432d87950d6219fc24f812585b2049c0928015017204d4107821d0442087c30d8c471862328c02780888013002412c8cbd2042068e130800980d605dc5a1849f00e2015c62b809d0cb619743ca87830cfe1ac438d869f192600240d18cef19d633cc7fd8ced079e0d141c98ce88347127c035817700e2180c16c8b4d024e005410782211856068c87f8cb6834705dc038849f05b2049c05a805703fa416485e82a30aee03dc8ab4009992601ac0bb807100ae027432c87930c822d0c0048cef19d632ac0fe839322e233a2004cc5722be324c0bb807100ae315c5a1849f03fa32c40d18577168607f40388057013a19643c9864100124122658cc572041068e04e86590f261b0c30182db20ae0a8c0d190830436087413b4c938b5a315c2da83870a6e127c8ae8c5722be315c0bb85ad0b6a0e1c29b849f229e127c060806b192601c402b809d0cb21e4c3208cf50752) (ReplayFast.packedGroup 6 0x456c060820f0382019430d826e8cbf180c893865f00d909be0ba8071001216e42d68c1719ba32dc02d8481079e449c15182c7194606640d281f9026a07ac35187490d0a459409140c1838201940ba807100120c640608c0f195e3354893805b2096327c0fc838d20c230b2060c0650382030430d826e871b0894051905484df0e3418c817500e2002460b9127209609bc8308c3084df328c051822504dd0e360048603180a449c1c6865f803e010461b821a871b00240368c0484df32dc651805b03f24152134c6030d85083e0e0915b00ca07048a280650382083c830834c841f1824306833d02ca083c30d8c90841f0c6c30d8c31090204e449b41c184ba01940ba8071001203046078caf1986016c0d482d920c2330c66a860d0c16180c1258c2d0442028c51488e1041d049e3019101164d0306032867f0e22070432f86a120c20b640ba80710012180c600838d1fbe016c0d4841d01821e5432d869d0dd2027409383cf164e0a8c1379058824f0b640ba80710c060c6486882a301ee02d409386830eda1ad4107826913651a8616c80650c1a182c301824b15be1c6c3504adf8012180c7ef8b4317e9197e16c80090c1a182c30185b7180a12048938247192e28a41118c27008202341da9026838305d40048c031972329402d841d090241840048c0300e23094051809d0cbe1db43a381c10336129c26084a5198e115c1cf8cc092db197c04e47118c121834032833d079a4184306860b0496059438882d912da12043018b2714520c6c1108c1e92db180c6428c270272120449547119972309464181390636120449b43cd8012180c6018c0517fa3f7c16c83cc8d871204593467f80ca19fc830860d0c16180c125840d0d860b64350871119b21c6e110848114511a86306860b0496180c61384810d4228a2388c60307c2120459846c38c1a182c1258cb9184a331424083e114821a868938d028d3f18242668cb91906331418d848109662dca33fc17500e200246008c111806301402d80b108260b640d4809d0cb61e5433f86b1041e0874110821f17ea2ffc025869f20ee2fdc04480b9026a048234fc2d90d3d127e240861b093d1a7e30484cd0012180c7ef8c1117fa12cc5a343c78c062b7c56b83c515a50e1e2b88b1c869b002430d8c1680cb0944032413f98da01fa032c009069a095c33b8065027e0f1c6048ced19e6151466f86a1001230241c391510d3d1a86199869a878f456c16c85b90b5a0b1c30183c709022d346308545054a32da1e3c2d90c06120456b413f80ca095c33b85ad001216d43018537078e04fc60443c78b5a095c2da853700ca19dc2dc834d058e180c16c83c7195e316c6808cf7054a2b721e3c06504ae19dc1a682d90b7216b4163838d078e120435046198c320b5c84246a18c060f3c56b8b3b066622740768c54871b16e42d682c70012180c6008bf918123f7c1c6434d80ca095c33b812506991a7e1cf8c870c12133467784b3179d127e304849e8d3707040cc413f99da32ac6758cf3027e144c2a28b5b023e07044b643c78c36182424083c7076e127e266849f1a0919de672862c893f180c16c861b168e12cc64843c78c3634221a6c0090c0630246078c1705b215147ef8b4c8187030c07b41c1a19601b2092c0f90187007403640c18e361ac433f8481001230046048bed03520b641e391750425019612b91548013019412f8603024a07bc03280090182096c63440c1818600246358c6703fa04947fd8c730786030404d809500ca015c24f811d21ba18d485e412580ca096c30181250266007401181e50186019400481c1093e0474619834d20f6423435781db1a0519b63b6866c869b030400481c11842151463f40c180ca0d3412f80c0869b19dc03240c1869a180c0f7834d01863fec032800900ae319c6398c6b03fa030408e84230a26096c89f434d80ca097c032834d0cef19dc12a90488cef02a4032800920890d361a680650012070424f85750239127e1318064869b019412d834d00e601d4661434d801207040618065024a096c1318c33023a015c04e86590f26190433b8545191232ba092c06504b6098c66440c384aa0196004860300ca31bc099802519b6002403281c1018632ac12c8cbd0a8a098467940c38012019488f817b024a01946678009223e31bc3018133018a31040819049196619043c9865900ea015c6664065824a0194061825904c205f47fd80090c061a84301834d03de002402b8c6b1892425c63e80a90846027432e87830e2242441ec434d87b2009407c40c382fa04940328ffb0786002430180c3216631cc65680a903ca04cc0fe80c51885030e09280650c06030c0f7c133034700941ec40c381820f0c004805718fa31ac63390dd084602a40fe91630c6a00440f640c18012015c12e83d9004a0d4481b8c7118d6319c6348033015207f403386410f261a6c8834065801207041a680c104b233240f28c93069a030412c8cc90c0604cc06281252092079402b806518b63114661802f020601cc061904b0139030e02b8cfa80cb0d3406082591992180c09980c5024a41240f2805700ea333400481c104b2318402b86590f261904061854500ca30f2061c6590f26190402b8065188d03060be8125069a030406186030266031482481e5034641c485941a3869a049406181e50b72)) (q (ReplayFast.packedGroup 6 0x6e07885230035090612182410c292ffe38283db06c92ff6382836681eb118407a4bfb8e3242023d3c7a7032119b6336801a97f30d3c1c84bf7891e1e8a5fac50f07212fce7f381e297db07ac5adc2a305952d0e1a1838a84933f840cf42458492184c1224b1d8ab61d3256fc3770ace402c28247a78f4e1a3a511c659215923ee28081dc91c3100c04648a58ca21e9e33580de8f47181c3d0c6ff063d1e7e0258243080e02323cec4870e990b160fc8037814600dc1128798857b0af42d982c48f3743041c546b58d6a1bb4187479980de42a209fc06f027d1e5602d905685b7016c16d463580ba18d23c4c0730f111e4e055842e8f170174888478380de22923bdc04f1fe91dde3018ffe8edb01bc89b4767809e076a033c05700cd018e02b806280d3015c03444f58b8a13d227bc5c509ed0486038812083d7016c0f5407f80de01fa108c0730421048e0388122871701741c5407b80de01ea1e5c07507950e2602e838883e3016c0f841ed80b607b207ac05901e903c602c80f081e7016407940ef80b203ba1e4c075079101f6037807c853f171c14f429d8b8e0a72150c5c705410a6e2e3829a842701cc10945eb8b8617aa2f7c5c30bdd13e62e284f889e3171427844f38b8a13ca33ec78b0cf91d763c5875c8db71e2c36d46a98f161aa23a9c78b0ea51d363cd877a8d771e6c35d462f8f0618ba399c7830e651a663c186988cd71e0c33547198f26450a313c7930c4d1c063c987188dff1c0437f46e78e021b9a36ac7010da91b0638086c08d5b1c04356468b8e021a2a3a5c74d0e951d063a687408e4f1d3439346898e9a1a22059c77701651d863bb87668ebf1ddc3af47558eee1d52332c7a70cc91d663d387608e6f1e9c3ac46f38de61cda397c6f30e5d1c2e379870a8c671db431947478eda1d1a39ac76d0e691a463b686908c571e5431547058f2a1c1234bc7950d2d181e3d186068f031e84303477b8f32181a3a2c79f0c0d1d0e3ce86068b571e042d546658ef616aa248c743092118ce3a2849081671994059401b8c66006a317c62f003518ae315801a8c4f189c00d474980b64162391c5c721f51c6e2ef90328e23013c7fe42e98c060ba2177c60305dd0bae30182ea85cf180c17346ef87860272374c00920b91b760048c168d87002460946bf80123042358c009181d1a8e0048c0c8d430024605469f8012301234dc009180519fe0048c008cef00245fe467580122fe2334c00917e919760048bfa8cb7002460446598c861e5433480de8c9f159c30a4619822606422a3c6d10a871ddc35f43cf8ad60bdc12343cd83360c6c0cc43c78ad6091a1a6d0a70d610c6e31182f71f89083e2b58408832b1d243774127892e292a060c6f30e45027612a8047813a3384023809d19bd011e02381e5013a046c2dc85ad058203ac060825904c20d32060c047023616e42d681e5013a0b040758609079a183419c820f032a41ec3058127018210341d5840e841f011c04e820f093d02761e680470012180c04e8133003a01b46078c09032b01d483f8151026a41ec0f28009180a2fe48858bf517ee01640bc8035032a01ec32787950cb633320cac009043a08848788c02813b011c00483c7008e002433f83cd0cee0964304860d067a011c107807503ca002460290e917f22ff402c81790636150c5fb80b70202107404e86590cba1e4c3c1868d0cea065407780f10546124c1e745438012300c6028bed0c1a182c30190e317ea092c11091151466288c2a185470c3119fe1078c0e8cef011c0f285b90b5a0b1c304860d079a0cf416543cd84a6094402381e50b7216b416386030266007408d83cd01d5030606083ce824f049c62a449f8012301a1e6c06d0012303c601854504ae305a1e3c20f18110d3665d854519cd083e107806c84d30314014420f8086183430186dc81830f140604127854a32a2060c20f15c101960e58fce808f019412c804704c219da023c0c100ca094c66780091812096465e8ced0c1a182c893806d1936091c02180412196011c10f8c41185209a467440c1824e0d34060869a84df0edc26340c1869a09bc16c806504b203040ba90970c1a1824305860306320ce4893806d048e007c00e80430082432c33f83c7093e0a8c86886ef0e921a141e68cd5188a30b4681813b11f5127e2da85ad0c120b3c0fb853d0bf20e8c29643cd82ea120430d9156878f0adc07b434d80ca09841a6426f80ca096406080091806330c65c860d0c16449c0368247008601048658047187a30946818cbf04d3103c09d83e511f9049e093826f024e01940608261078d049e304860d01820cf4032825904d233546458cc306360b64093426980ca0304304860d067a19fc24f9167079a09641da82688d0706b40f042698c120b6413484cb222e30cc2a2831b1921127e03280c10c12183419e82590cfe127c34f467f84c201921e6c2590799197e0048c14871b011c03640c184a601960608c7500ea01946378c67071a31ac0048bfb0c1a182c30191270cbe3194634824703f2087c5f9438d98de05f4635805b215e00245fd8319224e31940fc838d20c23072060c065018233b46558481199e00246049127193607e432f8ccf193618343058cbd048e087c4bd43c799e6333c2c48cee84df002460483b719e1083e18183c68383002484d40c18382) (q (ReplayFast.packedGroup 6 0x145a64fc4d319be15dc64f470d87da00e420a8343232e1c34603519787da00e4052846718ab0d8c62a842ea32b01c405e81731929464e0cd8ff1033146462b084f0a31f09fc7e9518d8a2607b28c5c55b0b19366e0d28d9aa3131a740f64cc1998212f28c3c16d015a32f2674c6670d6e33a28c2c0d508a9460e0bd846101e146061368322a2ff057430a517d83f63c428bdc073035218aa8bcc5f922ef16c4227407d806a028403e51758a0a45c62dd8452a2df17bc666858ca2db1384282516b8f1a17ba607c335181d45a60d281eaa2cf15dc28a516585ea04b28b0c5cf0bd1457e2f5902b05391e560d48794a2bb415c27c46c58d2e1b126cdc1f90f291bbe37786b09a3b366c1f28d1ca2b7420488c51598b460a728abc787205241228aac5e90cca1e128a9c7132186148c863800f01e1454626a855509e5361e6c38d78a29f134c2784535a0520a82298c5350b5e14c203ec14100f942162b580870821353e3c38d21a0520a6a687d0850bdd34366868d231a1604e46904d0d9a1a343c09d8d4e9a1b050409b8d0c914b07342b184f880fb229403e514d8d9e446260ec019000e3072382c3650e0a190a6e9c5631ba5300613f8c00a29709c41914f3d88b639da782cf0503fe3cf28a4c1cb228545160fc81fb1b09450e66f9141a0ae0a6a89fc34306c544f673f8d6f020e3b6289dc1fd022238b289ccd41020a34aa89bce8b020e3b8a88fc10b1ced445e32191158e0a0d8a888c5df2061443e6c681091a8544360808d429c47388c083810d1c21388e71181031cd531163018c44a2170c74883c6ff0f5d361e0fc8d86994b0bec652510583fa07ec78751018ad2143287fc1fb1b4143f60fe8f6c8c6b18d40f650fb8b7616fc0de505b851a1e2617982e88e3b254423289628d0b104c1ee865587920d8c090c7070e3900561a883d2800b0b6411086850242001400a86548d0b1a1482d86b70ca61e24003807aa1ef0bd430a50f586520cbc17350ef86b61702874c01f01cd438e1c2804f0a15437e62485eea1bb1d143b085488e7f1d8439f50d98eb21b2a869c0f9058d329e1788ca69c6338c4719845b1c1530f63018c3c9fe3188c7f850d188ee409a865c5a7053d432626a84f0a18b43143aa84f30b3e169c2f5902b053d4316368878d053e43062d185eaa17b1dc42ca50b98c2605940b190b780920232757c4e11d5d12fe3078411097e1132645c55b0ae613546458548a16b15cc66a84d50e9e1d642a450b38ae2136c2a450b185f615ac043824aa15f0c1418f50a98672429e132858ea067171c81950a18ea61dca84fc0d5053d305660a8066a13711d42fe4eaf8a7614126e9c1c909f1373e7578dd307ba373a757c3e107ca3aba84cc7870bd5425e21884cea1233ef430e508984ca08aa842c78720524462841c29d21031b543c885e8a0e3154430a506f8ad2185282fc5531ffd4176239844ca0b313cc82bc7550da1413e13f904b81b60a72824c27f0539411670f81391b5d40ce7f48722a0431e1c8148722a01717447ffc5c321e93ff61e285489feb1354279477f8bba1dfa7f0c48b0e85146e28d85c09fbf1d1431c858c9a0b156410682e30a96340e3b086e48eeb1dd43a24d018e8a1d542784cfb8ec2152a67ccc430a9533c636a8cf099ef0a0480a4883805a42b4441876c99eb18e43a24cf38b8630ca678c7910bd533be83780ee99db01340464ceb8ab208343cb90f305b906e60dc81bb0b8133a6039866099cf01d420e871899cb174c30e4ce1866609ea66fc55b1945337626a8fce99b713e466ccfcd0bd5335626a84f699a709b47ed4cd1986a152a667c58f199b18e43c64ccb9b86042c6d44cc98c3e0b2c2fe4cc789020f2232ac22100f619543334cc582e602f40904cc18e961e0265fc03d01bd32f602c90a09977139c65cc5e30b810d3613b834d0ccd32de28585670ad2024265ac1a7043e0842659c0cb01fd32c62a58caf85fa08241734cad847e0232655d00f0df1329e188828d05cd329604381689947134c2794c9f8a2e326e39b874e9933188430a4c978ae61872649c37508a932462ad8796991f16ec2824c8b89e232263a98764990f171c3a24c858e8a18e42ca4c838ed61b047d94c8184fe1b5414d4c7f82fe132a63cc7870afd30de2aa8c3698cb154c63242e186060b8263bc55d0e8515363cb87590a9931c61bd845498df188c2634c6d84fe0c14154482d8e8a1d842a7481d905a127440e4c6b8dc6403c88c4c658ae61532631c19706751c963ac872498c30d7c2264c5b89ca00a262cc37708213156382872a87e710ac2ae83f298a703942294c4f89ca138c0144c31891a30c2626c07500e6154c2a64c49a0820c7a623c26d04553116179861498871d843a24c4185fa0c7a61fd0f305c530f6178861498730a041714c3780ea01cc6144c35a2421d92619d0e10bd130c6038806f03120532614c4d50a9d309e00e81da984701340454c21809e078260fd0df0e1d30761c5806b00cd306e020808a8a53032c09545278ad6103a03fc0a500720fb403f43578a4e14a42e0435586ae0d542e04c1780e630e260ad06d03d90cc619b83310c29304e20b87189823008c0734c0f865a1852606c02d07da42b4605c88300f930262428742980f0d0c1c44c0585020b72601c3ed00f9300614d90290dee0c7225dc4bb0321) (ReplayFast.packedGroup 6 0x4b8e0e39258a48b174492252e18e9a1bdc19152df8abe29ba959c2e905ce04a495952dd8b7e1dda8e0cca70622470296dc49712a94b660e692c78b964b1a96bc48d0916252296ac55d0abe291a969d20f092a185a907d20f179d4b462f98504a59f157c2ad8a68a59b2de452e8bd5161a4b2e1368c01839a3002964c35b07b14b1e2bf8fcf0f0e485e2d38d2099b7298c5f081cd0abe42cc06a8cdb06be485a66dc1cd0abe336c45285a32281485e22a84631776485c2e785a71f9d353e13f856720e606fc6a752c5a40a17ba961c48b090a2e5a960ca5d0926294a917d22f17a94afe246848512bd4af624a9230a577122c2428b92a57307340e5897ca42b036c0c1921497434ae4243848517414ae65e8848b17314ade80790caa56b2c3c1828b7aa567096486952b187fa1152957c5e309d21702956c1cd039626125dec49d092a2ef24b4d2ad17a212244b452ad890a12344b052ab9542121c55b522da45a00a41a8841102ae114a954d2a91222122455b52a9890a123448751e58b8647925b0d2a916c2121c5b952a9890a122c5af52a79736121c5e552a5839a25ea951c48511dd24e649b8485127145662e18743201e1134229846301aa456492251c9a01e1d4c14f91c909ed4a861af8cd8a53f3f342f4529d8392263294dc0d52091479692287430b46479294cc1c713e14a5e9348c74a52b07244c951c986be472282cd05905414a4e146831505cd4a46948894b091625a2948c48f091a2e82945d28b091612344a2528fa51e2d842478938a51f122c2468932a51b123c478528b9736123c4b150af831242ba944d2891542123c48852898916123448552879546123c489528580a6013c2294c818b8e3202941c3051fb518de31b85eaa5030c146004cd98aaa3364864526184ca498293fc5630e9949f60e58c0092eb07340e589749fd73fac86452778daa49da8aac27f22a949ee24e8bb6a4f307247e752778b460a6a93ac27d05cd49ce0c49214a1b3436414d52718f0e036c29a526f84fe466414d42c9851a329c18885e10592096415f526d8e6e1e12935c27f0bb6199262dc50d0a0e0e0c62d5269a0ae0a82933d10b243d499603b822ea4c7073491ed23d1f7543de30190f6a38309648e05213a4260b9a930c17f0645497e657861ca4bb06240c1887ea4b7073492cc27f053543be1ac90eea49f155492752578ab2155c5034c819902181a92ac6d5053d494e178828d06220ba2928d2510ac61584523525194d215945d2524f8ab2155c522524d8096022a925c1890f45492618287a2a42b0c1490a5247837e0a6a922c5c71865353e6a7857e8f431e843d7524384fe10dc7e9524189aa155491fcfeb09e548f613f8d4ea1bb13542aa90dca4770fdc226844107b148e688c829d04fe2b6a91bc1890306234a91acfb9089a113c1a8923381c600a2815d02b0bdd475e8eb893a84d31134227835104d148c624b8baea45f124c5e0522d8702314a915c2f7193148a62e185c51599459e2e791669873046c61c52278ab645ea912c0d50539488e13f829ea443187c30a4c298aaa30a290fc5d7060a18728e6c0d50236059a84cc4db0b9a1df484c5017a02e301267bc5c719ed20b688c902b0afd1cfe41685990b36153c39f8482905b1e5c4168739239946962e691a518d148761bb8eaea437032c0965219860a29fa90bcd4f0bdd48563679048a4270bf430e52118e9a1d0c3c3900f22b217aa907c49d177545b629c916ca41b1d8c905c7710b19482626a8fe2a40f1b2c14d52058a6a1e1a901c49d177148066558322a3ff135403251fd8aaa2df28fdc02103c147e661c90170e4547de2188479098d47d67de91e2a3e715cc81f51f180a610428abd1571f7547be36a9048a3db31942b991eb8ec21eb430e51e98706479e0ec850aa3cb403c14e51e38aee33928f0c74d18f1477e2ad8606a3bb319461a902ea3b7172c7ff4c4398ca154c62151d98b963f3a8ebc185115d475661a8c64a35717148d551bf831a210a298c3b3073614c28d5c55509aa20b28bec55b17d145ee87085eea2cf11946194acb8ab6154c5654c1782ea305a3ccc0a30f3143162e99166a16b155485a4685868a1a12859c55b2189186605386189fc7156c8df4fc180b645ea601c0a5180530360528c0c99ab170c7e041b5836a46aa63ec41322f931d62aa8cd498e7032c07c4c698aa642ca3b6c09f0ed9319e30f8fe2903b01c403a8c751ff631cc0398c6904b2319c12e8c7d0b6a16b440e51d387fe08dc8e7808ca3a30d4422951cf80420f4a31ac5130c6947362d28482a39701c40398c38903b144c29b881ca393035422951c7903e124c41851c588e6131a8e1c19709993f267e4822aa3830a3415f51bf839613ca8dec60f237711342d885fca37315cc2c651b788e6183c21884c6a36b1d6463251b38392158c65151b18392158c8d7c20319461d4435351ad804600740f051ab855e07da8d4c1ad03ed469e2ad84f0a34b30d42f44ccd8b2a33342f74c1d8b7e0b0a31acc1d0c69468e0d481f09ecb3e547d085451ec946862a9855d0ab62e92296c5e309c214b28cfd0a10b1d46760698132a05b1224816519b89d200a28bec34507ba0f22782cf0503fa45f28ccd199233623dc0e58902a337071c0e48912a333238c47981cd11c9465e2bb861d0f561b6c3ae82a70b4e))))) (q (q (q (ReplayFast.packedGroup 6 0x9fc8a1524fa49e49421aac35507214d1e2e29240a68b18e437d5343819e03ea98ec55f263940e61e19038a63b15dc98e534184da09ac4e053358b1e1dc499a876ea67f09ac2c7533d84d6333299dc57325b94ce61e1835f08114cde823870ea66b1d8c7de82eaa66709c44bd5331809a059a997c573243d4cb612c82b305cd4cae136858ea6531cdc3b74a35946a09c44be532784da09ac4e15325a4b2071c4f746b3834e18bc3598666a647138428452ef831a0c8a92bd25725de2842990c08d02cd32e62708cb8a63f181c36a829b0b4630ca668ccd10bd50e0e2b3802101060e0c207531d84d64b7298dc26b0451465e2eb9196a63315cc66a531784fe174415353158b461872989c26706394c4696a82e6a61f1894916530d89b615c42a55265a4ca1042647c44d0c1e323a10cc21926174c14984c497092a2aaa982cab7260712745565301a60221fc2348aaca60311ac232887aa1eb43d40b452ff8b8645ea977c565154d4b962458485153d4b7e96a82e890e721cc2338a54a5ab0a4c14a8028a02b171c80a52d1833e058a964c26d14bd49d6245848515e1103e1ec840ea13b09b418e47398f2e1ce47e14cb180b2427210cc37b04310bae26d857d1962339210cc2eb04321254256c5530abe2972134c55325bd086696a821905d609a424b85c70c2e15cc5c28a4b091610ac3a286390b2209ac4ed42698b8e09a480484270c2e15cc24b8fdf04d2159c20792c9010648b425484ad176a49d483b854d25a23bfa96ac49505d5489629c85fe9a9f188438d421985d609a417a86030bce353c2a886150c4a125410c91598aa64b5210cc551081e154c10c4d4f85d6353c24a84970b8e2e14245917b08d622f26a7c26905d6179c2b3922d2012103c3128427092a08642e591588433020c10c854d1a9e2c328eec4350b524c228e8c49716d10f9e13f85d126090bae90782eb06f60f9a222c5b1088a17e21f3c57307ce2f448e88b7305922c1c8ee827f01aa18845d685d50b8e0a743659225246711dc2265225886a16c422386650bf2136c29c8bcca3bb11dc22a51d194ae09b486991d1160d434e52b826d175a175497a82fd1da7442c30e43e78aa6295c2b985c70b964b945b983e70e8a181c3b086d51da62c1c13f922523b93b4e9298ca70252082412c854b21a6136c2f18bcc87cf09a42a98a570ae63b4c9728b610b962e445d683e7160e09fc8ee80d526060a728eec27f08aa118c2f4878720520a6c0e389e687cf15cc9298ca70252082412c90d30b62178c22684530b062f34231815723ba0f9c1f18dfea1a70c4414690d29da7159c804840f084e01dc041854d20e606fc2c687710d7608bc13589e68a9b16ec27284e32466114a175c54d06fe483c2a985c705ea0bac1bf92ec8b4b071c14d454da41e15341348ed30aa6171c17a92ed05d71d143cb87611f7a1ce49808573078a3f44973854904120bf42d282eb02363f0a976c48726013b4e2e390090ace103c9648427245a154c2b98ed302ae49d45de4ed39da63f7a964d21d0b0508669298ca702ae114c10c8fb89da711ec23e8ed2a4eb115422985f3191d15362a9854d06fe0bd42a985c7259215cc2e38a4323c215fc66a92dd0f0e4bbc17e821f2052082493a829a98870f142438c430e8a1e5c10487611f7a4bb417352f9886a113297bc773242744842f5454d84d2153490985c723c2172c17a848725ee2bcc13f85eb0ae6172c3c3878525de40a47de8209053a187406a82fd08a616fc17352f78b96329c10485eb25df1e1c3b1847b18c9484e2e59009084e45662f5878d0c7246e22a6c5cb0bce171c17a8625245a4bbc5218573078a121c2a6879722b208247de85bf24254bbe977857325cb09b496ecccf0afd4b2624391e0a46b15dc2c6521d8ace4872916c56721ed474690f8305221509a613491d106b31254093426984d20f5417a86030ace0dfc96486150a0a17cc91d844d08aa10440ab92dc84d34b4c8e882690ab2171c1e192350e8a181c3b086390daa12542b98c43245a15241eb85a706b20d4422980d5053e087c2c752358916121491683d717422bc4013802106b20d442e5827f246a114c23180d5210548b6972922d25d3125c5da52e5892e2bea134d2f704d20bd430192e4a3a34bf496992e904d2156497f91d0a48f17442f551d18b8e1e5c39c8fbd0c0e1b543a2876105ea0f0c97c827f248e4742984d22508a5491e13f856706fe4b24923850aa5f34be458352ffa5a64ba417a860325fe32642b383d7004e008423b9234a60f2c1c2438af2a60b06fc84352ffa60a071c97f89e6a60b4b4c974826925fe2f445838bad04fe0a6c981c6d50f2217b446452ff890e4bfc980c49d170d4bfe96992e904d24bac9648d4f177909a613483d4a45b4b246a7426986fe159c9298ca7025208641ec802106b20d6c134922d07661412974d2e925fb295c97dc49d14994be62b98c6525ce152410482fd0b4a0bac08d8482a3a30a741eb80d506b24742976c2fd25cd4ba62ac82f50c060f0c97292f104da4bdc97692e906394bde18a92f58bc20a34959c2f525654bce2b985d50c394bc65b992ef893a2daa976c305160e4bae24e8afca5d31bdc37a87631f7a4b9e2b985490b3e1872190c26d05ea1af437c8fb3045e082403b82e702d20bf40bf8320a5cb189430a856707a9) (ReplayFast.packedGroup 6 0xd7c30386f7089a16c495991c905fa0c749648487261110069a98401225913de0e682a1053603542d3845509ee0c82200cb2119260864967935303c60a346418a6f164203545c181570802409c2208449081d1006307840097070bd41748ff305fa082498a4a6f893a2ad239ccabf18862aa20f1cb21259e4d4c9658a6f03c616fc13e844f089a2e0c06a835f25ea4a5c80a848725e5078e17a8b21259e4d4c9658a6f0b8a2e0c97a92ad0e720b340f1845519da05a20f1cf1f01aa039415081e30daa009c30383d708f63e4a39cc2f50eee046c0a8844f086a1ce498453779ee23e5c2c48f9ea5970864965843109914da6220936786de1132965d2cb0b7e409a965c2f525961dda9a9c21905ea180c910856d23ef187c8fb52cb82a2324a5c1cab5093a2afa590c473043129be5908b83060a29ba2a7c3c30a9d29be5378acf16424b2c5c144018802054426552f3a5e629229a6c4d50a914c2624e8b8ea39347245bd530396f60c8452f440188aa10042635263953228ec9318aeca5f703b47514c33890e30ca93cc5e30a5d40fe2b9903f0bde0bf43c3927905cd4be62b98ccf0bdd4bd65bd8a5f161e4ad496552cd96f22c3418292cca5e707244ec520b8ea2482a976c5d7060a4bb28b9d17316f14bc62b981cb0695320e8aa82f516f6297c5da826d0baa15cc55f81cd26a6187417e82e70412320c9b052ed8ae64ba61368ed2a41f17542eb8b04a2e72974967934d039a2af2883d1070c391cae8b9872aa063177c30f84792061425e30f8479212d466e182863f23c533768338cde85930bd410c86030ada488210cc2c9043233741ac516791a611a45db4cdd85924da266dc46508d623025f2c5c322cd18ce2438b9e859318cc9078cdd05922f9410c8cda8e73121c39c4cdda5d218cc907855509aa172c032897d25d2172c31981cd0aaa3372273c4e723354ba690782c9177a2f42562c55526ed2ab61af92f88c6718cc98092e88c67483c56292e9241e283455685cf0c654bae1b78452a5d3483c1648ac6a41f1254907529588d61194434527b81aa489a919c563246549e6104876326c1499e26a855524f13fd67fa84f2a48702c482a520fa41e4c242e5926714ba155426a9242a4cf4c240e68563258e483a921c06512f545068a08c74a48309b47db84b9064548ce2e281cd0e861d4c80782a1053603542d3936708a5483e24a920ea44f0d7c22a520f85924ba23a3c5550e8d13de1af875309ed472624e8b70a2d71aec37b4fd38ae63f4a8aac5630aaa29ba869c4131929195e32b842ea12302c41a64ff58eaa45aa7e9c5630b8a1d343cb92410ee21d642c7821f26c118ce2aa86330e8d334e2e891549803171491347478bd23f347fa4359a4f62f2a164c35904320b243a38bca956f42443b7474785920d6410c927a8e3f0c142b9926685930d64164920e894b25b43a384a48c67073494a434b8aaa09c48cf8ff4859313542aa85c506b23004164834b0c6612745268afd155a2e1c0e685d704fe121c3a191c91fa518ce26a85c5156e295c5d68b07039a175413f829b0da21b2c3aa866518ea10d41af923286973004164835907b60d2c97d835918020b2426a863315fa2ab413f81cd05361b443aa8fe313b918ce1ac8c0105920f6c24e834b89aa15542e28135156e295c5d68b07039a175413f857319a618cc9be871f0eca152414d84a30d960f241a5866499a717149be874298030d6417a8cd318020a3497a82fd24864bb41ac8c0125e20d642b990d2a48715542e287971f7a4dfc24e8c43170d30061ac8c0125f943661758bcc98030d642e2855509aa334c86c9305039a09b42b98c0125da15542e28c8121ba0f1457950d996c2490a669c35925d64bd417e8cd325e24c0c97992fb039a1554136857326a6187423d85a321b24b9a979ca0d25e609b48854cd3a5e24c0c24e8a4d0aaa171466952f3a5e62ab2981cab714ae4dfc0e6826d0ae64d4a975c4d50b8a4bc49758a0d14ae293450e8573086e487c9bd87aaa5d709b46008573260607349a9921f25d54d4e26a85550f521eb43a886bb0ec618e463a822f0a924d4c2c84c01956e2c1c92d8c00a4872dcc5b58a9315ce1754921537fa5e62eb292dc305160d185e4e8848713cd0d6610c92bd06b24c2492d84850c2e0d64984925b090a0b2426a849714962bec0e6827f05361b443aa8fe313b54df613f85c526f6472621a91c8a4b712542e28621187a15443a1900f0592125c525925b15f54a960e592a4a6f709fc2ee867ca6f3046c0b15377a1b63fd29bac49516e94dce133910a998310ac660435984324b3c1ac537184e2163a9b7c74d26db1bdc8c0536b82063a621acc35926d3086495e536786be13da9a9c07706be0f0c9a9435986b217149b1936904da121424b84ab176615cc2c887790dfe4d9a9b4c74d0dee4d9e13692ef26c9406680c9258a6cb125424b88bca6c712548e851eba3d64d8298ac573262a4d8626a854aa62b1d943b0900f0f5a4c5414e535f8ae6152a82bc1cb20ad4b3e2a992ce9f9309b47e4535d8392214282bd25920ae3fd29adc1cd26b345047fa4c5798ae16529abd34506394d568508594a36307a48d85353884e102a67dc74509aa33ea9a8d01d269f32ac14e534d97aa297427c875306414d2e26d85db0ae24d260f48516a4a343bc1ec51438396)) (q (ReplayFast.packedGroup 6 0x443c08981071d454f269e48113020e3a629e4d3f11a8145768ae811327914fc60848d84a2bb35bc0848d3a853f457414f53ef817a03c29f6cf9301cd4fae7f38c20824702f409153e985f205929f3c6232059063e0b68107031d1b1e3638276a7cb41fc32e53e388b611b29f0ccf122314f7e01690aca7bb01cc0388ddc9c0310642118e00869b069c10f834ca0ab01cc10f9054a7b715a428253d98c3e133a25dc0af097544be270912ea75f0d4c1c852d987de08ba885d1e304e2442a8c4c05900b60aaa7e0cfc12311334e2e38cd2a487157c96c50a98ae6482c8a84e938aee328c35a875105fa1dc48544dd79d26088c6eb523596a20c2458851e199aa4b7417e93aea1b73ee42265099882e05f49214c4d8daa1c8a35ad1e321b6337a331c4890e990b5e2e1848f23c103062b985cb0b86136c2bf8cd525ba4ea43c3878d02fa09c413987630ebe18e46268c690a96145428b9235083a01741a481e90cc606ac060909923c211fc1ef83c883570b5c0d586b50ccd4f5e058841720a94ec626a87550ec24ec4279537b8ae64dec19e826525b94836906854886a3014c1a84cfb8b8a33ea9eac5530aba275a9e9c215043144d602b9134a7a340d40fb539382464e4c85642b9836a0e441aa8027057207da9b2c17b08b24d929e7c421180d4f3620a845b180d4f2e20d83490711288e25881710c310cae0178a22864b0cac192861481eb05ec07a51cfa39e022a9ded3bd0ded4f260838e7ea78f02a403353c586f615a475753c389161d329e0cf890a263e029dfc2f505d14ef633882dea5374a6c22842df85020b7a0c7c0a7031e4eee87590aca773040c0808d62a76f0a0433253b5a0520a048ee8664a76735cc2898d88a7634d840df8209048d4ebe1328338a75b0dec9d5c56922e2142a9d4c26b0abe4b729d3c37b1d5d327e2e98c9ea74b021c293534d8aaa4d329b0c55526c1470e31191c2a3d315ac8f450c98aaa4322839c56720e54e362b4938ca453171c914518f8b8e463a8a9c05922a544ee0fd913aa747144c3cd918ca74300cc856539f808a408a900d201223149fe2e2927ea73b17143a6539b890e1d0a816c47309951a1e81686872231312662485eaa7330d7c82e534f8502420e06d90829ca74d3c9794bab8aa615745d54d8d9ca636340818ea2a72f09e412752e586063b4a955d2e525554e5627183730a0900160518004a727423c321539185f2065c0b448878606221a299c5e30a654e3e792861b1e694e3627281d70a0d4e2e1488132a71300a409492dea70f0834114510d98fe0c7a439c87314c9388e7118d5b221a34b2357c69f0d5e19a29bfc28126fd4b360e392cca70b087c18e538386e611042295381a7022d1c2438b32a70312142458b309ec7186c78c4df585fa4c4a6f8cdf11ec637d41118f149be34e0410f82251be14e066f482211e194dfe18182dea6fb083416e537b85fa3352357c25b0d5e088434d4c038072300a613c023184d0d461a880289c4b0f5c27183510a1534ce9a98e251a66041c70b5365816e03c29a9cd611a9204347384d618202040c6b04acf959e284a98cc0f905854c562dd850aa6132ef4981cbb5092e2f42367c6cf05354bd66c68f7103fa3d3a636c5d718d94bce181831ea59b4c4c6558722a1673e1430d8f9e9cab42cc72a4c83841a320a898c5e324c61702882cb57092e2d1280bc565045d26be4d79131133935ae80b8d6b220a3c0a965c1c704014b260e38722a5670b0c94bc0cf0b812b3e545820d159d498e147929691c301344705017a4c6405a94bc291005126be1828309135d498e0ff81f91ae548666c78f73241f07f47a851e59f7200a4071844ea393021c206517b8b7e0afa889c303222545ce43e849d10f542ce75581031b2540fe9b290199192127445f50179e7644146c04fb78db61eaa66bc5e119ad3e4e06380c90b813b3e2e5920e99af0a4415f4c838e460c0c80b4c75850209fc56c4c43a04215fa619d019243d2c8616c8ece957b0c0c8f14aa799ae3212200c40115212a6629a877094ff09c43ba4a4783c6118c9654a119f7a325a452c26d1f6e0c8c213817f099d1e760e690588e730c1498c454fa2ba0a6a0f1c1e3043211cc10c84f78c46065c26541e383c613dc2df8b21089a113c2a7828d06ea493c06a8a7f1531153e0f184f70b7e2c842268375249e0d7c2e285ef0f0e1d4427890c90b3e2af46198aa689ef078c2e292cf1642284427b87390a9e11542f7835f0f0e1d4486488a522e61e74523454f81aa153c54cd0b323ca0734523848714b91ce610c8b2114dd13de0f18b2114224b3c2f78a7f0f0e1e44966926320521bfc27b8a21060a1ce253fc4d50b8a17bc7fa8787039a1d44864835f089a10d46698a1b093a2862508cb21259e078c2e28a112596153c55e8aa7090e45ea2a7c5ef0f0e1d44864835f0a9e1132537c37508621154263860f082205642644a1183c629bc53f8a99142217442f4826d0f221bfc90c831c94df4b3c0f182f5207d1ce618e826d093a294a2a7c5b125660bf48f94401893a2a3a190c2090a9d078e9a9912d03c60a342009353259e2c842e282f50e724ab4537845506be31d43aa87530e8a4c0c2438a4906422d9a537c2f526a64b3c20081e3051a171439c92ad164203545374b838b621132537c28d0b8a0a8494b86d52052) (q (ReplayFast.packedGroup 6 0x36f4289918d0f36342c03088a2a1ab00941c84213819636ac16d8db504aa36e41288db305b2094c6d881a9004a4354109854529010b6e16d8db121ae36da16dd45128fa515ca279487019636ac038802522c636f42898cff05b5458e1c8850f22c5521e06581771b5552166df850f275d146e28d8dc4a907106ca40c3d91b7d51fe1c88dbca8cb108c20f9464a8fb108c20f8dbd1ff636faa30c17b02ee518272cc057095e105ca3a87190e521e4c72c83db07a151ee6dc945d82f236a40ba945ca78f07f49e34e59a8ea109c6df8e59082610ba9fac3430846143c1c587170c9600cc6708dad27ea36c412494511b694fd601983430846143c1c587170c96118c1298db5015242b466590d7856e03f2670c0a7022642b2124c1d11a1630646d890d703f636dc6d78ce1066608e611e82390491435e6d8850f1b6e3384128821d1b66435c9fa85451b763f746df547984b236c28a9d153071151de9d08dbaa8eb02aca2a54739b7651c61cb8dc4a8df0e846e2546d8cf61bcc236546b873a36f2a2bc0a928ab07446854e018736370267ec0ab22691c560368d0a83a337141d28dbd1c02371ca3481d1082a33f20e8c3b11b7651546d88e011b8e515c60381d10e2a36a483180c30546449c6d781a503d607e4a34c2571b69519e130861b1b8d4a5e0669296a0db41b403354659b7e4ebc6de40f19b8200661ce8dc4802f005c00c80f120ea07b2a31c073218d51866d4945d98e636aa9e6c03128a5465607f8da88d2f0e946e241d1a8aa36c402e83b90762370c6dd8343224e01b46d7802b076e06940fc8dc1082a02c49e691950e1e1c5486a869720c607ac1528db903a2096c6d954559c0209846e34e018ade51746d494551c0236d2a2ac3b11b76108ca2a8c070e2a418c8938daf04a636c428981a503e20a9412a8db8a8bb33f46e3945b28ba36d2a2fc3331b6d517612982511b621e6c6d9545b8b12371aa2cc5891b81515e23081251b51515622b83b91b85514e05580668f2b01cc3ca545183fa513e6e28d0b1c03162467ec3b71b81305605881fd0c6900460018011182914862908dc498d736a46658cfc8f3737141d88dbb074a0edc6de8e010a260d0c3cd878b0546030a0e8c1a7043e07443338c6b05bd147e11d88e08a37147c28d5313a62632ac2d2544d90de512e2b288b6965b15844334adb95b62ba41848b2a95b70c141818ada95bb2cb4182830315b9382677a8d5b021639aa6e6cae706122ca269fc10b0222044c7044d299a52041469f4dc99b92088c10f8dcc9b9337241108e7a9cb3512c72c83e51b81512e1f683dd1b7d04861ee812081e705b422d80f29107027c4415449997a454ca23c0170711510e7908f5103f6363a443c887111129e653c8a1d039a2c4241fd443107d5116181830515b1510ea21818d030a23a2a21c9c3030623c241fc85b10aa062441f4e4f9c9e34d40fe8e42a883262c4ba89c4a87f0c0c7ed4cc1891633023c0c18302971e04344814aa49711cc63850dd8bce0b4a822c223044238b2760c5c521b9394e2b58fd69c3712349254799805a1e626f3c2811ca537968228e1a9af73794760813b1c3d359e2b48ff09a2f06249704d158276379a688cd151ace344410f8d169acf08841118d689a2b34546b382251af5316e2b38c5aa87b11dc649543ba40a15fa9d4c573275150e62b38504a2e30dfc8b89072a86f155c247874ca0af155482b490992123f8c474529fa53e4322a1ac6052809322e6458b47091a24aa645c489090a24b2206c411081a0d7c1e18c8a927324e4246848916e550ce86883750882103a961c6031699479e245848f125918ce9618633179d0e162b4838523cd50c627281d720e54afe95f896709122f3a9cac56906fe021c84293a52476103c1d99394a85f154c67951078606441c979429d850a036414e542d891a1d329ded3bd25e550ae2ad858e9f9b3f3466f4d219a42169c27a54298ac24b1a678c5d119e24962a13c993158207245065299a5724a645305051a0a22772a12c5a70535508e8458730a843156c963541fa0ce13c2a0ec415085d506e84587028807100c611541989a63402a0bc0ab274150562ad855d17113fae2aa8fea9893174462454138bc60b1a171c281041a0b8a562cac5192d50460e58c42a693176c9a44f879ea23a941528f8699a3136c2b88cd0a597414c965540f84fe176c0f485a50a2e503639b86caa76309949d8540b83924542959c0d528150b0e16192b301f1502e88c84632055502612f8536a80f085c176409180920242a02c1cb258d500e2b38f4386fe1412283c5690a0d3c2e1bf844c9b0f3c2c6c38d709e173c2c0fe81fb1e2d3c2e78581ff1e853caea018f2d08323caaa01c41508463cca362c0a9034e00c410f81ff04ee1b140e8540180ae02a44b653ff804e007c17a93108f4f06b461043cb816e05b43d34121868a0f2c0908364a7fb010404653fb809602329fcc5cb19b14fde028844ca5cf159c2864ddb828204dc6ed517b8b6245ea596cb2d06122baa31ac4230c691c16019834507ca1c1470ec09f00cd18fe2a98e1d0ec2152497385990c7d38763d687450b2e187209ccdb11c3a04e471053f5868606a421193a2a7e727f44cc81cd13092b360e381c915994bde97b8594a7e34fc453d81c7143d4fc60e581c91401443e01890ac9d47) (ReplayFast.packedGroup 6 0x3ab26dbc0771b9239e41128e8e9b6b188c61e409b8ae64d8204bc46d0e621ccc845868f0712026c04b81909b67108425884570712508c2364db185b20d32195c0b90655331e20e8cc69b5f059402481629b5b013c02581669a07152c68182dc9b571414271840e9b5303140964d8d8092022a6b1c1cb20b134b68898ae29a172e642b28a5e99ff33fc6858d5903f63b72685c1ff03f2355a67fced71aaa07f476a4cfb8abe15dc8cf91b299df10ac2c64ce78ea240a486584f29997157416b4cb58ac215545cb4c778aaa33ea635c5c71fb5318e4f684d513d1312e6258edb09663cc2625cc4b18c607ec2598ee498c712cc6b14c4ba1fe3d6a60ccab91322282c8d98aba982b494c6538311019609641634c138306036c9004bf783062fda5fac48f0c0d2d0e0c190de94cb123c63b48a3a6ae163a44cc2592825221e8b282e68f37009401080e68f2b29942158a488f17183c30983388e9310c420847159d4239440818d8a8d9315742ad8b928d2f2ec424b8bcc8cf30a349c546679b1a199c70881111a85199e08581051a5919262d885bf058118d631182f918c518a62ad84d30b1a428427845219d46382228ec27f21050c06113854705350b6e2a9930c84ef15c42c642498ad2142a11cc5b12075084e7f492e283d70d7c1e193a483a315ac10c40f58ad64722078c5bd0b5e0afa077c41702fa1c62069c3fd0029033e443830506122262066c2f90679019e0578c12803333bc8564011a8c2033c00c8dbd019a019c6d881d11a1607f4a2b80d31b7600cc89a801100ea5212069c01928e236f2068c03328a5033e06680671b62515c0e88d0b03fa033c06882db1b7210941318dc681a300646de83951b7638040e88d0b0066026c00c8dbd019a019c6d881fd0826514c6df864101a24eba00cc0191b82034c07a8dc681a7074468580cd00ce36c40fe94570c69006606680671b6207446858c151b8e03bc0338db103a2342c0668c151b8e03c40338db1035201cc20a81d11a1603340fe945700ae0064a2e90c721ce1a5c0f54067819a09846e3945904be36e412c8db304c2371c066945703a2342c0338daf01a637146db839d07660ea46de8dc31b764fd410940d384b236cc039825f1b7209846e3945703a2342c6e2839d075236f46dd8423006605f489a406780e6015c01881ff043e069c03386410c9218a43648cb50cce09dc18085750e3103366da878b01a637046da82390832033211ccdb50a4214746d980d31b8251d40e88d0b00ae08e403990c721ce468c151801904aa19e46dc42398e9236d2069cdb51b8a0e742908dc51b7a1c5407a8dc704720ea46dd834303a2342c1d48dbb00660ecc6e1842307161c5c32580d284731e2c6de8dc50e2a0ea46dd834301ea371c211852103a2342c02b838b0f2a430c12a82391b7236b412880a7049108e638a81d11a1630640fd827b047236ba3cac423274606a41288db28f17094c6d8474984aa51ea38acdbd1b8210540e88d0b28ea015c00c82531b6209446d9825704aa371c6dc947b28c6439c3c58697854619e6152919481a73384069452184a636c46e285211b8219e46de82511b6601cc1cb8dbb0742370c0e88d0b28c2396233cc2531b62143c28985831b8d14866e280f51b8e144ca35451d84a236d228dc415168503460fe945700ae143c00880d10e310b6e6d4817918d5084e2119457042636cc03982db1b62514431a42db9b86097c8d48db9056e36a4665845b02f25122109d45704260964a288db0849336cc0b79462842718d4a3c40f59b8a095c6da81d11a1603d40fe824881eb0ecc6e1945704ba084c6d9864101ea09261308db084270744685801908c6439407c8cca81eb006484a8749054603dc6d482a501e3098c6dc40d3a8be36b2067c01901f101860b88ce6803300646de842100c236c412f8db900c2519c6d8406181a636d400c8dbd01e2371c28980191b7a01846d480b504a209546d98db9054a033c07a40f1a8d2034e069945481df09746d940d3a8ae00946e280d300ea5202069c0611b5205ec6db80191b7a118405a8cbd21f2041c66582a3054a36b46dc83292265033612b8dc6803301846d4817b00c236a406680d31b620a946dc86971a16006486a850f04aa096c6da8db328ae07f43ca40d3a1aa14946e24019a1aa00646e080d1883214846e340cd80c2034429186470d2e342c0668db104a636d41099457274251ca066c6971a16034429186470cf2418c00380d31b6a025c06640d380c237141d08397199651da003c1fd278e001c0f540d180c236a4077809b02e636ac06880d301e203346da802518320e441ab945a81df01846d480b501de07446858213a8de332a066c0611b520164012825304aa09446d88db91b6605e403980cd218e51d407840cfa0ea468a066d0e717ea468a030c025019a51fc0308dc704c236c4067825d1b66007412b8db5042633fc3a4421383fa1c52067c0611b8e09846d8805b019636ac12b8db528ae521c038802521ce520c86340cd80c2371c06780cd1832146a030d487019636ac03880cf019a306416d8db504a2094c6d98db1042601843cd8d0b1b8a092428e8dbc849336c402d8423189651d40538dc1049236b2030c2130d3a0b6c6da82531b62016c0658dab04aa36e41288db305b206a406682ef290e01c4a328c4b21aa)))) (q (q (ReplayFast.packedGroup 6 0x314e1be8c529b83178c12a82571b8132ae3918cab061552ee2ae939aa97331cc1634cc18aba3302a5ac265296952de2b98ceea96b0bf4a5843cb82020f2aa59cc7f0f4505960438164a963188c0cb80cca95f04f441653b18ab6476a77cc5732761364e7558d93020e3be27f3c24b1fce4a32a56d21b058d34062e28d009b2b09fc6ca54ab891a3ffaa54c74f0eb24d825f2c48d17c9529e0c19180982709c460954a588aa05a40268caca94745746aacd551db2042c7324d55a2ba355268ec2550675346e14091f487c30f8468e83dd07da346aa50c13302cd527e09993e8a4c306fc9305161a2c24212a4ed259209206fc06a9260a9370d7c8ee8cd2a4c332949309472a9130beca4452d198e64b42a4cd19d02c54f7e13f93dea92f1d8c3ad54958312452aa49c1830645524680d8a468d0b1a142c6514d8306036c8a6548f837e454266ec4d30bb23372a46c31d04120994858548b8ad648aa903c1cb09a609fc9359206a2a7454c8a854898ad6021c12653b18c72156c9d8858ea2a7454c3ab4c89878a3222a43c19727d152163b8935aa68b46049a2935a885310a467e548382a206629b3c0291f724d9a097c2e5025d4a5e2f18390a4f307cc93c4d19a52e03e21f0c3e11a31520613f947f81aa457a7c6cf8d1e9e144c7cf536b8ac24e6a8cbc55325fd3ff62ab8ffc9c6f07a48cb4e2d88e613da695ce371a5607ec7164e4da6d63932774cd3d03f234ea707c1110216383a734ccff2792044c084915d03f234f26accd591cd2042c774547d83f63a12a3dcd111be2042c6db5479a00e11d48bb5385882a0e22730c07500e239827dac2ff270a3ed2a3ac5cd28e951de3a89029284a3f8aa3ac5530ae2333aa09c27f282551ce17d80870ad6093aa38c5611ffd51be0b88190a8cf519c78d546b8bbe17f2a34c2fd23c5519e2898f2284ef154c13b546583fe35da6e8cdd11d554cc60289330a8c317342e889a8a8933c3c2fb8f14a2eb159c1bf9174991f14fc1bd8477191e17e2994d34b2652163aa13c57107d70fac2c6503b8b6211dc81d52999f261124811437389c640f41b9850a99134324644934c9bcb4a64a134d7b9af637926ecc959093a253a6bdcd7b028204dc6ec51538d824d5a810c3ed00720d0c28d941b06c93786a24801322a532c603780751bc1221e0388cb08cf319e444381329f5f3ebc7d68f010966408231fc5730c7d517e17982e69f4701cc03780751bdd3ad623984549d3b3ee42294dd188c211647d14dcf88ae3a726dccdcf1b7237441f68eb4a8bb15ac3a4545b9eda116c74a5459930a09b44e55255808a07822d5c5c7039649542d5421f8bd61e1c3b18ccf043e152aa2bc7510ec61d3486483e318d133462e68cd0a51b012c0f04eff89164a32108c1a904213b8e0858efe983f042c7714887910e0bba03fd08d183e01fa8cac4592329408620980af00c2446a27ac4d3039613d21f5c3eb07ba15227dfd0210bd13eee17882e6986b3eec7df921e85b740bc61a82daa8ab016402d8e8ca08b41140084f83862e3e0a8aac27b1edd414e82982068f431e848f14ea988ae11647544be9a2aa29ac2ac8be8a8a3110c073544f9e1616ec83953bd82364ef2708ce11063d2c762e28b1c9fd717147f5527d84e249f2a09c5d122bd50062158594a423170c90853f586064102709cf1f1ee207e47a74d2f9a5e042c7094d1f8212347a820c31f208215fa9f7c55322394f7e2a99014a7bb156c70446498c92097c60e4db1815236c29e7c17502e63aaa9e3cb33091a249a739c57719dd389e71393b91ce54e8e0e5920aa7430a049055397848a09646c3538b8ab6274a09fc0a3027d47f68fe8b7ea713021407353878ab6154c46e53798ab622da366c1bf0d994d9609b92f2a6bf415c4f7535b8abe4caa60ac291182903ce08480f2a6b3154c9af53578ab24e1a9a4c073280131662b38c58948f13b452341e389da078a537c47314dd00160ba8004a11b1054603501f8466407a357d08d0d5d4c7e04f93de9c3b00b470e531b820a4d92986c457279d4bee0ac8d8ca5f305446d452e180de4f72957c2f5271149a617b9396a3d715548f5520b8aaa4d62900c5c7263d47d62ac935a9ac304146b043f389160fca8e4c28f255d468e17892dea33f170c2e38abea047013c811519582e64fba60ec5b11839463623a91658c3e131a8b1c0e501c6139a8b0c265084e1652899c5c5190943fe17f90caa1f30864874c56b21ed439e13892e0a1cb0bf43bf50df8aee3f7a55bc577156d435e1e08bf9077d33be2ae8ceea1ab07cc0de50cb850e1dfa667cccf0bd5428606a9378a10f138483950838aee335283ac4871ffd41662af91daa03715ac6224fdb89a64d227e0c55f0e853b9623492fa9dbb157c98d4dcb8aa64be25f5c5730aee2faa67dc26b19f537262ad85732416432255bcab70b1918a62bb86289b6f36dc6e48dca9daf49a46514ed5a4d2337a756c1cb24d23f8a747cedf1d0e041c6b94c2b84e230aa73cc1a91f8139668fa874e9c23406c1534e0983963712700c7730eba4d226e2c5c70e8a181c3aa86d51b89371e2b181cd0ea240a46e2d42509e5370e0e589789b8303c42974dbf88ca45826dec10f197d36ee3cd84eb201a43a22d5c4d30bb216aa2a7c2810a9d365e1bb92e69b2b173484343e19b2e0f846ca4db99b9e) (ReplayFast.packedGroup 6 0x1bfc3c686ab10fd24264b8826d1b9521fe13387df038e081c08692c48fdf1fbc4ce8a71142a071c2f792c50f0e035481492c915a2492c10c47ef8fde17bc3c3878d0f221d4481486ab0dfe21fc9f89151143e29ec13387df05420434103487f934e25c492189868fdf2674538887f15d10b6e16d87ef00d6154c97f88e911ce12244d147f18ad63be208cc1ff02310b6e3f7806b14e2267448b80db10fe2ba42b485ef258a343c3c381bf15a2542c1798ae1210e0b6a3f7c5530fe21fbc035893b11d2242249dc7ef0bde448403585c3273623a44d14909a72a267a3f8c7ef00d643fc3f888e984e2372a3f8c5ef0f1a18e43c38751134e13547fa90c9037e0d7c6008aeb133e121c4d147ef80d626744748ae90bde1e3431c87872052154c3f887ef14e224248f985731b9605f42c68273082e19840ca830f0e3a4462484c06b0bde1e1c2e18ae70aa61d342428ae491d32674538887f89aa15540e58ff48c6f174492c863703f24c5a43dc26b1461212ea398251291101ae61a806a8803496482481bf03db03549d6406b80d607b420085d10bd21e1c8148747a0921c7606a924a83db154c03585d10bd21e343af8787205207b49a5942f0e3a2a5c90e94388e3b412492c80d5037e45c45b041ed8ba217a43c390291316270c922904924b2122c06a81bf22e226f2035cc3500d607b445785e705a23b945b641ed8ba217a43c3875103da39ac42a41ed80d617442f487870ea245442f382d103da072c7728a8e83db17442f487870ea243241af84d51316334c068c43520b901ae2f382d103da01ac06893870e3a50144218be510fd1c764258be511a503460f685d10e8e034438e905e81a3179c168806b0ba217a43c387510aaa4544a02887a80d7068441f8ef71dea15041dc83b3075a0e842878d5b1de63bbc77880d100d6146a3a3c5d10bd21e1c8148751127623a42a984d512122f943a3502f8972452a0f6cc3503d939ae457920910ed07b60f685d10bd21e1c3a887472052429c81793748e8f2df49048a9283db17442f487870ea240a4853878d0c721d8c3c288550f8e27144c5855309aa45448648747039e26f4a1381ec91d321544c5904f11d1313e07280e3189d21ee2e885e90f221bfc2f382d1034246fc77b8ef50772356c735887a97cb123497f487b90f621fc5f288429cd746fc735890d131e07fca494e6b81da03f473550a7a14e271451b92e31529429e8a8897592ea51040e48a04a05f17442f487870ec644843a3925c83db135436b85d10b8609fc6698065231207b44df4aeba2c251ca16dcaeb205e154c2b882db0f1a082431c90a7048d426684c858caa2f15c46775515a5121d32a89cc6907be09da49dca95209e24ea3a3c5550e8e135494f8321837e0d7c190549b8916402a92ec5550b86526ca1c8742a37f49748df55118ab250b2a87caaf12a2413c460550d9f72085c87d5507891221f2a7bc55711f948dea7b8940a3af541c91b91d716f9542e2e394369b83094c6e053b78b8e4eda668c55319a103062a980c098b70dc462d50138c46404a93cc4e924f1138e2ad914e86e3138c1b84cb180e232c2975c44125d54ed62e393b4a41b154c9064dab8ace36aa28ec5d10a390cae088832a80cf05c4033526b8b8e49aa854c55b2151078e2f787850dae490c0f18a3aa1ff156c2a98b1a8643522419093a483c721c40f18a2114a643fc517550985fe28baa83c93b109606344b151bfa37e2442a4dc5ef0f0e40a43a884d529364322a82d2272191540e2448a9ea57700840428051081d4a9e95d92a6aa0315fc77c878c80ab020c02a54ff82063aeaa7ec4891ffd07b621d81eca9d712248055391a722257c2438948a72312242478b96a5af4b5ca75848f173d459e2e187431ffe1d4c2cf85cf0ba213c457f4fb7832e4e4406293e89dcb11cc9c48ee499b73edc64b443999b6459a0f6c6d701da0aac0d281ed0d3a18ac26e84390cc953ee1848c96986b15cc61a54f98c1e184412354e5847602329c4c0fb20fa110c2274945928a4a2e24794e48e3b1c7494548eb92424e2447554f7890a250a9c4c48711dd24862478489139d1c7638e8913091a2b0238ec92129ee324c06a915727121c72a7bc92108c64af48ab88d301b6258a490cb11091a2482a7ac8f3091e274aa79caf5091e2482a78caff08d2224a9c4c48d09122f2a95ec485091a256a901c3750ad6409c649844108864e242074ec39096123c45b4ddb86ea104268ac37d009e11521acd2bd06b104e609c8ddb1a2a3b0a34bc697092a480aa76d4ed091a123c5794eff9dfe274424688eaa9df2cf4234889ea9db2464245891ea9d74b5c4b354e993ae123c47a412982524abc12d82ec8c6b0b3c31a54e7891e1224578494592b6121c4a254e589122e4aa71cb5109162cd2a70c5cb0c39537e0cb8218a8732a4c2458a8c86e30dc4a1c54dd8c463f52a6dc28d05d55366023809d0d5d535e28485bb089945d6a1c9175156716bc2de91291565530ea618508a9ab12242478b94a01b40347c954d386d64792a68c5612785077e013802103bd533e00e808ca99b4b244f454cb9b764fb26d7cdaf011a4fa2a64d2a513212266146831104322262a63c28d062222669298ca724362262a62cfb92261530e89383bca9830c5415f54bf848e4a3412553f7a7ee113aa5ec5bf24c6)) (q (ReplayFast.packedGroup 6 0x53fc6d14a9380f2405a4e1c9c31a1929c689e81fb226d28c6713810d020e386250acd2503f2349a4e4d3b91a95270e6bd81fb02712676247927e929f31cc15e494389c232e4305850491a3231c24e88d092771884a35492f9e9e042c74349198a26369248bc917228a35bc0fe8f14922f3d04a328f08921324240fe8e4c921339040818e8a91fb157c43848f584a6097c19c48e9805e00b400845bd978612745eb435d8b7a0d72458cd1d067d22b67008cee8a9b0dfc2a64889970a122449f486790ce45c243fd4d5128d21f62458487091e2562433c37f0ace4e0c207804b1d3a50c4044485f9252122459d42cd859a123ca81485390a6123c24388fe90a723f42448a40908b21142478487125521165988489124d18de31b8b5f091224ca380cb35091e24ba32ac7510ec6432499c934c8923122424389428793124438083c889cf23c424489e6883f32ec273913086a330a49b08345083e195207ad4732162421407a81af03460d42421c55d15ed1fbe9bf936522311fa6a738919090e24723f3c57324191d1e48f8489160d1cee3918ad68e7349d498346b385b623d2340d17106fe50c40ec8e9c8643135466c832122a119b6213920c8c6f123c24389368c5f122c7ff4439986e1acc6144401979612244b1434789162562166c90b090e243a154c43724d50a762b486251fad0a2e9d783ba81a30bcc06841ed89aa13c4556866483c7154c3a640d18526085c6d48ff280d70c248f9403b80d600ec068889708d22c0a068c03b225601ac01d85d108c6179c9c485eb0f0e40a423182cd223a412406a810508aa199c1d88ea4807700ec068888d0b9e223c2a981e329fa21120f1c03b00d6034444684651122154c44785cf14de41d444540d181a201ac01d81e308d611a448d8afd2496035457d84890aa6484453a41e381a201ac01d84691236078c2448afa83c753c408cc55523b503460358463007611a423580d115fa29d45378c7115de03542ab8afb090e4842068c06b007611a42358afd08c653c453a855514de2bbc068848715f503468b3927b242100ee08c806b01a200ec0f181ec851315642ab886683db17442f587872052448423185c303da15648058c7101aa4124145887d297621e20f6c84110d6122420041e38076034408c85d100d6170c14485eb0f0e4484814924b14de0354824887d24ae4e6c43c403b80d6046406881ed0ba217ac3c3902908c6078c01d855920160a2e64980d52092541c42141ed81a20464035828914de00ee2e885eb2242170c927803b116e4e6c465403b8ba217ac89085c3007621e49cd887c83c7218c01d886e81a301ac08c846908d603440f181ed051617442f587910dfe1e1c814912124960354824829d121a529c504429d8b8629bc54e94bb15550a2e2e88a4d167a156410c8fff129e12245d641e381a201ac235846916d6174492580d50bd61e1c8149049151d0346035846303c611a415481350bce0b3406841e383c601aa01dc5d10bd61e1c814904919e200ec3c286d704fe46243b185c309aa30dc66c81c505161df414e950b068e4012200c55320150aa62e885eb0f0e40a4a87855519b20d7c22a80d520922434a758aaa82331ce408c428b807617ac3c387630b86135461b8cd9038a1df405d83470cda32fa144d3010ba217ac3c390290ea2118c82480d508aa54141bd843883db17442f587850dae0a1c17f82a902123122068ca6f0ba207b41448aaf050e0342144d1a10ba217ac3c3873b271207b45578a9d0fce1fa426a80d119b23f3c2d4828b05120d7c01f836120ba18bc2208aab0d020f5c1e28fc3198a3a7a0f6c5d10bd644842e1827f01a22e24a5d8bae83c711ac23485d10bd61e1c814875108c64c045db904901aa541208cc11910ee09fc2e8806b03da17ac3c6875f080222ac24e81e28803034445741ed915a119445441e383da26fa08cc1e300d611ac23485d1023217ac3c6875f03db4f149a58b6e8233174408c85d115262df48fe91fe83c701ac23489be8233046413f8a8e82332db4068c5eb0f0e170c26a8cd90efa0d7c068406b80d6078c4d58aed112e0464510887f2239046603581e3112e26ac57685ef0f221bfc3c7863b0f0e40a40f689230306524c08c911c83db01ac88e806b03c617bc89085c303da4e5457b94bb161907b603581e313562c6c87f940483c701ac0f188b110be17442f487850dae1e1c81487ef2239078e20081e300d617442f487850dae1e1c814911d209e1fbc47a41e383da10042e885e90f221bfc3c286d70f0e19c4814806b223a078c92c87470c6e4b8ca84474793063ed44dc41e38ba217a43c3902900d644740f181ed0e8e08620f1c1ed0ba217a43c3902900d644740f189fb25c629a20f6c06b03da4472168c55b13f507b62e885e90f0e40a492c81bf05a207b482442d18ba217a43c3902908021e1436b82d10fdf0c1431b42d1880217442f4878720521e4437f949d0bce0b4403591a113ae4bfc24589e31dca27d2200c5d10bd21e1c814806b1392100451d92e32239100603585d10bd21e1c81487ef080244723f7c9c90ba217a43c390291702447416dc1cb24b101ae03582db111223a442942db80d60b6c48487ee8233036c08c82a08fdf1fbc16d806b122e267450a8a7101b6071c96247ef85b601ac3f7890991d2242243fc5ef0f22) (q (ReplayFast.packedGroup 6 0xbc4929932d18e60b1c2d885af0a16183c19e92f908a53fd690d8b83058d37c60788248982b329c92982591be1253e146894e908f45643a6484386f641742dd824922b216c4421924b01aa0d1c60a85cb1ffe0b349f0884690870d1c189837b20ba188c1a3884304a640b4199917a90870dec82e85bb0492110c2d88473249636341a38c1501ce007c10d8842982b494c60a812c9faf154c99d4fb7803a0394a504f41a99e384a6d7c19705f236ba715c28d05e20c444a7cca704b2253a144d2ff0b9640ac1444df1a4360af2078c25301e10a267158288944b0a3c86a48438b9637c44298fff0513495c4218a25269e0a22715d257144a15642b292c913ad389671280469c27065c7db949e9b9b071c6214c35875a30d257bd3c31319197e0cb862305f222c21a3c3470076197c71685cd0e72476a53ec7390e99222e24591da8cbf222c32f85d10b8617ac3c3861714f904a696a8129005129f69ea874c920f154c48349119222122c2428a408cbf0d1c32f846309ee00ea32fc34714fa15a401d8ff10b6a092428383ad0cbd29f6445834722b200ec17c81970c464dec97f8a7d172e2b0e24e8b8c94fb121c4f64947a6f6447247cc3a9075a131a445c88b11f2118c2e8948118e123e647c83471116251c50bc37b1423092462793aa928f17442f491212072170c8ac89110c5e29042428ffe9223295c9cd8a428cbf5374809838d0752197a483c55d166d222e88e888b120e37349e28aa4920f17441a3803b111617ac3c6863911ae44749e294b7158522e61bd89069117174447c911d111622e424593a9141923e61a38e2d0075235e88e855305f2188c0cb937a912f0bf4508878491174ea45034843a9ee24122e6c5531085147616791e08a1b154c2ae8948868f0dec4838ff50a1a14741a3846b0b9a0924268888f112a222c71588968b9b3fd428e94ed22b2476a28ec5d10b9a0dec28684631fea17ac3c3902911ae14742e885eb0f0e40a4971915910a63ffa46bc5d1251222e682f911c8b9b1434231837b120e3fd4a3085eb0f0e1e342e686391222402c814837b20ea147612485bb253514361bd89071fea179c47c8569049214342dd85b50b5e4f4450b8e1304ca17bc3c3878d205218e428e94ed1172235c8cb8af71fae500246bd08115e522e653e9475223914762f7878d0c721e1c814901711ae3d042a98dcd280222e428e89469e833d044b2c55d2801235e46b851d12ca37344b35017a512465c88e4ac39b9a2b0a50bc37b120e3fd42f787870f1a173431c8911142e402e4cf88e72a1626aa50bc37b120e3fd42f787870b9a1e3431c891120523bfc7eb92449223263488e9517132d23e67fa88f90ba217a43c390752052456480590171a21241e29d932291f345642e185ef0f0e40a48538911120e405c51088f92a16285a483ca01120e544488e50a792e2269447395111355384e85382cf1c25429e1dc82cf1ad5244681485c31222405c53189012a16290a488c9111542421ea1b911ca0eb17448ac8eff1ffd17364c988f120ea27421a3c5c315e6173458a83470bd5420648f950b16290d1e2ab8346a0eb542c4fa50398ba2420497145cd8b9a17445895017838e4b8ca769200a017495c94492fe9feb0dec925905d01aa16ec12485cb22b217ac3c390291de23ffa7ebc5530aba3d021a3d12127361e1ca1b83470e993ed6255858c95d32ba43a64f41a23a252457b904f11753bd62e1874c87eb123c1fa4ef18fd241241664eefa95a1e22438c4f70766470a144c28910e13b96128832705cd3b6e2b08563142d3a962b0856312ed3a7e2e58945249e3ffa74ec5cb0afe3ffc3c38da924fe15844bb4da992fe15944e94d83a3ce4f1a512c55f0aba289247ec55311f92e9ea50804b174d28f651e945885a3154c16848739b5221ca430c85b10c2279423389f691af235c46a8dcd112135d67828d7503f2360a51ec2711479089e8b582269d1752a48a84dad9b5a4c82740c2591d1539b612980cc9cd737345aa4e5f809653926d1c55d1735185e6d186169c9b28ac2498a269c5715c41e2842b241928f61358a3c929715749c5443988722584243894a8873123c2448b9886c30d8421c4dcb9b9653ba713c0d510cd3866471848d12f9380626a84db13f131a6634949726953736923926d2695372e235846511352c7e6e58b050bb22c7a6e5c5db0bba2f1a6dbd15925fd36a694a886d08d2293242dc85b08d6119442b485b93ba11a442d4d719db63a040838d709b47121424589ce9af7157c2ae8a489abb2eec23488d688034af42004d5b8abe15744bb4d3589aa1992696c55322f93496826840e9a23214c97f4d0fa08a38aa4a7c94f05d134362cf8ad684ef09dc81c91a490bf134c28b46558b1a109c32a428b85161022423c85f08d222742448846908321ac244884099df15843034cd3a88a3732662d25b16e532ee6d487769893312408981091a8931266ae810b1cd928c66db81031a21272651889c91a6930d61d484ce97cb43248a788de974f0234a504b61a3c61a5a28ac4d30a2a326c279435d8b7e0d7259dcd2d0612444c5924b358ac6512a58dc55d0ab62e9a581c61f0bf92bb62ae937895d31224570c48d17212b5e2e2923e95a310cc1dd4ab78ba62ada19bc33727d1197696b8dcb252105b60b5816d0cba079433a4aad9cbe) (ReplayFast.packedGroup 6 0x46848ed80d709460b3496381cf0afe1e1c8ed84890f1a18e43b19391141e15cc34247b9a3b650d44bb44a385aa15fc3c28fbd0f0e1d8c3a885cb1266252448587b922a2490c0e2933b192e026c13a893f02fa128c67440d7a3b615fc3c886ff0f0e19c481487850b96035c24488a710f21fbc59840d79292242c06b8926914f2a34591882d01b6229a43cca8110f2060c9fa47e7933a0b343f38a0fa7f24e423f3c561258e0f8c1f484ef0fce4e424cec56123b5253e75a80d51de10f2e0e780ad0795251e22b90c4922321f491b44e989d22892248c4850921240e81d8c8e91ef0dfc8ba421f8ab2087a471c56128ad222e2e2941e910f154c9bd485b8ab63a4a409c6132949204602493668f93171466e47b78b8e481a34ec173110d18be1048fd089b3072c67840d789aa035c66c44d7962a36545f141f184fe0a044cd40d786be4ed2032c69d0afe1e1c3a885cb0c5e07c410e831901e246841ac87b70f92072c032915109f2339c26b84d91176204c408803d01ae40123dbc57f0f1a18e43c387630b961edc96947cba45e2f8234ece2d0c5e07c410e831901e2468434e885b280a1f262bf87851f7a1e3431c85cb13ae1f2c3e48c97267615cc84c485b8afe1e3431c87870ec6172ca0291db29d21ede26a83eb19b11a764a2865d8b9646847ff46499aba119423588c48c5f18bc078857f0f0e1e343a887630c72192488e8acb2192454401f865d154215cc24a86858d0a4d3232ec57f0f0e1d44864876309aa1e3431c83ea8c9307c43178649032e188c17b855b128d19262bf878d0c721e1c3a880f10b86447456584d5219219244858663153d19263b183eb8ae60faa317c1f101e215fc3c68639154618bc3248ac1296e4472324c0f115460bdc3118197223a155c9bd462f81e22a8c6658912867734347ff41f18c5e03c40f89243067619743248a428cbb03c419d92430cba26744be465d81e2197419d9243282208647268a288cbb0cec50b924f129d19265208493147d0cee7169243067625dc92788f68677490c2b0833b05ae238a19dc561248623da0f8c33b0afe1e3435587870ea2172c31782a30c92158c32e885b131a07246e991b31f9e135c26c826b0f6e081c0f88033222a1a7242dc5630afe1e1c2e18ab30ac615fc3c387511ba64c0442d83e92679216e2bf927f0f0d1976716862f0c9215fc50787868c9315fc89085c3140e15843248fe1141919267168a070ac223dc4b7462f867615fc3c390290d76172c078862f0cba493c7168a1110b6071c9648fff0c92538a42dcaa311162b0232ec0f1067618bc2bf878720521aec2e5924f1ffe53d494381c725921c04324cca704123b72317ca4510b62914239924f09ee240a19dc33b01e2170c488862f0c9215fc3c38ae912fa25dca4d89708c5f03c419d8911143e490c3178aa1092e2a72317c5cb122215fc3c390290cba490c3179304943f03c419d89110afe1e1c814865d143e50145034a1f81e20cec488857f0f0e40a432e85cb0c5e37949638a0c922328442bf87872052287c4888a44943f15fc3c390290b96216c2b2862f1bca2b0492c8b1090b729842458af486770cec0788e2d10b50cee716833b0afe1e1c0788e9f2486283e166927e867738b42bf8787205203c419d865d11ed0cee2bf87850dae188c2f38a0f143e291413f924f12060be40cb82cf10de293c872833a92070b5c4814af784d608ba57ad24f23b52ba69218ab395ee264a50bceff1d3928464f889d3133b122c74e494fa3b65014944491195464b8c57a485b8c9215fc3c3902910b624446e3898d133a2392488c84f11c625bc827897091ef50148ed88f7091e281a42dc57f0f0e40a48ed94f31d864a1c827926e908f0be416783388cbb158c76d856105b6281a324cea51b510d1ea268b35165909262b98ba881e3092450b834701e2179c324930110e609ec169885b04d6071c7874649868e211c124434781e20d1c2f3837b2496417416991290c910f2623d83c888a30a34a5c82e88493170c32e82490b9617ac3c384511ffe21f4488445188c603c41a385e70aa20dec28585bb08a222961698ab28493197423180f10b9617ac3c687910c721bfc4a7837b20ba16ec124850b1ffe214c30788a4929f15441bd931520b9197607885e70bde1e1c4a78a111dea4a3c32e82711dfd28461bd80f10bce0d1c2a891590a160b4c55993aa929f03c42f787910dfe1e3431c837b08e641742dd85cb0492142c8ac860f19e63444452c8a50c6d2446574923690e3154c2ae8b8c866b07cc16340f181e20dec508837b01e2179c144850910e2086419a80f106f60a242848871108f08642e591590b8636dc2f491210c2e4e049558dcd1221210ea4c8452866b21cc9808dcb1b9a216a144c5bb189e114a078c3470626210c1a3837b066a0a24078860f0c26066c19d4289866a0dec144846310860d1c196894f108e15a412485bb08a236349344847908e31e24a7c28d24a64cb47fa4335929e31e2078c0f10a150a261bd88430bce17bc3c38347129e099432e83351be238ac144433586f617bc3c3894f065a0cd477282490b6a41ba772c8430bce17bc3c3894f065a099432e834705120a34772494f868e405c178900b129d405e1bd8843108e15a417b824f1b1a4eaa423c5c3108e4a246c18eff1b9a214a805c37b051a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4892734c55f267d396630392771ffd39563bf86db0df244322fdc5df0bf5393e13f830526a139360df80648d0f036c0c286869c9309ac0f492cb25c539161468451a65a1142715c1cb1ac137c6146945e9ba7371ca42454784d6151a6dbc1cb1dba1af480787530b4a169c7f14daf84e24a0266dc5d719b60a9a2a3c1c726ae151c9644dad860a4dcc9974b2388ae118475d4a37964628da19ac5bf0b620cd251bc9c504d628da3f7c6ff0daa1b9c3f74da98596178416948e991d242b220dc05d00ea106c8634d9583f245a26c9c60f0821249e4939441152a071c51b40cd8c4203325e4c6110c1e2f2413d4d7f8a72141a6bac053009a2fba503c5cb25411ee63dc929d140d1ee692187b89adb01dca434d6184e232aa6aec5c50aca1d4435d874d1ba60fc4117499d8c46193a2a4c5530b1a26742a44d4b88e6324a63ed34b281a412228cc4d30a311cae69f872b18f9350683980f09a7f104c1ee87929a7741ac84584610842511c8c14d39848236b2432c26b04e2219262dcc5b1a7234ec0fc8d7508b634f269dcd6d08b634ea69ccf0503fe07f479e4d33822244ec691c10b1c19347e6998d3f1a3e35840878d389a3f34fc68f8d2298b7316c22d8e7b28fa3502624cc491b25351673489169a5f39246bf81031d2121ee43d897904da26fa43dc27110f5344672a8d2f022204146a24d0d833e05a2556ce4f155a04140888d4a99eb0964129824499bb15dc9a24ccb934a03b44ee4c8f825a1dda62dcd751e212c0e2f08b02989f015c02e8d8880ab039402a429185224042614cd9701e130568b880f0858716c41614b35888e11241dd4b2d88423d2249fc5c5127d17ee29c85fa964709c4136897e90ab3bf478085891dd5213e427826d10a92bd6272838520b913a610b84e895d311dc8124ae1892a12f2565d38d0052076462d44e58ad213940eb850a870b16ec1c28fb8948717845214ab38abe284a550c4db19f12a362af857719ea4cfa539c5c7132927de4fb849713c9298e2a08f1694c31714a684a4586223052521c61f213507ae6e481eb241929062b98e8a943f44740e58a1e947f532495281c91415289698c825f01f20b02510c5bf051e0a449fb844f1086039a50fd11d039a260a50bc011208a089472249339266213c0e58862942344a4968411f823e2afa507c79b25d5280e87783d6867f183c309833e940303949988452933b109c1e1820e858716ec2df82c292eb3964271494fa7ee210a4a4d36923ca0e040728454928f109c932491190fa244249fcfeb1fda506488e81cd14d901561c08054926707349ae446592fa11944bc491192221244570421f8b8a087a493c4ed12e9248e2b9911c9217506c89f4905842e4ffa44bc55b0b290de60408fb6810b02141bc945c8cab156c2b9865490e74d1c88e475b8eb6251a421d4d321b51f9e813945119251d2681486710529197e035803a89af020c8f8429986ea1d2210fc743256e2b5a035c0eb0fce29bc3f3837501d61f9c035857f0f0e1d8c81493a5210a0f0c13c90b128e608249e9825904ba06fc614911d247614c426b8723092a2d32035c0eb0fce291c075865f032e01ac1af857f0f0e1d44864890a80d703ac32f81970afe1e1c18c821f08a610d42e587510b8a01ac48584d522a21df414c930a843f197c07580d5032e15fc3c3831900d713b496788731216087c482806b105a280232fc5e7108603ac167865e908703ac3f38a4701d60be42bf87870ea2225c48590c906be210a485d11d1b8e4b0453148978afe1e1c44b85cb01aa21cc49184ed259e03ac3f382f90ae6242a44bc0eb0fce291c07582f90fce225c1ba8842912f172c43985e90f0e035444b892290e7179c6e5864910e6346c9804923a23a371c8ad8a2e92171e1c3a890c906be1e3431c8763269a16342c783c3084e0994204860f0679229e2d686148fe312cc6f247e780ca06fca108065037e156c2e587e68fab009c8fd4295a232428416f40ff996603fc14a93be826736bc7a081328d6f077403246b39f4a144c7aa40eb81d600ea108c6b704210d761c7835c8cbb10c48e242db85ee188c7e3905c81d715fc07587d505ee1e343f8865c81d715fc3c3902909da447435980eb114e0b6c2ad91db091a27d2453cb1521fe04f624691da81d7447435987d505ee19742bf87872052188c2ad91db09122c34824813d01d63f12359c923223a15fc3c390290d651f5645384ed259e15fc3c28fbd0f1a18e43c387630ea2172c18c890b05aa087c49384d522a215cc99d8c9726b21634058817d034e105c1a68ce924121f52493c21f0afe1e1c814911d14420b6c4c1490b89da4b3c2bf87851f7a1e1c2e591db0912087c52e84d519b20d7c48294fb276a2802482c57f0f0e1d448a884d50f1a18e43b18a030ae64cec9049359038a42442c6421f8afe1e1c3a89243223a13548a885cb0ae6087a453c57f0f0e1d44276919922a2447492189048e8f1d1c24688a689cf139c24692a29203242c24284891201242e52b848d11fd229e242891c897b125c4a6446b88d612f232ec65d10f3035c0df94208cbb156c32e8a730ba2035c0df87e79f9e135488e4685837e50a232ec0d7037e15842bf87870ea213e41af9029258e4e744a7928881af035c078894501e21972251c7870f2240a433886ff0fdd035e3f3806501e2) (ReplayFast.packedGroup 6 0x644349872f0d1e191402f90ed221e3c0c0b98e5f072e48620b9c3db07fa3244217412382463b7c8528d730c9a3d1c0b9844b1e9d05ce09a801d263e191c3488a22824742943268f47026a0f340a88ec90e4200740b9865b09823d3c8ca8673211e048c2408fdd1e95196e6b9809f00ae01bc7a68f510cf2196c20a83971e9119e66b9801d0c824c7a32dc1730e31193609a864d07b60f941ea8f4a8c9b00e400e8cc70c1b4c7c04f8c0a80d335cc00e8069263e4864a2191251bd916e6057801d0d61151622b801d263e191c39a8527895e11b21f6d08d00720fb4485446fa82e0f741a29116879b007481f42dba84611ba0bacf4902bb0e747a840efa612197c1ac401d81de35cc0ba801d0c1a3d32077c01d1e9a0ed40778eb48193039c064844c81df00747a683ab230902361db8f50803b023407785b91dbe32a41e68d73003a02342dc8edf0a4e06640ae80950c460c6465480ef079a08748c98241047e3cec6b586c70ddd057604680ef0b723b7c65483cd1ae6057400ed077011238e400e81031a05057665485b91dbe03bc0468527079a35cc055862306320b6c7a4841500ba09048c98f03046e08fc0ae43cd98360f3486745278b723b7c0cd808d85b63d2420a805d01de16e476f8ca9026a05640a98e391d9202e42938d73020600bc743808d033e05dc2a280fd0586114a2a2c3191ae602ac0388ca90a8a0c941988f45182e3ce467e92191ad6140480f4545809a1e7c2038f0319da32b411b815d9e7635ac82a8f38811b03bc2dc8edf02b238e42938d7302223d3c05581531d92057416d8f49082a017465484c30c2a05dc2a28f47009a1e7c2038cad011a1bbc11b864528c63ce22a2c0ef0b723b7c0a98ec902b238e42938d7302223d3c0bb84c3094e00bc16d80711e9215143268f4b09021caa326cca90b723b7c077815d0c2a149c6b980ab02b238e40a98ec9017204d416d8f49082a01741ff91d31a723ce46b58c1704aa3d122a2c0ab082a44d2293d06101dd0b6e077906101de16e476f85451c7241dc0ac92fb1ae6149c85d82db033515166b9811111063d3a293c0ef0b723b7c65485271c7204443544527a5f6056483b8407232503be32685451d0e03bc7a385271ae51936077838d1e8d15160928d73225238e40778f47022230e47a741759e9e24bc088854481df37b4386865b04aa3d1420b8d7300ae029403780ef026a300c32682510e3205e40ba8e871d92032c33c8cb281df16e476f82551e8a105c6b9805707da029403786dd01de1ca236ec793094e066a32dc70d1ae637b479d865b0e0e1c346b98f3b1bda1b7432dc3ed0ca21db42c482210cb63d4a36ecf3b1ae60fb401c86451c3a1b746b58ebb1c7244fc7a49129074224ba75dc11102063d3c7438ebb07423d2275dc34306ca13b48d680f88e1b37b43868f509a0703e4743470d87720e947a7870d1e9116e62dc8d731a063a1c0808eb5a14a38e2681cc730b7235cc6818e39021e3a3e7a78657875e3d1c7648e39026e0ed41d18f4d165a02bc25986571a1f41846f64d038b72331e8528d728b73017c0bf85b8802b0f6c00a465787da195c6014cb787463d22293c92f0206149a648c4131e9530e61d68f5095bf3d24441c3a11ea11c868948e868ddf35cc6b593cd1e051ba61cc8d728dbb483c70e46bf8d423d1a358c0570e5a1ca43228067000642b2354c3951e9d1a861cb8f508cef0e947a846699106088432dc25d1e7118361d98f508b733a3c08685448b6b3b242cfcc731d0d15168948e388a4f112c71c44238b8a32420f5c4d5010e103421381ea85ff176c18285771da50b762b9860505ba340c373859f05fd104613581c922a50dde310853f15bd0bfe3d78c96849718142b98fb48463059c1048c3884230bfc36641c18f5205fc3a441a984da4a0203ec1c704ce18143b887730ef21aec81486a90dfe08bc2d282a1040e1f7c142810d00f904fe37b8771248104762ef85f881a716d42b48f43272a0f6c2b4821d01a6096408e82310a0208cc12e852708220f0c7fd83b70dd242fc35093e50d3e19a436e8423007205dc09f411d8b7216d42d685b706ee343a069c5b523d218349ca8569023a093465b83c701a60ec4377411d8c1a16d42d693950ad2140408e824b0a4e104412b8ffb076e1b74351825327ca1a6c12a867f0a6e196c28982d921990476280939507b608740d49065076e011c35093e50d361ac4131825f068a331c08e867f0e42151410841a9a72a44942b485010b6a47a410e8409038219dc0368ffb217e0f0c9f2869b0d3e1afc37490930cfe1b7420a81a904c6196c16c817519d107069ca81c08cef098489386dc838344940e091270d3d05b60b68676838316dc82181c09d5303bc88d4ea58236416a602c6251ca52f6e17e9310878b0f1431f46cd8d9a035488c86cb205243cc37b948d18091b3604382fb194a059c0bf93bc85bf05fc14a41658606021c0b286f7205219c488c91cd05bd0596979830b02fe09940b2947302361b3257bc55f25c6071c368854315ed2f1e5e3849d17b53a7e2e3874c9ba327c424b89de9a1f142c30585c098b7316c48b4a319d52374250bca31142e343a608c01f18213a7605380ab1cdd27f64fe93f2959b03947dc49fd93fa2b349568a1294d70a04143898693fb27f45668a6a9cb3170c72c4e938bbe)) (q (ReplayFast.packedGroup 6 0xe6c6b98f49014e42b4322841a806b3d3c0058f4b00ea01847a3841d02e200d46b98345003a0e7c6d98f4880cf023422b82331d1d018628f800b1e96023471c801d00ae00bc05390ad00c21902031c02f19c243ac30c404d8e1619ba020c13502e6308a01ac057014e41a42254015811a38e40a08034801701346f680411dbe023471c8141006a00547a3803d0016007406583db076a18346b9404d809a0fec7a680411dbe12cc20b80631e9202bc1ed800b085e0e8c2dc8d7280c701341fd8f4d082a010476f80af07b6023471c801d00c605c42598191085e04d409b87291d9234ec90d8e86809b010476f804d1e9a02bc00e81710966018c0c88135239d018e00a8f47001600743478645282e35cc65b801d002a3d1c3478645282e35cc86180411dbe002c046908d0466195a026c0411dbe032c0054041801601046f6804d07f603da026c00b1e9a2b7c00e80151e8e01346b994170c8a02ac02b80631d0e31cc764807102ee105486340638442007400a8f47009a35cca0b864120d6460a026cd0f0083023400580151c720104764813b006a0ed46b98f47007a007430683db02550106037800b011a38e400e8c731d0e02dc0bd804102ba3d245968461197a027c6b983b91ea101060058c731d0e05ec0468e39016e016403780151e8e00f400e8f4d006a029409a8041082e3d241d183a120d201a2020c4152306118433d8717180d0056005808d1c72007400a8ded072a3d2406f8f4d006a029409d8ec9075e35cc474864118e634ec74340158016023471c801d07fa01340458135002a35cc01783a71e9a02ac8568643208e0c5200ac3af0017002c04a8d0e8017002c76480951bda3d3c1e18d73002a05d40548f4d1e760fec0318e5f1e92010409a846c8083115c00e840301ae3d1c16d930c801702e47a680951bda3d3c02080a302a63b7c04b800b1e8e0ff41e9400b815e12bc00e817103221a3c335868d011a38e46de800b001e019a051c0951bda0f0c05c8f4d02ea02349588c1a808302546f683c301723d340ba80411e9e12bc20b808d1c72007409a8c1b07b60ff47a3803d014610bc39690c321461c1c399930d26360d8c1b484711e923a1c1a080eb0a524a5c93194c0814702e47a68135015e028c76f41759ae602ac00a4097896200741a083531e92115c04b40b9812a41946f640958172025476f40b9811a02e47ee8454817300d409a80a3833231bc0cd4095878602540468e391e9e00740508171028212c401a81911fba1a3c7a390c3261a028a04acd73013e0052031c3fb07a100567a78f4b011a38e46b9802f003a018c7a684af082e42b4320864b21161cbc21783db002a3d1c98683d11e9100567a780631e9a12bc6b98417003a023471c802f215a192c3978015085d018e6b980630866023471c802f003a32a41ed83fb07f237b4306813502823b7c0ce8331064a3cec7a286690c363d4a031c08d00c60fdc22a40639e9e023471c8d73005e007404a80630c82422c06f80b91e8d037e1d48f50812b35cc06f83a92432510c1c98e5f1e9237b404a85451d91037e7a7808d1c7200bc00e8f47215a190484580b9a61a05d201ac08d1c7202e40468e39006a007406f8d730cb24c7a06fc32b07323d342cf8f4f011a38e401a801d1e92037c33786f308ae149a2cfc59f1ae63d34052808d1c7200d403b801d0cb223a22cfc3af06573d340468e39006a00747a38c030ca219ac18ac0df0443023471c80b9816e02e42da412b811a38e4764813b1ae6027c00e8f47181a0cac7a68f4f01ef130421940cb81960ed46b940cb811a38e405380cb0c8e1a4407b81350282473c6f640f788660074253946e8197029c0468e39005e007485640a3873e3d2204ac4a7011a38e401a859f1dbe1304051809502fa05ec7a28e8704b609540658f391e760884326807b026a04ac18a80f68c9b3d3c326865081473d3c037865b01463cec12b82551ea6186c7a2465b88420174863864da1864c347ee8f468b3f01bc210805d011a38e400e8171014205045fd4545811a38e4037842100ba129c00e8177027611b47a784c11dbe02845fd446d811a38e405c801d1fba3d1c9869337197d08ce230859e8247505c8a38d3e811b1c840468ec902463d3c1e684a7003a1164a369194811b4be40918f4f08b208cc7a4808d1e8e0f34253801d1dbe13241cf8d730896191c39a846c889700cc670423382463d3c1e684a7003a44a474393e31a761cc2046c2331e9a0eac6b9808d080637b43508f49003a4c7c323873502463d3c1e684a7003a115c23642338d423d24046801d071a35cc119872d0c8a4c7c6f683751b1908ce0918f4f046615146f64233811a100c7a68d8d079a129c0558172824711cc1e6408d879a129c00e8135024637b4024815902ae3b7c764816b04663d1c0468f4d015e06443478645282e01b46b9408d84663d1c0918ded02b23b7c0ab8ec902d60f3409a84a7003a02346b98033014e4eec0c84233824637b40ac8edf02ae3b240b58135079a112c1c982330a3f0eac6b94233894e007405381910d1e1a443228233221e3c0a119c8e10a3e08cc79d8f39165a4d22225c1231bda056476f81571d9205ac0388135079a129c00e8f4d015e112c7a4805d082a2fea225c6e9024637b40ac8edf02ae3b240b583cd094e007409a8f4d015e) (ReplayFast.packedGroup 6 0x9c4543818b15b20f9c5ab83ad05fe2d4a141c9b5075e0a0c5a843af86a2240c5ab435183161054543428383160a0c5ab83f71a9e0eba14fc55b03960a7a141c18b15b21364543418b950e062c5ab828301aa240ca1e8b51136a4e049ee428383162d5c1a88283166615740c58b57150e240c5a889b5039609c429a82a10ee21b449ee85950eaa0fa427c428383162d5c141890316a10a0e0c58b5705060d465748b2885072a1c2ad818b16ae11dc4da81cb04e2339c6e28ed50ee2322c5a9858f129214f42b7927883172a1c3fd87fd0bce0fe459483fb07fa106c1ed8375167a173c2f5915f0f0e1e343c885a705060a143a890290ec618e437f82a1037e10ec5a892430ab6073c8d38a2b242240145758345125a12245aa889f1b964d341a88b43031615d40be8ce888772294839441b87f62a1c599855d270248421feca8707fa484459e85cf0bd61e1c81482a1037e4e0459e85cf0bd61e4437f91711916112c5a843fd8ab6157c2ae83fd16a10fee20d80d5167a173c2f587910dfe10ec59983fb16a2156c22543fb9b962cf42e785eb0f0e1aec89083fb1369112e5439243258e4984515443b967a173c2f59121150e171ca5d8b4688372a1c21d892c87f32a1c20d892d07f210ee06d889e87f30fe41bd8a87167a173c2f587870f1a40a431c82a1037e22e46a0806516a630a45aa84fb1b9609da20dc9b5113e2a1c59e8dcb0bda1e1c89087510d760fec5a88fe30396485a1fdc37b05122d1c6a081bf07f510561f389b4880739442fb8e5a87fb2ccc3408a2a87f7170ca5d8b330ace0dfc9ca8a2b04d6157c4a38ccc87f32d4454385cb136a156ca1a8ffe879b072c138820728ee1a9a1d7c3cd075d0f9e2f383f916a62b6427083e71a810fe65ab8e6b15b10fde1d789b4879b0eb41e1cb5115b22ca4669927d150d0eb656c8b2909c214e45aa932f1b5a1ea45159029075a141a1d7cb53150e31d48a443ad837e496454343a78aee4b721ccd11d07320e9c8648a88874f45cc88e8c49073243241848a7a873344743a887710ae6163a1c5c6d10eaa2f941a0c34111a50da69ee89ee86c7072c4f74349869211dc4638473092e23621a4c4732032118c24b88c50b9617a43c68639049650ba1a0c49711810cfe46988a1116e122c819432b84e250fa08ec539023903a63038c850dfe109c191817f27b102e62f3855b223a02e426a80e923b20bdc0df95010ad6019205cc88510ee447426a85550cbe03a42bf87870f0a1d8c7de8573017103a644285cb01d2218a192cfdb1936453a18ac2f329b50b761bd924b08e60b6e02780c884672544486892927422552118c5b10b7e110c51242218b82498c9e842138ab2476a0f5c28d1ddd070e24785650e8506760fd946682ef4fc44c38971039a269a052c933014905d64fe8f2082e715cc2b581ea82bb41f49a18452826f500c1bf82888257083416e8cea824b046c17e905a8247154c2b9916e81ef0124062815701cd03a688e926710a102e6a7080b90a960bf443a82091be1037e17d808704625222065cd9103fa3dd205fd3b31b2102e61818cd4815f171c10940ab860615cc2ea8ed2814715c41389328812b307c6ab408d860a3b4a034c27b03ba023404a80a30156490c034826d04d6262a055c08d012a156c05180ab03ba09ec1698f0f04e24b1c50240aba58e25ba051c927014609b4046809504e225e451f80ab08d224ca055c08d0bde44840558de5012a156c914939b18021ee42448a6f233102ae49380a304e209b404a808d094e25e42328dbf0f0e1e142e784a704da09c4055929f143d02ae4b7835f09de300470c93b5043225ca051c0a3012a023404b92431b85028e04a808d04f6028c04680950ab6173c97b8ccf083217ac3c3922904f60b4c4998f730a820ee41d683a10a1e36047b58f6d189e00c4277834307161c3c38b864b28a6072c0e481c30fae18ac074843b1d2a1df463980bf1d99028e169893308d23dc204bc98f0392282204ac27b146e025404b85410a1e07741698f0f014a028c6c0810b022202aa051c3b1076e0e9405140ab9c9644a474a40a590de22040e3885c81473c3c7b58f6f1eda00fc810851b068637cc3878bff27f9025e51b827b012d025651b827b012a150404bc2d31ee5025651b809504f6143c1698f731ee20eb41d083b31ed63db47b7803f0686146c5fe870e812b28dc0ee827b00d1023613d81dd147a27f4034c2d31e1d019e6e2887280c31dc4734403d9efe369c0ff8f36806b184c3078d1d067d00762bb9108802b3ea470383e51f59002e00a86bf011a38e401a8d73005e00540058f4b003a11bc0ae8f4c806b19dc00ac061006a005476f8473033500d600a8edf006a002c7a5808d1c72007409a803d1ae600bc030822118e63b241e684c11e9a05dc24080ab2725018601a808d195203f4020c2c3089d00f609280359e923a1c230800b1e963d2474393cb011a38e405b801d0e26148c8c14015806a3d3425980af00163d2c20e808d1c7200547a3803d068a0f7462a4015802a1a847a44015806a00546f68f4d096602bc0b8800b1e9600741a480611e8e30e47a78457270a1c4c86186910e5a010425d406180163d2c1a480351e9a12cc057841d003a0f74091842f1ae61cb403390c3270900d60b8800b1e96023471c801d00c23d1c01e8035076a))) (q (q (ReplayFast.packedGroup 6 0xce424b88f916210ce681286210bda180429f867b0cf20ec42bb835f0bfa1724269855b09c61d3c3a88fbd0e6e1dc43ad91e310be43142c782fd03ce1174132888b25ea0ce417881f08d27138c8f787568d1b2a64734467b93422bfc67d81cb14320bdc42d46798c4246ea33bc27f03d2392400588f505ee31f48a48a688bdb24ec2f686968c934c2c2f6c6210c0217f42d888f90899173e812938888d318842fe80d522ed0f8e59f830316d90d862e28a7285c7396488e4285838e293a05cc2850172154c8ed42858c920b8c14284630b1a02e41b0846909de23f48ed4361837e13bc529911d0abe3962171c0b927610a165e0846911b902e633c82e3050a121c2318605017211a45c684d5140e115406a8a9d1ac6273205cc8bb116613542e78cd906be115406a80b91ac613ea171c2e30cee29bc142848708c60d842c68c71037e0354a1d867b15390d861428487093a2e22142c2e30cee29bc34685cb0d2633642f587870ea2454401f835f0b86118c3c281ed09aa1d8c1b0846915562e1440b924305090d863a89151007e0d7c26a87630bda45cc3da88b5050b4ed414283e306c11a4e5d98469119d1a363468baf08d2232a346c5cb0bd61e1c81484630b1a06fc63880d505422aac33dc46922e519e633b8a6f05c519de33c82e308c6170c33b84690b9e17ac3c387850ea219ec4268cd903da45441af827d037e035c22685b70b62115421883e724a2083a33dc4690912233c24485cf0bd61e1c3b18469186e1ed423746778cee19ec2448817103211ba33dc679121a50d4476467988c619e433d894d12a2121c30c88888cf7123c2448b850c322eba33cc67908c611a42e7868d091219ec30c8829105611ba33dc0d70cf64a2a346c49d109119ee0df8c7101aa0b3490285ea8cf319dc23488cf0912213233bc95509122eca339d405223912a688c828285c712a433982e308c619dc1ac858d03ae076442146778bce4c2ca1a886085c731e425492fd0cee086414186710cf22eb45dd847d05c64c2a33cc469207d19de2548673a57e37642448827104a11ba337ca0f1a4919b613888ae85b319a433682d903fa044469142d99a520b646a8845b1a6d19b6697890905b2354a334c66922723612334ce0f1211158e32d8d330ac60414774465b9a5628540ff81fd1c510f866dc810b07c1158e6999138882709ac1388a3a82d720fc42a40bda64e25f204ac0951ccd01660b5807100b23ae46a48eb7082633f202cc16b00e2016408380bd1b3e36741a290d2890335947718e7487f7240c2408b10843f11dc4818b110ac6156c1fd8af30cb60d7c22a80d50e72087a32dc3db0e723fba32cc65915e6156c38d8b1319461d3c3a887590ee22c54a898dc48cb343e463a920b1629195e391828287f7197c58b83fb06ea11dc326c56b010e4da42074563a6161714448891f01b6158c15086d50ab61d1c3034563a616072c4d2448187f64c2c448806b162e18844d2871b03962c4c240891f01b63b52240c06b162e188458a91510e9e1d5c3ac86d50e460a0c8748af30ae2119458343fba61613b44488a1d14f20fec0358b170c42269438d8b1323661d5c36a92c905420a0c06d8219123d0fee9858a1d0ac613b453c83fb258e2c5a1fdd30b15ce13b453c8a1d04da19345798481123e0fec549448195ce09b457985630b8a2c1c39c8fcb206631ac919820905060bf42df84808c9b2b9c50e826d08ee4c2c2b184ed14f2324c9b480d51daa0a840a08b130da240a448f871b0a861bdc072861104520c2c18e820917b60a0a323c0d50d01190e8a8911c8c5711e430f853f0bf236a4300461986fe219c16d944e8c1b226c24e889c8bdb502c27d45b98ba2484a2dac27112c9028e2a980a28193032422a459f8b3e45ca2d2d00f2242430414d459f839613ea2c6d44f01e111be2a9857f0b9615cc7eb91db0f1a52ac66a848f0c7211bc2c6457584e23f5a2a2c7510396348229cc49d1345100e6cf8eb90206100a28fc61f0e36147c4e789d51206274c269857713ae11ec336918c8a3f121c47589db13da121c2b9853909b6318c28f89ea8a73175424384750c3e13dc8c684cb1382109c0bf9107136643dc9a2920d12f60f8c2b48dc913d114a62e2847503d9149e3a687a90dee1d0c36d830525060c7c13a846c8a47158c6e2451f8bbe14e4803451b8b5e500a27dc857093a216227cd1a919e913be1bd8af486f30bec1bc44d989c235fa268c5cb163d07b62aa81ec87d7154c1f544c980be29c2260c2af265912ee2af8c4689670c44653825129610c862aa832089631c8c9db81bf09a23502240c2f505cd11c617c8c9888df02c420b8ea8815709c4055446d84fe487c6409003084a05c46cd40e984e203a2232c4db1ff9059e56681668897176c2bb844a828f106c5638923141a264c135911d0ab2163c3b887512816051a030c76300c1112e18292e88837447450693a913251056184812a86db0db475743fd9d823f7c1ee8d00828f240c56041458ab6368a0a0c3fb0ac60734136822f0b8e05141508141028e4dba0a2c6d52052181c37b814523010fee0e685630b8e1af43608543201e1bec15091810286181a1fcc55f154d0f9e1ba843108e619746c9907709910f0e432884e86e30dc456543af84a24a4a1d6c26b038e414c2d242ff936a062c1e189b51652) (ReplayFast.packedGroup 6 0x1fc4c79025134209fc81389e31fb247d44bc407f8022263c81289a111da13ec06d90490d961b443aa85c70daa01fc4ee827f2062240c4f089df0bb614a44f1407f891a240c8ef89de8023004401ec6212221004603f9025067200f40478903002206fc04b81e9011246b407d91a90ef603fc0978d1f0af20ccc32c412f9206409433c40ff80fe409401e808f120600440df809703d202248d680fb23521dec6938e411c1a042c33c409794ea22342878aef15fe158476b4089837e017c33c91a1011229d42878ed515fd02260f491af155e25445e080db18f901fe4818011007a1dec81289531562230c5808bbf01b609fc22a835f053d0046812801116022ac44818bbf20ae2f12008c01101aa240c047902500fe02245778aff0ac202560e58ed68113004485281e900fe0ce4812803d002230440fb89030cf203f404b80950666022407f4097a2ba025c6bb81091a7902260448339204a00f40088c1103ee07a433f807f01aa240c9cb85f11b763e4c07393f7086a1edc63e8bc080ff0ce4812803d002230440fb8089011e240c33c80fd14ea2a7455781e90ac201fc04b812f1a2644742b88c6907ca0c92097d0a50021025e02f81ff012e245c19984c8812f042c0898e6706663a1203fd1af223e3c22008d025067200f4044808f120619e407e812f06520ccc1978139040229d454e8aaf03d2004403f809702c20eb4102c1031cfd01fe19c902509f20a9c28c85ec802324340088079141213e41e38e4307620edc1d2807e8403409419c803d0112023c48180fd0cf204bc1948139065e08044a88aff1712036c0f4904f00221b4403c875f149e13e461d83ee84030814100891a840b134c06d8eac8273254c5588b0117162efc06d81cb0022382c7178079054a294427c8e28825f409401e89030cf203f4097895315622efc06d81cb0af904be01e821b121a02248128a7503d2240c047867901fa347c02f816109f204e417b8aaf153a1884119820504ca0914097833c8467134c3538751244e464210dd025007a0224481867901fa086c28780db0402254210dc57d050a072c27c8aff03d2388472081091c19023e310808f0a7e146c2fc408f811e00f43bd8c92811f00f40478c930393010c3f3416194ea2ac450491b1155d023e812808f26864342047c3390112023c17b856b049e0ccc81286790c421b7c7e2408fa04a0ce401e8161065a0ccc84b80fd1926409c33c808f0b7e32ec11c821b030a355414281c9155d086e8cc823282c3409407e90250672023c01e808902c2245c33c83cf054e3514a3d902706520cbc97c85bf05d2086a1e7c023182203ec2b1416184b207dc8d4825309f2007c011867901f601b4a3d808f94a205845044089807a1884812808f0cf609640fb91a904a6007c04583cf0111023e29f85f90b5e500c047924d0a0d19ee01e867b0ef6324c926467b807a19ec64980490fcd0a9e68f8333054d19ee81280fd0672418401e90251b1a19ec19989170ac619e233dcd8d1a3e19e68b9888d0cf6230a32dc10b1cee07f473d43c78cb609640fb84f9078e007c045467784b206d412f8fba8cb30444484457d9c3e38cc0848e0a8af335dc08280fd1a79143e53a80db12350fbe310906f26962f021d6c10b0222382a153c563122d02be0cb9096807b00f431080af22222ac2057c03d015e0eb429f853d177e072c1538b8b02e62f121d6c0af007a18842fc85ad0bbe394c5c58903177e072c153cbc5215213dc2158bb8815f00f43109025054e017c1d685f90bbe2c04528826b15ee157c97180af0da218e41f7859109c715cc5e243ef884e0fbc1e0837517150eb601e90250a7e14f45df8b0114a209fc8fa8bc4854f00f481283ad0a7a0a9a1d6c03d0c4240942fc85df054f2c04528827f07590a160e5828484734c2c57e8bbb20ae2eda0dec25f1cd900f62719025054e00f429f80ff82c2392467d8afe807b0a9c2718621204a17e42d98659007a41840de8a191c6e0bf41848a27277e03fc0a98157139106f603b81c704d6157c11785770d821de4734403d8af200f20b0ca190402293a01ed0250672138c15386210cb217e40b0907d047206f41998d8704c2096401e947b0af90586812833909c619642878161066603f4556826104b246a401e8a170af9058633b81608cb322347248868837b15e431085f90b5e16cc2d882a7047219641298251037a253a32ccd8704be033211cc23903b915e6852862122f10a9e31082a70af217e42d890a5089d15e615390a50a330ec422a407f9c7e004471e807f1c750a9e33c853f09c6188481282a715fe072c27b8659092a2bea153c4e30cf214fc10082a709b62f02153c4e30aee188471b820106122cfc8748b8909ee1a4a100c1e904fe176c26981cb1fc61d3c3ab86d70e6e1ab436a82a70556145c28c82010406488c0bc857904e6040c6f04693915a2eda33cc4e30a1e409433c856901fa160c2bb8ebf1b4e3ec4085888d0cf7450c46046798c4217e42d68fd48afb15f4529416385f240940cb901302c60edc33bccb31a3d19267af8f7d03f207f479a91271b4917b67ae8e8d020a042c72190a51af1138e27b930a86730ce43244469893a264219cc5ed08d219e41af83390d260ce433c85ed08d21884300853f0cee277c24b88f913e10ce62f686790c421804812853f0cf6)) (q (ReplayFast.packedGroup 6 0x4c40668d1f0cd20ca4688858305b20a0c23384030b121922066c07b22e6031e306838b0e4502be0969000814301fc04786210bf211142d6844f18221dec3b385032455023e03f89030ef6115203fc07b207e023c22a808f00fe240c057902520fa00b405094a3039601ec1ac40af80f6066a050c07b2615023e03d8005067224440168011204a0e34047832d06660c9c129890306fa022c050802f015e03540738c0f018e03142a882e9019a528c98585c703963fa491c40cd922245cc67b860c815f0e348128339000a023c1298333005a0df4045801100f60284153903e814332cc83e89c3092e3762047c38d067218842e7808f014217c48889025002200bc03d93d10892066c68f903e8143188481285f9088a177c0fb8c11089d025e15c85df0a4a17e2047c5cf071a00b40088d87072e316a044c45500ff010c064407b8c42132c481807b032e0ce41999025002203f4818802d214a30443bd81f718b6361c1ce8c6e80f7188422a88f928f10016002930b086231ba002c6210cba001202cc6c30cea116c351402f8d86116433a4005805a0044310902512061c6c6498375204e035421a85b72916077401790a500b2001403f807b043d01fe2e385dd04fe488c36886cb0eaa1b5c332807f011245445f1846711bd022646d846717bd01fe13f85dd03d216ac26d82ab01da237202cc1c703964fc45348c7d14cd00167938339204a41f473f8135005a0c646b78033031e3b64194833302b2054479289171e2a37a47638259000a3c32017c3391206409c2db948b03ba00448128c9320fa0354310871b005a072460881f7005e01649f8807b122e0c9c12b938e80f7119c4498ed511290166812907d182207dc02c801108ce40fa02cc33903ba00b40088917066640fc01bc0ed09923522017c90303ba188438d802d002240946f2821f24461b4c31d803722ba03b40178116806f2354724886c805f00b4008833922ba03b473281150666196a016c01108d24094008862109f61c6c017890306c200b401b827f00b2036c82486d10d961d5403d89f913d627fc21b8d3480f7004448186210e3601ec4f489fb1c020aa203dc0111206188438d8361204a00bc13f84d3055207b44f64059893a23ba01bd0250a720042016c01109f600b42338621204a240c38d8361005e00dc2278c9308aa10d41af844502c6252c4f889a5261627cc26984f104fe419a01bd0a501aa00dc812801101fa13ec01686210e36119c33a8fd50aa201644cb89a913e609fc057851f2029016631090250672004417c80e501aa13ec016871b1206119c02c807b0652065c0a889f12616210c13f802725be0fdc88c86cb0dae0c243bf407b80b2188401b9025002203f433a8fd509f600b438d802f1206119c0de84f7261601ec21b89e680f727c42a8827f09a6039406a807b18c2222a03dc27f09a610d493587c90d9606fc95c91192a1a0a0a02cc01109f600b42339025011100de00884fb005a119c81284f7199500b6481802c805f17642ee89a8805b00bc0168011139e124c27b89d0805b40949c4809700fe00dc17c8135067213ec00883191ce200b417e83271d3202b402c808f1cfe01ec8308d49014208dc748834d0d8a432c3a486d8811f0c6419c807f064e3a6410e8135224e35240508243011d01ee6ea8e99037e0b14740824480b301fc0ee8e7f0022016424b8de480b301fc62e802f0ada5372016c03705f200b483090a502d100b603f8037019a00b403d82571d7a00bc219903103ba39fc27d8d1f014201644c0407b83ba39fc8098eb90856379202cc25121723a440ab82231ba900b602c807f006e0334016821d1ce204d46a480a7014208fc6ea807b0ca2191470e40a180fe3174238402d805601b46a48031005a39fc11d8dd4812f01fc01b82f9204a261c4d380972712317409780cd0142073c73f823d193104be03f90252712098c4d585731d79028603f8037204a004417c93891ce2317404b821d026a0c640668eab02de326411f8dd5014201ec3298691092e064a04bc1dd02ee03f473f408989ee269203fc01109f603b4812853880b30e348528454806f0ce41b0802f09f600443109025063205fc194833301fa065c03f8059043a04d462e8eab1d3200dc73f91271a920224047c7991ba90226121917e806f317409a84fb006e3754830815902a645fc11b8d491cc636c4697407f81fa05fc09a84fb03ba01fc73f8e99006e37540ac8ced08a901fe1b0805981da332c660899e805f0be419c84fb00221884812831901fa0ddc03f8e53193201641948333032e537c01780ed130e269c4d5899b1a3625c2017c1dd026a13ec73f8e991bca00dc6ea906102b2054c20283ff1a9202247318eb91cc200bc9e7842880b318841bb807f1ca60d840ee82f91932409400880fd09f6023c044809701fe04bc2ee80ed1cfe3a4402c896f12fe260c0f890490da21b2c3aa81ec80b3069c73884fb04463754852840501ee101c1ff8d491cc63ac474e803100b104be0ee89ab133625c40bb820d1e1903fe12d82510199025e31080af21f1023e06a935320c205a2044c1dd1c2e38cc076817680ff440c36140118022263c81289a104fe188438d890313c2277c2ed807f139a278c26985c70ae20224226835f1912276a044c4350cfa276c3b2846480ff004448189df0c42) (q (ReplayFast.packedGroup 6 0x38658789ef1c92297a049cc2b0ead01d69d38bc680e7035406f4071a85a4db2037c1c1220d018e1a48c92809b120408481131a99000e070800300ea01cc8ea857e80270e1465c4003802604b403a807300061ae43ac8c651011000e09680130f8e000c3ed806f00e6157c135822a8027000c00987d700260134001807100de1ecc0c180db02921a2437e914b0f85004e026806f00e609b425d85430df60c8c0c187b100c6004c8b94063838e45ca009c5c704da01bc03984bb0a861bec19186bd201e0a840a180928007004c08f81150c3e0134038807500e605343b586e701c2000c0318489025d018e096807100ea01cc401882b05c246ac3fc848f20362032001c04d022a187c0a6876901c21c9c3b586e70d161d840318139025a01c4039814f10060b8400187f9101a054e179864e829f01340a687690e8203843ac807100ea1224241859b0aa61e5a0a6c07500e63194070c831093a207a026c0630f7a12743dd40138026018c24a87bc802712340098c310d1612543f585c70c0e154c4184013825a1254401400f8b8a33ba001c5530026003c001807100ea01bc039848f07ea321c8d5814f029a060c1b3804d01c104be2a9873e822b04bc031c063022a20d2098c47310850456031849d1045024e03780730229018e0968063012504562af8fc88133178472240938126086404c809300e201cc08a82e1060619c437b831d25e604c413387dd031a1eca098c7cf203a1ec208ac09305061f6403780730c1a1f8c3e2818d04ce071c11387de8133024c3ed87f700e201cc3f291f9038e1f1a049c115012601bc03a80731bde026412d8dfc813301d4049806f022a026408a809300de01d4039825d1bdd024e0498115026207bc97041318126097412d81ef022a01c403781308127045404981d12865024e08a807500de01cc0498def19620b946fe806f00ea01cc6f7825d0133186c70240938c06024c04c4115810e047c049c093022a471a04cc07100ea01cc402883918ca1dac3b086e70f5a0b8499782830fe617841468a02812712544064063826a024c007809900e201d403984a70c3e055417d81612442064c11b81771d96055c0a98e471dce11d47b484cf021e018c0c88d7d0d1e0eac3358dbd1ecd064e30f81611ca6064c1ea8fa2832705dc03a806f04ba381412d861b1bf905de0b0861f1ca60f520b0c07500de20740bb8161185905de40e808720f605dc12d818f87aa011a0bbc81d03ca01cc8558c5082ab187c03a806f00e6055440e90f1184a330c83d9065099905568fb8155120615b20aac4790c3e132c910861f00e201bc039917f02aa377412d825d0263377c30d8de2825b04b4098816388ea00120b0c1a3206d04e683f881c826304c4097c7c100e201d441a848902721d040978482827320f403a80730ed23192098c83d0fda04c417e807500e604e441d8c370ed61b9c8e587ff06221fd42eb91ec827304e4038807500e64e540168835102a121c39f41398fc220f43e987ed0ab201bc03981c702721ae4116413980ea01cc8da41318fda04b403981310ffe180c09c8d670fa620ec0e58a41107904e609887ff025a52c4132806f00e61f843e981c7060209f41288fba8263472c372876100e601d4632883c825f10dc411412d823e045c24a8834823f206c24e8826822f11dc002411580ea01bc03983f30e4a3192081c4ed0bce01a207fd243043a106c2bf878d0c7244741258fd281db077471a40e79c963a540818d80819b45cc88c860c818f12a498540a1991a51ca04bcfe7048d023e2b592ba80ff047c545407b98f6093a02cc2a127dd014e01492d5280d00f694281e0806f241410c402f80a601141dd402d9a5a2eac9ca8268802306b4946400580f640fc310802f006e11342d885f90022110422a80e506720164036833300fe00b481280fd000a01ec2db803d1206023c62d839d122e0f4c98592fb086a119c1f083fb173a1edc5cd408f812e2b4202cc07f005e00dc226845501ca436c31081bd01fe43ea01bc02f204a004407e8621011e0ec401b84fd072e01647ea4037a04a023c19c80370c42079c1d885f106be01fc017801101fa01ec016911106fa0e5c1b5867703ee01640db8fd504421544224930b0142072c1ac40a19c62031c1ac85450a9e1a9c141820308ce081201bc62122220ce404783b10be20d7c03f802f204a004417c80fd00f600140168621072e016462d8fd504ca0ccc193855109fa204c06a80e508920dac42181b9262202842c18399039600dc306838b223100de624923508ce00dc2648d991aee246458c40a1a94645cc306854f067d023e1c6808f00f60014219408f8c4217e42ef90d680ff00bc17c862100fe023c22685030a02229c2fc408f80fe00bc31085b10b6e17e427f8fd480ff06fc03f807b0c42444422a80d50d2e4c2c76a835880ff0ce43ea81dd235a00bc812801105f203f4310805303c206bc0d881b300fe17c41d8839700b24a6412090f5294101fe3109111005e06fc812801105f203f403d802d0bf211142d685c9089e41c406a835f0d2e2c8c9858359053e145413f8386805f188403f802f008a240c3bd80c9089e0ec4222402f80fe06fc19c807b005a00443109025011e0d7c02980a10a021dec8d681dd03c203ec17b81af035a44441cb83a9005e32642a8823d015e) (ReplayFast.packedGroup 6 0x4e421c3c3e71a950e0e2aa831486ef4cbc2b9824086e31b541704365854600ea1a9c173148d0d362b98be686970c0c3d141b78ab609c4a3b93dd0dee1dc481785948203452c58e86f68177171430386d50e9a1ea436c85d309a6463c90f9049060a31b43d1928301761604080845f036d0cfe2bb932a846715dc2e987a5163a3f7c3b8817d0382163a037c5770ba601ba056c4d30aee181467287a111462adc3d487ab0f5a02b411984b90ea21d74352914f218a1cbc1f4941c83cf029c08681e6867309b4972432f957a1fbc3d7406f860601bc55e432d89aa0ff2192c5a30ae6072c745834b158a05f40d5431d860a3952180cf631e450ba62b98236852b4fd40bf830305290b962e3919b00050b862ae8bf4846f1d943d5925f013505863c390292242170c11b94bb02c10b669f78723120d05d60ee8174858b159c60a837f0cdd0aae6f282a98cae4c2a153cfc512890a962e180db0cc6232a133c375081508f62ae8e58846f49643918ad2842328c400786b31f4d07a65708dd8835f40a4391951482f705ec0d741bda6161c8c17f400f801e2efc0de81e9178e03c40df8ab10b8e2e2c2d28bc50aae4e6c5d841e9801e240c5df41bd9562278411b8b6f037a1b543c890290dee07a45a0800f177e08bc9ca89531826230a0f4c00f177e08bca1883851e160dfc340823716de4e544a982f3203607a497383710e22230c062818318820ba20f4c4630be617bc5e341bd845e003c5df868101aa50c41c28f0b046e41241509119160206fc5a08d97203617cc21d400f84ce27840078bb9156208f49ee400f801e08dc5b78ab1045e290c2ad8e2b04e22d04179809905fa2f142b988a2801f2c0411b8b6f156208bc0078bb9037a2e2c2b5865f178e187c6228b410422254c90a88c2837b08dc5b78305156217142ae81bd0f521eac3d790290e9a1b6c37f92592092123c636831d07960c7a0dec55d046e2dbc55885c5037a181c2438bb0837b487c212830504fe1bfc36a863d063a0c7c92c9003015a05c40de400f846e2dbc5808305156217141528b8b0916003c530856118d61e8c31e87a9015a07a2152c23716de2ac4152932f17890a9611b8b6f045e1ea43d790290dfe5274857895284831eb431c9370845f0904558413f9b8e04fc117424184822efc528823716de138c6e9424194a2240c120428f8bc20a1629f900684830a145e34237846e2ee424a8bb0846f058c11b423d890a2ec211bcab1046e2efc11e8bc7046e2efc2bf87870ea2090211bcbc7156208dc528828f17722ec410f80f1037e2e2c2ae84871cb10a7e9c18128851f099c5df8bc7051e172c2bf878d0c720a7c5c5837f28624e541c28953089a1234231942f17890a7ea5b8bc4851f2944142c2371561099e5e38ab10afe1e1c3a889e1039609068a88bc4847b072c4f04237843a08f42bf82370f0e40a409681bf0e4608645a0423f84fe174467881bf01e251fc8b8423d92a6171c2bf82370f0e2ee4a888bc4846f15fc3c39029046e08e638e82a0846f071c4f0412199b213541f540b18162105c09042338ba615dc26987550ebe337c6ca8516845f0734291422d85fa0a52113c227238108860eb84e8843f034c6b341db8b7e09f484f8452800f0884270857f0f0e40a490e8d41278a4e9c2a88007045a087c2df828f18a6076a10fd3a70c26182c1bd853b243a250c2218ba701ca087a116cd41037e1c8c4228e58800f178c00390dd044f0a3418882f108a1088627093c51a824e9c305821f1a2a11cc985421fa07a14ec27085e303b644c493c82631a320cd210dc9910aea4472106c1dd01ad081610e8c270abe06fc72c857f0f0e40a415080d5040212cc17c8ba6840323ac9d4939083df06fc2d287730d7a157c72c821d03de09ac2ca822f084e01dc62c8fd70c6507be0df85a50ee6139c10c8c431372092c1a840038006149a0f6c00308dd07a6001846c8037000c00d41e780062fea0f2c003094907260018c948383000c9eb41bd8006366a0dbc003230d06be0018cbc8347000c313419b800625b2090c0030cc100ce129878a800f14ec00384e10335001e29d8007006648741e88f9502423e6429584e103460e541d185051f16183c1ee85fb13b2370490c41a386f614ec019921d07a23e54090852b071e178c99183c1008a498c13182be824314ac29d921d09c213b41cf83931b1e4c8c9ed8f8b27f637ec3828257243100ce29d84e10bc607d429740078242001c2b784e10a76487405c837b27b6530c8ac842722dd001e29d81210ade138490e838f0a56068c0058f99017213b41518f9d072a0e8c2828f8b1b1e15441e980331f2a0d141ee85ef06ca1e34384870b0c72418c32580070b1d04862708d410a76487427685e31f4214bc2969127071e068c6c78f99083202e47ce83951f1609641e980331eca04847ca41a3873602e47ce419b83ea14ca0c9d3c91ab1050e2ae85c7091610ac7ef40938396134c9ee8ead19be050c04941918ad2034c7124185832206140c18b72832322ac0c488c882ef2f4468b8b7a82c3496439d41578bd61e1c81482a11c4e05562f5878720521c8c4958b4d2a162cc20a7d40513d9053690489ee82932f4c8188bca82734d049998a32825f05fc21393d8825b03c41c1854d1a8101c62af818900e1047e1a9835b0a6d04565e0849317c1))))) (q (q (q (ReplayFast.packedGroup 6 0x1d45bd896101b6060c6f38b4f242a2c3c8cf843917320b842ae86ff17ee1e048c082fd1d4a297a038c7a11575000e05d8002803716349599170802f01dc00d8077071e005c03b84bd00f2062424685c700e201f4288834b0aba0c0c2518de70146410452f86471731028e2bf8bd680fb062403e85510aa62d3424b828106060cbc8a686cf037e2ebc89788cc80fb171c0c4848d069650b437b9495136501e60c4848d0b8e156c1a593dd136501de9858075002e0bfc5b9895906064534464401780f2049c0a5801713ce4c2c03a8b7300ee2f2c662927c80ef01d45b9930b00ee496497181bf14ae13645e780a3179901de03a8b7320521bdc6629122802f01f40a581272616005c00dc07523a1005e13f85c70bae12340c48305242a49cc0388497215e0b943d08e110d9e037406c86f90df61bd42a8855b0932126c02d81a5037e1b6c7de8c6d243e006c2c3858502f6005c0fd80b300ee05dc1798215049905de52c912f14b5052e03e807900ea29dc5728747160e268c2e394950dee078c586412780ea467c03e807900762f745878b7b17a225a42a98189249101f603c8075126e23bc138891d0e3e257a03cc07900fa25644b08075126e243c477827110924bbc37b83991206256a03ec07500f201f4985812716f624e4519823505fa2de42e380750aa615cc3d285d516d1049e03c807d051a01d40938a5702962f2c0bb945f179e082404d876b030a30ac4f34177824e052c5e5930b05fa2f3c2ad88250b8e15cc0bb87a30c7e1e940c381810baa10740f241778ae62eb42ea8ed304e2139a0a5c07900fa049c52b8bd12616171c1468603046a0bf45e785530ae6052c5e680138442004a0a5c5d32216139c3d24127a616171c03c807d00ea0a342468189024e070c17e83070f12517c08d8209046a20cc5ee85530ae633e40a5817709ba137c06e80d904ea12640e44235851a1e2490d82f30bc207ac26082c083870e3470d41278312123409383230dee078c52e412780ea04e203ed30b0abe01d42e38235024e24e443e8911091a05045e5856706fe45b45e6833f00fa139a093c0750b8e08d409381c2846b2dec0388bd08387157c2e3874d0dee01d40c2918102ab240c5ba412780ea4f740a089c080f315fc890878700ea179c2e1862500f2049c0aa8395038624e448081410801070e58e8fc114b1055603a85e70afe1e1c31280790b8605540abcb1d03c62f520aad01b1221049e487895b248621e480d88fe80f301d42f386250c0601e4179906e80f301e4075c12714ad01e62bf87910dfe1e3431c807500f224dc4ac924120b101e603c857f0f0e170c2af942c80f313b42bf878d0c722dcc2af833f073501d603a80eb233e01e42bf87870f0a44842e590290ec63ef41c98157046a05544ac8a572486070c5e58b910abe0dfc8ee84b103160a34178889921b22f3a0aac155046a055c162838a82ab05541cf862300ea03ac03c857f0f0a3ef43c387630c060a341788ca7298e36d432782090aa2026c1758bd282ab08d40ab80eb00f215fc3c390290b96035c0df829b02aa09f417883a3984e323a1cfc39f02ae03ac03c857f2242467c52e895f03862e5a1cfc39f0ace36d411a815705890e7e11a815701d60a9403c438b846a055c07580790afe1e1c814838b14b253345a4438b846a055c0758079147e5082152ca5d24862f5211ad11d01d601e40ab8a0b275226420abc39f0c46055c80d807502ae0e7c653860301d601e406b82351fe1055e1cf80eb00f215fc890919f054a087c0ab890f14ca2a7a0abc0eb00f20e7c10f80d7037e172c0ab42a5871603ac03c857f0f0e2ae45a4895b105a036c9c382a487170e7c07580790afe1e3431c87870ea22c741c5856b0caa3fc488e895f169a41fca57862c873f08741c980eb00f215fc3c686390f0e40a4890919f06324c2c4ac882514ca2e441cf817d0c360e8c06380d50d022f2c1cc918b038250aa1d1c39312b203ac8cf807500f215fc8908a65172215ac17b878d194e2f3c1048cd11df20e6a1cfc57f0f0a3ef42e58c97179d0e6e5e6800717950e660e59476872b282c07f8ab8858b03ac03c85cb02ae06fc16280d6872703ac03c857f0f0e467c25e942d071b125c2a98bb285b74f7446540eb95d201d203cd30301d62d3c03c82f712c22afc8cf88d101b6446436886d505c22e642b5821f17ae3be45ee40eb80f203ac03a831117ba0a34a2f82090c0615cc63b8bd71ace4c22075c43912d215ac6da40e18a8e27ba03cc07901c20e1c21c40e193de297c2af919f0e86403c55f8075151a4b245e394c7169d01e652f855f157e467c03a89690e86403c4f78a8d25922f1c44c8b4e80eb03ac08b807517ae2c3c55f935f17b901d608b80eb157e2c3c4b0807514be27bc0708af7178e01e490e8b9880eb045c07582db1732157421c8569161e467c3a1875d13de2f749a5807485b7191c08b80eb043e25a45878abf27be2f72075c38d05b603ac2e583930d020dfc10f9431070a0354226846319e6154c985941316190e4e06b81bf1ffe157454f8cf115e10e3616d80eb071a0b3411f87e8871b1a0410f80d52552504c3a342db81d60b6c1c6823f26150e3e24b8aaa871b172c48e8b071436157ca5542db81d6492c1bd847305b61632075c0eb16122ae44ad941301b6232a1c5c0d7291e) (ReplayFast.packedGroup 6 0xb42bf87872052005c9ca80f1037e02ec13880b28177264439189b2816700b42bf87910dfe0c8c00b939501e206fc3c686ab040e086c01680f1037e15fc3c3902905421c8c086860c8127314c098407d9f9a15fa038c02d00e201f4049897b24862642049c02d00e2005c4f6857f0f0e1d448a881731c9901f6016807100fa15fc3c3875109da28fc8a882a50c8501f603e80b3005a01c42bf87870ea24824a088b4c80fb00b4038806b00ef0854653407180ee01c4016857f0f0e40a403e801705f2024c3118197110e27b452e92c92239024e01680170126310c051c1bf0259024e88e802d0afe1e3431c807d0ae6024c4f3897b0496084a049c02d0afe1e3431c807d1cd2282a038c07700fa00b400b8071012608645a689b3275228a2049c02d11ae005a038c077005a15fc3c686390f0e40a4890807d002e0be42e184ad0e8601c431181970146221c2b389ed14ba03c49718205161901c600b821900e101f60168017272a15a407881bf0166310c0518093139e01f44f340b3805a15fc3c28fbd0b96005c88e8fd7192e52d49854093805a15a400b809301470be4311819729ba221c9614093805a15fc3c28fbd002e4e5407881d903ae15a42e580a316622e5c0608c9701262e52051c02d0afe1e147de8017272a03c40ec81d70ad2172c03e8bcf06a2030464b8bcd01270bf41b692ae80fb00b42bf878d0c7252dc5f84077805a005c17c80770c46065c4438bd480ef01dc5a4801704322f2c01685cb0bd61e3431c802d002e2f542a994b71fae46e45c9807984ca109c07a4077957227a401680771b9a296203bc02d002e15fc4168c430f0e03540df867101be4a9c3648e9e80eb15fc3c28fbd0f1a18e42e58c971fae154c8dc830d038101c6141824b169900b655f802d17ae0da40388017157e01d45878ba1005a2f5c23984f716f64ad493e89ee80eb2f740168bd70ae601d4146801705ea2afc5da85d5046e1d4c0a64075957e2d3c0168bd700ea1b2c1b1872280eb00b45eb807117422f7426a8bb50baa2afc5a78281276e10d482e835f06c64502016c075002e01dc2b48603005a5374981402d80ea01c403c801717ba15cc5bd802d233e29fc4f7407780e22e642ae807500e201dc03cc4ef174101de5a78bdd13de2afc8cf80750ad2005c17d807117321e5c3a1903321e6403c0df832b16f615cc0a18bd11fe2065c116819080eb297c03a8077169d01d652f801717ba15cc03c807500fa2dec1368ed30baa2ed203ac07917ba2c3c2eb8c970f5240a403a8a5e80f3005c10c82fd00f218d403ec4b3043101e617e92b5002e0bd414682e704b2297c5bd826d17ba15cc0388d0b00f24cd45e340798bc60b4c15f407180e22f5c1bf801700e22f5c144807117ae159c28581bf17ba15cc00b939514be157c03c860305ea0864a6e8b7b04da4d6c3b8876f0d763ef4114932f04124a4c5874079969e005c0388bd7272a297c03bcbdd01c22afa03ad325157d01c603a801700ee01c45a78a5f157e0a048fa8bdc80e31dc400b8071010e291a038c07900e2183c2068bdc80f3156c21391b917b901de0b98bdc80eb2afc1cc89ee80e3005ca48922d17ad005e03880170aa6233a00bc07100ea45cc455801700ee234403c85c709f611d4074407980e201e4465801700ee2344424848f08ea186445a407980e201d44558077002e2344276861f109245cc27d82db028238ac420848f0c1a406c45a407780ee15fc3c3807100f20e6427d407980e245ca03bc07122e601c442485cb00e201dc03c807d06fe1a04a18838501aa3c2c23185ef0f0e1e348af87630c72233c2d385730a9101f606b81bf00fa0216247823c80fb01c445a407980ea01c4455886b0abe09b411f888f000e0e9c4664077919601c600b807100f201dc06b81bf05ba256c55c92710afd01e600b807700f201c42e582cd28e22a7a03cc071002e01e403b80d70d0a250203cc0710afe1e1c814801701b60a840df80d700ef02141c3407180ee01c4049807d00ea01c454880db00f228cc00b807720622ddc0e68ed480e301c42ad84ed00fa060c03c801700ee40c403a8a3f02720c8c37b8751205213cca128c1880e301c403e818300f201dc00b84a7011a401c2f080a280e301f40c1801700ee40c490a830500e1028e4818b08811b14fc0a48cdd14b101f603c807711fe005c818895d0ba601d449b890f0aee09b46e9808d12b60a3c48e4079802e01dc818847900ea18ac03c895b126e25742ad85d30aee01f44958303220e04bc55b407d80ee01e403a8017206225742bb862b12b617142ad89370c3e406c4a0895f11c61dc49b888ee80f301d400b903108f201e45488abb0306174c2bb87a1220e0bf41828a8514ee0bcc2f08b03098207aa03cc075002e18ac30f84a700f2052403e8b75065e15745a4901b172501f603a801700f218ac06d85c70c3e024c0c192151bce2c245a4860305e60a9c03e409380ea055203cc55b002e036c81880790146060c6f38b4b012626ca051c07516ee134c75689c080f3171c00b90310c3e01d480d807916ee18dc5af8b790aee0cb203cc0170c3e406c17980db0b8e40c490a80790846405403e8fbd0eb209f458582eb161901e6247887f0126248203bc01700ee01e4042c08508e61f9a03ec1830f4604943c0407980ee0e1c00b4077957e)) (q (ReplayFast.packedGroup 6 0x372019c375004a0434075854107220ef2012c0250ace0dca012c10d01d603841ba802508123fec1de85410bc607d408f402583be4bac019907726d20d24220810d01d603841c383750c160ffc0128541077a00d408e8f211dee1fc47cc411d857635c400b8113892a379201ac54107fe182c83b83db06aa01a401a82b9056251546b88de51f5e312c00e4025804200941ae841e806711040108025021a03ac07083751bb63164205860b1ff60d6c1de85410bc614dca04841f055e00cc034410d86ea418483c840a81d750f485290d1088211dc1ba83c1077603a629e839081c30dd407090d108ee17842db85bf24a2102430791110b05037606c80dc81c303841c38583243a48a444c92cf002e03a42bf930881d31e1c890902918120aaa070c583243a01a206ed1db261103662738969255250d420040ad956a036c4ab405580aa458ca6240a3802e07a498584891cb1023691e85cb29da17347ff402da50a2fca00bc02d120600b40568479000a0234548903116ee028c00b8b031382450c5724017805a02b423c8005011a2da405189c1005a11e4002808d152240c45bb84d30baa005c0e582cb0ab615dc67d8fe30a2a28cc3a7875308ba0bec9db80d8815b00b408b808d16d2125c5b940a3811a00b408b8b74811b023405680a3157102b6046930b011a02b453b899104e200b42ad80dd26e21de437f830b150a1dbc7de87710ec6005c30f9491153e038488e838320622aea070c55b011a264406e93710ee209c45058a3f1ab90376046892281770a1c20a40ad815a023498540ad802e02b4537855b139e0ddc5cb40ad815a158404689230167090490f40ad811a2642001c5c7000502ae1cc827121790236055808d005a125c4818bae815702b409f808d815a00b405d808d015602cc583861f08ea0474585857718fe4d12055c0ad043a02ac016827f060a0374070861f08ea3954225822e81c3112c5e640dd815a09fc182931301760374136871f179d0376016861f08ea04744f440bb817602b40e684ed043a0c6406e81dd027209ec1658f0e81bb00b423a80ad039a13b410e80ab0632178480381dd027209ec6e38f150dee0c8c0bf811327b20edc6b440bb815a073400b81a904da2c1c655818b05ea0a344f38db70732082437b8df505cd02ce0468b08815b02b405180ab01662f2c4f381cb01760e6415083cd0dee04348a540bb8da21d5405180ad179648245e740b3815a0c6400b80b305f6028c05580bb092e2bec5d783051c9e407406a86f714c22e140438d0c8177023405d81cb036d02ee24b89da816703ac056c0ad149602b40598a1b060a09fc016861f015611d472a40b3814602b452c802d01560c642f080b314b6401c51f81dd12f604e413d8ed5193e0f34a2480d5227502ce818802c815b00b405180b308f22c0c046801705f602b417e830301322d3497889b2815b00b430f80a3016602348fb8cb508f2171ca59802d014602cc0469031054602ec0568bd9064a27aa05dc02d2062023415180ad17b24e8c4f540b3805a187c055847901662c2405d8bae816700b400b91f705f632d405940bb84fe0c72059c02d063202cc2d980fd08f202ac1658c670176109c1db8ea30cce148406a94831bce1ddc62b8271136502ee8b2802c816711e466440ab815621ac0168017119e02cc27681cd1906183452382c88167233c055886b011a4bb444740ab919e005c05588b5272a05cc46540ab917a0c640168497119202ac31588ca8157233c2e385570ae6125c46480ab005a0f6c81888cd11c61dc49b8851e815715cc2ab85c705ca223c196808d805a023414780b2811b2ebc059808d14b22f5405d8b930aae27a406e80ab1691037601689e9002e2f5417d84a7051a15cc1389335029102ee00b82fb005a187c0b2901b169102ce05192311795023604680a3043a005c4f481c71ac208645a440a3920600b2046c02d0bc20a14136802d094e08742f08319119609ec23c8149200e27a40ee8577011a071c78a810f0d1901c610c9380805b01c40168017026a15fc3c3878d0f2240a435586390dfe028c05d939501e206fc0598b79223a20bc5cb89ed0aba09c48a585b522460a8496e820702de15ec0f340b38aa6028c05d802d002e4e5407881bf00e20bec01d857f0f0a3ef43c686390f0e1d8c81482a30b963f5c64b91b901ba1c8c07080b30aea0a34175800713d503860be880101bf0c3c0ca80b081bb00b4038821b152102ee038802d01762dd45ea857513d102ee01685cb017615fc3c686390f0e1d8c06e80df02422a7a06fc0bb2239037601685cb0176028c2bf87870ec61d4400b8321223902ee016857f0f0e170c0ab802d0c0a02ec0a78bd4817701c4016803b0afe448400b80a305f6172c05d80d90c0a3f5c2ba827513d2028c00b802d1fae09942e5857f0f0a3ef464b878d0c7246e421380f502fa105c10e87870ec64b1c0e281210136202c67440d996ea2de45938573051a08da05dc02d0b9601c400b80a305f615fc3c686390f0e1d8c33890290e46446414a81bf01aa2dd45bc80df02422d7a051c07100d2028c016857f0f0e40a405d872301ba03647eb40dd805a01c401d857f0f221bfc3c386bb002e2de452e8b4d213a3ecc17a828d195d03660388138814700b40518016817700b40388a91223a282c1368fd68167) (q (ReplayFast.packedGroup 6 0x154c64b8fd7237205f40e0406580d627c4985857f0f0e40a410c82830e4606fc00d80f0805b00ec03a809b00ca00b4985897d134a0a0c0f883090b721b8c9be89f4805b0be42f38623032e00b2032c09b007601d42e18065130e25bc4c48a6b082a4472032c0c7004a0214032409b807601ac06880d909de265401280e080eb00ec03580dd043a026c09a8e2d00ea27c204dc0dd007601ac04d86030636032427780e180ca06fc03585c3134e23cc4e9837124b1037601d80d101b2031c1788603133a01946ad80dd010a0b5c4724085837e037411f808511cd03764c6823f133d0366035809a81a300ec0358e2d01374c2c04d89f0819301ac277899480eb00ec18c80c91c5a1f344d2807513e9032627788f0813708fc4d2406b8afe448403585c326d6005a035c01700d615fc3c38751004a01940df9151158501ae2ad802500d6035c0df833b258e0b32035c55b004a03242bf80d123b6129c3c387630ea201ac17d81350172026c864857302464d3420b8345079103463c38763004a03342b9934d023211ec00b40c9807615fc068806b05e60a3489080c881a300942bf8787223a0e644eb40cd971a125c5cf40c98b960ba2050d061049d026e2bf87870ce240a459b911d052a2d92031c36f00c501ae081806b0afe1e147de87870ec60a8c18c85c30142032426a85cb0ae6026c64b934d02fa06ac332847f002d03262ad80a10ce6260a063c0250d6d028e2db82c2814302842bf87871b8e248a050c57f0f1a18e4734918b084e040c07f91c30afe1e1c6e388e524fe023e244801681074dfc23e801680fb0094106407b80f6182c17c8279049e418403d860b05f209e412394730c121a7c24f807d02da0cf412e863080fb0ca40c7407ba24e127c03d8047004a0f5203dc329064e05b434f82630c6101de2a98bc30b8602e409185ef09564382039c49d002d018e1c0812880270a3430180128093171c53f4035806a2a3c031807716d601cc818804880ef122c547807316da4f744df40739206018e0318b7080db1c8c88c81bf00e5018e0128b5d0afe44842e18055a976005a024c9bf16da072c007804900fa2dc2024c61f001e2db40e584750092035422a844f06be10d42d884f50f6e17f43a7875715c63ef436a872311522c9406d893505ea51a404c404996da072c2ad8b6d1dae003a01acb5d004b00948fb8034804b00d423b8005004a0b2c01a8477000a0094024837502ba50f4072806d207e067c2904049806a11dc002802506ea012416591bc809300d4a1e90d1088611dc6088811286500d60128017006a015402480630b8601ec90e807709a2118c2f48787224240a443380d5018e124c60493ef22ae456c56a407b804a012407740778ace01541ba844d192603242dd90e280c74c24024d1b71a960a6402484730fce0156537802506ea057401a801700aa1154229806308c616dc2dd8077243a159c09b907309a20b3c1dc83b3037e388c6ed871522fe189419893092616039c2e185e91f7e162c8908c090505015601280ef00aa0354012837502ba00d400b921d0ace0a2483984d10bca0b3c89381b1093e1704223828b084e4c242f587870f1e40a43a580cd018e3a8c242846a80ab0dd402a807b1292376c1d98dab00ed01ee2b38077804a03ba02ac03501c62b34012829702be0564012837500ee182402a85c1051203ba02ac02500a901de016803b261101562f2921d01dd00d601a805500ee0dd40e892eb00f501de01a805500ee00d41ba805503a2020c4a480e51bb60ecc6d5821927a60784a44408386ea0744013807b881e01de043821880ab29bc01ac375006a11cc6a5838720ba51740688443102100d601280350aa2159c984865f0172100497f4035a612009401a8c3d007500d601285cb0cbe189405c85e90f0a3ef41ac921d10ce0dd4507840f009203dc8d182fd16c100ce0f68962805b0b3c4584025806600b401a837500aa01a4507943d08ee413401291110c1e103a012c055004a00cc218842700ed00ce01a803280ab00d402a803392060b4c0194055805a0094218803500d250f486880e500da035400b842702263ee40ee8069002e09ec1ac930b0b8a3b54150855b0d2e1b44807853d03e649e431c8c091b0e15bc05e8590806b00b4012843115d2015401a8219002e4c242bf8787205212541554055804a0dd403d8055009634541d98daa80f70dd4a2783b325cd0156012921d15d200b4218837518be329c98481bf0ace15fc05c87870f1a40a431c930b0d2e1c8c13b81ef145d00ce012837511ee0ecc118844c805b0094218802d00aa118c1da847707660b4c24f8c0505a623dc019405586ea324c326805480ef005c1ac81e90d2e1714244855b21bd00b61ba856b05ee01dc016844d0b6e3f140418087129201ec8ce8336810701dc016920280ab023c3f3402d804a118c01682f70ad62ba4218842700aa021c1bc930906b2156c666826501410156012843115d200b4231803381b24c246008358805b00942188ae906ea13943409395070a035481383b3220206fc984857f0f0e40a402c80a2804b00941ba820f210a283c1ec4025804a00b41ec9008805b00941ec8025021a03ac1c383750812099c3058033005a110c034803501060c4c7dc80f9066900d696780dc805b178c1ba92cf070e114c8e4802d00aa) (ReplayFast.packedGroup 6 0x9403b4001800216f2056c0010159047e0008174823b000488241198002234203fc00100fd04560008bc6822700044fe410d80022b3a081c001156503fe00089f681f7000495640f5800210e2078c0011af503be0008b1a81d700045f440e780022faa070c0010f29037e000826881bb00045de40d9800234b206bc0011041034e0008b0481a300045a240cd80022ad2064c001165d031e0008af88183000452440b980022aa2058c001171d026e0008b66811f000454d408d80022a2a042c0010fa1020e0008b3880fb000449e407b800224c203cc001137501de00089d880e3000452a406d80022792035c00114250196000898480b7000448a40598002266202bc0011395015600089ac808300044ab403b8002249201bc001006e087c696403780022eaa019c001225900b6243801680370004523922d0b7900362bb834c800f10ac0128ba28003000400d8007002e0004016812d037e003401980250afe1e1c81482a92242170c16c8c0880670004016801b001a08649ca803b002d00b600b801b001a00cc0168025007500ce019857f0f0e40a4006800100aa06fc154813d006e389c02c402d803600b4000828d05e2494c1888a45265a486c16385af07463502019c00d03d1006e016800d0002179c1bd802501e206fc00d8033261602e42f2857f0f0e40a4046807b03b6139414483850b8100ce000802501e206fc0068033043202e42f78161261500ce2e5803280370034000802501e202e42f78787274e184c30793c522b2179c29d802d0036170c61382cf01f623d4893921904aa3e1c53e403b8afe1e147de878d0c721e1c3b1849d10e2003c18a8b8d1ce62eea016c5e7001a0004312802d00760104012856901e206fc2bf87870b8606bc3a68c451b0501062b485e70c4a15fc3c390292242170c9ca801701e206fc87b8c09055100ee006803b0aa64d8c5bf403b8bce4fbc016800d0c4a15fc3c886ff0002006c2a9803b0082034c02b89670946054c14140578aa600342bf87910dfe006c8a58001005a00ec0c492da808315742a9850d292a2e7a01dc55d0aa64e54066403781e206fc16c402d805a00948ac402d8b9600342bf878720521e1400091db004a00b41bd8453086a244403884b1255500b6000800d23b6009407881bf0afe1e1c81480d505424aaa006c5cb001a00b4019c02522b23ffc1008852805b13bc000400d800213bc000802501e206fc2bf878d0c72006c8ac800d04d6165421391c30076001c2bf878d0c7209ac2ca931d27521e1c35d85cb17524b647ff400d804a00048ac801b001a00b4019826529620bf412f84f719aa420c2b78a6d0a62470a019c02d0afe1e3431c8595084e470a016c03b08260e9c0038a6c801b00042bf87851f7a172c00d85751fae030464b826505fa52c401d800714710006000802d00f90006000802d00d625ac01280d723422e940df848f05c5000602082f305aa00cc253857f0f0a3ef43c686390b960874016801b0bce3f5c2a991b90ae6325c2ba8273082e05f4000830f05460d94311851c800315fc3c686ab0f0e01ac37586f10dda1a64397819b085e016c02b8001001a1efca858036808300b401280d7037e468403580410e023964544404181ae06fc8d0857f0f0e40a40358723122601ac16b880f03d900ce016806b0066154c24b813d12a100de0ea8202806700b40358837006500b603580410632172c2bf878d0f0a18e47de8037054638b401682d5002e019424a88370aa63f5c8dc8c970942037a032c06b022900b6016804100d601b488e806516b101b60168041006e38b403585e7261601940c5849700ed01962bf87870ce240a4621806d1c9900b600d80411c5a15fc3c686390f0e40a4967821900ca0aac016806b223a4b245344037808238b402080c700d600dc3e54075892a005a01bc0170afe1e147de878d0c721e1c3b185cb00820be403585e7092a154c7eb91b90ae6325c132842705fa48d442380f5006e183c5cd862f297d01960358b59275228b2020c5e700d2006c020806b223a15d454a40418036019401d857f0f0e19c4814806d00ea01e42f380650ad643dc312803b0c06212c65284c3098a0b4c26b8683008101e617d80d5054206fc1d7947280cb006c2bf912100d6170c03280170aea52ec5d240658b96468401d857f0f0a3ef43c68639054601ac5c088071fae46e464b817d01620654032830e80eb01ac5ac85751655019603580170afe1e1c33891210b861d349cd8b6301062a8a02ac02501ad00b612591da8037005c24a8025005a15fc3c385c30036421c4c6401b8036035c0df857f0f0e40a415080db09f500b6016801b0afe1e1c81488e511e2009406b81bf047100b6035801b11e6023c2bf878700d6170c0f189fa803715fc890806b0bce170c016801b00d2019402a89d280cb15fc3c6863900d627ec16891b900f23f5a00dc06b005a006c17c8623032e221c4fd402d803638b401684ef003500b60168007004a356c2bf878d0c7244842e18017273625dc4de833f13a9006e2bf8787205201ac2f3930b13e2019403a930f050606f40df801a80eb01d44be806b13e24c2c07889d1037e159430b8e5880eb019403589f1261615fc3c39029272a03c40df81d703b206f415080d5053d01963e6857f0f0a3ef43c686390632172c4fa8065043a)))) (q (q (ReplayFast.packedGroup 6 0x27c05b817900310116000806522e613ec038807700c208741798f990a7e01e40e58f1d20020784022802b0096013c6c58df9015e1e0a03cc03b00ca13ec33688db1ede15dc12b8f9a80ef000429e8f9880e301dc03c8071002d01e6521800080ef00ec03280cf1f050186032806080e3004c032c0651de601b47cb8109021e3a848948e5080db11dc000406580020194034c03b033d019623a80011f2e2c0c0328e5120fa3a8408590a51b15019608881051b16030c750406180760f0c8aa405b804e4b5410b945e808306ec122403f8ba61754007403b822e000201cd10b0d6a2df201bcea708b23e7a019cf8d08b2373a009c49d0025006e6a18d89017e005622d800e8027125445f400586aa0eea001c001000a21ec000800500060004002826b092628d2001c4930179000607d800109de000c00980730069000e00b80df004a000c24380ec8007018404d85c70e8a18e4081935a800300040098025002e1274019803501620c0c04640018002024c03980d08003004c00a8003004a03d400085c501de1e5c7de801b00fe00dc03c80010b8a1fbc30340378026000c020807b0baa0c0c06b401b8026000c07780f500fa032403f8cf701b6046200ac0690027005c24e801500e203ec009801b0bc6089c068805b00d9006e038855f019a171c069827f0036034405d80328037033431180ad202a03d4243801b0161005606685c701f602b417b8e2d006e00cc07a804119ee198c64380d1202a1ea43b080e0802700ec07385830026005407d8025216e492a00ac015007e00e41ce83a118de03ea02cc441089900fe009903d09fe03ec06c94dd05b900e60598115002600cc26d8015004a03c42e980390a961d943b1875d0ee2145c01f858f002600cc08a802501e20dec112805919423ca41f88aa0807f00cc01280f10a961dac3608c2f1bd642246fb81f9025233e201cc37b09da082410580391bd637fc701803f00ba0d0c1b387032116068c05a84210712118407c8dd680730dec27682231e523cb401c805d06860d9c381908b034602d4032930d1e6901961d980f91e663a0c23083ec802b0094078801306f60454019858301ce136c683801529ae142479b84730b760a2422980f5012233e404382231c0d005601984db004a40f40328f7f1cbe09441e98015017204840608077281e329c0634065804a0f4c02c93fb00290166012812104d60302009c065022a016403f821d2452000418c808f01ea156c00980f527ba0002047c06500fe025408a800109a603fc7f1808f0eae313408e40598002134c08980eb00b213cc56b875701ea1b5404a87230239036623980250b6e113c1eb90a529b1035e64b8032810b0c0c303834b0daa1b9c16f405b8066151c02d4079a7ba01e2040d4bf035a53e2035c49d001d018e0d0816a8077005c03580dc8027021411940038026000401980d900060a342b984d50b8a018c07a82f3043a0b5403f87450f2e1d343a18ec118ee1d847de86f7201e0824093945f0b46175417e829b006a035c635831f034e107413a8080800700cc00980d90026000426a85c500c603d43a2875500fe3f8c001401380fe018c2e380f505e600cc083803b0e9a1e5c14680130f521d641758114820f154c019403b80fe018c07a85c70e86403c3cb87590e9a1ea401d82f3006603848258118807703d401d82e500f903862d3827d0b46049a057cdf91da204ec7284023804602ba041d17312660d1c6e240558342475c67f805480ef030403b80b90a8e020a049c09501260384031856c8127180ca6e809281c3183c031801a8167005c04dc49d00e1025603182188127018c034408781c23f7a040c17119d1018e0198073012a000403182fd002e02341a980b080c7018c146821528bd018e07d8e2d002e018c21b80330ae60254000855b086a00d421e843f0b5216840698305016604948f58cdb00fe39e40e78c3280c703ec7168081002e046c04a800105ea085417393ff0b7e09f41468ecf00c600cc2e284d50cfa1cf43d58fc30125018e043901b00c612fa049c5730136487c063408181f60bd40408a01020e014c0138092820f008c04940818b7e0bd4176821702ce02047dc40fb81ba005a076c49d01610256301809509de0a7204ac0171c5a0372035c4ef00cb01942a0806b0636039c2c18d0880d7045400080ad00d603ec76a406b8002045402cc05919f601aa032c00101de01940768115015a025403f40ed9c5a021407a821d0b8a045418c823280cb02b4000811509a603bc08980650a8207740768ed500d609ac53190a5020d019600080650f3a0162076c541022603b2083c163015a0464089811f1c6a0ccc8948d70815b4f9c0cb8163023201cc05641038ae600ca047c001039601fa026c04d09023af40838da480b7248c02d408d890e0f1203fc01700c31274066405b80660234096808f025e00cc046805908220004135810d020604c403085a702560bf409980f500b61e5c03f8c3e8267188c17c94b104a2384c830869b0c9e04ca030c06126b104c604685990b3a4d64682876b023601fc360805b1ada08aa097c075028d04b619c83030b2e168c0954129805a0482093d359195e325a07ac02501e904969cc8974824700d418289a080af2c8c75984591f550156479899510ba27c434389b68007015400180568243) (ReplayFast.packedGroup 6 0x2f40088dd1002a0bf415e80ad01f100562ad809f017a25d4025899713e60174635400f81fa009c04f8011002a01fc13182f304aa003c06d84fb04b6013c034866702a202447f985b30011003e00592f500660e4406b801b001e07f4a2d4015802a027c2c14015813e016400a4033a43235ac02287d4802b009c008800b013e005401980370c36032a019c011013e00cc0058015004e0944a2f85b300120244032801b006e00ac0fd8045060208ec01e4037803a00dc04c403d84a2517c2df85b30526002401e80c6804f027c008804304ae095412890610186009c019945f0b660a4c004802b018e011492a4027813e2fe41d280268067002c00a80b9006602c200ace9b27823e0400a8f848087010c048826f00b5010e032805b07620e94893809f00220094226845501a644a4021950d00fe160c067405ba24e026c30786110141009e5c1802a8023037412c8253004e021c0608009002253e2013c08104a609640fb825f2352009c13080fd003e53e402d809b018a03640678f9f1e3e02cc7c240d9818a3e4478d8f810167248c0e580450165033e06280d91246037c78c81cb019d037e2bb80b081b33e2406c8ea6818b0074062408184a6096404680090c22183c01580450101037606e808d0012183c30886e081bb096427c808701820024307861104a60202062c0c51f11036e29084fa8093009402440d988b602e206bc00b019602fc28990fc80bb12d4032404981a6017404f80650842115c00780d7006a12bc9858b8713ba1574216910b0aee05f4024848703c9034e06980d788660062069cf6d0b123e3c7c880630b05034622b80cc80cb019404fc063013d033e022800c816b0094219406580ca160c12a90b280cb160c032800f016a097c85940b5816a4bd47ce83b726ed02d624b89f280cb160c2bb8f9e804f07dc013839080af0244265403b80fe084402b80b8800b0014032803b016a44a46a380691abe01b46cf8109207d01661c88bf900b100ee8528064807300ec01c40998076048a02ac03b00a9000604c8000819b00ec43d40c980760f8a063c03b1791031601d89ae81833a4c00040bd9606000205dc03b142102e601d8b3a816f00ec8eb40b5a31a0002059c03b15b502c601d8adc815f401c00040ad99ae0002054c71b0001029e7fb8000813f3f94000409b8c02000204ac5f90001024e2fa80008123187c000408f8be20002046c5e10001021e2ef800080ff00ec18b407d8076068203cc03b115d01c601d8a9680c714f4000405f807609ea025c03b138d011629f8000806317dc000402b8bfe0002004c5fd00010016032805f00120014018804b008a00ec00080191b52018401593ea808b0114798404b80020014032804b08ee00042f090070012017c1e083bf00a211241a7807924c617048b183548063001403182531ef500ae224847707810016000806300ca00642fb853f0a7a01c402580050f4e09640da82b70566094c7898f611eee00ac052945f048a183407b8b2080573de40858e96800b000400c853d0be217dc002807d00550016004805f0b7e1124002402b800200ec00c804b22e613ec151853f0be200249f58f07039622bc0189129005500c601d8f3f04f63b8462b804f10962bb2015c0011d12002400c85f10a7e4fac78380310bee3d6405390ad0c8241ac079802b1ead01c6032807f010e07ec8b98001003214f429f85f10bee002402f808d0faa01c2043c07f03f6018c54c88970002164c29e853f001901fe000853d0a7e018c03f80870a6a1dc42ca85930ab615dc4fc4087932e26542ad935519bd01fe01d8019034a01fc34a909517d901fe01d8001034a00c429f80190bee018c03f81d3138a08742af827b07f2315c7bc817f096e4f646f2407f8002018c00c85f7004a17d403f84c70c2d01fe2ad913280c7018c0fe806500fe13ec000803b08ee00640468b5b010d0236797810b225239f2043c1fd015200c48368d9480ff000401d84771206002402f8065003230843ea91ad036636a48119299166a03a41e0406380ca018c000890300321e9c3ea800900be3d6c2f8853d00e301fc9f540638152019403181ff1e623c1c043836b00e1021e000853d003217c423b8f2f0012021c9fb844d27a201ec1cb82a3056e09840628e7d1e563b14085869c810f017c03fc3911669018e132806500c6000429e80190bea17c423b805f09f601f403f844d077611041c8407f800211dc004805106d6112403d80e3098e01e203ecf59021644a4744407ba06a00a203cc03b09f620fc7fc81a11df6042c7374063800200ec23b800900be01941e083bf0892012c2f09007144217045fc835722c6018a03bc03b059501c6000800900be00640ff8f311e0e17dc2f8853d036a0012032ce5d000211dc22a83971cae0ec4698853d06be240c032800f00e218a44604071800211dc22784431cb6042c07c8e1480cb000423b84571cb501864818000809f00ec0cc404b8076012a01ac03b0069012e1658018808b3d6c0fd90a51b410066000806500323c747cc853d0a7e45cc27d81cb00f100ae1cb844c80330114639800100763e6429f81bf00ca3a8400c917309f601b47cb8459006a36bc44640199d4200042f082a30faa46b40df80450236338c0329173144a16fc1469263273e4fac306802b0096362c7288c9d1bf2)) (q (ReplayFast.packedGroup 5 0x40542d48011802a00441414015890a33dc24980188023446480782810b8e05149cd89d1170e2e742d58b9a801700bc007808d00da025401280a900c2005c22a844f06be001c1d8844301f2347c3069173002a2bb400d82fb00f201bc46d4005801e00bc046806d012a0094030807d000a005c22a844f0762110c00580f91a3d002e248917309f62bb47048340800b02d4007802f011a01b404a802500c203543bd80051442002c1be83b11ff200cc163801704c6308c248807d04b6095412280550022020a019c00f016a002c1be8ff9005e0234036809507620d7c030877b00fa009412c82531846091400b800303260052005c79b00da00bc05480890722002a018c5c7006a277418192cd149a1b3417d8b871776121c2ab8084805f00940398091261600d4017855b00c2024403a89dd20a22e1c05593dd07be0fa485a8bba805f01840488073006a23045c48aaf176e50544ef848b0b8e06348734015a49e029400a4007800e01a200dc59f0029001e003844f0b62024447c80ae802b45cc306854f2066121c45b400786d600541c8801a80030004003402d8982001a015c08f000d00a6018800680430ad4003401b800e006c129802101260ea48e2806880434be489480150042095c2d9808d0076095412882ee8037006c0108027811a003a010c0af00d1006e003802506d64bec00d8061089201448948015011e024c806807b0042532c03b94bd058d008600393eb25f60054a65807702b60ab430a85c10ada0104275401b8c1216b41eb8095008e02741d886ae802b018c036801480332cfc9ee89b0802b021c04a809100d100460c985890099003e03b80068017001c1dd8031077900262bb8248800f01b400880070122029c00483a90b624172003c00700220e74007400780ca001c22b801900160052003c019000e03347b94019800e017a008c09f0022024426340118032018402c800703ba019402f84af1bca3c6c0688f0e801f001c02f8048800f003c05e8011016a001a00ac02501a50046007808d0056004400a8c1d20850056007808d00560ec48948454800f003c008808d0012183c3048611013e00ac022800700160eec1b580a3011a0a4404b81b91aea00a2005c09f00b1001e007808d0056011404f80090c22183c00880bd000e4ebc5fc8391081200843ea8bef04aa022c05d82bc800f003c05e808d04ae099400c802b008a0194008800b07760d7c00a8007017e12bc0ce81fb0faa00bc93182bf05fa00e2003c00f011a00ac022809f017a006c0038bde8037003c04f80bd00360174012802d1739006e132855b0b8a4f744918774802b003c046802b008a) (q (ReplayFast.packedGroup 4 0x12441af80a900c20014001924f00be160c49f80b7001a3bb2002c029000211541be844f1f72002c007800505e600b4a86400b801200a40008455000a008c17988fa8013003c0148007005e000422a837d089e001487b82f502d200b4008824311f50006000802f00120014301802b00c20df405494ca80030014301802b00c2002422493eb0052001c0178c35076202a417a800f000200842c180170026528c026800d003a072c985400981aa001c0178029000a113400590f705ea03940078001005a0bf42658011037e002401780a9007e18743d485352615002600b8025005e02a403091a1001a002424380668023009403080052a1a15b2005c00b005202241dd8007004a00bc2658432801700a42268441005e02a41c840078052001c2268441088616ec22a802b004a01840028603005e4be4005801f00a615b487b93ec801700a40038455089a2b34027400580c200bc054802500da002c0bf8005002e131c21391a1002201ac00a8ab7093a00d406480ab136100460088487154a0054540401180220d8486f89968023004400a8ac9020201c200acab70606127401a4011893a2a0a005c00500da015a002c02f00c2009400291a100160354054930b002a005c2428011050610dc0184015805e018401280052342002c06a80a9002e) (ReplayFast.packedGroup 0 0x806d005e009c04a40018052000400b8007005e115461a80250012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33291 : (runProg 6 (evenMask 217) (s33291,get4 s33291 0) p33291).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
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
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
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
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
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
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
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
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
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
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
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
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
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
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3395 := (m.bitC 7 3 (by decide))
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
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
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
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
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
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z4017 := (m.poolC true [11, 44] [2] 0 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4077 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4145 := (m.poolC true [19, 37] [2] 0 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4161 := (m.poolC true [19, 47] [2] 0 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4181 := (m.poolC true [19, 59] [2] 0 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4189 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4277 := (m.poolC true [25, 42] [2] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4317 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4521 := (m.poolC true [37, 44] [2] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4529 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4537 := (m.poolC true [37, 52] [2] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4589 := (m.poolC true [42, 44] [2] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4613 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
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
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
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
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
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
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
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
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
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
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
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
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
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
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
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
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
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
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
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
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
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
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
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
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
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
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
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
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6097 := (m.poolC false [5, 54] [57] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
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
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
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
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6397 := (m.poolC false [17, 54] [57] 0 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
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
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6709 := (m.poolC false [51, 54] [57] 0 0 (by decide))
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
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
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
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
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
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h47 h52 h56 h63 h64 h76 h84 h87 h90 h100 h106 h107 h109 h110 h117 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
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
  have u72 := (R u87 (R u71 Z321 71) 87)
  have u69 := (R u87 (R u71 Z325 71) 87)
  have u67 := (R u87 (R u71 Z328 71) 87)
  have u79 := (R u87 (R u71 Z330 71) 87)
  have u103 := (R u87 (R u71 Z332 71) 87)
  have u23 := (R u87 Z1129 87)
  have u36 := (R u100 Z1818 100)
  have u42 := (R u106 Z2136 106)
  have u111 := (R u47 Z2401 47)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s33291 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4437 u109 109),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z992 u28 28) u52 52),(R Z5193 u90 90),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z1962,Z5980,Z1962,Z1962⟩,⟨(R Z3123 u122 122),Z7017,(R Z3123 u122 122),(R Z3123 u122 122)⟩⟩,⟨⟨Z290,(R (R Z4793 u76 76) u90 90),Z290,Z290⟩,⟨(R u57 Z1242 57),(R Z5329 u90 90),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u47 Z2310 47),Z6300,(R u47 Z2310 47),(R u47 Z2310 47)⟩,⟨Z3445,(R Z7213 u52 52),Z3445,Z3445⟩⟩,⟨⟨Z547,Z4930,Z547,Z547⟩,⟨Z1556,(R Z5476 u107 107),Z1556,Z1556⟩,⟨Z2602,Z6672,Z2602,Z2602⟩,⟨Z3620,(R Z7488 u52 52),Z3620,Z3620⟩⟩,⟨⟨Z761,(R Z5068 u84 84),Z761,Z761⟩,⟨(R u106 Z1756 106),(R Z5639 u117 117),(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u63 Z2842 63),(R Z6829 u28 28),(R u63 Z2842 63),(R u63 Z2842 63)⟩,⟨Z3841,(R Z7734 u28 28),Z3841,Z3841⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z4613 u107 107),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1079,(R Z5218 u117 117),Z1079,Z1079⟩,⟨(R u47 (R u7 Z1995 7) 47),Z6048,(R u47 (R u7 Z1995 7) 47),(R u47 (R u7 Z1995 7) 47)⟩,⟨(R u126 Z3303 126),Z7069,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4820 u76 76),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5366 u90 90),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u63 (R u47 Z2417 47) 63),Z6397,(R u63 (R u47 Z2417 47) 63),(R u63 (R u47 Z2417 47) 63)⟩,⟨Z3503,(R Z7252 u28 28),Z3503,Z3503⟩⟩,⟨⟨Z620,Z4960,Z620,Z620⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z5504 u117 117),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2645,Z6732,Z2645,Z2645⟩,⟨Z3668,(R (R Z7529 u28 28) u52 52),Z3668,Z3668⟩⟩,⟨⟨(R (R Z810 u72 72) u76 76),(R (R Z5093 u84 84) u107 107),(R (R Z810 u72 72) u76 76),(R (R Z810 u72 72) u76 76)⟩,⟨(R u100 Z1852 100),Z5736,(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨(R u57 Z2940 57),(R Z6876 u52 52),(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨Z3878,(R (R Z7768 u28 28) u52 52),Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4734 u76 76),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1119,(R Z5260 u109 109),Z1119,Z1119⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6136,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨Z3351,Z7103,Z3351,Z3351⟩⟩,⟨⟨(R u1 Z405 1),(R (R Z4870 u76 76) u107 107),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1390,(R Z5397 u90 90),Z1390,Z1390⟩,⟨Z2498,Z6468,Z2498,Z2498⟩,⟨Z3534,Z7293,Z3534,Z3534⟩⟩,⟨⟨Z663,(R Z5004 u109 109),Z663,Z663⟩,⟨Z1659,(R Z5554 u107 107),Z1659,Z1659⟩,⟨(R (R Z2714 u84 84) u120 120),Z6753,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,⟨Z3739,Z7584,Z3739,Z3739⟩⟩,⟨⟨Z866,(R (R Z5119 u84 84) u109 109),Z866,Z866⟩,⟨(R u100 Z1870 100),(R (R Z5803 u107 107) u117 117),(R u100 Z1870 100),(R u100 Z1870 100)⟩,⟨(R (R u121 Z2964 121) u122 122),Z6896,(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩,Z4115⟩⟩,⟨⟨⟨Z158,(R (R Z4766 u76 76) u84 84),Z158,Z158⟩,⟨(R u87 (R u71 Z1174 71) 87),Z5292,(R u87 (R u71 Z1174 71) 87),(R u87 (R u71 Z1174 71) 87)⟩,⟨(R u47 Z2207 47),Z6232,(R u47 Z2207 47),(R u47 Z2207 47)⟩,⟨Z3388,Z7182,Z3388,Z3388⟩⟩,⟨⟨(R Z464 u42 42),(R (R Z4899 u76 76) u117 117),(R Z464 u42 42),(R Z464 u42 42)⟩,⟨(R (R Z1471 u30 30) u61 61),Z5432,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u121 Z2535 121),(R Z6548 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3591,Z7418,Z3591,Z3591⟩⟩,⟨⟨(R Z700 u110 110),(R Z5034 u109 109),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1718,Z5601,Z1718,Z1718⟩,⟨(R u62 Z2789 62),Z6789,(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3801,Z7638,Z3801,Z3801⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R Z5160 u84 84) u107 107),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1928,(R Z5839 u117 117),Z1928,Z1928⟩,⟨(R u121 Z3048 121),Z6926,(R u121 Z3048 121),(R u121 Z3048 121)⟩,Z4247⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z4455 u117 117),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1023,(R (R Z5199 u90 90) u107 107),Z1023,Z1023⟩,⟨(R Z1971 u110 110),Z5996,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u126 Z3195 126),Z7038,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R (R Z294 u69 69) u72 72),(R Z4800 u76 76),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R u57 Z1250 57),(R Z5334 u90 90),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u62 Z2358 62),Z6324,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3456,Z7222,Z3456,Z3456⟩⟩,⟨⟨Z553,(R Z4939 u90 90),Z553,Z553⟩,⟨(R u63 Z1566 63),(R Z5482 u109 109),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R Z2610 u122 122),(R Z6712 u52 52),(R Z2610 u122 122),(R Z2610 u122 122)⟩,⟨Z3639,Z7497,Z3639,Z3639⟩⟩,⟨⟨Z774,(R (R Z5074 u84 84) u90 90),Z774,Z774⟩,⟨(R Z1787 u36 36),(R Z5719 u107 107),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u56 Z2888 56),(R Z6841 u28 28),(R u56 Z2888 56),(R u56 Z2888 56)⟩,⟨Z3860,(R Z7740 u28 28),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R Z4625 u109 109),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R Z1098 u30 30),(R Z5227 u109 109),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u56 Z2038 56),Z6068,(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨Z3318,Z7082,Z3318,Z3318⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4829 u76 76) u107 107),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1364 u28 28),(R Z5371 u90 90),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u47 Z2455 47),(R Z6412 u28 28),(R u47 Z2455 47),(R u47 Z2455 47)⟩,⟨Z3510,Z7258,Z3510,Z3510⟩⟩,⟨⟨Z631,(R Z4970 u107 107),Z631,Z631⟩,⟨Z1638,Z5514,Z1638,Z1638⟩,⟨Z2656,Z6736,Z2656,Z2656⟩,⟨Z3689,Z7545,Z3689,Z3689⟩⟩,⟨⟨(R u1 Z823 1),(R Z5097 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u100 Z1856 100),(R Z5743 u117 117),(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨(R u57 Z2947 57),Z6884,(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨Z3882,(R Z7817 u52 52),Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4743 u76 76) u109 109),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1125,Z5266,Z1125,Z1125⟩,⟨(R u106 Z2171 106),Z6172,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z3357,Z7114,Z3357,Z3357⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4876 u76 76) u109 109),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1427,(R Z5403 u90 90),Z1427,Z1427⟩,⟨(R (R Z2502 u110 110) u111 111),(R Z6488 u52 52),(R (R Z2502 u110 110) u111 111),(R (R Z2502 u110 110) u111 111)⟩,⟨Z3550,(R Z7322 u28 28),Z3550,Z3550⟩⟩,⟨⟨(R Z673 u30 30),(R Z5008 u117 117),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R u1 Z1672 1),(R Z5560 u109 109),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2740 u61 61),Z6760,(R Z2740 u61 61),(R Z2740 u61 61)⟩,⟨Z3756,(R Z7590 u28 28),Z3756,Z3756⟩⟩,⟨⟨Z877,(R (R Z5123 u84 84) u117 117),Z877,Z877⟩,⟨Z1893,(R (R Z5812 u107 107) u117 117),Z1893,Z1893⟩,⟨Z3018,Z6903,Z3018,Z3018⟩,(R Z4145 u84 84)⟩⟩,⟨⟨⟨(R Z165 u36 36),(R (R Z4775 u76 76) u107 107),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1194,(R Z5299 u117 117),Z1194,Z1194⟩,⟨Z2252,Z6248,Z2252,Z2252⟩,⟨Z3413,Z7191,Z3413,Z3413⟩⟩,⟨⟨Z497,(R Z4908 u84 84),Z497,Z497⟩,⟨Z1496,Z5437,Z1496,Z1496⟩,⟨(R u121 Z2548 121),Z6572,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3608,Z7440,Z3608,Z3608⟩⟩,⟨⟨(R Z704 u110 110),Z5040,(R Z704 u110 110),(R Z704 u110 110)⟩,⟨(R (R Z1738 u36 36) u42 42),(R (R Z5617 u107 107) u109 109),(R (R Z1738 u36 36) u42 42),(R (R Z1738 u36 36) u42 42)⟩,⟨(R u126 Z2816 126),Z6795,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3808,Z7674,Z3808,Z3808⟩⟩,⟨⟨Z926,(R (R Z5166 u84 84) u109 109),Z926,Z926⟩,⟨Z1935,(R Z5858 u117 117),Z1935,Z1935⟩,⟨(R (R Z3092 u52 52) u64 64),Z6955,(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩,(R (R Z4279 u90 90) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4537 u117 117),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z1046 u23 23),(R (R Z5204 u90 90) u117 117),(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨(R Z1976 u110 110),Z6012,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u126 Z3203 126),(R Z7043 u28 28),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R Z298 u69 69),(R Z4806 u76 76),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u121 Z1277 121),(R (R Z5344 u90 90) u109 109),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2370 u42 42),Z6348,(R Z2370 u42 42),(R Z2370 u42 42)⟩,⟨Z3472,Z7234,Z3472,Z3472⟩⟩,⟨⟨Z561,(R Z4945 u90 90),Z561,Z561⟩,⟨Z1580,Z5488,Z1580,Z1580⟩,⟨Z2629,Z6717,Z2629,Z2629⟩,⟨Z3645,Z7515,Z3645,Z3645⟩⟩,⟨⟨Z780,(R (R (R Z5080 u84 84) u90 90) u109 109),Z780,Z780⟩,⟨(R (R (R Z1817 u67 67) u103 103) u107 107),(R Z5725 u109 109),(R (R (R Z1817 u67 67) u103 103) u107 107),(R (R (R Z1817 u67 67) u103 103) u107 107)⟩,⟨(R (R u56 Z2902 56) u64 64),(R Z6847 u28 28),(R (R u56 Z2902 56) u64 64),(R (R u56 Z2902 56) u64 64)⟩,⟨Z3864,(R Z7753 u28 28),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4635 u109 109) u117 117),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1103,(R Z5238 u107 107),Z1103,Z1103⟩,⟨(R u100 Z2067 100),Z6100,(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨Z3322,Z7088,Z3322,Z3322⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4834 u76 76) u117 117),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1370,(R (R Z5385 u90 90) u107 107),Z1370,Z1370⟩,⟨(R u47 Z2461 47),Z6432,(R u47 Z2461 47),(R u47 Z2461 47)⟩,⟨Z3519,Z7268,Z3519,Z3519⟩⟩,⟨⟨(R (R Z650 u69 69) u109 109),Z4977,(R (R Z650 u69 69) u109 109),(R (R Z650 u69 69) u109 109)⟩,⟨Z1646,(R Z5534 u109 109),Z1646,Z1646⟩,⟨Z2662,Z6743,Z2662,Z2662⟩,⟨Z3725,(R Z7559 u52 52),Z3725,Z3725⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z5106 u84 84) u107 107),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u100 Z1860 100),(R (R Z5791 u107 107) u109 109),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u121 Z2956 121),Z6888,(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨(R (R Z3979 u76 76) u84 84),(R Z7851 u52 52),(R (R Z3979 u76 76) u84 84),(R (R Z3979 u76 76) u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z4752 u76 76) u84 84) u90 90),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u87 (R u71 Z1158 71) 87),(R Z5280 u107 107),(R u87 (R u71 Z1158 71) 87),(R u87 (R u71 Z1158 71) 87)⟩,⟨(R (R u106 Z2186 106) u122 122),Z6188,(R (R u106 Z2186 106) u122 122),(R (R u106 Z2186 106) u122 122)⟩,⟨Z3375,(R Z7132 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4881 u76 76) u109 109),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1445 u76 76) u84 84),Z5418,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2507,Z6504,Z2507,Z2507⟩,⟨Z3568,(R Z7357 u28 28),Z3568,Z3568⟩⟩,⟨⟨Z679,(R Z5023 u107 107),Z679,Z679⟩,⟨(R u65 Z1692 65),Z5566,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2772,Z6772,Z2772,Z2772⟩,⟨Z3776,(R (R Z7595 u28 28) u52 52),Z3776,Z3776⟩⟩,⟨⟨Z885,(R Z5141 u84 84),Z885,Z885⟩,⟨(R (R (R Z1919 u69 69) u103 103) u109 109),(R Z5821 u109 109),(R (R (R Z1919 u69 69) u103 103) u109 109),(R (R (R Z1919 u69 69) u103 103) u109 109)⟩,⟨(R u57 Z3022 57),Z6911,(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R Z4181 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4780 u76 76) u117 117),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u56 Z1200 56),(R Z5314 u90 90),(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨(R (R Z2268 u36 36) u42 42),Z6264,(R (R Z2268 u36 36) u42 42),(R (R Z2268 u36 36) u42 42)⟩,⟨Z3422,Z7198,Z3422,Z3422⟩⟩,⟨⟨Z515,(R Z4914 u84 84),Z515,Z515⟩,⟨(R u126 Z1530 126),(R Z5456 u109 109),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R Z2581 u52 52),(R Z6596 u52 52),(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3612,(R Z7446 u28 28),Z3612,Z3612⟩⟩,⟨⟨(R u47 (R u7 Z714 7) 47),(R Z5058 u84 84),(R u47 (R u7 Z714 7) 47),(R u47 (R u7 Z714 7) 47)⟩,⟨Z1744,(R Z5623 u107 107),Z1744,Z1744⟩,⟨(R u56 Z2826 56),(R Z6804 u52 52),(R u56 Z2826 56),(R u56 Z2826 56)⟩,⟨Z3827,(R Z7693 u28 28),Z3827,Z3827⟩⟩,⟨⟨(R Z943 u23 23),(R Z5172 u84 84),(R Z943 u23 23),(R Z943 u23 23)⟩,⟨Z1942,Z5918,Z1942,Z1942⟩,⟨Z3106,Z6978,Z3106,Z3106⟩,Z4319⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4591 u107 107) u109 109),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u87 Z1060 87),(R Z5213 u107 107),(R u87 Z1060 87),(R u87 Z1060 87)⟩,⟨(R u7 Z1987 7),Z6032,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u63 (R u47 Z3230 47) 63),(R Z7051 u52 52),(R u63 (R u47 Z3230 47) 63),(R u63 (R u47 Z3230 47) 63)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4813 u76 76),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1296,(R (R Z5348 u90 90) u117 117),Z1296,Z1296⟩,⟨(R u63 (R u47 Z2409 47) 63),(R Z6364 u28 28),(R u63 (R u47 Z2409 47) 63),(R u63 (R u47 Z2409 47) 63)⟩,⟨Z3491,Z7244,Z3491,Z3491⟩⟩,⟨⟨(R Z572 u28 28),Z4955,(R Z572 u28 28),(R Z572 u28 28)⟩,⟨Z1606,Z5494,Z1606,Z1606⟩,⟨(R Z2637 u52 52),Z6723,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3661,(R Z7522 u28 28),Z3661,Z3661⟩⟩,⟨⟨(R (R (R Z805 u72 72) u76 76) u79 79),(R (R Z5086 u84 84) u90 90),(R (R (R Z805 u72 72) u76 76) u79 79),(R (R (R Z805 u72 72) u76 76) u79 79)⟩,⟨(R u100 Z1848 100),(R Z5730 u109 109),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u57 Z2935 57),Z6865,(R u57 Z2935 57),(R u57 Z2935 57)⟩,⟨Z3874,(R (R Z7761 u28 28) u52 52),Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4659 u117 117),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1113,Z5242,Z1113,Z1113⟩,⟨(R u57 Z2097 57),Z6116,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3335,(R Z7097 u28 28),Z3335,Z3335⟩⟩,⟨⟨(R u1 Z392 1),(R Z4854 u76 76),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1376,(R (R Z5391 u90 90) u109 109),Z1376,Z1376⟩,⟨Z2469,Z6452,Z2469,Z2469⟩,⟨Z3527,Z7283,Z3527,Z3527⟩⟩,⟨⟨Z654,Z4984,Z654,Z654⟩,⟨Z1654,Z5540,Z1654,Z1654⟩,⟨Z2694,Z6749,Z2694,Z2694⟩,⟨Z3733,(R Z7568 u28 28),Z3733,Z3733⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z5111 u84 84) u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u100 Z1864 100),(R Z5797 u107 107),(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨(R u121 Z2960 121),Z6892,(R u121 Z2960 121),(R u121 Z2960 121)⟩,Z4077⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z4760 u76 76) u84 84) u109 109),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u87 (R u71 Z1167 71) 87),(R Z5286 u109 109),(R u87 (R u71 Z1167 71) 87),(R u87 (R u71 Z1167 71) 87)⟩,⟨(R u47 Z2196 47),Z6208,(R u47 Z2196 47),(R u47 Z2196 47)⟩,⟨Z3382,Z7158,Z3382,Z3382⟩⟩,⟨⟨Z446,(R Z4887 u76 76),Z446,Z446⟩,⟨Z1461,Z5424,Z1461,Z1461⟩,⟨(R u57 Z2516 57),Z6516,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3574,Z7407,Z3574,Z3574⟩⟩,⟨⟨Z689,(R Z5029 u109 109),Z689,Z689⟩,⟨(R u65 Z1703 65),(R Z5573 u117 117),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u62 Z2781 62),Z6782,(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3784,Z7623,Z3784,Z3784⟩⟩,⟨⟨Z909,(R Z5146 u84 84),Z909,Z909⟩,⟨(R (R (R (R Z1923 u69 69) u103 103) u109 109) u117 117),(R (R Z5828 u109 109) u117 117),(R (R (R (R Z1923 u69 69) u103 103) u109 109) u117 117),(R (R (R (R Z1923 u69 69) u103 103) u109 109) u117 117)⟩,⟨(R u57 Z3032 57),Z6918,(R u57 Z3032 57),(R u57 Z3032 57)⟩,Z4199⟩⟩,⟨⟨⟨Z267,(R (R Z4788 u76 76) u90 90),Z267,Z267⟩,⟨(R u87 Z1210 87),(R Z5320 u90 90),(R u87 Z1210 87),(R u87 Z1210 87)⟩,⟨(R u100 Z2285 100),Z6280,(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨Z3428,Z7203,Z3428,Z3428⟩⟩,⟨⟨(R (R (R (R Z541 u67 67) u76 76) u79 79) u107 107),Z4922,(R (R (R (R Z541 u67 67) u76 76) u79 79) u107 107),(R (R (R (R Z541 u67 67) u76 76) u79 79) u107 107)⟩,⟨(R u126 Z1542 126),Z5462,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R Z2586 u52 52),Z6636,(R Z2586 u52 52),(R Z2586 u52 52)⟩,⟨Z3616,Z7457,Z3616,Z3616⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z5064 u84 84) u107 107),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u100 Z1751 100),(R (R Z5628 u109 109) u117 117),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u56 Z2831 56),(R Z6816 u52 52),(R u56 Z2831 56),(R u56 Z2831 56)⟩,⟨Z3832,Z7723,Z3832,Z3832⟩⟩,⟨⟨Z971,(R Z5178 u84 84),Z971,Z971⟩,⟨Z1953,Z5964,Z1953,Z1953⟩,⟨(R Z3118 u122 122),(R Z6996 u28 28),(R Z3118 u122 122),(R Z3118 u122 122)⟩,(R Z4391 u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4439 u109 109),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z994 u28 28) u52 52),(R Z5194 u90 90),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨Z1963,Z5984,Z1963,Z1963⟩,⟨(R u126 (R u121 Z3157 121) 126),Z7021,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z291,(R (R (R Z4795 u76 76) u90 90) u117 117),Z291,Z291⟩,⟨(R u57 Z1244 57),(R (R Z5331 u90 90) u107 107),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R Z2320 u61 61),Z6304,(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3446,Z7214,Z3446,Z3446⟩⟩,⟨⟨Z548,Z4931,Z548,Z548⟩,⟨(R u63 Z1557 63),(R (R Z5477 u107 107) u117 117),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨Z2605,(R Z6684 u52 52),Z2605,Z2605⟩,⟨Z3632,(R Z7491 u28 28),Z3632,Z3632⟩⟩,⟨⟨Z770,(R (R Z5069 u84 84) u117 117),Z770,Z770⟩,⟨Z1757,(R Z5648 u117 117),Z1757,Z1757⟩,⟨(R (R (R (R Z2872 u103 103) u117 117) u120 120) u127 127),Z6832,(R (R (R (R Z2872 u103 103) u117 117) u120 120) u127 127),(R (R (R (R Z2872 u103 103) u117 117) u120 120) u127 127)⟩,⟨Z3854,(R Z7736 u28 28),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4615 u107 107),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1082,Z5222,Z1082,Z1082⟩,⟨(R u7 Z1996 7),Z6052,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 Z3306 126),(R Z7072 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4821 u76 76),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1341,(R Z5367 u90 90),Z1341,Z1341⟩,⟨(R u63 (R u47 Z2418 47) 63),Z6400,(R u63 (R u47 Z2418 47) 63),(R u63 (R u47 Z2418 47) 63)⟩,⟨Z3505,(R Z7253 u28 28),Z3505,Z3505⟩⟩,⟨⟨Z621,(R Z4962 u117 117),Z621,Z621⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5510,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2647,Z6733,Z2647,Z2647⟩,⟨Z3670,(R Z7530 u28 28),Z3670,Z3670⟩⟩,⟨⟨Z811,(R (R Z5094 u84 84) u109 109),Z811,Z811⟩,⟨(R u100 Z1853 100),Z5738,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u57 Z2941 57),(R Z6879 u52 52),(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨Z3879,Z7778,Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4735 u76 76) u90 90),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1121,Z5261,Z1121,Z1121⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6144,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨Z3352,(R Z7105 u52 52),Z3352,Z3352⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4871 u76 76) u107 107),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1391,(R Z5398 u90 90),Z1391,Z1391⟩,⟨Z2499,Z6472,Z2499,Z2499⟩,⟨Z3545,Z7294,Z3545,Z3545⟩⟩,⟨⟨Z665,Z5005,Z665,Z665⟩,⟨(R u1 Z1663 1),(R (R Z5555 u107 107) u117 117),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2729,(R Z6754 u28 28),Z2729,Z2729⟩,⟨Z3742,(R Z7586 u52 52),Z3742,Z3742⟩⟩,⟨⟨Z868,(R Z5120 u84 84),Z868,Z868⟩,⟨Z1871,(R Z5805 u107 107),Z1871,Z1871⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6897,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,(R Z4123 u84 84)⟩⟩,⟨⟨⟨Z162,(R (R Z4768 u76 76) u90 90),Z162,Z162⟩,⟨(R u87 (R u71 Z1175 71) 87),(R Z5294 u117 117),(R u87 (R u71 Z1175 71) 87),(R u87 (R u71 Z1175 71) 87)⟩,⟨Z2242,Z6236,Z2242,Z2242⟩,⟨Z3390,Z7184,Z3390,Z3390⟩⟩,⟨⟨(R u106 Z473 106),(R Z4904 u84 84),(R u106 Z473 106),(R u106 Z473 106)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5434 u107 107),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u121 Z2541 121),(R Z6552 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3593,Z7419,Z3593,Z3593⟩⟩,⟨⟨(R Z701 u110 110),Z5036,(R Z701 u110 110),(R Z701 u110 110)⟩,⟨(R (R Z1734 u36 36) u42 42),Z5602,(R (R Z1734 u36 36) u42 42),(R (R Z1734 u36 36) u42 42)⟩,⟨(R u62 Z2790 62),(R Z6791 u52 52),(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3803,Z7639,Z3803,Z3803⟩⟩,⟨⟨(R Z915 u90 90),(R (R (R Z5161 u84 84) u107 107) u117 117),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1929,(R Z5843 u117 117),Z1929,Z1929⟩,⟨(R u121 Z3059 121),Z6931,(R u121 Z3059 121),(R u121 Z3059 121)⟩,(R Z4259 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4521 u109 109),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1030,(R (R Z5200 u90 90) u109 109),Z1030,Z1030⟩,⟨(R Z1972 u110 110),Z6000,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u126 Z3197 126),Z7039,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R (R Z295 u69 69) u72 72),(R Z4802 u76 76),(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨(R u57 Z1251 57),(R Z5338 u90 90),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u62 Z2362 62),Z6328,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3458,Z7223,Z3458,Z3458⟩⟩,⟨⟨Z555,(R Z4941 u90 90),Z555,Z555⟩,⟨(R u63 Z1569 63),(R Z5483 u109 109),(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨(R Z2611 u122 122),Z6713,(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3641,(R Z7499 u52 52),Z3641,Z3641⟩⟩,⟨⟨Z775,(R (R Z5075 u84 84) u90 90),Z775,Z775⟩,⟨(R Z1788 u36 36),(R Z5720 u107 107),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u56 Z2894 56),(R Z6843 u28 28),(R u56 Z2894 56),(R u56 Z2894 56)⟩,⟨Z3861,(R (R Z7746 u28 28) u52 52),Z3861,Z3861⟩⟩⟩,⟨⟨⟨Z35,(R Z4627 u109 109),Z35,Z35⟩,⟨(R Z1100 u30 30),Z5228,(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u56 Z2044 56),Z6076,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨Z3319,Z7083,Z3319,Z3319⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4830 u76 76) u109 109),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1365 u28 28),(R (R (R Z5382 u90 90) u107 107) u109 109),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u47 Z2456 47),Z6416,(R u47 Z2456 47),(R u47 Z2456 47)⟩,⟨Z3512,Z7261,Z3512,Z3512⟩⟩,⟨⟨(R (R Z646 u69 69) u79 79),(R Z4971 u109 109),(R (R Z646 u69 69) u79 79),(R (R Z646 u69 69) u79 79)⟩,⟨Z1642,Z5515,Z1642,Z1642⟩,⟨Z2658,Z6737,Z2658,Z2658⟩,⟨Z3690,Z7547,Z3690,Z3690⟩⟩,⟨⟨(R u1 Z828 1),(R (R Z5098 u84 84) u117 117),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u100 Z1857 100),(R Z5748 u117 117),(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R (R u57 Z2948 57) u61 61),Z6885,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩,⟨Z3883,(R Z7828 u52 52),Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4745 u76 76),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1126,(R (R Z5277 u107 107) u109 109),Z1126,Z1126⟩,⟨(R u106 Z2177 106),Z6176,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨Z3359,(R Z7118 u28 28),Z3359,Z3359⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4877 u76 76) u109 109),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R Z5404 u90 90) u117 117),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R (R Z2503 u110 110) u111 111),Z6492,(R (R Z2503 u110 110) u111 111),(R (R Z2503 u110 110) u111 111)⟩,⟨Z3563,Z7337,Z3563,Z3563⟩⟩,⟨⟨(R Z675 u30 30),Z5010,(R Z675 u30 30),(R Z675 u30 30)⟩,⟨(R u1 Z1677 1),(R Z5561 u109 109),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R Z2741 u61 61),(R Z6762 u52 52),(R Z2741 u61 61),(R Z2741 u61 61)⟩,⟨Z3762,(R Z7591 u28 28),Z3762,Z3762⟩⟩,⟨⟨Z879,(R Z5125 u84 84),Z879,Z879⟩,⟨Z1894,(R Z5817 u109 109),Z1894,Z1894⟩,⟨(R u63 (R u57 Z3019 57) 63),Z6905,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩,(R Z4147 u84 84)⟩⟩,⟨⟨⟨(R Z166 u36 36),(R (R Z4776 u76 76) u109 109),(R Z166 u36 36),(R Z166 u36 36)⟩,⟨(R u56 Z1195 56),Z5301,(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨Z2261,Z6252,Z2261,Z2261⟩,⟨Z3415,(R Z7192 u28 28),Z3415,Z3415⟩⟩,⟨⟨Z499,(R Z4910 u84 84),Z499,Z499⟩,⟨Z1497,Z5438,Z1497,Z1497⟩,⟨(R Z2556 u117 117),Z6576,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3609,(R Z7442 u52 52),Z3609,Z3609⟩⟩,⟨⟨(R u7 Z707 7),(R Z5043 u117 117),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u106 (R u100 Z1740 100) 106),(R Z5618 u107 107),(R u106 (R u100 Z1740 100) 106),(R u106 (R u100 Z1740 100) 106)⟩,⟨(R u126 Z2818 126),(R Z6796 u28 28),(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3809,(R Z7689 u28 28),Z3809,Z3809⟩⟩,⟨⟨(R Z938 u23 23),(R (R Z5167 u84 84) u109 109),(R Z938 u23 23),(R Z938 u23 23)⟩,⟨Z1936,(R Z5864 u117 117),Z1936,Z1936⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),Z6958,(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩,(R (R Z4283 u90 90) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4539 u117 117),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z1049 u23 23),(R Z5206 u90 90),(R Z1049 u23 23),(R Z1049 u23 23)⟩,⟨(R u7 Z1981 7),Z6016,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 Z3208 126),Z7044,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4807 u76 76),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u121 Z1279 121),(R Z5345 u90 90),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u47 Z2402 47),Z6352,(R u47 Z2402 47),(R u47 Z2402 47)⟩,⟨Z3475,Z7237,Z3475,Z3475⟩⟩,⟨⟨Z564,(R Z4946 u90 90),Z564,Z564⟩,⟨(R u87 Z1584 87),Z5489,(R u87 Z1584 87),(R u87 Z1584 87)⟩,⟨Z2632,Z6718,Z2632,Z2632⟩,⟨Z3647,Z7517,Z3647,Z3647⟩⟩,⟨⟨Z782,(R (R Z5081 u84 84) u90 90),Z782,Z782⟩,⟨(R u100 Z1845 100),(R Z5726 u109 109),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R (R u56 (R Z2903 u52 52) 56) u64 64),Z6852,(R (R u56 (R Z2903 u52 52) 56) u64 64),(R (R u56 (R Z2903 u52 52) 56) u64 64)⟩,⟨Z3866,(R Z7755 u28 28),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4641 u109 109),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1108,(R Z5239 u109 109),Z1108,Z1108⟩,⟨(R (R (R Z2080 u72 72) u103 103) u120 120),Z6104,(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120)⟩,⟨Z3323,Z7091,Z3323,Z3323⟩⟩,⟨⟨Z360,(R (R Z4850 u76 76) u107 107),Z360,Z360⟩,⟨Z1372,(R (R (R Z5386 u90 90) u107 107) u117 117),Z1372,Z1372⟩,⟨(R u47 Z2463 47),Z6436,(R u47 Z2463 47),(R u47 Z2463 47)⟩,⟨Z3521,(R Z7276 u52 52),Z3521,Z3521⟩⟩,⟨⟨(R (R (R Z651 u69 69) u79 79) u109 109),Z4980,(R (R (R Z651 u69 69) u79 79) u109 109),(R (R (R Z651 u69 69) u79 79) u109 109)⟩,⟨Z1649,Z5535,Z1649,Z1649⟩,⟨Z2663,Z6744,Z2663,Z2663⟩,⟨Z3727,Z7560,Z3727,Z3727⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z5107 u84 84) u109 109),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u100 Z1861 100),(R (R (R Z5792 u107 107) u109 109) u117 117),(R u100 Z1861 100),(R u100 Z1861 100)⟩,⟨(R u121 Z2957 121),Z6889,(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z3983 u76 76)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4753 u76 76) u84 84),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u87 (R u71 Z1161 71) 87),(R (R Z5281 u107 107) u117 117),(R u87 (R u71 Z1161 71) 87),(R u87 (R u71 Z1161 71) 87)⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),Z6192,(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,⟨Z3376,(R Z7133 u28 28),Z3376,Z3376⟩⟩,⟨⟨(R u65 Z431 65),(R Z4883 u76 76),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z5420,(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R u57 Z2509 57),Z6508,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3569,Z7387,Z3569,Z3569⟩⟩,⟨⟨Z680,(R Z5024 u107 107),Z680,Z680⟩,⟨(R u65 Z1698 65),Z5567,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u62 (R u56 Z2774 56) 62),Z6775,(R u62 (R u56 Z2774 56) 62),(R u62 (R u56 Z2774 56) 62)⟩,⟨Z3778,(R Z7596 u28 28),Z3778,Z3778⟩⟩,⟨⟨Z887,(R Z5142 u84 84),Z887,Z887⟩,⟨(R (R (R Z1920 u69 69) u103 103) u117 117),(R Z5823 u109 109),(R (R (R Z1920 u69 69) u103 103) u117 117),(R (R (R Z1920 u69 69) u103 103) u117 117)⟩,⟨(R u63 (R u57 Z3029 57) 63),Z6912,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩,(R Z4183 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4782 u76 76),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u56 Z1201 56),(R Z5316 u90 90),(R u56 Z1201 56),(R u56 Z1201 56)⟩,⟨(R u106 (R u100 Z2279 100) 106),Z6268,(R u106 (R u100 Z2279 100) 106),(R u106 (R u100 Z2279 100) 106)⟩,⟨Z3424,(R Z7200 u52 52),Z3424,Z3424⟩⟩,⟨⟨Z518,(R Z4915 u84 84),Z518,Z518⟩,⟨(R u126 Z1535 126),Z5457,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R Z2582 u52 52),Z6600,(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3613,(R Z7448 u28 28),Z3613,Z3613⟩⟩,⟨⟨(R u7 Z716 7),(R Z5059 u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u106 Z1746 106),(R Z5625 u109 109),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u63 (R u56 Z2827 56) 63),(R Z6808 u28 28),(R u63 (R u56 Z2827 56) 63),(R u63 (R u56 Z2827 56) 63)⟩,⟨Z3828,(R (R Z7695 u28 28) u52 52),Z3828,Z3828⟩⟩,⟨⟨Z958,(R Z5173 u84 84),Z958,Z958⟩,⟨Z1948,Z5950,Z1948,Z1948⟩,⟨Z3114,(R Z6982 u28 28),Z3114,Z3114⟩,Z4343⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4595 u107 107),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z1074 u69 69) u117 117),(R Z5214 u109 109),(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨(R u7 Z1990 7),Z6036,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u63 (R u47 Z3231 47) 63),Z7054,(R u63 (R u47 Z3231 47) 63),(R u63 (R u47 Z3231 47) 63)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4817 u76 76) u107 107),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5350 u90 90),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u63 (R u47 Z2411 47) 63),Z6368,(R u63 (R u47 Z2411 47) 63),(R u63 (R u47 Z2411 47) 63)⟩,⟨Z3498,(R Z7248 u28 28),Z3498,Z3498⟩⟩,⟨⟨Z599,(R Z4957 u107 107),Z599,Z599⟩,⟨Z1614,(R Z5495 u117 117),Z1614,Z1614⟩,⟨Z2640,Z6725,Z2640,Z2640⟩,⟨Z3663,(R Z7524 u28 28),Z3663,Z3663⟩⟩,⟨⟨(R (R (R Z806 u72 72) u76 76) u79 79),(R Z5088 u84 84),(R (R (R Z806 u72 72) u76 76) u79 79),(R (R (R Z806 u72 72) u76 76) u79 79)⟩,⟨(R u100 Z1849 100),Z5732,(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨(R u57 Z2936 57),Z6869,(R u57 Z2936 57),(R u57 Z2936 57)⟩,⟨Z3875,(R Z7762 u28 28),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4687,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1114,(R Z5243 u117 117),Z1114,Z1114⟩,⟨(R u57 Z2099 57),Z6120,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3337,Z7099,Z3337,Z3337⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z4855 u76 76) u117 117),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1377,(R (R Z5392 u90 90) u109 109),Z1377,Z1377⟩,⟨Z2472,(R Z6456 u28 28),Z2472,Z2472⟩,⟨Z3528,(R Z7288 u52 52),Z3528,Z3528⟩⟩,⟨⟨Z657,Z4985,Z657,Z657⟩,⟨Z1655,(R (R Z5551 u107 107) u109 109),Z1655,Z1655⟩,⟨(R u100 Z2695 100),Z6750,(R u100 Z2695 100),(R u100 Z2695 100)⟩,⟨Z3735,(R Z7578 u28 28),Z3735,Z3735⟩⟩,⟨⟨(R u65 Z856 65),(R Z5113 u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u100 Z1866 100),(R (R Z5798 u107 107) u117 117),(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨(R u121 Z2961 121),Z6893,(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4087 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4761 u76 76) u84 84),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u87 (R u71 Z1169 71) 87),(R Z5287 u109 109),(R u87 (R u71 Z1169 71) 87),(R u87 (R u71 Z1169 71) 87)⟩,⟨Z2198,Z6212,Z2198,Z2198⟩,⟨Z3384,Z7163,Z3384,Z3384⟩⟩,⟨⟨Z452,(R Z4889 u76 76),Z452,Z452⟩,⟨Z1464,Z5425,Z1464,Z1464⟩,⟨(R u57 Z2518 57),(R Z6528 u52 52),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3575,(R Z7409 u52 52),Z3575,Z3575⟩⟩,⟨⟨Z690,(R Z5030 u109 109),Z690,Z690⟩,⟨(R u65 Z1704 65),(R Z5577 u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u62 (R u56 Z2783 56) 62),(R Z6783 u28 28),(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩,⟨Z3786,(R Z7625 u52 52),Z3786,Z3786⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R (R Z5157 u84 84) u107 107) u109 109),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1924,(R Z5830 u109 109),Z1924,Z1924⟩,⟨(R u57 Z3033 57),Z6919,(R u57 Z3033 57),(R u57 Z3033 57)⟩,Z4203⟩⟩,⟨⟨⟨Z268,(R (R (R Z4790 u76 76) u90 90) u107 107),Z268,Z268⟩,⟨(R (R (R Z1234 u72 72) u84 84) u120 120),(R Z5321 u90 90),(R (R (R Z1234 u72 72) u84 84) u120 120),(R (R (R Z1234 u72 72) u84 84) u120 120)⟩,⟨(R u47 Z2297 47),(R Z6288 u52 52),(R u47 Z2297 47),(R u47 Z2297 47)⟩,⟨Z3430,Z7204,Z3430,Z3430⟩⟩,⟨⟨(R (R (R Z543 u67 67) u76 76) u107 107),Z4923,(R (R (R Z543 u67 67) u76 76) u107 107),(R (R (R Z543 u67 67) u76 76) u107 107)⟩,⟨(R u126 Z1546 126),(R (R Z5473 u107 107) u109 109),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2587,(R Z6648 u52 52),Z2587,Z2587⟩,⟨Z3617,Z7479,Z3617,Z3617⟩⟩,⟨⟨(R u47 (R u7 Z723 7) 47),(R (R Z5065 u84 84) u109 109),(R u47 (R u7 Z723 7) 47),(R u47 (R u7 Z723 7) 47)⟩,⟨(R u106 (R u100 Z1752 100) 106),(R Z5630 u109 109),(R u106 (R u100 Z1752 100) 106),(R u106 (R u100 Z1752 100) 106)⟩,⟨(R u63 (R u56 Z2833 56) 63),Z6818,(R u63 (R u56 Z2833 56) 63),(R u63 (R u56 Z2833 56) 63)⟩,⟨Z3833,(R Z7725 u52 52),Z3833,Z3833⟩⟩,⟨⟨Z973,(R (R Z5179 u84 84) u117 117),Z973,Z973⟩,⟨Z1954,Z5968,Z1954,Z1954⟩,⟨(R Z3119 u122 122),(R (R Z6999 u28 28) u52 52),(R Z3119 u122 122),(R Z3119 u122 122)⟩,Z4393⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4443,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z995 u28 28) u52 52),(R Z5195 u90 90),(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨Z1966,Z5988,Z1966,Z1966⟩,⟨(R u62 Z3191 62),Z7026,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z292,(R (R Z4797 u76 76) u90 90),Z292,Z292⟩,⟨(R u57 Z1245 57),(R (R Z5332 u90 90) u109 109),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u62 Z2351 62),Z6308,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3447,Z7216,Z3447,Z3447⟩⟩,⟨⟨Z550,(R Z4933 u117 117),Z550,Z550⟩,⟨(R u63 Z1560 63),(R Z5479 u107 107),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R Z2607 u122 122),Z6688,(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3633,Z7494,Z3633,Z3633⟩⟩,⟨⟨Z771,(R Z5071 u84 84),Z771,Z771⟩,⟨(R u106 Z1758 106),(R (R Z5717 u107 107) u109 109),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u56 Z2881 56),Z6835,(R u56 Z2881 56),(R u56 Z2881 56)⟩,⟨Z3858,(R Z7737 u28 28),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4621 u109 109),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1088,Z5224,Z1088,Z1088⟩,⟨(R u47 (R u7 Z1997 7) 47),Z6056,(R u47 (R u7 Z1997 7) 47),(R u47 (R u7 Z1997 7) 47)⟩,⟨(R (R Z3315 u120 120) u127 127),Z7078,(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4822 u76 76) u117 117),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1358,(R Z5368 u90 90),Z1358,Z1358⟩,⟨(R u47 Z2423 47),Z6404,(R u47 Z2423 47),(R u47 Z2423 47)⟩,⟨Z3506,(R (R Z7255 u28 28) u52 52),Z3506,Z3506⟩⟩,⟨⟨Z623,Z4964,Z623,Z623⟩,⟨Z1635,(R Z5512 u107 107),Z1635,Z1635⟩,⟨Z2649,Z6734,Z2649,Z2649⟩,⟨Z3671,Z7535,Z3671,Z3671⟩⟩,⟨⟨(R u1 Z814 1),(R Z5095 u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u100 Z1854 100),(R Z5739 u117 117),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u57 Z2945 57),Z6880,(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨Z3880,(R Z7780 u52 52),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4736 u76 76),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1123,Z5262,Z1123,Z1123⟩,⟨(R u106 Z2164 106),Z6148,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨Z3353,Z7107,Z3353,Z3353⟩⟩,⟨⟨(R u65 Z418 65),(R (R (R Z4872 u76 76) u107 107) u117 117),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1392,(R (R Z5399 u90 90) u117 117),Z1392,Z1392⟩,⟨Z2500,Z6476,Z2500,Z2500⟩,⟨Z3546,Z7315,Z3546,Z3546⟩⟩,⟨⟨Z667,Z5006,Z667,Z667⟩,⟨(R u1 Z1666 1),(R Z5557 u107 107),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2735,Z6755,Z2735,Z2735⟩,⟨Z3746,(R Z7588 u28 28),Z3746,Z3746⟩⟩,⟨⟨Z873,(R Z5121 u84 84),Z873,Z873⟩,⟨Z1879,(R (R Z5807 u107 107) u117 117),Z1879,Z1879⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z6899 u52 52),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,(R Z4135 u84 84)⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z4771 u76 76),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1182,Z5296,Z1182,Z1182⟩,⟨Z2248,Z6240,Z2248,Z2248⟩,⟨Z3395,Z7188,Z3395,Z3395⟩⟩,⟨⟨(R u106 Z484 106),(R (R Z4905 u84 84) u90 90),(R u106 Z484 106),(R u106 Z484 106)⟩,⟨Z1487,(R Z5435 u109 109),Z1487,Z1487⟩,⟨(R u121 Z2542 121),(R (R Z6564 u28 28) u52 52),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3594,(R Z7421 u52 52),Z3594,Z3594⟩⟩,⟨⟨(R Z702 u110 110),Z5037,(R Z702 u110 110),(R Z702 u110 110)⟩,⟨(R Z1735 u36 36),(R Z5604 u117 117),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u62 Z2792 62),Z6792,(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3805,(R (R Z7650 u28 28) u52 52),Z3805,Z3805⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R Z5163 u84 84) u107 107),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1931,(R Z5848 u117 117),Z1931,Z1931⟩,⟨(R (R Z3069 u107 107) u127 127),Z6932,(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩,(R Z4263 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z4523 u109 109),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1032,(R Z5201 u90 90),Z1032,Z1032⟩,⟨(R Z1974 u110 110),Z6004,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u126 Z3199 126),Z7040,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R (R Z296 u69 69) u72 72),(R (R Z4804 u76 76) u107 107),(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨(R u121 Z1274 121),(R Z5341 u90 90),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u62 Z2364 62),Z6336,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3469,(R Z7225 u52 52),Z3469,Z3469⟩⟩,⟨⟨Z557,(R (R Z4943 u90 90) u107 107),Z557,Z557⟩,⟨(R u63 Z1572 63),(R (R Z5484 u109 109) u117 117),(R u63 Z1572 63),(R u63 Z1572 63)⟩,⟨(R Z2612 u122 122),Z6715,(R Z2612 u122 122),(R Z2612 u122 122)⟩,⟨Z3642,Z7508,Z3642,Z3642⟩⟩,⟨⟨Z777,(R (R Z5077 u84 84) u90 90),Z777,Z777⟩,⟨(R Z1790 u36 36),(R (R Z5721 u107 107) u117 117),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R (R u56 (R Z2899 u52 52) 56) u64 64),(R Z6844 u28 28),(R (R u56 (R Z2899 u52 52) 56) u64 64),(R (R u56 (R Z2899 u52 52) 56) u64 64)⟩,⟨Z3862,(R Z7750 u28 28),Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4631 u109 109),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1101 u30 30),Z5229,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u56 Z2046 56),Z6080,(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨Z3320,Z7084,Z3320,Z3320⟩⟩,⟨⟨(R u7 Z342 7),(R Z4831 u76 76),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1368,(R (R Z5383 u90 90) u107 107),Z1368,Z1368⟩,⟨(R u47 Z2458 47),Z6424,(R u47 Z2458 47),(R u47 Z2458 47)⟩,⟨Z3515,Z7266,Z3515,Z3515⟩⟩,⟨⟨(R (R (R Z647 u69 69) u79 79) u109 109),Z4972,(R (R (R Z647 u69 69) u79 79) u109 109),(R (R (R Z647 u69 69) u79 79) u109 109)⟩,⟨Z1643,Z5516,Z1643,Z1643⟩,⟨Z2660,(R Z6738 u28 28),Z2660,Z2660⟩,⟨Z3691,Z7551,Z3691,Z3691⟩⟩,⟨⟨(R u65 Z840 65),(R Z5100 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u100 Z1858 100),(R (R Z5789 u107 107) u109 109),(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨(R u121 Z2954 121),Z6886,(R u121 Z2954 121),(R u121 Z2954 121)⟩,⟨Z3884,(R Z7842 u52 52),Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4747 u76 76) u117 117),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1127,(R Z5278 u107 107),Z1127,Z1127⟩,⟨(R (R (R u106 Z2183 106) u110 110) u122 122),Z6180,(R (R (R u106 Z2183 106) u110 110) u122 122),(R (R (R u106 Z2183 106) u110 110) u122 122)⟩,⟨Z3372,Z7124,Z3372,Z3372⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4878 u76 76) u109 109),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z5406 u90 90),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R (R Z2504 u110 110) u111 111),(R Z6496 u28 28),(R (R Z2504 u110 110) u111 111),(R (R Z2504 u110 110) u111 111)⟩,⟨Z3564,(R Z7343 u28 28),Z3564,Z3564⟩⟩,⟨⟨(R Z676 u30 30),(R (R Z5021 u107 107) u109 109),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨(R u1 Z1678 1),(R (R Z5562 u109 109) u117 117),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R Z2743 u61 61),Z6763,(R Z2743 u61 61),(R Z2743 u61 61)⟩,⟨Z3763,(R Z7592 u28 28),Z3763,Z3763⟩⟩,⟨⟨Z882,(R (R Z5139 u84 84) u107 107),Z882,Z882⟩,⟨Z1895,(R Z5818 u109 109),Z1895,Z1895⟩,⟨(R u57 Z3020 57),Z6906,(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R Z4161 u84 84)⟩⟩,⟨⟨⟨(R (R (R (R Z188 u67 67) u72 72) u76 76) u84 84),(R Z4777 u76 76),(R (R (R (R Z188 u67 67) u72 72) u76 76) u84 84),(R (R (R (R Z188 u67 67) u72 72) u76 76) u84 84)⟩,⟨(R u56 Z1197 56),(R Z5303 u117 117),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R (R Z2264 u36 36) u42 42),(R Z6256 u28 28),(R (R Z2264 u36 36) u42 42),(R (R Z2264 u36 36) u42 42)⟩,⟨Z3417,Z7193,Z3417,Z3417⟩⟩,⟨⟨Z503,(R (R Z4912 u84 84) u107 107),Z503,Z503⟩,⟨Z1498,(R Z5439 u117 117),Z1498,Z1498⟩,⟨Z2560,Z6580,Z2560,Z2560⟩,⟨Z3610,Z7443,Z3610,Z3610⟩⟩,⟨⟨(R u7 Z710 7),(R Z5047 u117 117),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u100 Z1741 100),(R Z5619 u107 107),(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨(R (R Z2821 u117 117) u120 120),Z6799,(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩,⟨Z3823,(R Z7690 u28 28),Z3823,Z3823⟩⟩,⟨⟨(R Z940 u23 23),(R (R (R Z5168 u84 84) u109 109) u117 117),(R Z940 u23 23),(R Z940 u23 23)⟩,⟨Z1937,Z5874,Z1937,Z1937⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z6961 u28 28),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩,(R Z4307 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4547,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u87 Z1051 87),Z5209,(R u87 Z1051 87),(R u87 Z1051 87)⟩,⟨(R u7 Z1984 7),(R Z6024 u52 52),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 (R (R Z3210 u110 110) u122 122) 126),Z7048,(R u126 (R (R Z3210 u110 110) u122 122) 126),(R u126 (R (R Z3210 u110 110) u122 122) 126)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4808 u76 76),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u121 Z1280 121),(R Z5346 u90 90),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u63 (R u47 Z2404 47) 63),Z6356,(R u63 (R u47 Z2404 47) 63),(R u63 (R u47 Z2404 47) 63)⟩,⟨Z3488,(R Z7238 u28 28),Z3488,Z3488⟩⟩,⟨⟨(R Z567 u28 28),(R Z4950 u90 90),(R Z567 u28 28),(R Z567 u28 28)⟩,⟨(R u87 Z1590 87),(R Z5490 u117 117),(R u87 Z1590 87),(R u87 Z1590 87)⟩,⟨(R Z2634 u52 52),Z6719,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3649,Z7518,Z3649,Z3649⟩⟩,⟨⟨Z783,(R (R Z5082 u84 84) u90 90),Z783,Z783⟩,⟨(R u100 Z1846 100),(R Z5727 u109 109),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R (R u56 (R Z2904 u52 52) 56) u64 64),Z6857,(R (R u56 (R Z2904 u52 52) 56) u64 64),(R (R u56 (R Z2904 u52 52) 56) u64 64)⟩,⟨Z3868,(R (R Z7757 u28 28) u52 52),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4643 u109 109),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1109,Z5240,Z1109,Z1109⟩,⟨Z2083,Z6108,Z2083,Z2083⟩,⟨Z3326,(R Z7093 u52 52),Z3326,Z3326⟩⟩,⟨⟨Z387,(R (R Z4851 u76 76) u109 109),Z387,Z387⟩,⟨Z1373,(R (R Z5388 u90 90) u107 107),Z1373,Z1373⟩,⟨Z2465,(R Z6444 u52 52),Z2465,Z2465⟩,⟨Z3522,Z7278,Z3522,Z3522⟩⟩,⟨⟨Z652,(R Z4982 u107 107),Z652,Z652⟩,⟨Z1650,Z5536,Z1650,Z1650⟩,⟨Z2664,(R Z6746 u52 52),Z2664,Z2664⟩,⟨Z3729,Z7563,Z3729,Z3729⟩⟩,⟨⟨(R u65 Z851 65),(R Z5108 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u100 Z1862 100),(R (R Z5794 u107 107) u109 109),(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨(R u121 Z2958 121),Z6890,(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R (R Z4017 u76 76) u109 109)⟩⟩,⟨⟨⟨Z87,(R (R Z4755 u76 76) u84 84),Z87,Z87⟩,⟨(R u87 (R u71 Z1163 71) 87),(R Z5283 u107 107),(R u87 (R u71 Z1163 71) 87),(R u87 (R u71 Z1163 71) 87)⟩,⟨(R (R (R u106 Z2188 106) u110 110) u122 122),(R Z6196 u28 28),(R (R (R u106 Z2188 106) u110 110) u122 122),(R (R (R u106 Z2188 106) u110 110) u122 122)⟩,⟨Z3378,Z7141,Z3378,Z3378⟩⟩,⟨⟨Z440,(R Z4884 u76 76),Z440,Z440⟩,⟨Z1447,(R Z5422 u107 107),Z1447,Z1447⟩,⟨(R u57 Z2512 57),Z6512,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3570,Z7398,Z3570,Z3570⟩⟩,⟨⟨Z681,(R (R Z5025 u107 107) u117 117),Z681,Z681⟩,⟨(R u65 Z1700 65),(R Z5568 u117 117),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u62 Z2777 62),Z6779,(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3780,(R Z7603 u52 52),Z3780,Z3780⟩⟩,⟨⟨Z889,(R Z5143 u84 84),Z889,Z889⟩,⟨(R (R (R (R Z1921 u69 69) u103 103) u109 109) u117 117),(R (R Z5824 u109 109) u117 117),(R (R (R (R Z1921 u69 69) u103 103) u109 109) u117 117),(R (R (R (R Z1921 u69 69) u103 103) u109 109) u117 117)⟩,⟨(R u63 (R u57 Z3030 57) 63),Z6913,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩,(R Z4189 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4785 u76 76) u90 90),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u56 Z1202 56),(R (R Z5318 u90 90) u107 107),(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨(R u106 Z2280 106),Z6272,(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨Z3425,Z7201,Z3425,Z3425⟩⟩,⟨⟨Z519,(R (R Z4917 u84 84) u117 117),Z519,Z519⟩,⟨(R u126 Z1536 126),Z5458,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R Z2584 u52 52),Z6628,(R Z2584 u52 52),(R Z2584 u52 52)⟩,⟨Z3614,(R Z7449 u28 28),Z3614,Z3614⟩⟩,⟨⟨(R u7 Z719 7),(R Z5060 u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u106 (R u100 Z1749 100) 106),(R Z5626 u109 109),(R u106 (R u100 Z1749 100) 106),(R u106 (R u100 Z1749 100) 106)⟩,⟨(R u56 Z2828 56),Z6811,(R u56 Z2828 56),(R u56 Z2828 56)⟩,⟨Z3829,(R Z7696 u28 28),Z3829,Z3829⟩⟩,⟨⟨(R u87 Z961 87),(R (R Z5174 u84 84) u117 117),(R u87 Z961 87),(R u87 Z961 87)⟩,⟨Z1949,Z5956,Z1949,Z1949⟩,⟨Z3115,Z6988,Z3115,Z3115⟩,Z4363⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4603 u107 107),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1076,Z5215,Z1076,Z1076⟩,⟨(R u47 (R u7 Z1992 7) 47),Z6040,(R u47 (R u7 Z1992 7) 47),(R u47 (R u7 Z1992 7) 47)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z7055,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R (R u7 Z317 7) u23 23),(R (R Z4818 u76 76) u109 109),(R (R u7 Z317 7) u23 23),(R (R u7 Z317 7) u23 23)⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R Z5364 u90 90) u107 107),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u63 (R u47 Z2413 47) 63),Z6372,(R u63 (R u47 Z2413 47) 63),(R u63 (R u47 Z2413 47) 63)⟩,⟨Z3500,(R Z7250 u28 28),Z3500,Z3500⟩⟩,⟨⟨Z605,(R Z4958 u109 109),Z605,Z605⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5499 u117 117),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2642,Z6726,Z2642,Z2642⟩,⟨Z3665,(R Z7526 u28 28),Z3665,Z3665⟩⟩,⟨⟨(R (R Z808 u72 72) u79 79),(R Z5089 u84 84),(R (R Z808 u72 72) u79 79),(R (R Z808 u72 72) u79 79)⟩,⟨(R u100 Z1850 100),Z5733,(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨(R u57 Z2937 57),Z6870,(R u57 Z2937 57),(R u57 Z2937 57)⟩,⟨Z3876,(R (R Z7764 u28 28) u52 52),Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4715 u117 117),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1115,Z5245,Z1115,Z1115⟩,⟨(R u57 Z2100 57),Z6124,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3339,Z7100,Z3339,Z3339⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R Z4868 u76 76) u107 107) u109 109),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1388,(R (R (R Z5393 u90 90) u109 109) u117 117),Z1388,Z1388⟩,⟨(R Z2480 u64 64),Z6460,(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3530,Z7289,Z3530,Z3530⟩⟩,⟨⟨Z659,Z4989,Z659,Z659⟩,⟨Z1656,(R Z5552 u107 107),Z1656,Z1656⟩,⟨(R u100 Z2700 100),Z6751,(R u100 Z2700 100),(R u100 Z2700 100)⟩,⟨Z3737,Z7581,Z3737,Z3737⟩⟩,⟨⟨Z859,(R Z5116 u84 84),Z859,Z859⟩,⟨(R u100 Z1867 100),(R Z5800 u107 107),(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨(R u121 Z2962 121),Z6894,(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4091 u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4762 u76 76) u84 84),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u87 (R u71 Z1171 71) 87),(R (R Z5288 u109 109) u117 117),(R u87 (R u71 Z1171 71) 87),(R u87 (R u71 Z1171 71) 87)⟩,⟨(R u47 Z2200 47),Z6220,(R u47 Z2200 47),(R u47 Z2200 47)⟩,⟨Z3385,(R Z7165 u52 52),Z3385,Z3385⟩⟩,⟨⟨Z457,(R (R Z4890 u76 76) u117 117),Z457,Z457⟩,⟨(R (R Z1469 u30 30) u61 61),Z5426,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u57 Z2524 57),Z6532,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3579,Z7412,Z3579,Z3579⟩⟩,⟨⟨Z692,(R Z5031 u109 109),Z692,Z692⟩,⟨Z1706,(R Z5599 u107 107),Z1706,Z1706⟩,⟨(R u62 (R u56 Z2786 56) 62),Z6784,(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩,⟨Z3787,(R Z7628 u52 52),Z3787,Z3787⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R Z5158 u84 84) u107 107),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1925,(R (R Z5833 u109 109) u117 117),Z1925,Z1925⟩,⟨(R u57 Z3034 57),Z6920,(R u57 Z3034 57),(R u57 Z3034 57)⟩,Z4227⟩⟩,⟨⟨⟨Z269,(R (R (R Z4791 u76 76) u90 90) u109 109),Z269,Z269⟩,⟨Z1235,(R Z5322 u90 90),Z1235,Z1235⟩,⟨(R u47 Z2299 47),Z6292,(R u47 Z2299 47),(R u47 Z2299 47)⟩,⟨Z3437,Z7210,Z3437,Z3437⟩⟩,⟨⟨(R (R (R (R Z544 u67 67) u76 76) u79 79) u107 107),Z4926,(R (R (R (R Z544 u67 67) u76 76) u79 79) u107 107),(R (R (R (R Z544 u67 67) u76 76) u79 79) u107 107)⟩,⟨Z1553,(R Z5474 u107 107),Z1553,Z1553⟩,⟨Z2598,Z6652,Z2598,Z2598⟩,⟨Z3618,(R Z7481 u52 52),Z3618,Z3618⟩⟩,⟨⟨(R u47 (R u7 Z725 7) 47),(R Z5066 u84 84),(R u47 (R u7 Z725 7) 47),(R u47 (R u7 Z725 7) 47)⟩,⟨(R u106 (R u100 Z1753 100) 106),Z5632,(R u106 (R u100 Z1753 100) 106),(R u106 (R u100 Z1753 100) 106)⟩,⟨(R u63 Z2836 63),Z6823,(R u63 Z2836 63),(R u63 Z2836 63)⟩,⟨Z3835,Z7729,Z3835,Z3835⟩⟩,⟨⟨Z976,(R Z5181 u84 84),Z976,Z976⟩,⟨Z1957,Z5972,Z1957,Z1957⟩,⟨(R Z3120 u122 122),Z7003,(R Z3120 u122 122),(R Z3120 u122 122)⟩,Z4395⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4445,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z996 u28 28) u52 52),(R Z5197 u90 90),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨Z1969,(R Z5992 u28 28),Z1969,Z1969⟩,⟨(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64),(R Z7036 u52 52),(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64)⟩⟩,⟨⟨Z293,(R Z4799 u76 76),Z293,Z293⟩,⟨(R u57 Z1248 57),(R Z5333 u90 90),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u62 Z2356 62),Z6316,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3454,(R Z7217 u28 28),Z3454,Z3454⟩⟩,⟨⟨Z551,(R Z4937 u90 90),Z551,Z551⟩,⟨(R u63 Z1563 63),(R Z5481 u109 109),(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨(R Z2608 u122 122),(R Z6709 u52 52),(R Z2608 u122 122),(R Z2608 u122 122)⟩,⟨Z3635,Z7496,Z3635,Z3635⟩⟩,⟨⟨Z772,(R (R Z5073 u84 84) u90 90),Z772,Z772⟩,⟨Z1765,(R Z5718 u107 107),Z1765,Z1765⟩,⟨(R u56 Z2882 56),(R Z6837 u52 52),(R u56 Z2882 56),(R u56 Z2882 56)⟩,⟨Z3859,(R (R Z7739 u28 28) u52 52),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4623 u109 109),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1097 u30 30),(R Z5226 u107 107),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z2030,Z6060,Z2030,Z2030⟩,⟨Z3317,(R Z7080 u52 52),Z3317,Z3317⟩⟩,⟨⟨(R u7 Z339 7),(R Z4827 u76 76),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1363 u28 28),(R (R Z5369 u90 90) u117 117),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2454,Z6408,Z2454,Z2454⟩,⟨Z3509,(R Z7256 u28 28),Z3509,Z3509⟩⟩,⟨⟨Z625,Z4968,Z625,Z625⟩,⟨Z1637,(R Z5513 u109 109),Z1637,Z1637⟩,⟨Z2651,Z6735,Z2651,Z2651⟩,⟨Z3677,Z7542,Z3677,Z3677⟩⟩,⟨⟨(R u1 Z817 1),(R Z5096 u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u100 Z1855 100),Z5741,(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨(R u57 Z2946 57),(R Z6883 u52 52),(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨Z3881,(R Z7796 u52 52),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4737 u76 76),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1124,(R Z5264 u117 117),Z1124,Z1124⟩,⟨(R u106 Z2166 106),Z6168,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨Z3355,Z7112,Z3355,Z3355⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4874 u76 76) u107 107),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1393,(R Z5401 u90 90),Z1393,Z1393⟩,⟨(R (R Z2501 u110 110) u111 111),Z6480,(R (R Z2501 u110 110) u111 111),(R (R Z2501 u110 110) u111 111)⟩,⟨Z3547,Z7316,Z3547,Z3547⟩⟩,⟨⟨Z670,Z5007,Z670,Z670⟩,⟨(R u1 Z1668 1),(R Z5559 u109 109),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2738,Z6759,Z2738,Z2738⟩,⟨Z3754,(R Z7589 u28 28),Z3754,Z3754⟩⟩,⟨⟨Z875,(R Z5122 u84 84),Z875,Z875⟩,⟨Z1888,(R Z5809 u107 107),Z1888,Z1888⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6900,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,(R Z4139 u84 84)⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z4773 u76 76),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1193,Z5298,Z1193,Z1193⟩,⟨Z2249,Z6244,Z2249,Z2249⟩,⟨Z3412,Z7189,Z3412,Z3412⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z4906 u84 84),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1495,Z5436,Z1495,Z1495⟩,⟨(R u121 Z2547 121),(R Z6568 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3596,Z7428,Z3596,Z3596⟩⟩,⟨⟨(R Z703 u110 110),(R Z5038 u117 117),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R (R Z1736 u36 36) u42 42),Z5606,(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨(R u126 Z2815 126),Z6794,(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3806,Z7661,Z3806,Z3806⟩⟩,⟨⟨Z917,(R (R Z5165 u84 84) u109 109),Z917,Z917⟩,⟨Z1933,(R Z5853 u117 117),Z1933,Z1933⟩,⟨Z3071,Z6933,Z3071,Z3071⟩,(R (R Z4277 u90 90) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4529,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z1044 u23 23),(R Z5202 u90 90),(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨(R Z1975 u110 110),Z6008,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u126 Z3201 126),Z7042,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R (R Z297 u69 69) u72 72),(R (R Z4805 u76 76) u109 109),(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨(R u121 Z1276 121),(R (R Z5343 u90 90) u107 107),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u62 Z2368 62),(R Z6344 u52 52),(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3471,Z7227,Z3471,Z3471⟩⟩,⟨⟨Z559,(R (R Z4944 u90 90) u109 109),Z559,Z559⟩,⟨(R Z1574 u23 23),(R Z5486 u109 109),(R Z1574 u23 23),(R Z1574 u23 23)⟩,⟨Z2613,Z6716,Z2613,Z2613⟩,⟨Z3644,(R Z7512 u28 28),Z3644,Z3644⟩⟩,⟨⟨Z779,(R (R (R Z5079 u84 84) u90 90) u107 107),Z779,Z779⟩,⟨(R u100 Z1794 100),(R Z5723 u107 107),(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨(R (R u56 (R Z2900 u52 52) 56) u64 64),(R (R Z6846 u28 28) u52 52),(R (R u56 (R Z2900 u52 52) 56) u64 64),(R (R u56 (R Z2900 u52 52) 56) u64 64)⟩,⟨Z3863,(R (R Z7752 u28 28) u52 52),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4633 u109 109) u117 117),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1102 u30 30),(R Z5231 u117 117),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R Z2052 u36 36),Z6097,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨Z3321,Z7086,Z3321,Z3321⟩⟩,⟨⟨(R u7 Z343 7),(R Z4832 u76 76),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1369,(R (R Z5384 u90 90) u107 107),Z1369,Z1369⟩,⟨(R u47 Z2459 47),Z6428,(R u47 Z2459 47),(R u47 Z2459 47)⟩,⟨Z3517,Z7267,Z3517,Z3517⟩⟩,⟨⟨(R (R (R Z649 u69 69) u79 79) u109 109),Z4973,(R (R (R Z649 u69 69) u79 79) u109 109),(R (R (R Z649 u69 69) u79 79) u109 109)⟩,⟨Z1644,Z5519,Z1644,Z1644⟩,⟨Z2661,Z6739,Z2661,Z2661⟩,⟨Z3696,Z7557,Z3696,Z3696⟩⟩,⟨⟨(R u65 Z843 65),(R Z5102 u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u100 Z1859 100),(R (R Z5790 u107 107) u109 109),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u121 Z2955 121),Z6887,(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨Z3886,(R Z7848 u52 52),Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4751 u76 76) u84 84),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1128,(R Z5279 u107 107),Z1128,Z1128⟩,⟨(R (R (R u106 Z2185 106) u110 110) u122 122),Z6184,(R (R (R u106 Z2185 106) u110 110) u122 122),(R (R (R u106 Z2185 106) u110 110) u122 122)⟩,⟨Z3373,(R Z7126 u52 52),Z3373,Z3373⟩⟩,⟨⟨(R u65 Z428 65),(R (R (R Z4879 u76 76) u109 109) u117 117),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R Z5413 u90 90) u117 117),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R Z2506 u110 110),Z6500,(R Z2506 u110 110),(R Z2506 u110 110)⟩,⟨Z3566,Z7348,Z3566,Z3566⟩⟩,⟨⟨(R Z677 u30 30),(R Z5022 u107 107),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨(R u65 Z1689 65),(R Z5564 u109 109),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2744 u61 61),Z6764,(R Z2744 u61 61),(R Z2744 u61 61)⟩,⟨Z3775,(R Z7593 u28 28),Z3775,Z3775⟩⟩,⟨⟨Z884,(R (R Z5140 u84 84) u109 109),Z884,Z884⟩,⟨Z1897,(R (R Z5819 u109 109) u117 117),Z1897,Z1897⟩,⟨(R u57 Z3021 57),Z6909,(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R Z4163 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4778 u76 76),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1199,(R Z5308 u117 117),Z1199,Z1199⟩,⟨(R (R Z2266 u36 36) u42 42),Z6260,(R (R Z2266 u36 36) u42 42),(R (R Z2266 u36 36) u42 42)⟩,⟨Z3420,Z7197,Z3420,Z3420⟩⟩,⟨⟨Z514,(R (R Z4913 u84 84) u109 109),Z514,Z514⟩,⟨Z1499,(R Z5455 u107 107),Z1499,Z1499⟩,⟨Z2570,Z6584,Z2570,Z2570⟩,⟨Z3611,(R Z7445 u28 28),Z3611,Z3611⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z5057 u84 84) u90 90),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u106 Z1743 106),(R Z5620 u107 107),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2825,Z6802,Z2825,Z2825⟩,⟨Z3826,(R Z7692 u28 28),Z3826,Z3826⟩⟩,⟨⟨(R Z942 u23 23),(R (R Z5170 u84 84) u109 109),(R Z942 u23 23),(R Z942 u23 23)⟩,⟨Z1939,Z5890,Z1939,Z1939⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),Z6976,(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩,Z4317⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4589 u107 107) u109 109),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1054,Z5211,Z1054,Z1054⟩,⟨(R u47 (R u7 Z1986 7) 47),Z6028,(R u47 (R u7 Z1986 7) 47),(R u47 (R u7 Z1986 7) 47)⟩,⟨(R u63 (R u47 Z3228 47) 63),Z7049,(R u63 (R u47 Z3228 47) 63),(R u63 (R u47 Z3228 47) 63)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4809 u76 76) u117 117),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1282 u90 90),(R Z5347 u90 90),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u63 (R u47 Z2407 47) 63),Z6360,(R u63 (R u47 Z2407 47) 63),(R u63 (R u47 Z2407 47) 63)⟩,⟨Z3489,Z7243,Z3489,Z3489⟩⟩,⟨⟨(R Z569 u28 28),Z4953,(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R (R Z1602 u79 79) u127 127),Z5492,(R (R Z1602 u79 79) u127 127),(R (R Z1602 u79 79) u127 127)⟩,⟨(R Z2635 u52 52),Z6720,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3651,(R Z7520 u52 52),Z3651,Z3651⟩⟩,⟨⟨Z800,(R (R Z5083 u84 84) u90 90),Z800,Z800⟩,⟨(R u100 Z1847 100),(R (R Z5728 u109 109) u117 117),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u57 Z2933 57),Z6858,(R u57 Z2933 57),(R u57 Z2933 57)⟩,⟨Z3873,(R Z7759 u28 28),Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4649,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1112,Z5241,Z1112,Z1112⟩,⟨(R u57 Z2095 57),Z6112,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3333,Z7096,Z3333,Z3333⟩⟩,⟨⟨(R u1 Z389 1),(R Z4853 u76 76),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1375,(R (R Z5390 u90 90) u109 109),Z1375,Z1375⟩,⟨Z2467,Z6448,Z2467,Z2467⟩,⟨Z3524,Z7279,Z3524,Z3524⟩⟩,⟨⟨Z653,(R Z4983 u109 109),Z653,Z653⟩,⟨Z1652,(R Z5538 u117 117),Z1652,Z1652⟩,⟨Z2665,Z6748,Z2665,Z2665⟩,⟨Z3732,(R Z7566 u52 52),Z3732,Z3732⟩⟩,⟨⟨(R u65 Z853 65),(R Z5109 u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u100 Z1863 100),(R Z5796 u107 107),(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨(R u121 Z2959 121),(R Z6891 u28 28),(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R (R Z4035 u76 76) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z4759 u76 76) u84 84) u107 107),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u87 (R u71 Z1165 71) 87),(R Z5285 u109 109),(R u87 (R u71 Z1165 71) 87),(R u87 (R u71 Z1165 71) 87)⟩,⟨(R u47 Z2194 47),Z6200,(R u47 Z2194 47),(R u47 Z2194 47)⟩,⟨Z3380,Z7153,Z3380,Z3380⟩⟩,⟨⟨Z443,(R (R Z4885 u76 76) u117 117),Z443,Z443⟩,⟨Z1458,(R Z5423 u109 109),Z1458,Z1458⟩,⟨(R u57 Z2515 57),Z6513,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3572,Z7400,Z3572,Z3572⟩⟩,⟨⟨Z683,(R Z5027 u107 107),Z683,Z683⟩,⟨(R u65 Z1701 65),Z5570,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u62 Z2780 62),Z6780,(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3783,Z7613,Z3783,Z3783⟩⟩,⟨⟨Z897,(R (R Z5144 u84 84) u117 117),Z897,Z897⟩,⟨(R (R (R Z1922 u69 69) u109 109) u117 117),(R Z5826 u109 109),(R (R (R Z1922 u69 69) u109 109) u117 117),(R (R (R Z1922 u69 69) u109 109) u117 117)⟩,⟨(R u63 (R u57 Z3031 57) 63),Z6916,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩,(R Z4191 u90 90)⟩⟩,⟨⟨⟨Z247,(R (R Z4786 u76 76) u90 90),Z247,Z247⟩,⟨(R Z1203 u23 23),(R (R Z5319 u90 90) u109 109),(R Z1203 u23 23),(R Z1203 u23 23)⟩,⟨(R u106 (R u100 Z2282 100) 106),Z6276,(R u106 (R u100 Z2282 100) 106),(R u106 (R u100 Z2282 100) 106)⟩,⟨Z3427,Z7202,Z3427,Z3427⟩⟩,⟨⟨(R (R (R Z540 u67 67) u76 76) u79 79),(R Z4921 u90 90),(R (R (R Z540 u67 67) u76 76) u79 79),(R (R (R Z540 u67 67) u76 76) u79 79)⟩,⟨(R u126 Z1541 126),(R Z5460 u117 117),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2585,Z6632,Z2585,Z2585⟩,⟨Z3615,(R (R Z7451 u28 28) u52 52),Z3615,Z3615⟩⟩,⟨⟨(R u47 (R u7 Z720 7) 47),(R Z5062 u84 84),(R u47 (R u7 Z720 7) 47),(R u47 (R u7 Z720 7) 47)⟩,⟨(R u100 Z1750 100),(R Z5627 u109 109),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u63 (R u56 Z2830 56) 63),Z6814,(R u63 (R u56 Z2830 56) 63),(R u63 (R u56 Z2830 56) 63)⟩,⟨Z3830,Z7700,Z3830,Z3830⟩⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R Z5176 u84 84),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨Z1951,Z5960,Z1951,Z1951⟩,⟨Z3117,Z6991,Z3117,Z3117⟩,Z4371⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4607 u107 107) u117 117),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1077,Z5216,Z1077,Z1077⟩,⟨(R u7 Z1993 7),Z6044,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 Z3302 126),Z7068,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4819 u76 76),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1312 u28 28),(R (R Z5365 u90 90) u109 109),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u63 (R u47 Z2415 47) 63),Z6380,(R u63 (R u47 Z2415 47) 63),(R u63 (R u47 Z2415 47) 63)⟩,⟨Z3501,(R Z7251 u28 28),Z3501,Z3501⟩⟩,⟨⟨Z609,Z4959,Z609,Z609⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5501,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2644,Z6731,Z2644,Z2644⟩,⟨Z3666,(R Z7527 u28 28),Z3666,Z3666⟩⟩,⟨⟨(R (R (R Z809 u72 72) u76 76) u79 79),(R Z5091 u84 84),(R (R (R Z809 u72 72) u76 76) u79 79),(R (R (R Z809 u72 72) u76 76) u79 79)⟩,⟨(R u100 Z1851 100),(R Z5734 u117 117),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u57 Z2939 57),Z6874,(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨Z3877,(R Z7765 u28 28),Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4733 u76 76) u84 84),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1118,(R Z5259 u107 107),Z1118,Z1118⟩,⟨(R u57 Z2102 57),Z6128,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3341,Z7102,Z3341,Z3341⟩⟩,⟨⟨(R u1 Z404 1),(R (R Z4869 u76 76) u107 107),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1389,(R (R Z5395 u90 90) u109 109),Z1389,Z1389⟩,⟨Z2497,Z6464,Z2497,Z2497⟩,⟨Z3531,(R Z7292 u52 52),Z3531,Z3531⟩⟩,⟨⟨Z661,(R Z5003 u107 107),Z661,Z661⟩,⟨Z1658,(R Z5553 u107 107),Z1658,Z1658⟩,⟨(R u100 Z2706 100),Z6752,(R u100 Z2706 100),(R u100 Z2706 100)⟩,⟨Z3738,Z7583,Z3738,Z3738⟩⟩,⟨⟨Z864,(R (R Z5118 u84 84) u107 107),Z864,Z864⟩,⟨(R u100 Z1869 100),(R Z5802 u107 107),(R u100 Z1869 100),(R u100 Z1869 100)⟩,⟨(R u121 Z2963 121),Z6895,(R u121 Z2963 121),(R u121 Z2963 121)⟩,Z4097⟩⟩,⟨⟨⟨Z141,(R (R (R Z4764 u76 76) u84 84) u117 117),Z141,Z141⟩,⟨(R u87 (R u71 Z1172 71) 87),(R Z5290 u109 109),(R u87 (R u71 Z1172 71) 87),(R u87 (R u71 Z1172 71) 87)⟩,⟨(R u47 Z2202 47),(R Z6228 u52 52),(R u47 Z2202 47),(R u47 Z2202 47)⟩,⟨Z3386,(R Z7168 u52 52),Z3386,Z3386⟩⟩,⟨⟨(R Z462 u42 42),(R (R Z4894 u76 76) u117 117),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5427 u117 117),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u57 Z2525 57),(R Z6536 u28 28),(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3589,(R Z7413 u28 28),Z3589,Z3589⟩⟩,⟨⟨Z695,(R (R Z5032 u109 109) u117 117),Z695,Z695⟩,⟨Z1712,(R Z5600 u109 109),Z1712,Z1712⟩,⟨(R u62 (R u56 Z2787 56) 62),Z6788,(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩,⟨Z3789,Z7629,Z3789,Z3789⟩⟩,⟨⟨(R Z913 u84 84),(R (R Z5159 u84 84) u107 107),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1926,Z5838,Z1926,Z1926⟩,⟨(R u121 Z3046 121),Z6923,(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R Z4239 u117 117)⟩⟩,⟨⟨⟨Z270,(R (R Z4792 u76 76) u90 90),Z270,Z270⟩,⟨(R u57 Z1239 57),(R (R Z5323 u90 90) u117 117),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u47 Z2306 47),Z6296,(R u47 Z2306 47),(R u47 Z2306 47)⟩,⟨Z3443,Z7211,Z3443,Z3443⟩⟩,⟨⟨(R (R (R Z545 u67 67) u79 79) u107 107),(R Z4929 u109 109),(R (R (R Z545 u67 67) u79 79) u107 107),(R (R (R Z545 u67 67) u79 79) u107 107)⟩,⟨Z1554,(R Z5475 u107 107),Z1554,Z1554⟩,⟨Z2599,Z6656,Z2599,Z2599⟩,⟨Z3619,Z7485,Z3619,Z3619⟩⟩,⟨⟨Z758,(R Z5067 u84 84),Z758,Z758⟩,⟨(R u106 Z1755 106),(R Z5634 u117 117),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u63 Z2839 63),Z6825,(R u63 Z2839 63),(R u63 Z2839 63)⟩,⟨Z3837,(R Z7732 u52 52),Z3837,Z3837⟩⟩,⟨⟨Z982,(R (R Z5183 u84 84) u117 117),Z982,Z982⟩,⟨Z1960,Z5976,Z1960,Z1960⟩,⟨(R Z3121 u122 122),Z7015,(R Z3121 u122 122),(R Z3121 u122 122)⟩,Z4415⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33291 ok33291)
