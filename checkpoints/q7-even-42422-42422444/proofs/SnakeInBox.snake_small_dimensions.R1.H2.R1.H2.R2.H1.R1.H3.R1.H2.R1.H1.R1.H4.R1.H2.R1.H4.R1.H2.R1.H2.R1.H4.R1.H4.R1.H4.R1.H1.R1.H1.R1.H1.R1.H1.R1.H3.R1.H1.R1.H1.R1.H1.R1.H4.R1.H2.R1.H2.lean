import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s33801 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 116557292929048) (lf 7969759141945038684196) (lf 90117)) (node (lf 125355869642914) (lf 981886979388424232) (lf 125355869642914) (lf 125355869642914)) (node (lf 1843407) (lf 1130485978969063432) (lf 1843407) (lf 1843407)) (node (lf 9224480056518695862450) (lf 972878683709308936) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 106507) (lf 16644104312) (lf 108864000032838) (lf 106507)) (node (lf 97318390243469) (lf 981879283881033772) (lf 97318390243469) (lf 97318390243469)) (node (lf 136354476007636) (lf 1130525562327777302) (lf 136354476007636) (lf 136354476007636)) (node (lf 3162371) (lf 7305658327697637818380) (lf 3162371) (lf 3162371))) (node (node (lf 12013723795) (lf 12885426200) (lf 12013723795) (lf 12013723795)) (node (lf 12685107355) (lf 126459138850916) (lf 12685107355) (lf 12685107355)) (node (lf 1585320401457348640) (lf 138000118644778) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3260715) (lf 8191147083631627206676) (lf 3260715) (lf 3260715))) (node (node (lf 15944730714125) (lf 136349911810076) (lf 15944730714125) (lf 15944730714125)) (node (lf 125357547602052) (lf 1035947767908483144) (lf 125357547602052) (lf 125357547602052)) (node (lf 61030076604459) (lf 6493929528659879837704) (lf 61030076604459) (lf 61030076604459)) (node (lf 3440993) (lf 7453376400973216923670) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1597575) (lf 1026906483658555403) (lf 972867686445547556) (lf 1597575)) (node (lf 95668720124038) (lf 1035944469373550632) (lf 95668720124038) (lf 95668720124038)) (node (lf 102762974726248130400632852) (lf 1130525561388253192) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 7986798647) (lf 972852293282758664) (lf 7986798647) (lf 7986798647))) (node (node (lf 702640716170477700) (lf 125351037042699) (lf 999906876395864132) (lf 702640716170477700)) (node (lf 7449468971) (lf 15301640246) (lf 7449468971) (lf 7449468971)) (node (lf 122610245001371) (lf 137999715434528) (lf 122610245001371) (lf 122610245001371)) (node (lf 3260681) (lf 7453376395475658784780) (lf 3260681) (lf 3260681))) (node (node (lf 116558232961156) (lf 119852807815192) (lf 116558232961156) (lf 116558232961156)) (node (lf 17114341563) (lf 7114129462) (lf 17114341563) (lf 17114341563)) (node (lf 15504007331) (lf 16443179112) (lf 15504007331) (lf 15504007331)) (node (lf 3522871) (lf 909808495569223700) (lf 3522871) (lf 3522871))) (node (node (lf 990895282651873428) (lf 1026906483658915868) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 40136939708425) (lf 136347495776328) (lf 40136939708425) (lf 40136939708425)) (node (lf 69826438324327) (lf 693629116385280008) (lf 69826438324327) (lf 69826438324327)) (node (lf 3391851) (lf 828753601236353050) (lf 3391851) (lf 3391851)))) (node (node (node (lf 4630683653) (lf 126450682626059) (lf 7305793449980110340134) (lf 4630683653)) (node (lf 10920940892388331929608) (lf 102266124582956) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 6376071191) (lf 1130512367516958732) (lf 6376071191) (lf 6376071191)) (node (lf 136905573990584) (lf 666609717644263436) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 1433739) (lf 123152416636939) (lf 1433739) (lf 1433739)) (node (lf 91880723694654925561987088) (lf 123158187999296) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 761885) (lf 1130494776941264932) (lf 761885) (lf 761885)) (node (lf 3162391) (lf 675621314945531924) (lf 3162391) (lf 3162391))) (node (node (lf 48929945346057) (lf 1144034160575987736) (lf 48929945346057) (lf 48929945346057)) (node (lf 12953559225) (lf 1008908577555415098) (lf 12953559225) (lf 12953559225)) (node (lf 1099004218327990436) (lf 1130534361910591562) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3227975) (lf 82470351667222) (lf 3227975) (lf 3227975))) (node (node (lf 1826975) (lf 8486511165991677591580) (lf 1826975) (lf 1826975)) (node (lf 7181393995) (lf 8412724223781565628506) (lf 7181393995) (lf 7181393995)) (node (lf 1958065) (lf 7305649318299359805448) (lf 1958065) (lf 1958065)) (node (lf 3424633) (lf 101166210138144) (lf 3424633) (lf 3424633)))) (node (node (node (lf 1122439) (lf 589835) (lf 891806191687614506) (lf 1122439)) (node (lf 1417261) (lf 864785691287486508) (lf 1417261) (lf 1417261)) (node (lf 8120901705) (lf 1130525562193559572) (lf 8120901705) (lf 8120901705)) (node (lf 2007261) (lf 738667307118886924) (lf 2007261) (lf 2007261))) (node (node (lf 9731940489) (lf 1026906483658555416) (lf 9731940489) (lf 9731940489)) (node (lf 1396180759362289702) (lf 125358553464916) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 140202833862875) (lf 134702523793446) (lf 140202833862875) (lf 140202833862875)) (node (lf 3178785) (lf 972858889278324756) (lf 3178785) (lf 3178785))) (node (node (lf 102815008792731) (lf 1035913683047612444) (lf 102815008792731) (lf 102815008792731)) (node (lf 14161600707) (lf 8043735284817523802176) (lf 14161600707) (lf 14161600707)) (node (lf 1108012517094375590) (lf 5682263782215928414216) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3490133) (lf 6494019608349008805910) (lf 3490133) (lf 3490133))) (node (node (lf 11208532131) (lf 1144008871808172072) (lf 11208532131) (lf 11208532131)) (node (lf 5302214727) (lf 1144037459111002208) (lf 5302214727) (lf 5302214727)) (node (lf 111830139851395718072385586) (lf 7231889363602151653384) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (node (lf 3408255) (lf 909835981346619424) (lf 3408255) (lf 3408255))))) (node (node (node (node (lf 286739) (lf 126452897726488) (lf 7969786163542802956324) (lf 286739)) (node (lf 125355869642884) (lf 1144016568389681192) (lf 125355869642884) (lf 125355869642884)) (node (lf 696403) (lf 1130494775062216712) (lf 696403) (lf 696403)) (node (lf 2040053) (lf 7453367386077380771848) (lf 2040053) (lf 2040053))) (node (node (lf 1155211) (lf 17046790270) (lf 111063023288394) (lf 1155211)) (node (lf 130303739076749) (lf 9371954890327439704108) (lf 130303739076749) (lf 130303739076749)) (node (lf 1794139) (lf 1130493676758532122) (lf 1794139) (lf 1794139)) (node (lf 3227907) (lf 7453250294686092181516) (lf 3227907) (lf 3227907))) (node (node (lf 7748434236364146507923) (lf 15033171992) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12550824091) (lf 15435907174) (lf 12550824091) (lf 12550824091)) (node (lf 15101321433) (lf 1130525564072607792) (lf 15101321433) (lf 15101321433)) (node (lf 3457325) (lf 909828289731313684) (lf 3457325) (lf 3457325))) (node (node (lf 85837127537679366701088780) (lf 1026906483658768412) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1630279) (lf 1026943867054456904) (lf 1630279) (lf 1630279)) (node (lf 109412288167125515646877738) (lf 7453160220494521352200) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3375461) (lf 7969903249436533407766) (lf 3375461) (lf 3375461)))) (node (node (node (lf 1335443) (lf 85769020735499) (lf 828759099599880230) (lf 1335443)) (node (lf 1035923583015338118) (lf 119853881704488) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 119311307530437) (lf 1130485979237498892) (lf 119311307530437) (lf 119311307530437)) (node (lf 17114783975) (lf 5682263784414951669772) (lf 17114783975) (lf 17114783975))) (node (node (lf 385041) (lf 981901276059746388) (lf 8781623065464292442182) (lf 385041)) (node (lf 1450159) (lf 17046683702) (lf 1450159) (lf 1450159)) (node (lf 9224362949183415074970) (lf 16443179040) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3195149) (lf 8781559983183671934988) (lf 3195149) (lf 3195149))) (node (node (lf 3691192343) (lf 7114129432) (lf 3691192343) (lf 3691192343)) (node (lf 17114292383) (lf 1008922871206674486) (lf 17114292383) (lf 17114292383)) (node (lf 57731139264581) (lf 1103500669115629636) (lf 57731139264581) (lf 57731139264581)) (node (lf 3473723) (lf 999880488116797460) (lf 3473723) (lf 3473723))) (node (node (lf 1302559) (lf 1144000075715379228) (lf 1302559) (lf 1302559)) (node (lf 57730333745221) (lf 8412697198885266473044) (lf 57730333745221) (lf 57730333745221)) (node (lf 13503584176538450182222) (lf 101164196823048) (lf 13503584176538450182222) (lf 13503584176538450182222)) (node (lf 3285391) (lf 972878684917268506) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13221568645) (lf 11543085067) (lf 8191246172719034187814) (lf 13221568645)) (node (lf 58827831877675) (lf 119858310889516) (lf 58827831877675) (lf 58827831877675)) (node (lf 7986536471) (lf 1130525561656688652) (lf 7986536471) (lf 7986536471)) (node (lf 1007707) (lf 6272568601973985820684) (lf 1007707) (lf 1007707))) (node (node (lf 1695879) (lf 1117018061242564708) (lf 1695879) (lf 1695879)) (node (lf 11879702701) (lf 136352327729216) (lf 11879702701) (lf 11879702701)) (node (lf 15101305045) (lf 138001058660388) (lf 15101305045) (lf 15101305045)) (node (lf 3424537) (lf 7305604288900155785236) (lf 3424537) (lf 3424537))) (node (node (lf 48930482233353) (lf 1144039658134208536) (lf 48930482233353) (lf 48930482233353)) (node (lf 106115490054320) (lf 981886980462428218) (lf 106115490054320) (lf 106115490054320)) (node (lf 65428391796839) (lf 5534653800828964536328) (lf 65428391796839) (lf 65428391796839)) (node (lf 3457353) (lf 828752501456273430) (lf 3457353) (lf 3457353))) (node (node (lf 53330676293661) (lf 1026906484061798428) (lf 53330676293661) (lf 53330676293661)) (node (lf 113263322349706) (lf 1026940568922259546) (lf 113263322349706) (lf 113263322349706)) (node (lf 958563) (lf 6272640657369000624136) (lf 958563) (lf 958563)) (node (lf 3539321) (lf 891806189405683744) (lf 3539321) (lf 3539321)))) (node (node (node (lf 1122313) (lf 14228217940) (lf 101166881767472) (lf 1122313)) (node (lf 26941055082509) (lf 864785693569187884) (lf 26941055082509) (lf 26941055082509)) (node (lf 66526963769429) (lf 1130493676490096662) (lf 66526963769429) (lf 66526963769429)) (node (lf 1810621) (lf 891789696731185164) (lf 1810621) (lf 1810621))) (node (node (lf 1187977) (lf 94560953106456) (lf 1187977) (lf 1187977)) (node (lf 16644571321) (lf 139652204838996) (lf 16644571321) (lf 16644571321)) (node (lf 140202699612367) (lf 1130512369261789222) (lf 140202699612367) (lf 140202699612367)) (node (lf 3293473) (lf 6493992585651732906004) (lf 3293473) (lf 3293473))) (node (node (lf 120409073885339) (lf 774704902646890524) (lf 120409073885339) (lf 120409073885339)) (node (lf 1613893) (lf 8265123235300205346880) (lf 1613893) (lf 1613893)) (node (lf 57731273498697) (lf 828743704423596040) (lf 57731273498697) (lf 57731273498697)) (node (lf 3424599) (lf 7305703369191469744150) (lf 3424599) (lf 3424599))) (node (node (lf 11476983971) (lf 589864) (lf 11476983971) (lf 11476983971)) (node (lf 7449731143) (lf 1144039658134257764) (lf 7449731143) (lf 7449731143)) (node (lf 2007251) (lf 8191120055436793167880) (lf 2007251) (lf 2007251)) (node (lf 3539327) (lf 999910174259494944) (lf 3539327) (lf 3539327))))) (node (node (node (node (lf 1106053) (lf 85770966990876) (lf 891813892295540772) (lf 1106053)) (node (lf 56628540153895) (lf 123151745351720) (lf 56628540153895) (lf 56628540153895)) (node (lf 14295916739) (lf 138001058430984) (lf 14295916739) (lf 14295916739)) (node (lf 8523817079) (lf 7453376393276635529224) (lf 8523817079) (lf 8523817079))) (node (node (lf 1155085) (lf 139646432886795) (lf 122058139566174) (lf 1155085)) (node (lf 8707709976289488486540) (lf 1116987273641803820) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 104576584825608357357961242) (lf 134702523695130) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3318163) (lf 7969786150348663422988) (lf 3318163) (lf 3318163))) (node (node (lf 83418980732527781374738436) (lf 16643981336) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12685107373) (lf 139654620758136) (lf 12685107373) (lf 12685107373)) (node (lf 6913040483) (lf 134703463465030) (lf 6913040483) (lf 6913040483)) (node (lf 3211569) (lf 7305793440084505690132) (lf 3211569) (lf 3211569))) (node (node (lf 10478164982626875768844) (lf 864776895194464284) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 98531217785703672605851654) (lf 1144037459110920264) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7315742765) (lf 8781325793804024987656) (lf 7315742765) (lf 7315742765)) (node (lf 3506533) (lf 999881587628425238) (lf 3506533) (lf 3506533)))) (node (node (node (lf 1089541) (lf 327691) (lf 792724800862027814) (lf 1089541)) (node (lf 26940786663433) (lf 1144037459110920232) (lf 26940786663433) (lf 26940786663433)) (node (lf 119311307415701) (lf 1130493675819008012) (lf 119311307415701) (lf 119311307415701)) (node (lf 13872496543863466164312) (lf 6272559594774731063308) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 647215) (lf 1144030862041055243) (lf 999910174930747466) (lf 647215)) (node (lf 16040452267) (lf 123157785346106) (lf 16040452267) (lf 16040452267)) (node (lf 6241869909) (lf 111058526748704) (lf 6241869909) (lf 6241869909)) (node (lf 3162383) (lf 6124994653782087483412) (lf 3162383) (lf 3162383))) (node (node (lf 86871553228934) (lf 1008922871206674456) (lf 86871553228934) (lf 86871553228934)) (node (lf 1144019870952046750) (lf 1117012562409111606) (lf 1144019870952046750) (lf 1144019870952046750)) (node (lf 107598678076773038304280644) (lf 1103500669249847366) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3375425) (lf 7969687076654419230742) (lf 3375425) (lf 3375425))) (node (node (lf 2080595991) (lf 954848890023739420) (lf 2080595991) (lf 2080595991)) (node (lf 12101532535098123534404) (lf 1008922871877861460) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 17114718439) (lf 972852292208558088) (lf 17114718439) (lf 17114718439)) (node (lf 3359091) (lf 747687700647411744) (lf 3359091) (lf 3359091)))) (node (node (node (lf 11074183301) (lf 1116987274916986924) (lf 972868785957175334) (lf 11074183301)) (node (lf 90068884532267570048622602) (lf 11543593004) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1777753) (lf 1130488178797658132) (lf 1777753) (lf 1777753)) (node (lf 2056379) (lf 7969669056758351577100) (lf 2056379) (lf 2056379))) (node (node (lf 7600842271574581133446) (lf 139646433312779) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 11879686289) (lf 15033172040) (lf 11879686289) (lf 11879686289)) (node (lf 1826911) (lf 1130514568150859812) (lf 1826911) (lf 1826911)) (node (lf 3195163) (lf 693635713455046676) (lf 3195163) (lf 3195163))) (node (node (lf 1269787) (lf 139646433312792) (lf 1269787) (lf 1269787)) (node (lf 5033746499) (lf 954868679756546112) (lf 5033746499) (lf 5033746499)) (node (lf 61029808136231) (lf 6124949611188743929864) (lf 61029808136231) (lf 61029808136231)) (node (lf 3391821) (lf 7969732112650693017622) (lf 3391821) (lf 3391821))) (node (node (lf 87046200935750735069642768) (lf 837764092583575592) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 5033730061) (lf 9371981937213971415130) (lf 5033730061) (lf 5033730061)) (node (lf 974947) (lf 7305658325498614562824) (lf 974947) (lf 974947)) (node (lf 3391869) (lf 111063023042592) (lf 3391869) (lf 3391869)))) (node (node (node (lf 79791760605864921497911300) (lf 15033524320) (lf 1071953475720249392) (lf 79791760605864921497911300)) (node (lf 11068532857727317475340) (lf 1116987273641525292) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 66526426865689) (lf 134702523662358) (lf 66526426865689) (lf 66526426865689)) (node (lf 14093884496544902529118) (lf 76972793528332) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1812111379) (lf 837764092583575576) (lf 1812111379) (lf 1812111379)) (node (lf 16644571321) (lf 14630600794) (lf 16644571321) (lf 16644571321)) (node (lf 1144037465621479582) (lf 137999850209318) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3227943) (lf 7969732111551181389844) (lf 3227943) (lf 3227943))) (node (node (lf 8043492070650799079562) (lf 105563585773596) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 6778593349) (lf 1008922871206674504) (lf 6778593349) (lf 6778593349)) (node (lf 57731273269289) (lf 7969660047360073564168) (lf 57731273269289) (lf 57731273269289)) (node (lf 3440987) (lf 909828289865531414) (lf 3440987) (lf 3440987))) (node (node (lf 15235113123) (lf 15301640232) (lf 15235113123) (lf 15235113123)) (node (lf 1827023) (lf 137998776573974) (lf 1827023) (lf 1827023)) (node (lf 2023635) (lf 7305703361494888349704) (lf 2023635) (lf 2023635)) (node (lf 2684551179) (lf 6494001601647080685604) (lf 2684551179) (lf 2684551179))))) (node (node (node (node (lf 1597573) (lf 85770967253020) (lf 882795693897973796) (lf 1597573)) (node (lf 88859811084653856798556166) (lf 139646433034280) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 981901281160872082) (lf 1130512367248523272) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 8523800679) (lf 8781541966586139164680) (lf 8523800679) (lf 8523800679))) (node (node (lf 80999653353768227677749252) (lf 1144016568389681163) (lf 891820485338775620) (lf 80999653353768227677749252)) (node (lf 3288719403) (lf 589878) (lf 3288719403) (lf 3288719403)) (node (lf 122610379350171) (lf 1130514567479771162) (lf 122610379350171) (lf 122610379350171)) (node (lf 3383707) (lf 972878683977744396) (lf 3383707) (lf 3383707))) (node (node (lf 117108525670533) (lf 1116994970222805016) (lf 117108525670533) (lf 117108525670533)) (node (lf 12684992669) (lf 119852807815222) (lf 12684992669) (lf 12684992669)) (node (lf 15504023779) (lf 134704671424600) (lf 15504023779) (lf 15504023779)) (node (lf 3359031) (lf 8191246162823429537812) (lf 3359031) (lf 3359031))) (node (node (lf 103914386186381) (lf 9150449837458353291292) (lf 103914386186381) (lf 103914386186381)) (node (lf 126457663250566) (lf 1144039658134208584) (lf 126457663250566) (lf 126457663250566)) (node (lf 1941733) (lf 7231817306008113594376) (lf 1941733) (lf 1941733)) (node (lf 3457383) (lf 891797393312579610) (lf 3457383) (lf 3457383)))) (node (node (node (lf 4630585349) (lf 123151745089547) (lf 972878685722574886) (lf 4630585349)) (node (lf 57727649128485) (lf 136347495776296) (lf 57727649128485) (lf 57727649128485)) (node (lf 9002984002601856041108) (lf 134702523580428) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 136905775325369) (lf 7305577262904345001996) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1302673) (lf 119853881704459) (lf 1302673) (lf 1302673)) (node (lf 1450033) (lf 136351925076026) (lf 1450033) (lf 1450033)) (node (lf 794717) (lf 138003608223776) (lf 794717) (lf 794717)) (node (lf 3293455) (lf 7305586274501646270484) (lf 3293455) (lf 3293455))) (node (node (lf 13745439023113) (lf 1026940568519524376) (lf 13745439023113) (lf 13745439023113)) (node (lf 21475369008) (lf 136347495776310) (lf 21475369008) (lf 21475369008)) (node (lf 125909316706469) (lf 1103512763877933126) (lf 125909316706469) (lf 125909316706469)) (node (lf 3506497) (lf 101165136347158) (lf 3506497) (lf 3506497))) (node (node (lf 1302683) (lf 981870487788011548) (lf 1302683) (lf 1302683)) (node (lf 12101532535098123517960) (lf 9150621005030519259220) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 17114718383) (lf 6272631650169745866760) (lf 17114718383) (lf 17114718383)) (node (lf 3506547) (lf 972867685371379744) (lf 3506547) (lf 3506547)))) (node (node (node (lf 73735) (lf 12483387450) (lf 792726999885283370) (lf 73735)) (node (lf 783720904639398026) (lf 954857684640120876) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 5973385241) (lf 1130496974890811412) (lf 5973385241) (lf 5973385241)) (node (lf 2056429) (lf 7231817308207136849932) (lf 2056429) (lf 2056429))) (node (node (lf 3288473613) (lf 85766739034136) (lf 3288473613) (lf 3288473613)) (node (lf 3959873587) (lf 16643981384) (lf 3959873587) (lf 3959873587)) (node (lf 8523604059) (lf 1103512761596231716) (lf 8523604059) (lf 8523604059)) (node (lf 3440925) (lf 101165002129428) (lf 3440925) (lf 3440925))) (node (node (lf 85232590831888008332066826) (lf 85766739132444) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 13624713411) (lf 1035933474257174592) (lf 13624713411) (lf 13624713411)) (node (lf 131407143297191) (lf 7453115184498247565320) (lf 131407143297191) (lf 131407143297191)) (node (lf 3375445) (lf 7305658333195195957270) (lf 3375445) (lf 3375445))) (node (node (lf 1335331) (lf 1026915279751708712) (lf 1335331) (lf 1335331)) (node (lf 1495254456089526284) (lf 1026943867457142880) (lf 1495254456089526284) (lf 1495254456089526284)) (node (lf 1007699) (lf 747672311913824264) (lf 1007699) (lf 1007699)) (node (lf 3506557) (lf 891820483057057824) (lf 3506557) (lf 3506557)))) (node (node (node (lf 79174032212100) (lf 868359) (lf 107764488405060) (lf 79174032212100)) (node (lf 130304007577771) (lf 9150539918246993887276) (lf 130304007577771) (lf 130304007577771)) (node (lf 66526426767385) (lf 1103490770423824406) (lf 66526426767385) (lf 66526426767385)) (node (lf 17114783983) (lf 7969732107153134878732) (lf 17114783983) (lf 17114783983))) (node (node (lf 10403094675) (lf 1035922479140667416) (lf 10403094675) (lf 10403094675)) (node (lf 1414197357163462682) (lf 126458870415456) (lf 1414197357163462682) (lf 1414197357163462682)) (node (lf 1843297) (lf 138001058709546) (lf 1843297) (lf 1843297)) (node (lf 3457321) (lf 747678908983590932) (lf 3457321) (lf 3457321))) (node (node (lf 1286173) (lf 123155772080156) (lf 1286173) (lf 1286173)) (node (lf 125908377182403) (lf 1117009263874179144) (lf 125908377182403) (lf 125908377182403)) (node (lf 66527500509225) (lf 675614713043927048) (lf 66527500509225) (lf 66527500509225)) (node (lf 3162463) (lf 7305793441184017317910) (lf 3162463) (lf 3162463))) (node (node (lf 10773096719422698307588) (lf 17046683688) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 16040714443) (lf 1103463281693196296) (lf 16040714443) (lf 16040714443)) (node (lf 2056371) (lf 8781442887394336833544) (lf 2056371) (lf 2056371)) (node (lf 1105944) (lf 7969741127546529169444) (lf 1105944) (lf 1105944)))))) (node (node (node (node (node (lf 155653) (lf 116553869885451) (lf 765702103586127908) (lf 155653)) (node (lf 1026915284114751620) (lf 1035930175722176552) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1843345) (lf 1130488177992351752) (lf 1843345) (lf 1843345)) (node (lf 991349) (lf 999900281473581064) (lf 991349) (lf 991349))) (node (node (lf 221195) (lf 16643981323) (lf 1071965575314260038) (lf 221195)) (node (lf 103915728511117) (lf 9371927868729675431980) (lf 103915728511117) (lf 103915728511117)) (node (lf 16644776148) (lf 137998776467478) (lf 16644776148) (lf 16644776148)) (node (lf 3187075) (lf 7453232280287582666764) (lf 3187075) (lf 3187075))) (node (node (lf 14161207443) (lf 589848) (lf 14161207443) (lf 14161207443)) (node (lf 103916399648923) (lf 15301689444) (lf 103916399648923) (lf 103916399648923)) (node (lf 1585320401457315872) (lf 1130534359763107882) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3309867) (lf 792714905257377812) (lf 3309867) (lf 3309867))) (node (node (lf 18143888187405) (lf 139648446742556) (lf 18143888187405) (lf 18143888187405)) (node (lf 1026937276495052932) (lf 119853881704520) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 109412288176133265261609034) (lf 828744803935240200) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3490145) (lf 7969885235038023893014) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1204363) (lf 1035913685262712860) (lf 999889284209819684) (lf 1204363)) (node (lf 1035923583015338118) (lf 1117009263874179112) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 102762974726246480931749908) (lf 137997836943368) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 974903) (lf 999873891047030792) (lf 974903) (lf 974903))) (node (node (lf 774698310208405636) (lf 125353654517832) (lf 909835983359918150) (lf 774698310208405636)) (node (lf 7449468967) (lf 15435874358) (lf 7449468967) (lf 7449468967)) (node (lf 9224371956933029675210) (lf 137999849668640) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3293449) (lf 891789699013197836) (lf 3293449) (lf 3293449))) (node (node (lf 954848892909928580) (lf 123151745351704) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 17114341551) (lf 136347495497782) (lf 17114341551) (lf 17114341551)) (node (lf 1035953273856082082) (lf 16845832296) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3359035) (lf 8191327227616722354196) (lf 3359035) (lf 3359035))) (node (node (lf 990895282651873420) (lf 1035913683047874588) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 57730333745223) (lf 139646433312840) (lf 57730333745223) (lf 57730333745223)) (node (lf 61030076833871) (lf 738665108095631368) (lf 61030076833871) (lf 61030076833871)) (node (lf 3441003) (lf 7305658335394219212826) (lf 3441003) (lf 3441003)))) (node (node (node (lf 9463472261) (lf 126453166161960) (lf 7969876236634862157862) (lf 9463472261)) (node (lf 1400875) (lf 105564659515436) (lf 1400875) (lf 1400875)) (node (lf 5973270551) (lf 1130514566540247052) (lf 5973270551) (lf 5973270551)) (node (lf 2056315) (lf 8781316788803793485836) (lf 2056315) (lf 2056315))) (node (node (lf 1695883) (lf 1117015860944044043) (lf 1695883) (lf 1695883)) (node (lf 11215841098488869093392) (lf 125357211287616) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 15101305051) (lf 1130496975964553252) (lf 15101305051) (lf 15101305051)) (node (lf 3227927) (lf 6272586620770541846548) (lf 3227927) (lf 3227927))) (node (node (lf 18143619751945) (lf 1117015860944044056) (lf 18143619751945) (lf 18143619751945)) (node (lf 12953559217) (lf 1026922976333332538) (lf 12953559217) (lf 12953559217)) (node (lf 9003074083391570215076) (lf 138003608305758) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3293511) (lf 6125057705276382412822) (lf 3293511) (lf 3293511))) (node (node (lf 35736342749209) (lf 1008892085552283676) (lf 35736342749209) (lf 35736342749209)) (node (lf 58829979639883) (lf 1008926170412744794) (lf 58829979639883) (lf 58829979639883)) (node (lf 1941681) (lf 7969732104954111623176) (lf 1941681) (lf 1941681)) (node (lf 3449251) (lf 891803990382395424) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1237127) (lf 1138760) (lf 909820590197129258) (lf 1237127)) (node (lf 26941055131685) (lf 8043645201829859950636) (lf 26941055131685) (lf 26941055131685)) (node (lf 5973286937) (lf 1130534358286712852) (lf 5973286937) (lf 5973286937)) (node (lf 2007229) (lf 765688905285763084) (lf 2007229) (lf 2007229))) (node (node (lf 11879456909) (lf 1035913683047514136) (lf 11879456909) (lf 11879456909)) (node (lf 1396180759362289686) (lf 126458065109076) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 123710025195679) (lf 138001058676774) (lf 123710025195679) (lf 123710025195679)) (node (lf 3211553) (lf 81370840039444) (lf 3211553) (lf 3211553))) (node (node (lf 120407194837147) (lf 1116978477548240924) (lf 120407194837147) (lf 120407194837147)) (node (lf 15235342531) (lf 8265096213702441074752) (lf 15235342531) (lf 15235342531)) (node (lf 1108016365720617126) (lf 666607513789169672) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3539285) (lf 7231889371298733047830) (lf 3539285) (lf 3539285))) (node (node (lf 11476967587) (lf 442408) (lf 11476967587) (lf 11476967587)) (node (lf 6375989323) (lf 9372063005305799114848) (lf 6375989323) (lf 6375989323)) (node (lf 2023669) (lf 7305676339897124077576) (lf 2023669) (lf 2023669)) (node (lf 3441023) (lf 972886377069330464) (lf 3441023) (lf 3441023))))) (node (node (node (node (lf 548883) (lf 126453166161944) (lf 792723701350400036) (lf 548883)) (node (lf 1368103) (lf 105557948629032) (lf 1368103) (lf 1368103)) (node (lf 6107603027) (lf 1130496974085505032) (lf 6107603027) (lf 6107603027)) (node (lf 2007269) (lf 7969876220142187741192) (lf 2007269) (lf 2007269))) (node (node (lf 1269899) (lf 125351036895243) (lf 999917876880851032) (lf 1269899)) (node (lf 6936768500368374268044) (lf 1026915280154820652) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 52233044189259) (lf 1130494776270176282) (lf 52233044189259) (lf 52233044189259)) (node (lf 3252619) (lf 7969759128750899150860) (lf 3252619) (lf 3252619))) (node (node (lf 1220629) (lf 15301640216) (lf 1220629) (lf 1220629)) (node (lf 12550758555) (lf 136354877866086) (lf 12550758555) (lf 12550758555)) (node (lf 15101305049) (lf 138000521297968) (lf 15101305049) (lf 15101305049)) (node (lf 3506477) (lf 972878684514615316) (lf 3506477) (lf 3506477))) (node (node (lf 10478164982626875818004) (lf 1116978477548355612) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 4899528771) (lf 1035951066443415624) (lf 4899528771) (lf 4899528771)) (node (lf 1941613) (lf 7969669054559328321544) (lf 1941613) (lf 1941613)) (node (lf 3391845) (lf 909809595080851478) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1597587) (lf 94560953106439) (lf 7305703377987562766374) (lf 1597587)) (node (lf 26940786663461) (lf 1117012562409111592) (lf 26940786663461) (lf 26940786663461)) (node (lf 117112149942421) (lf 1130488178260787212) (lf 117112149942421) (lf 117112149942421)) (node (lf 139654621749478) (lf 666609712812425228) (lf 139654621749478) (lf 139654621749478))) (node (node (lf 647185) (lf 981901273039798283) (lf 999907975907491910) (lf 647185)) (node (lf 16040468655) (lf 105565599039546) (lf 16040468655) (lf 16040468655)) (node (lf 9224371956382669815962) (lf 16845832224) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3244301) (lf 999876090070286348) (lf 3244301) (lf 3244301))) (node (node (lf 3691175955) (lf 136347495497752) (lf 3691175955) (lf 3691175955)) (node (lf 105565599940766) (lf 1035944469373550646) (lf 105565599940766) (lf 105565599940766)) (node (lf 59930162520133) (lf 1130525565414785092) (lf 59930162520133) (lf 59930162520133)) (node (lf 3506491) (lf 6493947550754970746902) (lf 3506491) (lf 3506491))) (node (node (lf 2214846491) (lf 8043735265026314502172) (lf 2214846491) (lf 2214846491)) (node (lf 48933166948361) (lf 981901274113589332) (lf 48933166948361) (lf 48933166948361)) (node (lf 13503516619794991923246) (lf 882780298318970888) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 3309935) (lf 999900282681540634) (lf 3309935) (lf 3309935)))) (node (node (node (lf 10000375941) (lf 11543863340) (lf 891803992664358950) (lf 10000375941)) (node (lf 58827831894059) (lf 123156845821996) (lf 58827831894059) (lf 58827831894059)) (node (lf 12618104422856315781190) (lf 1130534357749841932) (lf 12618104422856315781190) (lf 12618104422856315781190)) (node (lf 1007675) (lf 6493929530858903093260) (lf 1007675) (lf 1007675))) (node (node (lf 1433759) (lf 126453166194790) (lf 1433759) (lf 1433759)) (node (lf 12953460911) (lf 139650862661696) (lf 12953460911) (lf 12953460911)) (node (lf 15101304989) (lf 1103489671851704356) (lf 15101304989) (lf 15101304989)) (node (lf 3490073) (lf 7453178241490100633620) (lf 3490073) (lf 3490073))) (node (node (lf 10330573015638421454868) (lf 126450951569432) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 1597507) (lf 8412724206189379584058) (lf 1597507) (lf 1597507)) (node (lf 61029942616135) (lf 5682227753418909384712) (lf 61029942616135) (lf 61029942616135)) (node (lf 3490121) (lf 7231862349700968775702) (lf 3490121) (lf 3490121))) (node (node (lf 35736342700049) (lf 1035913683316555804) (lf 35736342700049) (lf 35736342700049)) (node (lf 119860593516682) (lf 9371972930014716657754) (lf 119860593516682) (lf 119860593516682)) (node (lf 958547) (lf 6494001586253917896712) (lf 958547) (lf 958547)) (node (lf 3187075) (lf 891809487940616224) (lf 3187075) (lf 3187075)))) (node (node (node (lf 40134926082057) (lf 14630469643) (lf 7969876242132420296752) (lf 40134926082057)) (node (lf 11068262641749675245580) (lf 954857684640268332) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 53332287332377) (lf 1130494776001740822) (lf 53332287332377) (lf 53332287332377)) (node (lf 1126034063100707004) (lf 909804095509102604) (lf 1126034063100707004) (lf 1126034063100707004))) (node (node (lf 1450129) (lf 327704) (lf 1450129) (lf 1450129)) (node (lf 16644571321) (lf 123159932829786) (lf 16644571321) (lf 16644571321)) (node (lf 140202699612319) (lf 1130514568285077542) (lf 140202699612319) (lf 140202699612319)) (node (lf 3227941) (lf 828752501322055700) (lf 3227941) (lf 3227941))) (node (node (lf 120407194820755) (lf 8043555121041219354652) (lf 120407194820755) (lf 120407194820755)) (node (lf 4899512387) (lf 9150593972437638709312) (lf 4899512387) (lf 4899512387)) (node (lf 57731273498665) (lf 7231790284410349322248) (lf 57731273498665) (lf 57731273498665)) (node (lf 3490135) (lf 7969786155846221561878) (lf 3490135) (lf 3490135))) (node (node (lf 12013854883) (lf 14227767336) (lf 12013854883) (lf 12013854883)) (node (lf 7449862223) (lf 1144040757645885542) (lf 7449862223) (lf 7449862223)) (node (lf 2007219) (lf 765686710423339016) (lf 2007219) (lf 2007219)) (node (lf 9059893259) (lf 999917870841004064) (lf 9059893259) (lf 9059893259))))) (node (node (node (node (lf 1138821) (lf 10470088732) (lf 909828290805055524) (lf 1138821)) (node (lf 30239724199971) (lf 125351037042728) (lf 30239724199971) (lf 30239724199971)) (node (lf 14295916691) (lf 1103489669972656136) (lf 14295916691) (lf 14295916691)) (node (lf 8121147495) (lf 7969885227341442498568) (lf 8121147495) (lf 8121147495))) (node (node (lf 3020038157) (lf 954865381221548043) (lf 130854232637544) (lf 3020038157)) (node (lf 8707709974640019669132) (lf 1144008871808679980) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 104576584825608357357895706) (lf 138001058578458) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3449251) (lf 792710507210866700) (lf 3449251) (lf 3449251))) (node (node (lf 10182981046450943836164) (lf 17046683672) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 12685107357) (lf 102259413696566) (lf 12685107357) (lf 12685107357)) (node (lf 7181475939) (lf 138001998348358) (lf 7181475939) (lf 7181475939)) (node (lf 3244337) (lf 7969876226739257507860) (lf 3244337) (lf 3244337))) (node (node (lf 86322065875085) (lf 7822284264148849655836) (lf 86322065875085) (lf 86322065875085)) (node (lf 113263053914246) (lf 1035953265466703944) (lf 113263053914246) (lf 113263053914246)) (node (lf 893029) (lf 693629111553441800) (lf 893029) (lf 893029)) (node (lf 3539301) (lf 765696601867157530) (lf 3539301) (lf 3539301)))) (node (node (node (lf 872488965) (lf 1138728) (lf 882806693175001126) (lf 872488965)) (node (lf 57727649128487) (lf 1035953265466703912) (lf 57727649128487) (lf 57727649128487)) (node (lf 121510330671253) (lf 1130494775330652172) (lf 121510330671253) (lf 121510330671253)) (node (lf 1693419988264583272) (lf 6493920523659648335884) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 81605370723245044590002182) (lf 1008926169741606923) (lf 1071975465952804952) (lf 81605370723245044590002182)) (node (lf 1433767) (lf 125356808634426) (lf 1433767) (lf 1433767)) (node (lf 761947) (lf 138002265882656) (lf 761947) (lf 761947)) (node (lf 3211535) (lf 6493929535256949604372) (lf 3211535) (lf 3211535))) (node (node (lf 10134634630) (lf 1117009263874179096) (lf 10134634630) (lf 10134634630)) (node (lf 139650863055006) (lf 1035951066443415606) (lf 139650863055006) (lf 139650863055006)) (node (lf 107598678076773038304280612) (lf 1130525565549002822) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3408193) (lf 693636812966674454) (lf 3408193) (lf 3408193))) (node (node (lf 6375596059) (lf 9150539909450900865052) (lf 6375596059) (lf 6375596059)) (node (lf 12101460469257547055112) (lf 9150593983432754987092) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 16040911055) (lf 999873890375434248) (lf 16040911055) (lf 16040911055)) (node (lf 3391859) (lf 101166075904032) (lf 3391859) (lf 3391859)))) (node (node (node (lf 13221666949) (lf 442379) (lf 999890383721447462) (lf 13221666949)) (node (lf 102816082665643) (lf 136350985551916) (lf 102816082665643) (lf 102816082665643)) (node (lf 6510288981) (lf 137998641659924) (lf 6510288981) (lf 6510288981)) (node (lf 1007725) (lf 675616916899020812) (lf 1007725) (lf 1007725))) (node (node (lf 1187857) (lf 774704900767711256) (lf 1187857) (lf 1187857)) (node (lf 12953460881) (lf 15301640264) (lf 12953460881) (lf 12953460881)) (node (lf 6510338139) (lf 1130525563267301412) (lf 6510338139) (lf 6510338139)) (node (lf 3244315) (lf 747678904554356756) (lf 3244315) (lf 3244315))) (node (node (lf 50031738724379) (lf 1144050653250650136) (lf 50031738724379) (lf 50031738724379)) (node (lf 5570650179) (lf 981890277923422272) (lf 5570650179) (lf 5570650179)) (node (lf 108203214782563847118798918) (lf 6272523563778688778248) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3440973) (lf 738672809240461334) (lf 3440973) (lf 3440973))) (node (node (lf 87046201075363972919820304) (lf 94562832187432) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 6241738765) (lf 1117012562409242714) (lf 6241738765) (lf 6241738765)) (node (lf 974931) (lf 7453232278088559411208) (lf 974931) (lf 974931)) (node (lf 3416479) (lf 118759604551712) (lf 3416479) (lf 3416479)))) (node (node (node (lf 79791760605869320014209030) (lf 15301640203) (lf 891820490707484740) (lf 79791760605869320014209030)) (node (lf 11068532859376786243596) (lf 1144008871808401452) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 66526963769417) (lf 101165137092630) (lf 66526963769417) (lf 66526963769417)) (node (lf 1720444884832141422) (lf 6125057699778824273932) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 1812127763) (lf 94562832187416) (lf 1812127763) (lf 1812127763)) (node (lf 1531963) (lf 136354072559706) (lf 1531963) (lf 1531963)) (node (lf 9371954918371161129118) (lf 1103512761730449446) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3260711) (lf 6494001592850987663380) (lf 3260711) (lf 3260711))) (node (node (lf 8043618172539944263818) (lf 10469572636) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 55531042054213) (lf 1026937269984591944) (lf 55531042054213) (lf 55531042054213)) (node (lf 66527500738633) (lf 8191020976244990836744) (lf 66527500738633) (lf 66527500738633)) (node (lf 3473755) (lf 972878684648833046) (lf 3473755) (lf 3473755))) (node (node (lf 8338730055520019054755) (lf 15435874344) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1958095) (lf 138003608412254) (lf 1958095) (lf 1958095)) (node (lf 2023603) (lf 7969786148149640167432) (lf 2023603) (lf 2023603)) (node (lf 9328459800) (lf 828753601907441700) (lf 9328459800) (lf 9328459800))))) (node (node (node (node (lf 1138823) (lf 85771235688476) (lf 7969885242734605287460) (lf 1138823)) (node (lf 88859811120682653817520134) (lf 981901273039798312) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1744981) (lf 1130514566271811592) (lf 1744981) (lf 1744981)) (node (lf 1040503) (lf 7969903241739952013320) (lf 1040503) (lf 1040503))) (node (node (lf 95118293082253) (lf 105562444988480) (lf 8191327254005001420868) (lf 95118293082253)) (node (lf 3288719399) (lf 14227767350) (lf 3288719399) (lf 3288719399)) (node (lf 121510733439179) (lf 1130525562596212762) (lf 121510733439179) (lf 121510733439179)) (node (lf 3178761) (lf 999900281742016524) (lf 3178761) (lf 3178761))) (node (node (lf 85771907383428) (lf 105557948629016) (lf 85771907383428) (lf 85771907383428)) (node (lf 864795044787617948) (lf 123151745351734) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 15369789635) (lf 138003206307928) (lf 15369789635) (lf 15369789635)) (node (lf 3408183) (lf 891794097059708948) (lf 3408183) (lf 3408183))) (node (node (lf 121506572230797) (lf 954848888547246108) (lf 121506572230797) (lf 121506572230797)) (node (lf 1035941177349128326) (lf 126450951569480) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1941677) (lf 7305604282303086018568) (lf 1941677) (lf 1941677)) (node (lf 3309929) (lf 909811792090497050) (lf 3309929) (lf 3309929)))) (node (node (node (lf 1409392645) (lf 125351036780555) (lf 999900283486847014) (lf 1409392645)) (node (lf 57727112224777) (lf 139646433312808) (lf 57727112224777) (lf 57727112224777)) (node (lf 9003002017000365523092) (lf 138001058463756) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 136905708437720) (lf 7453151215494289850380) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 1433745) (lf 1117012563684425818) (lf 1433745) (lf 1433745)) (node (lf 26941189365801) (lf 12885491776) (lf 26941189365801) (lf 26941189365801)) (node (lf 6510321693) (lf 16845176864) (lf 6510321693) (lf 6510321693)) (node (lf 3326223) (lf 7453160227091591118868) (lf 3326223) (lf 3326223))) (node (node (lf 48929945346069) (lf 1035947767908483096) (lf 48929945346069) (lf 48929945346069)) (node (lf 21475368992) (lf 864793387868880954) (lf 21475368992) (lf 21475368992)) (node (lf 130307497435301) (lf 1130534361642156102) (lf 130307497435301) (lf 130307497435301)) (node (lf 3522881) (lf 882787994900365334) (lf 3522881) (lf 3522881))) (node (node (lf 14966579355) (lf 9150566931048665137180) (lf 14966579355) (lf 14966579355)) (node (lf 1663051) (lf 1117009263874359380) (lf 1663051) (lf 1663051)) (node (lf 140203773452495) (lf 6493992579054663139336) (lf 140203773452495) (lf 140203773452495)) (node (lf 3252619) (lf 999889283538255904) (lf 3252619) (lf 3252619)))) (node (node (node (lf 188423) (lf 12885426187) (lf 909828291207708714) (lf 188423)) (node (lf 837765199746654346) (lf 1035922479140749356) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 6510288969) (lf 134702523645972) (lf 6510288969) (lf 6510288969)) (node (lf 2056413) (lf 7305604284502109274124) (lf 2056413) (lf 2056413))) (node (node (lf 2214731785) (lf 954848888546885656) (lf 2214731785) (lf 2214731785)) (node (lf 12550824099) (lf 17046683720) (lf 12550824099) (lf 12550824099)) (node (lf 69825364451359) (lf 1130534359360454692) (lf 69825364451359) (lf 69825364451359)) (node (lf 3473693) (lf 882786895388737556) (lf 3473693) (lf 3473693))) (node (node (lf 85232590957989897477251082) (lf 954848888546983964) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 14161584323) (lf 105560230395968) (lf 14161584323) (lf 14161584323)) (node (lf 1108016365720846534) (lf 7969624018563054534664) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3391829) (lf 7453232285785140805654) (lf 3391829) (lf 3391829))) (node (node (lf 2617548835) (lf 1035922479140667432) (lf 2617548835) (lf 2617548835)) (node (lf 12249124504285399777292) (lf 9371972933313251541088) (lf 12249124504285399777292) (lf 12249124504285399777292)) (node (lf 811091) (lf 8781397851398063046664) (lf 811091) (lf 811091)) (node (lf 3539325) (lf 972885277557686304) (lf 3539325) (lf 3539325)))) (node (node (node (lf 9195012228) (lf 1106026) (lf 909835988728627270) (lf 9195012228)) (node (lf 95119232770189) (lf 9371900847131911159852) (lf 95119232770189) (lf 95119232770189)) (node (lf 136904298930389) (lf 1130512368188047382) (lf 136904298930389) (lf 136904298930389)) (node (lf 17114783967) (lf 738667311682322444) (lf 17114783967) (lf 17114783967))) (node (node (lf 12013707411) (lf 1116987273641295896) (lf 12013707411) (lf 12013707411)) (node (lf 1414197357163397146) (lf 15033253984) (lf 1414197357163397146) (lf 1414197357163397146)) (node (lf 53332690018337) (lf 1130512369530224682) (lf 53332690018337) (lf 53332690018337)) (node (lf 3162411) (lf 6494019607249497178132) (lf 3162411) (lf 3162411))) (node (node (lf 18143888236565) (lf 125354795368476) (lf 18143888236565) (lf 18143888236565)) (node (lf 125908377182341) (lf 1144030862041055304) (lf 125908377182341) (lf 125908377182341)) (node (lf 13282196222757368004648) (lf 6051207670890045292552) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3318163) (lf 7969876227838769135638) (lf 3318163) (lf 3318163))) (node (node (lf 125905692565667) (lf 4832280616) (lf 125905692565667) (lf 125905692565667)) (node (lf 14966972615) (lf 666607519896076296) (lf 14966972615) (lf 14966972615)) (node (lf 1859795) (lf 882806691161735176) (lf 1859795) (lf 1859795)) (node (lf 1138712) (lf 747687705076613156) (lf 1138712) (lf 1138712)))))) (node (node (node (node (node (lf 286725) (lf 123154631229464) (lf 828759099465662500) (lf 286725)) (node (lf 125355399856260) (lf 102261695397928) (lf 125355399856260) (lf 125355399856260)) (node (lf 15034073232) (lf 137997836353544) (lf 15034073232) (lf 15034073232)) (node (lf 958565) (lf 101164197412872) (lf 958565) (lf 958565))) (node (node (lf 352267) (lf 16644137080) (lf 972888582535184458) (lf 352267)) (node (lf 130304007577741) (lf 8412724198492798189612) (lf 130304007577741) (lf 130304007577741)) (node (lf 16644833497) (lf 1130534358420930582) (lf 16644833497) (lf 16644833497)) (node (lf 3195139) (lf 747674510937079820) (lf 3195139) (lf 3195139))) (node (node (lf 12013756563) (lf 14227767320) (lf 12013756563) (lf 12013756563)) (node (lf 103916399583387) (lf 136354743648356) (lf 103916399583387) (lf 103916399583387)) (node (lf 1585320401323098144) (lf 1130512369932877872) (lf 1585320401323098144) (lf 1585320401323098144)) (node (lf 3326251) (lf 882806691967041556) (lf 3326251) (lf 3326251))) (node (node (lf 51129505521685) (lf 85766739247132) (lf 51129505521685) (lf 51129505521685)) (node (lf 1026937276495052932) (lf 1117012562409111624) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 109412288176133265261609002) (lf 7231799291609604079624) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3514795) (lf 8191246163922941165590) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1335435) (lf 1035913685531148316) (lf 1071946878650482724) (lf 1335435)) (node (lf 126455045701766) (lf 1144030862041055272) (lf 126455045701766) (lf 126455045701766)) (node (lf 102762974726248130400518164) (lf 1130534357481406472) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 17114800375) (lf 1071931485487693832) (lf 17114800375) (lf 17114800375))) (node (node (lf 774704907479523466) (lf 136348502523976) (lf 8191327255104513048646) (lf 774704907479523466)) (node (lf 11879702699) (lf 868406) (lf 11879702699) (lf 11879702699)) (node (lf 9224371956933029675162) (lf 138000118136864) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3326217) (lf 8191264172823892541452) (lf 3326217) (lf 3326217))) (node (node (lf 116558702747780) (lf 125351037042712) (lf 116558702747780) (lf 116558702747780)) (node (lf 17114341535) (lf 139646433034294) (lf 17114341535) (lf 17114341535)) (node (lf 1876069) (lf 138004682702958) (lf 1876069) (lf 1876069)) (node (lf 3391803) (lf 972858890352525332) (lf 3391803) (lf 3391803))) (node (node (lf 8117414155484147122316) (lf 85769021095964) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 48933166964745) (lf 1144050653250650184) (lf 48933166964745) (lf 48933166964745)) (node (lf 61030076833839) (lf 747672307484590088) (lf 61030076833839) (lf 61030076833839)) (node (lf 3457387) (lf 7453250302382673575962) (lf 3457387) (lf 3457387)))) (node (node (node (lf 10000343173) (lf 136348502523944) (lf 882796793409601574) (lf 10000343173)) (node (lf 25841543503907) (lf 11543314476) (lf 25841543503907) (lf 25841543503907)) (node (lf 6375923735) (lf 972854493581082636) (lf 6375923735) (lf 6375923735)) (node (lf 1040507) (lf 675616912067182604) (lf 1040507) (lf 1040507))) (node (node (lf 1302663) (lf 1035953267949748324) (lf 1302663) (lf 1302663)) (node (lf 11215908654132681342992) (lf 126456722931776) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14832853205) (lf 1130500274499485732) (lf 14832853205) (lf 14832853205)) (node (lf 3277079) (lf 828747003763834900) (lf 3277079) (lf 3277079))) (node (node (lf 48930482233365) (lf 1144037459110920216) (lf 48930482233365) (lf 48930482233365)) (node (lf 12953526449) (lf 1116994970222919738) (lf 12953526449) (lf 12953526449)) (node (lf 1099008066820014244) (lf 1130534363252768862) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3342663) (lf 6272631657866327261206) (lf 3342663) (lf 3342663))) (node (node (lf 35736342732825) (lf 9150593952646429409308) (lf 35736342732825) (lf 35736342732825)) (node (lf 99740291233317385788735498) (lf 9150593986731289870426) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 15973843120) (lf 738665112659066888) (lf 15973843120) (lf 15973843120)) (node (lf 3473785) (lf 972868784883023904) (lf 3473785) (lf 3473785)))) (node (node (node (lf 1368199) (lf 14228185172) (lf 972870984980430890) (lf 1368199)) (node (lf 26941055131661) (lf 8265006130714777223212) (lf 26941055131661) (lf 26941055131661)) (node (lf 8120901657) (lf 1130488178931875862) (lf 8120901657) (lf 8120901657)) (node (lf 1941725) (lf 101164465258508) (lf 1941725) (lf 1941725))) (node (node (lf 1187981) (lf 85769020735512) (lf 1187981) (lf 1187981)) (node (lf 11437512780695877238806) (lf 14227947604) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 140202833862863) (lf 1130511269750145062) (lf 140202833862863) (lf 140202833862863)) (node (lf 3244321) (lf 6125057704176870785044) (lf 3244321) (lf 3244321))) (node (node (lf 102814874558611) (lf 1144000075715117084) (lf 102814874558611) (lf 102814874558611)) (node (lf 14161633475) (lf 954868681233039424) (lf 14161633475) (lf 14161633475)) (node (lf 9076870067985174806694) (lf 6124985639985762959368) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3359063) (lf 7969759134248457289750) (lf 3359063) (lf 3359063))) (node (node (lf 12013838499) (lf 12482723880) (lf 12013838499) (lf 12013838499)) (node (lf 7449731147) (lf 9150621013826612281444) (lf 7449731147) (lf 7449731147)) (node (lf 2056437) (lf 7453250292487068925960) (lf 2056437) (lf 2056437)) (node (lf 3473791) (lf 999907975236206624) (lf 3473791) (lf 3473791))))) (node (node (node (node (lf 548899) (lf 136348502523928) (lf 8781442902787499622436) (lf 548899)) (node (lf 30239321546787) (lf 1026926274868150312) (lf 30239321546787) (lf 30239321546787)) (node (lf 745555) (lf 1130500272620437512) (lf 745555) (lf 745555)) (node (lf 2007253) (lf 8191237149027105013768) (lf 2007253) (lf 2007253))) (node (node (lf 1400971) (lf 126453166161974) (lf 118759604682840) (lf 1400971)) (node (lf 8707709976289488486564) (lf 9150611975841031946284) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 52232909840411) (lf 1130496975293464602) (lf 52232909840411) (lf 52232909840411)) (node (lf 3285391) (lf 765688909446594572) (lf 3285391) (lf 3285391))) (node (node (lf 46731190542357) (lf 15435874328) (lf 46731190542357) (lf 46731190542357)) (node (lf 9224218816401005428890) (lf 16643981418) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 123709958095064) (lf 1130534360165761072) (lf 123709958095064) (lf 123709958095064)) (node (lf 3522861) (lf 999900282278887444) (lf 3522861) (lf 3522861))) (node (node (lf 10478164982626875817996) (lf 837755297430192156) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 5302198343) (lf 123152416637000) (lf 5302198343) (lf 5302198343)) (node (lf 7315742821) (lf 8191029983444245594120) (lf 7315742821) (lf 7315742821)) (node (lf 3424613) (lf 8191327228716233981974) (lf 3424613) (lf 3424613)))) (node (node (node (lf 1597603) (lf 94560953106443) (lf 7969786164642314584102) (lf 1597603)) (node (lf 22542605918217) (lf 1144034160575987752) (lf 22542605918217) (lf 22542605918217)) (node (lf 121510599237829) (lf 76973665943564) (lf 121510599237829) (lf 121510599237829)) (node (lf 2039929) (lf 6051198665889813790732) (lf 2039929) (lf 2039929))) (node (node (lf 385055) (lf 1026937269984591883) (lf 8781650087062056714310) (lf 385055)) (node (lf 11745452199) (lf 12482838586) (lf 11745452199) (lf 11745452199)) (node (lf 1810525) (lf 134703462531104) (lf 1810525) (lf 1810525)) (node (lf 3260685) (lf 5682272796012252938260) (lf 3260685) (lf 3260685))) (node (node (lf 84022336846697872777953286) (lf 139646433034264) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 139650863153326) (lf 1117009263874179126) (lf 139650863153326) (lf 139650863153326)) (node (lf 59930430971973) (lf 134703328591940) (lf 59930430971973) (lf 59930430971973)) (node (lf 3522875) (lf 828747003898052630) (lf 3522875) (lf 3522875))) (node (node (lf 2214846487) (lf 8265096193911231774748) (lf 2214846487) (lf 2214846487)) (node (lf 57729259970569) (lf 9150566961834990714964) (lf 57729259970569) (lf 57729259970569)) (node (lf 13503584176538181550126) (lf 891787497707929608) (lf 13503584176538181550126) (lf 13503584176538181550126)) (node (lf 3342703) (lf 7969876230037792391194) (lf 3342703) (lf 3342703)))) (node (node (node (lf 11074117765) (lf 981879286095626284) (lf 909818391173873702) (lf 11074117765)) (node (lf 90067113590792198824411146) (lf 125355869110316) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 12618104422856315781142) (lf 675621316220600340) (lf 12618104422856315781142) (lf 12618104422856315781142)) (node (lf 2089211) (lf 828744804203675660) (lf 2089211) (lf 2089211))) (node (node (lf 1695903) (lf 1117019160754192486) (lf 1695903) (lf 1695903)) (node (lf 106114751766673) (lf 14227767368) (lf 106114751766673) (lf 106114751766673)) (node (lf 14832803997) (lf 1103490771363348516) (lf 14832803997) (lf 14832803997)) (node (lf 3522841) (lf 7969687075554907602964) (lf 3522841) (lf 3522841))) (node (node (lf 10330573011789929414664) (lf 1144040757645852696) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 4765294659) (lf 1026922976736215098) (lf 4765294659) (lf 4765294659)) (node (lf 61029942616103) (lf 630578716770140168) (lf 61029942616103) (lf 61029942616103)) (node (lf 3162443) (lf 7305649325995941199894) (lf 3162443) (lf 3162443))) (node (node (lf 53330676293657) (lf 1144000075715657756) (lf 53330676293657) (lf 53330676293657)) (node (lf 119860392116362) (lf 1035947768177016922) (lf 119860392116362) (lf 119860392116362)) (node (lf 958515) (lf 828753600028393480) (lf 958515) (lf 958515)) (node (lf 3219847) (lf 96764002959392) (lf 3219847) (lf 3219847)))) (node (node (node (lf 79790579942186610048679940) (lf 14630871130) (lf 891809490222497840) (lf 79790579942186610048679940)) (node (lf 11068532859376786292772) (lf 1035922479140896812) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 66526426865737) (lf 1130496975025029142) (lf 66526426865737) (lf 66526426865737)) (node (lf 2089087) (lf 972854491231813644) (lf 2089087) (lf 2089087))) (node (node (lf 1204243) (lf 4832165912) (lf 1204243) (lf 1204243)) (node (lf 2031801) (lf 125358956118106) (lf 2031801) (lf 2031801)) (node (lf 1144037465621479630) (lf 1130522264866586662) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3162407) (lf 7231862348601457147924) (lf 3162407) (lf 3162407))) (node (node (lf 120409073868947) (lf 10469425180) (lf 120409073868947) (lf 120409073868947)) (node (lf 5704818755) (lf 1026926275271098432) (lf 5704818755) (lf 5704818755)) (node (lf 66527500755017) (lf 7305577260705321746440) (lf 66527500755017) (lf 66527500755017)) (node (lf 3359067) (lf 792716004769005590) (lf 3359067) (lf 3359067))) (node (node (lf 15235080355) (lf 14630469672) (lf 15235080355) (lf 15235080355)) (node (lf 1695947) (lf 9372063008604333998182) (lf 1695947) (lf 1695947)) (node (lf 2056439) (lf 828759097586614280) (lf 2056439) (lf 2056439)) (node (lf 85770966892568) (lf 118754235842592) (lf 85770966892568) (lf 85770966892568))))) (node (node (node (node (lf 1204357) (lf 10469212171) (lf 101166076461092) (lf 1204357)) (node (lf 56628540203047) (lf 126450682888232) (lf 56628540203047) (lf 56628540203047)) (node (lf 14698569923) (lf 1130511267736879112) (lf 14698569923) (lf 14698569923)) (node (lf 991351) (lf 8191246156226359771144) (lf 991351) (lf 991351))) (node (node (lf 1946263557) (lf 981886979388424203) (lf 7453376426261984362564) (lf 1946263557)) (node (lf 8707709976289488437388) (lf 12482723894) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 104576584816600607743361050) (lf 1130511268944838682) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3514795) (lf 891813890684928012) (lf 3514795) (lf 3514795))) (node (node (lf 10182981046451145187332) (lf 4832280600) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 12953559213) (lf 105557948629046) (lf 12953559213) (lf 12953559213)) (node (lf 7181492323) (lf 134703731900490) (lf 7181492323) (lf 7181492323)) (node (lf 3260721) (lf 7453376399873705295892) (lf 3260721) (lf 3260721))) (node (node (lf 103914386186389) (lf 8265006121918684200988) (lf 103914386186389) (lf 103914386186389)) (node (lf 1035941177349128326) (lf 125351439925320) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7315693613) (lf 6272586614173472079880) (lf 7315693613) (lf 7315693613)) (node (lf 3359079) (lf 101165404782618) (lf 3359079) (lf 3359079)))) (node (node (node (lf 1409359877) (lf 3624206347) (lf 891813892429758502) (lf 1409359877)) (node (lf 57727112241161) (lf 1117018059967332392) (lf 57727112241161) (lf 57727112241161)) (node (lf 9003002018649834406084) (lf 1130496974353940492) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1693419988264583256) (lf 828743704692031500) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1187979) (lf 1026940568519524363) (lf 1071978764487688286) (lf 1187979)) (node (lf 16040452263) (lf 126456320278586) (lf 16040452263) (lf 16040452263)) (node (lf 6241869853) (lf 138003205521440) (lf 6241869853) (lf 6241869853)) (node (lf 3244303) (lf 828744804740546580) (lf 3244303) (lf 3244303))) (node (node (lf 10604437638) (lf 1144030862041055256) (lf 10604437638) (lf 10604437638)) (node (lf 139650460401822) (lf 1117015860944044086) (lf 139650460401822) (lf 139650460401822)) (node (lf 107598678076771388835266596) (lf 134703462809670) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3440961) (lf 738672804677025814) (lf 3440961) (lf 3440961))) (node (node (lf 6375596055) (lf 9371900838335818137628) (lf 6375596055) (lf 6375596055)) (node (lf 99135754527523827993837576) (lf 9371954912317672259668) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 16040911023) (lf 74773770272776) (lf 16040911023) (lf 16040911023)) (node (lf 3424627) (lf 882795691481792544) (lf 3424627) (lf 3424627)))) (node (node (node (lf 13221798021) (lf 1138742) (lf 828759099868315690) (lf 13221798021)) (node (lf 102815948431523) (lf 139649520484396) (lf 102815948431523) (lf 102815948431523)) (node (lf 5973385289) (lf 1130493676355878932) (lf 5973385289) (lf 5973385289)) (node (lf 893021) (lf 6272586616372495335436) (lf 893021) (lf 893021))) (node (node (lf 1140957193) (lf 10469212184) (lf 1140957193) (lf 1140957193)) (node (lf 864788446912544912) (lf 15435874376) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 69825498701915) (lf 134701181108260) (lf 69825498701915) (lf 69825498701915)) (node (lf 3375389) (lf 765693303332274196) (lf 3375389) (lf 3375389))) (node (node (lf 50031738740763) (lf 774704900767809564) (lf 50031738740763) (lf 50031738740763)) (node (lf 6644392003) (lf 1008911876090298432) (lf 6644392003) (lf 6644392003)) (node (lf 108203214782563847118798886) (lf 6493884492663606050824) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3457357) (lf 6494001593950499291158) (lf 3457357) (lf 3457357))) (node (node (lf 87046201075363972919787536) (lf 954857684640038952) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 7315480589) (lf 1144034160576118874) (lf 7315480589) (lf 7315480589)) (node (lf 974899) (lf 7969741112153366380552) (lf 974899) (lf 974899)) (node (lf 3441021) (lf 122058139484192) (lf 3441021) (lf 3441021)))) (node (node (node (lf 79174032212100) (lf 15301959780) (lf 909834889216999492) (lf 79174032212100)) (node (lf 97318390292645) (lf 8043735273822407524396) (lf 97318390292645) (lf 97318390292645)) (node (lf 53332287234073) (lf 138001058545686) (lf 53332287234073) (lf 53332287234073)) (node (lf 1720444884832141406) (lf 828752500785184780) (lf 1720444884832141406) (lf 1720444884832141406))) (node (node (lf 3422773267) (lf 981879282806915096) (lf 3422773267) (lf 3422773267)) (node (lf 32439015923739) (lf 139652607492186) (lf 32439015923739) (lf 32439015923739)) (node (lf 1144037465621381278) (lf 1130534359494672422) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3309863) (lf 828753600833699860) (lf 3309863) (lf 3309863))) (node (node (lf 8043618171440365453450) (lf 116558702215196) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 6778691653) (lf 1035944469373550664) (lf 6778691653) (lf 6778691653)) (node (lf 66527500738601) (lf 666607518621007880) (lf 66527500738601) (lf 66527500738601)) (node (lf 3490139) (lf 999900282413105174) (lf 3490139) (lf 3490139))) (node (node (lf 1351717) (lf 868392) (lf 1351717) (lf 1351717)) (node (lf 13893198023) (lf 1130480481410842632) (lf 13893198023) (lf 13893198023)) (node (lf 2056419) (lf 8191147077034557440008) (lf 2056419) (lf 2056419)) (node (lf 94567060045848) (lf 7305658340891777351716) (lf 94567060045848) (lf 94567060045848))))) (node (node (node (node (lf 1204359) (lf 954848888546885643) (lf 891802893152731172) (lf 1204359)) (node (lf 88859811120685952419553286) (lf 1008922871206674472) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 48933972254741) (lf 1103500665089097736) (lf 48933972254741) (lf 48933972254741)) (node (lf 8523800631) (lf 8191264170624869285896) (lf 8523800631) (lf 8523800631))) (node (node (lf 95118293049477) (lf 116557561364552) (lf 972885278631592004) (lf 95118293049477)) (node (lf 7449485359) (lf 14630469686) (lf 7449485359) (lf 7449485359)) (node (lf 121510733373595) (lf 137999044902938) (lf 121510733373595) (lf 121510733373595)) (node (lf 3211529) (lf 101164465848332) (lf 3211529) (lf 3211529))) (node (node (lf 954848892909928580) (lf 1116998268757737496) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12953542831) (lf 125351037042742) (lf 12953542831) (lf 12953542831)) (node (lf 15369789603) (lf 134705074077790) (lf 15369789603) (lf 15369789603)) (node (lf 3424567) (lf 7969903248337021779988) (lf 3424567) (lf 3424567))) (node (node (lf 846763051944411276) (lf 981870486714122268) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 48933166964805) (lf 1117019159478976584) (lf 48933166964805) (lf 48933166964805)) (node (lf 15906676909) (lf 7969687068957837836296) (lf 15906676909) (lf 15906676909)) (node (lf 3342697) (lf 972862187813208090) (lf 3342697) (lf 3342697)))) (node (node (node (lf 2483134469) (lf 125353654517800) (lf 101166210678822) (lf 2483134469)) (node (lf 57727649128457) (lf 1144050653250650152) (lf 57727649128457) (lf 57727649128457)) (node (lf 9003002018649834291348) (lf 891789699885613068) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 136905708437688) (lf 7969660049559096819724) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 1695889) (lf 1144034160575987723) (lf 1695889) (lf 1695889)) (node (lf 35737416605737) (lf 116561118134336) (lf 35737416605737) (lf 35737416605737)) (node (lf 761941) (lf 138004682096672) (lf 761941) (lf 761941)) (node (lf 3195157) (lf 7969669061156398088212) (lf 3195157) (lf 3195157))) (node (node (lf 18143619768329) (lf 119853881704472) (lf 18143619768329) (lf 18143619768329)) (node (lf 175926222913568) (lf 954865381221662778) (lf 175926222913568) (lf 175926222913568)) (node (lf 1099008066820260036) (lf 999910175803162698) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3547567) (lf 891795194289324054) (lf 3547567) (lf 3547567))) (node (node (lf 1302679) (lf 9371927859933582409756) (lf 1302679) (lf 1302679)) (node (lf 6107553867) (lf 1144030862041235540) (lf 6107553867) (lf 6107553867)) (node (lf 1144045712428351662) (lf 828752500516749320) (lf 1144045712428351662) (lf 1144045712428351662)) (node (lf 3375481) (lf 90166933094432) (lf 3375481) (lf 3375481)))) (node (node (node (lf 319495) (lf 12886040640) (lf 972878685991010346) (lf 319495)) (node (lf 837764100167843978) (lf 837764093523214380) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 8120967257) (lf 1130514567077117972) (lf 8120967257) (lf 8120967257)) (node (lf 2056381) (lf 7453178237092054122508) (lf 2056381) (lf 2056381))) (node (node (lf 3288473609) (lf 981870486713761816) (lf 3288473609) (lf 3288473609)) (node (lf 12550824083) (lf 119860995244116) (lf 12550824083) (lf 12550824083)) (node (lf 105785658228184424664121374) (lf 1130496976098770982) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3490077) (lf 891794094777696276) (lf 3490077) (lf 3490077))) (node (node (lf 85232590957989897410068490) (lf 981870486713860124) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 15235326147) (lf 1116998268757803072) (lf 15235326147) (lf 15235326147)) (node (lf 1108016365720846502) (lf 630578721601978376) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3424597) (lf 7969741119849947774998) (lf 3424597) (lf 3424597))) (node (node (lf 2885984291) (lf 94565113888808) (lf 2885984291) (lf 2885984291)) (node (lf 1495254456089477132) (lf 9150621011627589025888) (lf 1495254456089477132) (lf 1495254456089477132)) (node (lf 811059) (lf 6494019600652427411464) (lf 811059) (lf 811059)) (node (lf 3359103) (lf 999906875724562464) (lf 3359103) (lf 3359103)))) (node (node (node (lf 9664798854) (lf 868363) (lf 972886383511928902) (lf 9664798854)) (node (lf 130303739125901) (lf 8265123224305089069100) (lf 130303739125901) (lf 130303739125901)) (node (lf 136354476007636) (lf 1130514567211335702) (lf 136354476007636) (lf 136354476007636)) (node (lf 17114718431) (lf 6494001588452941152268) (lf 17114718431) (lf 17114718431))) (node (node (lf 14161191059) (lf 442392) (lf 14161191059) (lf 14161191059)) (node (lf 11585104749883086422042) (lf 136354475212896) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1585320401457348696) (lf 1130514568553513002) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3195179) (lf 7305676346494193844244) (lf 3195179) (lf 3195179))) (node (node (lf 18143888236557) (lf 126454307012636) (lf 18143888236557) (lf 18143888236557)) (node (lf 125358554259650) (lf 1008926169741606984) (lf 125358554259650) (lf 125358554259650)) (node (lf 13282196222757233557544) (lf 6124994647185017716744) (lf 13282196222757233557544) (lf 13282196222757233557544)) (node (lf 3375457) (lf 8191237156723686408214) (lf 3375457) (lf 3375457))) (node (node (lf 125905692565637) (lf 125351036895272) (lf 125905692565637) (lf 125905692565637)) (node (lf 16040714439) (lf 1130484879457419272) (lf 16040714439) (lf 16040714439)) (node (lf 1859763) (lf 891813890416492552) (lf 1859763) (lf 1859763)) (node (lf 102258473893899) (lf 828755800930730020) (lf 102258473893899) (lf 102258473893899)))))) (node (node (node (node (node (lf 548869) (lf 125353386082328) (lf 7305703376888051138596) (lf 548869)) (node (lf 1026915284114751620) (lf 1116994970222805032) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1728595) (lf 1130493675550572552) (lf 1728595) (lf 1728595)) (node (lf 958549) (lf 7305793433487435923464) (lf 958549) (lf 958549))) (node (node (lf 614411) (lf 17046683659) (lf 999910180299456586) (lf 614411)) (node (lf 103915460010125) (lf 1008900881645305900) (lf 103915460010125) (lf 103915460010125)) (node (lf 136354476007636) (lf 137999044313114) (lf 136354476007636) (lf 136354476007636)) (node (lf 3219847) (lf 828755799320117260) (lf 3219847) (lf 3219847))) (node (node (lf 14161240211) (lf 14630469656) (lf 14161240211) (lf 14161240211)) (node (lf 12550824107) (lf 139653278580836) (lf 12550824107) (lf 12550824107)) (node (lf 15101321437) (lf 1130514568956166192) (lf 15101321437) (lf 15101321437)) (node (lf 3391789) (lf 891813891221798932) (lf 3391789) (lf 3391789))) (node (node (lf 51129505521677) (lf 1008892084880850972) (lf 51129505521677) (lf 51129505521677)) (node (lf 125358554259588) (lf 1144034160575987784) (lf 125358554259588) (lf 125358554259588)) (node (lf 109412288176133265261412394) (lf 7305586267904576503816) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3309923) (lf 891795196571336726) (lf 3309923) (lf 3309923)))) (node (node (node (lf 1597579) (lf 85769020735495) (lf 828755801064947750) (lf 1597579)) (node (lf 126455515504774) (lf 1035947767908483112) (lf 126455515504774) (lf 126455515504774)) (node (lf 121510599237843) (lf 1130484879725854732) (lf 121510599237843) (lf 121510599237843)) (node (lf 16712130791) (lf 5534689831825006821388) (lf 16712130791) (lf 16712130791))) (node (node (lf 774704907278172292) (lf 136348770959432) (lf 972886378143219782) (lf 774704907278172292)) (node (lf 11879702695) (lf 16643981366) (lf 11879702695) (lf 11879702695)) (node (lf 9224371956933029609626) (lf 138000520839200) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3178765) (lf 909804097522712588) (lf 3178765) (lf 3178765))) (node (node (lf 1237015) (lf 126450682888216) (lf 1237015) (lf 1237015)) (node (lf 17114292399) (lf 981901273039798326) (lf 17114292399) (lf 17114292399)) (node (lf 59930430972003) (lf 1103490773510832196) (lf 59930430972003) (lf 59930430972003)) (node (lf 3440955) (lf 8781623037976501747732) (lf 3440955) (lf 3440955))) (node (node (lf 990895282651824268) (lf 1116978477548503068) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 57729259986953) (lf 8265123246295321624660) (lf 57729259986953) (lf 57729259986953)) (node (lf 69826438324303) (lf 792708304429383688) (lf 69826438324303) (lf 69826438324303)) (node (lf 3506539) (lf 7305703371390492999706) (lf 3506539) (lf 3506539)))) (node (node (node (lf 11074084997) (lf 136348770959400) (lf 7969885243834116915238) (lf 11074084997)) (node (lf 32438747504683) (lf 116559775957036) (lf 32438747504683) (lf 32438747504683)) (node (lf 7986733079) (lf 999876090942701580) (lf 7986733079) (lf 7986733079)) (node (lf 1007723) (lf 6051207673089068548108) (lf 1007723) (lf 1007723))) (node (node (lf 1433735) (lf 125351439925259) (lf 1433735) (lf 1433735)) (node (lf 11215908654132681310224) (lf 12885770304) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 14832853149) (lf 134702523777060) (lf 14832853149) (lf 14832853149)) (node (lf 3293463) (lf 7231817312605183361044) (lf 3293463) (lf 3293463))) (node (node (lf 48929945329673) (lf 125351439925272) (lf 48929945329673) (lf 48929945329673)) (node (lf 106115557171377) (lf 8486484160886587736122) (lf 106115557171377) (lf 106115557171377)) (node (lf 1892455) (lf 5460866824533992112136) (lf 1892455) (lf 1892455)) (node (lf 3375433) (lf 6493992586751244533782) (lf 3375433) (lf 3375433))) (node (node (lf 53328528777241) (lf 9371954881531346681884) (lf 53328528777241) (lf 53328528777241)) (node (lf 981897982089117834) (lf 9371954915616207143002) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 974965) (lf 8781388844198808289288) (lf 974965) (lf 974965)) (node (lf 3506553) (lf 91266444738592) (lf 3506553) (lf 3506553)))) (node (node (node (lf 1630343) (lf 14227767307) (lf 909828291610361904) (lf 1630343)) (node (lf 24741897609229) (lf 8486367059599694495788) (lf 24741897609229) (lf 24741897609229)) (node (lf 53332287332425) (lf 137998775877654) (lf 53332287332425) (lf 53332287332425)) (node (lf 1941693) (lf 882782497342226444) (lf 1941693) (lf 1941693))) (node (node (lf 11879456905) (lf 1116978477548142616) (lf 11879456905) (lf 11879456905)) (node (lf 1573049) (lf 136353669906516) (lf 1573049) (lf 1573049)) (node (lf 140202833862815) (lf 1103490771497566246) (lf 140202833862815) (lf 140202833862815)) (node (lf 3277089) (lf 6272631656766815633428) (lf 3277089) (lf 3277089))) (node (node (lf 120407060603027) (lf 94568469331996) (lf 120407060603027) (lf 120407060603027)) (node (lf 15235375299) (lf 9150539929242110165056) (lf 15235375299) (lf 15235375299)) (node (lf 66527500755045) (lf 6493920521460625080328) (lf 66527500755045) (lf 66527500755045)) (node (lf 3408215) (lf 7231916392896497319958) (lf 3408215) (lf 3408215))) (node (node (lf 15235063971) (lf 12885426216) (lf 15235063971) (lf 15235063971)) (node (lf 6375989319) (lf 1117018059967381604) (lf 6375989319) (lf 6375989319)) (node (lf 2007267) (lf 7969759126551875895304) (lf 2007267) (lf 2007267)) (node (lf 3506559) (lf 108858631045152) (lf 3506559) (lf 3506559))))) (node (node (node (node (lf 77978150488493595035746308) (lf 139647037456408) (lf 882806693040783396) (lf 77978150488493595035746308)) (node (lf 30239724216359) (lf 116553870278696) (lf 30239724216359) (lf 30239724216359)) (node (lf 14698586323) (lf 134702523547656) (lf 14698586323) (lf 14698586323)) (node (lf 2023543) (lf 882780300735184904) (lf 2023543) (lf 2023543))) (node (node (lf 1663115) (lf 136348770959414) (lf 1071975470918910040) (lf 1663115)) (node (lf 8707655931444491223180) (lf 9150620983040286703660) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 104576584825608357357961290) (lf 1130500273828397082) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3293443) (lf 828759097855049740) (lf 3293443) (lf 3293443))) (node (node (lf 10182728842672787832836) (lf 868376) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 12953559227) (lf 17046683754) (lf 12953559227) (lf 12953559227)) (node (lf 1859683) (lf 134703329247300) (lf 1859683) (lf 1859683)) (node (lf 3178801) (lf 101165002719252) (lf 3178801) (lf 3178801))) (node (node (lf 10478164980977407000588) (lf 8412553052910864777244) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 6912811079) (lf 1117015860944044104) (lf 6912811079) (lf 6912811079)) (node (lf 893035) (lf 675614717875765256) (lf 893035) (lf 893035)) (node (lf 3457381) (lf 972859989864153110) (lf 3457381) (lf 3457381)))) (node (node (node (lf 7158066364012550996100) (lf 94567328481320) (lf 8191147093527231856678) (lf 7158066364012550996100)) (node (lf 57727112241189) (lf 1117015860944044072) (lf 57727112241189) (lf 57727112241189)) (node (lf 121510599237781) (lf 137998104789004) (lf 121510599237781) (lf 121510599237781)) (node (lf 66528440295513) (lf 6124985642184786214924) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 647199) (lf 116555346771979) (lf 972888577166475338) (lf 647199)) (node (lf 1433771) (lf 119859250413626) (lf 1433771) (lf 1433771)) (node (lf 6510321755) (lf 138001997414432) (lf 6510321755) (lf 6510321755)) (node (lf 3293453) (lf 675621310113693716) (lf 3293453) (lf 3293453))) (node (node (lf 86871553228934) (lf 981901273039798296) (lf 86871553228934) (lf 86871553228934)) (node (lf 139650863153310) (lf 119853881704502) (lf 139650863153310) (lf 139650863153310)) (node (lf 57731139018789) (lf 1130514570432561222) (lf 57731139018789) (lf 57731139018789)) (node (lf 3350935) (lf 7305604289999667413014) (lf 3350935) (lf 3350935))) (node (node (lf 6375612447) (lf 8412670146501176623132) (lf 6375612447) (lf 6375612447)) (node (lf 57730333745161) (lf 8412724220483030745172) (lf 57730333745161) (lf 57730333745161)) (node (lf 110621361574202983892762670) (lf 909801896485847048) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (node (lf 3482023) (lf 972862188887408666) (lf 3482023) (lf 3482023)))) (node (node (node (lf 13221601413) (lf 1008900880973791243) (lf 8191327237512327004198) (lf 13221601413)) (node (lf 90068884478223274941366282) (lf 126455380754476) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 12618104419557378146326) (lf 693635714730115092) (lf 12618104419557378146326) (lf 12618104419557378146326)) (node (lf 2056411) (lf 7305586270103599759372) (lf 2056411) (lf 2056411))) (node (node (lf 1695919) (lf 136348770959466) (lf 1695919) (lf 1695919)) (node (lf 12953460909) (lf 14630469704) (lf 12953460909) (lf 12953460909)) (node (lf 1008927827197329564) (lf 1130512369127571492) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3162395) (lf 8191048004439824875540) (lf 3162395) (lf 3162395))) (node (node (lf 10330573015638421454856) (lf 136347495776280) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 5033730115) (lf 9372062984415078187066) (lf 5033730115) (lf 5033730115)) (node (lf 57731273252903) (lf 6051162634893771505672) (lf 57731273252903) (lf 57731273252903)) (node (lf 3195211) (lf 7453223278585886048278) (lf 3195211) (lf 3195211))) (node (node (lf 87045020344130017658339344) (lf 11543085096) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 981897982089117834) (lf 9150621008329054142554) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1007735) (lf 7231871349203642138632) (lf 1007735) (lf 1007735)) (node (lf 3375485) (lf 108863999754272) (lf 3375485) (lf 3375485)))) (node (node (node (lf 79791760533807327459983364) (lf 15033171979) (lf 972874283515314224) (lf 79791760533807327459983364)) (node (lf 11068532859376786292748) (lf 94565114118188) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 48933972287513) (lf 1130500273559961622) (lf 48933972287513) (lf 48933972287513)) (node (lf 69826975227999) (lf 999876089398689804) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 1543675923) (lf 11543085080) (lf 1543675923) (lf 1543675923)) (node (lf 16644571321) (lf 126458467762266) (lf 16644571321) (lf 16644571321)) (node (lf 1008928926708908190) (lf 1130525563401519142) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3211559) (lf 7305649324896429572116) (lf 3211559) (lf 3211559))) (node (node (lf 6862900449933387776138) (lf 102265050841116) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 5704851525) (lf 981901273039798344) (lf 5704851525) (lf 5704851525)) (node (lf 66527500754985) (lf 7453151213295266594824) (lf 66527500754985) (lf 66527500754985)) (node (lf 3391835) (lf 891813891356016662) (lf 3391835) (lf 3391835))) (node (node (lf 12013887651) (lf 15033172008) (lf 12013887651) (lf 12013887651)) (node (lf 1695943) (lf 1144050653250650218) (lf 1695943) (lf 1695943)) (node (lf 2023651) (lf 7231916385199915925512) (lf 2023651) (lf 2023651)) (node (lf 9060024344) (lf 122052770775072) (lf 9060024344) (lf 9060024344))))) (node (node (node (node (lf 1335429) (lf 10470121500) (lf 1071957877390688292) (lf 1335429)) (node (lf 88858040197222780681601030) (lf 136347495497768) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14698569875) (lf 1103490769484300296) (lf 14698569875) (lf 14698569875)) (node (lf 8121147447) (lf 891787499989942280) (lf 8121147447) (lf 8121147447))) (node (node (lf 3020136461) (lf 1116994971498381370) (lf 7969885260326791331908) (lf 3020136461)) (node (lf 1433647) (lf 12885426230) (lf 1433647) (lf 1433647)) (node (lf 122610379350219) (lf 1130512368456482842) (lf 122610379350219) (lf 122610379350219)) (node (lf 3547567) (lf 909828289194442764) (lf 3547567) (lf 3547567))) (node (node (lf 117108525670547) (lf 102259413696536) (lf 117108525670547) (lf 117108525670547)) (node (lf 12953559197) (lf 116553870278710) (lf 12953559197) (lf 12953559197)) (node (lf 106993846205060452603936802) (lf 138002266783818) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (node (lf 3309873) (lf 7969885233938512265236) (lf 3309873) (lf 3309873))) (node (node (lf 121506572230805) (lf 864776897476165660) (lf 121506572230805) (lf 121506572230805)) (node (lf 126457193447558) (lf 1117018059967332424) (lf 126457193447558) (lf 126457193447558)) (node (lf 892973) (lf 6493947543058389352456) (lf 892973) (lf 892973)) (node (lf 3424615) (lf 882790193923620890) (lf 3424615) (lf 3424615)))) (node (node (node (lf 2483101701) (lf 9328574504) (lf 909828290939273254) (lf 2483101701)) (node (lf 26940786647049) (lf 1117019159478976552) (lf 26940786647049) (lf 26940786647049)) (node (lf 9003002018649834406036) (lf 1130500272888872972) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1693419988130267224) (lf 7231790286609372577804) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 1187975) (lf 119855827992666) (lf 1187975) (lf 1187975)) (node (lf 1958063) (lf 12483117114) (lf 1958063) (lf 1958063)) (node (lf 6510321749) (lf 122053643190304) (lf 6510321749) (lf 6510321749)) (node (lf 3260687) (lf 7231799298206673846292) (lf 3260687) (lf 3260687))) (node (node (lf 18143619768341) (lf 1008926169741606936) (lf 18143619768341) (lf 18143619768341)) (node (lf 1581121) (lf 1035953265466703926) (lf 1581121) (lf 1581121)) (node (lf 107598678076773038304034852) (lf 108859906392134) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3473729) (lf 792716001010778134) (lf 3473729) (lf 3473729))) (node (node (lf 10671579287) (lf 8412697168098940895260) (lf 10671579287) (lf 10671579287)) (node (lf 12101532535098123534344) (lf 9150611997831264501844) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 17114718415) (lf 6125057697579801018376) (lf 17114718415) (lf 17114718415)) (node (lf 3473779) (lf 891802890870751264) (lf 3473779) (lf 3473779)))) (node (node (node (lf 1105927) (lf 12482723851) (lf 7969786166841337839658) (lf 1105927)) (node (lf 6862972516324592599178) (lf 94562832269356) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 8120901717) (lf 1130494775867523092) (lf 8120901717) (lf 8120901717)) (node (lf 1711434936395595868) (lf 828747003226963980) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 2214731789) (lf 85765531074584) (lf 2214731789) (lf 2214731789)) (node (lf 1466419) (lf 868424) (lf 1466419) (lf 1466419)) (node (lf 8523620447) (lf 137999715991588) (lf 8523620447) (lf 8523620447)) (node (lf 3391773) (lf 792714901499150356) (lf 3391773) (lf 3391773))) (node (node (lf 85231410240267290920763402) (lf 10469310492) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 13356277955) (lf 1026926274868215872) (lf 13356277955) (lf 13356277955)) (node (lf 108203214755541699262988326) (lf 7305541231908302716936) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3490125) (lf 828753600967917590) (lf 3490125) (lf 3490125))) (node (node (lf 87046201075363972785569808) (lf 981879282806915112) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 1495254456089526340) (lf 9372063002007264231514) (lf 1495254456089526340) (lf 1495254456089526340)) (node (lf 1007715) (lf 8191102041038283653128) (lf 1007715) (lf 1007715)) (node (lf 3473789) (lf 12348882976) (lf 3473789) (lf 3473789)))) (node (node (node (lf 79174032212100) (lf 15435874315) (lf 972885284000301124) (lf 79174032212100)) (node (lf 97318390292621) (lf 954857686116761644) (lf 97318390292621) (lf 97318390292621)) (node (lf 66526963769369) (lf 1103489670912180246) (lf 66526963769369) (lf 66526963769369)) (node (lf 140204310388959) (lf 7305649320498383061004) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 10134659219) (lf 1026915279751708696) (lf 10134659219) (lf 10134659219)) (node (lf 1414197357163462698) (lf 125359358771296) (lf 1414197357163462698) (lf 1414197357163462698)) (node (lf 1144036915530023070) (lf 1130500274902138922) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3326247) (lf 7453232284685629177876) (lf 3326247) (lf 3326247))) (node (node (lf 8043618172539877081226) (lf 119857237147676) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 5704818693) (lf 116555346772040) (lf 5704818693) (lf 5704818693)) (node (lf 57731139051561) (lf 5682272789415183171592) (lf 57731139051561) (lf 57731139051561)) (node (lf 3539291) (lf 101165136936982) (lf 3539291) (lf 3539291))) (node (node (lf 55528357437477) (lf 16643981352) (lf 55528357437477) (lf 55528357437477)) (node (lf 14966972619) (lf 666607519493423112) (lf 14966972619) (lf 14966972619)) (node (lf 2056403) (lf 792708308187611144) (lf 2056403) (lf 2056403)) (node (lf 94560952975371) (lf 7453232293481722200100) (lf 94560952975371) (lf 94560952975371))))) (node (node (node (node (lf 1335431) (lf 954848892238331932) (lf 8191327236412815376420) (lf 1335431)) (node (lf 88859811120685952352403462) (lf 1026937269984591912) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 102762974726248130400632900) (lf 1130522262853320712) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 974951) (lf 8191327221019652587528) (lf 974951) (lf 974951))) (node (node (lf 6346382602072256233604) (lf 125351037042695) (lf 8781623064364780814404) (lf 6346382602072256233604)) (node (lf 3154468903) (lf 15033172022) (lf 3154468903) (lf 3154468903)) (node (lf 122610245066907) (lf 1130534358689366042) (lf 122610245066907) (lf 122610245066907)) (node (lf 3227913) (lf 7305793435686459179020) (lf 3227913) (lf 3227913))) (node (node (lf 116558702747794) (lf 116553870278680) (lf 116558702747794) (lf 116558702747794)) (node (lf 12953542815) (lf 126450682888246) (lf 12953542815) (lf 12953542815)) (node (lf 15504007363) (lf 138003608961118) (lf 15504007363) (lf 15504007363)) (node (lf 3506487) (lf 8191264177221939052564) (lf 3506487) (lf 3506487))) (node (node (lf 990878240020267148) (lf 1008892084880998428) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 57729259987013) (lf 1144040757645852744) (lf 57729259987013) (lf 57729259987013)) (node (lf 1957999) (lf 8191047997842755108872) (lf 1957999) (lf 1957999)) (node (lf 3359083) (lf 7305649328194964455450) (lf 3359083) (lf 3359083)))) (node (node (node (lf 2483200005) (lf 126452897726504) (lf 1071957877524906022) (lf 2483200005)) (node (lf 10920940892388331929636) (lf 11543167020) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 6376071239) (lf 1103490769752735756) (lf 6376071239) (lf 6376071239)) (node (lf 1121531563521802424) (lf 8191020978444014092300) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1302667) (lf 1026943867054456843) (lf 1302667) (lf 1302667)) (node (lf 26941055115281) (lf 119859653066816) (lf 26941055115281) (lf 26941055115281)) (node (lf 6241820701) (lf 1103473179177041956) (lf 6241820701) (lf 6241820701)) (node (lf 3227925) (lf 8191029990041315360788) (lf 3227925) (lf 3227925))) (node (node (lf 48930482233367) (lf 1117012562409111576) (lf 48930482233367) (lf 48930482233367)) (node (lf 175926222913568) (lf 981886979388538938) (lf 175926222913568) (lf 175926222913568)) (node (lf 1099008066820260004) (lf 1130525565817438282) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3162439) (lf 972859988789952534) (lf 3162439) (lf 3162439))) (node (node (lf 14966579351) (lf 8412724189696705167388) (lf 14966579351) (lf 14966579351)) (node (lf 6107521091) (lf 9372062998708729348180) (lf 6107521091) (lf 6107521091)) (node (lf 1958125) (lf 7231862342004387381256) (lf 1958125) (lf 1958125)) (node (lf 3408249) (lf 792724797103849504) (lf 3408249) (lf 3408249)))) (node (node (node (lf 581639) (lf 1105992) (lf 7969876238833885413418) (lf 581639)) (node (lf 837765199679471754) (lf 8486340038001930223660) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 6510288921) (lf 972858891627593748) (lf 6510288921) (lf 6510288921)) (node (lf 2007277) (lf 7969687071156861091852) (lf 2007277) (lf 2007277))) (node (node (lf 3288604689) (lf 1008892084880637976) (lf 3288604689) (lf 3288604689)) (node (lf 102266595197074) (lf 123159530176596) (lf 102266595197074) (lf 102266595197074)) (node (lf 123710025195727) (lf 1130500274633703462) (lf 123710025195727) (lf 123710025195727)) (node (lf 3522845) (lf 909808493555613716) (lf 3522845) (lf 3522845))) (node (node (lf 87421711769747) (lf 1008892084880736284) (lf 87421711769747) (lf 87421711769747)) (node (lf 13624729795) (lf 1144019866924679232) (lf 13624729795) (lf 13624729795)) (node (lf 1071983720075411622) (lf 5534689829625983565832) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3473749) (lf 747680008495218710) (lf 3473749) (lf 3473749))) (node (node (lf 2886000675) (lf 1116987273641295912) (lf 2886000675) (lf 2886000675)) (node (lf 1695823) (lf 9371981940512506298464) (lf 1695823) (lf 1695823)) (node (lf 679987) (lf 828755799051681800) (lf 679987) (lf 679987)) (node (lf 3383707) (lf 107759119400992) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1138699) (lf 1138794) (lf 999907981276201030) (lf 1138699)) (node (lf 103915728511141) (lf 8486484153190006341676) (lf 103915728511141) (lf 103915728511141)) (node (lf 15034163412) (lf 1130522263792844822) (lf 15034163412) (lf 15034163412)) (node (lf 1148555360443678942) (lf 828753600296828940) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 10403111059) (lf 12482723864) (lf 10403111059) (lf 10403111059)) (node (lf 12685107371) (lf 139653010145376) (lf 12685107371) (lf 12685107371)) (node (lf 12986944728738600517664) (lf 1130525563669954602) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3244331) (lf 7305703368091958116372) (lf 3244331) (lf 3244331))) (node (node (lf 51129505521691) (lf 10469851164) (lf 51129505521691) (lf 51129505521691)) (node (lf 116561454579844) (lf 1026940568519524424) (lf 116561454579844) (lf 116561454579844)) (node (lf 61030076801099) (lf 6272568599774962565128) (lf 61030076801099) (lf 61030076801099)) (node (lf 3408225) (lf 882787997316579350) (lf 3408225) (lf 3408225))) (node (node (lf 94569074278532) (lf 102259413696552) (lf 94569074278532) (lf 94569074278532)) (node (lf 16040845519) (lf 1103464381204840456) (lf 16040845519) (lf 16040845519)) (node (lf 1728691) (lf 909828288926007304) (lf 1728691) (lf 1728691)) (node (lf 9060286488) (lf 7453250307880231714852) (lf 9060286488) (lf 9060286488)))))))
set_option maxRecDepth 524288 in
private def p33801 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xacc67a80c70502343414c86510c9a0cb419b868ca303312c02691a300e934963e586ec98c7312c12582811a1a09ec681804d2346467c8738c249897312c05f91aa9897312c12591a5197a035c15480810cba19648d38d03052634948d580c5038206f40dc8d45190a327c0be9181027a04dc631518180b645c48c0919101660a7c1108cf4a357092c8d282a90ca219348d54c6398c6309402890e49a4b092c8d282a90ca2193469291aba31a0cc2692cc4b049632f40149193193e05f48d38d030cba196414981e119ea0a7c02e802d01ae4604040864f019a07040de83cf1a8a32146a0917101e6123469251a98f9a1b428d3cc4b0496469465e80d723020aa404082610ca2193c326827504be336c014802d007a464c64f817d01321a9c34186cf234e0cc406681c1037a0f3c6a28c851a8203cc2468158a34f092c8c691a58cba19643288291052a023415791a0a347092c32e86590ca2193405a80b901760cc416680e505220a548d0c1e304bd1cfe3e5873e9a4b056405986d10f9a1aca125c24b1a49466e37081d0a32303cc8cd51758ca2193c0b9c08b02e5092e8c58d030ca21934125801b003a018405b80c5018e1c846128331193e0d1465e9175233e3432125c6510c9a46441258d0d068a0cc48cbc0b905a9092e8c58d030496098c66d8265189601340449191197a465c612919f02f245b404f519f80b2037c8c08299010a46640e081bd037235146428c9f22e204f48cec0f30166466e35886b30d061a1c37086d103a2134c0ac51998ca2193419a5197809a46560708074a32706e439051918496462c68186510c9a02ec06080cb052e0acc1548cf51a1a098c1328cdb1896013404f8179065a0cdc65e91850d1b1a340a1813d18c632148c7c0f7025d1a3611880df2302073c373868d0e2a0b1a8c2c075184945de096806d0d821f2c34d4d3b821e2786371884d8f9a1af2125c84d0ca219341258334909b4614426424b8496278415982a919ea3434115820119b52136327884d017207040de81b91a8a32148bb8d412216111469d518d868a34928c5c651230702348c151898d221bd28c2c64f017e03340e081b91a8a327c246918884971944326824b06592746021807490571f843d0c7d30f41092e692833713ba19444e8882f230a340c125882b105a193c4eb8209068a32f468680df22fa0f7c1e19189879635028c3c6f501661a4435c517f8ca2193c8bf51858ca2460e157825a8413460465e42018402005c10451818352194432781ab035a327c642808b22fd27868b789e0a2ff03fc0bb517d858245ee059870f22f31f2c3585177993e32f48ba865d0cb6193c246896b0346068402580a2a2eb05e40bd817d18c6312c8b9c04b013d45c632783e707c634ec8858d40a2df194432680c5018e0cd24f0c65913c2458615485c493c345b4328864d065a0cd40e08d4522c230944f08d25068a3434118823719ea459c66d49e18c9e19344f084d913ad45868b08074a2db1944326916b817202ec19a516980ca0acc8b3c1e1044145962188120a2c70d2419851618cb217d42f280470092150a8afc01922bb00b40ff515b809243828acc6730d331f7434c87cf8f9e195a390c6510c9e0cbe0458176865b0cbc065832c8d2f194432682b70b7a033419841ed8d2e1c820f5c1eb03da18028abc4bb038e13fa8aac6130ada18c28a9c611227d1a4e3e086930e6a0ce28a1c61f071e112a280c6570a02450c3e846958f061a548a8c7390675453e878802ea29b0134101514b8c3a19d28a4c1cd0675451e19d82e30e621c663ef8718a28b13f43ad91438fa61dfa8a0c1c9067544fe32286748c6b180c31a513d82520b8a3dac7b50bc11d763e1875c8edb1db43ef86d48d971a54365513b80d6118c6c551398eea1e1439551378eb244d63ef876c8c77182431d51338d261c741715131889644be3ac87658fbe1d92896c5230c0144ae16982cb01a1148e014802b0a4544a60f882b104b1449e311845f224b04a42265123862e19aa890c5ef0bce11ec31d511f8c62447627e911b8f821f0c3c051198c1614f43328434a22f187417051158c0e1154204841ea2270054015837ea223014c1c3510f83ca078c881510da20602340f182af04b1442e04783f506be0f3a884c11b00520812883c2c3220b1bb43e5870e861b1944188830ca20719441865101817202f427750ff8c9a43f618a866aa1f7019c1c950f98f521b1287bc0c3019200ba87ac6050a6e43ce32b878d0f861f52878c1e503ce1802877c06707ea0e4a876c62509d943ae1ff80d0a1d303f420c50e780c201d23bcc7cb0ef119063048640a1cb01840738078a1c7141c33544f19836123461043c7811e0d641e3439587de019c1ab839489db13c406684eca1c301840748076878f0fb41e350df87de0e4a86ec65706721f443e98732a1b712cc32483c10b1e123c32b876d21b31f7c3e750d78562096a86ac6030c6614cc869c7bf0f171f4c3c550d18cae1c243d787d6a19f192425983c1092943363de90cb8fbe1f72864c6030c2a119431a50c7820e05c2862c6030af211cc31b50c38c06185c31a50c18822104c01750bf8c960b6417b422983d20ab411450bd895e1924269840d091d42ee22d90b696ab11742308b54a17311742308b1a847f084411f46318c0618c285bc38f0761) (ReplayFast.packedGroup 6 0x6f40974cc3a31620b48c991bb23f6478c90289dd2402275a4eecc0b194a31b4118813d11d1275e15b829b00ba19348c283df0b7a151c88391cc905b47ec15b91e3240a0a6c105805d2316193c3268029004600ac41680b9019a07042de83cf0a8e481c0dc809f237607fc8f88cc30c9e275c4ee917b07864752903c0230056193c06683cf00520a6c105805d02be46ec0ff91f113ae27748bd83c3240d20b60158023005247ec15b91e3240a0a6c105805d2316193c326865106620cdc0ff91f113ae2774416917d07be0f0c2de83cf0a8e481e8ea8cfca40b47ec15b864d0ca206a419a5203996606b463e5201846208cc61151dfa3be31940d58c66a3ff06a465281ab035a32348bf8c6ca3fb159488591d4a3f70ae48ee46fb8f961bea8fcc1c109ed47de03080e900f947b63278cfd221633ea341c05d053a02cc35886830e1e47b28fac08d055e194412d8261230947b6328864d23d947ce3dd86f0a3e308ac1188c069943197432d80150086011c0229193234a30bc0d18ca118a6321c0c08269045625528f7c1bd0269475e37291c58f761a7a09ac063026933a63278c1b22163062660c05d0462475a413c24b053a1a34328864d13a233a46608063037a0cb419a83370182033c1578cdd025e45fc6458ca3035647ac32e865b0c9e193401580f7079e315c0d08ceb02f6160441389b9016612343588cef0d0613cc37084f903a533063468ce913a231ac66081ad194533a6328807f010602146458cdd037247124e8c0d301ba302403089d0998347bc3468c6b00b6092c8f5829d01661ac434186e1198233746518ce9027a04dc6048c5700f70184022807a99d31944327864d065a0cdc0ea84f909da33bc22284d309ae33a45ea910b0b0233aa660c651011a0abc12d825f234a005c00f81e3198208dc8ca8c08a3df1a34635805b049647ac14e865123de337404682af04b6097c13080291946464c06f81ad1916020c8bd51ef8d1a31ac02d824b23d60a74328864d010a328c06f81ad01661ac4341870f23db0cb419b82c6a3d7193c1f283e9186733ac8858ce893a3037406c8c0913a230ca391c7df0e4547a60668334a3cf193c8f2c08f0795478e06f80dd1809478604480a2a3bf06b40d88c86a3bb19642e251d7806a01b2354c7cd0d5145ee8bd82c2a3a7193c6458c990aa2442c64b50d98bc2195c86c87b0a34f1a6433a46b58c061a648a9468b809a027a03bc0870d1601740de91d719fe194432681b300ee469a345c06301a6037406c8c0b13a230d203bc1bd23ae33fc24681b3010e01748bf82610d0e02cc06980dd01b2302c61a807723a51a1e130808700ba194432686b30d6a1a1c34586d10de20864004916d066a05640608179012e029461a51db810a01740ef91cd049e1bbe37787cd0df947068e086f0a3b301748e651d787f6471a8eacceb1836473406e9106a3a70224021809e80ef018c03b91cb8cba196c021804503491a461f691ca800f1bb437a86830d221a6c3a18006a3a31ad4059474181661ac435a86830d161a6c3a08007800e01c28e7c1d904bd47360ef8218a39702248e4c64f0795471e327864d09ed471639082af238700a412f51ab855e097a8d1c64f07ca0fa48c6cd07221634128bfc08b22fd25ae036800302591c4604c82c10d521f34388468d84961a344b54c4b808a01d2618c08f07da03424b5d1a523160acc032865d0cb61944327864d065a45b419a8221066e02fc06681a9038206e400b802d03b207840d183cf231a30c46538c8f186e331467b8d091a0e05f4246826712d530c602d8cc31896468c13182651861312e02d8cd12356312a661c65d0cb6068c3278c35198632346528cfd19fe09a40be848d12d546360de80bf23164634636468d856601948b3868ca1f343e405946c38f761b0a8e0c7bb0d6943e635b90f9025946fe05986b9058a1c5e3488716a37b46f464d81b518c946f60d881b31901001e0038390a377020c0428c8ca373078402681fea36f168452751b5991a06c463651b38f961b028cec05b233946c602d803701b604f48bcc06d016645e434d468d8d1a46be15991ad80ca08828d5c23704c6468c03a8c1aa3470a84042864f07ca1604540824f0dfa1a1c35980b301be321c2468cb8a31b00a48c9802d0c9e03340e081bd079e31bc6348c6518fa32041318581091a2a02346c65d0cb20acc044868d051a46328b1c65d0ca2193405c9162a31b005c67ac08901ca028a501c6510c9a092450485a11405312e15080851a0e33446598d3f04c6037c1f5917c8d1b194467a424b8cba1964328824b189602243468209056646341468cf583d2097a612c6510c9a0d1419642098d1a336c62591a319ea08241168c24841308248d58d0d231b1944326918c984b309402190e6a31b463419651ab8d1a33d462580890496098432e86590ca20ae414682af04be00a48c98c9f010646ac8c280df197946ae32882af1896022412f801f23460f7c8b880d1038235128c2c29b00ba194432691a68d1b312c8d1824b04c21944326827b050201346818d0d010a0a6434680c5035207040de8d45190a32f48b8805b01be45a467a9185234f45f48cfc3370659461611891848d1b312c3468179009a468c8c0c0890141318e0d8812c8d1b32f463180c70d1a4604612468d9896092c13d8d0318c6)) (q (ReplayFast.packedGroup 6 0x1ea4344869f0de21adc38a8c8900da08c4107820d191e342404180f30166003c1f1834b246d322606d81a9019a01640008c890462083c68480b307c6479c6834c89819a032c062805919123314684829f239a11142a383991a09322606d829b058d30ee11a8d0a8e0306a406d813d03aa193436081c10c9e1c041188d0909a64922380c1a901b604f40e7817903aa1b140e081b9017202fc380817d0d863124669804d01411c063618c9a8de7014408d46c58ca21b0409e80db037206a406580bf045a30dc34f87bb0dca1c4c0ea81cf0d8a323c14d82c104c2098c12d8c8c8d8b05e40e0817b02fa1b0c6848c4918c20a6c160826111a51b0e327864d09a6135c51646c1838204f406d81b9019a031402c8c251926347c04180f30d82332401b81db186e1a6c3e58681001e0d2c22283931a251b060dc8c93010604f406d81a9019a02fc02c9227245233e48c8829f01660f8c8e48d16842f06e40d48d010d82323c6498345042d1b060d48d01027a036c02c808301e6488436186c10d8a05e40be87cb0f52085c34d86b70de630dc92883450e0130de02c822d006e01b2380cc3b0d163322363d1c50e25086e3268651233d085e09e80db037206a46808701191e086c6449227191a0a7c9078216843704f406d81b90352033406580590c9a08b40ed82170d8e0a8c3bd8c9f0dea086a380c1a91a02335c09e80db00b2020c91086c10d8a1f2c3d4869b0d6e1bcc3808c3724a200cc116806c9a0304f406d82310536085a380c059027a06a491086c50f521bcc36087cb0d36036c06680cb0c9a1c04680821700da0a8c00280372416086e10d85470b79340611682351a01482e681922719b51c0602c813d0352488436287a90e02020c06d80cd0172032c0ef829f05aa098412781c1247d335e09e80db0352032c02c920b0106488436086c50f961ea434d86b70de648cc118822d046a49449048cd6a4a306a406680cb0c9a33140ef829f0166087c8d185470b7a3432919c13d01b606a406680cb00b2193410b806d05360a7c1518005006e331410d92330a8e16f4681520b827a036c0dc81a90196482c10b829b053e323c9198c8ca41706e40658231045a482c647524f819a02fc8e4524d810a0204043924b986a1a4467e524989ae2502923c0cd019619341f083e51a6635148e7c5590b7945c602c8039075a01ba668c3e307d60f9c8b885bd0ab20f2c6974ccf8c9e33448858445199d459e06580c522cd45de11b823d19ad25ae8e78ca4842f0164363877b0dea085c004800522ed1b1e02c86a30d8e25aa8e0c3eb22e108768e0821c9a03335c9138d008e1f02cc35887cb0e1e0b1a922c26105a9490e9198c28a483193c1f183e718fa442c63d523f853e077c042864d0d6e1bcc059821f0a8e168c2de91711a8948f6326865105522552662c651198a33dc8d0c08d234148ee07b9238a44f078c913523980c606fc0985237879e341a91ac1e305211d163978744a4670224328827704b548c60f181fea45f1acc059522d8c9a1944196522b811a4802914c17902fa1a2c61d52278ca2023413a825c996b0ad42e24c7f996a31fa912c62d05d9488e02c80d5013201bc8e286aaa44303cc096521f895e10342698490a20f0194883521d83720aa4198521b810a093267dc60319f5484e2d985f50bda484a90cc72101f2069a90bc0292325485615e833ea4270fbc2ad52018ca24802908c1b522a60be43f087258fa61c92361c05901b606b40e7812d0d861b92907c2351939483603383ef06ae0e4a381c7030ef61aba905cc892413038c14082d48d17022407182810d15481e05d80b9066148163e08734a40307a4156825ea3bf243c57291cb821a25fa110c2a704414616319917f8cae1efc3e987d08df31ebc37c4cb5996a319c0a48c00996b050409f8c0498ff31fc65a813d183d45ce05c80c5189504ce03180f70265441e153916698ab31543288ab698ab31545524cfb8c2218ca661c82719bd32863f0876f8fa61dba62acc550c86330c8a58ca10fc1330e32784d915e132863e9872513ad31563268b0e98a7167c2e247c18f861f02628c6b9016530ce1f884f6985f1dac3c287e68eb71f4c3ad46758c36135c33a4c2b8116194412e825b0052032c3904c278ace43524eec1b722fd275e16c82f88fbb1f7c3ee91528d7b1af43e6869c89e332342c08c9889b713c4601415582aa136c64d49d587e603424e8c29905363372478c05b1816340467d813d074e01ca2f2c5e50572209c4e789d5056e275c8ef918b2376193c326865122de0cb419a8337038223c46358cdd13a233bc02d8299237e0f9c1f18c3291e3088400b81e121c223c4611823719ad275e3268651037a0cd24eac2b9104e0adc326865112ab06e419a48f581f2464a478c239047a302460381e103fd234e05c80bf22e520b641688d3184e05ec61548d3830605f4628482d98a6321c0c08c2e8bcb20b490291fb23160ae432e865b0bca17dc87080150086011402380491942464c09781a30876037c46988f5237608ac47848f598aa04dc63448f1a316275c4aa89d5021a3162469c8e904561944478864f11ea011c8e58c8902a6234a416d20523f6462c32e865b23c620b400a9193237604bc4ee89d7046247c46028c01009a01440d18bf517fa060c09b88d2905b20b4661812f80c6) (ReplayFast.packedGroup 6 0x33dc2c08c3b14510d4e1578352968f1a3466f8d0d0cba193c2fa85ed0cb219441c485510aca2f345a38a27045a2fc412185810492341c53f869105212fc667b82af198928ee327918c940b08c466146f58dea08224b5cbd509ae2f0a051c2cf014523c607580d091a7002c32682a90ca20cc41a28caa8d6f002c32682a90d6d087610e80b2904f03ac413474f8f9a1d3a413c08d054a03423d9c2d101a11c06345824a82ab0554327864d00161c0427b46b385521aca3a0c64f0e27023c1e7470187e2055237ac29d0546337a361c065054e0342341c2b106a50556387870102aa036c65c41558d161c046a28d3f07ca1c4c67f858102aa33bc361868c82ab1a2c3808d450106054432686510dea34241188a3b0d06055450246f58016193432882a90dea0cc238ac2af06690f2e04783ed07951ace047864f0d651c06380870f87da479a359c3ed01d61acc1e74701891a1a2c8e081b30106350435d82b305521c3c3804713855e1aea35cc0b30d721dec3d585ac8e1f036c659470199d6341c37ec2310d050d5606e83e106a91bd61a28d1e8da303741f3854f06a90d4e328808d04be007c32e86590ca2023412d825f01a2078c1a946bb8016466235bc65106691ace01080d08bcb098c2f2468b801619343288393856e0cd21a9c0e505290d2e328808d0562097c016864f07f20f3a126c3f30bea17b4326808d24020ac42b085bc8017002c10bc0dd01b61b44653400b801606e406680cb0c9e1c4c10b8c9722161adc38742178382002c915824d0dea092c1508217184a33e2126c6f50016085c3898353184a092c35d868b0c9e442c0dc800b245646ec0d4805901661acc3e6874f049a0d2c3808d1686970334062834b07251aee3898d128d17002c9158cf88cdf1aec059424d83820932128d1ed07ca340a126c713042e06e4005922b237606a402c864d0ca21d041a981bd0dea092c15080b30d621f2c370824d04a2320438a8cb884a30934005922b0e261d040dc81bd0dea092c150821706a646ec0d4864f091a19bc8858cb304a231f2337c7130372002c91591bb035232bc63d8251827a4672126c1b9001648ac8dd82170e260d4c0d480590e821bd412582a101661acc3e686fd0c9e05e40a9824d04a234ca126c15302f206e4005922b2376085c3898353035201643a081bd0dea092c15080b30d661f3437e864f091a19bc8858cb318fa05ec0be8c5d18861a2c4698261049919be24680cd0cdd0d4e32785c1238234cc923835284a332e4885817b02fa34fc6308c490b02234c13082508e8347b42468cfe8e2b04f48cf81ce8e2707040de8217184a31d42228d1e849b06e4005922b2376093412881dd19b6334c2c08cce8e1f002c91581b909e331542788c9e8e0316041e240a1817202fc05046f58b82085a368cc2519551b0e6128d1e842f002c06680cb042e06f40e0868d18de342435b84451a091ade32691ce86ab08f41d383548cdf479c697435580b21d0210bc35500160334065864d0b7a156410b81c1195e32e40de844518cd0d56346800a86a7442c69f42178cb2171410b81b9001648ac8dd81a9019a032c02c864d0b7a15641aa82610cde0a6413182650d8607046a1835318921adc348869b1a7e1f2c92386c58d6202ca361c00b0d8606fc8b38cd28d8704f461491b918d11ade05c80bf00b201cc03683a70062028c620466f8016085c915866e86ab002c10b922b06aa19be0e08cfe86ab1964005865d245617941488691042e0a640e0800b019a032c32685bd0ab206e491591bb035201641a98d331a7e0f848bd42178016033406580bf0c9e193466886590b8a002c1a980cd019619342de8559037248ac8dd81a900b248b419b821705321c3a10bc00b245a0cdc0de922b035201a4636813d042e23c21a9c00b22ce45da005c1bd0015083e8dd8c8d03be190a005c1c1041e06e40d480cb017e01643288c6518d6320404186b72482002c636825f005a078c634822d06a6321415183550c86037406a924318dd0d5606680c50a8e15441cd8c7a86a7083c0dc8c650382320405f80cd0ca2032c0058c6d04be31ac0f18c69045a490435b80830352016432685bd0a8e0d54321829b06a5190e8c382188017083c0e08c81248231ac35b81b918ca020c0d480cd01960164326829f001632142de85470d86086437a877b0d7202cc1aac0dd06a71704637400b841e31ac14f81c11902490435b81b918ca020c5f881a900b2193c321864d0ca2493c63e848d0b022f545a4866f05ea319c06d80b30d661f3436886fd0e9e093c1e2859700160d4c1aa90d902fe0562361c23519051ade06580bf0ca207640ef825f18d9086e14d80cd019619342de854704324414163420f841e070465c821b0d6e1b0c91686c505360a7c6538ca50de30b3c8c546c58372321c04181a9019a032c05f80590c9a19446558345194e03743628cbd0b7a151c16387130f761bc410c91cd12d51b1665383eb0d051b0e11a8cba8d831f4c3d985e08d6f328c107c21b041e1adc6128ce28d6f070410d820f19de04f406d81a9019a032c02c85f50bda193466f88270b7a33c42b0823d042e01cc0369171075e00c401a8ce519da315c34fc35708620dfa10bc69f0f761b9436181d4841f070409e80db037206a406680bf00b2193c10b86c10d8a1c0437286e70f76))) (q (q (ReplayFast.packedGroup 6 0x56e041815a843f017410f421980ba0862096c05b0259109630384248847181c21144218c0e10821e2c087078918ce30186328ce3191433842f78c960bda24ac64909291246324849085fb192c17e42fb8c960bea17cc64b05f118de3018636883f181c20f46738c8a19ca29bc6050a6d14c630285308a67181429947a580c6312a3cbc7c30f691e363e187968ed31f0c3b4471d8f861c72364c7c30d911e163e1878c8ea31f4c3dc474d8fa61d42383c7d30e0d1b5e3e986d68d131eec34446eb8f761baa35fc7bb0d7d1b163e586c48d031f2c340473d8f961d3239dc73d0e751cb639e872c8e1b1cf438646df8e7a1b7a366c73d0d991e0e3c287828eeb1e143ba476b8f0a1daa3b0c7850ec11d5e3c287568e971e143a546dd8f0a1b723cfc7af0f491e663d787988eab1ebc3aa47498f5e1d223c7c7af0f1d1a3e3ef868e8f3b1f7c3cf47958fbe1e52397c72f0f591dee397879c8a2f1dec28b47a98ef61eaa3cdc77b0f351b9e3d486e68d0b1f3434246578fb6195a3e8c7d90cad1ee63e886568f6f1f5c32b47b18faa195a2f0c7b90bc11e1e3db85e08d1f1ec42f045178f0e145a007c68f001d1a26344800e8d0b1a1400746818d02003a603c2af0642097a602c0f300b6318a358c1ab0d61088603282209807192490f46758c8a19d2600c08d22512ff603390de814f0224053453f8c1614fa1e4c08f07910f3604783cc844b0194112422380ca088a113c065044d097e046825e84af023412b4259811a096212dc08d04b50976046825c8cff193433f44378c1a10da252c64f0949129e32784a68953193c25444a38c9e128a03ec06100f9027e044809e814b0224052413180c604c229ec60b0a79151630585448a83182c2a045438c16150a21ec60d087910e63068438886b183421a443b8c1a10ea31ec6090c7918fe304863e97eb022c8634171811605c20b7c08b02dd05d604581748957193c255439780ce0e5a1ccc067073101de1dd807697e3002c6744b478c4e18ea51dc35f21dd28a602390e4845301941144a2780163082504c00b183d28160058c1a9407002c60c4a01801630524dcc00b181921060058c0a905b002c60447158016301a384c00b18091c060058c008dfb002c5fe46f580162fd2378c00b18051b3e0058c228d770adc4ea46b782920742359c063231d1ac604180f102f6055a1cdc7af0e11092e06e8cc0833f0c54146419d833e19a40ce4209841205f40bd8e3a841339ac0c08ede8147019c1cd4077a47a1934328832d0de201dc61280a30b4d01de1048c550552193432883350382309432e865b0c9e068c3588077049626e203bc64d0ca20cd40e080768d63002c26d86b08147010c154864d0ca20cd405f832d22da028a104cc2519f216042e082088d63002c6028c550cba196c32781a317ea05f44dc46918f961b3a346c08101b209a401e80988d1703bc09b812c8d0f00ac1c245a7801630422d1c05b00ba31aa278c0b9017a13da1e7c08d21ad0e4e15885bc80f3018403c4353819613da03cc04700f1094602180612329092e8b9882c842f03ac1f780d0841f103486d417781d602ce1f880d080eb007c00b807480ef123468f400b8c9a194400582170016193c32686510166023c03b817700562d1c1e7407780ee002c3268651041e1c54646420f8d6e01dc6478c8b0462193c059910b077631542fa85ed0d16092c2b291d31406276c34891a48167002c3278651041e022c0bb80292356083c4ee868b049602cc03b8c5523fe1604901420f801619343288715001619343288352816702cc128820f00161934328821684a3002c3598686841f02cc047800b0c9e1944107817700562fc41e7420f81661adc327910b00ee01642fa85ed1916325c647823105360944125856507d21544107884123e902ce005864d0ca202cc10bc2b3066902ce10b800b0c9a19440598297066902ce005864f0ca20e4c0458177005246ac05986b700ee315402c80690c9a1944278824b0dea0fa41f291eb0b46169c8f68231141209248ea44f181660f7c32786510726022c0058177003a45d447a82b70d1902ce35d82af016602140438cfc816701dc62a86b707261aec15782b70dea092c02c80b30d621f2c34d84f10b021bf467543938d6e01dc6478c9919160e4c1f28700872708c403b8c99010e002c326865123ea0d4e1c983528ddb0aa419a42518c9e442c03b800b00b20fe41a5874100560d643908c95191e325c6458c8d00720e8406e823100e21a6c3e586ed04a24732469c26105851bd66838cf70b023432346c0d10cba196c07281a68d0f036c06e8ca689e3193c328808b001605dc07c89dd19ee31646368cdd027233021a9c07709e109462a78c9c82ab1cfc34d40b18116470c0bb407780ee036c06e8ca700ee036c469407782aa002c35b807707be02c4345824b0d1a1bd41f491eb06a6094411886868deb468c686468387be1a0a03bc6b702aa28ec345824b0d1a1bd403b8a050d0f0164034864f0bea17b43268651140228b451485a1049216048fe8a2680ef1adc345868d0dea092c51d81550106054400580590c9e17d42f6864d17e20d4c66e8231145a28a42d08a270aca0e248f68077236a02cc343917a97e3002c3268651168f033c19a4a3b8d6e0554005864f0d1634343468cdf168e341451d83ef06a6) (ReplayFast.packedGroup 6 0x20169368805102e215400980b521ce1fec9388859106621b40a98129011635dc0358862a4e3023c04584c524e1201693b880510a949de40b87fb021a21a2402c869102e21640118013023649b44029276a4f33ab4713817d1d5d49de3fd808b10da054c0948eaca27b188c89e4805818200948d680bf011e022c93d84a709521344203880509c20cd2402c0230026046c93c9277100949ee01180130236130c93d8870a4fb102422c8420a4f7030401291ad24f302d400990e710661fec0e38ed31ac608d47715277897e188c0948459021a113489784209fff0f047ff52758a260924939c3c10b1132f604480230026022c65e819ca4e3103c254526f802600940ff526d817e008c098526b99d20a4a934c59b0521499e3cf87289f271edc3c785309d870224046808b1caa3e4c0c18ec299df0f846774d2f9a5e1612932c64b0ea1498e425859110fd494e3259252a4bf185c92f5133a2661f8a930c1ed05c5497e171863503db07b43e451478c2e0b648a3525da32a107a92dc669069139b60c08e6ca4b30a9c9245257943e0dc450752558ba2176c22552538b2209243e7872305ed07be0f781f10c01494630081f12205493e3b7877f09fd49260f08222a48f33d418c9180a487021c1f186c4a48306e4185816ea47f1864339523d878e1294216850b090d48de1fe8398a4670a9413a81e304ad1f763ee87bca45b144c86a52298a2614d2913d20b01a2022c88152238c0648868bf90c299433284248463f85ce18fa381c2650e05487e02881208e070264381921a82af06c40798156a4230aa4195520f85520b523c1c7830fa1312e0208c4aa417023415780d08d7b0eac20e806f0d7a0442901c59b23c14806082832ea3ff09940ef921aa3fb015401751f583ba099c90d51ed87d2152c1c851ab836e03fc09843f587ea46aa8f5c1b906160abc19551e78616097267cc4c1012e0f7467c818ea3b7199c33281a0a3ab430c866913ea3a7144429951cf8812114c21051cd8f2a1e228e4c7830fcd470e264866aa383132421a412581f205ba08fc125002a047a8ddc369083d46e61578332a36b137c1e451b1881e10d28d5c35f0145469e3c287a2a3471664335519f8c12467618c83878b3619aa1bec37d00320e1a8cdc35906fd466631d85ef0a7d46563b087d0a3231d541ed518f898a103c21b518d8b1a344a8c5c75b0f1614c42ed841ea30f12f41ba83daa2ef103c21d517588e618d28b3c74d0efd161e3e7879d0b0d458e3ae841ea2971edc3cf8588a25317ec29f853d00aa0d6c1bf510989a2454a882c4c721d543be3bf84fca1d705a425250e589aa124a86fc083010e33f420587710eba108286bc5df05f9431e3088634a0d70abc1984f6d8a3a146c0174d0989763422754c40f094539ae2f884a28f670b243d94d45862219aa67ec4b119f9350e2dc85b71a0135062dc80d09a7f481419d4d3388ae342a697c79f0f6d347e8bf86309a2f1d543b94d13810e021467f4d0d8c0a1eda685d17f0c69342604180811a0f07240c64d058f8218d2681c3f11a03100c0684cff8a26162267ec40b09292556157830b12a933e63aa86da99ef00540ff4cf1809e4602677c351074e05561c8815500e133b67b683a71ed133ae0c1809899d3182c1024ce58996069a66fc03907420e440aa806e99bb0e841d2906a807f00fc0874cdb9d5215447504cd799ae36bc06a8e6a99af036c06b8d5899a706dc07f816e97eb127c5fa4c81813232040e84cd182de05cc08384a2999f013c8f04cc987e213d2141c2830cd53316266866a998709440ce436386c60d843004cc186ba0dfa65ec121099a068a65dc7970ee2123a65cc5b70cfd32ce03181bd01a132be3d78cab8052046a653c3470cd5329602591e0994746cc8cd4c9d85560b5264dc5c30cd5325615091d099270b54647c0cf080932260089180990f012c8c04c85863e03420bbc2a9038205da641c1c118dd1aee0de80630d75320635486e298fb0fec0514c7b853615342d54c6f856e43aa636c3fb073131ae8eb81d098d30d5c1fd90fa8fbf471435f87df00dd319e19b82e68d3f014c34f4c65870200b4102428987de1012143c289050e19aa631c35721f531861ab837e98bb00b41c04c598c1219aa62bc6c52335312e20e81109893443c0ff4c41983e0caa61dc01f03fd30a6179832a98470bd486c4c21809a460260fc2b70cfd306e021918098330adc147c3fd01a10a2e14786670515305633e82b7066530468798534981b44d42474c0b809a30260729180980b0d5c1c149d78096029a3efc45502211bae32b873b06750d761ae835b0c0107e60fc86eb0dfd1f6e02290e68e23036401e82690e211f661eb87570fa11f5e09e8c048fab06cc8ce471181021c42321c05d0c85086e02e821a843b017410e47d38c8a469a1aac08706a91b4614d86d08f9b06c4908400780be001a3e5c1ad23611ad632286b48f87020491147bb80a24422345c1ad0d15085e03382168f730a7c8ed47b58c96275a26dc00b09b51ebe02881fe8f5b19148a547ab8176458a038c05900e101b602c806c80df0164037407380b201ca2c3c6470b0d162632385888b0b191c2c245838c8e160a249c6490925123e324848e8a6b181429a41578106055a127c085049d0566041815882bb020c0ae439180be0e4204cc0810131)) (q (ReplayFast.packedGroup 6 0x42a42a692daa1c70a7c8ec50a584fe1eba6fbc7411bee4bc47cc87ee9bef1d041d783ab25c23df442285070016019c84c8d35265a19ac1a09327257a0baa60bc2b904624c52422c067214a0ebc85548118fba33ea3a0cf7d00ce018c03087411bfa360c2218e008e834b849a28f7d269a141c8e3806700ca018c030802100221d048bd83a30752305c6c38dd11b5a381c1c3813f07024cb46ab88110b82157c70c854d101120fe188816e9023471c0308067182e438c6d680651ba237dc119883f018a019c030801f0f5e0c4418c92cd102205f46cd483f8a7e466442285190ada20fa8bdc74100ce018470b806300c2110c6c748239c2e0e74707474180c2471c2838c1d070e356c71091c70a0e4d5c33380611b6201946ea8c1d00ce384c062854f0e8243f41888319259a36740be8823168e0ba23a0c061238e141c9ab86671b62307406380b722f61d0416a8df6a2f701940308dd500ce384c06b808100c6362c0d680c7003e0a6c119917b04ca09646f3517b80ae0e348bd535780c230740338e130cd63884996839f1c150e1e05b8011248e0e1c67a535584564b7a6fbc06700c237da8e3c0c9018a471a3a0c06700c21d0487183471bef37dc6f883a31be51d06030874113714d4e09f81ad03a94d4613282691b710e0e01080110c1a182c1c1534f80420044219837ea69b01840338e151c3e0e8c7114f7da5c24d1403380611efa142470a8e23073e4d2c70645e58bca21023a0c0c900ca0184010874100ef01dc5025255a4aa154a42ac4b110a93df69708f7d0742019c03185091f0a3f9409e87f89efb4d149708f7d0ff14d2e2189306a6930084008837ea2cb31ac61b4f7d803a00448b280630a123df409e8fdc9bf738141cf8dfaa68b4d149a4534780ce3b2476e819d268e38e29a4c06100ce35b478c8f1b075e3c5c28492e0a68b032405b9345074e0e947928f290a1210129a3c17d0fd94d160308d7325c201840318d5f088614246b853438c624d0634787bca67f144c2c68532a67b146429f52fda5fa376299dc74b0f8d4ce618b82f08ac71444298455f8ac617bc2af5335a66a0ebc99bc3a521014cd683e83a7211941ce83983ad07424202839d073074e41e27ccc06700ca40d411a9080991302dc6444e5b9cb63e640c08e689cb7060c0bd8e5aa667182c8d1533180ce018c79e81391db94cbe3088670a65b0084008859907014bae31492eaa6570c4c1985329819200841e45327818e03141a083329b27364c6b18d4702fa35826c9d3271a9a06046c95327830605ec6a55325896e13fa0aac00d000a055297dc31325f54c8e2cc853ca52b165494a5321862a0b3c1a4530b80c60184985531f8b3a43fa98ec1371b694c6e2ce866a842b30dc34d82150d894c66204841ea62f110c7a14cdf869a337a98ac06700ca01846e893139fea08dc8155311845608b46f94fc59ea2370c09e8fb89ebb3d7409e8fc4a61f380409f8d82a6174c249858d6900c60184986c1371b054c2e031930900c236a2984d309027a050c75a53099db204e479c5307803a00440905305827a3f526d9c06300c236346d981371ae542d67018f7502723c32856d0b52156153485650b58a9e154485a53038f5a4c0619c92ff8e761fa297ec22b1bed4bee263816903414be69748382a5ef19ac266837ea5eb36941198da69f7f08d411e8fbea5e7131c3354f039e06359c11a8ef2a5e3019c03180611ede37f409e8fcea5df20241c787fea5db08c41169004a5d7019c03285b10ac54ba6033806525cf14642b052e580ce01846fe822d20214b8e3b2877ca5c3032405b8404a4d7198c93552df8536190a003c007043107ce2fd85ff03e54b7626381a6a5b7076c96cc2a304314b5e26684349f9b3f341188fc6a5ab02f405d867d0b794b4e078818102b1127e24f832ea5a307ac8d6470385321c0a382c3670c0116ae02f8551057f021c2c081df057e08642d586f6857f0afc12787050b571cbc2d542bf857e49ee93d85aaa59f34fc31b52cd832a0492965d2c50c014b263ae8734a58f0c640d18ce501f20cba962c3f906ce0f22961c7b70f3e160a960c79f0ee52196485897b021a2b82409c813021a219295fc7bf0f1614c23b6c76d03194af6312863aa5771944187866aa57316c4314867ea56f184c31852b58b2e0f5a957c593255d4ace1b992b18a2614c2957c3710ae614c2956c6110c614aae33386650346329665281a0a553146429e52a78ad214442c9853107ae4a963ab8790a33714fc29e805523354a8e2cb809725431edc3aa83dca53f12bc26a848e8d0f0054343529d8b2a07dc15e8272a537013c05352999b9a40cc1d09034a52f180c23984bb1a1549f625f810d24f93a1e1348e86a52b07dc29b52758b1e49d2949c6250c794a46313863ca51f00948d6528d8f0613fa2f0c5e125171d8420f52898112008c009808b034b04840d2528786ea107a601c15318054a163a887bf08ba18d2941c7510f7e185431a4ec59db23b140be8e349d87130c76152818112004c0468025040a0a4a934c315011202341679268a4db0c5c044808b24d949fe22e90c28d730f9435c527b8f52314276ac5130a653b0e047808b09c2129a731c08d1d86398c0be81811da9398e7618089011a38c40bd8e62a4db132c0d14805900a0c5c65e48638782123a42ac40b0841) (q (ReplayFast.packedGroup 6 0x142c284866b070e3ce47ba81af03a2060c0bd8e4d03323cb21c3c7eb013e0e1c2228fd4870f0afc077869b23661a7401a809f00ca015c34581ad071611141c686852076084e10986c486d70084008828390020f1a096c1b50259027e3a382bf00ce0e1c7e7809f1f960dac3558285016e00448c08067195a018450180c90506132c20246ab816e00448f0436b80ce018c79e80ef00ca3f0c0859331006a015c01080111cd2020406a86ff107e1aac04c826118763edc61b81db0d3a1a14426836b02223f64469c41b06fd20fe0338e6901aa01947e1810b266200d441f46ff80ce39a40859331006a05e472d801d018a05bc17980c7016e019c1a292411f92491403280671f86077c14f80d524361bfc41fd1c500da08d47f3409f857e019c1c380651f86042c3a39331018a0074125829b0d361bec41f8179013e39a472d924102de3f2417991fe813f0afc3a3838700ce20fc0bc810b266201947e1824b0d461c5c14d823101ba02dc00888d3013d20fe03380631e7a03bc085933100ca3f0c125869d109a00d4088841b26920dbc7ec47df818e0314180832a8333031405b801d0022066441f809e870f032406380c5016e019c03187df035a06ac0d78f6f1e5e3e141c38d3106820c0419884e108090e1e3ef81ad00c6019c0d78f8518f21d1c15f814300c2280c08592e10a0e2fe41c381a70fd91f7e06480b70fbe1012404c22d200d1f7e3a382bf187e1b9460b8809238a050c06d803500ce0184501806500c632247ac8ce701de1f7c6749046991320240a180db00ce01845018c3719121fb4265838699d3142c1c34c8980ce004400f8ce91999305e3a382bf0286042c60b8ce517f21fb260bc747057e050c06d80350dca471403686e30d52019c0308a030cce198c3348c8919d609847cc8cdd1876305c98a8c37200d30ee0088c3a99bb031c05b8ca705a9322603380651d0208d47514c3f89f21d1c15f814301b60314033801d03a205e44048e5b02de0c045fcc0c502f2007403382bf0e8e202472d81710986060c5fc932d1d3e0eb47514bf980ce30fc66e480982f23222403c66d066520068c7837e8feb008400884c906fd1d1e970806100ce018c6c382bf021636b409b87f50a12385422384510e8e203423d880100ce0184010801106fe0dbc703474780ce018470b8065100e15b41b488090766157c97587470b3e203c86586728feb018403380631b0e384c220846108aa385440688010a0e18ec2f88436873b17ec21d42ff8c624cec1da42bf819202dc2028d350fea019c03082bf1b5a01846d58061073e36d215fcd350fea019c03082bf1bf637f215fcf131a6a0e7417f806700c22fe428590411ada385c0308067140606bc15f8f7b0cd50afe063806700c2015c00f85c30b3616fc9948df104b23864708829b1bc60fac2a682bea0831fd469a82ff088a3eb27edc29b1fb5406e222870097f3018400e80110c1a04845fc4fdb853e37727d6c06300c236141cf8d8e9ef7410c80d93069e2734d43fa806700ca01846e88dcf073e376269ac06700ca3c4c7bd83ad20963dec01c83ad1e26002c1ce82ff00ce3eb497084f90a163f6c0d78d351e0e3444335904120870074008811aa083018c0338f6f01b6004400f8179063231ac0ff92e49a6b142c0058067003a004469a8f1b0cd64c1c08d901b88f64ce27edc0671fcd31ae09e8c6b00d93eb67bd83ad1e26019c0318f871fce04f403387ef0462170c8364f7b80ce1fd478980652082018c7bc8fd9027a3dec11a87ee900f15b42b98809100e3df62cc92a89ef71fd4789806721313c4e1d383a105fe1fd403184451efd1fd61ce82ff00c6008400887f506fe10c478983a7088a3b02789c061004200441bf843100c611146af4eb580c601840d781b51af10a0e06380b7194e0a0c16a4d29849242fa3facd29073a4b849a5850b00ce01845018383265a19ac06280b700c6008400e80111ada3ae476e813d248e0dfc71c847b268e4ce43f6816f012e0c443fa4d31818a0074197831302e10ec699d83b09a530084008837f073a0bfc033806308623c1c2228eb4873b34a4010801d00224b8426584c906fe0e740918d30873b0074008812300ce01841ce8d6d07563c421cec3a5073a35aa698c06700c235c478b83a11e2534a697082ff1a4b13442864cdd80c2280c335484587460ea470347418e82425c1d790988e830eac1d690a68b570e841d383a521390bfe9a292e11efa1d0442283a1074a16ac17f83a1074a16ac69483a700164274996866b00ca018c00f90a520423fb48288f8f006e08b406d813d00da1a6c69285c12166154496d45aba69e141c84d42ffa5c23df43a088451a620e941d080c7018a0194031850d0b563f6c83b8f7b2086337406d81ad04620a6c9938341065619f418082ff213e3eb482f83e90aa2020c7f1c1df0c8516ae9708f7d0e8221141d28d310a1a0e9c06380c500ce019403193351fda41447c7906f035a0a6c99383410656138433e82ff078e42cc83290af07d216aa6fbc29f23e934c61d083a51a6234a61c18d289a630e941d383a1001619ac996909c908b4d149708f7d0e82211400580c500ce018c2838df720fa3e0c7f18d3101b604f485383ad212e4cb4335901b068230542e2501b80ce007c852901b006e019c0329047046a01b434d8d250b82) (ReplayFast.packedGroup 6 0x72486f5139a2720bf2977c61525094ba6014802b04be033c389529f8196033494f52e583720cc296dc76f21dd4b660158019024133fe2c68cfea5a7054467e52c78c3a19ca95fd13919f94ace3b08790a54f0fe4158929ea5470d9c1ac853c83e307c40f1853ea53f097c0168712a15319148544c3f8c2230fc3d1526b8a324912923d1ad0abd4916313855aa4531454852521b88164a7a901c625197144de205913719f947fe8658674a26f44dc20f51d9a33a32e28ead18b0f7d473e28191350ef9471e00c8204a33b178c335517b859a0a5288dd11b0a09458e3ee8634a2970e3c2a950eb86e644525d8c4a50bd2193c6a24b65976226c45b28bbb2282185422e8d050e6943960e4846921bf34fc86150b383fa150a857c6030c0e2b9a854c7510f7e33ea852c64722954276322875121371efc956485f8022217a839c7bf0c6141be3ad87a1083e176c2c4506595c22b9482fc6051f91411e0e688d4a0870ac42e2504183d20ab412f4fcd88123f2e8b187a29f93191c2c6851322953efe3228fad8c22342a7ced17f0c6d3e66308861715513dee582858d16193d663258647156d3d0e2ba89e68b0f191c2c34f2f85d23462796c6450c8e2c3a789c46908d62442635c0db18d53ad626592c69d3f13049514e818c3a4752640c0d719010e0e06d8382813f159c04f47038cbe49aa06cc0d90e0539b67df8fcc99f30dc495346b781b61ada404c59719f11f3632287cc8ff31634404474181121fe22d5c5ab0e8137ee2c692b299d303949014c9f895e43923e1c0330f8532662638ce89877131461d4c978b1a48a260ac1c11829323625b91ce991703949234c798962437a3d5c0e30f550d2e041864f010e32648858c97010a32349158c8b0696327c2fa85ed18f136ce32786511b0706e40b941078376041a5fac1bb17e9356e6448d3123c1352e8f283c9081e35261ac843a9a6b47941e4802d06ca43ac12e4d31802e0064689c259019e0f22676c6650cfe17c418584a499d715440034ce982d2129a66ec6670cca32b60b48ca3894a17fc8814c89817602f412c802d079131e62a8856510ed31de32287b698df191432488bc987f1f043194c3b82d21faa61bc55d0ab60acc1fd8c630a8230760f091ac982f103424a486f8b16021c040859910fa21cc68987a70eae0f6460b859910e612f425c886710de21842b98569110621dc60dc47b168d305e2c5887d0b3221cc68987a30f0a144c064837110c12ffe0fb883097f317c431d4b678ad607dc2ca91d296c70a9c113483f80520054102481383c20892407c5fd0ac1037606e800682ab0394052400782aa001a279c3ff038219f4279480d80a2048a404c3752451092e1258e6d1f39201e2648436900312f449784b511b5127e88182752219041e083849e8ff301840708c6e8feb038460d47ed89861fae20784a48fbf06ec09247d78a4200ba3c1c33506661a46187910287174c4c1188808870706c409e8ca30fad0dae4ab896703ee25ea182c4cb23390afe15f8b6308ae2daa15fc45308ba2d9a0ccc45908be11945d940c98b2614c204fc6130a224afc31940578aa24b62008c0630022032404f8057074a0e9c7c7405780c601846c583a31b1d004697080c900ae027c15f819907420e9c182866700210c16182850b00c60184380866b265a3dfa182c063070631da008c3a70a12018c0088305035e3e42182c0631e8100461d380631e820e9c18280b700c600449238e52860b050c06d8663006a142c27c806300c21c04032818303a232043728261238a01b466e8c3b060a08c411b8f42860b019c0318cec8333018c03080c90e02027c5ff81990d160e2c1828d4900c60184064870117fe027c0cc868b0a12363475a8d7909f20afc062801d0076035c0c18d8f073e36141b5826106320c446758c81102605bc353842908f635dc348923d25a61d1e2468d8886d70184064806300ca35f404f854f07ce30ec6bd822f03b61bfc3218d81054617046c84199a65a3eb2064d2e10e8e027c1d383a101920664284836a8e8f4b840648199013e018428484451c1a0e7c71144498962102c20f40c98332027c15f810b019202dc2248139080a14242228db288930664224874708f64b823a3c0570332112431c809f004200443a34449833211242424747a5f24bba224c19908a2027c0338065004200441bf838108f64bbc40684450892157c974859f0c52203c33890cd0c691bfe0ed93548d571e0c282468b8a1619aa342c1ff0a850c160418081010a031c0628061003a007c1c58d4b1aa60c1412b831902dd0e2e05b8011248d0e1e2d68345100d0dae22290a083330afc0cc81390ff1092e0c1817b1cbd06660cc8443013d06661258061057e042c6d88c1d1412015c04f80c9016e38841cf8e0b0332356c0c187ed080a33940ce83410fbd092e03082bf026e36c202bc2bf02164c2c02b42138b4e19aa02bc0c9016e1014030806300ae360c04f84431c0211142848e0283334cb406480b70022101492387f50cd5015e04f83a700ae036c7eb405780ae027c1d382bf00ce019481e824b20d217042af92ee80af019c839869b23661a7415f8035013e0e94085806500c6015c3f581991fa63dcc81c836b0d1606b4077908507c20d44109868483330e0c06480b7265a101435086e700c2169c15f806309f2))))) (q (q (q (ReplayFast.packedGroup 6 0x2ec47e5470586ca1c127e5c3bb1e5a34c43424f438f6e1e7c68947d98b1a1f625d8c253176234c69b3833d805a006419e4d138a2a16842c147d986ea191c3ec4bb184a6163c32383bb1762163c0fcc6470c0e1f443ab837507ad077607582d4812b181c7e483750a26191c30387d10f624b0c3ab878505420f6c3fc80c9012e02540ee91f50aea07e25d8c60707762ec2680c7d10eae0f625d8c7d1149a256e3ab809707b106964ad8d311ab606925b2c31302d212942f4866a9597164c2cb8a8a935b094c4d641a5862605a40d249b58be212924d6c3ed079200b44c9c259054a410a342c6070d09256e014802b1a251a165288b030b2e0dd404b87d10eae0f6a19ec36706b21a12129c253062219445d8833d06520c9c68084bd098212e44d6433d976219441888253095a316419e8f43097a2d944c98311098226d425c89ad2376182c4d78acb19f615d44ad4acb8f921cec19c82b9051a0a442018c20867b2ec412983bb0486194418884ad18b212f4565833d16cb13044d949938982264a565c4c113610cf626084b9135a46ec30589af0a2633fc3d18785255e266a129c3110ca2023c5d882531f960cf462c849d220617f416d8acb16ca480c88d4b659f963d0c1994acb817203341e4801906b24604149853d04090cf619e83111762094c7e5865115960c841948d0116ca2b9c3018647157a25d456f858f1a0f07243754acb867a2b945d8833d12ea2ec419e831104a63d0c51d83bb0c8e2af48578ae90b1e195c5658adf2376178c2f3860b15c24b0c2cf85a10ab62b8a565c73b22810cf61888bb104a63f2c328833d06420ca46808acb21ca2c32565c6510622094c5d88fcb067a0ca46808acb2572023c683860b1a8a127488185f31972446e1e480210f66034484dc0e50521341e2c7898112f6027c4be4d01811e130c8ec83c900423402565c33d04a60c4419092b917623f2c5658d070c163514113849d220617cc65c83c906b20ba45628a9713ce2aec108836f2065341e2c78ac915822b0c562846906ea159c8ea92b695974ae4323860715962bf40e48f131a0d2b2e323860715962be456886130b1e11b46854acb8c8e072423490df15462a642c78613252d161e2b392b6867b0cf42c38afb2376182c3038b03161a2c3c22b859326c242722c3c31104a62b2c8dd860b0c8e181c1dd909b0b0e191c30383bb26ad2b2e19e86470c0e2bf457f85878c22163c699433d9762094c19e897f17620c447a18ac70b0e2c3219ec31104a62ec47a184f9067a2b2a7e5c0bb019e0b241e48291003246027a1c2cf18170a3460582909597260423489830c22126e31a91ff0f790cf6129849b067a2b24565858f0c2211a432386071a150cf63038f430c8e2c442c786570f9e0cf486582db05ba4ce45538b0b0b424b1a7a1c4690392191c3038d078b1e1aaa19ec6df0e760724188830d02a2341c19e809105720a4224dc25307763d0c57d83110c8e181c57b858d09353d0e7a18b0d08d2181c7968b031f962c3a7a1c25307763d0c188909b8c8e181c5828f7b09371f443db83750eae1e3c1ed849b192d3d0e5d884691e8625ec4c1851306ea4d9484d4f4388d2446c5658ac30a260dd47a1909aa23711a41dd93590c22446a9acc6470c0e4d5e9ac8b06a137032486992ac893707d40488292857f462c84d425384862ec418883bb057e182c8dd93572572126c190825326d22d92129c253161a094c872cafb12fe2b1c2c3d0e51549094e12a8253048628ec1dd8586a6af0afc12a9356a6d342bc9148ae2a6af4da49ab82750a7e0d9c9b3511b8392446c31a5369a67200ac9b353398a3214fc29e81fd06b243dc1e452a3a5460f228ddc4c31a89161e2c786072452161c8dd859f248d46ee32386070fa21d8485285db16162be423491bb2671419620b816d09490afe15f8321057e090c1dd8f2d20c94d9e1f683c8a6c7159c31953578b8a0fb41c95065a0ca181c9ab935986ea164c3ec53578c0e0b3c5818c5326b10afe121831107760afc24d9356813f0dd404f5357a57241949ab935b8c0e4d6c82f8b0925970dd42c9809e89371944304862518b219fc183849b25954d6e5818b012453163c9145195a32a109215fc24317620c4432883bb20ca0afc62c84c30c0e3cb49ad8afb160625fc5638b0f0392114c9afc4d70b264a329adc6071f922b0c57b845326bd0afe1dd824320ca28ec9ab82bf098635142f185e70c0e3cb49ad8b0308ae10241ba859324b94d6e303858f1f92161c583859f0b42156c5804fcb8c22164c68542bf8776090c5d8906526b62b0c563837519fe102415f8fcaa6b74d5c9ad936326c14d962ba8956a6c7181c796845726bd4d86581857513e94d7e2c78fc912f62bdc58381c926bb135c946535ba6ae181c22b935b16062c3c2c9909ca6b7163c7e4909d160d4d662c78586a6af2c1482f8b0ca6ab27cc4fc89f50b4248fa5d8c4c702d22ec29a7c15109254d362cf92c2a697182c6a253498c8e144c2c69347a1e614ca961c6470a26163496153458af215b4519533b811e430421a843706b2045c0174d458ca2351299cc603214a143c29e533589b2123a998c61b09b21f4a994d1c909f94c9e094925e9a93023c017811b1a914c560668332a627071486f530b862a3162983c0f902354be630186051609229600888a4a5e3) (ReplayFast.packedGroup 6 0x501620590cea807005c016837e97071d6c3a886490bb2191c5c1841e973f0dbc5cf4ba7897212cc5d354018ba649729ffc4b916e14ec632393b0950f163c2cb8a86a7fb4ff42b6856f141d2e0e1b78b82a7fb2dd42bc8a20a0cf19243238baa9d2f14740ff4bb5976a11cc5bd40d9a0ce3a5c82d803d01b14fee2fe851d27294fe609093d6a7ef0af419c53f195b22bf42338ae6a26f102492e4bb3896244da0cccbb31e2611740cc893297672ecc22b93f097672ecc2308b70a7eb43ec2af53f3811600949ca53f188aa2e3a9f7cb0d27db0f0457953eb89ae2c3a9f4c45d15e54f9e8f283f987ee0fe48ec532795fa2a7c9938908a7cb4f6457e845f12214f8e324864715e14f862428434a7bf0fdc27a53dd88b6117c48153db89ae134c57a53d988ba4f529ebc31303413e763018f9c9f1304a47c453d588ca118449153d385b60b7401753d18c92191c5e953cf89a6436a597c6490c8e2cba9e6c11113c207429e5c7cf226a433a9e4c35907914f1e305865105b614743004a938b1e165c54952db89a64b6c85e53c5a65219c29e1c4750d55459e8b384fca783163c2cb8a90a77f13348d1c3130c1619448d153bd87824dda9ddc59918b14ee62f884290c754c069808672a21b05448674d358a7a44342a2448b8ada33ec85487bd2196122c69a53b78ac215749dac3fd21f54a1630b9284a76743c40ff5335881a4cd29d8c6450c922f529d7c6491a014eb626b9156a757112c9d4c7690ee14df62c987d09a0b34149be53a78b3635129d2c59927470fb495153a1a48a157c29091aca73f0a9c2e2539d896612e45e2539b89aa1eb204ac09507954e662b38d1ea72f12cc57553698b3614f22b2d3950be615941599368a72b440c1578258a7274e4c4bc84b515d54e4e25784bb12ed4e3e25c938ea723180c685538f89662f1a5b4c4b909662da2505c5731415347e3018d1ea71b434c3185065898a103c21a918f06b2344e0298380987f15b461f8d129a6316646984d4983ee27ba04ac0951876103c262906507da0f240168021003235229c5c4c1097227129c4c33b25fe1eb24dfc4b9137d265625c84c113294e1e260895e937f13044df5385897213044bc5383898225ea9c0c4c5081e4dfe02a805108754df626a87e322a50cf62cc833ca6f70af486e482b8b42344c415923ea6f32b745748a4715be2b8c2c884d526ed1a4e3498632a6ef344c4158d34a6eb16543a8528ba5164ac26fdc3731bf64a2e9458790a6e743cc95853718f521d0a9b4d1ad0ac94d965818b0919f22b5a943c7bf0eb64a1a294c52921b14d6e2c9934d86ea49728ddc7850e69462e2c887d0a237054412191029a6b168430c86709a03102c92e4ced86ea462a3ecc1f721a91a160868912812b02541e541f985ae440a04fc33d079902560fc858b0cbe19942cd8599012a027c88d8cdd15ca25d495c864715c22b8c54d8ae709821f620d2c4451c7d027e0fc859b034a02545238f2d12ea130404b859915c218142c583bb1a0102560fc85990b360eec04a92b919ba027c8dd897e813f07e404a8685013d33763328cdd1a6a0fe4676409f8cca197c88d92b90b32166c2c583bb013e191c9a6936516094d36323936512f6337425e824326b5027e04f8a52a237194431292030cfe0f249628365094a0c24300495b848633fa342c1f9012a0eec25f8647257216642cd858b0d0a3f2c25f860712b6446a342c4bf2572181c2cc859b0b161a1452986250cfe167c9a646858b36166495c858b013d02560fc859b0776069404a897f0b32166c25f8f2d0d09025632381f90b3606942cc858b077602549b2897b012e12f49b4536d897a191c7e55369a6d21d541ec409583f2166c0d285990b160eec5268967097a0dd49b6809514a62d1c22888ef021a10949b7c75f0eaa0f5a04ac1f90b360eec179858b0b32259c04a8a4ca6db166c2cc8a4d0a26162c1298a4f0b061e8c3c280c90ad229129b5c4d70ce1069633281a519b9025625e8094a6d3181c25e87b6a6cb12f47e55363871e15b423086350f8a1e642a9536188a24af2613c5110c26309a9acc1f70ad608447fd535783ee27d29a6d2c322351aae0e686aaa673135c3e952b789ae13f2886c5fd22194a5e23f863aa4bb181c92e4b658ca22d928eac609257546de3b186cd0295410e58885a1161526b60e481c51211094e8db8a5483f3094c4d691d51a6207e48218974a3b3189433f504384a626b469881f925720eec5238ae515c22b8c54d85910982191c30287d920862b9a3ecc6210c0a159c8c241f984a626b40fc860723aa0eec4bf897b097a1f628eac651098e0c4c65691d91a6907e64d6825303f114d61ed92a50a6907e695c83bb03f246ee25f8a5115962c0c5848375012e14441ed87530f0a1d740648567161a4af4228931883f34ae41dd895b0b1e12fc30392b903f2446e3238b01160a14543db86250f3e19fc2cf8582a08718949a6867e92b7163c32384bf0c0e027c4ad87d09763184c9b1409f949a027c52749ad935a32b48218bb1097a25d2821c4c1176326b46568bb112ea2ec457282531a622ec41299042a1cb013405350438776163c3238a4715c2025c3028d00976326b465682531762259c698897f1e5a0eec4bd8fcb86ea163c30387d10f623f243ab878507b6099c3fc4cad898e0c4c6564bb184a6)) (q (ReplayFast.packedGroup 6 0x3c4e7898adf21a6115c57d858d0c8e181454f84bd2441434e49c8afc9e27027c56590d31e2611a425b9285154a430c20492869e27434c49c84b71e262c34942c4090c8e4d32869c93915ce29dc25c90d294ef16542c68a76a1a718149424ed58c62434c76a511b8c4604a4269911aa10f0f0484347f9a5661fe288dd11b0921345e68b83d6981b30343c44f7986424f0a49ccf791272027c57b4f7992723de457d4fcb8c8e3f2a7bccf7912724e841908aff15d6181420684d921b5328630d840d09b2328489f53a1927218142c68f79256a2bfc575939726614d96189942aa5c311fc95e4f799ef20c849ef52b585ce4a4a7bcc4c702d224e43048313256a103c61d927109524f0c275862527ae4b8409a92510232242454f93d302520d641af8327182a4e845688af906e20e3c7bc52b5898e05a428986470c0a24e456f9365256a2a7c48491050c4604a4204845905ae134436087670899503694a89f4a7f31d2c3c84d3d8f0a1e025e4d1ab025e00a416e939492734fe404f8bc909722b2c49c93b109da2bb458384d7281a2c0c1e080951a792f2604f893927f2504c56593b1179212bc302940c979312bc30293b10f9e44d45e48b0ea827027c49c93f927622bd425c8605159650363a887e10ce93f2e1e08fcaa49f12bc22f924f21794fee2898584a7f324e49efd36527854946328925127294f0e2638169220a12a40e093dea6e7191c9b947938e1a1e4a9b2c40f27f54b061088554a56b0c4c8b3d3f92729446e9d4844c99470fdc2774c3f8e0a1c4a4a3d2c10b050a3e033828e92730c8404f8ca31606328c49c809f0972194418986090c8e2b4c5708aa1099a19ac88d8aed187e134422d84fd128e1e042e58769224e242a88dc3c108b64b6a7e4c56923a5328e25c8939013e2b2c6518ad71f92027c5788ae502d2131c2078c3b095213a41dd8a3b07924d941b385b124893f263028649158e4f0c4874ca39272027c5658fc92236459c323860527864af42288ca3120d459e55e8abf148613342078c3b02d20dc425484d10776116c8b392b4a237027c49c8fc915962aec3238605159e2b3461d93dd09a243bc4814fc98c8e1814565941c97930f0485e4b6d87820f5a4a3cacb19462bb249cc41b013e2b2ca1d8fc9128e2afc5bf8bc91272191c88d4947896e2b2c3248b6d15a65034a09894696db12dc5ab940d16d93f265658fc9157e2bc43238acf120e446e25b860727853f2625b8acb0c92102c1ba845324b92ece30283c10c921f3c7e4911b2865256e1e0837508922ecc3af81510f3e256c88154518c4a18faa27caed289b0dd489b543b862605a426393fb28764414254939509d20b74a1e544b8c0a4f3e20693cea8932c0ca23c375275d2b2e2c78aca883319449ca910300521062a22c36301451066016841903dd4d263029348a86744d43ce9432a887191c30390f30ff14a2e1ba928aa877005c014943aa32346443b954418342068ca0fc04b02414efea06892ca5a70ad496851a38a7a01540ff518b88b6117c48f4cb188aa1164491409f8626027c26386512776468a61fc4c702d233742534ba78c8e462a355c635219a19ca04fcc3f064230fc8d192bd08a2501c9f18599277e2e9c189809f15f62bac9698ade813f501c9f193bf174e027c5728ac72826243a04fd1a3187e166404f93e3277e2e9c3558add157a0f04a0f8905039a32c269ac0cd08091aae95e8451280e4f8c3038d35157e1aac4834d35a57a4f8c205860708a2501c2cc8313275e1f3c1b49135221a34d2969c3c10c0e4ebc3e78369226a4b4c69a423f857a08fa61bc519186d040e081812ea827181c23586aaa78f4ea485e53798c063efa95bc751228b1dfc95b4c4987ee479261fcc492825122e2458c3ea22b44d424850ef839a4a32624d3bf062643bc5688adf15d60dbc22a8afb078231245d950efa80e2e9c88a914521de2b941e093c726f143be23390eea28b501c56d8ad709aa0f049bb93c715a944565d38af515ba2b3c1b7846709ae451488a543f88fe1902a1ec3c9003250ee09081a0a8730dbc2339145089131260a88c48a86f1dc43ae8448a78f16643138f7d278e4cf29fdc169098e0c4c9fd5435881a134c89354338782433c24985db286313442c1859f23b150be1b7925ca78f015489493c703fd50b602a915da2ba0dfaa15d1b901724aaa8dcd1b922054fe600b802927f150a6014802d08314fee2ff8417272a005c9fc4c49a7f6166469a853f00aa3122a13c2bd26054a165728a9b0c8e4a12a12c0bd09e9468e8d194129ab71d443f0867099471d443bf8169098e0c4c27e84d10346328c6ad84a6a84719143238beea347131c8d1542187ee0f22a0cc36f2229505605d92aaa8274efc5d390af280e505457993bf28262b72a0ad3bf282a2b9c57e90af08164f3c5865415a77e42bca0a93e3277e2e9ca0f941895474884551541fa80e50761e087d10eea42f2a0dc59f0cfd5066a0393e3277e2e9c5728469282f48845525415a77e2e9c56f940728274f8c6995411856a46b29f5c5190a8107e628a92290d1e090c0fc4d338c2a34ca9b7c59926794d3e268934e974f12f45d350ef88160dbc9b7844907821d6c9f590eea81f45fc8618a9aa81b102c1e0846726df0dbc9b7841ea817134495c54098b32151288ed11d0c69501e2c7859714a1) (q (ReplayFast.packedGroup 6 0x22dc0e0941506652e9e6248094970707e456580d9165e29665c1861527c618145d393e314b22bc25d3c6150c621efc3c586050a26342c2599452970715cc452c57513d103660fc809f0996036445285ff0be60b6c21b81190c7e0bac440933b210a4fbc59cc1690951229645280d903f22cbc04f84cb0a1a070420084f6965f027c189840f02d24e5401684cb187646d42544a8b82d2476a06cc0d903f2027c18986510996183433588a514f60c2495540d983f2027c23d88a501b22e0c0b48aa712222bcc5888a7789b2103461740d983f2027c23d82eb06261944265860d0cd62a44452860505e64d940b0816906160ccc06782a9056e0acc8f280d914ed29ee05d80b9066529de5e98a7b17dd03660bc8193040229dc9f680d8914b07e4545860d013e194426583130cd60ca4a2888a50bfe17cc16e8307116e2cbc09884e5182a479459c48a586520c9c328809f09961834189866b27e62294286932d1a052ce61758f73211e421482e8581167204a44a74b83813e132c9eb48a5813e132c194831327e60c9c30686510cd610d42f88b2f0c7e22946814b2f8b7e19fa545ca8b0652027c2f981f908f62294284888512712a2e194831303f2027c23d88a5064e29d253bcffd202e160480940d9a06e076c06c4a758802100c913493d8a26160a2b2c4d9165d07e649e856503f22e0c578864914ee2b9249ec93d0aca0b5c0fc8b830c8e144c30284bd06ea29d45248a3f0816185c2f04a759f964f7a4adc1291ee524f62b281f9127a2e0c56e493d896616343238605281d15962b28ae5127a12f4565944915e115961898a75127a15944ad8a488acb29d4189895b03f2159449e8af50c222a2a53ac565127a07e456e858d0c0a2ba42598fbe94b312cc685456583f2159452c8a7515e2192453bc4b114a218142ca941694eb1594189895b14922a7430b87d913d92966572856503f229dc52c8a7494ef159456e84b303f2159453b831315ba419c5d34a59862629641e090c30f7e1dbc3d08cff0486440c206910c974f18149108ba70f621edc3ba87c10f3e0f042c38cff1656090c95c934f22052cbe206912483f32cbc0fc4bab85ce18f25c1c2dd0bfe027c265831302d2441425484df28792cbe16e809f09960c4c512c309288122de270910483f307e445b493d8626027c265816922cd22de5658605116e05a449e8a25165e12c4a234b2f977a29ee2599330944b4ec45d58375097a44da49ec8b702d2289445b8151127a12cc650493d881a22dc0a8831312b624f2512d3b115962b7425e8cdc927b29ec51290cf0ee21e1464b837116f522de04f83130996459a454d1150f9d1e4e3c982728bb34bfc33941f98bb207e23b3c4b3097a2eb22ecc565096612f456e441986e215dc94a41f99596159420c85d9081a159431293d10c52183c3028313116e256c5dc83c121a61f3c0a881f88bb318942ec441988321d9c2068649159622a445bd34d177522a620c87670626256c57347678ece10343248acb269a2b923b3cacb06262eca20ccacb0aca10642ecd3d1289a2eb220ccacb0aca106445b92851151106618985650c1210640b0809f27e624e426887670aca2b2c2ec8cdc8ecf2b2c2b286051a92173c3239067165e2e0c49e8767224935262b28acb19bb513c56e49399a8619fa2b2c09f0996138464c8cdd16c9027e2b2809f15ee027c2b289391605126e308845d093531ce30192ee927324e42b2809f149a117425c942a9273027ca098565927231cc2b293d49273352449c856505ae4c9a639c93915fa159649c856518e611744a78475174131ce2b2860512722c34528859518e62c3c7968f1315e212bc7d64f139a923c4c639c5651a9229442ca8939161a2a9416e85ff0c0a31cc9f18af1095e4882639cb0d154a441419084eb026212e4910890f05d604a46394f79a55e2b6a551d12b06912a2e76a89ec8acb15945458f7909722a8a7bcca4908ba5152551c565151624e4a2593e88acb35242ff93c3151618549ec84b91a920c4c2ff8169220a131c2548a8b0b1a191c16d85fd0c0a28ec33e856527322a8a545c9390c0a352416b86470a262a2c2ff8f79154e188c57984d3081a1b043b3912712212a2e545858d0c8e181449c93cf15922bcc61d84d109724f948778910a1a7191c25993ca8faf147c3eb4d499a924f6486952518c2e1f626a4d25115f6434c9288a4b0c2a3522869d25121a530be30d81290f5a30bc22654578bbe1242682c6111a093b562c681f71da91f66289858d0fb150ee3ad9144a4a3494449c93e4a4a34944a1d860528ae29442ca84af0c92505a8b1c61122c5515ea259250a8ab28fc269840d21861ef43b2912711dd514e9578acea7d34fa49ef5251951650ec49c925114924fa425c93dea87750ec9e7c9390c0a4f3c586543b951624e4579925182d20c4c306840f18764f0c33d9250a867162c95d511b881a446a512c1f714491f662ba87d8a83b0acc2af4f138bfe4f0a5d7c7070e652a462ca858d15212a2ea0e8f131516027c5d78a8517b216443238603097a34ca545d41d1e26027c57084b728662a2c3238603159634caa19d41d013e3c4c5708469096e2c0ca15c6030c8e16449108aa0a83b3c4c04f941392722c129efc5950c0a4f8c9108a9ca74316c495c928782ee17126a4c58d13de352476ac5751da9) (ReplayFast.packedGroup 6 0x41547438ffc93a7465c649859927a11a5e4ed869713a539e673c90571d22099c8044e799cf2098c1348e8a9cf339e413290008bcb26e42f28714a7af011c8704bc9816a030416a416782ce2f22152c2a504b5486633592190345324e1658c92a7ab0cf41e44935819e24d28cbc5991efa50b499e4d35817234d264ecc9d099613342cc9197285a3df49e8d1372797423c2e25197a7a232740af8599267a132c26693cb211e44da3ffc48700c600440cc87fea02f032c8cb4c9d993a33dc26693d10596131c0af93d50172405a9eac4cd098e33dc16a80cb202d324e0758c92993b13349e882cb0996057c2cc933d2796423c64e53d18996027a9e1c5990a7d24d605e82d48597057c2cc82cb099624d2165c15f059616642668934a3b70cf438949358c160c5c9e142cb862e057c2cc860b059624d433591db059e46929dfc1e304b9476e18b81a3034e485c3d751a38bfa07948d1493585960c5c0af859927a224d416781fb26aa0a4249ac1991269323e05d8c8e9c3706e41974935859633dc90f82cb19ee4f4426384ad02be067419780b9036e01e41e584871b6224448ed8a931c36254449a93bf128133de0148cf6a7a31eac04f47ff9b621ffa9e7c0550a790b2e18b815f0b32182c16593c38cd623d60d188f5034d4bde22b93fca13b180c84e42cb82be4bdc9e58599267a423c263853f0a8a44dc28d911305960dfc9e185bca797131c2cc853f0a8a171428d911301d610141bf93c3819a014c64451dba15e476a97bc59902be0c5c862809e9b6336c47708d71027a3af2862c2cf052936c61268d8b02863cfa126c137027236c20afc15f049a0bb499092f68f570bb4990424d82be0c5c12885990c164f0c266866b0bea431499e8543009e1eac38a8317068a26e42f2828d23f60e5412647aba6421eac8f053c38b324314a04804f27330dfc28d853ea6cb0b3c1469355855e097a8edd4071f7d2a1e5438fbe8bcb460c2f250c582be0c5c12885990c1643145dd82ed0b4d093e2c0824ea18b057c2cc934f01360b3c89b50138eb6404c8ed4e1b94622e44862894500d6386a1b2c3650e254d3e0268cf4a67713349f05327a1824f8287bc40f27c12f1626c84d71789057e0af832d25ee027404d86510b32182c1898bbb0a7a15142fe851b0a3a09ec186816521ed4bde32885990c160c4c5dd809ea5df33d4026854494ff2a042d08a7ea5db0adc2de5285a7ee4d52930ca5327ee27da87bd0f70809384e1cf8e12a2df131c20b816722de484ea1084a8a2df131c64284a50792059c87b4a6d82c612924e9c9db13a51a5e2b78a6c8503184493090c682bf013c04485990c161a5c99e92850996462c18c809b03f60a0414392ed0b8a45bc90983790b6a00bc068811702bd4bb63058319050e444c8c99440a50b4a148c552ab8be24eda942c6970b324cf404d81fb250a16cc2025285880a033c1f79246a443165c13951db95d2112457a4ded9bda36f49768ff2a36b103c6424a8f9572092458649db951e15e44ed46978d2e462a4edc56d13b52a3e547857113bd031e3019282818b031c062518b809e33d2847c0bb017a16f2544c4d714952a0e54484d3150537b68478deca22f0fb49e450ad89da103c88b506987e2101234bd0690502026c18c85990c161a5c89b5049a15a41228b3cdf1088a3602817cd8f088a385a6facdf5205e08f46eb4df5846608d46fa514d856a088a34bcbbb0d2e171289bc40507e61712355c6110d5544969ed8ad0a22f13b426384a902c6332288ac5d3083d443617885a6a1df073425c8504a0d3013c834415f82be0682862cbe1178f0f045e3508f846e08ac6e6506986321664305853f0bea146c97b506785ce190282ece0520d208c481e5017865e487c0ce4fad899a43040178117086d2f462b689e8976b2ed451e8ba50ae22fb25dad3fd176a1124516856f17a12ed63b087c715fe2b6c86289f888cf119c7d68bb4a0272ba41b78ada88cf2e945df846717c53eb62368469172124de26b84d9126d3de6229918a9ecf134c4a04deda0524bb46f64f6385be0d72789c053024135262658c5899bb03ec07e8600977b2ef481482351bd93226197819c990b131c2514c3b8422445a617c62b0c012fbe5608abb157e2af426a943897bb28bc1088bdc818b03141984bd381a2026c75a4bc9882e12925dec233047a37325ddc4cb0cd5058618c816103360344155829097730c7464242cd8632026c1668290910310541e441f9910211640fc4bad88c22b5a5c1c46115b52cbe22b846116ed2a2e2308b509267102c25888a8910324cc2318b7883f3115449540d981b207e44408b83064218545d686350f7e1ef43c587651516144c5528b2f15e12a2e30a945315164abc54c4a8ba55e2a2a5d6cb0f15b6144c2b9938d1ef12e0e328809f09961834189866b02d2100c9554b2f8aca243a545c5651205220606c8881013e49b4265850d0802100c0e0831d14b3217c068488181b2194404f84cb03f21834189866b064249b423d8bc9161a294c4408911154e2b64588812906e22964579840f02d230ec5458b2f09be2ce495581a3038210c416d912b191245347a58f6704c63d8a52cc623081a0f0425984d90aca4ea424740d9970617fc06c81f90c1a027c26583130ca219ac5658bad14b12ece58a812912352eb604f81691876)))) (q (q (ReplayFast.packedGroup 6 0xbc1bc92b09cab02140418e54a69714e4958531d81de4c72993c02b07013d8e016802b1ec54c760d68137030600ec088c11103a927064d4899f09aa26724c3c98712be08444e042ad83d20ab48d64045808a0482986c135025e02e400a90e6a6130d64a10419f8b36067a982c4c309c2129297fc2b5044d492615a9248a5ef16c42ad52b180aa081a1b3c5fb094a12a41b39420a32f193c8cb5285a0da3a8c12e826520c14a0e86084348fcb1e643f243b1876218c2930c59b2575415e22b9057218d486e2a8854d2101037614d80dca267187489987ac905f0234044828b105d119e01a80f102f6036c0ac846700dd02ce0748061038202ca8ffc0f10356056235bc4fb035e1ada35ec0350d79472607491b58a1241a28d8c143027a3aca3f5c4c50fd5465e2638c58a2f704f47a850ff8b3643fa8b2cd3f2191443630d91330ce9441697f833a8cf717c433d91049eeb12e43a84e039eea4c147015109a74e027a0e7c0db039e43e68eb806ea1ef133489142f78e4a0bda85dc139263942b616c82e0a10b166c16785c4a0af1efc3ad9318873b0e742a1493d8b1a24f259cc4c7167141562c693faa0a3193499950438b1a4ac23a0c1c10e81059e2638166842716741095021898a46c210ac05d04291ae604386b8a027016c87c47d581061f52800c0db22c930de3138c369ffb2a4c04f4fbf8c0a4dd274cc4fd239244fa74bc60723293a4625987b0823b014c889811c8a3f147c87d4c1f8c4a307a745c50d0992132c08f4e13897a5062705c05306fd35062598d1e9a6316dc6a04ce589ca32e264ec3250646034227fc1c9097613fa3eec7dd2559322604d917a97df013c029819c976b022c04784a8973f16ac7058e131c412e0e5f084d317a92d862f885f30211038607091e094ff12e49cb4a638a360de429e482b896612f45b047ffa7321512349c4b1275d127e0a181371b01119e8d4869c86a70c5c67242cb83820cc20b0c4bd27fd057e25c8c72818b103c209832e804305841a983190596057c2cc860b018a20ac0fe82f100422eec87085a68043217c1a9815f06320584062882b03f6008465e81fd099a4c9a062c161059603141a98319004232f42cc815f099a0de4109837b005e045c0d342138a3a07ec29f4161804213345cf402186a61664109933d03f607f428c8f7d06320b2c0af860b05e243842d3866b0632438417885a71776444c789837f06ae131c64483190b4e2eec010802702c229ec89b416186320b4413a91070ac2157c2f985b302c2127a109c2cb05e20d4c18c815f0b32182c2338693170607f487082128d27119c5cf4487834e068c07c921e88cf0b2c17883530632057c2cc84ad098e132c24387ff176a07ec64e8a63057229fc69293f108ce18445f792f70d2534968428e9907a241da53fc3cd23ca00ac90f8a7e993b2ed40fd83190b32444c7898c8994fe298c1688404976b0c645c14a7f819a32223ffc4cb0b324f441a98c9d03fa43840fd8bb5063232f426585990a7a17f428d849f14fe065c3ff4c9da8122ed61a984cb090e0b2c178815f0b322ed40fe90e106fe4f441ab9259033240e4700908d20fa08d41d3854f14292ed68898f1306320a4c185819c970716645c14b9f86a616649a54b838d2e2da628e93c294ff4f4c0178165093d119e23390130f7e18d431b8613176a2e7c9fe4a6385222786647825e9057166414982950a860b2428e825e8fd34084710822d20a11a5e14982950592097a2e3d43724350d4e1a98f7d0fd2166434b82cb0c16445c4f08a7f27624f649e08ac9273a2c4457e85c715e51fa68cb83538c1616641658c9d0d2e11445b48b8314c60d4c9e08d3116221fa44154b8386a607e434b47e9881e463c245c19509510d4e34b8b8316d21a5c2288c9d059616643058d2514c60d4c207918f236206541bc92130fd90d4e2cc82cb193a1a5c2288b690916100428684d122a61fa439d8339057217141a985bc9d0f0f044f64a69849209b2531cbbb14d217dc8e0448b94c6165c3018ac5157e2eb42458aba9a4b2da434b8451193a4bdc69288109517115c5454d0b88e211b44814b698d2e2da4588845d15fd2da61658e8727b21a5a534d15b2219299e9848da9261a35a234bc2cb0b32182c34b89e195260cb2415caf316162c341e0882a822327840884a638c0629845338a6314d2163c2454a938ca20c4c5dd4a8993d60dbc4f44a8784c60ce24e9c4bd148d1a5e34b89d3193a16645448b1115262a1c207843b0a7a151408c8e9695131a5c4e98b1115262a1c88b8a7e950f180c9d8938f25051cc625792da8d2f274c16586971efa445c3988a7fa15a46d2398c64514fe4f045648af3273a2bf42e3d26109aa1ccc39887512196171c89f4a7f8c8a180c86386110f921cec53f8a8727ee501c4f789ed095e342a543d0c70f7a432c544915294ff431c3df86030c8a2da45218a658b2e1d4234bc2cb0d2e2b24930873121962c2c5869043247d1a5e53289d30596327487b869714fe180c5b48e8a94cb0b2c74389d306d20b2c86387bd2196445c532910923692996532869714ff431c3e4873b0f7a432c94246978c061a5c40886ab14fe13542598a8694cb431c3e287490c062da45328e8b8b2e3efa532c69714c93a1e5648afd24c247fc3984a6594c2299c85d8a649927022c046910293b7) (ReplayFast.packedGroup 6 0x4a1422183a51b1d073e0dd84e106420cba08ac3a3075e4d446f841138992000c218850d078e031c04884a101e62352088c4c9000610c491d850c81e70c5c0d14003a2b6132400180f3028a04442868da11b6104462848429000603cc06b915b018e02441a9803b083613e419b931d022a044426481131b1a299c0d781d30dc646a43548099039e35dc88b82451afe06e41858cd0848b09941a2849e839f36340a891ff247a1d1a089d20d0852000c06b915b018e02441a9803b083613e419b931d022a044404091ab247a044c0d581d30dc61b848d486a923fe1ac404c82450576017c0e786c4857738542468e10848b0ef470e83e71c21073e13082f3052e091c0e78de9091a37920e7c25702af00a4097411381ae456c8d58003022a00ec063833709f2106c6cf81af03a61b9435f811301da04ba079c0d7018e000c01d841b09f20cdc0794111866e132427c841b08f614346ca8d671aee362c0d580f1028a044208ac41b09f20cdc06b80030076031c0a180f383ae1b9435f81148007456c0488353018e000c0798033039e055c0d581af1e6646ac767415781ae456c063809106a6000c07984c90066073c28688d908f64834214833702ae016437e808109f218340e986e50dc61b848e286a900e202642008403048a46ac3f6923d133a0c747868f1f068e0ef478082bb0d890c7640d881909b232744d442458dfa3afc75c8a6707ce0d1c36282bb1d65073e19b81570a1236846ca8ebd1d5a05240d581ce82af06b409e81ce81e703cc2848da11ae2357c09f88d881e713242868d7308f610a49068d6d088a357c8d58d610fda48f477f899c8007456c0488353018e13e400191ab1b2a114423d850901e6055c0eccd5f088a35ca0abc15701e5056e09e8ec082af0e9c8d5920d01eb3e8c76040f3a35648341b48d6d1d723c6401981ad027a31ac4738579088e0ec2001d20d01ae456c0488353018e020419b84c909f20c740d581d30dca1b8c37091a90d521de40018d6d006602642cb80f30a1a1fb478c845108f60f1c78a83e309b903ce13080590356132428483f11b4210dc8c78f171d720d940a4815701e63c5446e82f3077e0ef434486c503b2091414b82571df9000e19b80d7018e13e48ad831d0356074c37186a90e9e46a41c180030a123684790400397ee1fb46b983c707ce35bc1a8848d078a05640ad800301ea0f4c929809887070cdc06b80c709f213248ad831d0356074c37087790dc61aa48d4809106a600cc1d28099071a14343f6847b078e0e0c2d481bd1da204c407681588b53165c0d58ebf1d760f9c26e43838b2e0e9c1d281ab02ae03cc1c1813d0c9605643118d4111cd0e3606b80c7066e13e40e983a50dd21ea48ad809106a6132428483f10382368421b918f1b6213dc1b288dd0cda19f478e838d071e0f042d48f269e4335c42218d5e9da33b441d38d731dff12346b74ed19e5212347904da1899214240df8437082604c226ec48d07a626ec9bc84dc863b483499340c782f205f40c180c7063a48346d08ed11b2a3b341d28ec89da33684063831d241a05f40c184f90a123b440c191ab1dfe3cce0d781ad1d7d3bfe0c191ab0066483406b83371e6604f40ea86e5238a01b47d183a7047a3c1c1a28efe9f473ca42228f1a9e673ae41d38ec09b43031c18e915b02f205f40c184c91ac236846ca4f31891205c26d0c50902f200440dc808b0802100c88b8bb919a136562648fae863b456c0bc817d17f6031c19b84c90c1a10c428681c126a6368495d831d265a36540458d029e570ebc1d28f868583099414c82c09b2b04cc99681c107e2035c27c8f311b3a06b40ea86e50dd2471438b8d9518c63caa6cacd97271e36540468d029b431324218850d02f21f7c30680c701ae456c0be8bfb26a60cdc27c81331b3a3cc40d681d50dca47149068f2b1b42366a795cda1006601b47d38f2b046245a47d14f319e6235dc1d78f329b3b43e46ce813d1e614d4e1a18c9aa64f3584768cec9074e3b427d7c50d17ea10da7cfc3810056046a6d0cf9f074a0e8c6d04f9f9b3a0e9c7d74f2b9b363e7c7d38033046e01b21a3c34719352fee6d986f0818f031c218805302fa035c8ad833709f22fec9a9932702664e5c6bb8f2b23621a8435186e70e2e07540568f33047a0b1a9ccd06509514e5e063805302f24c1a993d3270cce1964264860d19354d4e0bc930726a52fee063843100a605e48ad833709f24c1c5fd538f84ca0a641624bfb835a049c029817d01ae4d4c5fd81d50dca47148d88443241a366a993c4c9018e10c4286805302f2456c19b84f90c1a4aec3ef932726a705f40bc811b01ee43e45fd53278992456c0be80c7086214340bc860d25761f7c37890fd26a549e61a883e1072146c6019806ea1f3052409f8d7697f7035c6ce8f31006606b409e90f903a9031e0c1915b0992183437e91b124f2201c228915b264e031c2cd9352818f162c0c1818702fa2fec0635353812e23ca93cc0d722b6060c0be817901220cdc26484f90852104c2868bf51ac23b34019814900de1a84373935303aa49e40d48130a64f060c0be817909924c9c23d850d086e359c1ad8bf517fa3b2475684431d994c9e2cd809714e1313e0b78c4d802a4c9a5fdcbfb189e04f48d58c4ca36343f404b8a449acf06fc09a449fa362127c6b3537580aa)) (q (ReplayFast.packedGroup 6 0x30405f801b016a031c973862711090b563a183850dde030405a8013011a009404582d50b3220141a1910303fe17f429f46ef8e8616bc046808b0dde2014190830d068a23142f9863d11991bbe1c285af018603044428bab0c4a1bbc2de88c51bd11d0e2d787428577396c15d4743870a203c41287430642202a412c089011a1674446480b802600940ff8c29256a21423a1c80b070a030c06080bf0112022c19992ed118a0c3c6f48743108632f411988251aaa365c0be8da690170e140608025235a030405f808d01164b9c40586290f0530a6044808d0d231a446148d4f04c63552614c26504ce36ea465c5990b89231606080c30b7a00941118e190a9e1d0a45dc59b111b0c44148480f818202fc402832a901717cc407452f9c5a14bc71b47f3898612a21c2c3850b5f02d400990e6870b1fcc1c280bf0046004c01285af0e86153c446880b0262210c1028129045e35ea3a1c0c1018616f406080250446023c6e9808d117516be06080250446023c04687430b5e374c45dcc291bb6152c46545af8cda02fc0478023011a153c462888d026236e440581291afe36246c8829f07c20d442c085af26e247b23a1cd530a9e23142a7888d017e023c011808d026236e440581291afe36241f0835107221d0c8c490e3046622ea6dcc5771085354e01180bf018200941118d53026235f26a9c0c1004a088c222867d1bad1bbe0608025044602fc01186ef0c4a2334098854f0a9635f46ed84450cee375a377c5f30ddd30a66e485811bb51fce06080bf011a022c3f98c290be61e0a614c7f3018202fc046808b185217f43c14c29818200948d68560919305f40e848bb8b82360241ec627106f142431d47f38b62030401292468d23354c6dc82691bb90e163f98691070a233a377c0c1017e02340458782870b023c70888c9070a229c1b88e068d23189c2a380c1011a009404591ad0ac217f4377869110091bbe0608025235a37440098deb011a378c11788370dde438a41bc08d1bc602246ab80c1017e30a46fb47f39cae20f42b580bf004604c441b8d8702521fca41ec0c1002600946f9883c870b009c0098385078249c445d4e199c3215346e84e579086030400980251be7088c6e8822f1bd708146e04de9811a378c0478e111c321604467926b1195379e016802b05bd37962cd8c589b3f133418b90509b3b191c2c784c10ea13656326866a9b1b0c441858290978712e42598bc29aef16741bd90b29ae70a4c07191808bb3176419d4d7189761d4239ac61b02520ce41b287349ac30dd482146c786422012163c6c7058d35064f78af703ee292a675d17f1761334634d806c98cb054c5674c5d8a223e4a602c58d26e52516305860d180924de49b8f67128930de12482fc981b18849604bf78b321b842e24bb9a5fe2d8c2e24b3987f24a8a47bc60d06323312474c38909b9218e00b8c5c90330acc96847ed8b3a14fa3bccc3723b10ec62cc93a083db185c2b783b103da33ea15fc36f097a164c2b982be8e9f1d3c97e8dc48e9f1d3c118822d20151d3e7fd823720611d1e32e8659051a1792388c6650cce068a374c60d0c9e131433546e182ee4762357c4d5265d1ab630a84d3223d1a9e07781ad27991a36266928281c3010c07046898962102c289837501920f0460645df80a610d226ed319081244c20ebc40d10c5074e26e81d303ad03f607c80fd094916a6266843a89bb060c0eb444f87d233aa223c0d500e10ac6158825e877f18841d8c21121590e361f7839887070dc406443658e3a1da417185df089d0c7623d863a858b0b140c0817b1ccd0b1672c81831f2d0aee15d8e38858338f4766817d1dc10aee76e817d1d91075e732817b1cad074e0c08f94839f07dc5824113954207dc51f4111808e4eca063d28f01a102b61188e84807b00dc0374003866e132427c860d01ae456c0638003086204440898c7f048a00f418b866b039e0aec1a282c10d1a09a435686af0dce1c5c0e980ad058900f68ad8003086204440898c7f0992031c19b84f90c1a075c13090fd0b3a00f43dd82ba807b035c01e80990d4e1ab437d86e703a606a405681ab035a367407c812505e647d418e814906163d9218ed2411afd09169878149027a3dca0ebc1d7018e25ca0ebd15b000610c408881130992031c3068245241a075a160c2c1029204f47b542c186ca3602122cc7f26a5075e0eb850d01ae0cdc27c8245039e0aec34682c10d5a1b9c0e981ad22750aee15d814922f50b0606b868d0e221ab405686e703a5091602980d7066e4aec3ef811b1b3a00a40d581d30dc61ba435487170d1a0c7412e82c10489075e0eb813d06cb04fc6f94245848a00cc0a48c6b1ec90c760358cf70577370c09f8d7a848b379c6f183a31bd5044e063811311a9075e7b58d81074a3da20e7c0530a76319208ac0330131044e26480030862143404880f30c1a0c5c0dd92190b3613240018431062e1834048850d01e606ec90c932d24da045c02981130a7631749ba41138992000c218850d022e0244079860d07e20c5c0dd8721193648640e7932d24da10ac906890302260cdc27c80c701ae075c37487170dc61aa4088805322b6045459c84f1177104569968091066e460c681829705660adc2cc83810abe00b412281151cf1091604c88e9058a23dc47c803d0ad6402a08ac091022a) (q (ReplayFast.packedGroup 6 0x291c1188c0e99b300a48d74cd580562ff2668c01d004605da666c01f042d275615b8e428dff291c2a886ff27ae38b237bc01f0dee3902030ce41003e08cc11a8e3300c2351a38bc01f026916b62d68297005246b22d6ce2f003a0a7e1518e43003e0fcc14f452f866619b42d642a1835a38aa127c2ab13a906a606d814900dd01d6150824e803f007c7198075102e351a00fc01f1c5e390411980751a8e02e48ad90e700f238dc29780192812284c1cf8bfd1c7101d6720807502af036c715407582ae01d471c415782ae06f4715813d1c4d055e51d8e3b010e007c7178235038238fc0ab81a9019a1c5c7218ccd22e2318c71b4ccd803e38bc02e81a90d36490c14d87ca86bf07bc12f4157819a070471f83e707c638e471d835f079101d60de81c1034a389a00fc01f0196055a00fce2700ea390c00f8ccc80eb01d405c80cb235a005c0f090e718f6351a666c0cb235931ee716823b1c81304e264843a8ab30fa41f285591c710b0e09e8e2a80eb02e406591ad055a07847188e2d010a0a8416180751a8d1f2e2e08e328e2f0164151854d0c861b140028cd08def019c00d80d124160a5c15982a91c6238bc71981df0e2e086437b872f18f616042acca3b1c750b0e0e08e2b0f9638fa00fc1e91c6207847168025003e33342ac82c3182638e2666c02d07fa38e422284431c7e38f4654c1c1195130e614c80eb1c6530661568e3082af055c8d647178036153c2a68e391832390a0eacc3903a90b0e16180e91a8d0b0e2ac8e391c82034c01b83a7047601c435180eb0e2e38cc14c82630585332e1a28c14987304f461c4cc7888a30e265fc30b2081209e00d8e4080c3018407380d0853f0a6c14f8e33104e38c2654c3f30cfa142427a4c9186ba47f2638c54f1c8130e60988e269827320c0d24c0f810a3f8a5a4d1eb1c5129b61198e40948f037c7154a33835e38aa510c3e9258a390a4a2c0d1114b0fc465c434f8c8e0d3a405c47908e624c20e9c1d31d8905067e98da902823ce2381c141028e052475746878d0e099c1318e4a8d0f391c1328f468d0323bc4b3810d148d198e2638a6c869f19243258b48869b0d348f6403d9afe183401e8663283e0b3c6098ce7069d198e405834f006e182430682cf04c20bc433180d51a4208ec223869d0d5202640bc811f19ce304a331c60905e230e2330c8a515a50d3e2e085e70bc60d3c2ae855b07de43ec0168220869f202c2e0860b0c120b241a792590446335466c802d072e33342a58660869f341c40585c105920b3c1a7920904ea1c0c1cb8d550c1618246078661973a28542ba8b92869f182c3068cd519b232fc665854d046a28cc1ba8a20807b182416782f1007a33cc07c86610bd6198c30682c9059e047c0d18277061a0caa01ec94519e603dc638803d027a32a201eccf301f2182c41f8cc7005219842f481c11a3a12941a78d0f007a076c1108ce0869f182c3068686807b251467980f70c1620fc66380f9192232a406d8c71010600dc02c80ed007a1a6c3408445069e34448858d14807b202c01e4cf3928a0b3c30482f11826182c41f8cc719cf0b3c30482f11016348411d88ed028632a262dc6091e5d304e30482f118b5251600a82d1059e25121fec3fd0145303e607854d0a9e34e2607ccf30a96339a4a2d0e7181d202e6cb880b1a0e34b469383a723ee304a405cd970bce178c30482c9059e17041748d0f128a0e5400b880a9b2f182416782f11afe0eb469047cb87d61f2a6bfc2cf102e303e30482f1181d355630482e91a411c0e01680190e05341e305860d06f930a66149015207a08b47024c29985208d41178dbc98533fcc11d8dcc977b06e418640ad815a2ef46aa82331aa12ef611a823d1cf902b674980ad1ab9251e5de905c911b06ec24c8172911339b497a8db490d30e9c37746858d0a260a42ed1a3040121668fb874290970394834483390663ec411a8da2906708ec1178da48e9f3c0c3a78d7504623be2082c10502dd1d3e44682331ac91d0e3a7884b0e8620cc3a7884b0e8636ea425c74f047208ec1178dca906708cc6db481f89722b4240bc0e700f9108600980251a0d0e162c790d285d714642d886291066156a160c5fb0be24bda047c40908ae108200dc08901160b040ce8947003618b4047808d10da0e1465e884b06260c5c42c887f04920f04178905a8583207c00d82c124e2251c40b92771cc60bac42e9269109621a442c824910fd21a63fd801b24e221a423883211112498c9bc42eb928e1fec3168337038a0bac76c42c18046004c08d820990da205c43f83c10411092e12582c0903f30a4044808b24e2251c0ce84c1097a207a104c08f0112022c1048d7f1f36060c72e4d7f811e022404582091d95354e2658d949a0f07fc9b74c29896621b24a3d2710046004c09048c58782163c4a3848e911b08d411e8ef28037030c01390fb0035210e13382651dd120ce061802721f5209630292c2901746b42ae477b8be617f42ad46ef806615f422386a58ef61a9216ac4bb1a0d006e16a801b1109031e06180bf24e211ec277401b818e006c17340c7817e030400d92930665006e402801b017e030c05a80c1018e004c046802501160c843c185f30c7a0d1437781ff10661d0e11a823d04763fc2377c08900260234012828b104a08121c2c31919790b561c282d50186) (ReplayFast.packedGroup 6 0x24b426981c7249d0326122821f098a132425684510192093c57a828f09a62bfa14fc363072d0a3e20681d70ee21dbc3b4877f2286455c5ef424f88a2250449b894d081a075c9d491428193091410f842d098a1324256866501924aa44a0893712920dc405b40c98b1e114495480c9178e2f6c1b883d70a261d4c3c283830aee28c2064c1c7049e2f2c2898371145a01ac2bb83b927f20322127c3c109a6473c85e4245843e10b426284c90cca11445f08bd51746254427681c709a6103428187810ed2450c5f592a917d20dc47ee421f939a13144de83c10992271c256845125b508765e28be28433138c331401f803e15cc9c6421788d2347a0efc7930a650696325939082af0dd4064414b8bae43520a0c63702961b2c3e340dd897e2672069c02b0032046a068cadd021a25da003c0071d2639ec1318e8c816f12cc2c783c11a2e075a057c245028101ce88181511941019e17184410f59019616c812908ca0a02031c45700c310241ba84bd083d015e2cd86e8803f15cc29b401d862619443068cc4802319243038932801b037c10f4007800e4164133900a800f09a41329002800b06e40ce4001800a38bc000800718723062002c007000202dc14f40018002001471d800d00c9001638b8e2723ee0f941f18004801b1c5c71391f707d20f9c002c0d11c8500060008e2f000a47dc6a3916918f5001638b8e2723ee351c16187171c4e0a840008e2f000a001c06991f71a8e01648bc8037002238b2002c085010638c465f8e2880031c5c71391f71a8e0b0c00e800701a6007c7198057066e0b1c00e800701a647dc6a3806d001a000400240578e2e389c02b82a1000b007400380d3017a47dc6a380590d8a47448bc869b23e600140398219071e151c1cc8e3880af02140418b491c61007e0758006803b001c05e80bb016a0182008c1e1000e02ec8d6400d8e2e0a847134007801a001c71c806707de007c720801b049d003672180071c720fbc00691f71a8e015c0318e2f04621bda006c0071c72019c00f85591c86003471f83e31c7630c42da83f4801b156472187171c4e47dc00e4007801a007c00380af0021001e0318e2f18e247dc6a3805704620a6c52380071c810046098805700c638bc14d91f71a8e08c45238e2701ba151c0088e431c82001c1f380d0802303742a391f71a8e015c0318e2f1c4e0a6c1188a47003e113c1f48011181e11147188e3f07e2482a06ece2700ae018c717829b23ee351c1188a4700b20374721855107d221dc321838704390376713805700c638bc8fb8d47046239042a783a710ee037436880d1803a38fa055c49902e1019651d8e3880c7390403180cf0155018e032801f186238ec06880631c710346032801f07de0342031c065003e018c71f83f101a3209c068406380ca390402b91f71a8e007c00d80d107e6390c2a5829d14660d5202bce331c82003400f801b00ae018c71781df07de38e42a58e4307fe085a031c0570036007c2a6854f1c8638e4155828e80af47dc6a3805700ca38bc11a80631c4e47dc6a382c30fdd015e8fb8d4700ae08d411d8e2f220e38b202bc0571c86006c00f81571c5e069415480d082af006c8fb8d47003e1b0c1538e39220e38b40ab82a2854f0a9c00d8ccc854747dc6a38037001a007c6778e3b07ee085e6638e3e834b0a8c00d91f71a8e007c06783df034a001c10b8e38800f0e9c00341a5a3ee069202bc01b003e015a127c2b701a1087e14e91d083bf007c0eac0eb0d8506960ab8d4682bb0e9c8f640ab803e019400d82b301a1016e0d7924280af03ac127401d9c56351c02b801d0f95015e4138056803b04f405580af001a007c0328e2f046200440398c150d420cdc37381d509f2007202bc2b7003e340c00ec67d07be13d2006c02b19aa38e40068e29003a0f7c1f383e100ae38fa00ec01d1c7e016c5238cd11c65016e8f78e27054233647178cd51c72016c15482af056e38cc7188e43010a077c2a88a6d25bd016e0ae91ef1c4e33647178e3519aa38e400e8e3f00b616b400f866f0e5e31c40d28a6d1c66332c1a2852f1c85069666c8e2f001a38a48f78e2700b616b40148c0f0c8638c40ed830b23ce47ac716923304c20cdc8be8e3280af015c71d415d803a38fc0068e290056021c71d80ed87ee015e2508712803b47bc7138cd5088a38e2006ccd51c7247bc71381a5043e33648f7815116c2335471c800d07c238ec5108560801b0034721867d00461bfc7198057003a007c523839101a247bc71381b10106016c2d680ed245e46a419a82f302ba122427846ff801a390c00e8023003e0aac4788391801a0fcc721421f801a390c1f98cd51c7247bc713801f001a390c02b81a50046007496a80d080af2754006ccd91c5e47bc71381b10106335471c85ad0aa20fa400680571c661bfc6738d4680af0aa4006ccd51c7247bc713801d0046007c00680d301a20fc40d2400d99aa38e41f48cd91c5e47bc71381b10106016c2d68c512312003410f8e3314da1bfc02b8d47070f00140949178843f47bc7138cd91c5e38d466a8e3907d206c42d6808300b631443d48551003e0e1a006ccd51c720fa48f78e27036216b4041805b0cde1d14628918919b238bc2a880ed2026087410f8a6d001a076c71983911c5a01ac5148d4699e70fc428484ee99cf0aa41578e331c62)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2bc4086846f0d1613647914365857e2c3430483650b162a4a0e1c1c3156d1ae60b9897f057e2c3430483b314a2025c0aa80008767166c87e436586ca0afc5868ad70126132c18b850d13ea114423d806b15ca0dbc709875f0e921d541d983b907ba0e3c2bb809116122c0c243936e86cb0afc5868093095a12f457281cb88f614320e1c1c3158e0afc5868ad703962c24313831d154a2b9416c8e13227a1c643ac41cb961e2b5c0498619154a0e3c231812905b244cc1b2913d09b21c9c38d8af10f6a1d6c0a88e130fd62b920e1cb0f1e5a2b5c0e18b090c32072c4bf84c1038a0e3c2318531160616642ec859f0b8a0ae439a8aa48a6318142b485110b2643cc1c141cb95ae118c584848b161a2b5c3f784cb161e2c2430c8f2d15ae14c42cc838f0d722b94204836f097a497426e81cb280d1ae623d8a63072e429a298cad701262c0c30285110b260e0c3c787b7096612f45788ae51d5211ec832448b8a622b5a0e1cad7038625fc0e2848b161a14c623c801e89172b5c313831d15ca384c964833a8387151c5878f2d15ae070c5868627168e0c742288ae50c36384c204836f097a1d6492e90cb0b16501c89f81cb863213648cb8af083872c3c56b887910fa18b4308847922c61aac010863507d62c0c3e485730e764b3c19c81cb03860a7493d42bf95ae14c415f84c915ca11b400f42bf95ae2eb415f857913e90afe15f817312fe14c45878f2d07ae180c95687c109150afe2988b0f0c5a2b5c0498021160614342b98451057d14c643d887f092310042018c9c891713043d894070b2643f43058b02857f4ab43e287490cda0f5c3168ad7062e00845818371057e0ee4572800b076d0f5e56b85990b362c0c52883710ae6122c1eb87bf0f165032245cad70b322c0c2b9837101264ae45848511255e1e443a58461216d112695985308833175c57243d7961e18442b984610c610ede30691c282e725fc328864f18aa2adc0a98af0803f0edc0b98ae50992183458786031e5a024c286890f0832445c8ad8ea915e2136451387a9003e25fc74f8a5121fa0f5c563401f95ae18b401088f716062944a03801e883305cc5728b0f121e2b5c1db862d083225fc0108b030ae64ab43e2874903620ee220cc4c90c1a2c3c3018f2d01263a7c528859b07ae2b1c02b90fd15e2136469543d7838a45921dbc36915ae243c1b88b031efa2c242b69155071e1f143a483b7036301ac4fa417382e60dbc56b4173897a06c2049c793161a2b5c0b98ae506de12f404984e70361024e0b98ae5097a2b5c1b78793161a024c57884e10363415c587409390fe100443d80930f662b5c0b98ae506de20dc3c98b0d083213442248759219606c45878c53265d06c643f840110f6024c3d98403083223c2049c87f10f6340c14b817315ca12f456b836f106e14242018793161a134443c8a51280e122c33684e11a622bc420684490c2a1d7c3ac84dd0eaa44d43b2838f07ba0f5c248844d1612024c0d883b10d720df484f448b95ae0dbc58686031e5a2c3c15f8e9f160600844bf4173906e1424200850708061e4c5868603083221ec43f848b12fe0704681886314a2055404b8c4502e640841b48e9e82e713dc1938af112fe2adc0b981531cbd218e306887b10fe4e9c3d9886309ee23c669885c490c74084374918f081e445c96684a889171e4c58686150c1a20dc56b841915263d6424584e309ce2bc401084b310c5122e306841915263d6441b85090802141c3c98b0d0c06122c32684e111ee2bc4a0384b3282d122e01084f70dd2463c20790650915218e58185730b26347a41bc793175a2c32413d40727211e4e28487928fbb14442b485528f271e4c95e8b0e8f272d1c20c866d15ae31b420087dd0f251fbe2b889f48fbb2a945a38b09071e16f415a89f50f9715c4108904a8f2721ec43f9286883313442cc859b160629443c987a9161a2b5c1b88419168e170c2018b0918da15a41c7909920da333c4318ea3256209a480e441988f62b9425e90eb0ebe1e3c20c89f48f531ea4587401f88a22c3c30d837126ae007a3d4c59916062b5c23085730fb91e4e2708af109664f8c2cc8b030c0a162c3a28b0d0ea21efc864890e8e8b189441b4273812e130486882728e5f18143038b728a43148412f42df82020b7a158c29505160c44158471789ce340a37fc46108ca115c48f46f79ef232c45b8846312611a1e218911087230e443438e4886c7379c1b142e5842204a417246d18566089a362c0530862444c09046c39f823d5c09e8dcc8d7b07ac8a6466f8c2e198e30191848c87192c16c86c088ef11dc86345d788a601822ddc4cd034e067418980c48a5f0804102859b246913ce15b81c10cfa13cc297867d03820adc1ff85ad89ee05a419a45598cfa0ffc9764551835a0742297c1a301e64caa279c4c7099613ca281c1451895119e0a1846689eb18a427285bb0cfd126630f87650f2a4952227d1530fc21c943b7945705f10e660b781750376128a1c8c0910d0e3d141348f60870f024413289da86ab0d8c87d42c7835a31aa161cad305570dd456642a7a4ae0a9c1b78a12854f0dd492b42a392fa2b8c086890c8543445431a41f18b3207c2147c3ab0d6e475c0d4424f81e21af2122c1a30096068202bc31500ad087e0258c08819313242628245043e03245c383c11722) (ReplayFast.packedGroup 6 0x430c86692c6961b02544ad4b09835e06d47a04a07839e281a581c9f915f707dc52a4af1898212f44cd4ae9a126486c81e484390860002572c19d034e131c70d4ae3806a036c0a1806c95234f645c7845f1255223606d80d51cd1077e2ca82bd03ee077a3efc1070fbe223421b4a8d95222a342c88be689fb138495c449989321df427e4ad7863226021c1c5690a220e0a563c605180929b65368ad50af227ca55bc6130ade18ca552c515181929b62b78bd0856325341584a69827e357a506c2b706611a163428ae8824700ac00c81229417282c2ba857916ad282e5058a0c889f054c25a844e81a303444834a51922226040868ae6948f04243eb4a33a19648fa518cee321763d02516c105225a05ba514caf712f607245614a219a7e431a4fad2c509452786174894693ab0e64254444b881a1364225473187821cc24e6c40d2756075a4e3cbc517ad20de0d58836857f164c15f4477839a11da064c4cd0191119e0d58466851f00e414749bd8c364daa47ac59114d1075e25981d68e8f19443a348f1805223d2425c31719111c7e2fd88f081b3149406c45e786861c7a1dac4c907690a7e2f3829e8a0f141c42541e783ce4d2a4bfc0d52361067e167819e888f00cc22348a98b3622a24adc4c51d5125460408e54929b039467849498b364d924a0c1e313c1178630385e092671634945493189623f2a487c593288514d62c9853491eb00548b748f1882a4aaa464c65d11e9159630d8564849b4bac9d0413b827609322f2c6510bc922a618a90c483f31bfc0fc487f8ae64d1243ec35706c210ea43dcb8709ae2df243cc60315e5218e028914e906f035c46440538236047c0299020822b099408a41978372482a055c1bb01f2065c0554771868619aa1a6c39f06990a7e2f785fd0bea0a7a3b5c119022e1f5a224c5110ace115c224471f8602487235cc567173511de19d920508ed1a5629782948d1f12dca0082168c47135c74c4505898e44220b9c90f0d72007c57d84b902e62b1c0e686950a09172e2cd88f68a1f135c28744198aee188c1c785110422155a0a0c129028105ce0b98419161d122e2e2910708df48342af4419954a187400f8afb02e62c3c26b85ca82e721fc43d817316060ec4584841917ee2c344fa856f154a08442cc871f12fe42145dc8a5102aa025c742441990fe21ec0b98b0307622c2456b9237071e21fc43d817316060ec4584859913ea2ee43e58aa482e71ae4237801f15f605cc58684191e5a2c3c26b848b14a23efc8a2441982e62c3420c859310f110661908f5882e7243c00f8afb0e3e25fc0e3817306421814237801f15f63cb49af8b0e82e7007c57d8ab702e62a9448784190a622c3a20cc01f15f61c7c4bf890f038e27d4292887b10fe4e842cd8a51040205540fb80971cc105ce584861f154a2adc16c8b090a223d64302871f02e625fc00f8afb0ed60c546f288370d1e1e5c3ac877118062bc42628418906f102441b476b9612144452889f5042215ac5b387890f2a155c1c78ad68e3f11bc00f8afb062e1c7c26886b909ae134c5878af12572131c5848aa520a21884581876b0b36294404f8f5910c62c348ec89f525fe08049ac476b8a22181431084c7232e1ba45b28b0d15ca3d6455b840905b21d2e9a0858689172c3c237801f15f61844245471f803e2bec35c871f161a1dac32683211eb221e42c5940711ee1d2c5724879803e2bec2378c7290c7159c2ca8d1e8ed7458c587471f8d7211bc00f8afb10f621fc38f876b161e186c245476b8b360c5c1918321064a18944a28c8923420b3238fc71f13e914c609485308e3f007c35c809f156e11bc57d871f161e186c74c471f954a0b644878aa5003e2bec89e871b0e3e1e2c3b591270bb610245728d9f16062b5c2bb8382906f2b94206805715e11fbe2748cb88f53166c167852f21891e4e313926b25ce4cf415a8c1c8893112498c42418ade0844120474b8c2a11a425b911c8e6b054425446b9803e2bec22f890e8b972c3c48786b908de007c57d845f161e3cb427e877f0f021da42458aa5280e449c2e587508d73007c57d890f158e0734563801f15f615b688286748a630b64886450f83924e22245d0850b3e4f12237c01f09722bea235cb6723764852212c1cd08d64c921eac2d922790ed623d843686cb12d40a988a885ff071419d42bf897a33b20e1c603215106c6265850c8323182c98d409388ca256a00fc01f0322024c95e8b0c81270644049801f25722c2456b856d071a11841c790a68323024c00f92b916122b5c0c88ae508f62c341eb81b106d20dc4581853d0c2a143c2f7941b26c506c60c88ae508f62c34487801f01264ae45848ad70ada0e3c30a845103620bfa0c8c90f08a2024c00f92b916122b5c1b78e13071e1d7c3a489f500d615c41da401f921e024c00f8ae50992122c0e58b0c803f2b5c2378191003e2c320c8cad708de12f41b786071e5a070c58782bf158e0d943048a9312fe07140868425232a1d643b19407226a1b7c9d3819109860f5499a8af086cb024c04a8ad70b1619942cc859b07ae2c0c586837106ca2b9425e846f1d2e03648e5436595ae024c23d8ea9168e2bc458484b30a610afe04982bf161a0d9439a8665039625fc572811f021a1ae239ac36512fe0afc5868609061e194456b80930cd6470c2618ae5023e)) (q (ReplayFast.packedGroup 6 0x1cbe5cb846512491ab66738b9716fe185425993908c5f2e1423289208b0f103c45b45639ec60e02282c4af0d5913fe22e8ad0889346ac0d042f59bce0d520b0c16106420bd217bc457134d0b0e30a866282c30584566418b81c602920b0cabb03160bdc0c5816108921cbc673850515a60b0c2c986570e7627a45bc858685872b4c0b0872f19ce166c2c985870f621d443c2875d0efe27a4161889d2572093426884ff10350b0e16185628a0b1124304818b05ea1414317844896f34fdc67382d512d1217e42f8b90948f217c523486390be218a3b5c85f0ed5065e42f81968faf217c3eb4b5b90be30c25acc85f1921251642f894496a3217c7b643b190be0ec2370c85f0dc12d1642f8bf6967f217c9ba468d90be1a32551c85f193929d642f8d3094d7217c7d6493990be24e24ffc85f14e9226e42f8bd29057217c55147d190be482a3d9c85f244d1e1e42f87b28ec3217c6a1475990be340a38bc85f190505de42f81768d13217c895402f90be00ba31fc85f218114ae2b3824d134511260c581990e5e0584569859306ea1e1a205c59b0499062e205818b15a6164c1ba8417097e1894673863f08a23a5a205c2f5031625cc304864d15a64d84150418b85ea062c5ab8b5d0816264425f859306ea018c224875916b244d431485b12572333c2688b5303ae2d6a205c89b16ba1934238882b0b260dd4545844905422d6432f824c85430c1406c418b9206062c17a8ad309960c4c94482a1081624ac965892688172b4c2058ad888e3217c270867b065224e2205c47115aa159c30986928543217c95c83270e2d062e5698593097a1cbc67387d10f621b743b087c1054233b44d3810d038a108c0c58407081605449828b84854312f423883750541105e086890285ef114c56842f5959a0bd417b8ad3082e12b42618688882f0bd417b852b15a6105c29486898d12161a440c47f168d1a262c986888b0f10245c6858d0b0d105e31287ef0c12193427092b9104a06e40b784171459209627093051102129a295c52b15991a26229840919ce4d32295c2f705ea1cbc569852b15a2164c25b8ce70f621d742eb458786ea339c9b0925c8a57217c263862509c23b0c49c81b90432129c20a936685ef2ab417a872f104a2dcc17b8593092214aa17bc59316f22d4417b899b15e249943df858716e207240cc86888b0f138426192b916ea161c2288cca85ef2de42c98b7705ee14ae0b08b7116f2339c63942f78c9a138429592b9060a2dd458b8a6b05b22ec412482f682bf165c0af42f785ee1efa248c85f1d861242412c72f104a2b4c25e81990586164c3c3cce70f6249743ae85d327221e1a44ec5d7171520965698593097a0bd427092b919dd17a67358cce8a57217c76184e10bd2178c10c89388a5312fc25b899e8a4f185420482d90a5614a4293852d0bc114ae30a84091a3e18c43df875b0c8614ac98c4797a4ba174c9c847878bae2e3a35cc57513fd1a4e15f90728d13339c3d8928d0f8213442c392b916e90d96a05836481bb12c406e46218a2a188217ac2f51599188616c86210f2e32ec3d1943085eb0bd4317cad3159e15261ba85931a1d123e16c86170f2d0e162ba856714290bd63978ce705ea2dfc5b78b850b2612f43d8875d00c50bd659f872f09662d142c982f516ee22745bc83c10a2642941248a6b180a166c1268b7485eb1cbc17a92b909a2102c1ba85930966339c1c283c10c5e123c4538773049a1e7c2cd927514e10e165d08b2f0d250bd6397840b19ce1a2435c8ba1173a144c1e0859309664294412838505ea152486c46b98b26339c31786b88d13102c1ba85930966339c61183c10a261a248218bdf09a21e243c7859f0cfe44d43ce860f280a162417a87869847339c62e8b9a97bf0f045ef4c0599ce33aa5a2c4b3167e1cbc6738b73172e102c5ca858f07820e1486d84d125722e4c3098515184648a259fcb43168a2cfc59e83750b26331c349462f8a260f042058375097a4974602838520be18bc6114d0fa6c21a4a683c6130cc533be56c8acd15aa0b0c2248ad2814f029c94d804b087508fe2b7823e99db2de41ba8b9699cf191c0b94cd982da014a66ac4c508f6332a668c1c9038a248a667c4e10cfd33360ab92b300c1332e270850c998f115c59e414188ca0502662c317069132fe26881b09973407c70f822d209d32c62e18946994318342648d9499130c148f045638ad6158a63dc4c522ed31c61c8813d0d2131ae1168f5498ab0c7423d85f1100d20ce4198fbd1b6a08b47e34c539112060c0564c5189120562622c59d11ed2a1e54390be98730684645819c9833163c3314c0f8c923a42294c52924b9300e0d781d097cb10c47894a3788124d0a51ac2371ba91dee3bd8a3517ca15dc5ce4a358ae215ac5cb477b942e28d42b48a368bf317f42f985f90bfe1584969877a97d72ee41088dd897d3133421e4be7897e04340474be18a3a078429f4bdfa08624f68d3893c96972f641248b4a97b70b0c1b78ae096934f6c5a48aea97af3a740c18fd697ab025c0004bd184c639d25e5c67f06692f1e4c8815316a52f1604080871cb92eb67ea8e9b02fa3eaa5d1c4c908792e46860843a948f17ec5234b87885643a25b2c4b9270d2d3e322864b169d111e8178e2280e301c4223803500012d860dc830902092d2626c8afe961f) (q (ReplayFast.packedGroup 6 0x28ec20385f10bf6190c2b085110a262e6a06ec60319ce03742938b6e827f431c3df89a10d56167c842899b19ce25a425e8fbe81bf2a640078160811f003c00f808f041a058406f813f07d62d540bf8cd109fd05fe24d899e827f431c8b181ed0f7e1ef43e4872505fa1cec3da89c102a62d4c8a08b7c81bf083430b86030502114417b8abb05b21144264861719ce0db406f84ff0a1a1344408913f0ace15d43f087e30e4a1c7485f87b505c205fc1ec8fbf0b1a1ee206fc2d908a213e430b84ff0a1a1344408913f260644cc2b385750fc21f8c06f87cd027e1c9438e81d1217e0b8425786e486db13244d0850d09a21f7c2278b7f081e4e6217bc4c919ce2d0c4c6850d09a244fc2c984c10d310a0686387bf0f7a1c9414082fd0f6a2f1c86387bf0e4a1ed43de82fd21be0bdc0e281531241058600f8b991352185c673859309820584331420d803e2c9458e8985162a083485c820d08a2184430184c90a1a13442c984c10fa5083651081c51229023e007808f041a0db40cc848f15161144673859315e20f6227fd3890882451a257d1f321c5123e22b8b7287b3180c3a890dd0d6a1f8415c84d1258e14342cf83778cca17121b6c08f003e0b8e22b8b7a841b023c22b8b1683db2cec4c692f11681023e00781ed003e185c10690c70f7e1ef4392875b0e320a0416c87b505c62ecc86f836d11b2247c0bf817b011d0db686f81c505ed0a0659d898d2626245a106c9a916be4c4c49641ed803e2c9458e8b13130a2c5c30884bf034b164c0d2412b862e132c66293210dda06e4079824519e9003e247800f025613fc17c90c70f7a432c0f68aad15a24e6c17e8ace83db431c3df8ce7163a2c6c0f6805714ae12e47df41ed9636184458c84af09aa44720b0c575143104ae0078199001e0be486387bd219619d456840618cea2e22007c00f05f22ab40328902801f003c00f8b25122a2c8c59091630d5613442cf85a1163e100c26c8b19081e256c10c8a3b283a2d6a007c48f15320be4556800f00c211440b081b10aea13445078593097a1ad2030cacd218e1efc3ad8060801f2dcc22b8a1303da228444f82d90c2e180c67390c70d560a043df87bd0e9a1d6c38c82e1097a08342049057011e04ac360837706da042c00783530a2e02442c7857f07b1141e26c887a891f2a6455682f9091e019448d448f82f21dfc17b43eb89362d0217cc01f15b50bde03282d921863a045878a2124be1efc3e483eb0e4a1cec85f82f906720a6417b4471a22e256a17ed0cb0e461eb426887b502a21faa17bc0df0fa9058665f881081bb03740b0899a83df0bdc4cd4161897e12d45b74037806e0b1a00fc48f0642058400f848f05fa27a40f78201100a18943f783d70d12103c306864d1032216217ec1ef003e4f9c56982010a0d07be24781ef05fa22a40cf832304be005c60442fd82c2007c24781ef0b36193418a83b7018e015c5698aad0c0a164c23893e70c1a43fc2568813107e04bc17e8a99159e240c9ee8bf683df123c19081610c1a193400f86250b960804295840f07ae04d452281ef0e6a27a40fb8a9902e62ab431089028e6b19340b0860d003e18942e5852b081e07bc1008a4507ae04d45a18a13163a24945ca8b790c4304a41248f4483df07bc12e452b8c9a05842e5801f04022b4c9f3864d0b96141e8f78a4513d22a64567890302e607dc09483c11e9d0bf617e899c89d7313442f448fa56a007a238cce717162df458d8b8d09660f04206862087af13ac0dc87ea818f2d1c95c80c704990d962778c4086bf189418e401f95b211c4190801e85fb268c4c289a511b225641e0812904223d6a00fcad30b260d7c00f8ad30c0611c40b08ce706ca0f5c5568ad109761f3c3918a9905b22914567840f098a05cc2898249214a0bf41dd873487af058402b8ace86cb11c41af8ad302c219341b28a99148a05cc92889e886cb015c2e5899c86bf12cc569801f155a0d7c1b2861719ce2a449c843658912180c6738a57095e1f3c590879d24e90d7e2388805155a2b4c30181610c1a1934673859b0b9643fc25683651532185c1eb90ff059e0c542cd864d06bd0f5e67383850cc50d9667389850a5619ba1afc62925720d9419184070a0e0d7a00fcad308e22ab41eb8161091e2a6416c801f0e962b3a247c60d099243fc52243d7955a2b4c1eb8a990c2a25cc206860319ce0d9416c860319ce1dfc2478ad48e97092420784e1260a256c0a883bb05fa499c67f448f8a221d2a1ebc1610c1a11c426490ff15a619342488b93155a180c6738a45159e0f5c54c840d24ea144c24787a29727183487b48a3878210340a9913909291db62e5809e8e5f339c6398ad088e311c448145878ade2e4a238c47109822b4c2388abb0b26161a317c76d0929161e3028ce7038a1baa238c471103e3012257cb1b095e2c62238cc0512e60584306864d08e21cbc2c382a1096618ba397cad90efe2a648618aad0d5b1ef438c83d488e3228c3978655172e432435687bd08e21c645a183d5163930c62428fd2980b3014611c59315a5301697c8ce70ea21efc8648ad8964711945914bf782a6446a5efc7890f3a41525e9c4c9199503f607e8052973b261425d8b1a9723130425c899e86bf0d7c1484b7983ee2b4a45bc80f1545227619780f290371394273832311351dfe56c84651205) (ReplayFast.packedGroup 6 0x24962cd83b68abb428485583a11c450fde2ae83c9019a04941fb457f8bfe2d84982442b819a15fa1aec60106ba10ac70542e388c20b8a48bc48121191ece19483270f6523d6265835301f203ca07dc16925f6510401480fb272923a625c89ee8b0f02e42c348dd82d246e2209c12f0266104c403448f8982123a450c4d3139921fe26084bd1361218e1f883f3179520460bb867e8f2f18342cd865115261db2397c8dd0782239235cc59b0b891abe30b8613166d09d63c38275177919ce25e84c1135d19862d081728cbf2ccc2348b2a8c7f456ca0445f98b32182c8914575897212f456f4517897212f45944501846623d227ac5b50abd122e25e84c112e90fae260898884971194485400f801e29b209fc4c3027d058635c828c827f17bc408403da0a20082007c161049600f4306813f07d6003c3288304801f0c64266860d0c5a003c2ce8d9500410fae1f5803d027e13340b0860d274d0fae125862d007a04fc26681610036003c2ce8213041a298c5358451103e339c54c86170e964e4209fc24b0916058409f862d07d60ba428c87ed007a084c00d8d770c7e1674531860d0a024f5c2d384f50a2e0c441db44f58c5213d430090fb0bf1145e1f5832c8a03092c0b9858f0e5d0fae44f81608417426c89b413f807a092c0b085010c5a166c00783110ca20edc1058c23027d082e30b824b003e0584316803d001e339c3068603210a49842cf83eb219619cc1054501803e18b42cd800f062219441db8ce70c062c745908985173a2c6c592858d0f9e432c28b8b150392140426884d5161a2c6228bc057210a2c642cf86ae891713044b94161849600f428b863526de3df42cc862d00360ec401081611532197c245859f0b6a0cb42ba8067161a138c3ac457599ce180c3e790cb258e2b6a0b0c62d0036145c1d88021049600f431a936f1efa0da42cc860d0c06198426492bb091616cc9ea857502c211443cb80670f5b15748c7479799ce1f3c3918173148a34a455641618496145c00d83b1007a3df49b785990c5a0084330860d09924aec24585b327aa18d41bd81ff19ee07840b0806726f22b6a2bac62d0042180c2ba46618c5a006c28b83b10042092c32fc63517221cba31ac5970b1e29ba2bacce714ae3a7c4c2457389662b3a295c4c1135104fe6738603141604fc2ba8a1105aa256209fc9a1027e2e2228bc24b0cc1141e83e83a71c01092e28b85991efa4dbc245859f00360ec423085790495123e25989b682c7386c0b184e118810d568c58352807b00f44f58579159900f6685803d26de3df41b4862d00360ec401085990916167c125857919ce2bc40b9858f0f2d092e7cc86350f7a432c33989f8834b130c4ea403d807a006c126865f003e092c2b9857910c6287c30b92b90c5216c41b682b309a2193415392d1097a23a4160403d86aa00f2032c3110b3619445de828d052217ac1828c20807b3e6443f859b007a01945cc8b1d0a562d5c31a87c90e76123a032c03d0af227c201ec5750ae6283c105887f0ae615d44fd862d001e19442cd8f990c6a1ef486581a5161e1eb4032859f0a0e0c1401e85c4834b15cc6738af10349227e912932090ff21fc28b8ad290ff18b42b985750b26003c06c8ce70c06283c4ac84bf1a6521ee00d840a891f2c3c2cf848f0671218e4fe85791639217e25c8ac08e6b182c29c8734902317ec27089f5199d1f7e18c81908fab0ff463e867e81c7038c64347cd809a01440d347b98a324b9c1ab93b68f53132c891444f88ae113a335c3410cd51ad615b8a58841b00541bd86b514c6182c00d853d0bf617d42f7820c8563084c1588544811f46ac047477f844645349cf474b8b1e05ca39ac4290c011c7e07b811b00a21ad2376c1b914191b06a1080948d73308414846b58036151429f837b16a11a662fe86988d57380478581431fa51a9e9eb915b0a891a668d1853e8a47148c66e42a18ca20a82321c58f07823d0a310c5931ee9177e261866a8a0319143018500840700b400c820281bb192c06e43f78fd60fdc2ae4587862e131c0b1856684af00b412b438590fe0e1443f8587142515fe63d8c4f0fd5159e65280f28abb103c262852d93aa03e4254452ba10a167c3554529862e4b72293c0b92849147e18a87a88a2f15e42b989f089ff1834327840f0c0112be26c896a893700641e4448f85721712227c45d1439101e33385c487d712b461187ce87b313c438b436d8abe15741fd851e86ab092c1aa8575091d0d5622b8a0e85ef100c52c42819b3a303c4d542738bbe10da125c5790ae611b450f420d90c610ea105cadb0ae62c1a0f7c3ef06a907b60e08a58834b18549c8852d20ad05fe2cb827282c3130c38f89d482a7130c665413f99ce0b545ab40df8c8a456206ec6471699023e07b824a80cf1304259899c80cb1ef486587bf0f421eb42688cad1932090c1dd8cff02e5018609b86a6801f003c54c80df00c21dfc86387bf0f7a1c940328aad0f6a0bf46324065931a019446c406181be2a64007806103de023c2478af105b2185c30180dd0e361f8403340dd8b264992047cb43167a12fc2c986b90385018606f8a99011e003c86387bd219604fc55680dd00c2054c29484bb16e1054e30b81a481bb431c3df87250f6a054c0a882d90f7a1c6430b82e104163a04268860315a6037426184a7094a)))) (q (q (ReplayFast.packedGroup 6 0x473429949f58c9e4bca4f3c6451ab527766b9828c912f0dc41b78bb690a321441248896939b4d9c25549c7838e07145b549439286072448e45df8c9e177a4e0c605268d26de0a48fd6936338147eb813d1eed087610e84d3138d1bc60d581ad0de22774380411d886204724d6c097244121167e2822d1eb9056e518814302b516ae5cf85ab108a208a4d5cc530e9d0b1610888e282fb0aec6c983a1058a00044d5817d1d8d26ae76d83a11db9268e7ef8e0f027a3dfa4ced0bb1b1d266e2cc851d0a8526562608fbe916f22dc846498f899243f22a6c98f0a9a153c841498fa06a152c81f46ad8d5a18c24c6d3b508dd25c64b893111b8608c48044971a05a28d47fc496b81aa036c732493d9fe639fc1339026922f0c8c4a248f9927a4cfa411c5ab104522de99b8e0490eb000c7eb485f98da48dc8ec414d80d60532412c4c310491f1e06791e88f2f4b8ca1a46f98c9e131c0c842e589820b92365c4c1131d1aae207821706b212a2349d3d5104a32142f881628cdf192c337457f88ae1a4a28bc08d01120a4a23bc2511b9911862c88f9c88bb14542d08c0c8503163c140444d8b364a021cec4b90cc50bbe334866707390b962598976857f115c22e8ade8483193c314857f0c0108fe323899a842f103c90987ea830b191c3314063830a018c2308902830b119403140fb8b1e070a031c17300c623f407d8063001e2a5c31b87c90e76278c9fb8a3e81f7018c07d800f0c6e1efc3018d9d12d903ee2c7862d00c603ec00782ef089a085c28b89ae81f7018c00780fb154218dc3df82bf153503ee31682ef00c606142cd831901f625bc54f8477155106160318a968127094403d81a680c7024c031800f047e061400786170c621efc12087c90e76180c6ce93f712cd09064ab931311d5061611f89e714862aec2c8890100d625c430b86310f8e1b2c3238129029a053c0c28f9c847f08fc30b86310f7e18b4177860304820b946ce88d485cb18b417242418b32182c30b86310f7a1c643df86030992351442f423f8c5a0bbc11f8969186108fe31682ef0c5a12144ce89008127018c30b862d05de003c31887bf0f8a1ef439286f90f321c64049844d047e0902172c483133908fe0fa860b0b322a4c30b862d001e0b94355802105d621d4694823f15690b969df862d05de279c4808aab148609249eb8abb00d6377a120c62d00c6003c17780930c161664549844d26de185c31887bd0e321f143cc86f90f7e1c94172879710ea0af4694896b155a2ad4035824090eb21d447c83d514bd21d628a8211077e155c1c78a5c8f2f024c031860b0b322a4c316800f05de113430b86310f7e1c94355c9cf1a522792172c00f0c2e18c43de871913ce24045558ac505b20b92226c60b1a460c12049c00f0c2e18c43df872500c61664305844d1ffa25ac3168485012512c608c811716a111363168063042e003c31682ef122d085e18c8141899a00f207dc4c9076e085c4d540638c2e003c30186310f7e05044d18141001e185c31887bf0e4a191c0318ae1089a29345658d2924462acc25684b1062603ec576444d95c2003c30b86310f7a1d9438c859b063221d4485898d081204a422684d1012a32645768565286a2c1c57b8d530bc60ca449c40638282018c00786170c621f2439d87bd0e3227c44c6879727ee293210bd15b0b4d05060078063042e0504007858d0c8e122c7ce41418c2e18c43df878b20860da499f858d0c8e183435584c9116e4e9c1b58f9d096a050419fc8eb03ee23ba0a0c6170c621f2439d81c5067e185c31887c70d9604a40a0814f021608dc63d89ec916f185c31887bf0f7a1c64301885f9b3a22da355c62d05de25a47eb4217801e185c31887bd0e321efc392885f042e26c431682ef090626b210bc617001e1634323862d0902024c48482171209024e31682ef01261aac8d581331985217e00786170c621efc3c5904306d21ef438c87250c5a0bbc42f8995136303644b583d514823b544f24995899a0c642cd89aa90bf003c03186170c621efc3c5933f0f921cec3de87190e4a217c06c8d4112d60f540e68a41242a279242fc58d0c8e3e74266862d05de0c644c4885f0972242242fc12918ea172a031cac3001e185c31887bf00c61d6c42f897112022f9c55e485f801e185c31887bf0f16217c306899509924e9c30b86310f7a1c6448083d5155526560318995001e16344d7c6471f39018e00786170c621efc3c5806310bd26b662d8d1b0609217e561933f13ce07dc52140638c2e18b4177885f1586132c2cd8319001e18c43df875b0f16410c1b489ab00c62af24d5c3b70bee169c03d843a90bf2b0c00786170c8e163442f8662934b09242d09054934736744bd49a1874238124cfcf251c42050c7f6499d8d564c3404946ab812604cc3554969935a25a24cdc5911ae1263648583d5156525be32685ca92930e3c83048b791aa0f544b7476d8ca21db23bdc321116d0e161c2877a8897186c225411581aa04520a5c5cf0295141622e850486b70d6c5c342eb85d60ec2478c02b11e1232632d88c88d1f020c5e246538c8e34ba234c4690d1d12de02c9178842f12dc10b4387862a25220a5c6530295093e15c8386828f051c12748c589662312499c4bd1265243e25e890e931304cc224496b91de34a447f4969a08e25e24acd22d02e5) (ReplayFast.packedGroup 6 0x90630686ad03ea309c2e1897d04820b922bfc57f12e91a5e30885930d5a07d4007895887d70fac34b471f89b2115a211c37508451abe04b929c8d5b057c03146ab8c962702337c4bd0982236a321c40308021dea317c43704e63e7c21a4623898a1aaa10bc4c5042d173e3268b928a0b36cc51644e98c8e190a17bc08b05ed11963248cba80cb02e403242b18b3a0ac2215c71f023d0e7625a862e85fb186c31140d182f2034207ec4c501fa463a0c5c1a701f2386a0afc2fd001e10ac0af859b24d2212c1928a752109057e282814105fa003c215815f0b620e74232809f069e2b2c53f818a873b0bf40af8141001e10ac282809f0b72096c56585b10b6e0374357846523ca0e72232c09f100a16dc18b862d0b0e17420afc5050282003c215809f02be0d3c5658a7f05850e761ce8d41150a2f045ec8b4b1ffd057e17e8141001e10ac28284c7064a027c40283170c5a057c27485d08317003c232818a82bf003c337815102bd062e47485ce82bf3d640b98acb0316057a337c9b50cfd141617e800f0a0a10aa2e8c2ed1055141693685048857227c21545cf9a0e27ca232c89d0b9e185c2e8442b885619bc4f289e30c2e23ac23286ac8857185421581730c0618cc3ec87bf1b3a259a44ec6630b86192c0fb8a408cdf0c8417e442b88560bf41908141137e29345508ab30b2e19ba22bc40d118910ae17e8321100a10ac19192b9064a1d62215c14105fa0c84526938312f605cc5508ab304920b6422b88a308562bb222bc14105fa0c845598aa105b205cc58085150d5e0374570860308ae28da215c4c9081e1b2c21583928e23255438842fd913e0bf243ac2ed198920be18389fe8b87052c4e3866285fb003c17e81410c06170c41789948b87050417e85c310ea29547cc893890eb050417e85c30c2224e40a082fd0b86164c3088645073a292a2e1cb070c2219142e18597073a2bda2e1ca8509722b2c0e142fd85fa050444e89f90c5a0bb42e18874913b27e467d87bf0f1622744f58d6102e5227650f84bd152d0bf617e862d113a2bec1769014913b0bf40a08b068bbb005c8d742fd8bba18b44cd889d0c22050449c82fc935f36f41d0901085fb132430682fc913b18b444e899b85da170e66288170b4e170c5c9489d828229342c9889c8bbb050467d87bf0f1618444cd89af0b2607dc94a90d50bba0dd467d87bd0e322a6c89e8904935f165c0e184bd15c1266e526859313a6070a4cac9f90c8a33ec3df8f7513dd24e63ec817291eb025c4c14875905e33ec3df864510ea273c4ca8956913b070c260896685fb0bf4a198875a706070a382cde70e091eb618b89f48df30c6437c46ff8eb224e237ac1391e790fae02583ea8ce713140b686aa8cbf047c32391df18bd18de57885a98c6a198a258c5fb096216a22b3c7ad231e40841ac83f68917132c18b856687271b2c63d4387899623d444e415f952a28fc54f864b02bd062e30b86330cc61efc39284b91496296c55841418316018c18b862d02824dbc0318b690916067c1c3908507e60e4a245c00f26de062c0318317091615d4a0381730c8e197a245c5990c162eec2fa93c285df191c60c418b85de062c37f42ef8316122c0b9858f05dd0e1e190838685df003c177454183862b6a282c40308022a8a1a4c4030ef50bbe4d781728323039c14a418b8322018c316818b1152067c1678251055a0bb46f6418b83160644031800f13de015c28289ec8323062c177940726de003c3398613270a0642177c6030316501c00786370f7e4e1467387508323339c331418b8992018c0c583150b3a06442fa853e83170bbc40b936f05de062c3168b6305da30a20c5c2ef0992018c007860b0b32062c4e78957012e1bd46538e9c85df4dbc031800f0c5a0bb4177929b10ea3a72177c4c900c618b417683490b4e4ccc4cd82ef0a8208944eb829f1bda27a44e789f312ae025c1c78e948693456c03d82ef06911b2e06983f68ce72b542398af8891f19a414a4429885230ba1f5c9dd190e02ec12f42fd99f61ef4308864505fa2b2c33142fd891e1b2c33982fd07d52a5e30886450cc620be2c9882e9523130c25249d988be4eb2417c59713b1001e046801b0112001c3a1882e951703341e44a6f878224fa4b1c963012e277a536c38b1ba208ac6f8426d84da2ebc9fb4a5f97be4cfa52dc2d9186d1c6e3a8871b077d197e32f8f9c8a6b0f0429a465f8cbe198a2e8c5d10c261abc4e081f714b50abe2cd80bb05920abc0b04241881e04fc12049bb898212cc4dd4a478bfa291a52ec1f71381290e7de8f53027a371251ac4531659113e2278a2f08a6288a518c0eb080928861c78ba485970adc1654a1d8a5a0f24a1080cd024a1292215c42b189a069244bc89719d928663028c10942719dc4ad4a118002353409c8e4490ff0aec1d38d92893f127c76b8da702723cda140c6031a3e18c443f84bd0f7e1f041404a0d90863b9a165d2e5059612924e3c5d11381155628885548cbf184c30b865e938b09244a749998b26195a48ec9c7123a07344e2491d923a271c4cc4259819609643484a0b97420f045c240ab838202ac8dc499d897a4d6a348c1b922050e461c881390d21250e2418bfd0b55101e4a188e682b7056c4ce8d74854b0a9420349fd880601e2215c3c7261210ac6a549fb819e4c522a9c5110aa6)) (q (ReplayFast.packedGroup 6 0x1b0c47681d109f2101208acfa107da012c47691c9080a40ec28581151cfe010c61c918080bf012c77a817b01e21b0c81c8147189637341239032801b23b45ad800d055240a2006c04b1dea03c40d586d302b212244768b5b056e40fc006910b206900360d5808300be0fa4006424786b20124141414780963bd406d86b7028e40ec8198c69078e40d424483a508cd06ce24483c683033d5c2218123947640d206bc4f91f8202041f3805f00963bd436188ed035e035c0c18c57052e2d6c0db84451ead04560258ef5007602041f3805f09f21b0c07881b303023f0406b88371902315c3718261052e46a40ac86b109120bcc12383cd04ae409a025c947206a0fbc87d8947206a1a7c08a804b141a0d848e0812293830ea481e4039807206a24a3c115143e40e234fc1152072483450f9034822b04544a3869f2065251e4a38e7f137e28ec08a494791da012c6434115941a142481d9035088a04cc7ab404b99c6338450681151cfe23b40258c88851f456c6e64115928e3e840ca8fc1138e37341479033141a132c6718115207210c44e04115811605e436188ed241a40d41d2897f0d3a1a8435486e70d6e40ec1f8819702ee409c08a9028928f3f044e38dcd051e40cc50684f90d8620dc37291c512fe1b144a39038938f0a3c8ad903293834ccc1be428f851e035c7e0428f941a0a3c7ab807b02f213e43618dcd1f82154437287a5a38a45c481e428f851e40e4506817909f21b0c47680f7247240ec3d28dcd1f8206bc0e886e5238a271c4bf428f91da27047ab828f145a3e8450684f90d860eac4bf86a10dce20dc7e0428f93823d5c0bc88ed1f820f4481b87a51b9a0a3c81d84a189420f2a516c7a51b99270622189c1206928365168a0d0dee40e2516ca0d08fd287e21f8443207648ec7ab4a0d91da283450f8289080a41a41f9903b12b628b403d9299224a47642424a2da07640d421f903894430f4473f4a1f91da0fb42024a0d91da0a24218840507e640f4320855f0a9a003c58546c38d863f024ffd20d20691b0e36189bd9b9a23b403e46c380d21b0c0de80691379271e07b8be5206601a44e0929891db03a46e688ed13fe48344e349ff9b9a40d44e9c3a72079271e81989c5875a40f24a3c3af207923b607580e9128e23b40748dcd1f8202e44de49c1947626fe1e89036937b1b0c0a186b31de90f3e5f09410854b0f3c15249b58c4e120a378c6f10e1126be328929f0e41058618a816091d30c8484283f325d91f3616c8d290e4e1c7489e451f89960c5c45487cd0a3d121e41f87cd090e23a41024487890e08024cdc973082f105c5664145828a25c24cac4d7265226f20f6c3f103d904262fd85fd021125ee094838d1f0e04cc9868fe71e36050c70b48c588b2114c48446eb92d21baa1c8c40d118909a61c8826914191c3e00b8caa89e7021464a42218e2e022427941cf891213b2013c02713ed01de3e681fe804f073c529400b803200ac013802d0ca21934327800b12f60884416805d0e1e281403b832d22da1f1c9aa8e1b010e26e419b8fdb0e8e457c13091dd056e1c5c6598a27237a478c1f191be844319641108cb5235925ee326865122d6439a4bac1c10fa1095612a809e88cb103426c846492c3457c4a4c5190c4e4edc60e80cf056a43ec93548f5801e070a0fec60515a507ee0fe81fb005d04b6077812c85bf000447a8a5483cb079416f4231929208c470b82331ba108c611e8231209525268368df1046a40aa496c45b145d01160d381a301f2011212dc09f04b5246e34b806290fb21f44f44915979e2cc41088a2a8cc7003c308866291e70e5c2d545eb91e60e7c1d68dac861b05a44fa85eb061913a625984e885eb0bd487d4889a036289a381c0bb01720caa184c30924010e2ea1490f0828b22240a2838b045629b42218d7c871737042218d7a828b0e2c11b8231262d04ee6d8870311f604ec0a28d7891f71c0c5348d6291bb237427b48899112110c7a38c6b1b0109b615e826c91e73f641d38daa8dc3170437048d98ad2258246bd10120d10b1616288d68323166c0c848cf97f210e20c8c251032201f2255c8ed11e624b448a9427123505be69a816f199212aa453c8ed13561d3c46c425984b205c49ca488994da401a3a7c49f02b61d3c444823d046604dc6be4851935e403a406c1ad03563dcc8d58fa88147030c01380a30036023446688a712922144467417f857a05fa1f5c59d101a0faa462c4d31189239e80b893509ed029647d811f14a202945ea88e692cf145446249598b422bfa42ad12f10a924e6207864f0c1a4e049d94919853e0e5429e48e9a42e510246dc8db11f51886302862091b7271448c487d83ee2912421c9ed03ee2922134c001108609a477d47f98c8a4d7226ec0d310f90dce1b984dc88471fe421147dd8ad21f722f0c4550bc11f7620484551bf51d7e32292b689bb0e3c30f931909ba1d7c26887990fba19fa2f0c4090c3e1782451ca2117d9227e84e89128fbb167c3ee489d83763322065c0cb019a16f20b2c165220521d62f6919c905700b48e3481ba4da06c40a983211035121e14384868d2f18b434b82cf10ea052a34bc5250b8708040af457f8b2a2972120d1d314661e220a5c00f029613042c986ad03ea170a0a5c00f0d2e260c4b686170b2615fc35681f5029609043ecd3850cc5) (q (ReplayFast.packedGroup 6 0xf4483c40339d3a00cc7eb8bd70286320201dc03b0f56018a01dc40100c6100c3bd8141004208bc01d861500c6082400786cf0282008c033815b013203ec286899f095a11e41718635038503ee01093b1001e114414040998b32182c26480990a1a4aec29e81e50851019e01d802101f618ac03340fb801e20040e982e301f62cba0e9c00f280e227a033c1410412003c36780230b32132404c850d0a7a217439a403b80c6050401090e50b32003c011860b09f214647be822d06d20a3c2648a630a1a4aec7cc84510d8a18c43e2874900ce0ee41418cf705da04bc0ba8fd71d3a074c4b5803b1eed0a0e007828305bd019e00780670c6a1502147c5990a3208b47be915d02810a06a038280845f0144657422da79e14fa104c9fd0c7d032e1178d50818339ec742822d1ab902fe2c888f48047008c05f8599038230cc27287870ec21712011c023107a0a642cc80230196139c06040cb91ce30cc06585c480470a3c01184d104122bcc1758b0b081a259c0b9420989e20a6447380bf0b32082214cc299017e16640bb85c48533190c05f83d8851f018c0bd84e50691082638b85c4817f02fc268829c817f030c05f84f7018333cc95e4023853202fc06184f70e8a0a640608025018602fc27b82eb0446008c19082e900c6223c00488cd0422211a011c299051e008c4028bc880470a6406180bf09ee0a3c3268023004a16643058305056e0edc1f58208856f09fc0a08884853b006c44286150c661efc3b7817303ae21b214cc177051f167c465428385ca501c0e1426d849209b2132c4471e560e9422090aa84af0f0477b42478a36150a122c4c10b2e1ec211ec54d15d108de585838f142d06fe0f18992836f044c4f141b396062c1a0d7c33f121506ae03182e9004e37b44288a16835306647854185812e26b40c786dd0e1506062098e5082f70fc48fc415d9d82153c7584159834609146744147838216b2091d3bb06f901161288044822b03bc69d410f8422002207fc5190a7a318c3c940ed920a03b4078c90b11d6240c2bb840908aa24cc0b940ed8ff60ec206bc6250ef2242c4828881199e152448340a98c4a11541b940998bf614e421d4075a5524cf43c9805518c101be3138baa80c317bc5d5405f801e061202dc96126dd016600782c280970adc66740439e9236f409e8fb280830ff46f3944480731d0c35e80390082389411b9024808308f411c8dc6807341c46fc823b20190036185935480133f0402080392066003481b800907c606bc04386c3009639fc02d80431b9a01643d291d080b7036c23b404b807240cc00689be808700e40304041937a00e481989c5007201a402d80a900963bd4819804100121b0c476806f0d421b9c021903507de2ff41b0840501ae304c20b40438d8602a4006903707c60e2466f84451eae010c81485c10a9a40f202dcdcd206600240258ef50d8640e427d841d0756248c5d1891e808723b414c829d204e40fc04686ba807300e48ad8dcd207a0e9c4ff40398072010c7d0808b00be06dc147800d206e00241f181af00963bd436188ed00b200d406d806f0d361a8439f873d00b61b9c14b81d114b20fcc1f7903f206a0d4493c84d30b4a0f1202fc0091eae11144ff40438012003481b804b1dea1234233828e8073012c77a81790306253473f4009801a40dc81d800907c240d401c8c69206500e681d8043001a40dc00483e1206a0f9481f803900963bd402f8dcd07be23b41e883bd1cfe119c0448fa103761ad2030d033001a40dc1288a20807340e463489c12065002602190392076003481b88ed03820fc43e89027001240cc02f8dcd00b20eac06d8039238a0f4473f80890e2e40fc27981ab035a3e847ab80ff2471017e00490332076003481b805f207e1d04510405f801240cc81d81c111da0fc43e88043001a40dc02f81770112288202fd027001a40dc2c0859f00963bd481c9033083a40f41d48377087a2dda004c28f008640e400483a513fd002606d804b1dea00d481d81c111da0fc43e88043207206a434e86a9001239fc0c18099127a018481e40098d3a213434d86fb00963bd401a81c111da0fc43e89027001a40dc36180892316253438b826102f240fc03a8009021d010e81d88ed236900367e0800d1476010a006c0ed001a0064a10400da61240cc02f8e7f11da46040bc8fc100963bd481c81151f4203c43618c4b0d7e00340df8180822b1284076c0ed2075017e076903b00be12847d0405f9f8203b481d804b1dea060c81c80f1035606040df800d0d7e140c02f90330dc60f1c8d48c5081db40e421f812280c30a3c361897f0f861a6c39f80612052170481f9117206e03b481a835707de4fd41ca40ed86a20572030c26100aa09949189026807700ec469806081af05647e04043a06a0fb44768ce119c604540768dcd2392101481d80d71cfe010c8f083050fe903b608a903507da012c77a88ed01b6051c34d86a10e7e1b9c0768179030639fc24d918081db23b40769033207a0d3481f82b703722d6a0acc6c309f214240e881af207503b61f686c311da0d640768405207613e4601414781b6012c77a8035206a1b0c4e9806e822b40d40258ef50d863e84078817b035604546e6803501b6051c37286e3238a46a4037815903664a620a3d035022a373406d804b1dea3e840d5817b07da) (ReplayFast.packedGroup 6 0x142403c88f30c6d00d62cc853d0bf6182c18a93a704fe0b2c2e240338062003c0a0862d0c160004261864f09f2047c01a82610f560a1c8ad82f11e1e3f5c702848303f220340194035828201548ae8031828200049c0840f0062304c06986cb023605b410b40318002182c2cc85df0c460c0400080310a12159a018c4710001008e2d0845d0fca4b1a000c023007600049e18031071200f401a84c9039500f6313916925cd00d62cc803d28061dfc01a83c7006e018401883690412008c01f806703b20e9c50a8b9b170208d412b40678a9e0e3c0ae8ed31aca04f40334035807a00dc0188209004622240188071071e00ec01e8599000208b401a9403278601b41514071807600f42cc8001045a500c9e1899b00db132c8cf81fe80cf02644938921123e24a428a854b0966163c22b8583087e3f32030c031007a0f1c1b4803b0412008c01a803f18aa00dc0ad8061013201c48584061871e252c49d80b7078201c201bd113025d00c601e83c7007608240118031006a0e3401f90a31fce385c78d8c550286444c04c8037214e04bc1324037807a0f1c018803b0b32000411682090d9e00d41c690a31fce00fc78d8e170286026462a837f210234dc1b4860b0c72330416b8f6315260a8c8ef88010a2a0f042f0892e806b16645a3847b00e900c6000803b278600f4018862722d21ee2018c01b007600049e18599007a0824011838d007e315401b9113280600d42868403257a18ec2008669099633c42f9899b006221fc0ba825925da09d42e24031a3be0a8c28a8030806b16641c682091406182c3458599000208b4305803b04120e34501803f18aa00dc01e9113006a18e41bf8f63061e2eaa01ac20914061664000822d0076182c27c86411f9e37f409780db028600d47b7868b19163a540c181150aa100fe01e80230d8a3a2a01bc209007616641c68a03000208b401e83c70046182c62a8f151ada3c6476e8f072252444c1bf812f1d7204f42208f170c721a2c3008f6319162a4c18182bb0e5d000601e803b2242444c09780008063266c15191df0d0a15c42d080668003018401e803b2242182c2fa85fd0bde330402791130a36382c28c829f0a72147431682090046166427c803f0062000401b81d90b3214941d386ef047608d43bf8ee4806f13e46b68edd1d723bbc09e823b006e0262018c4f90b32008c104803b0a3a146401e8539053e17bc28d91211c16182c2fa85fd198200c40278061007e444c316852500da028c06a8dad026e361a06ac1430de9028e27c85250b32008c104803b0c5a147428c803d0a72448414f851b1c16444c30585f50bfa17bc6608031009e018401f806d0146050c09c83a714223cd411d86ee8147018427c85250b32008c104803b0c5a147428c803d0a72448414f851b1c16444c30585f50bfa17bc6608031009e00fc03680a30a9e152c06a81370efe369206acd91229a35f2051c03b0bde00f4890860b0bea17f466091130a3216641518a931c362fba036c09900da028c1c7894b078224ea051cd571b5a361c6e08183035a320413082671326378a036c0a300da0e9c06a80ef1cee060c16382350efe3fd2077c23b006f00dc0bc887f037205c206ace4f1e9a060c11d8ae3238a3e143728c02813324841e0892880db028c04c80ef00da3cd406a8f3c81df3eec7f280d5847621a2036c08707c611140da8fb7047612dc03682970d361a8c8d9879b025a15ec10a82231f85026673780991cd1028e44680db01aa39bc04cc4451c8900fe0ad844701ea00fc06d80d51ce100fe01f8fef1d563e448118183035a40043bf9052807f2c2404c844501de3a8c7f3901d0306074437286bf007d02667298f411ea6060c800877f1ebd018601d85ef007a448430585f50bfa330402780312226146c7058519053e14e428e83c70c5a082401185990a4a13e409780612162428c038c4451f15018666b8099014601c40bc8061074e3f8478a81831d41028e11a823b0efe3fda038c0a3074e01c4352857c81473f841638f808133387470884451b11019e4b2871f12b9018608f899b00021bbc6b7403d8b32182c01d853d0bde18f431d85f50a1619ac2cc803b00c214f201dc03b0412008c2cc860b2746019c00d80a309962a4c01e83170632143415282f10132416c46d8dff1fa2047409e86c51ee2151429e80f700a22d4204cc03d0632166404c8a0b023a1b1429e851b0962250a08eca67235630e40ce8bef25dd028e01d93ef014503ee1d38f10814716649d1803b014629440fc81c2814708242cc93a3014636bc6ff8a0500ce100c01d860b0992298c1068bfd230238446ac80fb073e382400182f081f724ac4d381c5012e2d744c78a708147019c2cc93a30076008c05180fb1fd204745318bfd1fc20e9c5c284d91749047608f8a511dbd03ee011803b00ce16649d180a301f6050c0a48ad9075a0e9c0e184c914c614345fe9095023a3c520e1c11f09063c7207dc9bb1256253c49f8953075a0e9c1d7858f16da1d4c3b4844a8147019c2cc93a300760bac1768fd1014624ac1d683a720ea0e5483d40a3828604f4784842b1ee1019e17682090d9e16649d1803b0046182c7028fd7211202644d889b702864234787850b0d8a019c07b85451efa14f454987df243e028c258409994de253a033c11f043e132474e850d0d8a))))) (q (q (q (ReplayFast.packedGroup 6 0x16cc54f859b23de03fc0948af70aee363a05bc1730b1e036c57e8647016e2be443880ed15ee0ec401080d715fd03b606d891b15f9036e05b8af9168e114456881730c8e163c06d938501da2b7c204942e81db2b0406d8173016e2be402d859b10e2093457f860912d2186c07684c50dd24e9c1c985d90c46167c2f385c481db2bac5a484ed081a32dc86d40db80b6166c05b8af910e209340b98319232e2bac06d8adf11ee2d242768bf3041d036e0b98aeb14fe163c05b8af9168e1144568864706de340205bcad1071e2a7c02d859b0a8e0e3405b89ee81ab436c0b9405f8b1e49ca02dc0d515f227bc02f8afd153e016c568803315ee3504100806b0aee04a46e2930d1ea503562a38173149627bc568857101aa16640768ab10492036c5318397071e41840f8825c81b705cc28a8a4b0b2215d456f860701b6256432940ed8b3203b44f740d593de2b442b8817315ee350406a934901de2ac206dc9ef0b32036c076c09f15a215c45688a4b12f2025c2a38919071e055475140db80be2bf44388b450b3e27bc0b985151496164455882490b0a1e8c3c68ad10c3e15c48a540d5949627bc5b387890e320efc54f405f949605cc2c88647001e017c0768af90c261f6202fca4b0b2e03b457c80d500be12b406d864d01da2be43098a4b001e18cc3e4873b0bf22b049fb89ee80bf03b457c861300be05ca06dc0db15fe03b457c860300c61a5c57b860b0b321eb40b984e915d5035606a8af681db03b448d8af681db21c41d880ec81df027c9c240ed8c5a008406dca4b02e6164457f864501af4e1433140d59a82309a063c60b263d02de5dc87ca815b1664054cf7d0f260d5c4a4933c814b0c54167820a809713f402540a39b320e7c6cd404b9d861384051804b0c4a307c201894503722092025c04b02a61384241895b222e31ea051c4e109860fb41f985e88097028c02584e1098617c425180d326cd028e03d84e10986012c2f886250cf6128c982821907ea0fb40ca8875222e0f24000849106560aa4159859b040606aa025cccf07e6012c05181b905ed028e66783f310490266528814b10c901c67f38fdf074236d2018c03115e5019e9e3943480c3144c50c403f9ec6344a01dcbd30362139c67a8386806700f4030890b12362444019803b121223f425c89010b2618140b9803f0c8e144c3e789030c421bac39183710e6625bc3b68a1911de2a1c47f406180c2019c3fd803d0762243448886130002242425c82ef02e5019e03089110ff600f41d8890d0ade23aa030c7fb007a0ec4486890300c215c44754061807a000401f85990ff62d142cf81730762243428a89090722241c59c895b09a2240c1c792bd08a212e424c403d9206244c03089090002242c01e890d0c3214441c185690f121e541c7855711fa08444754061922612e49ee82fc807f4b844898575120a24244628409007e242c1ba943b083d00fe2cc91450eb64c641b492a9121a05cc2d08994807b242c2c9891b122218145a3845101e2241423d890909721d7a01dc0330076243460d85b101ad00ee481864d07061e3c3e2803f0c1200f44778305007605ca01fcbb1122100f61c187890f3a00f448381730c4a1fec93a88ff064e0ca437f403d8c4a3394304815309c200f4412845102ce0a840b14033920614944758577006500ee2c6803b0ff6166c1268903121a0dc41c187910eae00f45b68906807b00ec66a80a9120900ee46a866f096a33544834033864219344858593007600f40fa81af062a00cc482890306e237942cd88a9095a031c048890d07ba4a941c140338ff600cc205890c807b242c01e803f120900f6485859312060dc429b87890f2a00ec475803d11fa1064486859b018d00fe20d803301da243201ec903035e00ec01e835f121100f6485837111fe192c2c984b921e900ee48585931222057c0fa81730a26185486a40338a22164c25e81570f1e00cc19088fe8067192c686403183ae05ca015c2ad22d20a32000d3a50002130c2cc8035094613840008599006a4e9426180330c1600c4015801914c627543ff93a722bd00c600084c30b3200d49d284a309be43ec3f991ab09c62ed4019864f0c16100c284806700e200c49d38787034a14b42b385c50562444c09d82870b56229a018c001274a130c2cc8035094614242018071176a138c26f80670eb243ec3f991ab02a200cc0188155007e00ec2d5837f1c16015409d9199014900ee2cc80350946134430586350076042c09d8061095500ee5788599006a182c01d83690a8a14f40fa85ef0c76285c4d38a71012e061415c80ac807700f430d803a80e301e431f403b807601b608f813a80cf16641e781d50b8900ee25184d100c213d401d4061976a4aec344852d114d00ee01e8af100760ae42e2859f0ce2279c3f186070b9a1c7458b8a0f18762dd201fc0330002130c2cc8035274a128c28487f30ace336421b403d807a29ca01dc03b14e629849818a56807700ec01e93031012261201ec809135100ee40489908067182c2cc80330002177c18b86f9080200849ea8035190a14248334035881e44a2019c599000223c430585df062e1be454984c309c2100434940318c16166400085df00620c5c031403182820004261860b0b32177c019853d027e00d428d85fb1efa00c40b98647001e4d9c25186150806) (ReplayFast.packedGroup 6 0x21c64f87770e5a135404282fb112610943fe412d8106021c04288b315622b7c95f82fa824f020c0428723024e0bec44a41278e4644d40418087010a327c24a90d71131045e0cd8116821b132c0868117822e467a08cc3cb26ce105454841178696485c006924c821b021c0408085021a0d2c615924a821b019c086885b10c22124040800110e62d1c43b85110ad2077c418410d88a211ec093831310ce215c204864b00022674439406780ce220c001847b021a0c5c2658045022e0464093c86f1a91045e0438085022e1944327834b10822814974812c822f132c8cf410d80ce220c08b800308a2049c0a2886f00662054424930b021a130c63c886a828b36cc1a5412780ce220c001847b10cd045e001847b10ce0984001847b0c12045c43788150f520c5c2658045023302141a58c2b1081045e08986d90eba49f40194113897e020c040811680cf044c08c886b0066021c03388528233220c08c80328243131c262881c8233182408c841b0aea21bc3d680d7102a020c04081c7021a062436c875d1919046608c830f10ce21bc374411d82a600ca08cc11901ae215c0418081102a214c01993850f6a071c39586dd0319046618b860910de27d208bc1e5031d044e06b88c2821f131c327919e81fb0c9448b40db823a34f41c140cb9a122052060d23505290286423810f111d023e33282050a2d01ee533803280d3294476c4053923a101a01dc5110ad615fa01bc1af10ca1a040fb815280072d1c8fb803b0006166431d91990bde08b4991940302ae07fa001c03b000601a401b883f243e083201bc00300d20e34647822700761bdc01b80db028a0b4c029807b006501a669a813480772d1c047803b01424b5c5f48119062e32f434686d103e6000c12a808f0076028496b8be902320c5c65e868d0da207cc2fb8b93082217c42668989006e01a48c1827904fa05143ea820880a7044c6a081af08be014a050d15b006e023c31d8627041600ec26683170c7617b43048c9a811f00ec2668317011e2fe421a853b10ea18ea047c03b040218ec2f685ca807700ec9eb803b011e18ec2f680a1018220fc06540c1811e4ee401d863b0bda028421b8665018233dc065c12f0419030631d86270006084c07640a18e1e1eec21987af0a764c2a047c03b0c76233c2f885ef22321eea01dc033011e4af401d80fd018210e408180a0818304cc01d80fd257a028600180b71692117c7c6812912da071c7f5408fa57a000c01d80fd006e456c04780a1006602dc5a4845f197102865a38b62811f023c31d86270da1023e8ad803712e2000c9ee80d680db35040d781c706d500ee001803b098a01b203dc1271ea100ee5fc803b086a188c001806da1da18ea01dcbf504e64c1c21b4003800601b4264800117f218ba001c06d0992182418b81b1000605643d68d5302f5000e036808f0232000c40d83210075000e00083170c12190403684c9036206ec04781170e420d1c0c98119080201ec01b8c33028e4084159852f0005023e18b806d09922e8c1da81a106aa17dc3ef81ca80db00cc03684cb0c82023c18b8093006e18240db8c7f25b21ea41a38bfd02b203e490f81210bba0512036d1ef006647dc03640039066000c06080a11a9e08d473940a18476032a047cd670a1901a61289173018a068a029c12900d2362a01bc033029200dc019808f0266034c02983cd13c6075c7c4408fa3de023c050803313c604a475e8f3f0276071c0c182510302035a029c03701a6023c2628053081e40843398a1c814300dc4ab408f806600dc0a9811f0406278c4ab81291d7a04bc09a808f002a0282101c03308b227aa0dbc317099626241a98251027500de01980370293118c4f44037862e052401b84cd040617e201bcb470066278c4f989eb025227a41b7838d071e425c01b8f8282932d1c019814913d1049e0948127036e3f147dc87db026e080475e8ef1025206da106c13b006501ee8ad807b0879082e368874284130a54388828a8407196c0498a0883e30c546f241e5821a00ca06dcb47059e22a406d825112e1076626e90fa83af3a1c0b941d5a7b2246c000824a83a712e405b41d1a726003c0e884d703a642742c884ae83a7136453e41d1a762003c54184611705072e26488071746143420883810376013c2dd41a7834e09440ad41c382b600ca0dac1291b0906b679d8dab02723b6a0d5c59b034b0b242dc85c4833f116c3af41918ca2467c04a84c7189106160b9800f267d05d61fc83c882cf23c418d41638b2209b20aec0ad02af084c2cc800101d9054e4f5810d12ad02be057803281e303c49f5414993e227cc2b4838f12f6278a038c5eb00e104fe05689f308fe16643538149027e02b448c8bb913d211441c78a0317262d9426b8d35132a33242cf9048829327e409fc599015a24644f491ef08fe173c4f9838f12ae278c01981c702523cf2096c64f135d03fe25980fe81ef033407b411d88ea43ba080c101025d04560dc830880d301a442240ab8cd202aa07fc58f16d903de067886281eb114441140f19292457c2ce8a6300e903be5ee8b3481db323c69a80a5180e23a419a40b780b602dc3d580d79212016c05b831501ae4f5c0c840db902608a40cf40d795a227bc0358ad100b627bc06b8af90ae2166c5f58a9e81af2b4402d80b713de00cc03591f7210a)) (q (ReplayFast.packedGroup 6 0x34d409888d7072a121417693e521163dcc222907c815f01040a385990b9e0de430586c7015e131410b87ef25764d9c1cc816b0d12159c4ad8ca90b8905ee42c81538066042613489ce815f0c84305859900820dec0a386c706460c940a980af0b9e360c0a493c316a247bc08440af81d20c94326843308621acc33580ae82a703dc52c41478b324ee401a835b22b604fe08182ed00f501062cc85cf0c160104262840f18f64aec296833d07ed041e02881488083051c2db91db0b320c842e781071b063df4326860b100a0c943bd80410d12055407485450a7a49242fd851d0f5e10e467b812f02a605fc0be813f02f6411482683d11d0905fe4f4874f006504fe7be800102fa05fc09f895e82ff1d3c2b888e282f700044c3813f0e9e0b1209fc001027d054e2cc81470a8a16dc190853d0bf614743d7843b0cd2054a083c5990b9e00040a383211efa17bc3078625246e4e4c0838ad9025a000424285aa828f0c840a3410783aa041a0a9c805064a17420a4c64d2765051e99185ef0cfe20140008323220207b20a2ca2b147208dc4508a2e825b4f5c8ad8542802300448df4127802245f2090c2a1013d045e1438cf4822b41e44d0908082270dc415540eda52603b4173410f880a41a490140fd88fe16aa076c66d00062bd431286090c9a0c841a08345100a043c2cd80fd049a1a2c07680e50181043e57a8003064a0c8456788430226043c67992b8821f164c1b8810e82271e2438c8033153a0f54557410f992e3f245e6410d88f6000a083c34f104d033605d80bd113502c64ed824f04ce401204ac4810351021e48a84d301dd02161088aa680d342442a7907e80a70bc408f805300d1020e322817e8103260404b8a5280ff2e145d08391171d019e010898280230044033833700c5019e03380110102000404180850c2e184403f408580ce00440078632810700444f488351072185c8ba40818022216c34b806715a6222c30b80810af220ea040c633002101fe033885b002201fc34b889111160ec455b887680cf216c3df80670106021c02b88730e0e020404288490b2a2ffc138408790e6219c3a680870102164c8c340838f7e1dbc3d080950106021445a88c7219e176c02f4095802202540fa878b030902560af801080cf019c05880cd002205040008599012a09ec05240958c16166495d8095020e1a3a04ac4970129041e2cc8011001e182c95d80870102127475340cd8f7e1dbc3058599257612b40418087182e21aa058c0110b3202c406681bf02810336008800f010e021483140b1867a1b02033c8570f7e1c94041808505f50046033885b0022212441881070106020404282bd019a02c41378655031a1b7439c9214819b041c44181c901ae03340fb800110e5033615e810701020214135810d01630e6c39b92148023004440a80cd0162019c0418087010221ac42d80b7039210341ce40cd81620044066886b096a2052066c8830162020c04380cd099211ec28684d1021e1ddc249886a821f0044033808301021b7c42d8815021a0632066c083010e033436a9135182e02c443540cd819a00440418081102a063408981c5100504360e28032816302c444388830022019c025881510b6035c68481c90dba4542065c605133102c60b980b10196020c04282fb10ad032e394872b0f3e1b748c6801100ce216c0658873000202da083c011102902c60668311110600440a280b1105213046f284c3098a23044578d090dae114c8a240b1862202c44418011028a379426180d68163004425c83110c8a220c0a28087010a163c05884d71bca4ddc090887708a645143ad906f0bae0da47be88208163021c0428d090db61b7c3cf80b0819b019c42d40119106019c0868011013e216c0088083010a215c17d87250e660ce419d80cd057a213c0e687f6819b20e48a487f0816316242e486568023021c04080850022043c0938107022a3a2434780b1183e045c70d40b18162004408a868f0102021c0428e89024e481c0cb40b1821e049c00881150d1e021c04080851d12033c06680b0822f00a412f4115824e045406780cd07f20cc208ac127021e00443048081010a045c61a8951025a051c3128115187d051e3768950825b041c09391d90659045e0838127021e4a9c8ec906b024e043c94f41078382043c0938011194643b430480870102310c347832f2402041c014860109de020404380851d12033c1ff83fb0a42045c43b4127824e043c1e541278022020404380851d120c2c347411799b6088c7414011822e0d2c00884c7233d004600881170696020c0438085024e04b447b827d27ce3e92096c57510ce21ac04180870c9233f4302877526f9049e43981270022045c1098083010e02149f393551f49049e0088625013601fc0d583291289004608b834b0632166c2e59197024e04b40a480110b1e164c4634011828e00420a4c34b0b96166c04e8083010e02140c88fa504f61ffa0a3c5750106021c040814711662b7c67e83752321051e30280870102051c455837507b61d5463b41478106021c0408c9f0ee61d543cf83db231a0dd44574011810622fc45a88ad09aa0042096cc6f0aea020c04388bd1162181c67e91350f9e163c4684127910e0c642cd919718de045c1a585cb0aea04b4093877d028e22ac30387cf0b1e22e20a3c85b0106) (q (ReplayFast.packedGroup 6 0x3cc00184510cca1964304803503e22b4c100887d155a0484097805b05f104be56980f308f60df44cd811f02263bb202dc0f30cca19640f8858b01e6000c082803301e600d40fe800308a2016c4b981c70ff1045e079803505f104469dd8ad2820b03cc578847b172103ce56c80f312362b4a079c001103e03cc56c800f19ce2a6430b85a881e703cc0348ad281e7246c56c40dda016205c6e240cd80061824326859b062a1a2a063c46d101502c631280ad0c522c2c063809d009602c43b38b0502e61f7456c40c780020272058c625015a2b9a04ec09d015b0104031409d813a189457380b1015a01a458240ad8c4a27dc31480ad161502c631289f70c522c2c0028b05015b14442b58ccc813b18940cc40958bfe04146f392128113276c0588bd11d1d010602081070111023e007817300b22a9451f4089800a010619285c3012a010404e832101ee0c8c0448a590136022c332808f1095027604e81d5001e183c34b80410c621ef43b280b715422bb4a1a8032811f0c8c07b91a1059a2a8a045c317031603ca044c317011600940098089011e068a04ec0950b860c9493680410642033404e80f71545027604a85c3064a01041908eb5013a132c32685e3022e057a04ac5c3062a166c22682cf210a0fcc1908aa308061ab44a08c0a80eb1934382871280831a5c020832101ba012c05b84b90e9631ca020c041028201d418b84c70df2161c00788f1243e04c40d3803280eb0104025862d0902010403a811f009618b4912809480eb0104063804b00ea02b2063c04b057d02b632f800f0aea1a0423091de808313140638040806b166400080ad006a000c1a183450c7a50fc2f78875085a14f2057cc250b4d00d60568035126a000451840ad815a00d400285990b8a0fcc00080ae806b00d42f7863d020e0b9a01ac59d0a7e00d413f81070b8a0fcc00080ad256a02be64785bc806b16749b48085015e0444097864f045a000430580352336444c1bf8f630c4a05ba097c111015e00042678107010a414419641118b3a041c0888875175504469b4842d020e419a057c59d232e08b49b482130002456c65e80af14c603ac5358c45099a1b142768a270dfa112449b8701026e1c22057c001020e0b9ca1f4087820e018a034c107010a0cb40838087257204bc083808505d2018c043821300024dbc3f68b0b044a17ec2f7851b00120cb462087d50372273403440878382021c0008cc8810f167404281c1034a041c1954085820e014c53d89fb00021012029c3110426041c000859d00c604fc04285fd0bde146c28c8c93044a2294360811106521ecc3c380e5052a0a4429c91eb00a625bc95a898105d22eb4043800880a7000402980af05e2121469241118002044209fc0850b3a17bc18885fd192604fc3f785190a3617ec37c83290ab21e1c4e6816d03f60ac209fc8110b8902162ce81a5042646b49b480850b6211ba042c59d034a084c8d68107256a0212097c813010b0ba4031808482230704277408580122c2c04289f6820f05743d540ef85da496a03ad32105da015c2ce807502ad01660b98a4f0b2218b407781730c8e0162077c00100b615d425d897d005e0082075c96f005d02be949800502ae0b9a050d2b505d1014e22892bd05d2113c0298008800b00bc00092e10009014e58580ef042228d2002c02f00a600040cc847d000a003c56c400580a627a400280eb015e00bc0834053814200bc2cc800112324b840cc847d05da423483e800f00a608da083d42d0fd1014e0078571161501364528a5914ea4582002c0a10b3215148af853d0bde1f54075802f000203f42cc853d0bde014c000812f114a182c2a285fb020e49bc67b8b51009a044404f800506c904be2cc854524de14f467b8b51009a182c2fd85ef020e0c84097831715c904be2cc8545000249bc29e85ef19ee2d44026860b0bf6041c452811181d602bc0884053814216642a2915f0a7a17bc3ea926f19ee2d44026860b0bf6041c45280eb015e00bc00080530f5a03f4088ca3113d226ac4b940538b3214f42f788a527aa028402940eb8b32456c29e85ef0c9a182c2a2853d0bf60442057c59917c21dfc050c4210761014e95a85991772018c000802f05d22c2c05080af0e06027c02940af80c600bc2cc8001241e171460a8a750372129c263805280ff0de4123403985e204bc03d402f82ce01042cc800114c64d9c01784c5081e1ba42548485081e13148108273086e02bc0ca811a805f03ac2cc8001226e03a42e285b10b3e059c017864d0c1604fc9e181410bf62c2c03f8039125a2c2c01c861f028904fe2cc80eb000244dc074802f02ce1934305885d02d60dec29c835d027e05220b5c59901d6217467b8041005e000446b9137017202d429e85fb0a3a12c45a8937f02e219a49ca8c4081d700bc00088a50b8203ac33f81c1055207b493884ee82cf010495a4147874e0e7c706402f8c52010403185ef00021664531853f072e00bc0a3407f9742145403f41478c52189458582e9102608f4004867700d3021c034402f8bde18a42cc8a63072e14fc116853d0c4a01040318b0b24e21ba4057802f03c20ba49b38a13047902be3398166808316642e7804106f202bc2f885ef0a7e0c840a384c5042e4d9c67b8398825b166409641478b3202bc2f7853f0c520004020862519ee) (ReplayFast.packedGroup 6 0x8a0a3cc7b0045049e17f8032824312b406841078946008a082c7eb00450026176800881f70de44c640f7873e0e9c6e782331bdd02be312832101ed026e1b7801c801b0a44006819c8117022c32c8317059e0a54128808b0cb20c5c167828d2456098419b89b90e2a20b402e829b23e2076c37891e323f6049c10d86828117026c32d864f0ca20944045409b8b4e196c327865104c20c5c19b808b068a45a44c486f1013609ec4dc85a313a247ec8f18221144e0f2c00883e3140901e608384cb062e024c28f807901f60a140578c5881f70c5c2658079021a04841be809301f626e43678a010e2a08e415340fb8996041203cc4cb062e024c28f82ed099633142d3828500f1037e01484ea819b033495e847b023e14248ec864d0b7e4a4c06f82e68147056c03880a3075a050c07d40cd8c4a4af428491d907e603340a68baa8147053c0a3848d0145051e0a38e14829f38241cf8e10829b49b455180e506a5033694991ef23ee00cc0ad801b257a14248ec83f3183e142c066864d0b7e100c62c80ed14b20ca418d414b806a0df20a4cdbf04c637820a2c0350401033631280cd17550506332848e81d703ac01040758096008a01dc03b00e904fe01d8704826f00ec291412f8076158a091c03b06c500fe01d803e824300ec2434117807607ba08ac03b0715044601d82f4820b00ec1d940f58076177a076c03b0cd5037e01d87a881af00ec15040c780760c1205fc03b0a0902ee01d8b58817300ec40c40ad80764982054c03b1525023e01d868a810f00ec6534079807643f2037c03b2575019e01d81ea80c700ec968405b8076326a02cc03b0c01011600e811500830fbc0ec402fa20e2f8415691ad03fe02ec0b0400f80c60104017805b008218b4034800f005e02b4010801d0002031c30186150c621efc3e28799016e05cc02c804500ce08fc129808e80cf0084033845d12d901164e7823f12ad00be020862d00de00bc010859900021a64022851926de3df4116926f19ee2cfc91881e108de16d42d993c9080a02e4293895b02e21e0a022c0410b32298c316806f005e0084000801d0282018c00783970106011403c85ef0a7224e407a906903a21572022c0410b3201bc01780630106298c1cb800f000214f409686cf226e00ec1a28771008a10b4846408385a64f2a037c08700810116020801d08a201bc022404180c6007434b808313e215e42e1803b00821a5c5838cfb0f820c542cd85df0046180c3a58c0e8107010458389f10af2191405b84730b863414011805715c20dbc3a5846880df4f5c0a04045916e141c1d183af1bf9008e0118abf008a02a405f404580de00cc05f8003008a11fc57a8a9d01ae14c43b68aae808b00cc05f806f09960c5c001898908f6011400e8083164e286c03581291b1e15dc06f4083803a0dbc05f806f09960c5c001898908f6011400e8a9d13da01ac094870102463612011c023010602fa011ca9d13da02fc0768af5020a008c0b9410595de02fc6339290804715ac01140bf817e018c57940bf95e61a5c5768af300822bd40078cfb0f7e041c3228603000202fc5408bc314c902fe0838af30082000457a8a4914fe02fa079c371003901be019806f0039034601d93a680df03cc231806f157e25dc0e28105153a04a4068847b082600045a38aed15de15a47c740d195ba03448db927c820b03cc01a8aed01da2a7457a8105016e143c4bb410580de2afa079caf300c601be0378af302962bb443c8a9d000202dc0838a4900822bd43228977048a1f0493f406f8006114400e806f08f625dc54e803315ba034493e81290ec627b4366814c81bf00d45d4406f80de2bd4054c0ed010700d4576406f803a000c22880d712ee2a7401981c713b204a43c086c9029e01ac4f6405b9efa4dbc083942c807700ec02d86090c1a120c68c405b8c1218340fc403b8c120bb200fc1f70105007600e8acd01e600cc673840908b200d44ce8ad2803b016c56a80f3183603cc06f803b003a02a4569401d806601bc079801f00762b6c05b8a99020a14c455691d5003a13144b98acf0f2e2762082c06f016e007c56d8acd01e6000c228803b0c1204143d68acf0226171c1e08172820b149401989731336047c0e3837d02263b6a037c0f300de037e56a805b822e186402d80f3006a2b4c0fe810502e6163406f41058cc2045a04bc31500061824345405b80b6025c2b9801f095a00ec079864f18b20c64295401f81e600d400f409780b62b6c002801e80b7016c256803b01e6291404b930b0c9e15ca04bc9e901e62aec01a8ad30cc215ac30c8655247e090498087e304561e342aa405b895a00ec079803515a614444f4856b00b619448ea8c5915760c4c23581df030e25ca02dc0f3006a2b4c4f48b670f121e74079803515a62ab44d28172807703cc01a82f902e6025c56a85a10a2a016c55d859b148a2b4c67389e910fa00ec08888f907a6077a04bc0f3168e182401a8ad30b3604bc2288121020a016c6738abb148a25cc06580970e1a4a744f4412f8cce03cc32c86651bca016c55d8a4502e627a40978ad303ee058c556412f8cca199c07986592775016e0b986650cb2162c079805b006a07c400f8ad310fa27a42898adb148a2a6430e8d2905b21c9c39487850e3a0e6c299850105c1044633386650cb203cc2b5811080b7)))) (q (q (ReplayFast.packedGroup 6 0x32c38680c18d5e058205dc0bb0c8a02fe002816e8177011c0b68167016e07243a58d71007f1ccc01f401d8742007205ac3a7003901ae035801c816715c400e40b18aee0072057c39f003902ae1d6801c814b0e3c00e40a389120f32011c4a5004502862538022813b12a4011409989be008a04bc4e3004502560b480228123131c011408f898a008a046c4c3004502263278022810b186c2324071812e1eaa026c667009901a6002812a80cb01e4245405d806a03aa029c313013101363328158809712f42114047800a00963d5818b02de166c02392f90c8a1d2c01287510e66012c011804d01ea049c0cb404d808e4be40b786450e961d443f08675016d012e3a5816f008e4be49984025804a193c2598022804b09840128012808f000402390af0e9606fa023c0010f5602dc0b7818b01d6059c0e4856c807f48540b0403b8f560642018c26102c2009c0b1402582da001406381c48043001401040138982059a006c03513e10016002803a800f01c400e4005800a011c3684005864e001c1908005004a03442cd8039226e03940a081f51176090c18880c10b8a167c0748053003a011c3268679006247ac183863b10be00fc026800d0096004a026cc4d0175012e0388a2900d2297a01fc01d02f200fc1be817d026e1bca01fc42f085a05f2012c6e10061001695a80048027270c4e489cb132e036c47240058072027c00e8047036205cc002818f001e15a40139348800f004c2d780068027014c188844c800f0c840ee8013004a001c1038035031900ee02586250c7a0b9c01f804b0c4a00e402691ef015e00ec19284ef0cfe01742df85ce80bb00cc0118d8323ee000c312804710be18f433f8065003a1934051842f00b90196326842d00bb16fc0764057840200cc8c58687021101360258085000500fe02586250c76011c02586250112217c00e806500ae1fbc01a80390c9a017404691d9101e023c1bb810f009a039438186d1040247bc23f8859081e00cc25480bf0a5200fc0388c71139d023e3449210811b012c04280890cfa256a02ec3d700b90226312864d027e05d2042c03908fd01a603488d880cb012c31280470c9a0194091839680cb00e4032804b006a0074087837d01d203f2034c0f7046101960258625006a011c4b7840f098a0f5c05f8367094a025427f405d8096189401c929680af012c312918326aa02340f18bab0c4a1fbc0e38aa28097012c03480048097011c0d8800f25f2164c025802700ae05840c381890c961c6a025c00f0b26011c0d88511007202dc0b08189097215ac35540478b62011c1908629257219341f8836d02220b0405c40478b62011c46586b90095015e01c864d0aea172c0c7404b8142012a026cc8f0165012e00e9291004e003c1008047257200e48348c8f01ca39d480a857702d606ac12d8088808f4ae40bb8039016a030c202403982e600e40258023019a0004007801d06e2009c64b805d0f2100e60258023019a05cc1e084b30002003c00e803906e221ec5634039836200040078cf9003900c63d5859b062201340188173010a011c4b78057051a0a4c4ee87f501c6005401c405781a212b400781f501e60192023c057038900c60b980850c8e053c3d583110b360134018828d0572015c0484031809a015c3d581f500620ca404e8173010a053c323808f062219443d5859b01320c340988115040a0ba4028804700f500c63d5805703ea05cc0428193029e023c02683110b360c34018409985ba0592047c00f215e243c047403180ae069c0184091a15e15d404c408f81222b7a026c08f04ee0c2c052819d0622068c26683070f56015c0b984c7174e166c04682d1009a008c17480ab034e421a026c329013a0132052c085029e015c0c787ab010a4be404782b902e6191c04cd0dd0315024655e82d502b5023e090801d010a003c1b881730b1a4be43238311011e0244950408f8b360a540fa80658a2616343238a18801b09ec10280510019015e02b80650b3602a418882af105e302a032c0570b360c4407a80230002003c328892501a20194121817303520ddc2cf90550f4e01763ab80fe80af166c1888651124a02a43d58057037a0ba4000808f03520df483b8033102e026408f88fa80af015c2cd831101520abc3d5833280af000418886510652015c226878680af339449280b08057166c34a401180ae0c542cd80a50992249465080ad02e6002c0118315059e0cdc2cd8261234a1f1c01582510e2626e44168a05053601741e191e30de20042052c2cf014a072c07780ac83971f1c8b58404814b0b3c2cd8321014a44dc4a081c781ca22a20cfc19f0039071603492f902e6003c2c681bf82de02dc30d84b9267100c6018816f0eea186c3f3913e801f003c58241bb801e281a040c00f010100c60078030836f003c11b41b1801e2c2a013c00f004d06be00788a28357003c4b141a9801e225a0d3c00f043906960078b4e8337003c5464197801e2b5a0cac00f151d064e00794228323003c9e0418f801e4e2a0c6c00f1109062e0078ac88313003c55c4187801e2a9a0c2c00f15cd060e0078a3c8303003c53c417f801e2f8a0b8c00f177d05be0078b1082db003c529416b801e277a0b3c00f1301058600789f682bf003c4c5415d801e288a0adc00f1365055e2b4801c829f003c7bd414d881e) (ReplayFast.packedGroup 6 0x53405380130e9602dc06d819e8043005c02e800e80370644007801700ba02ec002800f0002032c0e7816f0102006c623929b1ef9006e002800f0002032c0d893bd02e5003e07180470336006c2598649004a003a00dc01b004e011c02780bf016e003c0cd86050041009e023819b000a069400b814d0036003c013933b06d200dc00d81d2804f066c00281a5001e004c012c0f3006d006e01380050052009400d816c80530624023804f0026066c00780c702da01840b040278022062a00dc03102e5004600287ab0022009c014801a804f004400b80290f560054176800100d208040138eeb01a600fa014c7ab002200040078029002605cc2898027018e020429a40298002016a010c013033d004600892f9007606fa008c04b0b32005c008936f00423df494d8519045a00bc67b81ff0f7211bc01485f10b664f2402880cb039e015a028c08f00e1012e3d5804b002e015402c8cf700a2017408d40598096005c010859900fe0e5c02a800500be00040d889d7014a4f940b680130b2e02dc0408c3d256e05ba02bc08102e60f04752405580ae49bc02a40578096001400b85990166015c000816106f64f0c28e80830efe439c89b8345185101560258017000a16640598057004233dc59f81e7025a00a402580050b3202cc01080010106015489b4029861e01bc014808e80ab1b3c00b859914c6000402a808f029a01940438cd300f5015e00b859914c600040a3805582e6028c06581cf078242c2025c0170022066c0b98201004e06c4002861f001e00cc0258019070a43846e2806b030606dc2d085528097005c0088201004e0014019817303620e141cb901d036e06bc03585a11b8a4094847807c807f023c0a68058802f005c05b800502de15d4857874b03321d7a00bc173030a001400080e9002e0054204804b001d007e22c88550ac9005e0c58017000a00940b6816f215e1d2c2ba864500e5005e0c2818b003e42bc3a5803f00ea0014012816f000212f400b84d100ad00fe002802502da01d4000800f009e004c0b387b70736030200fc18b030a001400f8055007e0694857874b004a05b425e8073a6f6058201fc31300e5007e857874b008e007c05b800502de059c0b686451ae2072401f401f803e00041ba800e803f011c00990af0302056c0428adf02ba00140b88001001e42bc00f40858e9600140b886450ea21ccc0e4921502b901860fb800500c1007e0c08abd003e056a039c6512666013a02cc05900c901c61cc809c80cf36f47a481391dd5008e04680970045019604e9421004501860b9819300c1017e32481a5011e01ba02dc04f05da01a202cc0f907322a2c092402980520b6c88781e30d223cc201bc02721e9005e012816d097a1d2c03a87cf0e46000400780c30996005c0c48173032a24c49b682fb077600da02bc74b02da1f4c2ea80eb02e501563a58091099a42bc02a800502de12b43e985d301a9015600284cb01960242027c047002e027a021cfb51b7e04f47a54017817e132c007804706260364228804f012a010c00b85ff00460274a1092d90341005e04a84cb06264e5400b8cf50345013e0b983c10966003c28986050626021499a82d70ee61e7c02f824300e5010e0a68105013a470404c93c880370c7c00d8033002a0bb40008201004e3bac3598f49009e0254662804301ce0192027c0330252057a00dc1790102061c0bc803300aa0bb400d91ab009d01566b3817900660bb4027c12902aa393201bc1510141006e04681190141005602780150b3601c200ac015003604740008865016200dc100886506fa044c80c404f8002005400d91f70093047443280b10d9d0056265810b062e068403c835319ea0054024919300b50126265810b06a601e4070918b269e10042018001000a0c5c0d0926d003606e44aa8a5923560acc42c82a70066127c4e781ad0286052200dc10b0992043400087ab001e00cc00d8353062e01240d0845101ae462c60981b901890126264843d0a1a456c6d0813a8037043400092f9018500260048035241a013c02484cd001a006c02a87d70ed6037a02ac00900aa0034313915b0ab6158415a91ad00ce07a40f085c10e8d01569dc8008809f00240068627063a001431d93b9085a445c027809d113a03b2027c009001a189c18e804f1a6a3134798404f80120034313831d1a6a00240068627063a00140e7915b222e136c024812f00120034313831d000a073c31d915b222e136c906843108a24ee44a68049003604d4523805905ba03ba024c009001a189c18e8d35002a18ec098920d2522323c027804900aa006400b91ad05ce157c9db88a90b82300442c805681df3cc405a80ef11ca1cc446f40ef930629dc4b640b59b2602d415d40ed811e041a075c00f0a26163497c8a1924a606ea074c025004d002600480e3801e02c40b0400982c200040068c8f26de456c0048c1d01f6157c2e089e0801300340008d3526de0dec8ad80050f5607fc67b81e1001208cc11a80fb08de332409885c122ce37d206dc16701020724616400d801a02ce0d880b302c1003606d800d02ae27ca06dc0b3016200d458040d1890626d431e40cb89b2134c0bf40c7800203cc00740c38002003c023808100ea004c3a580f3254101d6322864900ea05ba05dc047017605b40098167000a00040b7800f0c8a)) (q (ReplayFast.packedGroup 5 0xe001832c801b000c199400188f60002005c003065a0c4c4fd8a7b099607044ba800b00a62892005c003065a27ec18988dc80131904000400785ce000e000800702960004003800b023e000c23f8015019a00cc00489eb13f200444f1801f02523adc8d581350206008a004c0010006001c005811f08fe0054019806b001247dc6b54009800200cc0358003001e002431c80070016047c23f801523ee35d40578d6d071a045c08080f10019003e00080070016047c001847f002a00cc0078f05002201ac8fb8d688023001c544400f8002001c005811f000611fc00a803322b635a4948806b13e60e540528f0680170004003800308fe132c18b809300662624005800f1346044c01a8bda801f0004003800308fe132c18b800b1312024c03c803308a200d40b9800d13e2273c4f180d90f9a2792006c007016201ac5708aa1013606d2005c001000e052a004c64d0ca20034367800b0116002450180af1402462c464400b8002001c08f8035001500368b5807c8017001c02486fc801300042fa86590cb617b431e80090a7a19740458093040230942f240098712022432e865b22b631a45f88a270776123426d8bfb242e309404580770bc9001e000800b00060024003400b826a00040868d348013456c21880090385001e8fb80010006004c08680070bde189431386392642002c332808f085e14f48f781cf040200cc03390b5036613546a0400b801a0112003c0010016004c33480250082001c18a810d006a080403680330036290a005c0010006007421784270cca0434009800b0172003c69a813500222ff41f78289005a00644158a3101ca00ac42c899302a500460008003003a04342138013001602e469a8135000a003c217808f0cca001c0088a31080a005c01080e51e6225546c6883f02f50046000810d001e199400980bd07e644dc2af908505720514006806d00220372010c001003a000c2178427021a004c00580b91a6a04d4002800f146210141bb80e50b3e070c0648001000610bc2568013016a0084058874f11c100860008013021a000c228899512bd00760008013021a002c62c801d004e076401280070002004c0ec810d001e323c05685bf040201b4010855f001a290c019402780020434009800b019e0fbc1f980070042157c00780ad001a080403680111b890096099810308750086000822700c617ec922401d800a005a00dc043015602bc6e04017800204340e5400b8c9a02246d9800b039e028c26d40138002043469a8001021a1db40008005021a323c19a4011a03a007480c400f806a000602380110316003c000800502de006c0108017011e) (q (ReplayFast.packedGroup 1 0x4001811f0072299c01e4003a3ee0024000800b000602a406886d11961000e01c8002801700e400180a900120004005803313f2380c02684d90129) (ReplayFast.packedGroup 0 0x723de00040028c8f1a6a0032000d1f70012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33801 : (runProg 6 (evenMask 217) (s33801,get4 s33801 0) p33801).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1.H2 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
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
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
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
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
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
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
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
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2846 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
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
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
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
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 34] [57] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6089 := (m.poolC false [5, 46] [57] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6103 := (m.poolC false [9, 10] [60] 0 0 (by decide))
  have Z6107 := (m.poolC false [9, 12] [60] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 36] [57] 0 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 46] [57] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6647 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6661 := (m.poolC false [36, 46] [57] 0 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h26 h28 h30 h38 h43 h64 h76 h80 h84 h90 h91 h95 h100 h102 h104 h107 h116 h117 h120 h128
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u31 := (R u95 Z1553 95)
  have u40 := (R u104 Z2030 104)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have good : Claims4 f s33801 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4010 u76 76),Z7508,(R u1 Z4 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z5107 u84 84),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u120 (R u104 Z2064 104) 120),Z5964,(R u120 (R u104 Z2064 104) 120),(R u120 (R u104 Z2064 104) 120)⟩,⟨(R u121 Z2964 121),(R Z6844 u28 28),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4306 u26 26) u90 90),(R (R Z7752 u28 28) u116 116),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1114,(R Z5288 u117 117),Z1114,Z1114⟩,⟨(R (R Z2291 u76 76) u107 107),Z6224,(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,⟨Z3317,Z6964,Z3317,Z3317⟩⟩,⟨⟨(R u65 Z427 65),(R (R (R Z4786 u26 26) u76 76) u90 90),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u95 Z1476 95),(R (R Z5403 u26 26) u90 90),(R u95 Z1476 95),(R u95 Z1476 95)⟩,⟨(R (R Z2478 u40 40) u64 64),(R Z6488 u116 116),(R (R Z2478 u40 40) u64 64),(R (R Z2478 u40 40) u64 64)⟩,⟨Z3522,Z7125,Z3522,Z3522⟩⟩,⟨⟨Z657,(R (R Z4950 u26 26) u90 90),Z657,Z657⟩,⟨(R (R Z1761 u100 100) u102 102),(R Z5682 u100 100),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨Z2735,Z6753,Z2735,Z2735⟩,⟨Z3760,Z7272,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4099,(R Z7562 u116 116),(R u65 Z27 65)⟩,⟨(R (R Z964 u84 84) u91 91),(R Z5152 u84 84),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨Z2159,Z6020,Z2159,Z2159⟩,⟨(R u57 Z3033 57),(R Z6879 u116 116),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R Z295 u102 102),(R Z4491 u100 100),(R Z7815 u116 116),(R Z295 u102 102)⟩,⟨(R u7 Z1145 7),(R (R (R Z5321 u26 26) u90 90) u91 91),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2336,(R Z6296 u80 80),Z2336,Z2336⟩,⟨Z3355,Z7016,Z3355,Z3355⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R (R Z4841 u76 76) u100 100),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R u95 Z1583 95),(R (R (R Z5450 u91 91) u100 100) u117 117),(R u95 Z1583 95),(R u95 Z1583 95)⟩,⟨(R u121 Z2548 121),(R (R Z6562 u28 28) u116 116),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3579,(R Z7161 u116 116),Z3579,Z3579⟩⟩,⟨⟨(R Z701 u80 80),(R Z4996 u100 100),(R Z701 u80 80),(R Z701 u80 80)⟩,⟨Z1822,(R (R Z5703 u100 100) u117 117),Z1822,Z1822⟩,⟨Z2836,(R Z6777 u116 116),Z2836,Z2836⟩,⟨Z3803,(R Z7322 u28 28),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4171 u84 84),Z7605,(R u1 Z44 1)⟩,⟨(R Z995 u28 28),(R (R Z5194 u26 26) u90 90),(R Z995 u28 28),(R Z995 u28 28)⟩,⟨(R u43 Z2196 43),Z6076,(R u43 Z2196 43),(R u43 Z2196 43)⟩,⟨(R (R Z3123 u116 116) u128 128),(R Z6899 u116 116),(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4659 u117 117),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1203,(R (R Z5345 u26 26) u90 90),Z1203,Z1203⟩,⟨(R u62 (R u38 Z2368 38) 62),Z6352,(R u62 (R u38 Z2368 38) 62),(R u62 (R u38 Z2368 38) 62)⟩,⟨Z3422,(R Z7051 u116 116),Z3422,Z3422⟩⟩,⟨⟨Z555,(R Z4882 u76 76),Z555,Z555⟩,⟨(R u95 Z1633 95),(R Z5525 u100 100),(R u95 Z1633 95),(R u95 Z1633 95)⟩,⟨(R Z2610 u116 116),Z6672,(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3645,(R (R Z7200 u80 80) u116 116),Z3645,Z3645⟩⟩,⟨⟨(R u95 (R u71 Z751 71) 95),Z5037,(R u95 (R u71 Z751 71) 95),(R u95 (R u71 Z751 71) 95)⟩,⟨(R u38 Z1879 38),Z5817,(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R u120 (R u104 Z2914 104) 120),Z6799,(R u120 (R u104 Z2914 104) 120),(R u120 (R u104 Z2914 104) 120)⟩,⟨Z3860,(R (R Z7413 u28 28) u80 80),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R Z4267 u26 26) u90 90) u100 100),(R Z7671 u116 116),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1076,(R Z5235 u100 100),Z1076,Z1076⟩,⟨(R u43 Z2250 43),Z6160,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u126 Z3205 126),(R Z6932 u80 80),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4745 u76 76),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1363 u28 28) u31 31),(R (R Z5376 u26 26) u90 90),(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,⟨Z2430,(R Z6410 u28 28),Z2430,Z2430⟩,⟨Z3469,(R Z7078 u80 80),Z3469,Z3469⟩⟩,⟨⟨Z628,(R Z4916 u84 84),Z628,Z628⟩,⟨(R u65 Z1700 65),Z5609,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2663 u116 116),Z6732,(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3713,Z7227,Z3713,Z3713⟩⟩,⟨⟨(R u65 Z840 65),(R Z5072 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u7 Z1990 7),(R Z5849 u117 117),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2948 57),Z6821,(R u57 Z2948 57),(R u57 Z2948 57)⟩,⟨Z3882,(R Z7468 u80 80),Z3882,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4030 u76 76),Z7518,(R u1 Z15 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z5114 u84 84),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u57 (R u43 Z2086 43) 57),Z5980,(R u57 (R u43 Z2086 43) 57),(R u57 (R u43 Z2086 43) 57)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6857,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4312 u26 26) u90 90),(R (R Z7757 u28 28) u116 116),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1121,Z5297,Z1121,Z1121⟩,⟨Z2295,Z6240,Z2295,Z2295⟩,⟨Z3321,Z6976,Z3321,Z3321⟩⟩,⟨⟨Z436,(R (R (R Z4792 u26 26) u76 76) u90 90),Z436,Z436⟩,⟨(R u95 Z1485 95),(R (R (R Z5408 u26 26) u90 90) u117 117),(R u95 Z1485 95),(R u95 Z1485 95)⟩,⟨(R u104 Z2485 104),Z6524,(R u104 Z2485 104),(R u104 Z2485 104)⟩,⟨Z3531,(R Z7131 u28 28),Z3531,Z3531⟩⟩,⟨⟨Z674,(R Z4960 u91 91),Z674,Z674⟩,⟨Z1765,(R Z5687 u100 100),Z1765,Z1765⟩,⟨Z2744,Z6758,Z2744,Z2744⟩,⟨Z3775,Z7279,Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4107 u117 117),(R Z7578 u28 28),(R u65 Z31 65)⟩,⟨(R Z969 u91 91),(R (R Z5168 u84 84) u117 117),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z2164,Z6036,Z2164,Z2164⟩,⟨(R u121 Z3055 121),Z6885,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u7 Z305 7),Z4558,Z7829,(R u7 Z305 7)⟩,⟨(R u95 (R u71 Z1163 71) 95),(R (R (R Z5326 u26 26) u90 90) u91 91),(R u95 (R u71 Z1163 71) 95),(R u95 (R u71 Z1163 71) 95)⟩,⟨Z2346,(R (R Z6310 u28 28) u80 80),Z2346,Z2346⟩,⟨Z3373,Z7026,Z3373,Z3373⟩⟩,⟨⟨(R u43 Z503 43),(R (R (R Z4845 u76 76) u100 100) u117 117),(R u43 Z503 43),(R u43 Z503 43)⟩,⟨(R u95 Z1595 95),(R Z5466 u91 91),(R u95 Z1595 95),(R u95 Z1595 95)⟩,⟨Z2563,Z6614,Z2563,Z2563⟩,⟨Z3594,(R Z7170 u116 116),Z3594,Z3594⟩⟩,⟨⟨Z705,(R Z5001 u100 100),Z705,Z705⟩,⟨Z1832,Z5762,Z1832,Z1832⟩,⟨(R Z2846 u56 56),(R (R Z6783 u28 28) u80 80),(R Z2846 u56 56),(R Z2846 u56 56)⟩,⟨Z3823,(R Z7358 u28 28),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4191 u26 26) u90 90),Z7615,(R u65 Z65 65)⟩,⟨Z1032,(R (R Z5200 u26 26) u90 90),Z1032,Z1032⟩,⟨(R u43 Z2209 43),Z6092,(R u43 Z2209 43),(R u43 Z2209 43)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6905,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u71 Z329 71),Z4688,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u120 Z1212 120),(R (R Z5350 u26 26) u90 90),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u126 Z2386 126),(R Z6364 u28 28),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3434,Z7061,Z3434,Z3434⟩⟩,⟨⟨Z564,(R Z4893 u76 76),Z564,Z564⟩,⟨(R (R Z1658 u80 80) u128 128),(R Z5562 u117 117),(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨Z2618,Z6714,Z2618,Z2618⟩,⟨Z3656,(R Z7205 u28 28),Z3656,Z3656⟩⟩,⟨⟨Z774,(R Z5043 u117 117),Z774,Z774⟩,⟨(R (R Z1920 u102 102) u117 117),(R Z5824 u117 117),(R (R Z1920 u102 102) u117 117),(R (R Z1920 u102 102) u117 117)⟩,⟨(R u57 Z2935 57),Z6806,(R u57 Z2935 57),(R u57 Z2935 57)⟩,⟨Z3864,(R Z7427 u80 80),Z3864,Z3864⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4276 u26 26) u90 90),(R (R Z7695 u28 28) u116 116),Z141⟩,⟨Z1088,(R Z5243 u117 117),Z1088,Z1088⟩,⟨Z2254,Z6180,Z2254,Z2254⟩,⟨(R u126 Z3209 126),(R Z6939 u80 80),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R (R Z4751 u76 76) u84 84),(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R Z5381 u26 26) u90 90),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨Z2441,Z6424,Z2441,Z2441⟩,⟨Z3473,Z7084,Z3473,Z3473⟩⟩,⟨⟨Z635,(R Z4925 u100 100),Z635,Z635⟩,⟨Z1712,Z5625,Z1712,Z1712⟩,⟨Z2669,(R Z6738 u28 28),Z2669,Z2669⟩,⟨Z3719,Z7241,Z3719,Z3719⟩⟩,⟨⟨(R u65 Z849 65),(R (R (R (R Z5076 u26 26) u84 84) u90 90) u100 100),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u7 Z1996 7),(R Z5859 u117 117),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2952 121),Z6826,(R u121 Z2952 121),(R u121 Z2952 121)⟩,⟨Z3886,(R Z7476 u80 80),Z3886,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4050 u84 84),(R Z7524 u28 28),(R u65 Z19 65)⟩,⟨Z926,(R (R Z5131 u84 84) u100 100),Z926,Z926⟩,⟨(R u121 Z2117 121),(R Z5992 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z3019 57),Z6863,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z247,(R Z4367 u91 91),(R (R Z7766 u28 28) u116 116),Z247⟩,⟨Z1126,(R Z5308 u117 117),Z1126,Z1126⟩,⟨Z2318,(R Z6254 u28 28),Z2318,Z2318⟩,⟨Z3326,Z6988,Z3326,Z3326⟩⟩,⟨⟨Z462,(R (R (R Z4797 u26 26) u76 76) u90 90),Z462,Z462⟩,⟨(R u126 Z1535 126),(R (R Z5417 u26 26) u90 90),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u57 Z2509 57),(R Z6542 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3546,Z7145,Z3546,Z3546⟩⟩,⟨⟨(R Z678 u30 30),(R Z4979 u100 100),(R Z678 u30 30),(R Z678 u30 30)⟩,⟨Z1788,(R Z5692 u100 100),Z1788,Z1788⟩,⟨(R u62 Z2781 62),Z6763,(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3782,(R Z7290 u116 116),Z3782,Z3782⟩⟩⟩,⟨⟨⟨Z35,(R (R (R Z4127 u26 26) u84 84) u90 90),(R Z7586 u116 116),Z35⟩,⟨Z976,(R Z5177 u84 84),Z976,Z976⟩,⟨Z2177,Z6048,Z2177,Z2177⟩,⟨(R Z3092 u64 64),Z6889,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u7 Z316 7),Z4587,(R Z7840 u116 116),(R u7 Z316 7)⟩,⟨(R u71 Z1171 71),(R (R Z5333 u26 26) u90 90),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u62 Z2354 62),(R Z6325 u80 80),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3382,Z7040,Z3382,Z3382⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R Z4861 u76 76),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R u95 Z1603 95),(R Z5486 u91 91),(R u95 Z1603 95),(R u95 Z1603 95)⟩,⟨Z2581,Z6638,Z2581,Z2581⟩,⟨Z3614,Z7184,Z3614,Z3614⟩⟩,⟨⟨(R u7 Z716 7),(R Z5017 u117 117),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1839 u40 40),(R Z5770 u117 117),(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨(R u120 Z2856 120),(R Z6789 u80 80),(R u120 Z2856 120),(R u120 Z2856 120)⟩,⟨Z3833,(R Z7398 u80 80),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4248,(R Z7628 u116 116),(R u65 Z69 65)⟩,⟨Z1047,(R (R (R Z5204 u26 26) u90 90) u117 117),Z1047,Z1047⟩,⟨Z2242,Z6108,Z2242,Z2242⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6913,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4719 u117 117),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u120 Z1224 120),(R (R (R Z5356 u26 26) u90 90) u100 100),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2401,Z6380,Z2401,Z2401⟩,⟨Z3443,(R Z7066 u116 116),Z3443,Z3443⟩⟩,⟨⟨Z599,(R (R Z4900 u76 76) u117 117),Z599,Z599⟩,⟨(R u1 Z1672 1),(R Z5588 u100 100),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2632,Z6718,Z2632,Z2632⟩,⟨Z3672,Z7211,Z3672,Z3672⟩⟩,⟨⟨Z780,(R Z5059 u84 84),Z780,Z780⟩,⟨(R u38 Z1931 38),Z5831,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u57 Z2939 57),Z6811,(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨Z3874,(R (R Z7447 u28 28) u80 80),Z3874,Z3874⟩⟩⟩,⟨⟨⟨Z164,(R (R Z4288 u26 26) u90 90),(R Z7732 u116 116),Z164⟩,⟨(R Z1101 u30 30),(R Z5256 u100 100),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2258,(R Z6194 u28 28),Z2258,Z2258⟩,⟨(R Z3232 u64 64),(R (R Z6944 u80 80) u116 116),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4770 u76 76),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z5393 u26 26) u90 90) u117 117),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R Z2450 u107 107),(R Z6444 u116 116),(R Z2450 u107 107),(R Z2450 u107 107)⟩,⟨Z3501,Z7091,Z3501,Z3501⟩⟩,⟨⟨Z647,(R (R Z4939 u26 26) u90 90),Z647,Z647⟩,⟨(R u38 Z1724 38),(R Z5665 u100 100),(R u38 Z1724 38),(R u38 Z1724 38)⟩,⟨Z2676,Z6744,Z2676,Z2676⟩,⟨Z3737,(R Z7251 u28 28),Z3737,Z3737⟩⟩,⟨⟨(R u65 Z856 65),(R (R (R Z5082 u26 26) u84 84) u90 90),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u104 (R u71 Z2012 71) 104),Z5886,(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨(R u121 Z2956 121),Z6832,(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨(R (R Z3979 u76 76) u84 84),Z7490,(R (R Z3979 u76 76) u84 84),(R (R Z3979 u76 76) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4074 u100 100),(R Z7544 u116 116),(R u65 Z23 65)⟩,⟨Z940,(R (R Z5137 u84 84) u100 100),Z940,Z940⟩,⟨(R Z2131 u107 107),Z6004,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R u57 Z3029 57),Z6868,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z268,Z4419,(R Z7801 u116 116),Z268⟩,⟨(R u7 Z1132 7),(R (R (R (R Z5315 u26 26) u90 90) u91 91) u100 100),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2325,Z6272,Z2325,Z2325⟩,⟨Z3341,(R Z6997 u28 28),Z3341,Z3341⟩⟩,⟨⟨Z484,(R Z4824 u76 76),Z484,Z484⟩,⟨(R u126 Z1546 126),(R (R Z5446 u91 91) u100 100),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u121 Z2535 121),(R Z6554 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3572,Z7155,Z3572,Z3572⟩⟩,⟨⟨Z686,Z4989,Z686,Z686⟩,⟨(R (R Z1816 u100 100) u107 107),(R Z5697 u100 100),(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨(R u126 (R u120 Z2809 120) 126),Z6771,(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩,⟨Z3789,(R Z7300 u80 80),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4163 u84 84),(R Z7593 u28 28),(R u1 Z39 1)⟩,⟨Z983,(R (R Z5188 u84 84) u117 117),Z983,Z983⟩,⟨Z2186,(R Z6062 u28 28),Z2186,Z2186⟩,⟨Z3107,Z6894,Z3107,Z3107⟩⟩,⟨⟨(R u71 Z320 71),(R Z4635 u117 117),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1182,(R (R Z5338 u26 26) u90 90),Z1182,Z1182⟩,⟨(R u62 (R u38 Z2362 38) 62),(R Z6340 u80 80),(R u62 (R u38 Z2362 38) 62),(R u62 (R u38 Z2362 38) 62)⟩,⟨Z3388,Z7046,Z3388,Z3388⟩⟩,⟨⟨Z548,(R Z4877 u76 76),Z548,Z548⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),(R (R Z5504 u91 91) u117 117),(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64)⟩,⟨Z2596,Z6650,Z2596,Z2596⟩,⟨Z3618,(R (R Z7192 u28 28) u80 80),Z3618,Z3618⟩⟩,⟨⟨(R u95 (R u71 Z745 71) 95),(R Z5032 u117 117),(R u95 (R u71 Z745 71) 95),(R u95 (R u71 Z745 71) 95)⟩,⟨(R Z1844 u40 40),Z5781,(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨(R u120 Z2860 120),Z6794,(R u120 Z2860 120),(R u120 Z2860 120)⟩,⟨Z3840,(R Z7407 u80 80),Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4260 u26 26) u90 90),(R Z7641 u116 116),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1072 u117 117),(R Z5212 u91 91),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u43 Z2246 43),Z6124,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u126 Z3197 126),Z6924,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4739 u76 76) u100 100),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u57 Z1248 57),(R (R (R Z5361 u26 26) u90 90) u100 100),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u43 Z2413 43),Z6398,(R u43 Z2413 43),(R u43 Z2413 43)⟩,⟨Z3454,(R (R Z7072 u28 28) u80 80),Z3454,Z3454⟩⟩,⟨⟨Z621,(R (R Z4909 u84 84) u100 100),Z621,Z621⟩,⟨(R u65 Z1692 65),(R Z5593 u100 100),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2658,Z6725,Z2658,Z2658⟩,⟨Z3707,Z7220,Z3707,Z3707⟩⟩,⟨⟨Z811,(R Z5067 u84 84),Z811,Z811⟩,⟨(R (R u38 Z1948 38) u40 40),(R Z5839 u117 117),(R (R u38 Z1948 38) u40 40),(R (R u38 Z1948 38) u40 40)⟩,⟨(R u57 Z2943 57),(R Z6816 u116 116),(R u57 Z2943 57),(R u57 Z2943 57)⟩,⟨Z3878,(R Z7461 u80 80),Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R (R (R Z4297 u26 26) u90 90) u117 117),(R (R Z7746 u28 28) u116 116),(R (R Z190 u84 84) u100 100)⟩,⟨Z1106,Z5275,Z1106,Z1106⟩,⟨Z2262,Z6206,Z2262,Z2262⟩,⟨(R u95 Z3255 95),Z6955,(R u95 Z3255 95),(R u95 Z3255 95)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4779 u76 76),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1470 u30 30) u31 31),(R (R Z5398 u26 26) u90 90),(R (R Z1470 u30 30) u31 31),(R (R Z1470 u30 30) u31 31)⟩,⟨Z2454,(R Z6456 u28 28),Z2454,Z2454⟩,⟨Z3512,(R Z7105 u116 116),Z3512,Z3512⟩⟩,⟨⟨Z652,(R (R Z4945 u26 26) u90 90),Z652,Z652⟩,⟨Z1746,(R Z5670 u100 100),Z1746,Z1746⟩,⟨Z2686,(R Z6749 u80 80),Z2686,Z2686⟩,⟨Z3750,Z7265,Z3750,Z3750⟩⟩,⟨⟨(R Z885 u26 26),(R (R (R Z5087 u26 26) u84 84) u90 90),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R u71 Z2019 71),Z5958,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2960 121),Z6838,(R u121 Z2960 121),(R u121 Z2960 121)⟩,⟨(R (R (R Z3986 u26 26) u76 76) u90 90),Z7497,(R (R (R Z3986 u26 26) u76 76) u90 90),(R (R (R Z3986 u26 26) u76 76) u90 90)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4011 u76 76),(R Z7510 u116 116),(R u1 Z5 1)⟩,⟨(R Z913 u84 84),(R Z5110 u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u120 (R u104 Z2076 104) 120),Z5968,(R u120 (R u104 Z2076 104) 120),(R u120 (R u104 Z2076 104) 120)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6845 u28 28),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4307 u26 26) u90 90),(R Z7753 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1116,Z5291,Z1116,Z1116⟩,⟨(R (R (R Z2292 u76 76) u100 100) u107 107),(R Z6228 u116 116),(R (R (R Z2292 u76 76) u100 100) u107 107),(R (R (R Z2292 u76 76) u100 100) u107 107)⟩,⟨Z3318,Z6965,Z3318,Z3318⟩⟩,⟨⟨(R u65 Z428 65),(R (R (R (R Z4787 u26 26) u76 76) u90 90) u100 100),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1479,(R (R (R Z5404 u26 26) u90 90) u117 117),Z1479,Z1479⟩,⟨(R (R Z2479 u40 40) u64 64),Z6492,(R (R Z2479 u40 40) u64 64),(R (R Z2479 u40 40) u64 64)⟩,⟨Z3524,(R Z7126 u116 116),Z3524,Z3524⟩⟩,⟨⟨Z663,(R (R Z4951 u26 26) u90 90),Z663,Z663⟩,⟨(R Z1762 u100 100),(R (R Z5683 u100 100) u117 117),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2740,(R Z6754 u28 28),Z2740,Z2740⟩,⟨Z3762,Z7274,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4102,(R Z7564 u116 116),(R u65 Z28 65)⟩,⟨(R Z966 u84 84),(R Z5155 u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2161,(R Z6024 u116 116),Z2161,Z2161⟩,⟨(R u57 (R u43 Z3034 43) 57),(R Z6881 u116 116),(R u57 (R u43 Z3034 43) 57),(R u57 (R u43 Z3034 43) 57)⟩⟩,⟨⟨(R Z296 u102 102),(R Z4492 u100 100),(R Z7821 u116 116),(R Z296 u102 102)⟩,⟨(R u7 Z1148 7),(R (R (R Z5322 u26 26) u90 90) u91 91),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2342,(R Z6300 u80 80),Z2342,Z2342⟩,⟨Z3357,(R Z7020 u116 116),Z3357,Z3357⟩⟩,⟨⟨(R Z491 u90 90),(R (R Z4842 u76 76) u100 100),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u95 Z1588 95),(R (R Z5452 u91 91) u100 100),(R u95 Z1588 95),(R u95 Z1588 95)⟩,⟨(R Z2556 u117 117),(R (R Z6564 u28 28) u116 116),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3589,Z7167,Z3589,Z3589⟩⟩,⟨⟨(R Z702 u80 80),(R Z4997 u100 100),(R Z702 u80 80),(R Z702 u80 80)⟩,⟨Z1826,(R (R Z5704 u100 100) u117 117),Z1826,Z1826⟩,⟨Z2837,(R Z6779 u80 80),Z2837,Z2837⟩,⟨Z3805,Z7325,Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4172 u84 84),Z7608,(R u65 Z62 65)⟩,⟨Z1023,(R (R Z5195 u26 26) u90 90),Z1023,Z1023⟩,⟨(R u43 Z2198 43),Z6080,(R u43 Z2198 43),(R u43 Z2198 43)⟩,⟨Z3124,Z6900,Z3124,Z3124⟩⟩,⟨⟨(R u71 Z326 71),Z4667,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1205 u56 56),(R (R Z5346 u26 26) u90 90),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u126 Z2377 126),Z6356,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3425,Z7056,Z3425,Z3425⟩⟩,⟨⟨Z557,(R Z4887 u76 76),Z557,Z557⟩,⟨(R u95 Z1634 95),(R Z5526 u100 100),(R u95 Z1634 95),(R u95 Z1634 95)⟩,⟨Z2611,(R Z6704 u116 116),Z2611,Z2611⟩,⟨Z3649,Z7202,Z3649,Z3649⟩⟩,⟨⟨Z764,(R Z5038 u117 117),Z764,Z764⟩,⟨Z1885,(R Z5819 u117 117),Z1885,Z1885⟩,⟨(R u120 (R u104 Z2920 104) 120),Z6802,(R u120 (R u104 Z2920 104) 120),(R u120 (R u104 Z2920 104) 120)⟩,⟨Z3861,(R Z7416 u80 80),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z4268 u26 26) u90 90) u100 100),(R Z7676 u116 116),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1077,Z5239,Z1077,Z1077⟩,⟨(R u43 Z2251 43),Z6168,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u126 Z3206 126),(R Z6934 u80 80),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4746 u76 76),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1364 u28 28) u31 31),(R (R Z5377 u26 26) u90 90),(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨Z2431,(R Z6412 u28 28),Z2431,Z2431⟩,⟨Z3470,(R (R Z7080 u80 80) u116 116),Z3470,Z3470⟩⟩,⟨⟨Z629,(R Z4919 u84 84),Z629,Z629⟩,⟨(R u65 Z1701 65),Z5610,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2664 u116 116),(R Z6733 u80 80),(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3715,Z7230,Z3715,Z3715⟩⟩,⟨⟨(R u65 Z843 65),(R (R (R (R Z5073 u26 26) u84 84) u90 90) u91 91),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u7 Z1992 7),Z5852,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2949 121),Z6822,(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨Z3883,(R Z7470 u80 80),Z3883,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4032 u76 76),(R Z7520 u116 116),(R u1 Z16 1)⟩,⟨Z917,(R (R Z5115 u84 84) u100 100),Z917,Z917⟩,⟨(R u57 Z2089 57),Z5984,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6859,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4347 u91 91),(R Z7763 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1123,(R Z5299 u117 117),Z1123,Z1123⟩,⟨Z2297,Z6244,Z2297,Z2297⟩,⟨Z3322,Z6978,Z3322,Z3322⟩⟩,⟨⟨Z440,(R (R (R Z4793 u26 26) u76 76) u90 90),Z440,Z440⟩,⟨(R u95 Z1487 95),(R (R Z5410 u26 26) u90 90),(R u95 Z1487 95),(R u95 Z1487 95)⟩,⟨(R u104 Z2491 104),(R Z6528 u116 116),(R u104 Z2491 104),(R u104 Z2491 104)⟩,⟨Z3533,(R Z7133 u28 28),Z3533,Z3533⟩⟩,⟨⟨(R Z675 u30 30),(R Z4964 u91 91),(R Z675 u30 30),(R Z675 u30 30)⟩,⟨(R u43 Z1767 43),(R Z5688 u100 100),(R u43 Z1767 43),(R u43 Z1767 43)⟩,⟨Z2772,Z6760,Z2772,Z2772⟩,⟨Z3776,(R Z7281 u116 116),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4121 u84 84),Z7581,(R u65 Z32 65)⟩,⟨Z971,(R Z5170 u84 84),Z971,Z971⟩,⟨Z2171,Z6040,Z2171,Z2171⟩,⟨(R (R Z3069 u91 91) u107 107),(R Z6886 u80 80),(R (R Z3069 u91 91) u107 107),(R (R Z3069 u91 91) u107 107)⟩⟩,⟨⟨(R u7 Z306 7),Z4559,(R Z7830 u116 116),(R u7 Z306 7)⟩,⟨(R u71 Z1165 71),(R (R Z5327 u26 26) u90 90),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2347,(R (R Z6312 u28 28) u80 80),Z2347,Z2347⟩,⟨Z3375,(R Z7034 u116 116),Z3375,Z3375⟩⟩,⟨⟨(R u43 Z509 43),(R (R Z4847 u76 76) u100 100),(R u43 Z509 43),(R u43 Z509 43)⟩,⟨(R u95 (R Z1600 u91 91) 95),(R Z5468 u91 91),(R u95 (R Z1600 u91 91) 95),(R u95 (R Z1600 u91 91) 95)⟩,⟨Z2566,Z6620,Z2566,Z2566⟩,⟨Z3595,Z7177,Z3595,Z3595⟩⟩,⟨⟨(R u7 Z707 7),Z5013,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1833,(R Z5764 u117 117),Z1833,Z1833⟩,⟨(R Z2848 u56 56),(R Z6785 u80 80),(R Z2848 u56 56),(R Z2848 u56 56)⟩,⟨Z3824,(R Z7359 u28 28),Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4192 u26 26) u90 90),(R Z7616 u116 116),(R u65 Z66 65)⟩,⟨Z1038,(R (R Z5201 u26 26) u90 90),Z1038,Z1038⟩,⟨(R u43 Z2210 43),Z6100,(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6906,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4696 u117 117),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u120 Z1217 120),(R (R Z5351 u26 26) u90 90),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u126 Z2390 126),Z6370,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3437,Z7062,Z3437,Z3437⟩⟩,⟨⟨(R Z569 u28 28),(R (R Z4894 u76 76) u117 117),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨Z1659,Z5566,Z1659,Z1659⟩,⟨Z2619,Z6715,Z2619,Z2619⟩,⟨Z3658,Z7207,Z3658,Z3658⟩⟩,⟨⟨Z775,(R Z5047 u117 117),Z775,Z775⟩,⟨(R (R Z1921 u102 102) u117 117),Z5827,(R (R Z1921 u102 102) u117 117),(R (R Z1921 u102 102) u117 117)⟩,⟨(R u57 Z2936 57),Z6807,(R u57 Z2936 57),(R u57 Z2936 57)⟩,⟨Z3866,(R Z7437 u80 80),Z3866,Z3866⟩⟩⟩,⟨⟨⟨Z161,(R (R Z4283 u26 26) u90 90),Z7708,Z161⟩,⟨(R Z1097 u30 30),(R Z5248 u100 100),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z2255,Z6184,Z2255,Z2255⟩,⟨(R (R u126 Z3210 126) u128 128),(R Z6940 u80 80),(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R (R (R (R Z4752 u26 26) u76 76) u84 84) u90 90),(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u91 91),(R (R Z5390 u26 26) u90 90),(R (R (R Z1443 u76 76) u90 90) u91 91),(R (R (R Z1443 u76 76) u90 90) u91 91)⟩,⟨Z2443,Z6428,Z2443,Z2443⟩,⟨Z3491,(R Z7085 u28 28),Z3491,Z3491⟩⟩,⟨⟨Z638,Z4929,Z638,Z638⟩,⟨(R u38 Z1713 38),Z5636,(R u38 Z1713 38),(R u38 Z1713 38)⟩,⟨Z2670,Z6740,Z2670,Z2670⟩,⟨Z3722,Z7244,Z3722,Z3722⟩⟩,⟨⟨(R u65 Z851 65),(R (R (R Z5078 u26 26) u84 84) u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u7 Z1997 7),(R Z5865 u117 117),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2953 121),(R Z6827 u116 116),(R u121 Z2953 121),(R u121 Z2953 121)⟩,⟨(R Z3895 u76 76),(R Z7483 u80 80),(R Z3895 u76 76),(R Z3895 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4058 u26 26) u90 90),(R Z7525 u28 28),(R u65 Z20 65)⟩,⟨Z928,(R (R Z5132 u84 84) u100 100),Z928,Z928⟩,⟨(R u121 Z2119 121),Z5998,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z3020 57),Z6865,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u38 Z263 38),Z4383,(R (R Z7768 u28 28) u116 116),(R u38 Z263 38)⟩,⟨Z1127,(R Z5309 u117 117),Z1127,Z1127⟩,⟨Z2319,(R Z6256 u28 28),Z2319,Z2319⟩,⟨Z3333,(R Z6990 u116 116),Z3333,Z3333⟩⟩,⟨⟨(R Z465 u26 26),(R (R (R Z4798 u26 26) u76 76) u90 90),(R Z465 u26 26),(R Z465 u26 26)⟩,⟨(R u126 Z1536 126),(R (R Z5419 u91 91) u100 100),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u57 Z2512 57),(R Z6544 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3547,Z7148,Z3547,Z3547⟩⟩,⟨⟨Z683,Z4981,Z683,Z683⟩,⟨(R (R Z1813 u100 100) u107 107),(R Z5693 u100 100),(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨(R u62 (R u38 Z2789 38) 62),(R Z6764 u80 80),(R u62 (R u38 Z2789 38) 62),(R u62 (R u38 Z2789 38) 62)⟩,⟨Z3783,(R Z7295 u80 80),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z4128 u26 26) u84 84) u90 90),(R Z7589 u28 28),(R u1 Z36 1)⟩,⟨Z977,(R Z5178 u84 84),Z977,Z977⟩,⟨Z2180,Z6052,Z2180,Z2180⟩,⟨(R (R Z3093 u28 28) u64 64),Z6890,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u7 Z317 7),Z4623,(R Z7851 u116 116),(R u7 Z317 7)⟩,⟨(R u95 (R u71 Z1172 71) 95),(R (R Z5334 u26 26) u90 90),(R u95 (R u71 Z1172 71) 95),(R u95 (R u71 Z1172 71) 95)⟩,⟨(R u62 (R u38 Z2356 38) 62),(R Z6328 u80 80),(R u62 (R u38 Z2356 38) 62),(R u62 (R u38 Z2356 38) 62)⟩,⟨Z3384,Z7042,Z3384,Z3384⟩⟩,⟨⟨(R (R (R Z543 u76 76) u91 91) u107 107),(R Z4866 u76 76),(R (R (R Z543 u76 76) u91 91) u107 107),(R (R (R Z543 u76 76) u91 91) u107 107)⟩,⟨(R u95 (R Z1604 u91 91) 95),(R Z5489 u91 91),(R u95 (R Z1604 u91 91) 95),(R u95 (R Z1604 u91 91) 95)⟩,⟨Z2582,Z6644,Z2582,Z2582⟩,⟨Z3615,(R Z7186 u116 116),Z3615,Z3615⟩⟩,⟨⟨(R u7 Z720 7),Z5019,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1840 u40 40),Z5772,(R Z1840 u40 40),(R Z1840 u40 40)⟩,⟨(R u120 Z2857 120),(R Z6790 u80 80),(R u120 Z2857 120),(R u120 Z2857 120)⟩,⟨Z3835,(R (R Z7401 u28 28) u80 80),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z4255 u26 26) u90 90) u91 91),(R Z7630 u116 116),(R u65 Z70 65)⟩,⟨Z1051,(R (R Z5206 u26 26) u90 90),Z1051,Z1051⟩,⟨(R u43 Z2243 43),(R Z6112 u80 80),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u62 Z3181 62),(R Z6915 u116 116),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z334,(R Z4734 u76 76),Z334,Z334⟩,⟨(R u120 Z1228 120),(R (R (R Z5357 u26 26) u90 90) u100 100),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R u43 Z2402 43),Z6392,(R u43 Z2402 43),(R u43 Z2402 43)⟩,⟨Z3445,(R Z7069 u80 80),Z3445,Z3445⟩⟩,⟨⟨Z609,(R Z4903 u76 76),Z609,Z609⟩,⟨(R u1 Z1677 1),(R Z5590 u100 100),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2634,Z6719,Z2634,Z2634⟩,⟨Z3674,(R Z7213 u116 116),Z3674,Z3674⟩⟩,⟨⟨Z782,(R (R Z5061 u84 84) u100 100),Z782,Z782⟩,⟨(R u38 Z1933 38),(R Z5833 u117 117),(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u57 Z2940 57),Z6812,(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨Z3875,(R (R Z7449 u28 28) u80 80),Z3875,Z3875⟩⟩⟩,⟨⟨⟨Z166,(R (R Z4291 u26 26) u90 90),(R Z7741 u28 28),Z166⟩,⟨(R Z1102 u30 30),(R Z5257 u100 100),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2259,(R Z6195 u28 28),Z2259,Z2259⟩,⟨(R (R Z3233 u31 31) u64 64),Z6946,(R (R Z3233 u31 31) u64 64),(R (R Z3233 u31 31) u64 64)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4772 u76 76) u100 100),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1447,(R (R Z5395 u26 26) u90 90),Z1447,Z1447⟩,⟨Z2451,Z6446,Z2451,Z2451⟩,⟨Z3503,Z7096,Z3503,Z3503⟩⟩,⟨⟨Z649,(R (R (R Z4940 u26 26) u90 90) u100 100),Z649,Z649⟩,⟨Z1726,(R Z5666 u100 100),Z1726,Z1726⟩,⟨Z2680,Z6745,Z2680,Z2680⟩,⟨Z3738,(R Z7253 u28 28),Z3738,Z3738⟩⟩,⟨⟨Z859,(R (R (R Z5083 u26 26) u84 84) u90 90),Z859,Z859⟩,⟨(R u104 (R u71 Z2013 71) 104),Z5942,(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨(R u121 Z2957 121),Z6835,(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨(R (R Z3980 u76 76) u84 84),(R Z7491 u28 28),(R (R Z3980 u76 76) u84 84),(R (R Z3980 u76 76) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4076 u100 100),Z7548,(R u65 Z24 65)⟩,⟨Z941,(R Z5149 u84 84),Z941,Z941⟩,⟨Z2136,Z6008,Z2136,Z2136⟩,⟨(R u57 (R u43 Z3030 43) 57),Z6870,(R u57 (R u43 Z3030 43) 57),(R u57 (R u43 Z3030 43) 57)⟩⟩,⟨⟨Z287,(R Z4424 u100 100),Z7812,Z287⟩,⟨(R u7 Z1135 7),(R (R (R Z5317 u26 26) u90 90) u91 91),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2326,Z6284,Z2326,Z2326⟩,⟨Z3351,(R Z6998 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R Z4826 u76 76) u100 100),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R Z1547 u90 90),(R (R Z5447 u91 91) u100 100),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R u121 Z2541 121),(R Z6556 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3574,(R Z7156 u116 116),Z3574,Z3574⟩⟩,⟨⟨Z687,(R Z4992 u100 100),Z687,Z687⟩,⟨(R Z1817 u107 107),(R (R Z5698 u100 100) u117 117),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u126 (R u120 Z2813 120) 126),Z6772,(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,⟨Z3799,(R Z7301 u80 80),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4167 u84 84),(R Z7594 u28 28),(R u1 Z40 1)⟩,⟨Z986,(R (R Z5189 u84 84) u117 117),Z986,Z986⟩,⟨Z2187,(R Z6064 u28 28),Z2187,Z2187⟩,⟨(R (R Z3118 u116 116) u128 128),Z6895,(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨(R u71 Z321 71),Z4644,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1183,(R (R (R Z5340 u26 26) u90 90) u100 100),Z1183,Z1183⟩,⟨(R u62 Z2364 62),(R (R Z6344 u80 80) u116 116),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3390,Z7047,Z3390,Z3390⟩⟩,⟨⟨Z550,(R Z4878 u76 76),Z550,Z550⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),(R Z5509 u100 100),(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64)⟩,⟨Z2605,Z6652,Z2605,Z2605⟩,⟨Z3619,(R Z7194 u80 80),Z3619,Z3619⟩⟩,⟨⟨(R u71 Z746 71),Z5034,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1871,(R Z5784 u117 117),Z1871,Z1871⟩,⟨Z2868,Z6795,Z2868,Z2868⟩,⟨Z3854,(R Z7408 u80 80),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4263 u26 26) u90 90),(R Z7646 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1073 u117 117),(R Z5217 u91 91),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R u43 Z2247 43),(R Z6130 u28 28),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u126 Z3198 126),Z6925,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4741 u76 76),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u121 Z1279 121),(R (R (R Z5362 u26 26) u90 90) u100 100),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2417,Z6400,Z2417,Z2417⟩,⟨Z3455,(R Z7074 u80 80),Z3455,Z3455⟩⟩,⟨⟨Z623,(R Z4911 u84 84),Z623,Z623⟩,⟨(R u65 Z1694 65),(R (R Z5594 u100 100) u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2660 u116 116),Z6727,(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3708,Z7221,Z3708,Z3708⟩⟩,⟨⟨(R u1 Z814 1),(R Z5068 u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u38 Z1949 38),Z5842,(R u38 Z1949 38),(R u38 Z1949 38)⟩,⟨(R u57 Z2945 57),Z6817,(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨Z3879,(R Z7464 u80 80),Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R (R (R Z191 u76 76) u84 84) u100 100),(R (R (R Z4298 u26 26) u90 90) u117 117),(R Z7748 u28 28),(R (R (R Z191 u76 76) u84 84) u100 100)⟩,⟨Z1108,Z5276,Z1108,Z1108⟩,⟨Z2280,Z6208,Z2280,Z2280⟩,⟨(R u95 Z3256 95),(R Z6957 u116 116),(R u95 Z3256 95),(R u95 Z3256 95)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4782 u76 76),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1471 u30 30) u31 31),(R (R (R Z5399 u26 26) u90 90) u117 117),(R (R Z1471 u30 30) u31 31),(R (R Z1471 u30 30) u31 31)⟩,⟨Z2461,Z6468,Z2461,Z2461⟩,⟨Z3517,Z7107,Z3517,Z3517⟩⟩,⟨⟨Z653,(R (R Z4946 u26 26) u90 90),Z653,Z653⟩,⟨Z1758,(R Z5671 u100 100),Z1758,Z1758⟩,⟨(R Z2688 u56 56),Z6750,(R Z2688 u56 56),(R Z2688 u56 56)⟩,⟨Z3756,Z7268,Z3756,Z3756⟩⟩,⟨⟨Z897,(R (R (R Z5090 u84 84) u91 91) u100 100),Z897,Z897⟩,⟨(R u71 Z2021 71),Z5959,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2961 121),(R Z6840 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩,⟨(R (R (R Z3988 u26 26) u76 76) u90 90),(R Z7499 u116 116),(R (R (R Z3988 u26 26) u76 76) u90 90),(R (R (R Z3988 u26 26) u76 76) u90 90)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4024 u76 76),(R Z7512 u28 28),(R u1 Z6 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z5111 u84 84) u117 117),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u104 (R (R Z2078 u100 100) u102 102) 104),(R Z5972 u80 80),(R u104 (R (R Z2078 u100 100) u102 102) 104),(R u104 (R (R Z2078 u100 100) u102 102) 104)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R (R Z6846 u28 28) u116 116),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4308 u26 26) u90 90),(R Z7755 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1118,Z5292,Z1118,Z1118⟩,⟨(R (R (R Z2293 u76 76) u100 100) u107 107),Z6232,(R (R (R Z2293 u76 76) u100 100) u107 107),(R (R (R Z2293 u76 76) u100 100) u107 107)⟩,⟨Z3319,(R Z6969 u116 116),Z3319,Z3319⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4789 u26 26) u76 76) u90 90),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1481,(R (R Z5406 u26 26) u90 90),Z1481,Z1481⟩,⟨(R (R Z2480 u40 40) u64 64),Z6508,(R (R Z2480 u40 40) u64 64),(R (R Z2480 u40 40) u64 64)⟩,⟨Z3525,(R Z7129 u28 28),Z3525,Z3525⟩⟩,⟨⟨Z665,(R (R Z4954 u91 91) u100 100),Z665,Z665⟩,⟨(R Z1763 u102 102),(R Z5685 u100 100),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2741,Z6756,Z2741,Z2741⟩,⟨Z3763,Z7275,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4104,(R Z7566 u116 116),(R u65 Z29 65)⟩,⟨(R (R Z967 u84 84) u91 91),(R Z5156 u84 84),(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨Z2162,Z6028,Z2162,Z2162⟩,⟨(R u121 Z3045 121),(R Z6883 u116 116),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R Z297 u102 102),(R Z4506 u100 100),Z7827,(R Z297 u102 102)⟩,⟨(R u71 Z1158 71),(R (R (R (R Z5323 u26 26) u90 90) u91 91) u117 117),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2344,(R Z6304 u80 80),Z2344,Z2344⟩,⟨Z3359,Z7024,Z3359,Z3359⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R (R Z4843 u76 76) u100 100),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R u95 Z1589 95),(R (R Z5453 u91 91) u100 100),(R u95 Z1589 95),(R u95 Z1589 95)⟩,⟨Z2560,(R Z6568 u28 28),Z2560,Z2560⟩,⟨Z3591,(R Z7168 u116 116),Z3591,Z3591⟩⟩,⟨⟨Z703,(R (R Z4998 u100 100) u117 117),Z703,Z703⟩,⟨Z1827,(R Z5707 u100 100),Z1827,Z1827⟩,⟨Z2838,(R Z6780 u80 80),Z2838,Z2838⟩,⟨Z3806,Z7337,Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4182 u84 84),(R Z7610 u116 116),(R u65 Z63 65)⟩,⟨Z1024,(R (R (R Z5196 u26 26) u90 90) u100 100),Z1024,Z1024⟩,⟨(R u43 Z2207 43),Z6087,(R u43 Z2207 43),(R u43 Z2207 43)⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z6902 u80 80),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u71 Z327 71),Z4676,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1206 u56 56),(R (R Z5347 u26 26) u90 90),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u126 Z2380 126),Z6360,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3427,(R Z7058 u28 28),Z3427,Z3427⟩⟩,⟨⟨Z559,(R Z4888 u76 76),Z559,Z559⟩,⟨(R u95 Z1637 95),(R Z5530 u100 100),(R u95 Z1637 95),(R u95 Z1637 95)⟩,⟨(R Z2612 u116 116),Z6708,(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3651,Z7203,Z3651,Z3651⟩⟩,⟨⟨Z770,Z5040,Z770,Z770⟩,⟨Z1897,Z5821,Z1897,Z1897⟩,⟨(R (R u120 (R Z2926 u116 116) 120) u128 128),(R Z6804 u116 116),(R (R u120 (R Z2926 u116 116) 120) u128 128),(R (R u120 (R Z2926 u116 116) 120) u128 128)⟩,⟨Z3862,(R Z7419 u80 80),Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4274 u26 26) u90 90),(R Z7683 u116 116),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1079,Z5240,Z1079,Z1079⟩,⟨(R u43 Z2252 43),Z6172,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R u126 Z3207 126),(R (R Z6936 u28 28) u80 80),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R (R Z4747 u76 76) u117 117),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨(R Z1365 u28 28),(R (R (R Z5378 u26 26) u90 90) u117 117),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2435,Z6420,Z2435,Z2435⟩,⟨Z3471,Z7082,Z3471,Z3471⟩⟩,⟨⟨Z631,(R Z4920 u84 84),Z631,Z631⟩,⟨(R u65 Z1703 65),(R Z5613 u117 117),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2665,Z6735,Z2665,Z2665⟩,⟨Z3716,Z7234,Z3716,Z3716⟩⟩,⟨⟨(R u65 Z845 65),(R (R (R Z5074 u26 26) u84 84) u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u7 Z1993 7),Z5855,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2950 121),Z6823,(R u121 Z2950 121),(R u121 Z2950 121)⟩,⟨Z3884,(R Z7471 u80 80),Z3884,Z3884⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4042 u76 76),Z7521,(R u1 Z17 1)⟩,⟨Z919,(R Z5121 u84 84),Z919,Z919⟩,⟨(R u57 (R u43 Z2095 43) 57),Z5988,(R u57 (R u43 Z2095 43) 57),(R u57 (R u43 Z2095 43) 57)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6860,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4352 u91 91),(R (R Z7764 u28 28) u116 116),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1124,Z5301,Z1124,Z1124⟩,⟨Z2310,Z6248,Z2310,Z2310⟩,⟨Z3324,(R Z6980 u116 116),Z3324,Z3324⟩⟩,⟨⟨Z453,(R (R (R Z4794 u26 26) u76 76) u90 90),Z453,Z453⟩,⟨Z1498,(R (R (R Z5413 u26 26) u90 90) u117 117),Z1498,Z1498⟩,⟨(R (R Z2503 u80 80) u128 128),Z6532,(R (R Z2503 u80 80) u128 128),(R (R Z2503 u80 80) u128 128)⟩,⟨Z3534,(R Z7134 u28 28),Z3534,Z3534⟩⟩,⟨⟨(R Z676 u30 30),(R Z4967 u100 100),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨(R u43 Z1770 43),(R (R Z5689 u100 100) u117 117),(R u43 Z1770 43),(R u43 Z1770 43)⟩,⟨(R u62 Z2777 62),Z6761,(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3778,Z7287,Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4123 u84 84),Z7584,(R u65 Z33 65)⟩,⟨Z973,(R Z5171 u84 84),Z973,Z973⟩,⟨Z2173,(R Z6041 u80 80),Z2173,Z2173⟩,⟨Z3071,Z6887,Z3071,Z3071⟩⟩,⟨⟨(R u7 Z314 7),Z4567,Z7831,(R u7 Z314 7)⟩,⟨(R u71 Z1167 71),(R (R (R Z5328 u26 26) u90 90) u100 100),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2348,(R Z6322 u80 80),Z2348,Z2348⟩,⟨Z3376,Z7037,Z3376,Z3376⟩⟩,⟨⟨Z514,(R (R Z4848 u76 76) u100 100),Z514,Z514⟩,⟨(R u95 (R Z1601 u91 91) 95),(R Z5471 u91 91),(R u95 (R Z1601 u91 91) 95),(R u95 (R Z1601 u91 91) 95)⟩,⟨Z2572,(R Z6622 u116 116),Z2572,Z2572⟩,⟨Z3596,(R Z7178 u28 28),Z3596,Z3596⟩⟩,⟨⟨(R u7 Z710 7),Z5014,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1834,Z5766,Z1834,Z1834⟩,⟨(R Z2850 u56 56),(R Z6786 u80 80),(R Z2850 u56 56),(R Z2850 u56 56)⟩,⟨Z3825,Z7373,Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4224,(R Z7621 u116 116),(R u65 Z67 65)⟩,⟨Z1044,(R (R Z5202 u26 26) u90 90),Z1044,Z1044⟩,⟨(R u43 Z2212 43),Z6103,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u126 (R u121 Z3151 121) 126),(R Z6907 u28 28),(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨(R u71 Z331 71),Z4704,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1222,(R (R (R Z5353 u26 26) u90 90) u100 100),Z1222,Z1222⟩,⟨(R u126 Z2393 126),Z6374,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3439,Z7064,Z3439,Z3439⟩⟩,⟨⟨(R Z570 u28 28),(R Z4897 u76 76),(R Z570 u28 28),(R Z570 u28 28)⟩,⟨(R u1 Z1663 1),(R Z5573 u117 117),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2620,(R Z6716 u80 80),Z2620,Z2620⟩,⟨Z3661,Z7208,Z3661,Z3661⟩⟩,⟨⟨Z777,(R Z5053 u117 117),Z777,Z777⟩,⟨(R (R Z1922 u102 102) u117 117),(R Z5828 u117 117),(R (R Z1922 u102 102) u117 117),(R (R Z1922 u102 102) u117 117)⟩,⟨(R u57 Z2937 57),(R Z6808 u28 28),(R u57 Z2937 57),(R u57 Z2937 57)⟩,⟨Z3868,(R (R Z7442 u80 80) u116 116),Z3868,Z3868⟩⟩⟩,⟨⟨⟨Z162,(R (R Z4284 u26 26) u90 90),(R Z7716 u116 116),Z162⟩,⟨(R Z1098 u30 30),(R Z5253 u100 100),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2256,Z6188,Z2256,Z2256⟩,⟨Z3211,(R Z6942 u80 80),Z3211,Z3211⟩⟩,⟨⟨Z387,(R (R (R Z4756 u76 76) u84 84) u100 100),Z387,Z387⟩,⟨(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),(R (R Z5391 u26 26) u90 90),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91)⟩,⟨(R Z2448 u107 107),Z6436,(R Z2448 u107 107),(R Z2448 u107 107)⟩,⟨Z3498,Z7087,Z3498,Z3498⟩⟩,⟨⟨Z644,(R (R (R Z4937 u26 26) u90 90) u91 91),Z644,Z644⟩,⟨(R u38 Z1717 38),(R Z5639 u117 117),(R u38 Z1717 38),(R u38 Z1717 38)⟩,⟨Z2674,Z6741,Z2674,Z2674⟩,⟨Z3733,(R Z7246 u116 116),Z3733,Z3733⟩⟩,⟨⟨(R u65 Z853 65),(R (R (R Z5080 u26 26) u84 84) u90 90),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u104 (R u71 Z2007 71) 104),Z5868,(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨(R u121 Z2954 121),(R Z6829 u28 28),(R u121 Z2954 121),(R u121 Z2954 121)⟩,⟨(R Z3974 u76 76),(R (R Z7484 u80 80) u116 116),(R Z3974 u76 76),(R Z3974 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4059 u26 26) u90 90),(R (R Z7529 u28 28) u116 116),(R u65 Z21 65)⟩,⟨Z935,(R (R Z5133 u84 84) u100 100),Z935,Z935⟩,⟨(R u121 Z2126 121),Z6000,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 (R u43 Z3021 43) 57),Z6866,(R u57 (R u43 Z3021 43) 57),(R u57 (R u43 Z3021 43) 57)⟩⟩,⟨⟨(R u38 Z265 38),Z4391,Z7797,(R u38 Z265 38)⟩,⟨Z1128,(R (R (R Z5313 u26 26) u90 90) u91 91),Z1128,Z1128⟩,⟨Z2320,Z6264,Z2320,Z2320⟩,⟨Z3337,(R Z6994 u28 28),Z3337,Z3337⟩⟩,⟨⟨(R Z466 u26 26),(R (R (R Z4801 u76 76) u91 91) u100 100),(R Z466 u26 26),(R Z466 u26 26)⟩,⟨(R u126 Z1541 126),(R (R Z5431 u91 91) u100 100),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u57 Z2518 57),(R Z6546 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3548,Z7152,Z3548,Z3548⟩⟩,⟨⟨Z684,Z4984,Z684,Z684⟩,⟨(R Z1814 u100 100),(R (R Z5694 u100 100) u117 117),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u62 Z2790 62),Z6767,(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3784,(R (R Z7297 u28 28) u80 80),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4131 u84 84) u91 91),(R Z7590 u28 28),(R u1 Z37 1)⟩,⟨Z980,(R Z5181 u84 84),Z980,Z980⟩,⟨Z2183,Z6056,Z2183,Z2183⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z6891 u28 28),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z318 71),Z4627,(R Z7852 u116 116),(R u71 Z318 71)⟩,⟨(R u71 Z1174 71),(R (R Z5335 u26 26) u90 90),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u62 Z2358 62),(R Z6336 u80 80),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3385,(R Z7043 u28 28),Z3385,Z3385⟩⟩,⟨⟨(R (R (R Z544 u76 76) u91 91) u107 107),(R Z4867 u76 76),(R (R (R Z544 u76 76) u91 91) u107 107),(R (R (R Z544 u76 76) u91 91) u107 107)⟩,⟨(R u95 (R Z1605 u91 91) 95),(R Z5492 u91 91),(R u95 (R Z1605 u91 91) 95),(R u95 (R Z1605 u91 91) 95)⟩,⟨Z2585,(R Z6646 u116 116),Z2585,Z2585⟩,⟨Z3616,(R Z7188 u80 80),Z3616,Z3616⟩⟩,⟨⟨(R u7 Z723 7),Z5020,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1842,Z5773,Z1842,Z1842⟩,⟨(R u120 Z2858 120),(R (R Z6791 u80 80) u116 116),(R u120 Z2858 120),(R u120 Z2858 120)⟩,⟨Z3837,(R Z7403 u80 80),Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z4256 u26 26) u90 90) u91 91),(R Z7633 u28 28),(R u65 Z71 65)⟩,⟨Z1054,(R (R Z5207 u26 26) u90 90),Z1054,Z1054⟩,⟨(R u43 Z2244 43),Z6116,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u62 Z3191 62),Z6920,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u7 Z335 7),(R (R (R Z4735 u26 26) u76 76) u90 90),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1229 u84 84),(R (R (R Z5358 u26 26) u90 90) u100 100),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2404,(R Z6394 u116 116),Z2404,Z2404⟩,⟨Z3451,(R Z7070 u80 80),Z3451,Z3451⟩⟩,⟨⟨Z615,(R Z4904 u84 84),Z615,Z615⟩,⟨(R u1 Z1678 1),(R Z5591 u100 100),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2635,Z6720,Z2635,Z2635⟩,⟨Z3675,Z7216,Z3675,Z3675⟩⟩,⟨⟨Z783,(R Z5063 u84 84),Z783,Z783⟩,⟨(R u38 Z1934 38),(R Z5834 u117 117),(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u57 Z2941 57),Z6814,(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨Z3876,(R (R Z7450 u28 28) u80 80),Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z4292 u26 26) u90 90),(R Z7742 u28 28),(R (R Z188 u76 76) u84 84)⟩,⟨Z1103,Z5269,Z1103,Z1103⟩,⟨Z2260,(R Z6196 u28 28),Z2260,Z2260⟩,⟨(R (R Z3234 u31 31) u64 64),(R Z6949 u28 28),(R (R Z3234 u31 31) u64 64),(R (R Z3234 u31 31) u64 64)⟩⟩,⟨⟨(R u1 Z404 1),(R Z4776 u76 76),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1464,(R (R Z5396 u26 26) u90 90),Z1464,Z1464⟩,⟨(R Z2452 u107 107),Z6448,(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3505,(R Z7097 u28 28),Z3505,Z3505⟩⟩,⟨⟨Z650,(R (R Z4942 u26 26) u90 90),Z650,Z650⟩,⟨(R u38 Z1729 38),(R Z5667 u100 100),(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨Z2681,(R Z6746 u116 116),Z2681,Z2681⟩,⟨Z3739,(R Z7254 u28 28),Z3739,Z3739⟩⟩,⟨⟨Z864,(R (R (R (R Z5084 u26 26) u84 84) u90 90) u117 117),Z864,Z864⟩,⟨(R u71 Z2016 71),Z5956,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2958 121),Z6836,(R u121 Z2958 121),(R u121 Z2958 121)⟩,⟨(R Z3982 u76 76),Z7494,(R Z3982 u76 76),(R Z3982 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4083,(R Z7550 u116 116),(R u65 Z25 65)⟩,⟨Z942,(R Z5150 u84 84),Z942,Z942⟩,⟨Z2151,Z6014,Z2151,Z2151⟩,⟨(R u57 Z3031 57),Z6871,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z290,(R Z4476 u100 100),(R Z7813 u116 116),Z290⟩,⟨(R u7 Z1139 7),(R (R (R Z5319 u26 26) u90 90) u91 91),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2330,(R Z6288 u116 116),Z2330,Z2330⟩,⟨Z3352,(R (R Z6999 u28 28) u116 116),Z3352,Z3352⟩⟩,⟨⟨(R Z488 u76 76),(R Z4836 u76 76),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u95 Z1581 95),(R (R Z5448 u91 91) u100 100),(R u95 Z1581 95),(R u95 Z1581 95)⟩,⟨(R u121 Z2542 121),(R Z6558 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3575,Z7159,Z3575,Z3575⟩⟩,⟨⟨(R Z699 u80 80),(R Z4994 u100 100),(R Z699 u80 80),(R Z699 u80 80)⟩,⟨Z1820,(R Z5700 u100 100),Z1820,Z1820⟩,⟨(R u126 Z2816 126),Z6775,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3800,(R Z7303 u80 80),Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4168 u84 84),(R (R Z7595 u28 28) u116 116),(R u1 Z41 1)⟩,⟨Z989,(R Z5192 u84 84),Z989,Z989⟩,⟨Z2188,Z6073,Z2188,Z2188⟩,⟨(R (R Z3119 u116 116) u128 128),Z6897,(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨(R u71 Z322 71),Z4647,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1193,(R (R Z5342 u26 26) u90 90),Z1193,Z1193⟩,⟨(R u62 (R u38 Z2365 38) 62),(R Z6348 u80 80),(R u62 (R u38 Z2365 38) 62),(R u62 (R u38 Z2365 38) 62)⟩,⟨Z3413,Z7049,Z3413,Z3413⟩⟩,⟨⟨Z551,(R (R Z4879 u76 76) u117 117),Z551,Z551⟩,⟨(R (R (R Z1630 u30 30) u31 31) u64 64),(R Z5522 u100 100),(R (R (R Z1630 u30 30) u31 31) u64 64),(R (R (R Z1630 u30 30) u31 31) u64 64)⟩,⟨(R Z2607 u116 116),Z6661,(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3620,(R Z7195 u80 80),Z3620,Z3620⟩⟩,⟨⟨(R u95 (R u71 Z748 71) 95),Z5035,(R u95 (R u71 Z748 71) 95),(R u95 (R u71 Z748 71) 95)⟩,⟨(R u38 Z1873 38),(R Z5785 u117 117),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R Z2877 u117 117),(R Z6796 u28 28),(R Z2877 u117 117),(R Z2877 u117 117)⟩,⟨Z3858,(R (R Z7409 u80 80) u116 116),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4264 u26 26) u90 90),(R Z7648 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1074 u117 117),(R Z5223 u100 100),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u43 Z2248 43),Z6148,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u126 Z3199 126),Z6926,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4743 u76 76),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u121 Z1280 121),(R (R Z5374 u26 26) u90 90),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2425,Z6404,Z2425,Z2425⟩,⟨Z3456,(R Z7075 u80 80),Z3456,Z3456⟩⟩,⟨⟨Z625,(R Z4913 u84 84),Z625,Z625⟩,⟨(R u65 Z1695 65),(R Z5596 u100 100),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2661 u116 116),(R Z6729 u116 116),(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3710,Z7223,Z3710,Z3710⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z5069 u84 84) u117 117),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R u38 Z1950 38) u40 40),Z5845,(R (R u38 Z1950 38) u40 40),(R (R u38 Z1950 38) u40 40)⟩,⟨(R u57 Z2946 57),Z6818,(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨Z3880,(R Z7465 u80 80),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R (R (R Z192 u76 76) u84 84) u100 100),(R (R (R Z4299 u26 26) u90 90) u117 117),(R Z7750 u28 28),(R (R (R Z192 u76 76) u84 84) u100 100)⟩,⟨Z1112,Z5285,Z1112,Z1112⟩,⟨(R (R Z2289 u100 100) u107 107),Z6212,(R (R Z2289 u100 100) u107 107),(R (R Z2289 u100 100) u107 107)⟩,⟨(R u95 Z3257 95),Z6960,(R u95 Z3257 95),(R u95 Z3257 95)⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R (R Z4784 u26 26) u76 76) u90 90) u91 91),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1472 u30 30),(R (R Z5401 u26 26) u90 90),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R (R Z2475 u40 40) u64 64),Z6472,(R (R Z2475 u40 40) u64 64),(R (R Z2475 u40 40) u64 64)⟩,⟨Z3519,Z7111,Z3519,Z3519⟩⟩,⟨⟨Z654,(R (R Z4947 u26 26) u90 90),Z654,Z654⟩,⟨(R (R Z1759 u100 100) u102 102),(R Z5680 u100 100),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R Z2692 u56 56),Z6751,(R Z2692 u56 56),(R Z2692 u56 56)⟩,⟨Z3758,Z7269,Z3758,Z3758⟩⟩,⟨⟨Z909,(R (R Z5096 u84 84) u91 91),Z909,Z909⟩,⟨(R u71 Z2022 71),Z5960,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2962 121),(R Z6841 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩,⟨(R Z3995 u76 76),(R Z7502 u28 28),(R Z3995 u76 76),(R Z3995 u76 76)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4026 u76 76),Z7515,(R u1 Z7 1)⟩,⟨(R Z915 u90 90),(R Z5113 u84 84),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z2083,Z5976,Z2083,Z2083⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6856,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4311 u26 26) u90 90),(R Z7756 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1119,(R Z5294 u117 117),Z1119,Z1119⟩,⟨(R (R Z2294 u76 76) u100 100),(R Z6236 u80 80),(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,⟨Z3320,(R Z6972 u28 28),Z3320,Z3320⟩⟩,⟨⟨(R u65 Z431 65),(R (R (R Z4791 u26 26) u76 76) u90 90),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u95 Z1484 95),(R (R Z5407 u26 26) u90 90),(R u95 Z1484 95),(R u95 Z1484 95)⟩,⟨(R u104 Z2482 104),Z6512,(R u104 Z2482 104),(R u104 Z2482 104)⟩,⟨Z3528,(R Z7130 u28 28),Z3528,Z3528⟩⟩,⟨⟨Z667,(R Z4959 u91 91),Z667,Z667⟩,⟨(R (R Z1764 u100 100) u102 102),(R Z5686 u100 100),(R (R Z1764 u100 100) u102 102),(R (R Z1764 u100 100) u102 102)⟩,⟨Z2743,Z6757,Z2743,Z2743⟩,⟨Z3773,(R Z7276 u116 116),Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4105 u117 117),(R Z7568 u28 28),(R u65 Z30 65)⟩,⟨(R (R Z968 u84 84) u91 91),(R Z5167 u84 84),(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨Z2163,Z6032,Z2163,Z2163⟩,⟨(R u121 Z3046 121),Z6884,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R Z298 u102 102),(R Z4508 u100 100),(R Z7828 u116 116),(R Z298 u102 102)⟩,⟨(R u71 Z1161 71),(R (R (R Z5325 u26 26) u90 90) u91 91),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2345,(R Z6308 u80 80),Z2345,Z2345⟩,⟨Z3372,(R Z7025 u116 116),Z3372,Z3372⟩⟩,⟨⟨Z493,(R (R Z4844 u76 76) u100 100),Z493,Z493⟩,⟨(R u95 Z1594 95),(R Z5465 u91 91),(R u95 Z1594 95),(R u95 Z1594 95)⟩,⟨Z2561,Z6602,Z2561,Z2561⟩,⟨Z3593,Z7169,Z3593,Z3593⟩⟩,⟨⟨(R Z704 u80 80),(R Z5000 u100 100),(R Z704 u80 80),(R Z704 u80 80)⟩,⟨Z1828,Z5761,Z1828,Z1828⟩,⟨Z2839,(R Z6782 u80 80),Z2839,Z2839⟩,⟨Z3808,Z7346,Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4184 u84 84),Z7614,(R u65 Z64 65)⟩,⟨Z1025,(R (R Z5198 u26 26) u90 90),Z1025,Z1025⟩,⟨(R u43 Z2208 43),Z6089,(R u43 Z2208 43),(R u43 Z2208 43)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6903,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4679 u117 117),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1207 u56 56),(R (R (R Z5348 u26 26) u90 90) u117 117),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R u126 Z2384 126),(R Z6362 u28 28),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3428,Z7060,Z3428,Z3428⟩⟩,⟨⟨Z561,(R (R Z4890 u76 76) u117 117),Z561,Z561⟩,⟨Z1643,Z5561,Z1643,Z1643⟩,⟨Z2613,Z6713,Z2613,Z2613⟩,⟨Z3652,Z7204,Z3652,Z3652⟩⟩,⟨⟨Z771,Z5041,Z771,Z771⟩,⟨(R Z1919 u102 102),Z5822,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u57 Z2933 57),Z6805,(R u57 Z2933 57),(R u57 Z2933 57)⟩,⟨Z3863,(R (R Z7421 u80 80) u116 116),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4275 u26 26) u90 90),(R Z7691 u28 28),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1082,Z5242,Z1082,Z1082⟩,⟨Z2253,(R Z6176 u80 80),Z2253,Z2253⟩,⟨(R u126 Z3208 126),(R Z6938 u80 80),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4749 u76 76),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),(R (R Z5380 u26 26) u90 90),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91)⟩,⟨Z2437,Z6422,Z2437,Z2437⟩,⟨Z3472,Z7083,Z3472,Z3472⟩⟩,⟨⟨Z632,(R (R Z4921 u26 26) u90 90),Z632,Z632⟩,⟨(R u65 Z1704 65),Z5615,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2668,Z6737,Z2668,Z2668⟩,⟨Z3718,Z7240,Z3718,Z3718⟩⟩,⟨⟨(R u65 Z847 65),(R (R (R Z5075 u26 26) u84 84) u90 90),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u7 Z1995 7),(R Z5858 u117 117),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2951 121),Z6825,(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨Z3885,(R (R Z7472 u80 80) u116 116),Z3885,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4046 u76 76),(R Z7523 u28 28),(R u1 Z18 1)⟩,⟨Z922,(R (R Z5128 u84 84) u100 100),Z922,Z922⟩,⟨(R u121 Z2115 121),(R Z5990 u28 28),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3018,(R Z6861 u116 116),Z3018,Z3018⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4364 u91 91),(R Z7765 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1125,Z5305,Z1125,Z1125⟩,⟨Z2316,Z6252,Z2316,Z2316⟩,⟨Z3325,(R Z6982 u28 28),Z3325,Z3325⟩⟩,⟨⟨(R Z461 u26 26),(R (R (R (R Z4795 u26 26) u76 76) u90 90) u117 117),(R Z461 u26 26),(R Z461 u26 26)⟩,⟨(R u126 Z1530 126),(R (R (R Z5414 u26 26) u90 90) u117 117),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2507,(R Z6538 u28 28),Z2507,Z2507⟩,⟨Z3545,(R (R Z7135 u28 28) u116 116),Z3545,Z3545⟩⟩,⟨⟨(R Z677 u30 30),Z4973,(R Z677 u30 30),(R Z677 u30 30)⟩,⟨(R u43 Z1773 43),(R Z5691 u100 100),(R u43 Z1773 43),(R u43 Z1773 43)⟩,⟨(R u62 (R u38 Z2780 38) 62),(R Z6762 u116 116),(R u62 (R u38 Z2780 38) 62),(R u62 (R u38 Z2780 38) 62)⟩,⟨Z3780,(R Z7288 u116 116),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4124 u84 84),Z7585,(R u65 Z34 65)⟩,⟨Z974,(R Z5176 u84 84),Z974,Z974⟩,⟨Z2175,(R Z6044 u80 80),Z2175,Z2175⟩,⟨Z3079,Z6888,Z3079,Z3079⟩⟩,⟨⟨(R u7 Z315 7),(R Z4575 u117 117),(R Z7838 u116 116),(R u7 Z315 7)⟩,⟨(R u95 (R u71 Z1169 71) 95),(R (R Z5332 u26 26) u90 90),(R u95 (R u71 Z1169 71) 95),(R u95 (R u71 Z1169 71) 95)⟩,⟨(R u62 Z2351 62),(R Z6324 u80 80),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3378,(R Z7038 u80 80),Z3378,Z3378⟩⟩,⟨⟨(R (R Z540 u76 76) u91 91),(R Z4860 u76 76),(R (R Z540 u76 76) u91 91),(R (R Z540 u76 76) u91 91)⟩,⟨(R u95 (R Z1602 u91 91) 95),(R (R Z5484 u91 91) u117 117),(R u95 (R Z1602 u91 91) 95),(R u95 (R Z1602 u91 91) 95)⟩,⟨Z2576,Z6632,Z2576,Z2576⟩,⟨Z3613,Z7181,Z3613,Z3613⟩⟩,⟨⟨(R u7 Z714 7),Z5015,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1838,Z5768,Z1838,Z1838⟩,⟨Z2851,(R Z6787 u80 80),Z2851,Z2851⟩,⟨Z3830,(R Z7393 u116 116),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4227,Z7627,(R u65 Z68 65)⟩,⟨Z1046,(R (R Z5203 u26 26) u90 90),Z1046,Z1046⟩,⟨(R u43 Z2213 43),Z6107,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6910,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4716 u117 117),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u120 Z1223 120),(R (R (R Z5355 u26 26) u90 90) u100 100),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R Z2396 u102 102),Z6376,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3441,Z7065,Z3441,Z3441⟩⟩,⟨⟨(R Z571 u28 28),(R (R Z4899 u76 76) u117 117),(R Z571 u28 28),(R Z571 u28 28)⟩,⟨(R u1 Z1666 1),Z5586,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2623,Z6717,Z2623,Z2623⟩,⟨Z3663,Z7209,Z3663,Z3663⟩⟩,⟨⟨Z779,(R (R (R Z5057 u26 26) u84 84) u90 90),Z779,Z779⟩,⟨(R Z1923 u117 117),Z5830,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u57 Z2938 57),Z6810,(R u57 Z2938 57),(R u57 Z2938 57)⟩,⟨Z3873,(R (R Z7446 u28 28) u80 80),Z3873,Z3873⟩⟩⟩,⟨⟨⟨Z163,(R (R Z4287 u26 26) u90 90),(R Z7728 u116 116),Z163⟩,⟨(R Z1100 u30 30),(R (R Z5254 u100 100) u117 117),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z2257,Z6192,Z2257,Z2257⟩,⟨Z3228,(R Z6943 u80 80),Z3228,Z3228⟩⟩,⟨⟨(R u1 Z389 1),(R (R (R Z4768 u26 26) u76 76) u90 90),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u91 91),(R (R Z5392 u26 26) u90 90),(R (R (R Z1445 u76 76) u84 84) u91 91),(R (R (R Z1445 u76 76) u84 84) u91 91)⟩,⟨(R Z2449 u107 107),Z6440,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3500,Z7088,Z3500,Z3500⟩⟩,⟨⟨Z646,(R (R Z4938 u26 26) u90 90),Z646,Z646⟩,⟨(R u38 Z1723 38),(R Z5664 u100 100),(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨Z2675,Z6742,Z2675,Z2675⟩,⟨Z3735,(R Z7250 u28 28),Z3735,Z3735⟩⟩,⟨⟨(R u65 Z854 65),(R (R (R Z5081 u26 26) u84 84) u90 90),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u104 (R u71 Z2010 71) 104),(R Z5871 u117 117),(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨(R u121 Z2955 121),Z6831,(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨(R (R Z3978 u76 76) u84 84),(R (R Z7486 u80 80) u116 116),(R (R Z3978 u76 76) u84 84),(R (R Z3978 u76 76) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4060 u26 26) u90 90),(R Z7530 u28 28),(R u65 Z22 65)⟩,⟨Z938,(R (R Z5136 u84 84) u100 100),Z938,Z938⟩,⟨(R u121 Z2128 121),Z6002,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3022 57),(R Z6867 u116 116),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u38 Z267 38),Z4416,Z7799,(R u38 Z267 38)⟩,⟨Z1129,(R (R (R Z5314 u26 26) u90 90) u91 91),Z1129,Z1129⟩,⟨Z2323,Z6268,Z2323,Z2323⟩,⟨Z3339,(R Z6995 u28 28),Z3339,Z3339⟩⟩,⟨⟨Z473,(R (R Z4814 u76 76) u100 100),Z473,Z473⟩,⟨(R u126 Z1542 126),(R (R Z5444 u91 91) u100 100),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2530,(R Z6548 u28 28),Z2530,Z2530⟩,⟨Z3550,Z7154,Z3550,Z3550⟩⟩,⟨⟨Z685,(R Z4987 u117 117),Z685,Z685⟩,⟨(R (R Z1815 u100 100) u107 107),(R Z5696 u100 100),(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨(R u62 (R u38 Z2792 38) 62),Z6768,(R u62 (R u38 Z2792 38) 62),(R u62 (R u38 Z2792 38) 62)⟩,⟨Z3787,(R Z7299 u80 80),Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4132 u84 84) u91 91),(R Z7591 u28 28),(R u1 Z38 1)⟩,⟨Z982,(R Z5185 u84 84),Z982,Z982⟩,⟨Z2185,Z6060,Z2185,Z2185⟩,⟨(R (R Z3097 u28 28) u64 64),Z6893,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4634 u117 117),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u95 (R u71 Z1175 71) 95),(R (R (R Z5336 u26 26) u90 90) u117 117),(R u95 (R u71 Z1175 71) 95),(R u95 (R u71 Z1175 71) 95)⟩,⟨(R u62 Z2360 62),(R Z6337 u80 80),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3386,Z7045,Z3386,Z3386⟩⟩,⟨⟨Z547,(R Z4876 u76 76),Z547,Z547⟩,⟨Z1606,(R Z5494 u91 91),Z1606,Z1606⟩,⟨Z2586,(R Z6647 u116 116),Z2586,Z2586⟩,⟨Z3617,(R Z7191 u80 80),Z3617,Z3617⟩⟩,⟨⟨(R u71 Z742 71),Z5030,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1843 u40 40),Z5777,(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨(R u120 Z2859 120),Z6793,(R u120 Z2859 120),(R u120 Z2859 120)⟩,⟨Z3839,(R Z7404 u80 80),Z3839,Z3839⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4259 u26 26) u90 90),Z7639,Z88⟩,⟨Z1070,(R (R Z5210 u91 91) u100 100),Z1070,Z1070⟩,⟨(R u43 Z2245 43),Z6120,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),(R Z6922 u28 28),(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4736 u76 76) u91 91),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1235,(R (R (R (R Z5359 u26 26) u90 90) u100 100) u117 117),Z1235,Z1235⟩,⟨(R u43 Z2407 43),(R Z6396 u116 116),(R u43 Z2407 43),(R u43 Z2407 43)⟩,⟨Z3452,(R Z7071 u80 80),Z3452,Z3452⟩⟩,⟨⟨Z620,(R (R (R Z4905 u26 26) u84 84) u90 90),Z620,Z620⟩,⟨(R u65 Z1689 65),(R Z5592 u100 100),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2637,Z6724,Z2637,Z2637⟩,⟨Z3677,(R Z7217 u28 28),Z3677,Z3677⟩⟩,⟨⟨Z784,(R Z5065 u84 84),Z784,Z784⟩,⟨(R (R u38 Z1945 38) u40 40),Z5837,(R (R u38 Z1945 38) u40 40),(R (R u38 Z1945 38) u40 40)⟩,⟨(R u57 Z2942 57),Z6815,(R u57 Z2942 57),(R u57 Z2942 57)⟩,⟨Z3877,(R (R (R Z7451 u28 28) u80 80) u116 116),Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R (R Z4295 u26 26) u90 90),(R Z7744 u28 28),(R (R Z189 u76 76) u100 100)⟩,⟨Z1105,(R Z5273 u117 117),Z1105,Z1105⟩,⟨Z2261,Z6202,Z2261,Z2261⟩,⟨Z3254,Z6952,Z3254,Z3254⟩⟩,⟨⟨(R u65 Z415 65),(R Z4778 u76 76),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1469 u30 30) u31 31),(R (R Z5397 u26 26) u90 90),(R (R Z1469 u30 30) u31 31),(R (R Z1469 u30 30) u31 31)⟩,⟨(R Z2453 u107 107),Z6452,(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3506,Z7101,Z3506,Z3506⟩⟩,⟨⟨Z651,(R (R Z4944 u26 26) u90 90),Z651,Z651⟩,⟨(R u38 Z1730 38),(R (R Z5668 u100 100) u117 117),(R u38 Z1730 38),(R u38 Z1730 38)⟩,⟨Z2682,Z6748,Z2682,Z2682⟩,⟨Z3741,(R (R Z7255 u28 28) u116 116),Z3741,Z3741⟩⟩,⟨⟨Z877,(R (R (R Z5086 u26 26) u84 84) u90 90),Z877,Z877⟩,⟨(R u71 Z2018 71),Z5957,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2959 121),(R Z6837 u116 116),(R u121 Z2959 121),(R u121 Z2959 121)⟩,⟨(R Z3983 u76 76),Z7495,(R Z3983 u76 76),(R Z3983 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4084,Z7561,(R u65 Z26 65)⟩,⟨Z943,(R Z5151 u84 84),Z943,Z943⟩,⟨Z2157,Z6016,Z2157,Z2157⟩,⟨(R u57 (R u43 Z3032 43) 57),Z6878,(R u57 (R u43 Z3032 43) 57),(R u57 (R u43 Z3032 43) 57)⟩⟩,⟨⟨Z294,(R Z4489 u100 100),Z7814,Z294⟩,⟨(R u7 Z1141 7),(R (R (R Z5320 u26 26) u90 90) u91 91),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2334,Z6292,Z2334,Z2334⟩,⟨Z3353,Z7009,Z3353,Z3353⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R (R Z4839 u76 76) u100 100),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R u95 Z1582 95),(R (R Z5449 u91 91) u100 100),(R u95 Z1582 95),(R u95 Z1582 95)⟩,⟨(R u121 Z2547 121),(R Z6560 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3578,Z7160,Z3578,Z3578⟩⟩,⟨⟨(R Z700 u80 80),(R Z4995 u100 100),(R Z700 u80 80),(R Z700 u80 80)⟩,⟨Z1821,(R Z5701 u100 100),Z1821,Z1821⟩,⟨Z2825,Z6776,Z2825,Z2825⟩,⟨Z3801,Z7313,Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4170 u84 84),(R Z7596 u28 28),(R u1 Z43 1)⟩,⟨(R Z992 u28 28),(R (R (R Z5193 u26 26) u90 90) u91 91),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R u43 Z2194 43),Z6074,(R u43 Z2194 43),(R u43 Z2194 43)⟩,⟨(R Z3120 u128 128),Z6898,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u71 Z324 71),Z4651,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1194,(R (R Z5344 u26 26) u90 90),Z1194,Z1194⟩,⟨(R u62 Z2367 62),Z6350,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3415,Z7050,Z3415,Z3415⟩⟩,⟨⟨Z553,(R Z4881 u76 76),Z553,Z553⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5524 u100 100),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R Z2608 u116 116),Z6664,(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3642,(R Z7198 u80 80),Z3642,Z3642⟩⟩,⟨⟨(R u71 Z749 71),Z5036,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u38 Z1876 38),Z5788,(R u38 Z1876 38),(R u38 Z1876 38)⟩,⟨(R u120 (R u104 Z2907 104) 120),Z6798,(R u120 (R u104 Z2907 104) 120),(R u120 (R u104 Z2907 104) 120)⟩,⟨Z3859,(R Z7412 u80 80),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z4266 u26 26) u90 90) u100 100),Z7663,(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1075 u117 117),Z5230,(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R u43 Z2249 43),Z6155,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u126 Z3204 126),Z6928,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4744 u76 76),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R Z1282 u90 90) u91 91),(R (R Z5375 u26 26) u90 90),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨Z2429,Z6408,Z2429,Z2429⟩,⟨Z3458,(R Z7076 u80 80),Z3458,Z3458⟩⟩,⟨⟨Z626,(R Z4914 u84 84),Z626,Z626⟩,⟨(R u65 Z1698 65),(R Z5597 u100 100),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2662 u116 116),Z6731,(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3712,(R Z7225 u116 116),Z3712,Z3712⟩⟩,⟨⟨(R u1 Z823 1),(R Z5071 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1977,Z5846,Z1977,Z1977⟩,⟨(R u57 Z2947 57),(R Z6819 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨Z3881,(R (R Z7466 u80 80) u116 116),Z3881,Z3881⟩⟩⟩,⟨⟨⟨Z194,(R (R (R Z4300 u26 26) u90 90) u117 117),(R Z7751 u28 28),Z194⟩,⟨Z1113,Z5287,Z1113,Z1113⟩,⟨(R (R (R Z2290 u76 76) u100 100) u107 107),Z6220,(R (R (R Z2290 u76 76) u100 100) u107 107),(R (R (R Z2290 u76 76) u100 100) u107 107)⟩,⟨(R Z3258 u128 128),(R Z6961 u28 28),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R Z4785 u26 26) u76 76) u90 90),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u95 Z1475 95),(R (R Z5402 u26 26) u90 90),(R u95 Z1475 95),(R u95 Z1475 95)⟩,⟨(R Z2477 u64 64),Z6484,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3521,Z7121,Z3521,Z3521⟩⟩,⟨⟨Z656,(R (R (R Z4948 u26 26) u90 90) u117 117),Z656,Z656⟩,⟨(R (R Z1760 u100 100) u102 102),(R Z5681 u100 100),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨Z2731,Z6752,Z2731,Z2731⟩,⟨Z3759,(R Z7270 u116 116),Z3759,Z3759⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z5103 u84 84) u100 100),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u71 Z2023 71),Z5962,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2963 121),(R Z6842 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩,⟨(R (R Z4002 u76 76) u100 100),Z7506,(R (R Z4002 u76 76) u100 100),(R (R Z4002 u76 76) u100 100)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33801 ok33801)
