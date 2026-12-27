import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s38223 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391859) (lf 972870989006962730) (lf 57349)) (node (lf 94569074278532) (lf 123156845461548) (lf 94569074278532) (lf 94569074278532)) (node (lf 99135754527527676485877828) (lf 134699301470216) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15973761194) (lf 828743704692031500) (lf 15973761194) (lf 15973761194))) (node (node (lf 352267) (lf 123156846174252) (lf 7969903258232626429990) (lf 352267)) (node (lf 3154468903) (lf 136347495383092) (lf 3154468903) (lf 3154468903)) (node (lf 14295916739) (lf 134701584252970) (lf 14295916739) (lf 14295916739)) (node (lf 1693419988264583256) (lf 7453160227091591118868) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1812127763) (lf 105558888153099) (lf 111063023091786) (lf 1812127763)) (node (lf 9076653869361651925158) (lf 9150539923744552026166) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 122610245066907) (lf 6272523563778688778248) (lf 122610245066907) (lf 122610245066907)) (node (lf 3195163) (lf 747687708163620886) (lf 3195163) (lf 3195163))) (node (node (lf 981870491076804746) (lf 9150359765465805717532) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 15235342531) (lf 8412697187890150195264) (lf 15235342531) (lf 15235342531)) (node (lf 128108474425541) (lf 1044925282631090184) (lf 128108474425541) (lf 128108474425541)) (node (lf 3195205) (lf 7305766421785276301338) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1335429) (lf 3391869) (lf 127555698196584) (lf 1335429)) (node (lf 1035923583015338118) (lf 123156845510700) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1044953874296242312) (lf 1103466580496564236) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 1949928) (lf 7231817308207136849932) (lf 1949928) (lf 1949928))) (node (node (lf 95118293049477) (lf 125351036878855) (lf 909820588586516522) (lf 95118293049477)) (node (lf 1450033) (lf 116554004594740) (lf 1450033) (lf 1450033)) (node (lf 121510330785989) (lf 1103492970520854566) (lf 121510330785989) (lf 121510330785989)) (node (lf 1810621) (lf 81369229426708) (lf 1810621) (lf 1810621))) (node (node (lf 46732801187861) (lf 109956934729735) (lf 7969876249829001691198) (lf 46732801187861)) (node (lf 12953559213) (lf 105558888153146) (lf 12953559213) (lf 12953559213)) (node (lf 1843421) (lf 7231790284410349322248) (lf 1843421) (lf 1843421)) (node (lf 3260711) (lf 891813891356016662) (lf 3260711) (lf 3260711))) (node (node (lf 121506572181645) (lf 8412535038512355262492) (lf 121506572181645) (lf 121506572181645)) (node (lf 15369576645) (lf 123158724788296) (lf 15369576645) (lf 15369576645)) (node (lf 108203214782563847118569510) (lf 7231916385199915925512) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3260747) (lf 93469494558752) (lf 3260747) (lf 3260747)))) (node (node (node (lf 4630585349) (lf 85765396856843) (lf 127554355527760) (lf 4630585349)) (node (lf 10994520702001000833034) (lf 9150485875051465343020) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 14765605004) (lf 1103473178103300116) (lf 14765605004) (lf 14765605004)) (node (lf 2023651) (lf 855774098549620748) (lf 2023651) (lf 2023651))) (node (node (lf 1187975) (lf 123157516566539) (lf 7969876242132420296752) (lf 1187975)) (node (lf 3557187603) (lf 126458870415412) (lf 3557187603) (lf 3557187603)) (node (lf 52232641372183) (lf 134703463465030) (lf 52232641372183) (lf 52232641372183)) (node (lf 3350935) (lf 882806691967041556) (lf 3350935) (lf 3350935))) (node (node (lf 10671546515) (lf 15033090059) (lf 8191246189211708604484) (lf 10671546515)) (node (lf 105565935550638) (lf 1117009263874179130) (lf 105565935550638) (lf 105565935550638)) (node (lf 123160269373598) (lf 675614716265152520) (lf 123160269373598) (lf 123160269373598)) (node (lf 3522861) (lf 747682203089240090) (lf 3522861) (lf 3522861))) (node (node (lf 6375596055) (lf 8486367050803601473564) (lf 6375596055) (lf 6375596055)) (node (lf 56630687948871) (lf 1117009263874195540) (lf 56630687948871) (lf 56630687948871)) (node (lf 9076870068535266394278) (lf 8191210127429340741640) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3408215) (lf 111063023042592) (lf 3408215) (lf 3408215)))) (node (node (node (lf 188423) (lf 94561490010123) (lf 999900283486847014) (lf 188423)) (node (lf 95119232770189) (lf 864791188308672564) (lf 95119232770189) (lf 95119232770189)) (node (lf 16040714443) (lf 134700241387542) (lf 16040714443) (lf 16040714443)) (node (lf 8121147495) (lf 7453340366678639755276) (lf 8121147495) (lf 8121147495))) (node (node (lf 2214731789) (lf 15033491514) (lf 972881985465417790) (lf 2214731789)) (node (lf 11437512784544503578662) (lf 8043645207327418089526) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 14564368585) (lf 1103503967784779846) (lf 14564368585) (lf 14564368585)) (node (lf 3162383) (lf 909808493958610964) (lf 3162383) (lf 3162383))) (node (node (lf 118759605059732) (lf 136354475212811) (lf 1071967769371213898) (lf 118759605059732)) (node (lf 106115624304816) (lf 8043681241621995257920) (lf 106115624304816) (lf 106115624304816)) (node (lf 15369789603) (lf 101164196823048) (lf 15369789603) (lf 15369789603)) (node (lf 3391803) (lf 828753601236353050) (lf 3391803) (lf 3391803))) (node (node (lf 3422871587) (lf 1008926173768138780) (lf 3422871587) (lf 3422871587)) (node (lf 48933703852103) (lf 1035953265466703958) (lf 48933703852103) (lf 48933703852103)) (node (lf 15638257893) (lf 8560199052099731406856) (lf 15638257893) (lf 15638257893)) (node (lf 3424613) (lf 999910174259494944) (lf 3424613) (lf 3424613))))) (node (node (node (node (lf 548869) (lf 3539315) (lf 891809494249029680) (lf 548869)) (node (lf 1026915284114751620) (lf 7084369473998944649260) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 110514274869385) (lf 1103478674856214536) (lf 110514274869385) (lf 110514274869385)) (node (lf 200118431940652) (lf 7453151215494289850380) (lf 200118431940652) (lf 200118431940652))) (node (node (lf 1400971) (lf 3892740107) (lf 972868784883367974) (lf 1400971)) (node (lf 7449468967) (lf 981890277923356724) (lf 7449468967) (lf 7449468967)) (node (lf 981901281160872082) (lf 134703329083460) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 136904835801273) (lf 828747003763834900) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 12013707411) (lf 123158188318784) (lf 1071967774337515594) (lf 12013707411)) (node (lf 9076653868811560468630) (lf 1116992771199778870) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 999920078253801626) (lf 7231754255613330292744) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3391773) (lf 909817294749253654) (lf 3391773) (lf 3391773))) (node (node (lf 18143888236557) (lf 954848888547082268) (lf 18143888236557) (lf 18143888236557)) (node (lf 55530236715075) (lf 1035951072483262528) (lf 55530236715075) (lf 55530236715075)) (node (lf 1099005867797004484) (lf 7010510420318724866056) (lf 1099005867797004484) (lf 1099005867797004484)) (node (lf 3162439) (lf 8191210137324945391642) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1335431) (lf 3506557) (lf 104464611147838) (lf 1335431)) (node (lf 3288653833) (lf 7379562415175108132908) (lf 3288653833) (lf 3288653833)) (node (lf 14698537163) (lf 1103475376589717516) (lf 14698537163) (lf 14698537163)) (node (lf 1900720) (lf 7969687071156861091852) (lf 1900720) (lf 1900720))) (node (node (lf 6346382602072256233604) (lf 136347495333895) (lf 8781559999676346351658) (lf 6346382602072256233604)) (node (lf 4362477585) (lf 1035944469373550644) (lf 4362477585) (lf 4362477585)) (node (lf 121510330671253) (lf 134702523826218) (lf 121510330671253) (lf 121510330671253)) (node (lf 210014640652350) (lf 891802896105521172) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 14295408787) (lf 1035937874518523976) (lf 8191246185913173721150) (lf 14295408787)) (node (lf 1564735) (lf 1035933474257109050) (lf 1564735) (lf 1564735)) (node (lf 1810589) (lf 7969660047360073564168) (lf 1810589) (lf 1810589)) (node (lf 3522857) (lf 1044936278686892054) (lf 3522857) (lf 3522857))) (node (node (lf 990895282651873420) (lf 900805692213379100) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 15369674949) (lf 1008926176720928840) (lf 15369674949) (lf 15369674949)) (node (lf 135805726957799) (lf 882806691161735176) (lf 135805726957799) (lf 135805726957799)) (node (lf 3211601) (lf 111061680865312) (lf 3211601) (lf 3211601)))) (node (node (node (lf 9463472261) (lf 864776894657298443) (lf 828755801064947750) (lf 9463472261)) (node (lf 1417261) (lf 123156845740076) (lf 1417261) (lf 1417261)) (node (lf 5436465227) (lf 1103490770289606676) (lf 5436465227) (lf 5436465227)) (node (lf 1859763) (lf 972867688861466636) (lf 1859763) (lf 1859763))) (node (node (lf 1302667) (lf 1116992772475125814) (lf 8560181059691454447664) (lf 1302667)) (node (lf 3959840787) (lf 1117019159478976564) (lf 3959840787) (lf 3959840787)) (node (lf 103367511405016791359471638) (lf 134705074077790) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3383707) (lf 999900282278887444) (lf 3383707) (lf 3383707))) (node (node (lf 10134659209) (lf 136347495612427) (lf 1044942872669454404) (lf 10134659209)) (node (lf 105015575691422) (lf 136347495612474) (lf 105015575691422) (lf 105015575691422)) (node (lf 123710025212121) (lf 693629111553441800) (lf 123710025212121) (lf 123710025212121)) (node (lf 3375413) (lf 891797393312579610) (lf 3375413) (lf 3375413))) (node (node (lf 14966579355) (lf 8043681221830785957916) (lf 14966579355) (lf 14966579355)) (node (lf 98531217821735768159698950) (lf 1026943874570682452) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 9076870067985174806694) (lf 882780299124572168) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3277145) (lf 104458973855776) (lf 3277145) (lf 3277145)))) (node (node (node (lf 1237127) (lf 94561892663307) (lf 7453340380972290916390) (lf 1237127)) (node (lf 103915728511117) (lf 981884780365135924) (lf 103915728511117) (lf 103915728511117)) (node (lf 1071978770998051014) (lf 134700509429786) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 974935) (lf 7969876222341210996748) (lf 974935) (lf 974935))) (node (node (lf 3288473609) (lf 125351036928011) (lf 909834889216999492) (lf 3288473609)) (node (lf 101717107957927) (lf 9150449851752004452406) (lf 101717107957927) (lf 101717107957927)) (node (lf 16711950553) (lf 134705073340496) (lf 16711950553) (lf 16711950553)) (node (lf 3293455) (lf 1044916484390387732) (lf 3293455) (lf 3293455))) (node (node (lf 50031738724379) (lf 1117018059967332363) (lf 50031738724379) (lf 50031738724379)) (node (lf 4765294659) (lf 954868679890862144) (lf 4765294659) (lf 4765294659)) (node (lf 1859779) (lf 74772159660040) (lf 1859779) (lf 1859779)) (node (lf 3522875) (lf 8191102050933888303130) (lf 3522875) (lf 3522875))) (node (node (lf 11208532131) (lf 1035951070067343388) (lf 11208532131) (lf 11208532131)) (node (lf 48933166964745) (lf 1117015867520909402) (lf 48933166964745) (lf 48933166964745)) (node (lf 15638257865) (lf 1044909887320621064) (lf 15638257865) (lf 15638257865)) (node (lf 3359079) (lf 792724804888559654) (lf 3359079) (lf 3359079))))) (node (node (node (node (lf 286731) (lf 3424633) (lf 1044931881579905072) (lf 286731)) (node (lf 6912532515) (lf 8412535047308448284716) (lf 6912532515) (lf 6912532515)) (node (lf 128107668906181) (lf 1103490769484300296) (lf 128107668906181) (lf 128107668906181)) (node (lf 1648378493358686254) (lf 8559955859918876213260) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 80999653353768227677749252) (lf 109955995041803) (lf 7010555475006696325162) (lf 80999653353768227677749252)) (node (lf 12819243183) (lf 1116998268757737524) (lf 12819243183) (lf 12819243183)) (node (lf 48933972254741) (lf 134704671260760) (lf 48933972254741) (lf 48933972254741)) (node (lf 9187586568371679461560) (lf 693635711844433940) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 14161207443) (lf 1026926274868150283) (lf 130854232637520) (lf 14161207443)) (node (lf 16711688377) (lf 9150566945342316298294) (lf 16711688377) (lf 16711688377)) (node (lf 6241869909) (lf 8559919828922833928200) (lf 6241869909) (lf 6241869909)) (node (lf 3211553) (lf 7010510428015306260502) (lf 3211553) (lf 3211553))) (node (node (lf 51129505521685) (lf 1035913683047710748) (lf 51129505521685) (lf 51129505521685)) (node (lf 55531042021381) (lf 9150620994035402981440) (lf 55531042021381) (lf 55531042021381)) (node (lf 1892455) (lf 747672310303211528) (lf 1892455) (lf 1892455)) (node (lf 3293511) (lf 891797393983979546) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1597579) (lf 3408255) (lf 107763146031172) (lf 1597579)) (node (lf 162734700625958) (lf 1008911881190506540) (lf 162734700625958) (lf 162734700625958)) (node (lf 1794251) (lf 134699570298892) (lf 1794251) (lf 1794251)) (node (lf 811091) (lf 855760899175350284) (lf 811091) (lf 811091))) (node (node (lf 647185) (lf 100064886734902) (lf 101166881570864) (lf 647185)) (node (lf 106114751766673) (lf 125351037157428) (lf 106114751766673) (lf 106114751766673)) (node (lf 9003002018649834291348) (lf 134702523875376) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3162371) (lf 7305658332095684329492) (lf 3162371) (lf 3162371))) (node (node (lf 14295408773) (lf 116557292945492) (lf 8560199081786545356862) (lf 14295408773)) (node (lf 4362592311) (lf 981894675969933370) (lf 4362592311) (lf 4362592311)) (node (lf 6376087631) (lf 5682272789415183171592) (lf 6376087631) (lf 6376087631)) (node (lf 3260715) (lf 8191210135125922136086) (lf 3260715) (lf 3260715))) (node (node (lf 2214846491) (lf 1035913683047759900) (lf 2214846491) (lf 2214846491)) (node (lf 1630279) (lf 1035951073020133448) (lf 1630279) (lf 1630279)) (node (lf 135805324288167) (lf 972878683709308936) (lf 135805324288167) (lf 135805324288167)) (node (lf 3342673) (lf 891803990382395424) (lf 3342673) (lf 3342673)))) (node (node (node (lf 10000375941) (lf 981870489734168604) (lf 828759099599880230) (lf 10000375941)) (node (lf 1351106279510458380) (lf 8412697176895033917484) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 5302214727) (lf 1103509461987557396) (lf 5302214727) (lf 5302214727)) (node (lf 958565) (lf 7453250294686092181516) (lf 958565) (lf 958565))) (node (node (lf 1433735) (lf 109960223064122) (lf 8560199074089963962416) (lf 1433735)) (node (lf 169332575739954) (lf 981884780365168694) (lf 169332575739954) (lf 169332575739954)) (node (lf 66526426882121) (lf 1103503967247908926) (lf 66526426882121) (lf 66526426882121)) (node (lf 3260681) (lf 882786896194338836) (lf 3260681) (lf 3260681))) (node (node (lf 14563860617) (lf 1117012562409111563) (lf 999907975236288582) (lf 14563860617)) (node (lf 175926223028256) (lf 125359358771258) (lf 175926223028256) (lf 175926223028256)) (node (lf 15101313240) (lf 828747002958528520) (lf 15101313240) (lf 15101313240)) (node (lf 3506485) (lf 747687708432056346) (lf 3506485) (lf 3506485))) (node (node (lf 999903581552459926) (lf 954848888681562140) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1035937878814244998) (lf 9150611997831264501844) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7047274597) (lf 8781532959386884407304) (lf 7047274597) (lf 7047274597)) (node (lf 3490139) (lf 107757508788256) (lf 3490139) (lf 3490139)))) (node (node (node (lf 4899086345) (lf 900814488306286603) (lf 7305793449980110340134) (lf 4899086345)) (node (lf 846773498580123788) (lf 1116992771199516724) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 1513254010252492816) (lf 16443015200) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 7986667575) (lf 909804095912099852) (lf 7986667575) (lf 7986667575))) (node (node (lf 5436219409) (lf 136347495383051) (lf 1044942878038360132) (lf 5436219409)) (node (lf 101717107859607) (lf 1008916279908171830) (lf 101717107859607) (lf 101717107859607)) (node (lf 52232909840411) (lf 1103512765085892696) (lf 52232909840411) (lf 52232909840411)) (node (lf 3227925) (lf 6125012669280108625942) (lf 3227925) (lf 3227925))) (node (node (lf 85232590957989897410068490) (lf 774704901304713244) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 5033746499) (lf 8486457142587358347328) (lf 5033746499) (lf 5033746499)) (node (lf 57731139264581) (lf 747687707224096776) (lf 57731139264581) (lf 57731139264581)) (node (lf 3309887) (lf 7453277323980437848090) (lf 3309887) (lf 3309887))) (node (node (lf 11476983971) (lf 9150620974244193681436) (lf 11476983971) (lf 11476983971)) (node (lf 44535120437257) (lf 1035953273654001764) (lf 44535120437257) (lf 44535120437257)) (node (lf 136904835899593) (lf 8560289124092278980616) (lf 136904835899593) (lf 136904835899593)) (node (lf 3539303) (lf 909818395200405542) (lf 3539303) (lf 3539303))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539321) (lf 111063023779914) (lf 77978150488493595035746308)) (node (lf 30239724199971) (lf 900814488306401324) (lf 30239724199971) (lf 30239724199971)) (node (lf 1044953874296258756) (lf 1103509461182251016) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 16040911055) (lf 738675010679554060) (lf 16040911055) (lf 16040911055))) (node (node (lf 9887652997285959254020) (lf 15032811527) (lf 7453340383171314171946) (lf 9887652997285959254020)) (node (lf 16040452267) (lf 123158724673588) (lf 16040452267) (lf 16040452267)) (node (lf 102762974726246480931749908) (lf 101166210785318) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 893021) (lf 101165002129428) (lf 893021) (lf 893021))) (node (node (lf 1220629) (lf 1116998269764829248) (lf 1071984267011932264) (lf 1220629)) (node (lf 1414164371814629418) (lf 8486529194683838267446) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 14832853205) (lf 738671711876186120) (lf 14832853205) (lf 14832853205)) (node (lf 3326241) (lf 7305676347593705472022) (lf 3326241) (lf 3326241))) (node (node (lf 121506572230805) (lf 7379517370382741323804) (lf 121506572230805) (lf 121506572230805)) (node (lf 14295802051) (lf 8412670170690432434248) (lf 14295802051) (lf 14295802051)) (node (lf 61029808136231) (lf 7453250292487068925960) (lf 61029808136231) (lf 61029808136231)) (node (lf 3490121) (lf 8191264180520473935898) (lf 3490121) (lf 3490121)))) (node (node (node (lf 7158066364012550996100) (lf 85770966892555) (lf 111061680914506) (lf 7158066364012550996100)) (node (lf 32438747504683) (lf 900814489246040108) (lf 32438747504683) (lf 32438747504683)) (node (lf 14832672909) (lf 1103512759985618956) (lf 14832672909) (lf 14832672909)) (node (lf 2023669) (lf 76971182915596) (lf 2023669) (lf 2023669))) (node (node (lf 647199) (lf 954863182198259723) (lf 7453340386469849055280) (lf 647199)) (node (lf 864788446912544912) (lf 1026940568519524404) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 48934106488855) (lf 1103500667773452336) (lf 48934106488855) (lf 48934106488855)) (node (lf 3260675) (lf 828759098391920660) (lf 3260675) (lf 3260675))) (node (node (lf 10256632915856606773254) (lf 1035944471588290644) (lf 8191327250706466537534) (lf 10256632915856606773254)) (node (lf 96111964126363120197550110) (lf 116554004594746) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 123710025195727) (lf 7010438362724686807048) (lf 123710025195727) (lf 123710025195727)) (node (lf 3391789) (lf 909809593470238742) (lf 3391789) (lf 3391789))) (node (node (lf 2080595991) (lf 864776896133988380) (lf 2080595991) (lf 2080595991)) (node (lf 56630687899719) (lf 9150620998433449492552) (lf 56630687899719) (lf 56630687899719)) (node (lf 135805726941383) (lf 7305766411889671651336) (lf 135805726941383) (lf 135805726941383)) (node (lf 3473749) (lf 891809487940616224) (lf 3473749) (lf 3473749)))) (node (node (node (lf 13221666949) (lf 123155772432412) (lf 891813892429758502) (lf 13221666949)) (node (lf 97318390292645) (lf 8486529189186280128556) (lf 97318390292645) (lf 97318390292645)) (node (lf 7449731143) (lf 1103473178237517846) (lf 7449731143) (lf 7449731143)) (node (lf 2007269) (lf 855785093665898508) (lf 2007269) (lf 2007269))) (node (node (lf 1695919) (lf 5771837451) (lf 882809992917844030) (lf 1695919)) (node (lf 34638307680279) (lf 1116992771199549494) (lf 34638307680279) (lf 34638307680279)) (node (lf 123709622493385) (lf 1103509465208782916) (lf 123709622493385) (lf 123709622493385)) (node (lf 3244301) (lf 7969885233938512265236) (lf 3244301) (lf 3244301))) (node (node (lf 14564139157) (lf 125359359090788) (lf 8560289158177139441734) (lf 14564139157)) (node (lf 106115691389105) (lf 1117018059967332410) (lf 106115691389105) (lf 106115691389105)) (node (lf 6913024035) (lf 7453178234893030866952) (lf 6913024035) (lf 6913024035)) (node (lf 3424567) (lf 855774099489144858) (lf 3424567) (lf 3424567))) (node (node (lf 1297071879269629968) (lf 123155771998236) (lf 1297071879269629968) (lf 1297071879269629968)) (node (lf 44535120453701) (lf 1117012562409111638) (lf 44535120453701) (lf 44535120453701)) (node (lf 66527500738633) (lf 8191246156226359771144) (lf 66527500738633) (lf 66527500738633)) (node (lf 3342687) (lf 972886377069330464) (lf 3342687) (lf 3342687)))) (node (node (node (lf 900799099506311300) (lf 981879282806915079) (lf 891803991053746214) (lf 900799099506311300)) (node (lf 3288719403) (lf 119852807700532) (lf 3288719403) (lf 3288719403)) (node (lf 6107603027) (lf 16442327072) (lf 6107603027) (lf 6107603027)) (node (lf 136356019617974) (lf 8781559983183671934988) (lf 136356019617974) (lf 136356019617974))) (node (node (lf 96766755176584) (lf 900825487919087680) (lf 972886383511928902) (lf 96766755176584)) (node (lf 105015642742935) (lf 8043735279319965663286) (lf 105015642742935) (lf 105015642742935)) (node (lf 12765561280206010400794) (lf 5682227753418909384712) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3227927) (lf 8191048005539336503318) (lf 3227927) (lf 3227927))) (node (node (lf 120407194820755) (lf 7822194192156302082076) (lf 120407194820755) (lf 120407194820755)) (node (lf 14161584323) (lf 1026926274868330560) (lf 14161584323) (lf 14161584323)) (node (lf 13134604257418583777378) (lf 855774098281185288) (lf 13134604257418583777378) (lf 13134604257418583777378)) (node (lf 3440961) (lf 909828290133966874) (lf 3440961) (lf 3440961))) (node (node (lf 15235113123) (lf 900814488306352172) (lf 15235113123) (lf 15235113123)) (node (lf 57730333810761) (lf 1103458883646619656) (lf 57730333810761) (lf 57730333810761)) (node (lf 16040878251) (lf 738671712144621580) (lf 16040878251) (lf 16040878251)) (node (lf 3309935) (lf 792727003911815210) (lf 3309935) (lf 3309935)))))) (node (node (node (node (node (lf 90117) (lf 3424627) (lf 1044928583045021738) (lf 90117)) (node (lf 125355869642914) (lf 1035922479140732972) (lf 125355869642914) (lf 125355869642914)) (node (lf 99135754527523827993837576) (lf 134701181370376) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 15973564586) (lf 7010429357724455305228) (lf 15973564586) (lf 15973564586))) (node (node (lf 614411) (lf 1026915279751708683) (lf 8191264187117543702566) (lf 614411)) (node (lf 4228243499) (lf 900825483422728244) (lf 4228243499) (lf 4228243499)) (node (lf 14295916691) (lf 134701986906160) (lf 14295916691) (lf 14295916691)) (node (lf 1693419988130267224) (lf 675621313334919188) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 5570224147) (lf 981890277923356683) (lf 972888582535184458) (lf 5570224147)) (node (lf 9076653869361651925142) (lf 123157516828726) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 122610245001371) (lf 6493884492663606050824) (lf 122610245001371) (lf 122610245001371)) (node (lf 3244315) (lf 765702106673135638) (lf 3244315) (lf 3244315))) (node (node (lf 981871590588432522) (lf 819740897712701468) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 14161633475) (lf 8486484164185122619456) (lf 14161633475) (lf 14161633475)) (node (lf 128108474425509) (lf 6272640657369000624136) (lf 128108474425509) (lf 128108474425509)) (node (lf 3227973) (lf 7453340374375221149722) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1597573) (lf 3416479) (lf 130854233079918) (lf 1597573)) (node (lf 1035927981061849222) (lf 1026915279751823404) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1663051) (lf 134699569905676) (lf 1663051) (lf 1663051)) (node (lf 15973810352) (lf 7305604284502109274124) (lf 15973810352) (lf 15973810352))) (node (node (lf 10537246853) (lf 125351036878859) (lf 7969903260431649685546) (lf 10537246853)) (node (lf 4362477615) (lf 981901273039798324) (lf 4362477615) (lf 4362477615)) (node (lf 117112149942421) (lf 1103500667102363686) (lf 117112149942421) (lf 117112149942421)) (node (lf 16376365244) (lf 972858889278324756) (lf 16376365244) (lf 16376365244))) (node (node (lf 46732801122309) (lf 109960223178824) (lf 7453376422963449479230) (lf 46732801122309)) (node (lf 12953559197) (lf 981890277923356730) (lf 12953559197) (lf 12953559197)) (node (lf 15101304989) (lf 7305577260705321746440) (lf 15101304989) (lf 15101304989)) (node (lf 3309863) (lf 909828289865531414) (lf 3309863) (lf 3309863))) (node (node (lf 846763051944411276) (lf 8486322014807327686684) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 13490495621) (lf 1026930672914841672) (lf 13490495621) (lf 13490495621)) (node (lf 131407277777123) (lf 7453277314084833198088) (lf 131407277777123) (lf 131407277777123)) (node (lf 3293515) (lf 96768029491232) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1409392645) (lf 819740903416971292) (lf 999917875538673752) (lf 1409392645)) (node (lf 10994520702000933650442) (lf 8043735273822407524396) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 120959836651660) (lf 1103478675661520916) (lf 120959836651660) (lf 120959836651660)) (node (lf 2023635) (lf 891802895568650252) (lf 2023635) (lf 2023635))) (node (node (lf 1302673) (lf 123157517262902) (lf 7453376415266868084784) (lf 1302673)) (node (lf 3959873587) (lf 136354475212852) (lf 3959873587) (lf 3959873587)) (node (lf 65427317907479) (lf 134703731900490) (lf 65427317907479) (lf 65427317907479)) (node (lf 3449251) (lf 891813891221798932) (lf 3449251) (lf 3449251))) (node (node (lf 12282159251) (lf 15033524310) (lf 8560181070686570725444) (lf 12282159251)) (node (lf 105565935550622) (lf 15033090106) (lf 105565935550622) (lf 105565935550622)) (node (lf 1008928926708908190) (lf 7969669054559328321544) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3178801) (lf 101165404782618) (lf 3178801) (lf 3178801))) (node (node (lf 6375858207) (lf 9150449837458353291292) (lf 6375858207) (lf 6375858207)) (node (lf 98530627489893313900199942) (lf 1008926177526235220) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 8781695141208057757862) (lf 8560145008904202862600) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3424599) (lf 12348686368) (lf 3424599) (lf 3424599)))) (node (node (node (lf 319495) (lf 94567328546860) (lf 1044936279760633894) (lf 319495)) (node (lf 103915460059277) (lf 900819985864507444) (lf 103915460059277) (lf 103915460059277)) (node (lf 14966972615) (lf 1103500666028621846) (lf 14966972615) (lf 14966972615)) (node (lf 8121147479) (lf 855760900383555596) (lf 8121147479) (lf 8121147479))) (node (node (lf 3288473613) (lf 15032860683) (lf 999903583229689918) (lf 3288473613)) (node (lf 11437512784544503578646) (lf 1008911881861595190) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 16711885013) (lf 1103509465343000646) (lf 16711885013) (lf 16711885013)) (node (lf 3211535) (lf 8191264177221939052564) (lf 3211535) (lf 3211535))) (node (node (lf 118759605059720) (lf 136354475368568) (lf 999917870841004112) (lf 118759605059720)) (node (lf 106115624272048) (lf 1008916280579260480) (lf 106115624272048) (lf 106115624272048)) (node (lf 1892579) (lf 882780298318970888) (lf 1892579) (lf 1892579)) (node (lf 3440955) (lf 7010510430214329516058) (lf 3440955) (lf 3440955))) (node (node (lf 6644097059) (lf 8412697168098940895260) (lf 6644097059) (lf 6644097059)) (node (lf 57729796874311) (lf 1117018059967332438) (lf 57729796874311) (lf 57729796874311)) (node (lf 136904835916005) (lf 8781559980984648679432) (lf 136904835916005) (lf 136904835916005)) (node (lf 3457381) (lf 1044946171204288544) (lf 3457381) (lf 3457381))))) (node (node (node (node (lf 155655) (lf 3252619) (lf 909823892758544432) (lf 155655)) (node (lf 125355869642884) (lf 7379517379178834346028) (lf 125355869642884) (lf 125355869642884)) (node (lf 128107668906183) (lf 134702523547656) (lf 128107668906183) (lf 128107668906183)) (node (lf 1957999) (lf 666609716033650700) (lf 1957999) (lf 1957999))) (node (node (lf 1663115) (lf 9328607284) (lf 999890383050244134) (lf 1663115)) (node (lf 7449600047) (lf 123158187737140) (lf 7449600047) (lf 7449600047)) (node (lf 1744981) (lf 134703463301190) (lf 1744981) (lf 1744981)) (node (lf 1121531563521933528) (lf 7010456383720266088468) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 14161191059) (lf 123158187737099) (lf 118759604551760) (lf 14161191059)) (node (lf 12953526455) (lf 1008926175512969270) (lf 12953526455) (lf 12953526455)) (node (lf 990912328639266970) (lf 7453115184498247565320) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3440925) (lf 90170020462614) (lf 3440925) (lf 3440925))) (node (node (lf 51129505521691) (lf 981870486713958428) (lf 51129505521691) (lf 51129505521691)) (node (lf 55531042021443) (lf 1117015865776078912) (lf 55531042021443) (lf 55531042021443)) (node (lf 1099005867797004452) (lf 7231871349203642138632) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3211591) (lf 7305793443383040573466) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1597575) (lf 3539325) (lf 972881984123240510) (lf 1597575)) (node (lf 7046832167) (lf 7822284272944942678060) (lf 7046832167) (lf 7046832167)) (node (lf 1695947) (lf 134702523580428) (lf 1695947) (lf 1695947)) (node (lf 974947) (lf 90169348980748) (lf 974947) (lf 974947))) (node (node (lf 139275) (lf 136347495333899) (lf 882806693846089776) (lf 139275)) (node (lf 11215908654132681342992) (lf 1117009263874179124) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 9003002018649834406084) (lf 1103500667370799146) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 210014640521278) (lf 909817294615035924) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 117108525670547) (lf 1035937872303685643) (lf 8560181067388035842110) (lf 117108525670547)) (node (lf 35738356244535) (lf 1116998268757737530) (lf 35738356244535) (lf 35738356244535)) (node (lf 1826911) (lf 8191020976244990836744) (lf 1826911) (lf 1826911)) (node (lf 3162411) (lf 7305766419586253045782) (lf 3162411) (lf 3162411))) (node (node (lf 8117414155484147122316) (lf 981870486714007580) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 14295801989) (lf 8412697192288196706376) (lf 14295801989) (lf 14295801989)) (node (lf 131407277777095) (lf 891813890416492552) (lf 131407277777095) (lf 131407277777095)) (node (lf 3244369) (lf 11006509088) (lf 3244369) (lf 3244369)))) (node (node (node (lf 10000343173) (lf 954848891969896476) (lf 7010528451209908797478) (lf 10000343173)) (node (lf 26941055131661) (lf 1035922479141011500) (lf 26941055131661) (lf 26941055131661)) (node (lf 5436465223) (lf 134700107169812) (lf 5436465223) (lf 5436465223)) (node (lf 1728691) (lf 828753600296828940) (lf 1728691) (lf 1728691))) (node (node (lf 1433739) (lf 105557411708939) (lf 909823887121399856) (lf 1433739)) (node (lf 12282388643) (lf 900819985864540214) (lf 12282388643) (lf 12282388643)) (node (lf 1777753) (lf 134705745166440) (lf 1777753) (lf 1777753)) (node (lf 3178761) (lf 7453340371076686266388) (lf 3178761) (lf 3178761))) (node (node (lf 12416376981) (lf 123159933149274) (lf 8560262135479863541828) (lf 12416376981)) (node (lf 1581121) (lf 123159932780602) (lf 1581121) (lf 1581121)) (node (lf 123709958095064) (lf 738675010411118600) (lf 123709958095064) (lf 123709958095064)) (node (lf 3391797) (lf 909811792090497050) (lf 3391797) (lf 3391797))) (node (node (lf 12819095703) (lf 1008916278163341340) (lf 12819095703) (lf 12819095703)) (node (lf 127007486189767) (lf 1035951073825439828) (lf 127007486189767) (lf 127007486189767)) (node (lf 1908841) (lf 7969876220142187741192) (lf 1908841) (lf 1908841)) (node (lf 3359067) (lf 972881979022753824) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1368199) (lf 94567328596012) (lf 7969849215037097885734) (lf 1368199)) (node (lf 103915460010125) (lf 123157516566580) (lf 103915460010125) (lf 103915460010125)) (node (lf 1513254010252492816) (lf 134701181517850) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 974903) (lf 7453376395475658784780) (lf 974903) (lf 974903))) (node (node (lf 5435957257) (lf 125353654517818) (lf 107764488208452) (lf 5435957257)) (node (lf 101717107957911) (lf 7822320307239519846454) (lf 101717107957911) (lf 101717107957911)) (node (lf 16711885001) (lf 134705744511056) (lf 16711885001) (lf 16711885001)) (node (lf 3326223) (lf 1071938082557263892) (lf 3326223) (lf 3326223))) (node (node (lf 85231410240267290920763402) (lf 1117018061242564708) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 5033730115) (lf 8043735284817523802176) (lf 5033730115) (lf 5033730115)) (node (lf 1859747) (lf 972852292208558088) (lf 1859747) (lf 1859747)) (node (lf 3211583) (lf 828755800259641370) (lf 3211583) (lf 3211583))) (node (node (lf 11476967587) (lf 1117015863360159772) (lf 11476967587) (lf 11476967587)) (node (lf 57729259986953) (lf 8486529214475047567450) (lf 57729259986953) (lf 57729259986953)) (node (lf 136904835915977) (lf 1071931485487497224) (lf 136904835915977) (lf 136904835915977)) (node (lf 3408231) (lf 101166211170342) (lf 3408231) (lf 3408231))))) (node (node (node (node (lf 548875) (lf 3449251) (lf 104465954013246) (lf 548875)) (node (lf 3691372583) (lf 8486322023603420708908) (lf 3691372583) (lf 3691372583)) (node (lf 119310502109321) (lf 134699301863432) (lf 119310502109321) (lf 119310502109321)) (node (lf 1958119) (lf 8781316788803793485836) (lf 1958119) (lf 1958119))) (node (node (lf 9887580933094851559428) (lf 116553870114827) (lf 7453277332776530870314) (lf 9887580933094851559428)) (node (lf 16040468655) (lf 954873077803057204) (lf 16040468655) (lf 16040468655)) (node (lf 102762974726248130400632900) (lf 134705073913950) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1121530463204868280) (lf 7969687075554907602964) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 12013756563) (lf 1026926277485690944) (lf 999917876880851032) (lf 12013756563)) (node (lf 136352328261814) (lf 1026943872557416502) (lf 136352328261814) (lf 136352328261814)) (node (lf 6241869853) (lf 8781280757807751200776) (lf 6241869853) (lf 6241869853)) (node (lf 3244321) (lf 7305658333195195957270) (lf 3244321) (lf 3244321))) (node (node (lf 10478164980977407000588) (lf 1116978477548339228) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 11953868501719538221060) (lf 954873077937373256) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 61029942616135) (lf 828755799051681800) (lf 61029942616135) (lf 61029942616135)) (node (lf 3342663) (lf 7969885237237047148570) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1335443) (lf 3441023) (lf 108862657658950) (lf 1335443)) (node (lf 162734700544008) (lf 8486367059599694495788) (lf 162734700544008) (lf 162734700544008)) (node (lf 14832722117) (lf 1103500665357533196) (lf 14832722117) (lf 14832722117)) (node (lf 811059) (lf 882782497342226444) (lf 811059) (lf 811059))) (node (node (lf 253963) (lf 864791193073483830) (lf 972878686393663536) (lf 253963)) (node (lf 12953460909) (lf 126450683002932) (lf 12953460909) (lf 12953460909)) (node (lf 48934106587159) (lf 1103490772168654896) (lf 48934106587159) (lf 48934106587159)) (node (lf 3187075) (lf 7453232284685629177876) (lf 3187075) (lf 3187075))) (node (node (lf 117108525670533) (lf 116554004594699) (lf 8781560010671462629438) (lf 117108525670533)) (node (lf 4228341815) (lf 123158724673594) (lf 4228341815) (lf 4228341815)) (node (lf 6376054863) (lf 738672811387830280) (lf 6376054863) (lf 6376054863)) (node (lf 3309867) (lf 882787995705966614) (lf 3309867) (lf 3309867))) (node (node (lf 2214846487) (lf 1116978477548388380) (lf 2214846487) (lf 2214846487)) (node (lf 43435608825923) (lf 1117015866312949832) (lf 43435608825923) (lf 43435608825923)) (node (lf 128108608413863) (lf 999900281473581064) (lf 128108608413863) (lf 128108608413863)) (node (lf 3375445) (lf 909818389160312864) (lf 3375445) (lf 3375445)))) (node (node (node (lf 11074117765) (lf 981870486713761803) (lf 7453277330577507614758) (lf 11074117765)) (node (lf 1351139265060642858) (lf 9150566939844758159404) (lf 1351139265060642858) (lf 1351139265060642858)) (node (lf 6375989323) (lf 1103512760522489876) (lf 6375989323) (lf 6375989323)) (node (lf 958549) (lf 828759097855049740) (lf 958549) (lf 958549))) (node (node (lf 1695879) (lf 109955995090955) (lf 8781560002974881234992) (lf 1695879)) (node (lf 1387172460461703188) (lf 123157516599350) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 66526426865737) (lf 1103490773510832196) (lf 66526426865737) (lf 66526426865737)) (node (lf 3326217) (lf 7969876226739257507860) (lf 3326217) (lf 3326217))) (node (node (lf 14564139159) (lf 1117012563684425818) (lf 1044943972181082182) (lf 14564139159)) (node (lf 175926222913568) (lf 126458870415418) (lf 175926222913568) (lf 175926222913568)) (node (lf 15101296856) (lf 7010456377123196321800) (lf 15101296856) (lf 15101296856)) (node (lf 3522869) (lf 765702106941571098) (lf 3522869) (lf 3522869))) (node (node (lf 35736342732817) (lf 1008922875233206300) (lf 35736342732817) (lf 35736342732817)) (node (lf 1035941177416278150) (lf 9150621005030519259220) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 66527500755017) (lf 7453376393276635529224) (lf 66527500755017) (lf 66527500755017)) (node (lf 3539291) (lf 972885277557686304) (lf 3539291) (lf 3539291)))) (node (node (node (lf 9740205138888510980100) (lf 954857688331354156) (lf 7453367402570055188518) (lf 9740205138888510980100)) (node (lf 846771849111306380) (lf 105557411708980) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 184723389874192) (lf 16443179040) (lf 184723389874192) (lf 184723389874192)) (node (lf 16712130791) (lf 7969903243938975268876) (lf 16712130791) (lf 16712130791))) (node (node (lf 9731940489) (lf 136348770959418) (lf 1071964475802632260) (lf 9731940489)) (node (lf 135802102669479) (lf 8412616117599299239990) (lf 135802102669479) (lf 135802102669479)) (node (lf 12765570287955625001034) (lf 1103509466953613406) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3277077) (lf 828747003898052630) (lf 3277077) (lf 3277077))) (node (node (lf 87421711769747) (lf 6715389547731715719196) (lf 87421711769747) (lf 87421711769747)) (node (lf 5570617411) (lf 9150539929242110165056) (lf 5570617411) (lf 5570617411)) (node (lf 59930162520133) (lf 765702105733611528) (lf 59930162520133) (lf 59930162520133)) (node (lf 3350935) (lf 855785094605422618) (lf 3350935) (lf 3350935))) (node (node (lf 12013854883) (lf 819749693805723692) (lf 12013854883) (lf 12013854883)) (node (lf 57730333745221) (lf 1117018066946818148) (lf 57730333745221) (lf 57730333745221)) (node (lf 16712016073) (lf 5534689831825006821388) (lf 16712016073) (lf 16712016073)) (node (lf 3195245) (lf 91270471614502) (lf 3195245) (lf 3195245))))) (node (node (node (node (lf 1106053) (lf 3187075) (lf 12349374544) (lf 1106053)) (node (lf 88859811120685952352403462) (lf 954857684640153644) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 972888033719779464) (lf 1103512759717183496) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 16040911023) (lf 6125012663782550487052) (lf 16040911023) (lf 16040911023))) (node (node (lf 95118293082253) (lf 15033491508) (lf 7453367404769078444074) (lf 95118293082253)) (node (lf 12819226791) (lf 1026930672914726964) (lf 12819226791) (lf 12819226791)) (node (lf 102762974726248130400518164) (lf 134702523793446) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 208914994790492) (lf 855765297221861396) (lf 208914994790492) (lf 208914994790492))) (node (node (lf 29139004465171) (lf 1116998268757737483) (lf 7305793463174249873470) (lf 29139004465171)) (node (lf 1414164371814629402) (lf 9150620988537844842550) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1810651) (lf 6124985639985762959368) (lf 1810651) (lf 1810651)) (node (lf 3162407) (lf 7453250300183650320406) (lf 3162407) (lf 3162407))) (node (node (lf 103914386186381) (lf 819740899860201500) (lf 103914386186381) (lf 103914386186381)) (node (lf 15369543875) (lf 8486457146985404858440) (lf 15369543875) (lf 15369543875)) (node (lf 108203214782563847118798918) (lf 765686708812726280) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3162443) (lf 8560199061995336056858) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1089541) (lf 105562176487435) (lf 1044946175231066186) (lf 1089541)) (node (lf 32438613270563) (lf 1008916279237083180) (lf 32438613270563) (lf 32438613270563)) (node (lf 14765605060) (lf 1103464382010146836) (lf 14765605060) (lf 14765605060)) (node (lf 2007267) (lf 972854491231813644) (lf 2007267) (lf 2007267))) (node (node (lf 647215) (lf 100064618528822) (lf 7305793455477668479024) (lf 647215)) (node (lf 3691421747) (lf 1035947767908483124) (lf 3691421747) (lf 3691421747)) (node (lf 52232641470535) (lf 1103503966308384816) (lf 52232641470535) (lf 52232641470535)) (node (lf 3285391) (lf 7305703368091958116372) (lf 3285391) (lf 3285391))) (node (node (lf 10256777031044682629126) (lf 1035944469373550603) (lf 8560289153779092930622) (lf 10256777031044682629126)) (node (lf 106115691372719) (lf 981901273039798330) (lf 106115691372719) (lf 106115691372719)) (node (lf 123710025195679) (lf 7231799291609604079624) (lf 123710025195679) (lf 123710025195679)) (node (lf 3440941) (lf 1044917583902015510) (lf 3440941) (lf 3440941))) (node (node (lf 4228112411) (lf 8043645193033766928412) (lf 4228112411) (lf 4228112411)) (node (lf 47834057990211) (lf 123159530094676) (lf 47834057990211) (lf 47834057990211)) (node (lf 135805726941351) (lf 7453340364479616499720) (lf 135805726941351) (lf 135805726941351)) (node (lf 3490133) (lf 909823886718533664) (lf 3490133) (lf 3490133)))) (node (node (node (lf 13221798021) (lf 1035913685262712860) (lf 909828290939273254) (lf 13221798021)) (node (lf 103915728511147) (lf 9150611975841031946284) (lf 103915728511147) (lf 103915728511147)) (node (lf 7449862223) (lf 134702523662358) (lf 7449862223) (lf 7449862223)) (node (lf 2007253) (lf 891813890684928012) (lf 2007253) (lf 2007253))) (node (node (lf 7600842271574581133446) (lf 119852807700491) (lf 891817192172601406) (lf 7600842271574581133446)) (node (lf 30239992635415) (lf 7379562420672666271798) (lf 30239992635415) (lf 30239992635415)) (node (lf 136904298930389) (lf 1103492972668338246) (lf 136904298930389) (lf 136904298930389)) (node (lf 3260685) (lf 8191246162823429537812) (lf 3260685) (lf 3260685))) (node (node (lf 14564139145) (lf 126458870685798) (lf 972888576092667978) (lf 14564139145)) (node (lf 106115557171377) (lf 1117019159478976570) (lf 106115557171377) (lf 106115557171377)) (node (lf 15504023779) (lf 693629114774667272) (lf 15504023779) (lf 15504023779)) (node (lf 3473719) (lf 909817295017689114) (lf 3473719) (lf 3473719))) (node (node (lf 1297071879269613584) (lf 1026906483659030556) (lf 1297071879269613584) (lf 1297071879269613584)) (node (lf 48933166964805) (lf 125359358771286) (lf 48933166964805) (lf 48933166964805)) (node (lf 8121032805) (lf 8560181037701221892104) (lf 8121032805) (lf 8121032805)) (node (lf 3514795) (lf 999907975236206624) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1138699) (lf 981879286095626284) (lf 7969885243834116915238) (lf 1138699)) (node (lf 3288719399) (lf 15032860724) (lf 3288719399) (lf 3288719399)) (node (lf 5704933395) (lf 134704670638112) (lf 5704933395) (lf 5704933395)) (node (lf 2039929) (lf 1044912086343876620) (lf 2039929) (lf 2039929))) (node (node (lf 1204243) (lf 954868679756480519) (lf 999907981276201030) (lf 1204243)) (node (lf 135802505322663) (lf 1008922876978036790) (lf 135802505322663) (lf 135802505322663)) (node (lf 12765570287405265141786) (lf 630578716770140168) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3277079) (lf 855766396733489174) (lf 3277079) (lf 3277079))) (node (node (lf 711654513434574986) (lf 8043555121041219354652) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 15235326147) (lf 1035933474257289280) (lf 15235326147) (lf 15235326147)) (node (lf 13134604255219359170628) (lf 891802895300214792) (lf 13134604255219359170628) (lf 13134604255219359170628)) (node (lf 3522881) (lf 101165405175834) (lf 3522881) (lf 3522881))) (node (node (lf 8338730055520019054755) (lf 954857684640104492) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 48933703852041) (lf 1103463281693196296) (lf 48933703852041) (lf 48933703852041)) (node (lf 16040681643) (lf 6124985642184786214924) (lf 16040681643) (lf 16040681643)) (node (lf 3342703) (lf 101166479605802) (lf 3342703) (lf 3342703)))))) (node (node (node (node (node (lf 155653) (lf 3473779) (lf 101166882258992) (lf 155653)) (node (lf 1026915284114751620) (lf 1116987273641361452) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 119310502125765) (lf 1103473177297993736) (lf 119310502125765) (lf 119310502125765)) (node (lf 15168258218) (lf 7231790286609372577804) (lf 15168258218) (lf 15168258218))) (node (node (lf 1155211) (lf 1116987273641295879) (lf 8560199068592405823526) (lf 1155211)) (node (lf 7449468971) (lf 954868679756480564) (lf 7449468971) (lf 7449468971)) (node (lf 14698569923) (lf 16443179172) (lf 14698569923) (lf 14698569923)) (node (lf 136905775456441) (lf 738675011216424980) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 10134659219) (lf 981890281211904064) (lf 999910180299456586) (lf 10134659219)) (node (lf 9076626847213796245654) (lf 1026920777310191670) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 999920078253867210) (lf 828739306377019400) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3277083) (lf 101166076837910) (lf 3277083) (lf 3277083))) (node (node (lf 1286173) (lf 864776894657495068) (lf 1286173) (lf 1286173)) (node (lf 1613893) (lf 9150566950839874437184) (lf 1613893) (lf 1613893)) (node (lf 125909316706469) (lf 6494001586253917896712) (lf 125909316706469) (lf 125909316706469)) (node (lf 3260741) (lf 855768596964950042) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1138823) (lf 3441021) (lf 891817190830424126) (lf 1138823)) (node (lf 1035927981531652230) (lf 1035922479140782124) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1486230763019452426) (lf 134701181403148) (lf 1486230763019452426) (lf 1486230763019452426)) (node (lf 1949872) (lf 7453178237092054122508) (lf 1949872) (lf 1949872))) (node (node (lf 11610988677) (lf 126452897726516) (lf 8191264189316566958122) (lf 11610988677)) (node (lf 4362477613) (lf 123159530078260) (lf 4362477613) (lf 4362477613)) (node (lf 121510599237829) (lf 1103503965637296166) (lf 121510599237829) (lf 121510599237829)) (node (lf 7449862207) (lf 747687708029403156) (lf 7449862207) (lf 7449862207))) (node (node (lf 10182836931262867980292) (lf 981894678989979720) (lf 891817185193279550) (lf 10182836931262867980292)) (node (lf 12684992669) (lf 123158187737146) (lf 12684992669) (lf 12684992669)) (node (lf 1810645) (lf 7453151213295266594824) (lf 1810645) (lf 1810645)) (node (lf 3408169) (lf 101165136740374) (lf 3408169) (lf 3408169))) (node (node (lf 990878240020267148) (lf 9150404801462079504412) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 125908377215173) (lf 1035937872303800392) (lf 125908377215173) (lf 125908377215173)) (node (lf 128108608643271) (lf 792708306576998408) (lf 128108608643271) (lf 128108608643271)) (node (lf 3342667) (lf 12349374496) (lf 3342667) (lf 3342667)))) (node (node (node (lf 4630618117) (lf 85765799510027) (lf 1044953871812460632) (lf 4630618117)) (node (lf 11611234467) (lf 1008922876306948140) (lf 11611234467) (lf 11611234467)) (node (lf 14765555852) (lf 134702523645972) (lf 14765555852) (lf 14765555852)) (node (lf 2023603) (lf 909817294078165004) (lf 2023603) (lf 2023603))) (node (node (lf 1433745) (lf 1026920779927552054) (lf 891809488611885104) (lf 1433745)) (node (lf 3691405347) (lf 1035953265466703924) (lf 3691405347) (lf 3691405347)) (node (lf 65426780905495) (lf 16443179088) (lf 65426780905495) (lf 65426780905495)) (node (lf 3514795) (lf 909828289731313684) (lf 3514795) (lf 3514795))) (node (node (lf 12282224791) (lf 126452897726550) (lf 972885277557784644) (lf 12282224791)) (node (lf 105565935485086) (lf 125351037157434) (lf 105565935485086) (lf 105565935485086)) (node (lf 123160269275294) (lf 8191029983444245594120) (lf 123160269275294) (lf 123160269275294)) (node (lf 3211569) (lf 855768595756744730) (lf 3211569) (lf 3211569))) (node (node (lf 10671579287) (lf 7822320292945868685340) (lf 10671579287) (lf 10671579287)) (node (lf 98531217785703672605851654) (lf 8412697198885266473044) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9076843046387410583718) (lf 7305793433487435923464) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3490135) (lf 118759604551712) (lf 3490135) (lf 3490135)))) (node (node (node (lf 581639) (lf 819749693805658123) (lf 1071957877524906022) (lf 581639)) (node (lf 103915728511141) (lf 954863182198259764) (lf 103915728511141) (lf 103915728511141)) (node (lf 16040714439) (lf 1103503964563554326) (lf 16040714439) (lf 16040714439)) (node (lf 8121147447) (lf 7453367388276404027404) (lf 8121147447) (lf 8121147447))) (node (node (lf 5435957261) (lf 15033524282) (lf 1044939579503476798) (lf 5435957261)) (node (lf 11437512780695877238806) (lf 8412580088802280210486) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 136904298930377) (lf 1103512763877933126) (lf 136904298930377) (lf 136904298930377)) (node (lf 3244303) (lf 8781559987581718446100) (lf 3244303) (lf 3244303))) (node (node (lf 118759605043336) (lf 1035953265466703883) (lf 1044953867785797712) (lf 118759605043336)) (node (lf 106115490054320) (lf 8412616123096857378880) (lf 106115490054320) (lf 106115490054320)) (node (lf 15504007363) (lf 891787497707929608) (lf 15504007363) (lf 15504007363)) (node (lf 3473723) (lf 7305658335394219212826) (lf 3473723) (lf 3473723))) (node (node (lf 3422904355) (lf 9150566931048665137180) (lf 3422904355) (lf 3422904355)) (node (lf 44535120453641) (lf 1117019159478976598) (lf 44535120453641) (lf 44535120453641)) (node (lf 128108608659657) (lf 972852292208951304) (lf 128108608659657) (lf 128108608659657)) (node (lf 3506533) (lf 127550328799264) (lf 3506533) (lf 3506533))))) (node (node (node (node (lf 548871) (lf 3375481) (lf 96768029753392) (lf 548871)) (node (lf 1368103) (lf 8043600165833586163756) (lf 1368103) (lf 1368103)) (node (lf 119310502125705) (lf 1103489669972656136) (lf 119310502125705) (lf 119310502125705)) (node (lf 7449927759) (lf 7969660049559096819724) (lf 7449927759) (lf 7449927759))) (node (node (lf 1155085) (lf 105557411659787) (lf 1044926379995037734) (lf 1155085)) (node (lf 11879702699) (lf 1026926274868150324) (lf 11879702699) (lf 11879702699)) (node (lf 46734814781461) (lf 134703731736650) (lf 46734814781461) (lf 46734814781461)) (node (lf 1121531563521933496) (lf 7305604288900155785236) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 10403111059) (lf 1026926274868150279) (lf 122058139484240) (lf 10403111059)) (node (lf 136902151184567) (lf 8412697182392592056374) (lf 136902151184567) (lf 136902151184567)) (node (lf 999919527894007962) (lf 630578719991365640) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3490077) (lf 972867689532555286) (lf 3490077) (lf 3490077))) (node (node (lf 15944730714125) (lf 123155771719708) (lf 15944730714125) (lf 15944730714125)) (node (lf 55531042054213) (lf 8486529200181396406336) (lf 55531042054213) (lf 55531042054213)) (node (lf 1099004218327990436) (lf 7305658325498614562824) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3227975) (lf 7453367395972985421850) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1204363) (lf 3359103) (lf 999903581887512638) (lf 1204363)) (node (lf 7046750217) (lf 864785692227010604) (lf 7046750217) (lf 7046750217)) (node (lf 14698504387) (lf 1103489670241091596) (lf 14698504387) (lf 14698504387)) (node (lf 974931) (lf 747674506507845644) (lf 974931) (lf 974931))) (node (node (lf 253969) (lf 136348770959412) (lf 891813893100847152) (lf 253969)) (node (lf 11879702701) (lf 119852807929908) (lf 11879702701) (lf 11879702701)) (node (lf 9003002018649834406036) (lf 1103509463463952426) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 210014103650366) (lf 90169886244884) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 10537312389) (lf 1117002667811340360) (lf 909831583702794302) (lf 10537312389)) (node (lf 4362592315) (lf 954873077803057210) (lf 4362592315) (lf 4362592315)) (node (lf 52232909938767) (lf 8559955857719852957704) (lf 52232909938767) (lf 52232909938767)) (node (lf 3195179) (lf 7453340372176197894166) (lf 3195179) (lf 3195179))) (node (node (lf 990895282651824268) (lf 123155771768860) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 15369543813) (lf 9150566955237920948296) (lf 15369543813) (lf 15369543813)) (node (lf 131407277777063) (lf 909828288926007304) (lf 131407277777063) (lf 131407277777063)) (node (lf 3260753) (lf 118758262374432) (lf 3260753) (lf 3260753)))) (node (node (node (lf 11074084997) (lf 85770967367708) (lf 7453250308979743342630) (lf 11074084997)) (node (lf 59926672416811) (lf 1116987273641639980) (lf 59926672416811) (lf 59926672416811)) (node (lf 6376005711) (lf 1103500665894404116) (lf 6376005711) (lf 6376005711)) (node (lf 1108019663920054450) (lf 7305658327697637818380) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 1695883) (lf 105562444922938) (lf 7969903263730184568880) (lf 1695883)) (node (lf 12282388627) (lf 954863182198292534) (lf 12282388627) (lf 12282388627)) (node (lf 48934106603593) (lf 1103490773108179006) (lf 48934106603593) (lf 48934106603593)) (node (lf 3211529) (lf 855765298430066708) (lf 3211529) (lf 3211529))) (node (node (lf 14563860629) (lf 123159932780555) (lf 909835981749305414) (lf 14563860629)) (node (lf 35738356162593) (lf 1026940568519524410) (lf 35738356162593) (lf 35738356162593)) (node (lf 123709958095064) (lf 6125012661583527231496) (lf 123709958095064) (lf 123709958095064)) (node (lf 3424565) (lf 84667764310042) (lf 3424565) (lf 3424565))) (node (node (lf 14966579351) (lf 8412616103305648078876) (lf 14966579351) (lf 14966579351)) (node (lf 927851487757353094) (lf 1117015867118256212) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 66527500755045) (lf 8191237149027105013768) (lf 66527500755045) (lf 66527500755045)) (node (lf 3391835) (lf 891820483057057824) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1630343) (lf 864785690750451723) (lf 8191210143922015158310) (lf 1630343)) (node (lf 846773498580123812) (lf 1026920777309929524) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 1513254010252492816) (lf 134702523695130) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 7986798679) (lf 891789697402585100) (lf 7986798679) (lf 7986798679))) (node (node (lf 3288604689) (lf 126450682773515) (lf 972885284000301124) (lf 3288604689)) (node (lf 105015777091751) (lf 900819986804178998) (lf 105015777091751) (lf 105015777091751)) (node (lf 1117015867454554312) (lf 1103503968992739416) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3178773) (lf 693636808134836246) (lf 3178773) (lf 3178773))) (node (node (lf 85232590831888008332066826) (lf 1117019159478976523) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 5570601027) (lf 1008922877649125440) (lf 5570601027) (lf 5570601027)) (node (lf 1876069) (lf 999873890375434248) (lf 1876069) (lf 1876069)) (node (lf 3244351) (lf 7453250302382673575962) (lf 3244351) (lf 3244351))) (node (node (lf 12013838499) (lf 8486529180390187106332) (lf 12013838499) (lf 12013838499)) (node (lf 48933703852101) (lf 9150612001129799385178) (lf 48933703852101) (lf 48933703852101)) (node (lf 16712016101) (lf 8191327221019652587528) (lf 16712016101) (lf 16712016101)) (node (lf 3424615) (lf 855775199671861286) (lf 3424615) (lf 3424615))))) (node (node (node (node (lf 286739) (lf 3473785) (lf 107764488896580) (lf 286739)) (node (lf 6912598055) (lf 9150404810258172526636) (lf 6912598055) (lf 6912598055)) (node (lf 128106595131529) (lf 1103500665089097736) (lf 128106595131529) (lf 128106595131529)) (node (lf 1958095) (lf 7305586270103599759372) (lf 1958095) (lf 1958095))) (node (node (lf 9887652990688889487364) (lf 9060401204) (lf 909828291207708714) (lf 9887652990688889487364)) (node (lf 11745452199) (lf 109956934729780) (lf 11745452199) (lf 11745452199)) (node (lf 102762974726248130400632852) (lf 134705745002600) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 958573) (lf 90169885851668) (lf 958573) (lf 958573))) (node (node (lf 14161240211) (lf 1035933476472012864) (lf 1071975470918910040) (lf 14161240211)) (node (lf 34638576050203) (lf 1035951071812173878) (lf 34638576050203) (lf 34638576050203)) (node (lf 6241820701) (lf 5534689829625983565832) (lf 6241820701) (lf 6241820701)) (node (lf 3277089) (lf 7453232285785140805654) (lf 3277089) (lf 3277089))) (node (node (lf 86322065875085) (lf 819740897981153308) (lf 86322065875085) (lf 86322065875085)) (node (lf 11953940565910847266820) (lf 8043735289215570313288) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 61029942616103) (lf 7010528434717234380808) (lf 61029942616103) (lf 61029942616103)) (node (lf 3408201) (lf 909811792493494298) (lf 3408201) (lf 3408201)))) (node (node (node (lf 1597587) (lf 3506559) (lf 972886382169751622) (lf 1597587)) (node (lf 162734700625928) (lf 9150449846254446313516) (lf 162734700625928) (lf 162734700625928)) (node (lf 13624713357) (lf 1103503963892465676) (lf 13624713357) (lf 13624713357)) (node (lf 679987) (lf 891789696731185164) (lf 679987) (lf 679987))) (node (node (lf 385035) (lf 864791188308672523) (lf 999900284157935664) (lf 385035)) (node (lf 11879686289) (lf 136347495612468) (lf 11879686289) (lf 11879686289)) (node (lf 52232775721031) (lf 1103492971191943216) (lf 52232775721031) (lf 52232775721031)) (node (lf 3195139) (lf 747678907372978196) (lf 3195139) (lf 3195139))) (node (node (lf 954848892909928580) (lf 123159530496084) (lf 972881979022901310) (lf 954848892909928580)) (node (lf 4228309039) (lf 1026930672914726970) (lf 4228309039) (lf 4228309039)) (node (lf 6376054815) (lf 6272568599774962565128) (lf 6376054815) (lf 6376054815)) (node (lf 3326251) (lf 891795194960723990) (lf 3326251) (lf 3326251))) (node (node (lf 4228128799) (lf 7379562406379015110684) (lf 4228128799) (lf 4228128799)) (node (lf 47833655337027) (lf 8486529204579442917448) (lf 47833655337027) (lf 47833655337027)) (node (lf 131407143526599) (lf 1044936277747367944) (lf 131407143526599) (lf 131407143526599)) (node (lf 3391829) (lf 91264834125856) (lf 3391829) (lf 3391829)))) (node (node (node (lf 13221601413) (lf 123155771523079) (lf 855785095410728998) (lf 13221601413)) (node (lf 1351139264859291660) (lf 1026943871886327852) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 7449731147) (lf 134700240994326) (lf 7449731147) (lf 7449731147)) (node (lf 958517) (lf 7305703363693911605260) (lf 958517) (lf 958517))) (node (node (lf 1433759) (lf 116553870163979) (lf 972874282441506864) (lf 1433759)) (node (lf 169332575739924) (lf 1026920777309962294) (lf 169332575739924) (lf 169332575739924)) (node (lf 1549287205854937160) (lf 134703328395332) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 3178765) (lf 7453376399873705295892) (lf 3178765) (lf 3178765))) (node (node (lf 12416360585) (lf 125359359058020) (lf 8191327255104513048646) (lf 12416360585)) (node (lf 106115691421881) (lf 136354475212858) (lf 106115691421881) (lf 106115691421881)) (node (lf 1859683) (lf 7231817306008113594376) (lf 1859683) (lf 1859683)) (node (lf 3359031) (lf 792723704705843226) (lf 3359031) (lf 3359031))) (node (node (lf 10625612834976808796176) (lf 8412670146501176623132) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 1035941177349128326) (lf 123159932780630) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 8121032807) (lf 891787498379329544) (lf 8121032807) (lf 8121032807)) (node (lf 3277151) (lf 909835981346619424) (lf 3277151) (lf 3277151)))) (node (node (node (lf 13490004101) (lf 94563771711499) (lf 882796791798988838) (lf 13490004101)) (node (lf 846773498580074636) (lf 109955995090996) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1728595) (lf 134703328296992) (lf 1728595) (lf 1728595)) (node (lf 16712130743) (lf 8191264172823892541452) (lf 16712130743) (lf 16712130743))) (node (node (lf 11879456909) (lf 900825487650652224) (lf 909835988728627270) (lf 11879456909)) (node (lf 135802102669463) (lf 8486403093894271664182) (lf 135802102669463) (lf 135802102669463)) (node (lf 12765570287955625000986) (lf 5460866824533992112136) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3162391) (lf 7010456384819777716246) (lf 3162391) (lf 3162391))) (node (node (lf 120407194837147) (lf 774704901707366428) (lf 120407194837147) (lf 120407194837147)) (node (lf 13356277955) (lf 981890277923536960) (lf 13356277955) (lf 13356277955)) (node (lf 59930430971973) (lf 792723703497883656) (lf 59930430971973) (lf 59930430971973)) (node (lf 3375425) (lf 882806692369694746) (lf 3375425) (lf 3375425))) (node (node (lf 15235080355) (lf 94561892728876) (lf 15235080355) (lf 15235080355)) (node (lf 48933166948361) (lf 1117019166458445926) (lf 48933166948361) (lf 48933166948361)) (node (lf 1117020816129425608) (lf 5682263784414951669772) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3162479) (lf 972868789983707174) (lf 3162479) (lf 3162479))))) (node (node (node (node (lf 1138821) (lf 3219847) (lf 118759605174360) (lf 1138821)) (node (lf 127005875298467) (lf 94563771826220) (lf 127005875298467) (lf 127005875298467)) (node (lf 1044945627757707400) (lf 1103463281961631756) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16040911055) (lf 828747003226963980) (lf 16040911055) (lf 16040911055))) (node (node (lf 10537279629) (lf 15032811531) (lf 7453376411968333201450) (lf 10537279629)) (node (lf 16040452263) (lf 1035937872303685684) (lf 16040452263) (lf 16040452263)) (node (lf 119311307530437) (lf 1103490771497566246) (lf 119311307530437) (lf 119311307530437)) (node (lf 2007261) (lf 891794094777696276) (lf 2007261) (lf 2007261))) (node (node (lf 46732801122323) (lf 954873081225707592) (lf 7453367415764194721854) (lf 46732801122323)) (node (lf 1414164371814563866) (lf 900825483422728250) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 14832853149) (lf 6493920521460625080328) (lf 14832853149) (lf 14832853149)) (node (lf 3211559) (lf 7305703369191469744150) (lf 3211559) (lf 3211559))) (node (node (lf 121506572230797) (lf 8043600157037493141532) (lf 121506572230797) (lf 121506572230797)) (node (lf 125908377182403) (lf 9150539933640156676168) (lf 125908377182403) (lf 125908377182403)) (node (lf 108203214782563847118798886) (lf 8191120055436793167880) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3195211) (lf 8781559990880253329434) (lf 3195211) (lf 3195211)))) (node (node (node (lf 872488965) (lf 15033491467) (lf 1071967772995338314) (lf 872488965)) (node (lf 90067113590792198824411146) (lf 8412616112101741101100) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 120959836651660) (lf 134700106776596) (lf 120959836651660) (lf 120959836651660)) (node (lf 2007251) (lf 765702106002046988) (lf 2007251) (lf 2007251))) (node (node (lf 81605370723245044590002182) (lf 981884783653765174) (lf 7453367408067613327408) (lf 81605370723245044590002182)) (node (lf 3959857203) (lf 1117012562409111604) (lf 3959857203) (lf 3959857203)) (node (lf 52232641470487) (lf 134702926594110) (lf 52232641470487) (lf 52232641470487)) (node (lf 3318163) (lf 7453277320681902964756) (lf 3318163) (lf 3318163))) (node (node (lf 10256777044239291965446) (lf 119856096297046) (lf 891820483728162884) (lf 10256777044239291965446)) (node (lf 106115691372703) (lf 123159530078266) (lf 106115691372703) (lf 106115691372703)) (node (lf 123160269373646) (lf 7305586267904576503816) (lf 123160269373646) (lf 123160269373646)) (node (lf 3457325) (lf 8560289131788860375062) (lf 3457325) (lf 3457325))) (node (node (lf 6375596059) (lf 1008911880116764700) (lf 6375596059) (lf 6375596059)) (node (lf 56630151012419) (lf 1026937269984608340) (lf 56630151012419) (lf 56630151012419)) (node (lf 131407143297191) (lf 855758701360300040) (lf 131407143297191) (lf 131407143297191)) (node (lf 3539285) (lf 104465953177632) (lf 3539285) (lf 3539285)))) (node (node (node (lf 1105927) (lf 1116978478555529244) (lf 101166210482214) (lf 1105927)) (node (lf 97318390292621) (lf 9150620983040286703660) (lf 97318390292621) (lf 97318390292621)) (node (lf 13893198023) (lf 1103489670912180246) (lf 13893198023) (lf 13893198023)) (node (lf 2023543) (lf 909828289194442764) (lf 2023543) (lf 2023543))) (node (node (lf 1187857) (lf 119856096297018) (lf 909831590682116158) (lf 1187857)) (node (lf 34638307581975) (lf 7822284278442500816950) (lf 34638307581975) (lf 34638307581975)) (node (lf 15101272277) (lf 134703462613062) (lf 15101272277) (lf 15101272277)) (node (lf 3293453) (lf 8560181044298291658772) (lf 3293453) (lf 3293453))) (node (node (lf 101165137297544) (lf 126458870415371) (lf 999910174259544138) (lf 101165137297544)) (node (lf 869299194305118384) (lf 7822320312737077985344) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1876195) (lf 90169080545288) (lf 1876195) (lf 1876195)) (node (lf 3522871) (lf 1044925283839049754) (lf 3522871) (lf 3522871))) (node (node (lf 1335331) (lf 1035913683047989276) (lf 1335331) (lf 1335331)) (node (lf 57729259987013) (lf 126458870415446) (lf 57729259987013) (lf 57729259987013)) (node (lf 7047258185) (lf 909801896888844296) (lf 7047258185) (lf 7047258185)) (node (lf 3375461) (lf 1044943972181000224) (lf 3375461) (lf 3375461)))) (node (node (node (lf 106507) (lf 123156846141484) (lf 8560181054193896308774) (lf 106507)) (node (lf 4228259887) (lf 125351036928052) (lf 4228259887) (lf 4228259887)) (node (lf 6107619411) (lf 134705073340448) (lf 6107619411) (lf 6107619411)) (node (lf 13872496543863466164312) (lf 738672812193136660) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1543675923) (lf 954868679756480523) (lf 1044943977549987910) (lf 1543675923)) (node (lf 135802505322647) (lf 8412670160794827784246) (lf 135802505322647) (lf 135802505322647)) (node (lf 122610379350171) (lf 738667313829609480) (lf 122610379350171) (lf 122610379350171)) (node (lf 3326231) (lf 891795194289324054) (lf 3326231) (lf 3326231))) (node (node (lf 8043492070650799079562) (lf 1008900885000323100) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 13624729795) (lf 1116998268757917760) (lf 13624729795) (lf 13624729795)) (node (lf 13134604257418382426180) (lf 909817293809729544) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3547567) (lf 972878684917268506) (lf 3547567) (lf 3547567))) (node (node (lf 125905692565667) (lf 94563771777068) (lf 125905692565667) (lf 125905692565667)) (node (lf 57729796874249) (lf 1103464381204840456) (lf 57729796874249) (lf 57729796874249)) (node (lf 15235375275) (lf 6272559594774731063308) (lf 15235375275) (lf 15235375275)) (node (lf 3482023) (lf 855777398695116842) (lf 3482023) (lf 3482023)))))) (node (node (node (node (node (lf 286725) (lf 3506547) (lf 855780697230000176) (lf 286725)) (node (lf 125355399856260) (lf 819749694074175532) (lf 125355399856260) (lf 125355399856260)) (node (lf 128106595147973) (lf 1103475376321282056) (lf 128106595147973) (lf 128106595147973)) (node (lf 7315693613) (lf 7305577262904345001996) (lf 7315693613) (lf 7315693613))) (node (node (lf 1269899) (lf 1116987273641295883) (lf 8781559997477323096102) (lf 1269899)) (node (lf 4228243495) (lf 105558888153140) (lf 4228243495) (lf 4228243495)) (node (lf 14698569875) (lf 134702926430270) (lf 14698569875) (lf 14698569875)) (node (lf 136905775325369) (lf 6125012668180596998164) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 10403094675) (lf 123158187737095) (lf 1044946176573243466) (lf 10403094675)) (node (lf 9076653869361651826838) (lf 1035927976699150390) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 999920078253867162) (lf 7010393326728413020168) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3293467) (lf 891802896239738902) (lf 3293467) (lf 3293467))) (node (node (lf 18143888236565) (lf 900805692213329948) (lf 18143888236565) (lf 18143888236565)) (node (lf 46734143692867) (lf 1026943873228505152) (lf 46734143692867) (lf 46734143692867)) (node (lf 128108474179749) (lf 828753600028393480) (lf 128108474179749) (lf 128108474179749)) (node (lf 3342661) (lf 7969849208440028119066) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1204359) (lf 3473789) (lf 909831589339938878) (lf 1204359)) (node (lf 8486322024707295297670) (lf 1116987273641410604) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12175256455500754599946) (lf 1103473177566429196) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 15973810352) (lf 693631313797922828) (lf 15973810352) (lf 15973810352))) (node (node (lf 11611119757) (lf 126450682724363) (lf 8560199070791429079082) (lf 11611119757)) (node (lf 35737416605713) (lf 1026937269984591924) (lf 35737416605713) (lf 35737416605713)) (node (lf 119311307415701) (lf 1103512761730449446) (lf 119311307415701) (lf 119311307415701)) (node (lf 210014640652382) (lf 101166076821524) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 10182981046450943836164) (lf 123158725189704) (lf 7969885257028256448574) (lf 10182981046450943836164)) (node (lf 105565801250972) (lf 1026926274868150330) (lf 105565801250972) (lf 105565801250972)) (node (lf 14832803997) (lf 666607517010395144) (lf 14832803997) (lf 14832803997)) (node (lf 3457321) (lf 999900282413105174) (lf 3457321) (lf 3457321))) (node (node (lf 990895282651873428) (lf 864776894657544220) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 125907571875973) (lf 1117002666804428872) (lf 125907571875973) (lf 125907571875973)) (node (lf 128108608643239) (lf 855785093397463048) (lf 128108608643239) (lf 128108608643239)) (node (lf 3178833) (lf 108862657576992) (lf 3178833) (lf 3178833)))) (node (node (node (lf 4630683653) (lf 85771235573788) (lf 1071975469576732760) (lf 4630683653)) (node (lf 783720904639398026) (lf 9150539918246993887276) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1695823) (lf 1103489670777962516) (lf 1695823) (lf 1695823)) (node (lf 1859795) (lf 90169349373964) (lf 1859795) (lf 1859795))) (node (node (lf 1695889) (lf 1035927979182309430) (lf 7969885249331675054128) (lf 1695889)) (node (lf 3959840803) (lf 1117018059967332404) (lf 3959840803) (lf 3959840803)) (node (lf 103367511432038939215151174) (lf 134704671424600) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3547567) (lf 101165002522644) (lf 3547567) (lf 3547567))) (node (node (lf 819742003734659206) (lf 126450683002891) (lf 999906875724660804) (lf 819742003734659206)) (node (lf 864796144030826654) (lf 126450683002938) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 122610177917086) (lf 8559964864919107715080) (lf 122610177917086) (lf 122610177917086)) (node (lf 3309873) (lf 882790193923620890) (lf 3309873) (lf 3309873))) (node (node (lf 12819095707) (lf 900805693153017884) (lf 12819095707) (lf 12819095707)) (node (lf 98531217821735768226848774) (lf 9150566961834990714964) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 9076870068535266164902) (lf 7453367386077380771848) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3178841) (lf 909831583300042784) (lf 3178841) (lf 3178841)))) (node (node (node (lf 1122439) (lf 819749699509993516) (lf 7305766428382346068006) (lf 1122439)) (node (lf 97318390243469) (lf 100061329932340) (lf 97318390243469) (lf 97318390243469)) (node (lf 16040845519) (lf 1103509462121775126) (lf 16040845519) (lf 16040845519)) (node (lf 974951) (lf 882782498147827724) (lf 974951) (lf 974951))) (node (node (lf 2214731785) (lf 125351036928007) (lf 891820490707484740) (lf 2214731785)) (node (lf 11437512784544503480342) (lf 8486367065097252634678) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 15101272265) (lf 134704670638160) (lf 15101272265) (lf 15101272265)) (node (lf 3260687) (lf 972858889278717972) (lf 3260687) (lf 3260687))) (node (node (lf 1269787) (lf 1035953267949748324) (lf 8560289168072744091736) (lf 1269787)) (node (lf 1597507) (lf 9150485886046581620800) (lf 1597507) (lf 1597507)) (node (lf 15504007331) (lf 909801896485847048) (lf 15504007331) (lf 15504007331)) (node (lf 3506491) (lf 7453232287984164061210) (lf 3506491) (lf 3506491))) (node (node (lf 6644129827) (lf 1026943870812586012) (lf 6644129827) (lf 6644129827)) (node (lf 57730333745223) (lf 1026943874973335642) (lf 57730333745223) (lf 57730333745223)) (node (lf 16712016103) (lf 999873890375827464) (lf 16712016103) (lf 16712016103)) (node (lf 3539301) (lf 765703207124287526) (lf 3539301) (lf 3539301))))) (node (node (node (node (lf 155659) (lf 3408249) (lf 972874287541846064) (lf 155659)) (node (lf 3691307043) (lf 1008906383632285740) (lf 3691307043) (lf 3691307043)) (node (lf 128106595147913) (lf 891787500862357512) (lf 128106595147913) (lf 128106595147913)) (node (lf 7449927727) (lf 8191020978444014092300) (lf 7449927727) (lf 7449927727))) (node (node (lf 24740957921293) (lf 109960223064116) (lf 8191327237512327004198) (lf 24740957921293)) (node (lf 11879702695) (lf 1035933474257109044) (lf 11879702695) (lf 11879702695)) (node (lf 51133264076821) (lf 16443015248) (lf 51133264076821) (lf 51133264076821)) (node (lf 1121531563521802424) (lf 7453178241490100633620) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 12013723795) (lf 1026926277217255488) (lf 127555697705040) (lf 12013723795)) (node (lf 16711622839) (lf 8486484158687564480566) (lf 16711622839) (lf 16711622839)) (node (lf 1810525) (lf 8190984947447971807240) (lf 1810525) (lf 1810525)) (node (lf 3178785) (lf 828753600967917590) (lf 3178785) (lf 3178785))) (node (node (lf 18143888187405) (lf 1026906483658752028) (lf 18143888187405) (lf 18143888187405)) (node (lf 46734143692805) (lf 9150611986836148224064) (lf 46734143692805) (lf 46734143692805)) (node (lf 1099005867796758692) (lf 7453232278088559411208) (lf 1099005867796758692) (lf 1099005867796758692)) (node (lf 3260743) (lf 7453376403172240179226) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1335435) (lf 3383707) (lf 1044939578161299518) (lf 1335435)) (node (lf 7046832137) (lf 8043645201829859950636) (lf 7046832137) (lf 7046832137)) (node (lf 1663171) (lf 1103490769752735756) (lf 1663171) (lf 1663171)) (node (lf 974899) (lf 101164465258508) (lf 974899) (lf 974899))) (node (node (lf 385041) (lf 100059450884107) (lf 909828291610361904) (lf 385041)) (node (lf 12953460911) (lf 15033090100) (lf 12953460911) (lf 12953460911)) (node (lf 9003002017000365523092) (lf 1103512761998884906) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1720439936224313406) (lf 828753600833699860) (lf 1720439936224313406) (lf 1720439936224313406))) (node (node (lf 14295474325) (lf 1117002668079775816) (lf 7969903271426765963326) (lf 14295474325)) (node (lf 35738356211759) (lf 109956934729786) (lf 35738356211759) (lf 35738356211759)) (node (lf 6376087639) (lf 8781316786604770230280) (lf 6376087639) (lf 6376087639)) (node (lf 3244331) (lf 7969849206241004863510) (lf 3244331) (lf 3244331))) (node (node (lf 1302559) (lf 1026906483658801180) (lf 1302559) (lf 1302559)) (node (lf 8412670170696942895236) (lf 1026943873765376072) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 135805324288199) (lf 101164197216264) (lf 135805324288199) (lf 135805324288199)) (node (lf 3293521) (lf 101166210138144) (lf 3293521) (lf 3293521)))) (node (node (node (lf 13221568645) (lf 85767678558219) (lf 8191120071929467584550) (lf 13221568645)) (node (lf 59926403964941) (lf 1008926174841880620) (lf 59926403964941) (lf 59926403964941)) (node (lf 7449747535) (lf 1103503964429336596) (lf 7449747535) (lf 7449747535)) (node (lf 991349) (lf 7453232280287582666764) (lf 991349) (lf 991349))) (node (node (lf 1302663) (lf 109955995090951) (lf 8191264192615101841456) (lf 1302663)) (node (lf 100067571941522) (lf 100061329965110) (lf 100067571941522) (lf 100067571941522)) (node (lf 66526426882133) (lf 1103492972131467326) (lf 66526426882133) (lf 66526426882133)) (node (lf 3227913) (lf 7305793440084505690132) (lf 3227913) (lf 3227913))) (node (node (lf 12416376969) (lf 123159933182042) (lf 972886377069412422) (lf 12416376969)) (node (lf 175926223028272) (lf 1117012562409111610) (lf 175926223028272) (lf 175926223028272)) (node (lf 15101313244) (lf 6272586614173472079880) (lf 15101313244) (lf 15101313244)) (node (lf 3473717) (lf 972862187813208090) (lf 3473717) (lf 3473717))) (node (node (lf 14966841503) (lf 9150485866255372320796) (lf 14966841503) (lf 14966841503)) (node (lf 8486430125394151096454) (lf 8486529211176512684116) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 57731273498697) (lf 8560172030501967134728) (lf 57731273498697) (lf 57731273498697)) (node (lf 3440987) (lf 909834881834975264) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1122313) (lf 900814488306286599) (lf 8560145025396877279270) (lf 1122313)) (node (lf 792728653582860428) (lf 1035927976698888244) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 184723389923344) (lf 1103490770692259866) (lf 184723389923344) (lf 184723389923344)) (node (lf 7986798647) (lf 7969885229540465754124) (lf 7986798647) (lf 7986798647))) (node (node (lf 5436088337) (lf 126453166161978) (lf 999906881764573252) (lf 5436088337)) (node (lf 105015777091735) (lf 8043681236124437119030) (lf 105015777091735) (lf 105015777091735)) (node (lf 1794139) (lf 1103509466550960216) (lf 1794139) (lf 1794139)) (node (lf 3195157) (lf 738675011350642710) (lf 3195157) (lf 3195157))) (node (node (lf 85232590957989897477251082) (lf 1117019160754192486) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 6644342851) (lf 8412670166292385923136) (lf 6644342851) (lf 6644342851)) (node (lf 59930430972003) (lf 1044909887320227848) (lf 59930430972003) (lf 59930430972003)) (node (lf 3277119) (lf 7305703371390492999706) (lf 3277119) (lf 3277119))) (node (node (lf 15235063971) (lf 9150611967044938924060) (lf 15235063971) (lf 15235063971)) (node (lf 57729796874309) (lf 9150621008329054142554) (lf 57729796874309) (lf 57729796874309)) (node (lf 15638241481) (lf 8560262102494514708488) (lf 15638241481) (lf 15638241481)) (node (lf 3457383) (lf 891803996690890790) (lf 3457383) (lf 3457383))))) (node (node (node (node (lf 548883) (lf 3506553) (lf 108864000524358) (lf 548883)) (node (lf 6912663591) (lf 864785690750566444) (lf 6912663591) (lf 6912663591)) (node (lf 128107668906121) (lf 1103503963624030216) (lf 128107668906121) (lf 128107668906121)) (node (lf 1958063) (lf 7453160222693544607756) (lf 1958063) (lf 1958063))) (node (node (lf 9887652997286160605194) (lf 119852807651339) (lf 999900283755282474) (lf 9887652997286160605194)) (node (lf 12819226795) (lf 981894675969933364) (lf 12819226795) (lf 12819226795)) (node (lf 102762974708232082422267924) (lf 134706147655790) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 958557) (lf 747678904554356756) (lf 958557) (lf 958557))) (node (node (lf 7748434236364146507923) (lf 1035933476740448320) (lf 1044957171689521246) (lf 7748434236364146507923)) (node (lf 32439015923739) (lf 1117015865104990262) (lf 32439015923739) (lf 32439015923739)) (node (lf 15101305051) (lf 666607513789169672) (lf 15101305051) (lf 15101305051)) (node (lf 3293473) (lf 8191102048734865047574) (lf 3293473) (lf 3293473))) (node (node (lf 103914386186389) (lf 7084369465202851627036) (lf 103914386186389) (lf 103914386186389)) (node (lf 117111478853827) (lf 1008922878185996360) (lf 117111478853827) (lf 117111478853827)) (node (lf 57731273252903) (lf 7231889363602151653384) (lf 57731273252903) (lf 57731273252903)) (node (lf 3457353) (lf 7969903251635556663322) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1597603) (lf 3539327) (lf 1044943976207810630) (lf 1597603)) (node (lf 1400875) (lf 7822320301741961707564) (lf 1400875) (lf 1400875)) (node (lf 14832722061) (lf 1103509461450686476) (lf 14832722061) (lf 14832722061)) (node (lf 13651122103079349665842) (lf 909804095509102604) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 647179) (lf 900819990092513334) (lf 1044936280431722544) (lf 647179)) (node (lf 12953460881) (lf 123159932780596) (lf 12953460881) (lf 12953460881)) (node (lf 52232775720983) (lf 134701986218032) (lf 52232775720983) (lf 52232775720983)) (node (lf 3227907) (lf 7453250299084138692628) (lf 3227907) (lf 3227907))) (node (node (lf 1237015) (lf 123159530528852) (lf 1044939574134571070) (lf 1237015)) (node (lf 4228309023) (lf 1117002666804314170) (lf 4228309023) (lf 4228309023)) (node (lf 12913148743045081579550) (lf 828744803935240200) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3375405) (lf 8191246163922941165590) (lf 3375405) (lf 3375405))) (node (node (lf 6375612447) (lf 7822284264148849655836) (lf 6375612447) (lf 6375612447)) (node (lf 47834058006599) (lf 9150611991234194735176) (lf 47834058006599) (lf 47834058006599)) (node (lf 131407143526567) (lf 7231979435594699227144) (lf 131407143526567) (lf 131407143526567)) (node (lf 3424597) (lf 909820588183601184) (lf 3424597) (lf 3424597)))) (node (node (node (lf 11074183301) (lf 123155772399644) (lf 882806693175001126) (lf 11074183301)) (node (lf 1351139265060642828) (lf 1117015864433901612) (lf 1351139265060642828) (lf 1351139265060642828)) (node (lf 6375989319) (lf 134701181485078) (lf 6375989319) (lf 6375989319)) (node (lf 2040053) (lf 7453277316283856453644) (lf 2040053) (lf 2040053))) (node (node (lf 1695903) (lf 116557561364538) (lf 1044931877553176624) (lf 1695903)) (node (lf 1499191) (lf 1035927976698921014) (lf 1499191) (lf 1499191)) (node (lf 1549304248486510664) (lf 1103500669115629636) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 3195149) (lf 891794095449096212) (lf 3195149) (lf 3195149))) (node (node (lf 14563844233) (lf 125359358771211) (lf 8560262136579375169606) (lf 14563844233)) (node (lf 106115691421873) (lf 1035953265466703930) (lf 106115691421873) (lf 106115691421873)) (node (lf 6913040483) (lf 7305604282303086018568) (lf 6913040483) (lf 6913040483)) (node (lf 3408183) (lf 101166076870682) (lf 3408183) (lf 3408183))) (node (node (lf 1297054836638056464) (lf 9150539909450900865052) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 1646665) (lf 1026940568519524438) (lf 1646665) (lf 1646665)) (node (lf 7047274569) (lf 7969885227341442498568) (lf 7047274569) (lf 7047274569)) (node (lf 3318163) (lf 108857020432416) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13490069641) (lf 94567328825388) (lf 7453376409769309945894) (lf 13490069641)) (node (lf 1433647) (lf 116553870164020) (lf 1433647) (lf 1433647)) (node (lf 5839167571) (lf 134703462531104) (lf 5839167571) (lf 5839167571)) (node (lf 16577781943) (lf 8560199054298754662412) (lf 16577781943) (lf 16577781943))) (node (node (lf 11879456905) (lf 900825483422728203) (lf 108863999836230) (lf 11879456905)) (node (lf 105015642841239) (lf 9150485880549023481910) (lf 105015642841239) (lf 105015642841239)) (node (lf 12765570287955624935450) (lf 5534653800828964536328) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3211543) (lf 7453178242589612261398) (lf 3211543) (lf 3211543))) (node (node (lf 120407060603027) (lf 7379472334386467536924) (lf 120407060603027) (lf 120407060603027)) (node (lf 13624713411) (lf 123158187917376) (lf 13624713411) (lf 13624713411)) (node (lf 107598678076773038304280644) (lf 101166076723208) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3408193) (lf 891813891624452122) (lf 3408193) (lf 3408193))) (node (node (lf 12013887651) (lf 864785690750517292) (lf 12013887651) (lf 12013887651)) (node (lf 57729259970569) (lf 9150621013826612281444) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040878283) (lf 666609712812425228) (lf 16040878283) (lf 16040878283)) (node (lf 3285391) (lf 1044926384021766182) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1204357) (lf 3375485) (lf 122058140057694) (lf 1204357)) (node (lf 819750800901554310) (lf 981879282807029804) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1044953874296258696) (lf 1103464381473275916) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 16040927409) (lf 7010456379322219577356) (lf 16040927409) (lf 16040927409))) (node (node (lf 11611021453) (lf 15033524276) (lf 891806190077001770) (lf 11611021453)) (node (lf 16040583343) (lf 1117002666804314164) (lf 16040583343) (lf 16040583343)) (node (lf 119311307530389) (lf 909818392046288934) (lf 119311307530389) (lf 119311307530389)) (node (lf 2007229) (lf 909808493555613716) (lf 2007229) (lf 2007229))) (node (node (lf 29139004465157) (lf 954873077803057163) (lf 882809985938522174) (lf 29139004465157)) (node (lf 1414162721943142426) (lf 954868679756480570) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 15101305045) (lf 828743704423596040) (lf 15101305045) (lf 15101305045)) (node (lf 3227943) (lf 7453277321781414592534) (lf 3227943) (lf 3227943))) (node (node (lf 103914386137229) (lf 1008906382558543900) (lf 103914386137229) (lf 103914386137229)) (node (lf 14295834821) (lf 981894675970048072) (lf 14295834821) (lf 14295834821)) (node (lf 108203214755541699262988326) (lf 828759097586614280) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3244363) (lf 91270471270432) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1409359877) (lf 774704907143184412) (lf 118758262374480) (lf 1409359877)) (node (lf 10994466657705893576714) (lf 8486403088396713525292) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 13557596300) (lf 134701181468692) (lf 13557596300) (lf 13557596300)) (node (lf 2007219) (lf 101166076755980) (lf 2007219) (lf 2007219))) (node (node (lf 1187979) (lf 123157517230134) (lf 882802289357127728) (lf 1187979)) (node (lf 3557187619) (lf 125359358771252) (lf 3557187619) (lf 3557187619)) (node (lf 47834326425623) (lf 134703329247300) (lf 47834326425623) (lf 47834326425623)) (node (lf 3326211) (lf 792714903646765076) (lf 3326211) (lf 3326211))) (node (node (lf 84023517546408279781031942) (lf 15033491542) (lf 7969885260326791331908) (lf 84023517546408279781031942)) (node (lf 864796144030826654) (lf 1026937269984591930) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1008928926708908190) (lf 7453160220494521352200) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3506477) (lf 90170288504858) (lf 3506477) (lf 3506477))) (node (node (lf 4228112407) (lf 8412580074508629049372) (lf 4228112407) (lf 4228112407)) (node (lf 56630687883331) (lf 1035944469373567060) (lf 56630687883331) (lf 56630687883331)) (node (lf 9076870068535266394310) (lf 7969849198544423469064) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3359063) (lf 108863999754272) (lf 3359063) (lf 3359063)))) (node (node (node (lf 73735) (lf 1116978478823964700) (lf 972878685722574886) (lf 73735)) (node (lf 103915460059301) (lf 100059450884148) (lf 103915460059301) (lf 103915460059301)) (node (lf 14966972619) (lf 1103490770423824406) (lf 14966972619) (lf 14966972619)) (node (lf 991351) (lf 101164465651724) (lf 991351) (lf 991351))) (node (node (lf 1140957193) (lf 15032860679) (lf 104465953325118) (lf 1140957193)) (node (lf 11437260579116744491030) (lf 864791189785149494) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 136903762026697) (lf 1103500669249847366) (lf 136903762026697) (lf 136903762026697)) (node (lf 3326221) (lf 8781541973183208931348) (lf 3326221) (lf 3326221))) (node (node (lf 118757323341960) (lf 136354475335800) (lf 1044946171204337738) (lf 118757323341960)) (node (lf 106115624304824) (lf 900825484362317888) (lf 106115624304824) (lf 106115624304824)) (node (lf 15369789635) (lf 747672307484590088) (lf 15369789635) (lf 15369789635)) (node (lf 3359035) (lf 6272640667264605274138) (lf 3359035) (lf 3359035))) (node (node (lf 2886000675) (lf 1116978477548617756) (lf 2886000675) (lf 2886000675)) (node (lf 40136939708425) (lf 136354475212886) (lf 40136939708425) (lf 40136939708425)) (node (lf 8121032777) (lf 8191264170624869285896) (lf 8121032777) (lf 8121032777)) (node (lf 3391845) (lf 111056043720736) (lf 3391845) (lf 3391845)))) (node (node (node (lf 221195) (lf 123156845395979) (lf 909818389563260966) (lf 221195)) (node (lf 7449485359) (lf 126450682773556) (lf 7449485359) (lf 7449485359)) (node (lf 14698586323) (lf 134701315817510) (lf 14698586323) (lf 14698586323)) (node (lf 1693419988264583272) (lf 7305586274501646270484) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 1812111379) (lf 105562176667712) (lf 1071965575314260038) (lf 1812111379)) (node (lf 7010591510958326464662) (lf 8486457137089800208438) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 122610245066955) (lf 6124949611188743929864) (lf 122610245066955) (lf 122610245066955)) (node (lf 3162395) (lf 909809593067241494) (lf 3162395) (lf 3162395))) (node (node (lf 981871590655615114) (lf 8412490002516081475612) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 14161600707) (lf 1008926176184057920) (lf 14161600707) (lf 14161600707)) (node (lf 13134604257418583777348) (lf 90169080938504) (lf 13134604257418583777348) (lf 13134604257418583777348)) (node (lf 3178821) (lf 999900282681540634) (lf 3178821) (lf 3178821))) (node (node (lf 125905692565637) (lf 981879282806980652) (lf 125905692565637) (lf 125905692565637)) (node (lf 57730333745161) (lf 1103466580228128776) (lf 57730333745161) (lf 57730333745161)) (node (lf 15973761226) (lf 6493920523659648335884) (lf 15973761226) (lf 15973761226)) (node (lf 3359091) (lf 909820594223661098) (lf 3359091) (lf 3359091)))))))
set_option maxRecDepth 524288 in
private def p38223 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ac14780daa6270fc423549b5869a26d2988c4670a8d4c3e121801502d54c3605e86e110361e9c97b530b807a0252984c28f0c494c16224805f06e24c12983c05f260b0f941e2530384ce4952375c6eb01794c0602f813aa5ff178410352fd85ae087a97dd2750f554be637080bca5ef0f9423548019046200431b52f590161be496552f386622b3a978c6f510361c3c0ec52ef85660d82976c31506714bae3fb871503ad1dbe3fb876ea5d30d2c12482b8a5cf04040dc8081062a0b740b592cb24b21c0a972c3690896490600c80bd24821ad2971c7d70e654a7e177929ea5bb06ec03f92dc8f07202c3c152e18406081c96fc1eb04e11e4e3b98792a5bb0ce40b587710fae1c1a932d26501794b6e029826125b307ac10052d78dc602f296ac2930c414b4e07a82b8a5a30acc138524f83d2493a967c05f01be024403992cda4ea1b62965c101027108f618a823ca45b01ac91652c985220d1294dc64f25354b1e1528352a58b0cb41a752c3865a485a960c72d103a1c440ec52bf90621d864118760a57b017c07381b303aa04e495dd2590e254ae63fb8730a56f1ec43b986dea56b1ccc3eb86dca567113c23852b181ea099c15c52af84920aaa956c08501ea099c93552ab90221de2954c28f043d4a9e33f92a58d36203c4118820a5471d3c393c7fd0e4d4a86188835e8d8b1b143dd522d851e48b294fc35906814a763a482d18caa0b4294dc65f0cfd4a6641887cd90461f3294bc6650cfe0b84115834ea52b4964397481190262042374c6e901791ed641187b4a3fb195415e82d28ebf0d3c8fe875ea5270af41685291838e0d22947c5cd23054a361618333063520b6417882d241d4a2e1508628a513119c2a1528781e6498a942c169242f195490b52838542189290bc2bd242d1c8603186e70e4202f4306821aa50308fc93fc0bd24821cb2395c81b0e5549f61a58340a4f7077c2cc821aa4f3202c38f52778e2649d640586cea4e7018405e9257027d49c6417875ea4df035c1a4526d8caa0b44906867e8daf207436b51878c6e1a6c8c387fe8d931b2435547238c6e1c8c3ee526b80a602a238ec71d24d3207439652678362062405e809324cb1b8440d86d4a4c7021402480a88d831e4c05e86c10dd5498637280bca4bf202c3c6525d86e213041e4525ba4ae02f235dc6bb0179496640586f8a4af1be440586e48d771aec3734747817a1ba415586bd8d7a1d1a92ac0530401494e40d86f4a4a3018491d5231817a48c4365524f853601ac176821ea49b1fdc382524b8696075235dc6bb0df604e2924c1b902711c6e40d871aa48f0c2c1b246b38d661bd2922c81d0e011e2640d8788a48702f490586e0a4832074371523f8696111c0ea80bd24621c3a0bfc08702fd48f606182b8a47702f437086b38d6648e638781d6a46f1bec3fb8720a46b1bd440d86caa4671c44377c81d0ddd1c8e41787fe84171c8c05e86bd0dd1080e10180210415060e043810d030548c640d86e0a45f030c0628348a45b07a410f522b80d60a6c0f48220a45314ac2a752278cbe1aa4912d17b0cf9488e036837507a1488601180370401487e35486c9905a1b2440fc81f0d3516261d08588a43b021c0c1517f8cbe45fa90dc4630a950d0e2e5862086830d0c06a8340a433035c1a2475d8cb60e7c29284aa8d8f1b1c3ae521786361d7c364874905a147ae8f5875e83e707cc0fa864ca42b138c32b83110d1d1b163628816a4270c8c32d86a2a4230274222520f8cbe1aaa906c80f0e97208c3a546c390221b0c3bc834ea4171acc904c7a708d9481e33683b9098d481633a92038cae0c3c34751f5839e47d41a252018cea195c186868ea3c3195c8f051ffa35e00e28fec6c90ee947ee33586aaa3f31dd43aac82f0ea947de29386a2a3eb03642a251f389d6477a8f8c5f30c4147be28e86a28e9b1d341a886c30ef147b641691eb905e1d228f4c2d323631a6c8d8874c8d03193c34051e78a361a8a8f2c2bb042e0b82401c8030c6d1ede40987b6a3c71ecc3e5c82f0f9547862f3868aa3bf195c2f9868aa3bb131c3d987bf905e1efa8edc8130e99476615b82af01b5475e31d918ea3ab0c8c35151d3852e091a8e8c525075210ea8e7c39300321dfc40d86b0a39b146c218843aa39719642c451c98cd60cc417051c78ca6133423b8492a38b47146f283e31bad47168de8de907ce37528e1c0c3018e14fa8e0c463039a14fa8dfc3210d4546f61fc83e11bb50f3603683cc80030024002800108960f8425c83c3027646ee3c791b98fee1bea8dbc3cf0b4b16942d7864ca36b19442bf91b38d361f848d8c813104946be0f681ef0c9946b6036845d079946ae036868b0ce60f528d4c6210c520a4c8d3c46701b546960858488a347148422051a1889211ba8cfc52108891a4e2728692a33b195c349519b80ce03dc03c519980ce105403c454188d61e2440d87a68a7b150406b853ca32f1a6c1a7882110461dda8cac52923270c9435151918c7a463e191918d8a521a8a8c5c4f323131a6c3e59187905e207a8c2c1f1048d460e327867f0af2203c3efc8230fbd460629086a2a2ff19fc8bec6a922f720348bcc82f105945de08a817ca2eb193c3328680a2e712042418038a2e30b0c1958318a2df07c414a8226a2db11f4279516b960613445785169842e08c233ec64f0cf9) (ReplayFast.packedGroup 6 0x2086414869a9013208434d4807904e1a6a402c8250d3518de40486368fff201c31b47f3900a18da35fc7ff0c6d18263f9860880331afc00c46b98d72006235bc6b700311ad635a80188d631ac400c5361862a06ec1418338a49304040309248a68b06c49a252a980d64aa2949c6552525474e04491d2a3c3016c8cc458b8cb2162a10fc06b043d089e0358226844701ac111422180d60882112c06b0449091e0448246a30b02248c2468b8cae1a2a256c65b09590f3e03683ce828f01a40a340a9810a02a22c7c6590b1d163632c858c8963196c25844ab8cb612aa257c65b095d01e603380788d1b195c34646918cae1a42347c6570d1d45de043917682fb021c0be417b810e05ea0c0c08703010f4603683d087a701b41e951ad8ce647828cdc37d235945be026919aa10f01ac8b741a580ce111c06d829f210e113c83f40bd817a069483490b9269e053c86e534d84fa359c9a68d0a8e67092410041a5817a06947b89053212601fc0dd8315050e077c12187330fae1c1c8578fbb268a052c75e534580fe03fc0c3816a834b06949a2935fa6aa41329aec56900714d6e3a7873d8ffa1cf29a2c1a5017a4d749a29359845235629a2d35b26b2052c9a2535d84fa363c7b38fb301d206ec18a834d26ae3acc0a5905aa6b709f40ef80ff0e5a061c1148d66a6b308a46925357830e16240ea512f864209b20d2c0bd034a053c85741a5817a1c0489793528347069435081a2a6a7053c84a534d81c6092c0c49346a6934d240c481871c114d2671b818d1d3d4d1e040831504861ccc3eb86dd0e5a0014048512fa25e4c3e0a78f78a25f077c13e912f0e5a03fc931c14f02923b12897c14f0292333e7e081871d891cb604081bb062a4d240b54701829e416a2c4c0810e2a1c443fb881d0e621c0498740bd817a1cb483490b91f064264796827b00fe077c7e380ed0b1239841258189047e1ccc3eb86dd0122010c3a1cecb0df3055486e4589a1ba01240798f8303be04040dc807f04f6018c0338589047e1cbc40586f9045601e4898815b081e04ec89784b92245162602480f3199e092493190270a524cdc0aa81a706460c4c10082030ac217c42c4472d8e5a3dc482990931e3e01fc18a828703be4d1a396c6f50e861cb47b68f1b1ca2038c7db834d03124d2e0dd926b25760752396c27d0102077c3968ef71c2e06ec18a80e30496090c39987d70dba1c1c77f8189012200140b5472d83be020413e934b1c4a3d2c071824b069a08fc396881d0e8a0aaa9a5c1df010209f418a934784864b2e39792af90161be4935474384fa41347b38f151c9e02040dd83150202092c12087330fae1c1c1de816a8deb1db49658f6d1e3606ec079827d24d61bd440d870f0e863edc076834d03aa06149579262a5974b2c77b934701da3d2a9a3c2dd037e077c13e8f4b069a4d2c40593471ef14d2e04080f30e261cbc0ea823f030a0924931534780c61be49a092ed82aa3a3a965c1df010209f40dd831504861cbc396880b103a1be4388876b259603b477f82dd05524bb2965c1bb24d63c8c77f834d03aa061c0aa8e80a4d706ec03182dd25951db67b3876d01e241fa3b6d04d062a03cc13e926b030a498c3b682490e5a20743a28fb325830d34155526b9e2a04040dd8315010205ac380881d0e224cbc7d940bd817a4d42367c6cf10161c4c0eb5255806e00d4104871fa3a204d2382c7a708dd02f605e871f20a641346c78f671e2a020418a80e903760404382816b1f660d340c38eb325820144040827d048609040ee824904023fc23b6c081010a0904124926b1fe11b8e397872d1016207437c86e326a604ea382c315010209f438287f70e62090c12081dd049249547f846fb8376017c18a808104fa4b2c37d86f90fee202c398876d04820a94976471fa68e1c7a97ac0ff1d011c7e9a5828700c601fc0dd871f062a077c121872f0e5a202c40e86f90ed64bb49ab92cb1e3d1c7e9aa9092817b4d4405e934720a641346c78f671c9e09f4040831501d200f412582410e661f5c36e8091077b06247d940bda69a4d4403f81bb017a414c8268d8f1e2a393c13e831500be092c12092f50e5d02f60dd807f00c60a1c9ac8da321263c7c72b831503be040406f803d04861cbc396880b103a1adc38f86e30032086c05e8367077a164422390c307ab01b41ea5359850e06ec03f9355062a077c121872d103a1dac976935784520d346b35355845236629a9c52d01794d4683490b9269f08a46dd534d9ece4d2e6ac82291ee14d2612192b9a5721c129a3c2dd1e3e08a469f47718fae1dc29a2d0af268708a46d647a58ee61e9237fc81b0dfd4d0607e8138a417482c37a533f889211aa99ec0ef24854cee0f48206a673030c0638546a4ff49fc121533780ce013403c533596fe0cb45a546e78dce02f2999c1fb0071499e0709266a5cf018c973533189ce154a97ec40f00f149969328094934f265419889a68de71fdc37946e580be02f402f86e510161be497e8138a65f0d340ea532d810249ca995c5b30c414ca63c486caa64f017c04186c126094c96922878aa64702140458440a643193c8bf531f8f161e7640e879ca63b022414680daa6370ad406d525780be4c6a3c6c0bd24ae04ea370c0bd0dc21b9440d880b0d961e3498dc07300120f0a98cc2f906914c5e0468440a62b)) (q (ReplayFast.packedGroup 6 0x8ac11481df00c609e40408d671f523f047f180f3009201e40aa814f23c2103c74f8eff1fbe3f3c7ea80ff037203c402392e4a60300a410052b982d64ae412152fd8a4a1a8a97cc46525bb0dd41e752398b0e10ea8afd15f0b2e16548a6923922c14b3e1b483c4a4ab330c35151ab9c6e4d248d58e9ea4730a7c8e2c46501b546ae0218090a24714a4842d33704060e8421d5073840207bc3024f2d8a520c8c0d34c9f86ea101c1d746ef853e0d1a1bdd1b30af908ee1d091d72395069614f80da800f02f47d981a51b1e416c0768c9f04f20ca40038e4f2246092c0c4803d0296024478a86d5238a1bba003c1a51b1e08bc8428ff101da328413c8053000e0924152823b1d661fec10180330e3e067c0d086a28477017c0d88081030e03fc01f925503aa08ec389870f0d6249d4378836700e6049c1eb8387091641cc0f3c587075d001e82d8ff10652001c0f38eb302963c541bd86ef82b242021bdc1b1193e471491c41e79fe2001c82d805f0362327c04080ff06f642040a986891e2a1bbc79692530dfe1cac3ed924910124d140b6823f0ce20edc296847d062e079c83bc4c70f8a1ffa796c1b124711bbe01f81b100e61b2c36892530e2a3cb40ea834b06250dee02981b124721cac11f81dd06f600fc07f80730d9a1bbc10381270b0e1244839400780a6416c02f81b1193e32840408329030a061c759814b1e2a04040ac9081238a1b2c9678007008208fc839872f24d2161c92c92d7040e20242238033006e07b425c813520ee128c20391aaa59f0dec03951c5a4a6471492441a5834a416a95ac091000e08fa0d2c1a502aa448a93dc10103621b6436d92590e2a04e40ea926585ae0d2c19f512381da393c12581890362448a0d2c08501e6069292ec3fb08e5471608092530e562024120823f0ce212cc18b81e705c21b1c31b51bd86ea0eba891ceb3008642e604892eb0db541fe04892b5047d069607681b104f202040a781551e2a3acc0308187247606940e79083089a41fa796c2d705de492478a476f8d361dec1a8437b87f641fa19cc37b06f21932183c7550e9102f619c8307017a42e47b890931cae0a0c18a81df04864b8c36e8fbb03120384396800501251bee0c686f4817b0c1c19c80bd213242549aa8e511f6e3db437d8745829e3c6a37dc18901c60d349a540bd867209ec18381df0df649a43a280bd1f063d2c712834d01c2092c15540bd867202f416b81df04f60c1c37d82290e621dbc79691bd029e3f0489190dca37b4d346dd4f2d867202f416b81df04f60c1c37d872f04521cc43b7925905fe3cb49a693509e5b46f48e292491e594716071824b238a05549a451bd9c6e3984891c34d26c11bee11f86fb049638923b6c6cd0ed71b5c04946fb848608fc18a824b1cc10c1e19c80bd05ae0c1c85c8f7121260a0c18a81df04861cbc3989259249a42bc7dd93451d7a49240a58f1e860f0c1c19c86fb26a91c060c280a88df70ce418380bd269e077c13d82d70452359c6ac834d062a4d8412192690ed50c1e19c830721723eec7b8909305060c540ef82430e6249349a28ebd02aa42ba183c339060e4d4c98781df0292053c7628fc121ba061c37ac0ff0e590c1e19c827b009203cc03180bd05ae1bd479690991f063f1c0dc8101010203b411580792262103c09c912d224646e422586e685ff0bfc3228306867302f416b8f6720d24134829831505060ce4727824b04821cc43b79361069a3eca19ccf6720d206ec8268283062a414c05e82d7010a1c046c780e90df63c540348fb3069a0ce492a876b1d6649a40288105048609040ee8015049200e496e8ff1030a46f2380d06920a61c043b646e580d61b9292ac1b126ad1b8e0e086e2a4a306f492851c585064d1a8dec02324a946de03e92648e430a2439051ab80da46da417c451264d1cb6141872c847b020411e482b81d64c4a414c44d08e1209e032927a904b114c92e482380fa4b3a40ec6572355206e2e591c4902706cc9a0480b80da4bf2404c1b32601200e22593068ffb01f498547fb80ae08023fcc3fb23791a4e32b869280e7017c039457b8ca215ea2bec6510af905ae03f816a812b01f404a409980fa026211fc081047d05b603f816c82e301fc0b843c580ca0f12048c07d012110960418424878701941e143c980ca0f221e3c065078d05be03f816e8437018c10d413f80c204fa09dc061027504f6030813c8273018409c409380fa024a04bc07d012d0b4e32a82d285ab195416a44978ca6125a24dc653093512663298498892b194c24a42438102090a213c083084d19fe327867e8d07193c34144938ca6124a120c081048115fe328857e8aef19442bb45798ca215e23fbc81310051fb640987ec8f87204c3e1475990261d623f0c8130fc11fd641188088e73208c39c470990461c2235bc80b0d6d1bc640586f08fb7206c97c46b190361ac23cdc81b0fe91df640d879a8ef71df43bd47698efa1da23a9c77d0ea51d063be87408e531df439447d18fb61f423e2c7db0f891eee3ed87ba8f331f6c3cc470d8fb61c323f7c7fd0fdd1e5e3fe87968fc71ff43f146bf905e1afa3f4c82f0fd11dce3b987fa8fb31dcc3ec47b18ee61ec23c3c7730f0d1f5e3eb87f88fab1fdc3ea47c98fee1f2238ac7f70e29182640e86088d6b207435a4781903a1e0234dc82b0d35) (q (ReplayFast.packedGroup 6 0x3c52867c0ff20161cb2866c007030a4ab47f84f1582963c52865c44f0fb5420e0e7833ea1030c5414186ff0e5605ac00a8242a01707749818ff082d70c540dd816a848309a435140bd9ece001c05e8fb320b6393c0708189036203dc826824120d20d6414882b9049205540ad814f1d66420478a80ff00864aec0489083039e49ea120c24102aa3aca120c18d01fe0a0c18a81bb0df605ac0ee87071fe24b8c0268733048102f60038f67209a3ecc82d80bd201641a20f7c60503de157410350c3a55a4ac41ab918ca17b073c36750af8ac61812849c1d524ca4922842c3690785414e30a80daa0170d6414892b11fe102f618a8283036201240aa8eb301fe061c95c81dd1fe2099c1004007817a001c8574fcf820a051a7ddc591079d3dc601a83cc9e3f075c75ec0931caf1b5c3884007817a001c84a4da388c60f52367c29f234d14b623183d2824b157430240978de21b62003c0bd1ef2001c0ef827b024a092c11f92e30dba038c7e78189012d049605e8f79017a397400380bd024a4d0a1ddc375062f118c1e64125809203cc7e781b1000e02f418b8125045601e40a48f23220e055c20791032202000487a4125809203cc00380bd024a08ac0238079220e10548744317817a0eec1d983bb017a001c7e7831704924a1c0d0819f24a90eee02480f31f9e06c4076800703be020413d8063017a049411580ff00f2406488391e1081e440487492e521e90ece0a48f22862f018c0768081036209ec0ef823f24d24b5c223872f24b2040409d86b707760d9c87a83cd081e08ac88341259d8a02f605e86cf024a414c7b890931cae0a040ef8fbb03120384805852d1b4600f43808249062e3af4116820321a2161c0ac90bd219a0fd478f8072862f0a040ef8189007a03840d8807f00c60ca407f92b9062e4d1c35887db06ce111c78f807307ae0ecc8614f1f81c21db2296c1551cae3dc47dd818901c23af40219053050206c40ef80ff25720c5c03f806306524d1c92986ff0fb605b4296813b029e3c7a296c4ef088e14b486781cf0a8d39ce36c80928e0300f406f907e824b1b3c05e80070e0204949ac827b1eda38940ef92ed01da063c0219084824b08a40924e45857a0c623a2c7b108e504967228d990e8a39147288d99024a010c0aa8eb6824b04047228e51031236640d880ed00c60ca40aa8eb703ae1c4c38886f124b24914092881302d60aec735d29323d60c626e9c1b100fe01dc8508dd3247539160ef80ed04f6018c11590cb1c8a4d9c9af93649c8b018c13d81df0456432c076936326be3912732c23f25c61b7404b4e459cee39140aa8e71036238240238e6523c21054063815b1ce600049aa8e6aa6d3149425650cb81da432c6858e771c8a4d9473881b100fe04049b49337018e4dac0aa934903ad4dae389870f24b21adc3ed813b06ce0eec1e68e6aa6d310542078e6525ca39aa9b3cd0b1a7e010c0a58d24a6cb053c70b536381da342c9afc24b03124c4c11f50cb81da0624842c24b20fd1c067a58fcf1f6d001e7b3800720991b3e842870120a63dc48498da31f761b3c8655357806e081a861c3cd21854d1e376870f024a0754869c2d1196b1d2c3bb834e8d9f039c0d890d31e3e052c75e803f030e08b480590d100a632d43678072a1a701fc14081df00c60404116900b21a2014c65a90d3008242f42c38203040e092401b823f24d24b5c223844b21864d0620383cca1a701cc36587db0d62111c225844f06ce430c869927d8b560f5265accb507ae0fc41f283fb217a430c86685870d1217d464f85af093a46bc103509d827646e435c4701a10a1c049af4de3818a378606183449ba74d04225806d21391c7e13586a28e034d1c0ef8063210a02f438080c701ba08a41158d7d1ab237746b38de100a606c49ab8d25029634fc080805304f202046e9823f04921fec101927d0066061438f4dd3a4d24b5c225844f1ba6378c2d583d5070218129abc1b1030e03fc93ec27924fa08fc1249072a4fb1cbc93e925905ae0bbc09c8d3ea6ab0dd41e6535385ae0c4a380d34703be018c13c9085017a08a46be8d591bba014c7e781b101e21c0291cd23904054d4697d8472a69b195c35152bb896e075c95d813aa68f001c7b3508581e6019c04280bd210a414c7b890932196018c140807f269a05547dd8ebd036203bc9a3534d889a4d340e790cea69f130409f534d888e113c06d829f21a542160798067010a02f4842904d1eda4284031827b00fe03c49a081551f6e3adc0d89347830e48ea9a0c44d2682073c8525341888e113c06d829f2151421602480f3010209e48428f671f2a018c0ef80f100f2053c7a58ef703664d1c11f926904564d029a3c04901e6092405491231eb54d0696b8f9b0896103c7c7508584f2020402480f300ce021405e80071f9e018c0ef80ed045601e40aa91ab047e092405485290876421420a903aa35706c48d553278922049a380c0850102069437487db25c61c3c11f81d704921c020d2c447089a112c2278ddf1ba6378c0e7806d0349457e8af81cf22b94c4e0d8930ba5d61cc2983c1cf0a7d49f6398871524fa07528d5c73124d21c5496b8ee583623b940c381d69dcb111c770844d089e3b8c77281cf03493f3e00381df04f208a47e78e371ace3f0412580e3047e4b8c36e815523553f561ba83d49f9f) (ReplayFast.packedGroup 6 0xa441ca835706b2330c80c918d25590e5607a828103be0204031822d25620ae481d82490c3e08fc81c86e3207905ae0b58f83072a06d47a54395834a05ac00380bd1cca0e547c14e8f9f2a0f5c1fd83e507e23e5c7c78f8d06ea016c2c383af094a11021cacf4b045a3e6c7ad8e25007a0a040ef8eb300e61b2c366872b0dae1e0411f8249012606140c78e8f00ae1fec10180330ada161c09a8f8d09160e52759cf79045a3e6c7ad8eb30502077c0a58ef705ba3b1411f82490406161c7c6815907ea3e5a762c3d70502077c04080630e5e49a492c927925ae04f410d8447076e16441e98f8e9d673d2c712803d1d1e3aae0c78f1e9ccb08b47ad85891f35385e1ad86a29a1700f41f883bc82d73acc0b5473187f61bee03986f98da606863d8847082d7069405e822d0502077c00381a102d6409c8988e61007a3f1c0c487010492080c2c3911d03ae1c4c93a807307e244b20b5c007017a069411681a10502077c18a82430e5e1cc49719259249a1b7493586f90df6342c0b580050296024c72e4d0b8296399472e46fb9c2e3bfc0f7c03d03dd1be69a4816b000a03fc0498e088343068481391310b134ab413385292471068614081df062a090c397873124b2493438a926b0b121be40b580ff0df6342c95681a1033e052c92a4d0b83ae3ea237dc1d71d3d1be60c292ad20323ea40c3814b1d55162678492ad030a3f820f7c1890125069605e80070b1206946ac8ee30df603dc148828103be020403181ef0572092411f872f24d2496496b8d0b1f32073c37c8f4b1d1e0cfc16b88129a1711347ca46fb83663d2a0f7c3591ef106960d280c301ee0a441a283591b5906960f781a51a7e4a7c6d646e3a4d2113c96b41a59b5a0a4414081df06b206946858d6703124c4c37141a586b206e4148828103be020403181a51e2a4b5a371cee10571069604281a51bb907be37186fb029e406402681ee8df70a040ef8fdf0df6399476281cf1e46040480c916f1f823b9488192bb22093b961408081081a441487a845724a13b160ef82811fbe1bec73280671d8a3c8c00e802f05220a040ef90191f820804124823f0e5e1cc492c871521253b167ef82910502077c040806301b6111c3ed92d70e1e49a411f82491d8a0ae49258efe9ceb15748e54e6583123f0237dc08d05220d640aa82b92692092473246e38dc61bec94f8e5c99430bbc19f46fb8396019c148828103be02040318085029e036c2238fc103621bec37486e7030a4b8c38a81d525d208fa371c28103be018c7ef8ca11c2e3974148808106b20ae4124823f0e5e496492482d702aa4d2437190831ce932867ef8ee519423c8c7e0808500ce0a4414080811d8a073c882900b24a13b16140808100c6036c223926124b2492416b8f2d1f8132867728fdf05220a040ef8063030a328437d8249039e08fc39792591d8a3c8a796c0db247e0cfa762c10102763f0488284b7030e440c0ab8ec49dcb01240428fdf00ce0a4414081df0102018c1ac8155057201e4124823f0e6249a4796871525ae061422380db039e3b943718fe183ae3bfa371c731249a0404371816c9dcb02140338ee49fbf06c40dc8efe9dcb3b947f04f2d8e6a1ec41eb808500ce02048d58eff1fbe06e423686fb089a073c7f04f15857249a4770c249047d1bee0338081010a4a1c06d8249088e4a022c4c0bd0502077c003858901ee03d46ac8dbb1ace342c759831503121bec95c4589817a001c2c48f831ab23b8c7708e251e96018c16e86f91d1e010c0c788130ed71dac37b4ee19e963b847ad826722453b8614081df250e092411f872f24b23b84771d30f1ded3b8603182dd10263a3c37cc1551ef1162605e81df0b12393c37c8dbb0e5a1bee84080051e291be637d86f91f8e3acc76580431e3d1bee0ef86fb25ce3b82727c08d0502077c0c493491ace3f1c18a82430e5e496493581491dfd1d0e14982b88b1302f414087431d66393c6dd8d67062a16240eb4e4f817a077c72780bd000e3b8c37c8ee30502077c0318fc71d66430c985823f04924a1c79682b8a1873acc024807907ae02041499133225a3ece22792429dc7077c39692e701fe3b869318e8102aa3c8a727ce610e5a4b9c07f8e17029238226f0d0dd03be1cb407f8ec48e87001c05e828103be02040318ee11d661d0c6dd8d0b062a0214121872f24d2496496b926b088e34fc03480db039a377c2268ddc8e870a040ef8de11d66061414081df0102018c9438249047e49a496b8e4f1f8e061c3a14e4f80ce021422380db03be0a040c29287049208fc397925924d63ecc0e68e4f0292113477181871fc1402e22691009f6706149568f089dc302f414081df000e3b846dd8d67062a061c1218d250e5e49649358d3f029636b2770c28103be3b846f0cde11cc13b860c282ad250d3ace0dd81b11f8d393e8968fdf24d6061c79c81491dc137869a483150292090c9658e169943061494380a91ace01440c38d24817b001c759900b0522378405e43bd8eda01ca05ec0071ece02f46c78ca11c9e3acc7d9900b03620ef414880df007a0ae412490b8a0170d6482d4ff18aae15f2759c0bd1b1e328472780df007a41347b390691d66420478ac6d501253ace7b38ca1077a393a650cca1000e3acc14890c31fe13ace7b3904d20d2433482d8007219e3acc805872d0202)))) (q (q (ReplayFast.packedGroup 6 0x7e432651ab83d2088273bc3751ced469e080878ca333020c22987daa2ef08bc8315161838e05ea8afc6670d51457623283d2a2b70a3412c81eb048d20b6416880c8ed71dac1e142e7a53213d216fc2df0c5e0b9a8a6c03d012544ce2788426a2630a4419f512d85220ae2891c047264d4476044829701b5442607e81011be91e36030878ca20f016c882c587040d437602d8038a1a30ac4190809f04e1433e22c85930789433606c80c70442008403c50cb838a04340a3500b88ba402a861c1b324b604f2854c1c7052e0cfa853d1db0ef14296199917522f61aaa851c529014e06b2850c2910691426e8bc86a6a133147c2a95095842e4152849c5570af141fe25a84949d7b13a44b6c5230a99257633a85ed0d19229e75e88a712da13a44ae503d88fe1d7281dc47f0955409e26d8964a0170df41e74fff85a63f8e319857c9fc3195c8c94ebd9d7a25727efc5ed1dc13f1e15d875305a13af675e855290431eec4104ebd8a4225724b2c51908fe12b2453cebd101e4a6c45385db12c93e6e32787f489f714bc27d48a79f36229a7e0c47f095d3ede196831c9f5317bc8e54f9d814e111249dc51b0cbe15742188505127617fa4a3c3a9095d229e453895c9277182c29586a692570aec19882e2914f229c2908f2d0996251c49584d312760ea425849479e5a132c29088a7074212c44a34f9b9d7a203a4a3c93b099e251a75bc3a90b1923b6083817a914f046445388ed1d6e3e663b191db23f93e5e2678f5b09293e562ae85fe9d7b1d8475e4eb780fe020475b4f8f8a3610c42824f8d874a472a7c4c56100713db630586209eb71eec7a5c8170d013ce63e787b709293cb632f86809e470e142bb4f1b826612ba78ac5610abe00e2784c47f0a093af603f80811d793bfe156931a9d1f14447474ef9a5560d4277bc4dd0a953b9609784ac832704840c94ee382b2069a770c55d0b153b2e952867c9d8b0acc3124ebd91da3ade453831f857a0c7a759c4df23bd3a7e95286809d1f11e427c4e81852e4a42738c01f0401399628d850a9ca30dd420283cc9c9f167471bc7ef0fe5389602b82069bc338940dc8de09c4b389477a81c11f1138960df81bb03863be26f0c1bd03763cc26e9c04300c203846cc881324a61b526ccc18f012135f632c82069acf158c2ff4ccf8a4606b2650c04107be0f143b5d32900e51cbe0e2810d02f51cb628091768e03164c30846f589ce154236ec0f70b6b013c8cc4589837e0b7409c43b38502077c83f43958dae49a495a43818ad64d720d2c4ef0a7d05ae01a810902160f5405ec5b50b721932058c38106fe1932056c08105060c5493f40998a4210ea003c00702d63edc07790a0800f05ac04c80df01d639c40b5809901ce02f4003822d1f5216247f1409982d602647a580ef1f2902660b580bd000e069404c839502aa02c204cc0ad013239740708fc081330a440ef80af01ba0d6415c93490e02092411f92e3013203840778e7081331b7471b8043013102b60568dad05220d649588d7c815b02b4058cfc101de4402056c049010a0a440ef80b1015a02bc06e8359029e4ac415c815b049208fc397873524b21dcc7d480ef00ce3ce48ad83b3020204ec25b861122ba42f48b043b380ce3ce48ad8101027612dc25c915f101645320d2c6f5034a02f40b580af076636b40a58ca08767055486e92e707651bd605e816b034a1bd46d680af1c9e06140a4876a8deb05541cacd6701de37720d2c0bd03be05ac05781a5072a1bd46f047019d3e038470446f5829e1bd47e380ef22591bd60ef92e725ea1cb21cacdbb0dea34920d2c1df034a0c54121872f24b249ac1ca8701029e333a3b5c1df0ed632860ef8dbb1a7e0c54935929504851dae72e9287049208fc39790dd255e3c8a380cd25030e359a1caceff030e3a020d2cecb030e3f1a0b5c0bd000e05ac0d28395212a0a447b68359045a3ffc85392b11ca2428401e87011d6e015c6508d0b2136161c1018207049200dc41183d707f60ebc25390a28e031dac3804cc38db6024a3b5cfff06b20a449588e511eda06340dc876b1f6d1c0694f8f1a872b05ac84a816b1eda426405e81a5000e08b47ff90a70b1239443808ca1072a49ac0a58f1a994306247db47019eda06ec380476b807a3c7a380cf6d1ffe16247288eb7031a3edc0eb818d007a3af21cac03d0ed506960b58f6d017a001c6cc81a5212a0a4407b8359029e05541ca82b91e363adc72882490372010c0c690b91f6d0e560aa8eb701ee3edc0c3814f1e3604040dc806700c60214024807902b6428c6e992bb0512429485e90a8834b05ac6cc80bd213242547b681551d6e06ec0a78f1b1f6e49ac0c386b282d702f4031800701020a040d2816b072a1c04712803d045a3d6c7cd8f791e963e5474780730d964a7c30f8ef71f3a06cc8654701872a0a447ad8f7906b24ac21cac39503623f041ca81af05220d646508fde872b0a040ef808100c60e541168cc31cba4064883803d1cca031c7e091010312342c38090e90492016c2c38205006e499c73cc44f0896442487a85ab1cef101c1e74e658522020473286e90dce4b8c38a823f04920ae41a58fc103120752732c61f2202113c8844cc39986030c1ac92c899870d6414880810572092411f926925c64b5c36e87fd1cee187c738844f1cf11b8e22687da872b) (q (ReplayFast.packedGroup 6 0xc3c45d889504520b7416d90d2a7170344067806b06220c3c47f834711760cc4836538980ce4e1c6d9937d270e01a4036806b222643ec793906107d212e449191df0ce619d44a2821711754e1e0699385819e151209fc21b246e04fa9c1c06900ce351416e8dc0a6fb4df406780d30a8a1a24886537da6fa0c4418788bf1212226c9bcc33126f14df606780d30a8a4df43468673127e4e041dc895aa70313ac493537f92b60ee449f537d80da43ea9bdc6750d194de615d91fb10624dde3a582d0a6eb0cc48fd9373869e4dc63bd8836a6df0c940538274a1470c94851536d84b20ae29b5d2c923f94d9e035806720823fcc1168d7ea6cb085c494536380da01ac2eb83b920f94d7e036806b26bb156c2e2535980da405a9a4c01b0052081a9a3c5ed040d495e368878f07ca495a9a1c51d03594ca61b483db07854c9e23283cea63716cc8d5531985364c62280c50124394c4e21286110fae1e8a987c4f102e14c2e0dc8101027d4c0e03081c10dd14bd606080bf06ee016401c52ed8502086a972c111028d4b460ca88eca55f03cc03c5265847e1cd43b986109ddf3bbc3085213901e1f7c2bb50af8fa213d2839c4df0eb93ffe1c68fff092e18c431a857d20073a941694fff8f721ef43f187531ffd3dce316862f25993dae291854e9ea710c4221443d8ab610f274cc325014e09c2744c607054a095a4acc4dd12c9253e0458089215d235e32a92e49193085c831424f9c3e093c42c88e49187161c21f487381160224439424f90b2093a21ec5e52395093e127843d12c5211e28d8508887b10f44a1483f8ce61a3221ec83f108e033406580c9087a14fc1a488c30666438a461c52f129d210e017821e887b211c71888430d1a1a3c28d808b010a230c208843c9187022c0428031003a17b41d7844290870334064808b010e190c2a2850c907f230c12788c9108e235c445884302d220fa46bc8470116021c45e85170a16190c456c4e90d1d093e12788c310b31484991483f81160074044808720e63d5a127d29f108e20fc95788ad1c6221641278f53129d093e32780cb010a022401780870a2605a41618f6b1c3a3bcc127869b0ed20c6c16e821f1ec121667a98858915b4c8c41f85210a1e0b0c332864f0116022449b851b129e11e4092860512b2155430391868fff1ffc3dd84929103149c909487b8a521102439c6410c09219e30586a890c7184c311483f908e219c4398881107e0214016801d010e218c09a812110d73a6474481891c01219e42380cb010a00bc0438e3110f6087c292886b10ce4a7c06580c9010e05a47798f6105ba0d247b94877901e1d2c8fe486b907e0c8c46b4847862222b4423886b1c3e219c44093230586199443b852510e521de41f9003099e21da801c86302420b4c7f3c75310321a02440c88b11013ef62bc8ea58fc61d3a435c84710d6387e1908fbc918b0aec1694847a53e032c01788c51162087c423888b11c9235e09781aa91170c8c042808725a1211e47288471ea6499446b8e1f111539f628b86a29117460400e802f1afa222c0908c3e9c3f092400e802f06aa08044458e1f024239f416e8ea49ea7147c9914eef8fae1ba271ece95031237e2462d29f255e3bbc462802f0492007410080cb005e087c05f801d01123f9c71e8ff9045208ac6b992ed200538f604380891ea6032c017821f06b238f2976c5ef00f12316462917f8112022c3014f59a506094a462ceef253e0c4445692af0c9e182c462917f049200bc00e82050652032c017821f0112021c71e8f529e07193c199917e918b0924017801d040a032c06483491e06176c19988c49e0702247fe4eefa53e0c44456802f0492022c00e80891e060d640928603040a187c3098eef062a40bc4b3c5d50bb6259a777c249005e007410280cb043e021c77788c50bb63d72777ceef1eb13c0e78186a125d3032c064834906c14b968d892929f4319643514f03a53e4abc7d04e3d9e0638f442152b9901e3fb63a592929f434b941aa835b1fda092400e802f04024ae40b48e3d1f420c5470f4fed8492007401782010196087c042808910864ae478183151c83390412590069f43092400e802f04020d6c1aa80cb043e49940aa8e311fda22f271ec085011238f40c48fa0a5cb022c04486a30c761812968c52303513fb604492b91e060c547f68d790452401a781cffd1e060b747f352b588f21252718c08b010e146495a48ad91e622b4957885f02d2254c718851712c538c647988ad255e217c0b489531192032c064808b010a021c285847f24ca0d241998e30a55f14a495752cd892a4b2e16992c98ea61ef295cc0850112021c70c8f5304963d5295ac47f0a154abe1918085010e06a2952c01d005e0802456c8c9066622b2777cf5105ba3bba456d21711594a7e064802d028d168e2d1864ca53309cc948c01d005e081a935d2670cfd3ef6042808925a1396672c8f729c3f02140438e311c3d3a6e332926a9c633ef474d818d1c6149fe3b087569c3f387c7a24e8b8ea63a2a935c2e30d02499e3638818a4cb00b400e81348ffb00f403992cd0ff9389e0c781871c4d498e4108492a4b71a841b24e8b903219fa70fce8b031e387a7dec1870312380a71dc18d1c75396672c81891f79495614a81f10441492e91a8138a47f0a3c8d552398c5618c426351e183ee) (ReplayFast.packedGroup 6 0x431e03680670a5601a46eb8d3d096e42262a5893e9e9301b48448f49218e0fec862c2292189431e0368f490452431a844c06b07d20f94844822921a93b6633f8d2fa41a0b4a3fdc7fb1a5301b46948d2f1db20fec76b4d2f87d20f947734d2980da019c6948d228ff71e54295802926fa152c3fd8d2f278a350c25a893e9a5f34bc1f483e5207d34be0368d2ea7af0f9488553d587f643da9dfc06d00ce4ee440d93bf07c237a29bec3d700da1a8c6c9937d27a60f941ef83e922894f4e66e83f119a54ee61f493b89a8701a40338d4327a3130449f53c580da01a40338dd71a7a12dc49f53bf80da019c40d8deea7730f941f59164a7133a942bf47fb84ca1fea68cc22927111e5668c93850f294eae416929aa70b14842a94d5782f6355a9bec06d00ce305460883db181937c60d981d89b4f3a2c4624d938056006c32d8659075d34669be8d1900ce364c0ac8db29b2734643ca937d270a0344060806b00ce15249d581591b0e302c6b086a31be20a04143827b1b26369c6cf825b06ae0ae26f8c3d900ce36a46f880ef00d234dc9d6c1b308960174382c7db0e094eae68c937d00ce4f129c2d37d275a346295ac51125694df668c937d07e20e149c2537d8f2a34641eb806d02b213749be935921ee4dfe1f5910f03ce406a9acc3d700da0f949ac537da72243aa7f3cfe723f93f467e683e51fa11e563ca937f26fa0b6c68c83d7277234643ca937d2756019c9df93cf9b520f646d753bfa6fa056468c53ab85b60f5c03693ab02b24ee49df53ab87ae00ac00d93ab094e4f0e2f083aea7570f949c2c06d02b24ef29bec7951a324df41f283eb07d24eac9e19384a6fb034c067806726fa15146f653ab87be48e61f291448f2b0b6c4af806d00ce1e5491c893509a64eac9e0cdd7227e0fc48a75239a782346491c879500da05649c893bca783346491c93ad80da019c0ac8daaa4731e5406980cf00da4df48aa8525275a12aa3cac2db12be3464036806700521e5491c84a7075225542ec937d22ae41ec6eb523985b6257c0368067005224d4269923907ae01b403381591b564d661fe90fd03ce4d623cac2db12be0f5c3ca893509a613b49e053c38052226e9e1903e8f2b0b6c4af8385075225542ec937d08021e543cb874b102a19f444d862f05a54df616d937d12bd4f36407874b11894e8e16e9124a6fb134449f52399bae34ac83dd3c31a5d3d26036806b20f64df483c4d2fa06a0fec8194d2b9a560fec1fe91569a57453c1ff91529a33346403680671a463b5c1fe8edd1d860fec76c86891e92257c1f893931a5e0ea449f8d2b12a934be03680671a460ff476e939307ae34ba7a4cd1900da019c6918ed707fa3b741fd8ed927260f5c26e8d2f83ce3aa2695c6630cfa203c40687df0f7e48e42bd4d199a320f941f58ee91a320f7c1f28ed1276e3ab268ec1891e91346e033806b1a360a2413d8d2f0c3e34720f1c1e303c21afa694cd2907c2349a68cc06700d20f5c0af8d2b09ba349c9c993a303ce34629c3c6c50cf934ae03393871a554f2e3c7925f23724984007813aa7931d3c3938232a78f0f746e448178ab6162a3ccc799102d4f160ac8daea787161c712538587d24e129e0c0d3019e01b42a29154a70b034c9c291668b8f1d2c16a45c38b8e19042e153bfa77e0fdc1ef90fca77f439c1f590f0a77b43dc9ddc3df21d5079e015801b03cd4ee625384eca76f161c9a44f4980fa00f404986d90daa49643ed82130271025e0c780969c47388c7a4818d1c69388e0c781871c454ed621c8240928f14944a353b38cbe1a9a9d8c4310bfd4ebe13482b8a71f019c036938ea75b11fc29f53ab87ae4ea616d84eca63f4c7c21353a7865a483a9cbc371084d469e0dc91a6a71b033c013921ca7034ddc407487790ee1a0a847d08f19f606346a4508f831e061c67c40978126025c0934df180ce01f40418d05086a36b216dc2db211e37c4344938109c60f5c03680670056006c9c693971b554e361eb80670056006c1f283d927194e969c88daaa74701b40338d2d07c6348a6a3c06d00d2019c6a383e31a794e8603680671ade0f8c6b2536392b625149b1539f857218a26f8c2db27024e1c6f85381a702423a9cec6070afd4e6e23b9206a7330c841598364a72f0f941f885ed075e439a9c6d38d1b514e4e0369393272b0f941f88ecea72701b40338d219a460f64690539187ca0fc487353838cea0c343464df180da019c6f8915907fa37626f8c3e507c637c2847d387211d4d9623b8492a11f4d940358067003600a46f6908f045a410c9a39166a6cb4814036806727164d92869c2bb21a54d969c182db00da019c9b283e107f64e3e9c38dd8a71b17b41d74ca186d232829c1c06d00ce4e0c9c5c5f3083d4e26036806b1fdd4e0e16d892726fb01b4035806707c20fec6c64f3d80d63fca78bc927099a24fa16dd38705b523fe75282d091770c8c8f342dba6fa458c9be82db11764e24036806b00d223fc78b8f3707d20c3c79e9365916e46b49b24f3d80d201ac78b88bb0be608b479e4945917e085c4ad48ff80da0b6c25c9150917701b403480671bda351425c8dd885b74e2406880cf27160b6c188830f068e4e0c45d42dba6fa4e249c582db061a22ec10b91ad12890b6e034938901a2033c47f82db061e0d1c45d83311e610b6e47f93892716))) (q (ReplayFast.packedGroup 6 0xfc1eb806d00d601a41f883fd03ae1c4c3788d1910a208a47899071109641f2428c06d00d242ec8648f1d1097079c07e848b024d1a1e3438ebe9073148c3514687907212a408c80d101821a1c1ac884a8d0f0f5c254801918de375c1f883fd0d0e20e47368e5501fa38541a588509cdb01b40358c9d23193956036806918be463270ac0e7007e01b40d992bd03aa0b74389911b22561bc481281270916079a6ebc83918de0064254806d00d601a487b90791e6a03f4428834b06b24e8c95e485182320344060884ba1460ae241ccc6f0d0e006425480e7023201b4035806900ce05740af8e55107241e479a8f9110960d2c1ac934b2249212e01f806900da3cd4035907901ce034406780c120660ae4133915b049239b484f809125ce49ec8924839899620e400c84a901ce01741f883fd10ae13742748dd71096213442e81b7089a11dc33181d70cfa1c4c387880f101a49643ed87b50f7e124c2648511102621441098e149cab009c067817a98df12a4067806d004e06140c38c6f02f63e4270ac06d00d6146c64e86a298df12a40678185004e00641f88c6f02fa063c343806d1c2a30bc8f34e4d8a36110270ac68700323854067802702fa146c036843527a61a8a70ac0cf004e05f428d83d70876364c3514c6f830e01b40358c6f1c463d947bb8f8b087209041148f6e8d0f0064254806d0182006c34f86a10d0e153c70a8185030e393471180a904d63ddc1208d189c2b006434386a10aa6153c2958dd706460c9406880c11c2939369c68eb10a06468a6ebc4cb09ba13a4425884d10ba11dc3e2c663098e1f147a546879d7e375c254811900da1a1c0d18e2310ad1a1e350869f00321a1c68c8e171b41375e00c806d00d63ac46eb8e4d1d9e08a472a433f81a2033c19f4ecf80da1a8434f80d10182385c15c82651c853afe25481191d6b01a4033815c9baf12a40c78eb11bae006401f81b301ce034406090b910ae09241918e158572363468c4dd7895201b40348f211bae3852758c0cf004e066c0bd4dd781a201b40348029031e215c192824710fa3c641258dd69cff4d4c6e94dd78d421a7c0368d8d1a2a40226d0c0d101824eba68ccd1900da40226c6c01b2601345606880c11c2e0ae200cc06700da01a469e84a9003235940d980fd027649643898dd501de075c0c280ef00ce01b40348d3d036603f409d92590e26033c0138d1503ad1e660c787989ac7030400d82610151355e04081df0d69303e021879981c2024a00cc019270a12a4033806d1b56006426e806700da37546b280ef00d234f40d98c110a421e6431086291c2e303c92c87131aae075a607c06700da01a469e80fd00d63634067805d1026162416b86ef1b711e66033806d18220f5c6078799269235ea6abc0cf00da019c01381851a2b061c6ab4c0f80ce01b40f38d7a8f33148422286870f2b15742c64687803600a438f8200812f010c07080968987472c0f1c647095d0066033806d1b5601a469e87951bae0f5c015801b00321a2434384e3061e34b41d7935f26c50066033806d1baa12a40348d3d0f2a35949c7844d097a130c07781b301fa01ac6c68c0f12be1e641c2804707de34b433e880d03c620f402e801912aa17844ad894505ae085435d4019871211bc3d880188f33177c33e879908051e5625b84d105b6257a254c4a90f2a01b40338d15279e36aa68ac795095234526a1c06d00ce34de6b18d6907b23592696c06d00ce34b46e28dd507de376a696cd171b9e0f646f44d159a6e3452692c3d91b21342668683d91a11348e6d083d91b49346e03480671a760f646a04d1787c64f1a68ac0672726349a4a5c529095d12a668a83f1129612a403690f702b23b5a68ac06d0f2a252c87384a902b23b3a4a5c3e50f2a01b49de84a90f2a0f7c1f281591da11e564a584a902b21e523fdc06b00ce36440778d5e8f2b34543ca8d2308ae252c1eb8d9300d601a468b83eb1dd23a0c75a81c10ff6382c21c824104523afa120c0d10182385c12082b88ff70f5c6c9803d01be346c75f87fb1c2e01ac75a80d10182017415c861f04923bac14491b68ff701ac75a80691d06033c02e80270a52146c0be8ea10ff63a4268dc06b04523ad268bc0671a4d345669183e507c61e5422b80671a5a346c0348d150382017468b80ef08de1e9c8cc87db1a4a01f421a8cf49a471e540368d431dae01b40338d2307fa3b7475880691cfe070422680eb00ba3b543824ebb8f6211ba758c06b00da3ac413d82891d76187c76f4ed580da01f40418e07086a3b526a1c94b1a6f05642544d298d8a1a0a3fdc0e70ff534763a982d4929712a403680671296129c68f8ec307ca3b1a4a5c06707ae34744a5937f1b5d252e3ca8d1d129614ac1f2854f00ce01a49e88d369a3b01b487b806700da4d646d5494b8f2a01b4290851b08664e346948d1d21ea252c7bb4d2980ce146c9c684330a4236b46a8894b89e2252a68ec01b09521294294802707ca04d4763489b8cc61a023fdc1011a3912a63fd87950a5601b40148d290aa2226c9e28d2b0952453c1f8907b227d12a61eb806d00d23c5c1fa83fb227a3cd425484b71261226e295855107ae019c44d8f1707d20f8425a83db126212a46e4489ba77e00a46a183df07ca226c8a247fb8f2a14ac3fd8f49218e42242a58d42a113431c29584b52111) (q (ReplayFast.packedGroup 6 0x642548ebf0056083c04a821908960f5c6c9806b00ce034c3fd8d8f19fe020c21c805d0482361202ec3d70872019c0358d5f1b260344067805d04fa36243518355068901760d980fd00d6019c02e84a50d76076416b834b069a0cfc6c440d38952006475f86b70056083c04a821907ae019c06984dd04264e840f38d5c84270f5c10780d30952006475f802b012a086429084411b26019c10983b7010601fc6ac8eb10d450ede07793ac842700642548ebf0056083c04a821900ba0edc37e821310250ede00c80ef08963aea069c83d0056006403380d3019e24fc26083b6907b006449f84c1003212a475f802b041e025410c83e3107a03bc0d9844b00ba1c1416d895f050e4eaa399c1d71d761c621dbc5451ad90866035806700ba0edc6c88d69008601f407e81b301c208643cc43b787ae364c0338d691a1a10e41db82411b490ede0d980671bba1144041806b1b2203f402e80ed04f6129435d82d705ba36f40ec834b067d02561eb820f1b2600ac75f84a901fa0064035806700ba10cc21a884d114a24e404a8d911ad206cc0c780e1181e086636c86d724b20edc09d80bb076a086204ac4a900860f5c1078d9300561adc75f80e5012a4e840d98eaa812b010c70b80d1019e030403380270d121a8c15c8249064a0254189817b0db20b5c92c8dd30e6524e6015801900d6019c02e8d0d19f633fc22583e301de06cc688861f0e0a0a2468948a59c2e03440608067010201f468086a3112b096c15c484d841e10d41eb86b700560064033884d00fa34341f18d11107a13740f38cfc909b083c0158067109a35a49d08067276e3572426c20f086a00ac25480fd0032033c035806700ba009c0d9884d1a1a33fc681844b01de09ec1ad84a50982075c6878185211e216e281817c909b06cc254883b808603847554733a49235221adc1b301da1e32155c65709d9083e015801900ce1ccc107807d00fe34247588d5b07b23552107c733003200ac107806706b6348c13d8d4301da06cc25480fd00ba0edc1558dc910760da40238d569077019c6cd8d7f04be3632399c0190056083c033835b1a4609ec75f8d4301da06cc25480fd00ba0aac6e48369008e1ccc41d84a5076e07546ab8185031e366c6848d631afd20ee033808100fe20ec6cd8d5b06163a041b0473381a2033c033834b069a0d146de43b78dee0edc96b42ab803200ac107806706b6348c13d8d4301da06cc25480fd004e0f64155834b069a36dc39981d7030a061c8b08d54855709ec07681b300ce017401481d90e261c5c25292590d7a02042c482ab1b2e36dc12491d28e6706cc07e806700ba1c4c2529259010201fc4098d971aaa0b5c85444a58e261c3c92c87db076f0edc09d435b80561adc75f80190952350c6968689094a019c34f86a106b6368468a884d1a11129600c8067005612a475f8d2d0c3e1ccc22c820f1a8606cc07e84a51b92303407786a310b6148441e485b85120344067806700ba1aec16b82dd1b6e15261ac8346894b0064033802b09523afc35b8d2d0c3e1ccc22c820f0b321a2468b82a101fa0f641b48c130d4612942608dd723760f22252c01907b200ac35b80671bce152401584a512bd1cce6f583d91ba1129694d88150e4e08d2107c06b00ce34946c5402b80320fac1f283df09521adc75f806b005612941078733211a41d49db8f3c8e670f5c1ef83e51cda08a4399824120191cce11483d707be0f9473683eb0e66435c1338d148e670f5c1ef83e51cda4edc1208229217d083e1ef83e507d6216c1078e67276e39ea107c3eb07ca0f7c035820f211a4edc83a420f831e01f4073803f00ba006c014820f0dee1b5c3998090841f06cc073803f01fa204c4048213041e0ed41db924090b70fac1f2889510b6410244ac3e51c8d216e1f28f3d0d120f5c1ef83e51cda08a480686a306b63454426c2491cfd12961ef83e507d601b47e88fe5276e3eaa015c4a900323afc35b802b07d60f941ef83d700da21347e88fe5094a079c7d5484d80320fac1f286b7095203f41eb884d094a10e442d8dd72751216e01f86f70dae1e6473d81e71c8d213600c83eb07ca0f7c35b8ebf07ae4524344852509d900ae29084dd07ae0f7c1f28e6d07d639547678e73005645244269349206100ae1eb83df07ca39b41f580d10056006c1d7884d1fca216c0c78e7b25624d9a42dc1b301ce00fc06881d726ce1c4495886d70f3239ea426c0d101821a8c2f082b9064a22544528121109a0ee442d48a592620ee449c4895912a0ee44524ecf9cda385c739d0d7217e079c8064e6d9b26335272ac4dd07d60f941ef83d700d608a48468f3d03ce41d2714c18f030e38a271ac7791c2b204494d46b789520464034806702bd0866021807d01fa06cc3cc80e10db21b5492c86b70fb6086409c4dd783823466260813a98df070409c4851871a133489f484b90960fc41fb9152909744f41fe91428d0f191c3004019803212a403686871f7e212c7dc885100da31dc120843918dd2146036803f1c6a037c4288e7310a201b40348efd01fa01ac7d8803f07ae1bc4093822d1f4e122c7ee81e718df3f341f88fd690a301b40678027030a05ec711484b80321a1c035806d04523ec2343c01900da01ac0348c6f0d0e212c0d98f1304523c72425c01900da01ac42590c520f1212e00c84a901ce) (ReplayFast.packedGroup 6 0x50866cb815ca83b10a421d4fb98a223ee29bfd42126fe5072a10cbbb179a13445cb541f879a170aa0ecbb3099a2f7aa0dc45f0a895066093923303ad505e271941586224672a09c527025e138425850c988ea18d48644e9f8cc6134474f54118c8612743455373a6e61aa2a07c52f276550362e285c1281711941e650c9a19212baa04c16709f1484e23e92128f831d2c3e05407a536460c407863326ed501631788fea80701440545147a28e45441ef8de6a803206c34153ff9d4a424a9fec51f09b6152a901c67509c6480a9fdc6770ace19329fcc0d9018e0ae431253f780a203d405453f588fa2f929f9c52f17bd4fc65f4851313d54fbe4c68513156d3b2e3278ecaa7db0fe41f983e722794fae9df8be69def149477b53e9823223129f3c55b0bc2472a9f2c08d233d4f8e8cd85c2a7c313445ed53df80b6015c2574fc78caa3f1a8cbc331232d4f765e48d5714894f6e5e1851313a51b0e361867ea7b3182c94153d38662434a9e8c47d17814f3e30387f4a79b11dc5ec52118a2a4f328c3c529242115c62b89186a79b14444f053c78fc21de29e2c05b075d4efe2978bdaa77b144455b53b98be646729dbc6390c7616fa9d7c5210a954eb62f984eb23394ea6965849aa04b133423b9024a51f155c330928ea7470aec33786bea743198453753938bbe2e5a7c4c58f0b160eb47c4538f8c164c5a96ad2d50c514e3623b902511892576187895ca6ff133c2698ba0a4c7194c931537d8cea4d2a9b3c65f05764e0434053638c0e4d7e09082d50a2a46c632991b0a6b3134c8ba53538bce4d2e187868ca69313948ef53198c16189298bc2a10c4d4c4e2f48620a61f0aec168530988ee125268ecd1d0d354c1e2f68620a603178492b85c30c4e34449164fc79f8e1a6a976c019116d4b9e3f287e70ea61eec75846b78d6e2dda818cf7320614af62678aaea57713b482f52af8cc217546d352578ab617842c54eb19d6212627e6c5e71f993a7e32a8e9ea46b133c4ec51b3a36615e2912d1fd05a60aec56a52138a5e13ca906c6690a5e1b228f5c0d7068d3c6e29283ab1e35478e190934ca36f193c3288ac6a3330064496518d803223d28c4c3311df146161d58444a1af071c1a250d580664872864c11905a5431e2678bdaa187046485150bf8cd60cc435450bba3d6391285cc5210a9d42963dd87e4a13f47f4847d20d253542368c48e8ea11307e40f5858aa0f70c2c180507986420acc185835c9c2b38544195075874210f2838c1c5021a05f2818c6811d77203c3a587b51d7540969648494a0134e043414fe5901e19fa7eec5e30ab63f327e7c12105a9208641084989ac31a246b04fcd8ce616fa40dc5c7101d1fe640d87f89f7311e474791e309253cf623b8f3c9f63008c1034f9d88c21892699cd3302c53e5e18f8f91a3d64a4a7c5c82d0d013dbe1dc859a9ea717b42c54f4f865a2d627a5c38d238d3d262f986289e7b04843318f969e77016c2224f35899e34ba799d3cd22e934be15d81211a5e45d277ccef922e93c862f783a108393c76327865315553c661d684449e2f1fd4407929a9e270184861488f8032223a77ec16108260572775c1211dbf126c96482d49dbb01e40ae4ed5820e04d2767c31302c13afe95f86a89d771254758c63505a53aae1898cc69cff11549894e7b8cd64292739c0e1217139b60e681469ccf06dc95d40ad837602b2686c0eb1a19215e0738856842717341094e5581d6495a464c5d51191391e07381d68e031164380416b88ca05aa417c0eb105d348e3318d228d9f02143674d1787d6345a71dc1bd261d38a628d8f529bd703940494d998086366227dc47d09f5342e0728d0a847b0a0c11e482981de20a2413c285104d20960328824904700f44114d0980b63422607c449181d21360e4884c9bbb072442d433f81ea0cfa3ccc0430f3137462948f9c9b4b072c98c4da1866247ea377c1cf0ddd204e03088129b3703dc405450183921402252c5a70949365e02492ae8e5b07243964d93852a46126c8c07f01020c7a6c7c4671b1b0a6406d4d8588c639426bfc11905a9358e0f4821e9abf190c3474d578ba2181c8494d55851e08926a4c033003e081a370c6e10006004c3b54d47844a0a749844d4383d2088a6a0c64b060934ee91a80729a673f3c0b24d2d88ce4c1a695c1df25d9349602b81349a47133c23b84c89a3738a471d8f4e9a2b147c2564d1387ca212a688c6770ab616fa40dcd1110351fe66888de90ff237ba688d3b91a55140608a85008d9f019c07986ce9a1b0fec2354d0984b2161c102c1eb0409340e23f85069a0307244764cff81ca113c8db4cfd8ace00e267dc65f244a1a9a607c36b084d24e62d59326914b3fbc114900890af06e4359c6b32491213622f85030a8520f62b4842f0bfd1fee29191928d6f2db42678b8a895307a411344a58c8218ec32381f3076f0a3c110433f84ba090602a80a88433497c1e142138cc2155c909867e841f24d4267893e805714a40d6401980560064107838507be346a107c06900ce00ac00c820f1a763504033802b00d2351c9db8d32841f01a41f283eb041e3cec9db8f0a841f01a468d83df07ca3cca0f3c525095d034e1ec8de6812b144423c849280bb1a9c8bd8680805712a4033802b00ba023404a85210a364e34294908f10ad025604a931700bb))))) (q (q (q (ReplayFast.packedGroup 6 0x153c295820100664b6c24491af0c0219743058cfb29d62e145b38a9116562e445b98b7d08f24a4c3e092069073014c10085231072066c2a794e10c8653b2a70d4e1235d53b6218850aa9d71a9c41894eb0e962d049498aaaa9d720c441988370e961f0c3bd94eb065a4a4ca5954eb96922d6c9cd8b36a9c313fc21d54c185360882a5fc173034d525ea4b8a8a925719ac49551a78982469a859c0a7092e19642ae858d23964f44294809d085642caa5cc32d06a142ce0298d97010a080496d80290c02185c30f86a301b6067c85954b3a8562812a57d42b214e4a4a859c1e909da53049bf90b2a7a315747ca860503d6536a9e6c65f253645eca5f51158626444e87091130d4a44529cfd3d1279a2f1a999d30f060e24aa980c1750a0d42ce6d890b30452417a24bc0a7092e178492b8055040202749cf803701b2186c1e69300a61b01747968a99257252e2881c67729a21932574d4af15d1125e9868249092e18a496a92d29cdb0cb4565482f807e01ca24bd30d049201546cb80850cb216042c3849701ea187c15c8529086a0ea41cd80d101aa0364146828f05221a8c0cd819f105e153ca59831302ba151c73684871cc920be1e780551b2e0214276937f105e0c4c0af82eb02864cca24bc435092e189430585230b02172c2a785530a56132c67d81250a464c3412485530996153c233852b0c160e14042808d0cb208dca758299005200cc01b83a9013a036c29d848923c2197435388310f6a440ca704497886a0ea424b83130b0e4dfc276901ca9d7536c7ca44978752125a881c8310e7240ae1528250892f160402a80850cb2440c035839b29a214a424b82fb0536193486b83450442073c01985090911125e02a930d22060e6c042806b29a208342c38581070a1964276937f203a40ac17982f10c9a11d424b94e996aa0cb45c544978b96365c94d880f102a1d2c39394e9092e04640af54e9a9d22a149498b1ea9d30a9411854e796e60cb45a053358d06203c3da874b2642539404a9334a9cb2a949498b3ca9c70c14088864ca9c32dcc04a8b84a2074c34294839b013a16041249102a9bf534418051039b2e021432c8f950c2a185c35194db264e067c014910301b55326a64910ca9bb0f8c1fe8daaa61b029c98680f5086a0ae41468124a96753440fd94b300714c369868628a9b71814a6cc617048d535e2ae860525b2162a986c4352619534616594d0a92b01ac0689494a9ab07340b154b3a966151aa69c313295b050c0af530d8b0e16042e580a7010a19647ca86050c2a185c73b8247005214a475b809d0d46036c0cf9255046e182c6cb91030a9e14aca565103835e13b49bf94c11b62440c85990f920be442c02f80e90106114413d930ca95b385451a8a27140a0af4a5654d1859a00e2a67c29d044145f632f917ca99b1a9c35686671efb2d6c1968b9080bb197c02e4ae996560ccc574482fa216440c82f90e121f236c488a8f7d051216640dd882ea9970cb435592bf0639532688886a521bd42de6da90b70452418aa63c1a302be07140a1921ca98b11f42979206a97f52fc35454c38a563852a60c313028a057aa5fd0bf065a2b4aa5ed15f17e952ee053887a9d7f0cb475f831ca9732cc42978b2ea5e70cb497954b797162db42698b62a96b0cb418c42cf859e0ce2370c0650dc152ce243850aa9632c7c1998adca95f0cc41968ad8a95b0cb418c92bf0d5952ae3ac8832a953148c9a654a78212042c32654a589d61a2aa49c5e30ce617126cfd49320a208b46cf54a38a52110a85dd293065a42eaa50c2bd05762b4aa4fc659232952762ea895aa93724648f6c5d51229438e8f690bea16b085c8e45097a1c643ec88690611efe425c85a8065089603c4056c1df015952665b18b7f17122ddc29783b921f5525e592908fa11e4a4aa4ac069019e0d1417f50d38656434aa49c22b045e361aa48d2a322d1385670a93b2a91f026c138548d8a46154aa45c463083d52265ae84d116d14e269c482d0a90f199c5f25485818a030c1a354839aee3fac1149004a90319dc2e0547f86620d3aa3ec47908ee2dd2a3dd2c901294ade95b846ea69319d49a4544ba896095aa3cd3710d5117ae33984e50bd61a2aa3bc7eb0b3551d62728552a8e7355ca258e88a7a311e49e8547197e6431e8638bc8a8df1444585546da3b20d92a02d4050af133f62b28cfca8d70e7c21d5469873212baa33c63509e951963d887189f17197c7c5457d8fc2476c16a82d1023218cc2be84aea8c7108c27954618e721ddaa2fd2b708d55176078846ca8b719cc2f3868ca87750ec3a442e78cd211f429782e70d555166051802aa8af17cca0a545582ce069aa29c2a504a54d4e339935289bf137c34554518a524d322bec3850af947b68f6930ea89f04bc27184aca89b4e7412a944b8e821f9aa24d0a705a5511e10b859ca88b0e7ca0951c580da4712a21c5cb0af151068ed930ea87f02c41ea543da14a15fa8bed17d0d0150ee3e584f48f6f1edc04a541589d65052a1cc3b9202d506ea0d850aa86f199c5d25435854a4dd2a19c0c70a894e1e3319387238d50c640a87ef0b392bfe332866115fd3c662b082009a5314a40518f18892f34a424b542f85761994170542d8a222fa2a15c2a5069d50a65618a9909a62a92a13cae311922e22a12cafb09a62bc2a11c51116fd) (q (ReplayFast.packedGroup 6 0x1caa78c1c1096e53c2a96c457265154ae22584b9265154a62288371078507e612381f90bfd549e0db8e46a69f07049a7552586d20f6ca91c491072554862ae86009a07146468145a1842e16827f3c6631fcd204e0738813007e34eaa4ec01912453b962938ee49feb146c2834fe58c3e10724afc1211189256e15e831a928b0b0c170493f88ee131a0eac0e703aa49dc039492787be4522484c4b91fe923861d28fa8917f145424d487da17e52ac8e445c380d601a4324864106090b6e15e86be841f083c4af8019124e17cc9be820f12be006449385f3294a170c48488bf041e257c49f82db01a2033c036806b00d219cc1a389450662419c2608f108b87083c4af801928ae249a107c5c312b65274107890911c20a84330887d0d852386470862492ab0b0c19582e091c3170ca4e820f1212182c990887d865a2382107c87d0b86256c00c8927041e17bc4aa85570cc2527415983211fca182c33f9321102a0ca43f7835d0b3a0c2c4a24fe59d8a21f62e1895b0032249c10785ef12aa155c330949d10fa181c8c1420f8b86256c330949d041e3f92a8fc2b30c5124d61598622841f0064493820f2a3e2552107c93f0032249c2e1895b0cf6548449a839f041d548600c892700da019c20e49358f6a0064493838504261a649b2839f1269547e03680671e41170e03680670032170c49385db1e422552a8ec80f0f6a4d922e1c06d00d6006449385e90b86182c99083292a3a22fc78188e0aa3b01b403580690cee52243248308a927156c036806b2925078e0f1858c887b0e9421e420f841e257aa8dc1cf069154662de94cea947029ca51546b8a4251d2a27c527289d4f6e292946aa42348449ed46cf839e1b3a6ccc0e11b3140ee28c903aa36f19548db53cb8cea0c3c45652978c9e4a5a35dc0610d7539e62248e78a4a301fc9284e5580c24f2a404c3f1008201ca3b5ce5507ca46e44048017000a1daaa8bc04d23fd4f3e32893ceaa2b04848fe4d1589ba3452a24d449297120b64168682aa2718046c985c8aa2302140458442a2cf459c8aa83eb1bd9543e3218645022d0e762af839d239554361968a74aa17491436654878cbe521aa83c5bb0c99333e1918ccea96714ac2a6548d839e0d12a44c6770b895096a128b16a16711fc241921c892f527c24b5091864a3e827dccaa5012a2ada3dec32d2121125e24b87bd0996523276fc617298e1892720d489099e134c5af44978a52125c88a937f0f79215e15e94fe8f7b14a424b91150f7920e626e91568f7b215c24b919f10ae14a48598497070a468c21184312a0e542c41c8aab157a2a045488095065a1ef43bd94b2907320e484b8b41169e14447dc8e411dbd20e65b98b2b10722e12a85ca47140a289c41c8a52aa131d4c9495507aa12541c31255098c1648a402e5507a34610ac21895059f96151c2a754eb87524f9a986c6130c0144b630586ad8a561ab242bc8570a52125c88ac3a90889444e11b8e44a1af08dca755097865a52ba848c6a920873fb44185001865a50aa42bd30d2166157442b858b2396016c96c86010c26182c5c5950b212d39060b381190345215e294849708824cd42ae858d261a42cc24b84310856390442b86250bf6295c276900090af06147e5861f225a1b742a181a309da445488982d70296410c42b4e418862108c2ae858d070a059ca82861f0c2e17ec86b95072a120a94a858e412121542e1968b54aa132dcc7dc8b84aa0f291c7dc8a52aa0b10c42ae86010c4a0a347e590d5a1aa091a86cd0d921de1a9487954f7811653daa81c1b710754006800900ea22b0d0488a50019c92092c800550186620cb450354ff865a0c6a99ac58708894c3698686290a52125c22084312166172c9868529092e18943058445070a4cd2a7cc5450a11509e06c94f8a61b14a424b90b30aba531c15c8441292e402c2228385086203dca138fcb05423cb440788190e961ed43bd834f065a53fc305861f09da1fe498654ff8c02091c019921d03460464a7f8095169553fe16a8a76a98f0a341498600a84f525ca1384311f2a187ca6b54978aba495c309915b0c01509e85994c706263554a4b9426a98f1574a63858b29ae45bc8ad84ed201618043fc860b2619531e29490b3092e172c22286dd15162c94276909f0232531aa4bc5cb292d53f61468246a9af15742c594d7247b016c8e548638bc2218a7e5c0d52479215e7e58dbf1e5e215c7c3512d9bc644b2a7dc61f1f2953e606382b89bd701146f54e71806639c2a7bc377007153d659984d31679411e10b8bcaa087411c3529042a9e704ec00787daa9e303f409d547b856609d29e6c1590aa5125e24b90b38a521f0241cd47b25251f061918fa0892f1f0409788390f82149c24b84dd096120e63e088390a4e3e8241cc7c10a4e125c9f3819b033e0c9425784b10c86191c325847f0902132c2c691cb07a2014c10092db0b9607a4300860b0c3e20e41949227212f52f441b877b21662e2a41cc53d1072425c18093cd29334fcc5f453cd8a7a4f34a4c54efa5060d3a41cc839062542cea158a568e9b1d34168419d833a1a8a3e0d0b30a461f04a76c4cb0aa553ae30586008f83125c3ca80a700a6080401b87c09e3b195478e54878cd2521aa70c3011073054c18447c1a166148c053849727ce196402982010ac2472c2e5883900a6) (ReplayFast.packedGroup 6 0x130449e4917819603241a38089010e413c83688251ed1093e2e59383049d244e116822f1fd123be949874b0eee42ec47792c291e711f427a48ef862a0d3a047c0892b7e023c4b548eb996a4a4a466c18d1c59231e9519292800f56fc00348738e964c3a1cace231d0d001e0038395017e007403c887323e522c62a285170a150e564b58089011f174472b896e800f001c04780cb0192172c1ca896f11de4e0c1a28917065a007401782071af10e56003808f2b9a172c2cb85d101960324017896b11d64e0c1a28913065a08846c44007811e5734458859722fe231c33580cb005e089c03280c90116021403d8089010e182c00384510692093c48b88ef066242fca3c8d071aa6365441b818903620384140877b25ae50ac1ca48b1819600bc11380c90112021c6c18d4d069236241278825862a233419888b08f47022c0448604811f032c064808f0f4619dc1a447a3811e032c06485cb06924d2c4b147a18312075a0b7c4a7075d023eae680650116021403d8089010e23ccae8929f1a72574c6f088251a6233dc69a8d451a7e13c422b8371084e0a0c27883150f461e843d292e3249a1bac71d816f011e005411e4943a4be0f12412c5cb2ba24a7c69c81bf0b220194045808500f602244128ddf1a1e367422882831286497c93080e11ad9250e0458ddf06e21144018801d0b960f241e284b907ae0f748b38dcd09c60eba412c6730b22022c018801d08ae13044128cf907920f1c1b483d71b8e0ebc634894299f3021c0458d5902021e3c8dc8dd6904b16440428087104a1e2c9228d4f1ab633e418a81011c75353e412878f2372130404480871a9e040498583332649356e2c8882524be115c0df806500f6021c141931f24c203946ad4d398b22022c0438dbb1aa6574c69c931f1b81574e04580850ce600c400e85cb2ba617ac63483af087d574e06680c90a894c7e1b8845109e24c7c41255d18ce635ce2e5934a91e70074044802f010e23cc1038d791a960c546b953258112021c6a78d351b3a20949928e3aab9f0334064854692c721644b155cd803a00bc1038d7aa7934f2416955cb8d420e842f784450b1e4ab431455c98bb6206c94d41e38a4a0ea40f155c7935a145459e55c5806a1214aafce652abe1412ae1c6992b83176ca024539885214e428255bf8112022c09255bd8ac207f475b5479865a51e4a5c55bb8582046c16944a5a4aa129430055af8cb256baadcc29f0c0156de1f28c8aab6b14ac7c755b3885617fa974c69f25d156c61f28cdea6ef1f7c9bb86330af556ae34e8444996f03ac0748cb683c3078416855998cae196c9bf558f889611b2745c6651d164c3a4e3c9c709961a742a98aaea6af016c9ab83ae938f56ac090869d2b1e566426989c726622eeaac7c1192b1e1a7426585530cb2195c5ed8bdf280a181c8518a48ab5f099c10155ad8c660b42ad5d58f2b56195c32d8bc1211e2ce2ad5c65b154156a636387f0ab4f0d8418955a58cb2013410381eb04061a7c6cb916f04e14ca622584d526521e243e355a38d3e103c6cd8d9704e1568698c86a68e471c8c2bb559f8dae1e62acec0eb1011566632b9598ab3704844e75599956a195c32d8bc10242277aacbc9eb02422f32acac04f2379564e32c865b2379564623385beab1f132c32b958d2b162f7aac6c4cb0d3a19642ed855317b5562e34e8552aa4b011ca924bbb8cb6276455781211775338625c84b719c1562633b8308ab0f158c30054478cde511aac2d5471aaa188a794d0631e520b7487255838fd21d228fbc65b064a47da735c2bd1cd556067328d010a0955fe29283a90955499e19986650baa2514933929aaafb119c22f8d66928b085c4a250119b023fdc11490109a7b017c03080651a7955ee0f48e24a80f197c3039406aaf3196c28c86a2a83303f40d99418aaeb1a8413851dda6ca11dc8ee530d86660b0c18c4e578ac64c3270ed5751cae3872abbc6131acd55d60c78e1caae7063c0c38e1a9e8f436c2cb90549e872ca41998ae69d4706d407786ea9d3b19bc10b89548ebf45c4195875e9d2f14942584e338ca614543fa4c6989b61a2a610ce3318d2063c6104e33831a061c6114e219c4206340c38e329c4338840c78f469d0f3a1c7034e2f9c5e37ea749c02300f13a367068e9303123a8a743ce9d03123a32717ce8703123a5a70ece2f030e387272bc18d1e85076e070818f0f32395c0ed48439086036aab8c101027555be19181a8a3c34784123538189a2198c2ef93810cf906860d0871883ab06cc0ea556d83e216b4110556b89de05f2ab4c5a70c993bd60da8ef4aacf12e426a5565807a01ca972c51f09ba05942a6815f095a0c2c0e692e4aac7147caae556185860c6aaafc1c902f5557626e8552859f00dc01a82cea5e306cc97881388f0f1e1c36f555b809a472c1035559864a52a2aabc0ef03ad55566a48146aaa7267c10b89e8aaa307c414a821eaa9f11741be83d4aa9b0f84235554b80c2018c172554988623992aa3c29d04495016a03862b2809551609095438a2a40c2aa0c6c51135082602d8208aa7f14942224e379c6e166aa9ec5630b8154ee7ce86150bfd54e619e8362aa6f182c76255358a261fd2977c32125dd54ce02d94f6aa3b133ca8e8f2ca66719ac999553189e23d82a97c5990b2a43f2a85c03f01fe061c073816d2a16))) (q (ReplayFast.packedGroup 6 0x339a611c0510269208e99f87fd8f521e74212472b855a0acc39580e701be31c49588c228e5731e439583d70ffa099c6448c8f1ab256da3fec3d70d3a1ff464783e50882466c64547fd87ae1a746a984448e570ab415982490e56323c95887fd18611cae63c8bbb0cb609246468e1b0e5631d46168823030a063c6928c468e57092439587fd18451cae32c805b040e07a40ee80290cb609645dd8249187234943fe8c29184e3074140803f00e61b2c395823e9873196432d869d0d3e195c1598249030a06a44118c29184e38b43d59279045a30dc615861f193e0c4c61c8c2f05ae209a716c82908da30d422381c918d5386e32d8c71191230944118185031e30fc6efc0590269323663c8267191210d463c8267191201545dd865b191a360c039803f187e029c09a4d8388921be263cc04118f2099c64783f100e61b4c1338745191d35b62cb8c7e98f30e14ad54c6d9876366460f4c6b8cb21a7c15a8eff263a021494c4bbb8cb2195c1598d49177631b4082810718f20c4c0ac82d71922315c6358c7124921bf43d88c8f01ce497263cc6591a923212636cbbb0cb2352461f803f1b0618fc31e8141022e0acc32b8bbb00de057418982d7039206bc63680fb0d3a196c63c854f09da0f5c6b68073249631826e3d519265535b65dd83d71ad9360e32c8d491776009c0168eff18f2111c01a801f191e30fc01f8d83088e196432d83af19120fc437c88089b070f5c37d4d7387be337263cc0eb01ce31e2636cc6d0cb235246484d5b8cae3aaa636cbbb056631b2398c0eb0e6131b603784cb0cb2352432b94d319092eee32c8d49003e009c0168033056a0ab41598d8300f22eec30f8d9b0bd2105c1108c6d1dfe111c64286591a9203ec32b831302aa053c16b8cd919ce337c6318cf1194631ec2cc828901de06cc45386ba99b3336462b84b9191533664e38c3e98db19646a486390c7e195c31e8141190a0c4c0aa8d5b06112eee15a8d83056619646a48027005a195c156862118da186406d81411776371c1898c849777007c03c862102823364019869d0c7218fc34f85bd2552377cac58e1b060605546b994bf1b3a38ac6318c4d19da13045dd4e2b9bc2388e25c84b518c9386e01992a9004e00b485e82ed198e378462d8cc1098233226f0c6572b1a2f7a6efc1410c7218fc31e815b02ae0c0c6adc1c7022d33660d7859107ae03ec6758d5b18ce0b5c09c86fd0f26371c2de8ce308960f1c1e284b906d233bc2098cd89b8f18e431f863d2b120c140e38155022d31b615982ad056a360c3108027005a00cc31c863f044231b46ad814306120c1463390bd02aa056c6798c5119de36ee25b89c698db0ab401982210c4219646a4803518da31fc2cb8d951915367662f8cdf189233844e34c6d8c4200d46368d9588ca0f52636cd830cb235246368ce582b63212636c6591a92322c15680330442360c32b958b19222fc46368c5709723392636c1490286053c08690a318da31cc64d8c45030e554a672c5db17c9329e65385950b2e3392653cca70b2632726c4c4cf1745360e32c8d49180535d632b8313181535b632c8d491ada03ac9a880729ae7009c016863f0c7a46a40e681c9022d35b601f8c3e84e7495491f82729ab7195c1898cca9ab30154ac94d538d3a196432d805b08820ddc1d74d4f8c2654f26a6c78d1caa351600b83c29a7f40847f5822d1aed34e66aa95511cad34d66cf90b69a63072427e817e9a3711e479c84f29a1f0cb41988ad29a0f150c06480da927b044c0bd4913a022244c49e9011122635d267cc3311cd924f61158d7091eb531c30b86228063195c01886a30a42146c29e40318c421854018868b0c861a842a9853d0a8a0724aa4403189d200c48e6853c912b2a648fe8b3280f719a4a1b40318c42185496a862911ea00c444a81c901b603d449e884d00f524f644a81c90062188430a893d0a8d22564b1851b0c42258c21884e90c2a4b543148895269933de18782fe996b0f941ec8dce80f739342a14031803a00c4adf807b075d31a607b896b809e01e24b3c3ef229d258e274853c927b18a447a853b235203d421891a2912b142c2a286430c8e030c346860506222252104c3af006e0822492c021006e0eba47ac019041e23d4482c521269923d63148905041e13a435082a10cae1a2c8ce86751c2e22dc9ba88f4920b083c482891789d21a2a482c52b0c863e3c00c89230a5e2492003d5bf000d23762919330800f022472b8006917b2164064484b88ee133c24a48479a363a32421c4d90aa51b0629283a92a21001e4b3800712c5032606680c90116021ca7c4007800e033401886c107a92096042802d003a021c0d481348d83001c066808b010a46b4728843e8a7f191432485be811f0af4a2440258b960fac4254007800e0094047424f9c7a3a12065ce2b1e7e063474a4025804a19d46b9407b819a032471884db0a7d009601295cf0192033404580871162191c3d140258116021c423824f004a032406680bf0196210c1168917068e022c044808700f63d7c826904b09e22374482832b117901ee12780250192033405f80cb108608b448b929f010e0d1c6f0805f0116021403d88251ece3d9470d8ef11ec6114c1f580df09820a0c3609528904b4a7c12780cb01920d1c1168025019a02fc421808b104a41a4788906709e2) (q (ReplayFast.packedGroup 6 0x1f6a6f0c0810506498203ac0751bc2374e0a98e0080eb382c0a78069089611242278e071c12384c045837d2a9e466c6e986770b7a01d4a6f4de1888e307467a816505e20bd41758dfb045a382c708844b089e381c70985ab287d374e223808b089611342278e071c1e384c1be83cd00ee42f26bace0105e237ea6adc33921b9354e07883d90f564cfa3fecc6b01de0dc422487fd2a9933c630f8e1299cb1e9c41441a5834a303a66cc27704f209ec13f8dfd1bf655b47094caf87c231aa656c4650c4132ae1e680c700f11e6e078879b0f4e116497b4ca985e23802651c28524c93236aa88c7985da380263ac40912d531b616b8dfd215237d2624ce0b1877166422c80f1045233d4700815b1c1a37dc60d83e10f56497c1e283c706e230ec25a8e091892383a635ce0d18b3056c7004c53889e382a627d19b1c1131260d781b3036237d46f98503030530ee009827f01e2112c03292428f2349546fe470184fe03c4225806507c608ac7008dfb1bf2493c6fb8e03036a1c04867801324851c0613f87910fae1c0261cc14f02a633d41f48e0c986b112c7054c339bee06c48658df49863053c70045a99f32256a2d1c5a90b4530be203893881370c9404d81ac984350ac85382d091db12b477288ec980f301c91c8dca980f0f641ef8de4980b1aa432f94bc90d738744354bff9e9e2e3a5fccbf915ca0ccc5934bf986620cb456a4a179e860cc41968ad6941354045048333142d2eee571833316491cae5b989c302422a42359c51d26010ece294843a84cf099c7fc827d1ff9099e13c8283200d0006395800104ce300215ac5f50c41099e00086570566099c1898c7284cf099c03380010c7218fc1d9815b029e30f463d8c5517f2271c25c84b7061231dc63e81cf05690ece0008c72856b118c63542ad99b23242133c00102aa31ca000c72b1776195c32d82b50566000416b83131aea099c025814900f204d462d83d7030a06cc66280ef2aae09ce3a2871884cf0acc32b800105ae0c4c622824904ce30ac6cc86db0e2a063c32c8cc504e6316c6429557035e5552139c18f008606cc73942678566195c00082d70626301a000c72b04920ecc6028bfd00022fec6e982ac800318e431f83b305661cac6028d7504ce05641818bfd18262eec35980010d3e09cc133806b0c2618842f48c21039e55f463546b3836603bc32d8c23032a06143598bfe980b00046028ce504cd309e027844498431a7432b865b183f153c2764c05809a30121d9c2670e56054441242678d3a154c13383b30002331cacc8075180a32121d9c3b302c5099e000872b0cb2195c159831305e2099c0af957b1805099e0aa86570566000418982f104922fe4619826719212fe60aa82b30cae0c4c178869d0cae196c2a9937f00ea301466c8bf9041711941054c058cb24cea105d5190b7a00dc1ea40018e5618e431f8657056609240008c050416328c64d831302aa053c1848c4118b2271c6e984b9096e309c64e8ca51b2e1b3c5fcc40f0c41082e0ad8c9a80031cac000820b076620960a98c0a876701a4159872b1aea051463584470cae196c1248c152b164dfc1eb8c1301de11c460587a902961b5c5fd8d99055b2fe41338c02841700040a4814f188a0004159814f055a092464292b104b230ac65480e1031e010c1d940018492082c60f8001104a056c62d8dd302ae056c622482582b630aa000cc1f104a082c5dd82b3049230840008c31186a30bc62f8dd3189130d60778c1b0f561ea492c86d718da30b60d984b90279000632d8155009604d40c28c2b18b6330466281b3000239ca610c6390c7e356c61981550609307e412820b0e5618e431f82b3049235d45fe8c1117f20c140d980e11ba62fec0ac8c15097204f437e87b11826306e225954c904b082c031872b0d3a18e431f869f0cae196c15a82b3049201b461683130612307c5fe8bf9036601f40708dd317f620940ac85531826308430f8c1b0512113c3824c21982a188460c90bd1872305a60fc63f0c720acc32b820b185a0c4c184815502b60924619869d0d3e06b432b865b0aa630c46108c1f1876063c4e389d3099e27aa610c0ef00c609240d98c35183a308430f8d9b18a600ec1448cfe98431a742a9806d056a09243108c5108ca001c63590bd038e308261ac06d0cb20ad41248dd3138e309425b9291266e30d420781cf235130ce6198c631ba63132618cc311896374c6304c21989e03f46e98c211cce30d2627cc51189e30e625b8de0985b1cac34e86390c7e0ad41598249060a35d46158c5b1ba63114025807908121112105c267041630b4642863f0c72195c159831306120ad4395826700da02146018c571b2e10340aa8c91187e18844e384b7217a324a616c20b0c7e099c12e872b0d3a18e432b82b30c4232141898309185a300c6458d9702b61b3c9988e2b192130b660c8cad18ce33ac671815501020a040d980ef0896209c628420b84ce0974395861f1872301c1058c02980f099c642420b8dba082c02495a2841730b432c863b0c72195c2e485f518ea301c20b8cd90415301e5fe8c0718262fec0d9808101de113c413c0fd0d75082e0318cab19be339c6318081104e112c07781b3041531d60aa8159083530e630f826704ba1cac60d80491b2e568c20b8cf1190a055466c4c2d85020a246574c29ab62) (ReplayFast.packedGroup 6 0x384c38d87919dfa37ea38dc08308c6383c1eb8ff900c60a246fb85c1836e399a250c60b03ba00dc0108c1d0b22159c3c882d705964fec33b821d0b8237ec6cd8289043633d438d86cb1c163fe44048e051bf2161c20383af2336128422047918066072c0a34339837e01847fc906706721b2c93a878924a604e40078017209e384c1058e070896200c6f085910f210ce67fc8c1d1012381419c807307ae0f941fe8e071c2216cc1e85067837e01847fc80030012001409c8df90dfa496491f87930b22200c70385bd1c26413e227828b24c1412e70181b51bed3a1e7038e871c0e0da422583d71fcb0f1492f87ab10513e667028e0706d2112c032808b07ae3fe40e5845f1f32384c6fb8fe500ce03dc7159315263a0a446fd8dfd1c0616640da89431bc13f960458f991c26381c7028cf51fca3a1e2c88e869fcb112c7fc8ca09f33117c0e582931c563f927b3c3d71ff211ca00ec46503960a4c715801d000e366c7084c4f8106313a755c0e700e53a1e2cc8e951bf5395672a83c29a770c5c616c37d06ea10fa2c4c1cb04ee09fc7158dfe8397162467a81cb07ae382c0618e0102b638344b583ed1c0916260e58e0b185a381c06b83fb07e23e647064565881a466a0e5c5651bf6382c0e5844d1c1e073c70181cd1be607248848ff90b121d1437e41cb9c1606bc6fb8e871c06072c0e381cf1be644247078d3b1c1a12dc09d904b0df934ee69d8eaa9d0f382c7fc8f671a7633d474385651bf6018c0d78287209e37cc0e68e671c1d413e2b28dfb00c6382c7fc8e87035e0a1c930927905ba086c00a86ba9d0f382c7fc8c2d1c0e15946fd80d7010601fc05a8e091bea0df40e281c7039237cc7018e0f027e12dc1e6840d1c1934ee7058ff90aca37ec743807f0006003c6fa81c5038e37cc7018d3b0b113a1e2b28dfb1d0e3462826c6d320971ec44144e87a096384c2b28dfb04523a1a825ce0b1ff230b470385651bf6018c0d780d70512498493a88091c0a40461ba9340a00f37fc7feccf11c213fe60778df69ecf16446168e071ece33d47fc84091c0a30b4703954f1c1638241b588229ff330b470380d707a53d9e7b38565042a37ea7b3c591185a381c2b28dfb01ae3d9c7028e771a313d9e70585651bf6018c0d788090d96085c92987db00fe003c6fa8139038a37ca68cc22d1c2130b670585651bf6018c0d78c2d1be6072c0e281cd1c0637d47078df7050e01fc0778d1919ea0f947334ef180e600241e24d19985a37cc68c81511de13d8e1ec90849de3382c6168df3039a383c706855107c212d45d04d199c1630b46f981c51bea01fc0d785651bf6018c6fb80ef0396380c14381cd1c1e0f5c7334c2d9c16112c2b28dfb035e37dc0778c2d0982383c0e781c91c0637d4884828705ba3d8a616ce0b1bee112c077876b19ea31ac6fb8e0b01de3bc42b28dfb185a34647b34fe9986233d27ccce511c093da62b185fb0b813d9e16e8e029ecb03b46fb4d19835e072c0e381cf1be6442468c8e0e9e8731e47014f3f8b66088277fc6a51c25159677f8df31862159277fcf650aca3cfc2c880c31dfe16b42d98e131c0e030c2da8e0505ae37dc705845906d203bc1ec8f43078a380c3c781c7039e46e4884934f1c1d3bfe10e82d71bee38046fc804d266e081c0ad855b1c1a556c2048efe9e7f035479c4eff9c0e3bfc705456581aa159479cd1ab1bf1159679c8e110b5a384c2b28df3039607347a78e028acb3ce470885ad1c2616cc703845919ea3d942b28e0f039e3cfa7b2c0d51ec93cfe79f8df68acb381c2608e130b2206bc16b813d0dfa1e4c1e383c900e2004c00b86bb05160a142b28e029e7303546fc8e011ac60bc41768df31e7237da1e3c4c1078d3d966b18df89e7f3cfc6fc4f43835e0a2c22c8f430982383c0e48df522123d8e03f86ba9e8739547898081002637f41e4859124a93cfe79c8e1119ea039c06a81e9263646ac70385910b5a384c22c8ca1220e381279cccf501ce035479c8e131ec637e46b1923f1e860b5c2c88e0707d63cfc70781c91bea492437e91b90f261b4403980091006382a7b1ccf51ebf08bc6ff4f3999ea039c7018f391bea07247a7c6a51c1d3d0e06a85bd23553cfe07384c108ae1dac7054f399dfa3ce467a8c53020201fc0d780d50dc93ce6142827f1bfa37fc8ad8df89e230b5c10f4efd83d237e2755cc5919e9371e2de8d94991b072c0a34565991a37f217ccdf31bee0be407b828f1c22001c16b806b0442164433b8eab00f20f5c6e381611dfa10347028e0b1c0e0da422583c50f1e46e4924813d027237d426080fb1c1e00e40e485652b2238aa6e3c28f04420b5c0ad8e0d1bee382c77f8dc71c0d3bfe0778c2d1de3306c3d886fc9d5701346fc4e95a47e37e2746c44906d61092743c61f1bfd3a162c88e739c160a546fe8081051e37fc14e8e1300c209dc078844f1ddd04fe0df806105ba0044930927324f2005410d4011801e004409f4c3b853630ec6fd42f9836606d46f982f91c0539b6704954f1c0d1bbe1ac86ee9ccf113492148b1839e17ec45885469c7b38049278df89c7703dc20786289c631eac3d3925929e538b600e808b017e001c7048e1100f2382c20787fd1c0d38ae03380f701b538766fb807500be01bc06e8e0d02ca0bc41778dfb1c060a1c0da87db00061cc270dc1b504fa)))) (q (q (ReplayFast.packedGroup 6 0x2bc07d8033183a08f467a8df703660b347098c330486089c16b86ba859b04346fa81150796381c0568035003e009c0168033183a087c11091030b4e384417c87011bfd08f60568df31c1630e405780fb006608f437281bf1c0600cc29f423d8796381c1f280030df5004601980111bf608f414d8f11002237ec11e829b015a37cc0e083cb1c0e13040868df5022a044c05780fb006630749a786fd0f2630e493980810106004c6fe8e090792164411385fd05f6193211ecc391c060f2c70380fb015a37cc11e81c1098202bc93982431dfd08f60088dfb05ae02b46f981c10066088c742821e80230b346ff83cb1c0e0c5470985990b4602b46f981c1098202bc0e5823d0156004409f82d71c06152470045a38796381c0568df301f60a341488dfd1c060b742d1934e847b30e411e4315815a37cc0e083cb1c0e130405780fb18720c52166c0ad1be607041e58e07098202bc07d8f65059a384c18ac2430f190b361e58c491c0d090e04080831bfa17ec704423d815a37cc05781c10796381c26080fb0f19045e2779338821b045c086417182b633d208bc23d1c26045c6fd80ad1be606e403f83cb1c0e02bc07d8c391c16112c70091a70d76383c16b82dd0dde380a086c0ad1be6045c6fd817105ba380c16b8dff021a072c1a441719bfe3d942db83cb1b3504367b2823d1c26045c6fd80ad1be606e41e58e0701f6072c06c829f0532380c6fe82dd062a04342db817108ae13bc2fc423d822e37ec1e58e07059a08f408b8dfb015a37cc1488e0305ba30e4121423d98720f2c70381171bf608f4166cc491bfd08f60568df3022e37ec1218e0105ba380c11e81cb0a91090e1e585bf1c0d08f61e58e0708b202b46f981b900fe02bc07d82d718721aea08bc0330486045c7b283b71bfd045e0b38243022e00cc11e85b6822f0f2c70380ad004e00b401981cb088e116422b8e131c1e0a7411380db059a045c24393388a7f31e410f42439872090c70885a70b5a14fc1e58e071c2616fe22c85b7815a37cc03f81b90b6303ec05786ba8a7f0b5caa8860084870f2c7038c35015a0f2c0b385cb0a7e0a7461c85b71be606e403f8e0700c202bc07d8035003e009c01680330396307437391b904864d3c70784670a8e121c881821e8a7f543c29f85bf0c8e045a1e5c0ad1be616c43b88dfb1c020b7470183cb19ea0b5c0e587a5195639b62a48dfe99570f2c629c22919e91e9614882291bfd1dc61e58cf50ee216c416b80330b664aa47af8e1087971dc42c885b105ae02b46f980331bee06cc1e587a51c050f2e6298771004e00b40e583cb081e38ec70880db05220a6c6ff822b845637ea629c035003e32aa405c0c707991e9616e8dfb1ce6087a3b8c03507aa02b46f980af01f6111c231845d1c1e382470581c101063fe43c68e0b1ff202b46f98061088e118c70781c1015e117470480830fb61b2c01a84b707a23834202840d1c0a202467a45b18b62118c70780ad1be6111c0e08e0b1ff203ec057845d1c12020c35d45b1806a0f342d886fd0f623d9c70545b1815a37cc2d886a5836637da2d8c0ad1be603ec09c45a3a46e34aa121c0331e2108f616b8222821b1c1c3b892e303be0b7411e82a526c102b6056810d1c260a4c6ff829d1bf608a47f4411184563842086c5a3015a04346fa807f0222043c0578c1d0b6237fc1478dfb04861a946188cf5045a38443d285a51c0d1e966fd806308b230e496b46a5848602b42d88dff051e37ec031810d1bea168c03f80af18a64b5c6188cf501ce37da121c10d1bea02b42d88dff0522380c1468dfd062a0a3c6fd81df015e49a412145b18d4a37ec6188cf50066043c0888c1d045e384470082f1044616c4ab446a5815a031400f8229189208ac67a8e07101638422d1c10d1bea06c46fb40ad815a380c0e58349078f0bbc70040ad878e37ec031810d1bea01fc05781bb0d4a30e4056844708ca119c23086eb1c0e383c70487a509e24e5a056c6a5078e37ec088810f005a307405685a31c22371e0e5822b045a37fc7158cf4815b1a9461c810d1bea0f1c6fd80351b8e39b40568e089cdb00d43528e6d1b2a381c61c810d1bea01fc05781bb078e37ec0318dc70dd61e941b881cb084e13bc2a34e6d8d4a30e40868df500fe02bc0dd83c71bf6018c01a8dc70dd61e947078efd1c1213c421383711cd93bf66fa80ad80c617ec0568dfc9cdb36547034dc79b2a366e61a8e068d4b1a9461ccff91c151a9670986a51e9e314c01a8da31c0e38041e38dfb0b32018c0868df500fe02bc0dd926124ea497c0a78c391de233d2629c45908aa39b2352ce13078e37ec031810d18a6384c6fa81bb00fe02bc373924d0e2a1a94707957d037603ec0e5854709de05c46fb832d03b10f1e6548d9a815f09dc01980af043e3bf47098dc71c0e02bc05d80fb0396307416b82cd1e8616442d6861d1866384408884871be6151c707934f0dfa1e4c1e383e31c153d0e05782770066088277ec0af04ee00cc10f828b20ce380a6e3c0af1dfa3d0c05780350516371c709506798f202ba77ec0af04ee366e019821e986716dca8345f98a8e383a057cdfb050237f413d8dff050e380c1448e13015e09dc07d81cb183a0d241a282d7059a37dc1a583590bf2538c17e92f11be5070e0e18c3305de380a38dc03707aa553c6ca83d11c12) (q (ReplayFast.packedGroup 6 0x164412141f38172030405f8011183a380417482f31bf207a46ad41cb803a02bc67a41c385ae01d46f98e03037e02e406e80c7003a33d402f822d045237e47088dff1c1603e605687db24c21aec3659279000a00544048073043638141f285911cee381a056c0b91c1601d46f980dd003a33d4040800f1bfa04e468491b91c0a1b4440440758022072c0a38d7500ea070c6ff40758022072c0a38075078e380a03ac0ad1c0e00440e5814700ea0b5c07c8dfb03e616642cb8ffc83e702e406e801d19ea37e46fb81b500be32841168e051c22342417d8dfc81f300440e58ca9028d02b66e98e0b0022072c0a380b9018e007467a8c1d03e6384c07c8dff02ca02b417a82eb1bf650fc2d58d1883e707cc07c8dfe83e7007467a8e0d07f600440e581470172037406380c1017e30740b282f505d63874a1f80b10d96128401c803b00e503e600e80b9054203e2086c3d7233502e605c810d1bf6070e00e8c5282e313f40be410d8172043414e9282821b382c05c801d19ea04341178e10821b02e400e8cf5021a381c2258f390b2216b4709827f0f361842086c5b302e102e600e8cf51bfe07cc708823d017237ec2d9810c8173382c6ff823d00da072c0e180b9089e11247098e090526022c06d40b99bfe07cc7088cf11bfe08ac1468dfd0502382c7fc801d19ea017c17c828d1bfa077c7008dff045607cc70880b920960a441ac861f0572384c1248ca283870a346fe8281003a33d47008e0b1ff237fc11e822b00be111c23184651c1e384c17c81c3038237ca17cc0811ddd0a3600e8cf51c0237e47058ff91bfe08f403681f31c22017c0e5931d051a3424231845d08ca0d647028e0f1c12384c6fb8e0307e2020c14481b51ccd08f6703822b003a33d47058ff907ca112c17c823d1c110bee6f092791a550be670381f31c22382c6fc8c1d05f21a8c132933504050be600e8cf508963fe4115843319423812146c28d26d908f62a093048457382c7fc81f31c22187c709822b1bf61664703859105f2402c704801d19ea08f49118e04847b115411e42f983e6384430f8e13080e38142c8954f1c16113c7fc801d19ea382411ec36b084a1e7c93a88088457164474a41f3803a33d4115859103e608ac00381cb0b2a165c7098e0705264712115c01d19ea08ac035822d1bf508ae003801d19ea00440e58c1d045a37ec6fc8e01262a48b40f482f3088e0ba461c8d5b1c0a08ac6508e068457117421f41f3821a37ea088c1f3044100760e5806705f6384400383391c2608ac17c801d1bfe0a4c30c80da803b382c17c822b0b22007470383391c260bec708800700ce072c22583e302220a7406d8461047a38243d5837112850be61158591003a381c19c8e1305f6384400380670022307406280f71bfe382c22583e305f237ec2dd8df91c0201346b181e905d200e46198d5b06ce0e0c70283c51c12497c6a942f985f6384406380c5000e371a115c2fb1c22001c1158dfb05f203140638dc685f3007470382fb1c2208ac6fd85970672384c0038df700ce072c0888dff05260be470580db1c12112c1f1846706e23f9470741119bf60bec088422b8672384c14e8f38803b007419c8e130796119471d83d2803b0bec70883391c2600746ff85bd04550f2e19c8e13003a37fc23282fb1c22001c03381cb01b60a7411543c984fe498219cc60b0c420bee19c8e1305f6381c2078c2d12710bee17d8dff19b230c46f98e0b1bee3fe463582cd889606cc1f084b9059a004c6a6433985f637fc66c8e0b1ff237dc6188df30366018422783391c0e31647068c1b097238c2166c3e105990ce62078c4f1c163fe42278c311be6018417d8dff19b237dc0d98704862b103c2d990cd07a50bee6fb8e2d062a384c17d8e00862b382c6fb81cb003a0be470387fd1c110bee6fb8e2d05f61b747028e0b1bee103c7038e870ffa383c7cc8e0885f71b747028c311be6056c70682fb097212dc7038d3b1c1d0bee7058e0d07da37dc2278ff9186237cc0d98ba10aa234ec70387fd06d23954704845f0b110be623082931c550b360d984b91ca9090e22583d9259d08f62258caf28b905c638d8f3e822b118c1ea81151c1a0fec7fc836706fa382409fc44910450456296840b1c223d7c086cd551c1602be70080ad85ae0bc417682f305d237cc19c8e02804f0dd461740118796381c61a8df70022384c1218c39004e02b46f980af01f606cc3c640118022383c0868c39004e0f2c70380ad1be602bc07d802d039604546ff8e0b1bee06cc3b58cf51c56117c70480830f1904561e58e07022a31246fd410d804e04546fd83cb1c0e02b46f980af187204347098599027e380c1488dff1876382a086c027022a37ec0568df3015e03ec14f82991c0637f40df82dd2659009e61c80ad1be61a9408a8dfb0796381c0868e03004e0a4414f8dff1892384a013c0ad1be604546fd80271c020b5c0868e030796381c25c8e0d039639b41148170821b02b46f981151bf60b74013c23d015a37cc05780fb0d760044707810d1bea009c01681cb0106382422f85032672036a11ec0111c1e04346fa81cb01b208f40418e09052b140c2a3423d815a16c46f94115822a0a546fe8081015e0a3c6ff8f65015a37cc030829b1c0606fc3ed870f1bee0d340df81d8822b382c61c810d1bea045408980ad1be6) (ReplayFast.packedGroup 6 0x463217cc1690a261bc214dc2f9053635024caca5f132a04845664c9f80b6161c64f49a79e72269a79fd2591b8d3ce61968333132d3c5e9b592b494c329cc9468a609e230cacab04f09937a0cb4ae34eff8c9230e24decb6d0a2a26f277ed4cf06113bbe1c682e898a7314c7964eeb967e257c4d74e9581fa025a141c28705064122743c9f10cce1ef2742c187297139e61968f8a9cef043c6464e7389c239b68cd957707a1131e23e852f098d399e094813100711e860d887a09c7b06c4a8542cd81de0b3260dc0ef1835346e2888d1a996b0f8c65a442d885a571271dc5db211d064e28a81929c5b08a48bb4e2b88a24e5a6bac63b1ae9118618784609c3b112c7b14e138a4a51a229cc5170a71384606f95649c1f0acc8974e0d89ce562a705c4b52a5938261859538838b14647844183838a060a703c0672a2d38169d994cc8fff194c3ff4e03888e39e2700c607289937fe30382549bfb0c84a3d4dfb8a424cc26fcc51b283937de16593fa9beb0dd41bf84ae9be7466c2204d8d8bfe18142328d8c83d7080c10381eb2ae9374e02b91fe8f4303843d04dc7837255c20ccd41f079d05c60e48107033205c26a0c6431a81301e6e38c0707d20f841ed8dc89b8f4f046e383f507da37526e3d13d07f637126cdd3a521ed35d632086490b65357e14d82249abb42949b24d5ba0e6190c7594d538be234ee1d091cb0c8252922d0c5d70b4134b63ac82e09a33177433883b90aae085c2cf49458cde2512684c1291e2933d62f693828443088491f85610b1520fe2f38311107d33c615992e128f533663398fdd26ba205c14e8d62995f138481e4cab88423f5420f4ca9864655e230cc3230c31168633883b90b410e5e1cb84aa98f30464a2a4c6da33610ea635c64f1e2d31662ab944698a74aaca5c4c4f88460262624c5d7042e41f2175c32105d522fe09088be98770ebc02a91a2947f157424b8a0b87423ea2438c525095521be040928082df01640b7445993f230ec50582bb023221bc4388c490e9e1d2439387ef0eaa313c2e585ed0bce28f451f8557042e19bc9e48231288e167c17282e104fa03a422c81bf216a1d1a627cc490e921d54627831118a64672627c9f91876282c15d8a29189e314e2748a3a989f46b485a8a3e989327e461d93e9141530ee9e58a3a98730c0c182829b022130d60b49560986747e41704c318cca30be32792a6985b1c941194c1d858620023f6c7ed288d250ea2784e31abd1e1e02283930f0e024a403c655100e1a6c3f1875312852b7e30387df0e96250ead68578926b1554315886790ce1802411c1cb0c8e5522404d2b91e591e9685981a28f3f476405645c3870218121a2c29f0f4a073c1a285c30f3e4ce42818e4c8b870a7c0e787a5068a20240e784670a8e00a419181cf053e140c1a4830b06ca170c15994da90130a7ca46476b88961daa3fec1b303ad0d16ab783448f4b14742918d2c8f3f073c14f90bd010e0d14ab7888b0a3a4a223cdc5570cda18da3c8c2bd27111e3623f84312b0212ba3b8c5ad2a8d1c6e1d0858e8e031734330926c8de3483c41887610f9a519c18d46ef82f606040e485048dcb092c7fd46e381620f32352c033006e3e241d746918a2a3baa30cc30b06bd17f6a9392771d5517e6aab9233224516fe22991328b7b2514ad494468b770c84abc45b7820e05f22d9c0b107a116c69798ade8a7714ec3594299806e091c14c883c878f0f1c16a45a78ad6072a2d1cfa31aba08a47cf4589a89615e22a4cf691cad150615e926c8a7f14949a644fd8bda3f7c02d8e7489432ae44ff8d571575118627586750d21115630b905287970eac0f343c98c264c4a1e3cea50af50e0e13782750d4217ec22043398a2a272217dc6a106bd0be6321864b06050bce191835e85d70acc1ae42e98a2a04849b5849a85c709449ad82d0851b0e7c74b427b8de2049a11ed30f154908ae17184b723f5087e2f4893484370cc4a1541f38bb215fa0f8c1cf0a89072e2188604838727ac28a8bcc822b50b45e640f9a3aa0ae205cd2ad0a52475495840af81da0f22056c32306c1026e07786e280eb0154a7b401d8856359a008d16123a6487428e809a801f003c05c80c7018a02fc0088dfb04f60a246e390068023003c00e8cf51c7a380c13e8dff1c1602bc0e1400f801e30d470380b9018e031405f80111bf6382c22784491c2638241be8dc724fa3842008ce0b186a381c00e8cf5089a113c7078e130b7a0452007c00f002238f46fd4011801e01d46f980b901ba031c06280bf003a33d402f82291b8e37fc7088df91c020d647058df7036602b43ed92610d96497c40480111c0a002400286bb042e200c8088e06815b01d46f98df70366020403f8c6d0159004605c80dd018e007467a880900e638141fd83e51c1a3944703400f80ea37cc05c80dd018e007467a805f1c0606fc0088dff1c16003c6fd82dd045a384407c8df8801f00446ff800f038748b46fc4011801e007467a82290f220042060c0c5043d004605c80c5003a33d4114821f1bf5003e70181c31bf6072c0078e05002202046fe81f10106382405c80c12a6637e2007c1cb001e000c16b80751be606fc05c80dd003a33d470583f1249601ca0e5c0751be606fc05c80dd018a007467a805f24c2497c70581cb03e637fc702822f1c2237e498d91ab1c0e))) (q (ReplayFast.packedGroup 6 0x1b400c831100d101ae6c585991b8901a600c8069041d019e1b4839280530c8c1b24019819e00648cc401b8a5625b200cc01b019e0d1c00c89231136203c3a580291d6a046444791fd11a100a644d880f0e960064036830b111e4c3c45b401b819e52740678663041e147c036865b00d6019c48c92e50616046400c888f003622dc15d8ed90b96385c489401b803600a4496820086e738743788373092524b60368321003600a46be86a292530f7c7eb406989d201a248cc4dd00d1243e191918080d301a40338162921314647e0469382021a4a378c44b07851a4e277816c80db01b4067cdfb041d01b60678693061e01b403586f10cee184c48c46f1911e00648cc89291ece203c3a5929311a11a4e00c890f116e1a4c496890900d6019c6a089130542223c9e986f09a83006445b888f05761bc400d8029040e4c3ca498749125224c63aa90b49213006400d802912464d1c0678689003201b403580690bce24a410b8fef12123c0248ecf451e6124562ab83c6921f033c0368067062613ac9c548b3899e550428a8f2e8d27350406745718ae2498a067c20f00ce01a406784e702c5033e75a8119019e466400c806900ce223c0b184cb12463f9c4684347868e134c2688930868f248c267891c819f525406740d1921e405a067c6f101a2033c34988b3068e24542f38331003201ac84a89289233158c2e4491591664bb2464c6730d1d22ce2f986938d26034406783470de201b40358019116e0cc4794868d0ce63d1c49446f1a31a22cc48a85e90de201b4033801b00523c8410346f18de201ac0338d3e91671bc4036806b1166232480b8feb121f166481148c9803600a48c690cd0b22246433d949b0de222cc036806b1ff522ce48c80690de201ac897832905fe22cc30586610b22463489488c90bde243c10b8f670aae50c2464c0690de201ac897832905fe22cc4648918a25f182c8979321123144be2c89129a3da2462794c06b00d23ca248cd18d12321bc42f986938d26083a891d3b10c8e3e3a797c4cf26c9344e7a28f2e8de3344c1078313231a019c2f984e50de1344e6899123101d210e28f8842a2471f7c8c6820f09ce463403680670de2106c2f785e9070a243c42f89149a274634033820f2692246494d8f2d0b96132c3784cb5996a2fdc2ee8bb8996b175c2e88bb6924f32d46f4892722a532d66898cb51bb5446630985f4a01f4014344900e89870ea429284c2904346c416986351041137e2f884de9ddb155c2ee8eeca22717448b44f8d8c823e32884c56103d2162a524ca49099e291271cc5290889093e02580788197032c127418d9c7206340c48ea09c73003c0c38e38a14b278470cc52f13b1032e065818f030e386281ed03d156d394e34e854a81c7038c72f80f11ca5038e07180e52161202e34f8364876f205c1d7431586ea102440540c1809a07a41db8079018a031c8d580c1062a4d54853496787ba259a72ad14b22ae0f648b24d4d917e048496540c1809a0edc03c80c52356184c02683b700f203148d581e90182429402683b700f203148d581e925fd004e6a680131ca943760b482e6a19b17bc1035073a2e612ba7a2cf45098212dc8934f45a25212e489c43b79e8a41cc0f490a703d20eda7a2c5ef1e8942de23e8b6aa153121c2428038a14f0134103855b2ab50ede1db94cf0c4d42960f48d11040d41ce0f4804d0742081a834c04d040d3d16026933a9df7128c8d24ef59a4a377c2c64eed8fc615ea2b5c1df050208fa0dfc56b048a18020ddc1bb037206cc0df8f4483773bb40d881bb1df53bb677a8eec9b1f02246c75067896e371a829c1c71279412e5788b1507722c0a81ec52f155d404632d92fca00f45d48bd90be9ffb134c51d40c1818201e27fdd1192a5e418a7fcc2972b713fa623386249fbf3f7c0d14fe5a376371a7efd34303053cae040827924c13a1e2908629088203d412045898c0e0a942c44d09896a12dc79542418882090421d49c3a52621762e893fe8f6f0c9419089df1326270c4d98fdf13e21edc4e793130c1619a43de47b7864a3f7c4f88e8713de21744eb89df099a0e34abb8613086234244f287b70ec53f7e1928e8713de277c42e89d708ee264c4d982bd0caa54243cd4e87864a264c19089c313be21744eb847713660af432a8e8713e219b47ef8fe50542096c7f485550b16187ca904fe98d7e1dd49624fe5864a3f7cae589cf1d0e27c42eb89df077219b442e89d708ee264c4d982bd0caa18943058f691c6e15547cc4fdf8d421a7c38f8265088a161c3144e87a4ae178413286289a130c944d983211386264cac3832d22252176192885d13de3f7c192899313660c844e18d090c4a182c3098e869a130c944c989b325261d3c3f1825b04d2395c8cf89f1070a217e2ab85d10af52176350869f0752217438f844490bb0c941d4885d10be1a8475b8647095e16340988d089fbf0c944f54fa389c20a32619cc3306a13e7e96492b494e708dc18e4985951226140b48a729d3b3c4493f8e9c9f33098c135858d086a18127b4c3830c493d9e33085d50cfd38d61968e349ecb1a8441894b3274d3d8e19582c305a61d243a9874b0eaa20643bb929684df02141374f5f8d42486a71ace3506a13d3e11b95869e8700d401181349e7f05a4a1d91fc9e733cfc3894d418cf60c4a378c06d083e) (q (ReplayFast.packedGroup 6 0x52b28bdd167048145ce303880486870d0c8818dfb068645ae2ed85d517e1440e2ed85df220507e60fc8602a2d311fc28c9580a2cf030ca194cf1864233c28a7c65b08fe193220cc39f083144e632d85c91f810d0e3098342a25f139c57550cd8ac6184c9d850bd8a0a1a7432650a18c261882803c37528153cfe2928f3d095a12ac1cc8e669e7b149424085c91cce0eac2584ef78a8a07242854e79a2c201726c4c511169535060008fca994714544c64c53820e0602596c52f274d2bde2898f3e95d7145c2a9492d8a26437244dc5151e79225628a851113c5207e10e94888fef0cf406d46af88ee048496643478a2a279a19cd0bf27b251fa17cca930a222a5a0d3c01b15ee0be40d38bb3139e2cdc5db8339068e453c5d643478666144c0b482e7174d0ce64e782c30ca22e7428a8a9f068e0ce4520860723d10ce619c8bad0a2e0c84351863b0c7218f454f82c30ca20ccc335895f0e921d4c8bc875524e20b84946820d02ce141c5d3852b08ee1e6c3578bb90c1615ca19cc2c30ca219ac0b48479251a1d8c3b387f70fa2155c19c8e8e834f006c0d38bb28e6b181c46b4339925a2ee20d3c2f900362cdc0148a9f0a460c8c57b8333219a059c9e681a685f3006c5d9896d00362a7c17c8b372ac6273c5ce834705d23c5c1c28bad0862026217cc01b153e2d9c57b91691ed5074ea5986c88037006c0e98aeb05f20ce4265873511362ccc5d7881f22b625943a48894903f44bc327881f0c0e447451d489b80362bac17c896d06711f6640785db25351cd600d89cd135238ec4c343399e5a203c4068761067242f4199956122b605a444d456f86524bba19cc9a91cf614ac77b89ca85f33504575866503a6006c796880f101a1d843aa82f9165a0ccc1618e7b22fa0b84946930d02ce0ce45d7856f0e6a15c62b88b968e6b077c22d852b0cca193c9e78ca30aae307423a8ff48adf3cb440787611cf24a3219ccf2d101e1d849868237251a05a40b382c3101a1d54332833305c239ec8be845b1d36070429591790c9e314c19c85170a0e11d449a8c1c8673193c19c8b95279e15bc2b585370fb21cd2629c74b1732257c54d4b2d8036074c57582f91e5a203c3a58b2d12be29d217ccf2d101e27344d4833322fa182c762876112ee4a3498693cf02ce08dc411833883a7006c6b381d318a636248038b33099619944e590a10a560be43558ba9106225943a5889582322252850c2c30cca428494687630ed21d6441b822b174142860b381691a062ea2803cf2d1666203c406876122b655844e58e7982d22ea26c4cd6712da3e2c2958ef698a7359c629916b12da314e7c5852b1dee2bc20e9cd4103a50bce6c48b98847f14ac9d741d38036359c17986651cf21a04407880d10321d843da87550ef63e2c8be845b16660b0c946930d1d36552c170807f037204040ef828103a608fc8c48c53069e061c0c5835b10962e5a11fc6650d02203c32789bd16ba4f3c2b7823f252a371a73ccd671cf1074e79688190ef63e2c8be845b101e2e644e68b651c6646241a7824d03a621ba179cd671f1614ac85c8af0805300a417990a1039e42e244dc809152d006e00d9007113544be71d8a969c8338ec54a489b9666006e839889b0a462bac00d94ed22cd006e59a801b06524bbc50c85db280e29d200dce790bb6006a575caf3225e2b2a44dcd6715d6226c720913916c645cc265812f12ca2a649bc9175975214bc5d05173830a314a89cd0731135390644d90731665226e44d8e41200f2ebc71d8a989c83226c6b38aeb22e6401c7209166a00f148c0c28c530996153429585db2755314e16191751cf6401c6298e9b101e206422d87610ef64c34a7f92c504f244e28b9c52316ca2a6c9b384cb0a9a45a62959378a2cf458473d489b9ace2cb4599889b1cf345847c541a9814e14a40d44aeb95e22b2c8398adb15e22bac57684cf1cf2458629590b8a2b70ccc8bc927123f614acab081671a05453e28c955ca27303b4928481f82d2144c40f5133aaa24f8a897ce3b14c5207e40f92712519006e26594f500364eaa0d5c52903550ce619c89c50a2a144c5ca4d6799f22b6c67c8333163915ce2b98d66a2530adc312511d86424042889c3270d45440e2ea8bb487970f2c01c50cda42e2cda85ecacb26ce29d2854cf47060942560e381a6a0e7149caae4ffb9d4a217a7f3c7e70e52444a00cc01920e5363e00c8d8e9faf00648544dd38032374a733c0191ccd363600c8d8c8b8700642e146a580321a9267ec01919f91e7e00c879e88ab006422a4075803201d27e0c01922053c5600c8f149a0f00646834f89803253da7a3c01929a13d1600c946c9e6300647c44f2f80324472794c01921793b2e00c91d881b7006406d4039803200e22e4c01922e515d62ab85792a121f9a2b9d19b0b9115c628a89ca8adf198c23b82c30ae615c42b785750ffd15ce33184771d9619f440787b5183a15cc9b24f01869e08dc1508e989db3155c15d93a325393ad67528d569b1713a42a94d41a6fe25b62659384925b108cabb49238aea40220d5c325014e528c0d5842328112466abb85f491a3158ca8943398a220ce245bc32328a1226e2678b2e911f30ec8e648718c9a0e0600c8380868f566c5ce420f8a3610c47c785092322121c0bd40cf88fe3e3a036c39910e101a610e94808033) (ReplayFast.packedGroup 6 0x22c2844e7989a64e1a5b4d3390aa12ce67c48e7893a32da440c877b101e1d843a589d0954311dc16d49d1954227447428b38a433036490c48a5914a35ea4a5c323248d04ae323812b12953bfe3238efe8a4f11fc28c92fe8267149c09981ac9deb529c77a4fe99fd2151297fc8ed07fd3dce20885529d7704847b98ebb0cf9074620a841102ca07446ef4d678b62359c1dc8a16a5fb1a8413a52f9955e134454c471d89a60252283c5170a0d15ae38e856aa5ef402c99386028ae7158c2b952f384a65184a15522b8bd2189a6e6c237084604922f2c5e51b994426111922b22114bc60b48f5c9d3b05a474e4caba91632aa976cbc117a60ee45ce437b8ca20dea791c5551e454b9622a860085330e0414c80388c5718ac8d94a438aaa4a5a4bdc97b0a2a144c5215233a46610ea971cf111a6e45c27e8c2371045343e20891cc92f725e4288897a9777343c5dd4d37846e059c41149299a6e3f441f88928a59f0e7ca9f52cd906e457a965c52b257b182c89152b98a76036a234c42b08d122ce4d392a30b6222cc57452b5a0164be42ff422781b2089a955d15d0c414aa626689d69ebf3d7c1e952a79bba1bba8f5d4d51a6544de06c91ea9cab15a414cc2991b9534b633586a91a5a20ca2d8c5b106664bcc590496792ce4fb489b914907c2450a4b3ce5512ce45141f1913ea26f0fb41ed91529b87370c89b83e5225549be9378bc70a26275a951d4b1065a0cc456651b38ca246ca94fc3cf264e402c06c81f8a52f536c2ff4f7f8b5a18026f7c1c11efd372e217860487ff506c28342dd9e4a437c16e905c87f337bc6e583ff07e60fe46e44f95a0164c9c7ca5165a72a3b441ef8ed69a4334846934def9b9637bc1fa83ed1bd137be6e783fb2291379601a83ae9b97372c6f283ef07e237ba6f2cde507ee4592899c6132aee44cc72b48d18c262342940d281252d4a568cd915d1f2948aeaa887712a41165694a8d8686bb48ac91f835c8b27164c2ca859721fd164e82c859320c94a768cd8d6ea533395ca9085f4a52f43e49eb8db0a52b41641f2905c9b9b466c2d58f9481a737340698dd8a2971804301808b0701372e8a5914507fa372a941c059075d08262c38208a4ff0fd41f490e69e833d041af45af8b5e1b8a493c0e703b100960128926a3b32f8c2978bec9b37476493f4d6f9b3635bc9dd8daea5034a046d783e11b554a061f493d4a4ff36d488783e521f949e63f487b2a4df145428889e49adf4e441ec8da89ad703649374d61871a50f47a54aa39ade35846b5498b943e144450d49899546262c2888988954714542898aa2a4ef22545e2851313a949ce2168f4699fb33f47e04e8590ae3a148fe526d89a65512934c6c103c63adc09481311e2949969498ad0893318c424c526383c60ea4ade81ff0031497646e924f814e467c851938529760ddc0b741aba56a025408c81aaa497365c6c3448f891e2f22921cbc90a222f9a91ccbe70a26279a91bc8dd092d46a695e8aa485e746a417952358d8256f479e957ea467553c20d50b7a8fa42da916c1fd0b191c6e2f7871a825704cc0958f14a20703bca0c437f87a20dfc25542db8caa0b6a65ad10319691a9607892b2898f19a4263402f805e1a923b5c0e70ed501a62b38068a113071c0bf4f8d8a46362a77dc5f11f1939de1bc8efa885b146c216455f8abe422217bc2f71ced384e2408e12845719a411545bd8cde16f22a0c5db0a8100460e380109c63018471848b188ce22c266cc5e319b1088614782208f3719443cd46a580421a923c6c51b0f19386e0768e1a813706dc04d48eda16623b290dc51b2b0147fe32a93a29ffb3ff452b50f1a1e243f41ec910e9ffb3ff452251f9a8de2bea85bd0b716d106ae1c281aa9e83058c0e88c8c9e332f2c28a89e8872f048442541d182ca04140b1417389c212b427083971ccd05060b9814103a138be949930f15a923367179573119a3d02694c665274129866948f19141526164c28a60a3db080c64851e9818a030c06383490f3d46c68d88afaa2d3138481d4347868e2f2268bd16912c900960128d171b8a0fbc6ea51d9a9ba36bc1f590f6a3a7442410051c58cbe1aa28ddc7490eaa47228d8c515133d46a626884d31779006e33d801aa34f19ec8d2c5df0035468e0ac835ea333198c3308ab2a31329142888a4ea1130e6c8e54f31813e1102651cca315493c861d491ca9cf33f5c2824c3986aa1a8a5cdc55d1415161632c86290a423b8413286a2843b08742e58621270a182c2658e78891329ec1968a8a86870c2c19e814505fd087610e84890685126e91a89d28913172c1d08e7485eb3c84029954f087d08762e58b9b23460d0c8c49199075a30e45cd85850736196400385cb043a050c17a8039235e42240e58488843b19ec1a18497043a46248cc8c39093613b40af4b9b868615c62e58ee0893719ec9bf8f2d101e1ed4911838509da172c08c81550ff215c424d85d5173530e6003834323320e6c1d68f47043a19ec8c484ed092e172c61c85851e62050c77a91a30cf613b40b24f31800e3d1c61c85cb2346058a61cc659000e172c2c58f310c8e19040a18c38a34745bc3145199868646362e58e74a313001c2e5917f873a0ea426191cb0ac2399a10ec6770cf60d0c9f383a909da495c2e5855b07365034060865900b6001c10e8039294e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x7246c743ff88fe0ffa0bad3b12a923e3c30a861702ea459c6834b2d885607e2524c60723692826a118b6c911f39541a44871a62655da42ccd97184e01e2099cd970889028605081328903533c91f8624879711547624399a91a153214bc65b08fe10b46fb8e67079509be2928481073210bc130844281130224137401b803607cc2b68297014e0c949b7887125c10a5e00091948037176c2b6867b005229240f9888f0626006c14b83410cbe080c8399385099619f4407885915be28248094a49911e23740f9488f8ada00a41a0867b0626080c5dd9012852f39542188e4d2aee365c2fa82969117013c1d748718a52028c79d479f81c23c7a2a1d29d07650d26218888e85334ef45524029805217642b682991bf6006a14cc0290bb215b400d83c922d50a5e94f8d9a805300a444081f283f7172443841bd837a37bc77941bd837206f4793402983e600a405385292ade0acc9778e811d3106be09694588283150c94495b2805714a421881750a1100a60f9802923ae00ac44587a323d246443cf81c92a9214f2015c1f30ada080c29483230d46321401581f323ae1e8c8f482970692071c191852900521a8c2b68ee3149247b2015c1f323ae00ac01480ad1a72028c3d191e90ada080c29483230d4618fc8c8818506be1e7c0d78141053207ec11b8b2d1ffa0f5c6498c71191e4c04aab4b2d83e614a42b691ed1dc62cb40b38683101e1d8456f831f14412cb67c7856d040640f4649479fa3ae1e8c22a95b30f3d00ae0f991d70f4647a4294802b052e0d240e3956e805707cc29483230d4615b4101802903e60c8c01591a31922292652494072351222e0e78ff9069100a60f990b90052029c97783451d8900a60f993852322475c85c85291dbe222c19191e900524ae477181c921aa4b9252fc0371f6127ce8fe8c7912b52746a038a1a930b10c468b48b38c0e46ca416c3211cc9121691392cb105905ce29284e11e7a05ca0f9c5db03e5098e97193b10ed2182c99241f383e6098c24288b3253625ce407874b29420b42459c65f0cfe203c3b08ab7177629ac4c68c3514f515de09090a4890b07cc1318431090a07142958bbb275512160f9867b04c615dc28d80c9090a25cc8e68385116627cc9d586472b690ce685f92cb1b41098e4e888430aee07cc32f81790cfe098c0f98b6b0cbe19fc406917902f219ec2b68339056a182ca0785b126410ce632f867f10321dec4069179101e1d843a581f3130a0ce49498b22930b30c4570426390321dec4069179101e1d8413189850672297c5968a6693a3197c2bb8b6b1bf627425b5c6131cae1894000825b230127460f9857702f219fc42c88190ef620348bc880f0f6a15b400d8b6b265a4a8c4e8847d23fe0d3c15086250c16503a8ffcb7115ba155c8ff4b6b8cfe20643bd880d22f2203c3b0874b03e62dac19c8c309e4717d43144c3195a23a144ce4b6b96d62b844af89ba90b320643bd880d22f2203c3da826310b24cb453183391505216640c877b101a45e4542833914c9098e40c877b101a45e45348339151105e642c8521086239948e6844100aa027c13482630c4a208c2e1817908a915de618865f1e4619fc40785770cfe2804407874b261e283a2bbc7df0c0e501c9e7857727dd30c632f8f230cfe203c3a58c31141e25f4500895f148912162b6851b086247342208055090a0eba618c607280e30c2791cdfb0a4207cc7918f318c26158cabb8625276210aca8244858ad2121499d4f239e6218843058f229e6315b433d85f483e7176c0f94c31994630c45354e658a3610c48f3863d0c76141473293b103923cc422a4a439d8a185c977951b21711fd69f787f48aef149423f84310f1a557c1c28033148615da3fac6510fe94cae3be92089e47458470a49f383964cec1228fd692e702941d18e2883e707cc3098ec512e507ce4b98321202207cc94d880f0e9627cc9878afb133e0484ae449f3a53620543f78a6b26562b024b9c1f32536203c32889730fea501494d880f0fbe4fbc651847f26763c8c3c649738c0e25cc74589f292e7181c50081f383e625cc3098ec492e707cc2b685210cf60acc41ec6290aa6139c2fa41f38a424a6c40787df0ada20f44b983c90ac6184c72b8edf2252006c1238021015211141c281f292e74a6c4078651107a1fd43ef867b0ada25cc2899347280a12829a3c521086247349a1ce871ee617d24b9c83d12e6501c9478990a68311fc99dd3b11f1e4cd630594c2907b14842b6860712e6216499a86131cae55dc1e48625225220f4aa8842b1d96154c85c81c90ae618e470b94fd004202a4222816f10d54cd630389f31d16280c93389f493e7197c4f98541140d25ce4b98e8b12e1087e309821ea65b0e3438e532b9d8a182c62c5327901e20643a587610ef63a12992c837217d3f062b18fc0a54f08dca5a429781aa0a5c9724efb9696242459e4dcb857a1aba62cc5d118b11cb639692a6890315a46e5406d890201b226fcefb09bd1c8e32887229f3315747cc45c181de170209fc36b027d1abe28a86ae9db3195476c40b9ab5e02e298fc4d31d754ae6445853925714c76a9b9320a637182c781462b8c5630ba989d19b11a14c2e752939ca60b35dc1ef9016942328449338a229ffb19eca1494071ff94c06a328828a1e307d43004025804a056c87852ff810e) (ReplayFast.packedGroup 6 0x2b45c892c5049a297414fc3250d59023e0568b91065a2b2432a89f11d0a20dc41091fd011e1d243a592710eee2fd4722895b258a062c34d824d053e2972410c1191a9e2f946188bf50a5e25645f746ad8352059c961429f853e02b47be456f8ca6208214fc29f0733148c848925c853f0a7c5e989f115922d6c58d95150e9249c44ad8169225e2fba14fc6ad015a147c2b7829f09ba0e62356c56f10ae27cc4b78bd315922d6c4f8860b0d5a1d248fe811917ca457426e89591a2a2fbc23a84830a2605a40c0895b1f023e1c3b384b5215d1ab68bc927112b6059c0b48bef0d5a340a58dc1210a2a122ca8a87510f762f9479d930893e7210c5e9896f90ae27c42b7860b159204842e38831290e1aa242bd23724b915be3128b5b015a2e4419682a1258a1ddc3a587610ade1edc4f8852313e62b222b7cb5b000202b45c882a1258a1ddc3a5856f17de1d840b48857159115be3fd8ac923fa04644ac8d4e867b146c7d0412b892e17bc09540ad97ea02b419e8a42815b2fd4ab180ac89331eec24c439b84f21702056cbe5067a2c6c56482bb015a27c45e98dfb1e761aba056cac917ea148c1918a5d12de2e545fb839b0e9e1cf42b78ccf23ae023404e8dff015a08dc84a92e487370cf49878b1a867b0e6c185832312de186419e836506760acc7a282b708aa2cb21cdc9f116b62b241cd832117722fbc8088bd31a9e11e478b8af7099614ac9d78bf497730e6c4b7882c87372d6c56482bd07362fdc4f88a5d0c0e4a4c3a49271177208dc6c98f970632059c0b4832917de5524321864b20f52ee65ad8bb917de169c41181cb0862059c39786490c82180c90b83291df92ee65ad89f10a26235a1cdc9f116b625bc56492930e9249c45dc823724aa3e5c722816702d22fbc8e695490736190c194907a97732b2494987490f96157409281cb08462fbc289816927ea13e25cac5230f8115be2918ac9172a029cab78b5b02ce15bc90b4b959bf60c8c8628bf71caa40445e985230d462ee4941838d04063222056cac9015a0a842918323035a428c0468a5d218a2fdc30382570e76476c9498b5a853b16b414e91aa93932e5454b8121139126964d28121160124760908dee8f1f247468944d7896a135a398c03f0e61135e1ed8e0b0f1e1f2426b449d893a0eba5d3c711248a04040b68ba589de14f24c0c98114092e8e1018c94973f073c7974b9388b609fc0db82a724752d7e79085cb211d2cbe33582e1295647ea576d221152b156c2f18673281a358c06c829d079a3f7210cc74b1f9d01ee54a807b16be08645d18d11174a2cbc94987490ea61d5440c8a3915da33d47b38ba694730ccc4a249218baa423a03dcb2f1a2201ec3de82191746182ca9082372175086659782bd14720cb46108d11174a01ec5978a39065a0af42ab8655124217447fd92930f7a4b0c85d88ef0e9a1d3c3a4860d03620aa43f786bf03be3cac1b682190b3d28e65978d1100f62d7c51c8541174d28e68ff8b2f057a344403d8ba50aae1954949874f0e921f8c35f922714723cf429f8b9f08f22e4a913cd111aae2e928ffcb2f1a222e941908a391f9b3ad49494e41843a501a688c6132aee395c8cd8e410bc24f8c68895509c8339042b1957723363f32720cba71746390459751e98ca2195454d4e858ef61d4c3b48e84a36b2d9c1968b36a36754345414c6f81fa31ba24dc49b13d541f6117822920f93fbe06589a513be273c4f883b9042e3fba7e0c0ef08e13c6e032808308a249822b9c7b120d902862f3913280d3006c2b187a30c2655dc72b842f00d202846c98f1b0bd215ca78dc65b1e363f02050c563037e0282034d577085e158c30987a31a4201a4050c325014244e22b9c6430ae536b610e801a9aa336b46d984f11aa118ae10e862aa347155c2e891b2a2d70e148e65165879209be2f0913283fb07f4292826f1cce498a8a3c633254e24d27fdcffb252544ee8cd92230875435630f8d3ea18b19648c050a98b56457283ac449105541b61ec958e9a8b494c3c484c108ae35146eb4fb5808201ccace80e71f6934262759420923b342448e4ffd87f60fa48624ff9854a4bca6f2c3fd07c636e23b8cd550ee218926e0c01f1bc908b68368dc1045a44ea7d8c6750d1d3e761e890f89eff4c1480a479b8ea61e6a73bc49f1cee106a7a6c21d2641389e19482ea85030f4c8ae93f883bf077c140886e82570e9409591ca831b06347a6818d1c4e3a42069c0d3228d07fe0ff83ad0f29034e06983e507e245022b0c56124593cf628d91e29e772ee42668bd2872f14541cb4f159ce23c52793c43129ad129630f84a48767553c91183b285eb17bc32c907507421c6c505855f1ce2191c3208f151c0e0bd2252c2af094a2cb41a18eca9e3f146c218955e9de715749d84d8d9aea488c8e5445d88ba3632771c5631b263dfa740c04d02a242a21cdc39b075a3d1a240cf89088107a60f484809ccb046468a4df788fa462a6f7d2e70afd372e22a86209a9f2f4c09089f09303291c09089809a4319dc72b8d931a9d25f6522851512f9341e7a58eed0f712e864e58ba115322ccc6e58b9698f305a44ad4c35a2ca34820fcc0db08aa3e740fc4c31a90e1aaa051c3a3014638a219ec323067a0d7a0d7c323035d1ffe23b866d0ffd0ffe28c83fe984f138c90046179f1e4ec40e5954922ce)) (q (ReplayFast.packedGroup 6 0x113413184871b0e03dc828827920920d1c3d587a924be1e742fd905b06e254a42df842709823d8427781831e1d1c6e131871a840b4194102905101ee121c6c3471ba4ea3842102c07d00ca4174131827f0b823eba08ac00d20b2418408a905b01e6361c82e9061091e081482b448fa0ea1ea43ce8e8c840b416c0418faf01ea4144032905d04c608141cd9048840b015407a80f329060984102858729ad045682e844d04c603742388faf01e6361c82e826301ba123c19c400da0c2003408a905b0e36392c247c0f5091d1c6e830800d022a416c2438d8701ee123e828827f04f241942fd9048890f4174226838184c6037437c82631c21045682e844d04c60d1c3d587a924ea1e7436b838120a203d407b81151c950e0682e827d04fe415483283811c96121c82b80271c5a0c546c34487981e37ac27784f1030a42247b0438181e6361c8bb906520ba009c7469056868f098c82e832b81ba11aa006d05d20c211340068e4b01e603d4828832b1b0e3ebc82e826301ba0ce602f87ab0f4e49d404d800300e50cae131945d20b900367d7807d20ba4184226832b0efa026c0068339084a416a19cc05f1b0e01dc8cd432b84c6417406e920884c7417406383d704c6417c1f683e120ae4d5482c42a99d5e0a9e0c5905a84c741740638263054e418c1f782a8854f098c1eb90a904c6031c83282a70553394482b42a7a0ba113c06e83f11b0e03cc7258faf256e070a131c59504c6416214cc1511e1d098e0798e4b047341747d781c30dbe1ec422580dd08dd070e3cc81571d5d062e0c281891ec2041c42d41779bba3d8208ace111b0d03263d38d0c8147112c075846b0f56497c93a8ef0813b3144351408f8c1642fa015c11500560b5c0e1818b030a023c504834706560b0c04e930d1e2208e414c8a5d0e9a0a9c9bc933321c6116c928409d822a282401581c30ec21ddc10d408f8056023c21883331636182c89186030a5608dc8fd92bf2619023e015811503862c9410d9371067100ae01581c315a6023c19694af14d5023e015811515c500ae243808f00564df2047c18b0386092404e821d16aa00ac0518bf30ba23484047409d838609240c5809d0147125c530871a813b00ac04e811501462d545c588771586485c69b90ba8147070c94d9407101a206453d826322f21dec19691c5271e4b1204ecb5117e62afc84f848f101100ae154818b1076143c06481c30492045472a843102ee55dc2fa80a31c9a170c7a38381013a364c9d884550c2e00ac0a2864323ea0c2249dc77b200121de08a94e8907717bc24b42a98b96195c2f385ed038604541548b2514f62d4c5a885571aae20ec2c442a9822a070c0c5869910ee2a2c5c392930f221d3c1c2873d055121de0e182a511de40045608abf0f834f1c6ab4487822a28240e18299212e0d1a154d1e71c5202340cd8fd11bfd098e08a8a8a82eb0c2c64241158a1e04540c5919123ae05d208ac1c3049204541018263147e062a131c8b7031504560c58263116e0452131c29904c6490c2b8908f068d070e15481c3022a062c243949f04c6490a0e1c1c3090e143c064882c8aeb10c4a5d448783160aa452b81c30a1e2804ae187c114a90aa624381c30cae062c19182a8890f070c28791e284c71a6449d41c38386098c2ba81c304c621dc0c580a70d32121c50484311c5255dc1c28213171124eeae08298890f070c13188770d32121cae08a7a890f070c131818b090e06a6192929b065a203c40c87610ef606a449d834e90ef062ca4f848717e62d4443b8abe92770a840b38a731d3121de0c5949f218e430c43b4487890e15d65c5818b064a2b0c3568b54890f062c28784871412029c2188440890f08740c58487293e006c9214487843a062ca4f801b16260ce45a888310ec24b8a131c1c314ae46245108a31065a121c2958263141e4af47a642639f1e191c13144878386295c32f9189144228c419686ab10621d8424392e3141d121e10e93aa82ef05dc24395488387195c0c5850f03863f8415443479b122cf2154c18b23de46220e1c1c303160c945009189146242ec69b92c28387062c1928a208317143c2ba91b112760d1c0f981c3172a4d34564897d064226f465195c71e120aec85d937921a64ccc3a692c3050a116c154818b24a12b262ba921123622b244de8b5b06712b262ba893b068e07cc0e1850f269a2b242ba893b068e07cc0e18b950c1647c48d8930f0e9e1f8c6ab80a11e312e562ba921123622c6cae34b5b906e1dec2ba821b23612c6e3358333163524ee2ba91b10cd64844ae3833312762c6e35488310ec24c3469b928c927748443058ef28aeb2c6c1a3850f0aea4d340e195c31945072e8e6855d0396091449d83ad1fad2c6e2878fa10aeb328c2ba85cb043a4df40e1457596b63c64ae382bd0d3215d41a395cb12ba2c6c0e1483b8fce1d4c16a877b28564b1c0da883a972308748474b5ba19a484258dd37f20112b261918ca294bb282414c93d323f127ce339868a93e313349cd496f97822d241748ab492b310ac22048578bda28fa18fd5150e921f2c9388e8f1b9a0c7a410c08f16b5093619580ada14604648fe87490e9649c43bb8f011c89023e56480ad17220cb441082a1252642ec3a787490e9608dc3f191790eee023c1268935147e18a4a218bf6904302b44778b90849b) (q (ReplayFast.packedGroup 6 0x596033905f20ba0f8408b807b096a12e48308f0f039a149c29e411780ce417c82e8117073e415c0e19059083608e40b241c3881e361cace86d30f6241d482d954f0b564194227882a82cb019c1cf9057022e0f5c82f905d0916070c82c840f1b0e56740b286d083870e7c82b83d700ce417c82e848b265105963e484d4822f019c20c8067073e045c292875d0c86152421d4117aa9e4f6a033c4e120ba129c82b81130916055c6c380412b3a1b343c08067072641641b5919b20b5044e1f881571b0d043e03c8d868193526400d93ea801b003436640bf8896024607280be802316941e8400d8f02019a001c0111c9603cc6c380f520a200348308faf20ba098c048904900060984a41409180be02041cd4003800603140484011801a41847d781b720ba113413180dd08d61eb438a81d701923abc7d78011018606140c482088193417400690611f5e113413180dd0086063c05fd45f012502460fb824680230034001864b1fea00440c28003018624f2008c0111f5d02363ea87ad08e101d6a2f8dea8023003483081b701ba075c006906120ba098c980400d8006098c06e8faf00ea003482b808d1b0e3ed4368871503ae4ce40488e4b1f5e02fc7b081871d5e000c084800d20ae023413c82631b0e3ed4365877d002241742778c0f20b60df46118e73207502fe006905704c602346c38fb50d961df4008800320ba030c089817d1bba045a048c00d20ae098c0468d871f6a1b2c3be80111f5e000c82e80c3031205947b0905b022605f42778c0e811b00440068faf0006030c0798e4b011a06240c78f611d5e044c0be804b026a055c81d408d801a415c82e80f31c9600440018faf00ea37ac36a86ff011a0bdc82993391e1e1a4c7b0408d81ee00441318077019100468c3800d80063ebc03a826320ba03740068d8701ee03cc02790511c9601f4008905f1b0a104c82c8065089602fc08781571d5e010c04680910daa0cac3ed905504fe0d14832410f9f5e00346c3804f01e6392c008905f017e104c07b800304c6037406180c501920bdc8298f0f1ec249ec0e140c9a0a23ebc82a8363136902fe0c28189031e3d8475784a71da900460068d8701e6392c0018faf018600440c28189127a3d82008c00d1b0e000c7d7807520ba555c38c87b1017e00441ba8c1b20b102fe82e8faf000601d4aab87110dae00346c380f31c9603740494075836a06cc82a82f71e1d00460798e4b0006191432580bf1936010c7f58eaf0212381a006cfaf20ba031c061806f01923c3c0d9801120be01d482c8375079a101c00686d10da61c543d88e47021e416c0b284351c9505960c782a8821f4174224834680eb12e43b540119f5e032478781b300de017c001905d01ba361482c844b070203d402a905102ca49d4795904903ee0044041807f20b63d8408980748023000c0378faf1b0a41641c080f520a2017c0648f0f0366417422580dd00aa059493a8f2b209207dc32580c3021e415405790651162044c968801082cb01bc0019483001a07b4882410f80de3ebc6c29059070203d4828905d0896032478781b300be0d3470d870f124d0326037805f1f5e000c131905d01ba030c17b810f028e415416580c91d5e059401f8d8500e64164365844b070203d403a905120b6020c70d40c98006030c087814705960bdc82a8faf20ba053497a905f20b6020c22480c9030a377c68b9338819306d482e955701921c4c828871b01ea392a08bc4ef022d023600186450c96031464d82490496023208bcc0f20b502368f09048801b361c1318e11040a392a001d05d090e416422582a71c96023482f81171b0e3ebc07a9051001a098c06384ff1d56000c064905526722bac0f840c980be386c06444ffa0ba121c82c844b011a417c08b8d870da61ec46864487890e415c08b82a71c9603d40638375079a101c69a4487811a045c6c382a71c96417407a9051001a098c1c282791f6a1b4c3d886a520ea419482d837d2336368c2d58420854f3ebc08b8d87007a00341318eab0d9a1b4c36b87b104c6417406e80c30f32024c2358eaf08920a9a154c18b1d5d045e006826320ba037406180f31c963ebc08b9057055206140c781891d5e3d840c585b7062b416c27784492656303a154c0f31c96417408b905704c603746f587450dbd045e08b831520b1045e82e844b1f5e03cc725808d20be00341318c1b0f561ea492f879d0dae1e64757811700120f0c11cc4b9045f0524787411781e6392c08b8fae841316dc7b04117822e08ba046c2a90412392c046823920b10aa61048e4b011a0aa482c43819c960aa66c3905d08960e02117c0dd01861e640498e2b05510826046826301ba03cc07a8d8720a209e482b8055090e520c039822f007e418c7578411094e027c1044487a0ba023482c844b04c6037437c432b86520d3470d836311ed09e60798d8720b2098c06e804100e61b4c3d8905d0896098c19541158ae61b4a046c00d018e326c08a808d1c9603cc102c0f51a6902360068d8504c6417406e820520a203dc6c3848725664194046954f017b4cfc82d408d811a003464d80bd04f210fa243c71b0f5509e627f919f238508160068c9b018e04541508205081a34d2102c52d0dc616e43134115881616bc296400da0c2003482c81151c963ebc03e806520ba098c2e0820520ba) (ReplayFast.packedGroup 6 0x1ca02cc0590006102403c403d86ea004482f800301f604140838f0f1ec2018403f81b9007a392c82e80a303ee04ec37e87b1017a25ac6c340bda0ba004482f80eb07f602ba051c43520b611241eb8409080e361c83180eb015e1e9c3ed82770226367a01ec1071ec20dd40518409080e361c831905d007a06247d740a3820a3c3c0838f61037203ec008905f03ee04ec92c8713010d004600280a3002202f42908df28023001429080a3002213642538c6c8023001429080a3002210ec028c4e7233500460b2804500a2028c1ba84051bbe488c00883b682cb001400180450a42500c09ecc9b0e3d028e0018005008a055c6c39059017a41742ca844b01d6023482b80a308d616443d59275048e38447258feb280614842c3826b269a17d205ec4e7000901160228e4b000a067c64d9180816331d46c340af886a02f2022c005030a011482b80b11b0e3ebc82e80af0a46154c7b58d850b2900f601e83fd00cd02c67d7905d000a011482b80b102ae417c0c28551021241641f0844b045e06cc3fe84b902021c3a084c4090775011602280b181c23eba022c04520be055c0c28d871a164172022c1091e1e01140e18f6107ea38443688715010f1e847d7404582123c3c0c2808720b20f6c02280670385021e7d7808702123c3c0828045030a326c04986db0e2a075c0db81b520c2415423190cb05ee0bf4096943f0162140467e4109808a061466181850e2a1ff47d74075a3522b0a033ce1101be1db201cc1051845001603a90570072417c82e806707ae3ebc00284090292416478784b9089606cc08087a7183504063c492530786005c09d4005a0ba3ebc077800520c201d482b803900ce0f5c6c380bb1c96384405781630da607343d8818b017902ee077843520b6112423587ab0f5249d43ce8eab0013002421240af81de0422002d05d00ce02bc0c280051e1e05246c38faf07ae4c04a934005815e061482e803920be019c1eb81c1096e04046c380bb24a604ec7d780050bf90406057818520ba01d482b806707ae102482c81651f5d02be0578fae81770f5c075844d241102be82e803900ea415c03380af1e1e0f5c0b1840920b2351467240afa0ba019c1eb81491b0e20a404dc1b701de1eac3d6833924ea1c5470889271c960a8c05d40758072417c82e806707ae026c830844d1f5e01d478781491b0e0236ace86d30f6220aa03ac1b701de113425b808d0a6e13bc03a8f612416419a03ac10700ea05f423581c70f5638c482a9259066a04f203ac185032a01d4725408d81de023204dcfaf070a00e4033809b1e1e07340a4841b08c6151204dd05d01de019c1eb809b015e3d8408381c91bba0c540be40afa0ba03bc03383d7015e1eac23940af813602bc82e803920be1e8472580ef1be2497ca95905908c607c482a834d017741449568fea815f417403380ef07ae09ca04dc1b320ba0614aab87110dae37ac7258195174e3d8201cd05d00ce0f5c2658157029a3ebc6c38f0f015e4164202840b20ae418cace86cb0efa02ec830809b00723d8205dd59d0da61ec4226882a8137118c42681c9034a416a01cd59d0d9a1b2c9298007008241640d9805f01de000c64d8c9900fe04046e392490ce202ec04d87db20c2113c224906520b63ca40b5837d20aa0b640b886b503ba00e402b8fea82e30db41b790768177567436987b101763f02057cfaf029a3c3c0d981571b0e017c82e80ef00ce0f5c225876b098241840b8841120c6001c1048f6100fe091c36c9261015e414412581ef1c9502be00180af04fa419479490548497055c6c3805f1f5e053478781b320ba03bc033876b098241840b8841104123d8403f844b07ae091c93082770225091e83183b11b0e497c93a8e1100e6392c0048d351a7e200c2c98293017108268318d8700ce0f5c42681c920b6082493a8e111c9634d469f81952559082600380030f563c6c13b80db08ce0816959906482e305347878faf20ba055c6c3876b0982418422583b101de019c64c9057083a0104ace83691942172c36586cd24ea494c1028f6102e2213421d42058ed612fc26281b300be03bc03f810124921ad416285591002393c3ab904f05c106667f28e1c82cb03bc6a2870f0ff9044e05c8d3e821300f41de40679f5e019c0ab8d870212415c82e811320ae4174ace86d30f62039cac79059233602f2087c2bb23762312033d05f00ce4dfc08490570006043c82e824f0a7a13bc6c3959d0d961df4607905b08be53542a2410fa0c219ec82f810920ae000c26b91ad20b20f441e9868f0046035c33a80791a6504260018059021241640b2905f0332418425a810e83330594033905f26fe042482c905d07c201ec11c8fb123d505960338faf029a3c3c0ab8d8701ce13b4084905920ba1654225876b098241840b2928306ee258c82d84ef265638aa0b2c4ed022f17b4018410f80f60fa4087410980b2019c64d91bd022e377c911855b294e19cc9bf92ba8023042c08483751936004208bc06700b246f4294949f1fd60dd40018c9b193e25ac69a80f901b20a4c0cc406780ce059408b816283ef12dc18b9060822f045c001824e83db000c1f683fb20ae361c02c807882cb019c82f905d02ca0fec0e1c1491b0d0596033811702ca41640f6812f2336070a0f6c3bb207647020e1d05b20c207145d490712a61)))) (q (q (ReplayFast.packedGroup 6 0x147578491008e49843c183928073017c1fa80e7246200e2039c00d20be0014757905d00e61cc46c3407380ce392c006905f20ba03bc83080051d5e010c03990590116415c04895248117003482f905d000641840338e4b010a3ca4832804301de01cc82c800920b60dc40469063082a022a046c08d219d022e033808a811b497c0464073800602147949065039e002482d846301b609dc14890510d4a1ebc09f87d720ae18441ba84091f75010e82f83d707da0f8482b83bb20b10036830800d008601cc03385950117365c7254073a0c241740069059000a3abc0458d87007e039c03986d30f62002482d845108d9022e0458043000625aa045c00920b6003482c845106e2024c04587a920ba03bc99f408b8f3a002482d8ba5084d010e04580430116024e004809881170f5c004905b001a41641b8845100ca020c0028eaf0006104c208905d1b0e418c077803f00e6001c12386cb0e061e2492983c50b263ca482a81b51c3637848248d8f039207347b08f0f01fe061c9a281d50ebe04e2021d057001a416482e80ef0086105c6c38059822a5672021d0570012416c82e80ef20b2418c0218f61039241b43d587a924be1e741218c0f0b2613bc9444043a0ba03bc0028eaf20da061c0d880ef25d61eb2006c00920b6361482b905d01de00341eb840d1b0e360cace40179dee14f2006c463079a00146c28009087e384c00684ed0876146c8e08d0880133ebc0049061036e4174004808b030a41747d7800920c2113400b905901de010c049919b08d6103404d8d868013005c82c8faf20ba03bc02180051d5e466c00483d7081a3d846c38e3d09de0162045cfaf01de02ec0eb40098392002200bcfaf017e3d840d8807f016202f482e801720ae022c00180df04ee036c0e7905505160a0c2fd906481bf0f642258065267902fe05e80b103920a52058d05d002e415c1ec844b1f5e03bc83080bb036e075c23581850f56026c92f80b11b0d02f682e801720ae0f642258faf01de0014757845f0852418405d81b703ae11ac0c281870f4e3d846a290711e1d02ee00b905700861c4c93a959d1b0e02ec2b290588177005c82b871324ea56746c3925f20c202c60228e1c8127005c82b83d707b2466c82c408787b2112c6eb84c10dfa1e4c8424017800a3abc21a80171c95010e7f580871c96010c21b813c8087021c725843520ae000c04980a9030a010c7d7409380a63faa021c0051d5e417c0218f6101fe06c42fc905c8087010c83085030392024c0c2817e8127417482f80871c9610d482b80051d5e124402380931e1e440c7d7409380864184281818281231e0c046c7ab1835010e82e905f011a3ebc0db80ef03ae1c643d88043105102360438e4b20ba417c22680051d5e061421a905707da023423587ab24b253c43978f0e811b41740778fae810f00147578017802e3eba033c0051d5e005e0c7801680b3118c0028eaf23360f5c2a380110392073c38787191ec23ebc82a87b1030e420482e90490bf60812021c3e1021a416200bd05d01ca0014757804300b2417c033905707da12446f587870db2005c13d4067a0ba03940028eaf00860234043810d000602c40028eaf0086019a043c05920be41740028eaf008641641f080be80b3016482e80e5000a3abc021808720b210348cd808da0b6112495b8092810f41740028eaf0086112c043905707b20242043c0590006104c4b54059800a3abc0218d8700ce41746c38d0b20ae03942ca83fd021a0dd48318e03256e4532028c0ed265d011625a84c10532417a020c62922de162a006c003001a31d4006837520ba00147578d87007e03ac02083cd088e011483183fd0df5011682e800d06ea01048cd905b2446361c07591a10f521b5c0228e4b00aa4f0a022c0051d5e1e647d74041a0ba361c07580051d5e00fc00183d7080e101403990630da21b4c00387150f6201042388447089e3f5406d861b20c901062a88011800a3abc0e681c91e1e3ebc7b081870ff900369c2905720ba00346c3848f00a2416a006c40d23360262004c46305290016002804500220024787810520ba42640a48d8700b20102004d05d0176361c043800d20b2002482b8c9b011a113c0b590648177021c0028011001200d4019800d20b2154405d840f1b46429c7f540bb801a416400280110aa2118c7b84087826e011400280871b0e012cab18134810f004403781628083308c725403980823aaa006c00920ae004482f8045000a0f6c01c848b0a3e12ac085800d1e1e12e4ab387c70f12494c6a295291b8e41840bb905a801b00e400480110916415c82f83db1f5e05246c3804101ce00340394039808a021c72580bb00723c3a05dc045000a1484008905f0012415c1ed84b900f6417421d81991ec2041c6ee86f4810f001400493e4807b3ce43d04009a0ba002482c801120be112c1f080870f561e9c93a803d20b610d47258e111b0e05247878faf097206cc080408780124164008905f18363eba01ec01120be0f8492f92752a5208e46c38e111f5e02ec72540098022417c1ba80091b0e10240a48f0f03ee41740f6807a801341740048e4b007a0166008905f07f6384436987b10da21c5406f804508d61134224906120b637740438f608013004482f843520ba416c22480591b0e03ac1fd80bd0f561ea493a879d0012) (q (ReplayFast.packedGroup 6 0x4f9c66c840506ea058654a8816827f4c3c53d413d95a619bc10b94a10e022d54439875705c22b4c1948bbb027a0c44175413d94f6288475a930e82770e3477641358aba238208ac5e313e5044e0cb9548821b3a1434d410b824215ba07cd23d0b15036e98886248153269453840938126157476f86590a421a8c06d8269017203d407c858d075a02a206dc0930aba3b7c32c85212b7e042c08682b91c2e041406d8225094a0882086c6590a421a8c2ae858504b6187c30040dba17214844ac95bf0aba3b7c08580db039a073c8cf83a90126282c6348659022e0bfc51f91650cf23bd40ae410b8a42110421893392171024e312810b0126148422084310706157431485ed1076182c50590b9270a218c29685cb2a7614ac32c86a32b7e4ce42a38f290392132c19383631c1205648848cfb1fdd024e32c85210d4615740858eb714163e6431485ed1076163421a824121724e1430293390c4a5364019872d09de037443192551b2e0e14305852d0b9614ac26583270696024c03d948302a630e40dd88a50b46076438887190f3a1ec408683c1077e109c2389038812714b429584cb0126043467d896f07722292049c093021b33ec410409399f6024a085c6290bda20ec85c86590a421a8c2c391cd233e09ac0299339015104264e78b37153e4a145d6409381262292083c169063d0416a4b88628203289c1968a3481ff179c3b840fb89d24e12072c5151d75037e6e18de5224a0fac6de40bf8cda0f0449f40bd8ae239e205dc423242502c610b8002815f14c484240a3a62e4b1204dc3c92265025e33a91f28127277c1dc89ce81230ee49038c6f0991021609089e680b711e40d5404ba33a17cc03c801f009632340b04049954a002e024805b16da002c5228657232a274c59e90bb258608dc0b3816910462f0a02dc04900b6002c522830d2731019eac28ff680b72bec04290470016291403383210092016c1888003210e3554136408d860e4a4a045c55f152902160058a450092019c2f3951e80cf012403380738ce6179ca52913280cf2db45e58afb154a0aec98789310e91016e57d90471a86010c024c05b00922f2202dcbcd00222bec0058a450cca24dca4f805b13a619fc407880d0ec245e40e58b3d178605a4946405b8b9639d41d0939280932f34008801a808b0cb47a64011967a2f3410e8011253500e62f0951e8023203c7f68aa4801700445b6802b00162f243038039179a18ac0144039801600445b68249154a00e457d93830bce2cf45e592931d4a4f7201cc00b179200e45cb85dd154a181c16b930f0e9e1f8c0509093179500e6552800b1792181c0088b6d005617cc9c18fc715f5002e01c801116da0924005801116da00e467a8afb0bda411cac280438622000a005ccf50ce6495c0058aec80732f3401c821d2536203c3a594e48073092401c93e724ae016c96c8e5680732f3457d8bcb1ece203c3a5823c80232cf415288ef15490036152833126e5002e8ef85f124ae4f9c2ad83a7080a474c2e24009880e488a002cd4b1ea208a47aa40039f5e019c72580110006017c925400380064174077800920b6114c0db80830e0a019c725803920ae0044001905d01de002482d8453036e010c7878045000a401c832827f050a4144824833f030a1cca002d05d20b200142ca83e100150016004905b06e249d492f905d01de001475786f1001a20bc6c34045a0ba03bc004905b0f564682021c0051d5e03f401c905700064174077800920b6114c0db846f0f561eb492c8715027253c46eb81d905ae417c82c834b065e394489b9054807300440338e4b20ba002482d848f24950046001905d01de002482d8453000a3abc1eb801120b200e482b804706d6123c2358d870f5610343c1952320bd00e6008905900ce392c001905d036e002482d80830812361c02f80a280230f5c0338e4b00064174077800920b60dc402190570072417c25a86f124be0042021c00920b60dc4001905d01de114c247846b1b0e1eac006925f0de100e61eb80671c96417407784130822091c008c7ab015d003602280028017054482f40038012416c001844920b9000e0069061008600e4832807320aa06d4830800920b6020c0028eaf0006002c6c3803f01ce3aac04586d105061c540088d8e801700e4832807320aa003483080050006023400580490506363c0e681608017003482f9061000a3abc030800b00ca3c3c82c810920ae12440494049a0c200e4832846700e641540da800920b6020c0028eaf00061ba435e80671c9602140248091030a061c0548f610492072406d829325824142048c1b50012416c04187db0e1e555c82e40398072019c725408b80be022a01cc00d20c200e4021c04320b900e60399055051606d4004905b0106001475780391b0e017c01f80e7011748c475540398072415c039905505164184084905900ca4174004905b010603bc75187b1015d00e60399055051606d4006905f0012416c04180051d5e124401c8d87011601840058f0f012e392c04880938012416c1b580051d5e011c1c9877f0f0a1df43798427024e13bc0c2818720e23d82045c00920b6020c006905f00e641540da828b0072361c0028eaf0116024472580e12b3e4b5a048c3d71b2d022e006905f00e64154045808d81de4172045c00920b6020c0da828b06d6) (ReplayFast.packedGroup 6 0x2b0c50080310bda17cc55f8a990aae355c3ee87e9017a010c2ff860b02ee2aba021c069158600c42f68abf1402181c2f98a990b9619042b4816b017a01a456180310bda2afc0ca8ac11402355c3f387410e52181c10185f31532172c54582a504a608c411a823725ee010c30140bd80d22b0c01885ed157e06545608a011aae1f9c39482030be6172c80581631516033c05e82a50bee29ac118830f01a1058e0ca8069158600c42f9900b0bda080c54c8ac10622058c80b40cf80d22b0c01885ed157e06545608a011aae1f9c3a087290c0e080c2f98a990b962a2c1528253046208d411b86010087187c7fe900e8063065456080691586280433380311dc213f40218a8b25b20a94a90860b09124dca021c0311dc201a4561855d11ea06549c184a914d62b0410b8042806305fc0ca8ac102fa2a6455f85cf00d22b0c018802b155e4aac1dc9159019e40f20bfc195158205f454c8abf0b9e155c4598a0082fb01a45618195158228040cb817d005605fc55f81998c0e468a0cbcb9b032a2b045358217157e080c2e88066832b01a4561818b8bce42820b5d21502d505fe44f82f482ef19b42eb8f6e817b28041528a011fce355a034c069158219845008177017a2afc2e68607042630bc1c2802b03064fba05ec069017a463456086610aba3ea454c867f101a1efc8e68ab7155e4be4a6241778cf605dc0bf8abf107608ec24b417f80d202be057802882ef280433d817f00d22b0444f8177043a31ac015812b251e2afa0bbca8b0cf605dc0bfc607147e2afa0bbca6b030a19ec5608661113222740bb817f00362afa0bfc135092d05de198864f031501a63278a01113222740bb8abf0c0e05fc53581f3005219940c28a8b066201a40c5c02b0d92465c90f8b930edd05fe0bb821d14022afc303867b2536203c39c8e5702fe08dca298a8a82ef4f9c05ec3850cbe19ec1d083a9153200ac0249429017a3d6c7dc40bd88622abc9e880bc815f19ec56081770aae025c330821d0c9e227c44c889d2536203c40a880d0f6a1fbc8bc928f0c0e2804190882d20222adc0248479265a0e2c1c88801058e0b2435a8ec50f16182c70a940f015e166a0c1c47f121238a43c681952a9105fe561821d2536203c55f817f2aee31ac015843100d21fd20bfc21d113e181c500821f064220b454c9011156e4a6c02486c5265905de561821d113e19840bb86070cfe28044078321105a1ed480880751f7105de1098ac282d72abc0158d610091058e1dc8aae812f02440bb816316aa025c5a8816b087a01220b5c17702c62d5404b8b5127ce0e14245802b0315025e04b8ad314f6176c745416382ee05fc04b816302d62d420bbc17f012e2d4cac28b43012e2b4c10b8a7b02ee02442759415164a2eec1a09379266612dc835417f812e29ec04885f30bd205dc5a9413d8242012204bc091027a025c5aa413d94f6087409e8b51280e06040c18a20827b04f40bf802b00924f9c1c2818baa3a2d0a09ec21d14f6062c5109407027a2d420c5c21d16a6198433f8183901e29ec0bf802b0092060c10c89ac83071ed43a590a31ba204641c28eb082ff29ec048817d16aa05fc40d8181843a4a6a0bfc09102321384146809082fb19d4759413d973602460be8b55027a53d4599809116a6174c330867d101a1efc40a87ef0e4e203c3da802b0092237c4718b4310960ee44f891c71a460e1c1c780fd038205fc07e88df11c631bc37b86b514f60afc804417f8772085c2d082330462167c13f845b00e215649204091827a05f45aa94f5009202449f38497070a26b43488a7a82fb02442f6817d16a625740b1417d9666175c2c880910bda04f40248b3326fa2d0c95584cd0772455c87e815b1bb6561483e830f14f62b4ca48930e827f3b1c3448ee6827b29ec09e8b551666177c0be817f16a6198433e880f0e96024409f8d7f03c504fe09f809111ca07f209fca7b027a2d54599817d027e05fc5a98a211ce2060415082a5164a04f45aa8b330bbe05f409f817f16a6198433e880d0f7e38244a5817b16860ffca628b4a8303177c330867d101e1d2c16886350c660b5440687bf102a1fbc39382d711c608c411a821500e22d0c1dc92070b36132422d81c1104d05fea75809082c31494931413f827a2d5459985df02fa2b4c332867d101e1d2c09f413d812217b41ce895d02c204f20bec09102fa2d544ae817d16aa02440b2813c82fb05fc5994091966605f45aa809102ff13445a1409196a205f45aa8b330bb21a0c40780910b8e29ea08dc30b273102465998b5102fa2d542ec801b14f605fc4d681210092149408c8b430cc619f440687bf101e1f343a5811b023e0b5c46f88e303020e141c490c91df6144c74f8923057e1ae48dc818301222d4a0c1cb43017655da0c0cb3316a229ec0be8b55003617640bf89ad0242012408c8b430cc619f44078adf1442384c472818316a6158c0c59139003e0eac0528297030238820c5c613037d060e2ec86630cfa203c3ef85570af505fea0081192146501c510417d96a205ac9a98b3316a229ec5a9817d240605aa0bec5cf0aae195c024802b071a29241e38a21024246544d6417796aa17547458ad2827b05dc5a88b53027a29ea0bbcb5315a617b426f8b331b1a2d0c1dc8171ab0a31220b5ca7b00362d54039813d16a505962f18163a35a))) (q (ReplayFast.packedGroup 6 0x51ac2748115111a2244430807d0126228c8d688a70aae173c2c4411589d252a403e8081279641cc75e852b051a09e446a88d311b213341428673022a1a2c47485cb071a3802146c07f010221b443a886910ca19c4a65428591a6236403f807d114e3d7c1dc8e6f03363e4a107c20f01f609ea141c52123c509ee45588f104f33e446c842779b2222aa107c20f00fe020c4b0894d0096250423e80cf09c600ac27c87d30ed2364404b420f92c23cf432b88bb0a3610c412080c322f6083a139c3b51cfd093e6d6824e84c70e140c1425381b22cb2127d40702c5092e19d87f6841308240b142478862486a121d2df04e908f69ef8206847742b486d834d1f7d08e662286a2844f11f476c404b8622012a0fed30b261d07ae3fc922307f104f649c8ec4827709d402681ea809704f48ce85ed0276012c11c920104962c4a09dc68f0c86090c025823d233a17cc11c813b0b962324900939903fa355c5078227147507f63f287e70f761d4c4628af103fa2c0c7a58048844f0aec10b823b00064f24113927e848748048ce82430be617b4127808f1192091a127c2390aae0e1409d919d0b960f1a123d2232501090e36e85b5245e0d8a113c3d107a600dc113423d8a1e12ac0154239809623249008b15009604f409d868f0cba19042e388c510621d2493880970666391411b8866827b033c025d2010aa247ac6c59201009504ee09d88c9047a04f45548243233a172c2f985ed153a2b141c68239132214548e387b90fc64e749cc8a02827b08f409d88c9047203ec09e89e8848704ec08c88c90486091c5df4243919204ec55981210472277211ec68f0232090a09dc68f0232190c9b4813b0479092e4649201042e000c6af8d5506c5012e28b82fb16d2012a09dc0fb019e048409d823913b108ee10b80031a86407211cd201047504ee0678121027611dc8ce92010bda08e411dc32325423d041b280f7009508e676c89e682770464464919d240217cc2f6823b14ce29bc5318a6d048e299411c8477099a0e3428a849302761ee211dc1190d1e190c9b4823a848f1a3c121c64326d108ee11d823da70a012211dd19d0bda17cc347865d119248040908655116e268c4cd822f133211dc2ab813b0fe60af44ca4239a40222dc4c1422f94da04844d042218bea184c94c421f9e520d82109d3e1011d08268fe8096840b520c344891283fb08141c281fc840b356c57885250cb6138c25884ab0c86192c8d6868f0b66055460341fd89c646b458a8ffb012d07de34d837b0ea656b20f7d293012d00b6019802d1e7e37020f6c5571165044e26d85210cae1a8c813847f022626120efc557261e17447de41d58f8250aa0e6c12103970b541e384990ea1072621880171f1d071e70b8d9a801b19ac0064051836a01420e1c379093906ee3038ff0834b19040d241b98f464b920d8c567103d0586360816083571b048bf401d8c3a0072012c02512cd069631d8efe832f4bfc59c4195865a451a050c08f01262bc2047cb351536023c0508195116e2d920cac0a1065a52bc0568a3c82ef1d2c71740a1811e05dc0508af282ef4f2c5d740a181422d944e68e85106e023c6d0852b175e13a42a691ad0a2e2ed474e8baa8143023c94987490eaa0af405092010996309c4e68b990d5e01ea050c08f15e628e40508bb4811f2edc5c881a680d3354c0348195162a05dc01c8b89012e058c7f687771062023c051419582ee00e40b18195012e4aac0468097032e412c2eb83412255065e5788bb1011b02344a2419580722eea0bbc03902c6172c2f685e1062605dc2b08223000605fc7458b150cc225cc33f41778bde17842f683850b02161c6a3800302ee05fe58b8217104105de75b8049293e025caa982e9024250947b194b68073547c01c92ef02c617842f68821162e19bc10b82bb06520b843ab874b02ee527c4f541778642257c808804882e3161c21c8dfc807300e4a8f85cb02ee05c4330816325de0ca442b899f2aa649aca17417d89a601220bbd51f02c605c42f785cb0cc20c84808804902d604846d38af082e3547c2e581631d162c520b5c02b263e01220b1c0cf015f2b0c0188043015e058c0148039157d058e0678ac30062010c10e830b05d60ca498e40af819e2b0c01880430566058c31485ef015e2afa0b1ca991582033c561803100860c8480880492852058c55f8fa10a362adc23c8aaf077240f43e2416382c62b02067c04300620c840678a9902d62b04a8f85ed157e14fc0b1416b907e010a067c03100860acc7a4408b82d2025a02dc7b50f9a016a021c0431582022c0c58ac3043a010c560818b1586158c30993b1156e395c11b8031012e2a2c24481a92536263440781690ec20c72045c0431582459455f801b00e62b0a034c5e70116495a021c0430baa2b0c2e585d70ba22a6469d8abe80872a2c01882491132199c0218ac32536203c40688190ec245e43aa877b00d229ac85f8da10c1a025ca5c92c522e225540db80ed03bd01a60218ac3253620643bd8a8b09123d349ec834e8087033c2f68abf00d2010c54c920302c701241c6802b1a0e2aba067d37d00d102f632b919480d329ac021806900862a642f68abf155e34643f886c71472025a034ca99155e0ee45358591255605c2021c5f30b222a2c2308a6b2b0a085c198834120dd00c60ca8ac100d2) (q (ReplayFast.packedGroup 6 0x604407874b03374a4c5a340ff81262f72058c2bb00921abc4f44071809201c45b9809316de0dc4542407181262dbc1b78b710ba24f2c2748add042e02c40388b5d0be618a4a3a88dd275e32acac2806702aa4ab44db8d31119901c60498b6f06de0df49e58b7115ba085c542866f0ba209242ab88fb033621cc03887250eae1fac11891e5288e09fc19b860d054d02c61b793cb16e22b7427480b101fe46721bec09316de28ac542837b16e60dbc5b88d570fce1d4c98793cb15b90dee5b78a2b0c0e0dbc9478b7086df0dbc5428b730092024c5b783719c762c7a1b7c04906db13a48d64051836a09f4028871505b10d968b78c690b1d0a361468c0686b706047cd880e86a70cfc59f434794320d4c5138347012d0d4e1c6856d04060c3c9a9937d202a2874512800928710d1e10e8a1d068b2864269838d091615b4331867d101e39543da834913164d9219dc33b14310cfe4e88a7686772cdc0478e4114e9095e34c8353069e095c0da879e8673196477a4335a6f24ccc25e8ed880fb01f47d9432f80fa4272195c07d239d0c7e03e923a862f01f470d431580fa413a183c07d06b50bfe03e870485fb01f498142fb80fa1aea17bc07d1e250bd603e86b485cf01f435842e380fa1baa16cc07d0dcd0b1603e92d6855301f439042a780fa1d1a14cd0eb0b0e406a14bc9f9211e286214ac0930be90a4e1d585c88523058c7358096851b05646b7428582423e7c16941f1a26e07c2100cd57145903e62f6868d2a3e19047a980f904024b642d3427b89c6012a13bc607100d04ee6cb813a84ab257c090902484a30b5434c885c841f4c3c932419d90323d9a0cdc2170bae21cc61641938bf610fa0b0c6e520090456121906882272fc410b8b12817b445c2cb90fa816f0adc1b140b59b0241041f290368167557c32386048157181c6ab88211cae184c11b8f588137495487882228107174484940818c160ad203fcb3720022d9a03ec0ab00fa203c7b388a70792066a03ec09b01661d8439c807d0102364403f88691bfe04542ae81931d6d01fe05987611b2202ac24587cd0e961f7c03f808305aa0b4498781190c6618d431788af0226087408a857b23060e1434c818309f2236a059c76104a202cc05b8431013652ec05e409b8ec2026c03f80811f6e2222059c761016a1ce404d807d010240aa04dc161015602cc94d85cb01361754453419b8156197c0c080ab0cfe3d9c2e59133114d05860598181015502ce059880f02c2066c3b0820f0b7604543b0873900fa02040ce420f8ec20454107825191aa3644449420f815600a410e820f117618f431d933b0155083e05580290ec201fc04080bd1112210428a93cf063a0c2c7138860817b1d84384807f00fa364405e419b901e1d8405b820f022b228c6c888e8816f1f343b0807f010602dc0cd8d910229083e80887610e7201f40408321033b37fc05a419b8f9a1d8446a8d91016d05860b0828c832721a43e6874b0e7201fc041807d0102095416886990c6a13e49e8843111b50586049880f0ec236440b14039812600e208ace8f11b502de03f8083016d044e0b088d4817b064c42240b791263a3c44b40b590d2364443040b3911a020403f8f97119502ae05580b5022a083c44680b3116a044c436827b00fa0204987874f0e7a37fc48885ed035502d610780ab111a02cc45a94410e1502ce13d820f01564f2c48540ab822602f44308113017a21fc05e811304f602ac05b80b3016a024c44193cb09d221948d682bb114e4c3c2e882170cde155c3a787490fc61c9c3f7875510be08cc2cf82e507be1b8425f8ed8817b0a9405e827700fe01f404082510e7e1c340ce819303362304ab188b8817b02f40cec19d0ada0a120cec07d033a229ca3988a2833b062c13d40bd82260674101827b0cea09dc08980bd010601f4901830f26a647cc80c8e3f201610d49438f7f123e4d8c047419d92ba09ea0cdc2bb00fa020415282e2822b02f4107807f00fa2124446819311f9044e08a811303362534289820f121601fc04b832d05ce250208ac113041e01fc04081151206225c46d8f911f6d04560cd820f00fe020c0ce811512021d9c3e884fa833b144c13d820f00fe020414887d30fa21da441a8fb711b214bc17393cb1b420672148c27b00fe020c74784fb09ee14ac9fe893283370a443e8819a8523044c05e885300fe020c27d884e83371d9c0cd411384f602f4107807f00fa0a44424890b119622346c887670e1a064c08988fc85230a440bc8096852301fc0408fb70ec6476c107929302f2010a146c093012d0a1645182798126058a13bc0bd00fe02044228f971081066e05e820f00fe02044228fb7109104561078278817b02f403f8081041e246c08a873724e23edc4784115817a066c4438115041e246c03e80931d1225a20cdc0bd11e209dc3b387d1033615d44a8419b817a01fc04184fb129104564b080bd841e045414280bd061e01fc041807d1cba066c7bc4285817a01fc041807d0682242c14688af06620a12146c0bd12160d0403f808300fa0cb4142cf83033639820cec8b5065a22ba05ec19d0bf602f49838284833b0674a9080bd050b01fc03e80811216025c43f89571f6e1d9439e8dfe833b182c03f80811216025c75f86670316229a0cdc6570336067213cc8cb1b22223208ad559041e) (ReplayFast.packedGroup 6 0x1d244e48d250eaa28e4577830d06ba000c75c82291a3d071603f8f3d0331047e03f8199011e0a0c03f804b0996478c32b80cf012e465429282bd13960a14005408f80f6047c58e88f900fe01a404785570cce066432b91951a92297c54192930e9e1d243f1875505b6217c51c8475070a2b6c78f867516c2374c23c81e716b901ee03d81990b22071458e807f00d2023c2c8819900f607b40e285570cce4a4c3a787490fc61d5416d885f147211d41c28adb040a09849c2420585f2146c6fc81c883db2a0c0e2c07f00d2012c8f183210566383c09d9255040901ee03d81c503da01ec03f8069011e066414b833504ca4f2c03f86570ff62664565817919f24374577426580fe481457841c580fe01a404785d10332132c13081c5069601fc132830f0d1233e41a0902e84cb0d2c80f91f520260cb459941c580f601fc32b852b0a5e2ea42189195038a2e82130c4e900fd07b603f834b03da298c9e5804283db01fc03491e904c2023a08fc07f00d2352452f811f03d909861758a74823f01fc034808f23d20d2c3338199052e1644350832504ca09ac12f807b07a20cec13089a9119e0c1c297847d057e1d2cadd811e857f20c4ad0411f8aae1f7c3e682190b8e200442f84f3023e0afc1b5832a84c30cb41304307860e2cc2130c5570cce485c9498ffb0f7a059c3a483850c1645e416d826122961aac23a8057097612bc1ca89c4867729d48d9898721ba2a5c183c431016507b603f8069011e155c33381990cae465403f81ed120a272a0f6c07f0cae241480891e7175201241a584790086048416a874905b6025a0ccc07f00d20a5c047819913f20a5c04781ed0332199c18393d90f7a286217cc07f0cea0be2183c8ef14310be618788ad0a7a45d480f41038cce3b6410b82bb0662438c99993d3066a30cc307860d02060c1a0f6c2f9011e07b44fc8297033107b619d807f04f601fc034807f00960a5c04782030ba207b451b8459068a1a247538121116e25da1a2c07f0622408219dc29714520be40cc808e85f301a403f4297852e0be4531807f27962a6217cc2f9052e29d217cc07f00d21a5c047807b05d7155c19982c30cce085c2e88a39165e1d5c3ad8c1d0fde12ec2cf42978d3201fc14b806903be023a14bc07f052e2b2c9e58b32852f01fc034808f057a1a6447f808281433a1441b407f8142023c03f801b014201fc17582f9052e0d1419d837112ed0cee050807f05d60be414b8181068a20641b889f9067628a21b8cb6b06e20a54310437180fe0604406917906df182c8b08e0486cb558c038434580fe060440c89cb02c62d8c742809686773a1419d429780fe0284175821d06164e6414b42f980fe028417582f914760cf6294812d864a029c8c9800126de090c0d6812d1af90be6175808f20e606044069179043a42e4927807b0a5628dc33186ab068a0ca4196861914510bae0c0880f043a023c3278249049e181c56f8c6b05d641cc44782f885d7261c719953515262a5c26e89848143024c03f80a1054f060440781a78e9607fa050c07f034e15b4050809302c609d6049937f26cd069e2b680a10aba3c842e585e11d162a749338a7482171454085407f834e0a9c5d98275236a2d9c54f807f14822cdc5b580ad10420ad44e7860b1d0a4b3213ac07f0236290203fcb37054e2a7c03f8bad011e181c46b85110a262e745d99073139d069e15381a680ff2a7c13a8a41067a023c30382eb166e4a4c3a5877711ae0d940158ca900fd0d9613a8a41067a2cdc949874b0eee069c175807f064624bc8c8853b0a723b2c923433d892e0bae15389cf04ea2904047860726c62e7423f85190afa1cec59b92930e9e1f8c05542a781262eca13ac179176508b60908b13255e2fc20b2c16302d6279a0b0ceeb1329045e4bd8989280e49da07cc1611c7d0396101902081bf19943308aff1a52268c57a84d301c902f607e830680b700ac5f3805b009102e6987898e8163196419391e680d3354c08b80df009608b467a85ed2196505c034941506221a343208f531ce2472c2af88b71bbe09d415780b901f205941e895850996024c001886b214a02f415389910162268a116c0df0bda505c034941506221a343208f531ce2472c45b8ddf04ea0d940ae40df8bda4df413a80690bda05946a992ab06ca56147e5913101260bac06f822d1e4e45d2175c093177509d62f6862884c319b4550406981262574034425982b63a020ffc1ef02c504260ff81090b0e09d412c82610326189213ac1090b06196430081250c3e1a8c21b827083ff04242c386a104d611120cdd2b1087d05c610b8a7082131e5408485ef0bda05c47d08f690c3e096c94c41718d4210cca7d8274821319643ca84391f321a8a01cc2b30c4a547c01c90d1013e17ec4618dfc807300e470f8109049641e2084c2b30c4a182c01c951f0bde215c67a819b06421964063846503fe1a8c03c817106160bac6b783291e9a042219bcd971bf9066e190833c81ff0cdc07f836f10420604407874b03362aca1b7c0ff27962f72126c56b1a5503fe58382a716f62acc07f8bdd003620845a3824d13ba3a1441b84e9047e368207fca4b15660a9c5bd80ff054a2f749e593d3160d03fe55980ff17c2292c41086072b810a9e5ee80fb054d0cde07f8be08467231c11942a79566208407f8be10052))))) (q (q (q (ReplayFast.packedGroup 6 0x365c220407d80ea195c03d865b00fa33041f380ca80fb01d432b807b0cb601f465f83f3019713b4663407d8026196432d959480eb004c000869d0c52562c20b8075198216ac296854e80eb000431480132b16105c03d8cb1198a03c434e86590cb6019422583d9197e013c1d7854f18e60ddc23784410f4e1b3c18b8cbc804f0fb403d40138d3a18f403a80130002189423380272662005a03ac431002614f4706802680bf00043124059800218a2013c0cb00b201ec01383e907f63372013c05900f60004314862518260f841f68c11004e303202cc0590196304403d805f181a0f64609405f8cb2196c02c935718050166065807b00b2017c1f88d7280bf037403d405980b2337c32d865709da196c32c807b00be336c1bb93c500f9017e0098c7719ba000465980e90cb2196c02f84230892468461d87a90f4e0d9c3ce8317084e333427781cf01b5016632c865b00f60f9402c80751876323c32c8a5e80eb196432d8377278a323a02cc65b00f60f941558ce6802701d400980010c5204dc0bf8cb702963184631840b0822317c02c8c5c829705fc0008629026e0f5c0a5841102a632fc6648cc518e64134ace414b800205fc65b813707ae004c6738cc719da11340a58c4d08e24bec417417f80ea004c5fe8825182904de00980010c4a18a434e86570cb642a409b8c1f182904de03d869d0cae196c60f8c2881bb334c66a83e5181901d600980010c4a18a432c80752522080c6a4829d01ba05fc09b81990cae2ad432d8bc1000234944ef812117f6310c1148c4083330004312863b0c7218fc34f86570c7a3daca4c86b3217a11542fd948e826f196409b8ab110122d1209bc1370c1645f431c863f06520c2400d417f800205fa06ec0010c52189432c807514be04ec14e80dd02ff305c0f68cba81bb130406e413b88ca49f206ec001196630441148c9c80eb0004312807501ba082c64984c1191501d600086250c5201d42d680dc80eb000431486570cb217d403080130c4a037492a820b192210446018c8f1926320c6408c8b191232dc0e0844d1e56497c70e401380021894314869d0cae196c265854b02764dfc1eb85e900ea32146498c8301ba070425b8d4724aa0bb41058267191e11340788013191501d6265813b0cb61a742a58657000218a49bf85e900ea1964a3885cb0c4a297c6ca841b19c20e1407f89c7122904ee000817f027632dc0788c0882ff1a74265854b0002189431486590cae196c6308ce902fe312c4e384b526fe33742f4846507aa297c647417f8296331209dc69d0996152c0008629033a305c09d8bfd02fe1eb438a819903a207145fd41d18cae196c4e38491096a30349bf840718210716000814b101506760ce80010c520fec03d81c502fe1eac3d692750e2a5674708882f03a2081461e814b18a908160db892683a3196432d8cbf190a30ac0e880a704050716000862907f601ec2f4869d0996152c0e28cc9000232ec1858d4703db08a465241c58cae196c35b419d8002195c1a5819d19763194664831305de31f41a68cd0833b0d2c34e84cb0a96000431485cb008605fc3d587ad24ea1c540cc83fb00f617a41fd865b009200ac32c86572b3a20bc16a81cb0ea62fcc0ce8bf08333196c024804317fa302c0a58c0117f606dc090955682ff11342374175845e2bf209dc65b1ca6012207ac4cf138d037606e8c03045231fa06ec001190501f6adb8c8e800301f400080dd0cb2080c601807d01ea032e8cd869d019637ca07ac65901ea00041018c8a81eb01f403d865907ca00041018c8e81bb03dc13240cb9ab210ea03ec07d0d3a4c8a03ec07d01960c2c00081ec80fb03d403e80dd0bd2089203ec6590002080c642813b01ea032c0e2869d0cb24cc40ba840b0002080c30f83d706b2054c69e8c8f180631fc6388c87192e03ac03e41758cb2000410186570cb605d40cc947118fe00a40bf41c5800207b432c80f50002080c20b840f029e0554156413b8bd203d206ec2af019703d4065828f07ae1964000861f0406081415c92d301ba03dc6388c851806323c6128c9705e20bb402f8e1118ae321c93a81b30629032e000813b1a821964101820505724b4c70686390c7e1a7c32b865b1bc60c04a7083090286052c7ef817b1922032c24d413b8c76531a07ac3d7050a03d407b841f056e098416b80010cb2080c0f68c0318e205640a9813a81eb03d414286590c7618e414b81c50002080c1418c8b056234e42e28657104256146b6429781ea0a1432b8d41038a0004a138743262a4edc6538820838b00040e240f581ea0afc10e82971a82372a15fce0d0cb6197c32c801b218e1a04407874b02c64c3c58940f5850a0f5c07b80f51c1a107c20e84cb070a0afc32f801b0d02203c3da865b00561964024936517b50afe32d802b043a06046718c19186e33ac4078e1100921ed436593650f120dca158c69f061607b4158824b06bd0a5e1858cca850b0a0c34e90a12a9e3f5421d428381ae031c6e542658d3a2162130c001040b195c18981ed8cb2080c64241c58cb22e8a03ec289036a01f20ccc65923d904ee62b8813187d01fe0ab8d9710d501ee03f80fb00f5047e26d9384811f23bc9c787bc80f701ec0c5807e80f72ec403f8199011e01a419082b323c604ec03d8d490b22195c08f81c5152e2cc494991950a4a) (q (ReplayFast.packedGroup 6 0x4847ff40f580ea02dc9e584e9235a050405b93cb01d2077c4e18ad080eb03a404380b700ea2a245c293cb09d22b8404991ad1702077c5c140e9816e03a407d8087016e294c30380f481e32ae44f18b0d178a2fac0908217021d03a6043807501e22e1459180e900ea02dc0438b8527962b842748695235a2e0c1758b7481e3021c05b8135157a2d3c15e814b01e22fb45ec8dfb104219b42ab869500f60ad42e783b90c1638dcab1939e82972dac05b413580d202dc27493cb0d2a04d453c8a69157246b455d82eb155904d605b84e9279604d48d68141961e08fc9bc4135816e4f2c0a0813513c6040c4ce414195a2040c5a64135816e13a4742832d0cce20dc11f86aa82370e3403d4087826a021c08d81410302052c9938181101e086459d414b81e2046c32f89e30a8226aa0a0c181101e1ed408d813500ea26ec038839716e9021e05b8093010d046e05b811b00ea2a2405b81f3030220348bc852114f204de91493a6826b558c05b411b81262ae207ac09317d903c604980b681d301a45c040b782c602dc0348be7016e03a433a920326fa47cc01585cb00f601241c681cd13c103a6107874b0eee1d243aa917901d22c2c15d83311b4242fc49591c906a20d3c22d81c1051203b400981030c2103a603a8b7e81970b6c90190b6816f01d45bf8be902c6278405b80e900f6197c065868109a22f52065c16301962782074c9e102c604d4043818101974c9c04b40b78092226c5ea409d821206aa043c075000e07cc5864075813a01d405b8087030203a4407874b03dd0276074809d016e021c03a809301960604407874b1c824a4c5a640e9813a01d405b80870302203c3ef81630126128485086770bd221c2065ca511c76287a05bc0b702c602dc13d945700f6012c26580ca81bb01a45a640cb93c2012404b80691dde2f9a05bd3cb00e9021e043809d823601d2043c95300ea2d3c04e8bed0126021c4108abd0aba4a4c3a787490e4e45e45cd8e5500f63e542eb80b705420adc118820d06860504765845508d102de2ae80932a7602dc194824b180a182c89440b79c12157418580b71dbe07e204ec0871042294c7e68abc810f294c55e8b4f010e4a4c3a787e30e7a024c5f680ab14a5021e5a78abd27e2041439a8bec80fb182c7a74075810e01f403a809d01962fb45f4807513ca2f1c0908b11057649bc06d8a4314a6181c169891d0e9e0e343f1807b21260f2441040db9bf6033e2ee807a81970274043807d03e6278c5e28895024240c4265938517cd0276043809d03e6558c5f3409d810e01f403a8bed223a01d45888a53261e1d3c3f1873d0155021e043807501262fa2043c07d173601d42ae808707522d7c8c68e8b15a1021e03d809302fa3cb440787b5010e172c745899d2a8a2be2043c09300f605f473a8275070a267445f8af880fb01d455e81f304f22ae203bce750866535a03ac04b09d209ec015945700f6033c4f08b0b009209545ea405f80d22c3202ec33305861d8c3b488110eb220dc796822b17ad01662cc8e5a800f0b5c0f98007170e0b5c00381f3137e2de45468f3506c9004e3b987d705c60bf403182de800f0cc400982a1000e4c6499040138662199436180078b96188430585cb0662199494593728003017c009807500ee053c0ad81550002016420784151b3a001c0658c6319ce335c67680fd010d001e03a801302b605540a7800100ee01642078d9d0d3a153400386571c462f7a02cc0590002004c03a869f02aa056c0a7869d013a33bc6338dbb19e5000600980750d3e01f432c8203009a35f40aa80010486053c0799291018201dc31c863f1e520c2402e407d80ee004c000807d082e18a203ec0770026016403e840f192901f603e811900ea004c0a782ac80b3172c02c40cb8026056c06d407d80ea004c0aa8c3e80ef01dcad2801280ef004c6cb801300ea05540ad807b000e1a7434f86570cb606b461f8c71184a32440c792a9138d001e03e860b0a56001c70a405d802601dc03a814f02b6000434f86571d9e4ba410f400780ba01f403a801300021a7c32b8007043a01dc79495a680bb032c03e852b0c1601ec02e84d1138d032e03a80130d3a196c065807b02b60554626855302f9032e03a80e9019601f400980010d3e195c0a7807701ba001c10e8f2906c23b3a06ed33500f9032e009841700b101f603a801300fa032c0ad80dc81b7055462640cb8196004c34e869f023206b46cb80750026056c1eb80cb0232061403e800101b603d465c8c7b19da339c07881b7089a06840eb40cb80ea004c0ad807501d2032c03e865b0c16000406d80dd01ea32e463d8ced19ce03c4226804902c6048442a805122f903d632d849100910376074865b0cb2195c62681632b9251c206dc65b01ba012406d80f5188d03a60aa801281b7004c00080da81bb004c0008cd701b7105431440cb80fa196c03a80130d3a196403d817d01b633b40658cd70092058c0278dc1075e377c01b8c4d032e15da06dc15b0025032e32d817d0cb2339c1f78049071a059203ec07500261a740ad854c80eb000403a807d0c52004c20a8cbf082e331c2078cc1198a0004658869d0d3e196c639880b0092124411c814918b60b3425c82a316ed01f603e8ccb019642a466040cb998a01ec06583d9197d032e009869d0cb2196c02783af06ee) (ReplayFast.packedGroup 6 0x14ac0b0850702ce052a0b0c0b713de2b1c7428837057a46dc23a847f0c6e2f44a8a874924e2451a0a5c1610b5239945e840b797e602dc0a58b8e82d7022c5c741658646034a0a5cac716b20d2c5ff94af14b60e644f7814b106e2f8c33491610d55058609085a882973a14563414989464a0a0a0d0ef21d213c47ba413b980e106c03d412985ea1e2a065c129150e032c5bc41358a1e51d4036802a82630604018412981262dda065cb211c764a4c5be874f0fc6032c4dc852903163f8410080fe81972c84949874924e238ec5be8129002a05a44ad85b1031603fc2ab8667019504a659092930e9e1f8c71d8b7d031603fc8b5885e800300040fd412580024ed2088c001022104760008e7c821f000437140f580020b3a074c0011c2d037e0009180819300048d7409580021932036cd5b288a01b427092cf250e0f2404a406d80da32bc4218525073e54440b985610192511496780e901ea006c06f40f580020d0429e8ae90e3e40b2074c001237d037e0038b1281a7000435140b18002444a036c001073e149427094131f4604a425581310c86191c32587a303f64b3c21d806d0bf6091494393f7245648ca036d2cf1f4604c4270806d0a4a0e7c255812922d2504c8a580b1250e39dc09d842081633e8c1cf8525087610ac21192cf09c212ac32387a30c86192c23a811922d2504c91a809f1cae48cc0aa814906060a6c125948d0dea3acc06980b10411034e9f893ef2b8648e2058c0150e921d4c3e5881909e60604a4c4095873e14949194077875201ec8e8919b051901762f292948083146c00a4031817219ec2ae8031007204248e5826f06260d0402e92b521ca359c87e4031817201042f0867b01a6125c03d809302fa172c06f867d101e1d2c018930f02d6267a020c0b904de000405c8e750aba19ec069849700f6024c0be92b5012a18a40208077038d025632f8e75070a024c0588681002a203c3da80950091034e05c80f50bc203a42ae8eb724423e542c3865f0b9619ec24b807b0a4a47340998679021e3a5c0f384cb08ea19f440787cd01a64b6c88a40d3812614f400a81250846034c61a8929214a061c0c884f8821f000473892212b7e374c24f8c0681eb06ac05c40e9813a02e600d807d80fa03a405c804304264d9a05cc0e900fa001c83980b881d301ec0748a6c817301f403d80b9000e2684536926d15f902e605c8071121a2b9454684d305763cb4799880f101a0474091874b0f6a1d545fc942f1f1645f474d81e10a56070430580f5012a14bc1c3832e81eb448c00a40b9830a02e44508a6d154e0cc426993591df23e2c8be8819036e116c3bd947f01da09fc18f40b9800202e426584d302fa2cfc29181771eca1a8a05ccf2d02ee203a05bc0011175022e000890e80fb01f4045865f017202dc03d80f50d0220348ad82bb021e00a45a2410fa70201ea07ac02901d32c1456a82bd270102e603e808b08fe021c265824712c9022e01482f30052021c05b867b0116199405c80e90ea620648d2867c81d3489473d8160817314ac05b808b0cca01f40148087234e19f4407874b1e66448c98d8160811700a404380b713422bf40ba954280fb021c05b807b011601f40be800a80fb021c014808b00fa02dc17980b926ce05d205cc521002a00a485c852b267209042118d1b1e662bf2045d5630115029e0b485a8811700a4043865f16264fac1099239002a1a04407874b0f9a029c479808b0171029e73d8b44801700a458989e71a5e002a03ec07b01ba029c07480290bbe4a6c40687bf04262f6c2dd8015298a01f2074c0290bbe0592053c0a7035e33c203ecb1317e201f404b40dd80020c848c040b780f600a453685df14fa499c03e8ac4810f00048c7405f8662003486b8ff880bb01ec2eb807b0bbe208200ac015010e017402f8f8d16fd02b66b7807a80bb02b400a805d14d24f2c02e8162815b000405b805d13fe005402e805f286a14ac75e903c80bb017402f818500ea438c9e99379266603b40db845b04fe018418f405d8002005402e805f015a4f2c9be92030b9600ac13b9195149d02b602f8ad1065a02b4a578a0c80bb0054034805c80eb0aec198874c80bb0174528805f064a1ab45a6405d802a0a9447780dc802b01d402f801501d228fc5868b4d00ba499c5f5405d80ea03a4043801500be28fc5868b4d05862e041988e57046e017418c40e980ea006c00ac075030220643bd880d22f220543f7880f0ec2087416b865f010e017c0c280e901ea28bc43c8a1f1c6a4b1402293a7036e09fc076845b021e0b144379245002a07940b694fe81eb01d40c0805f147e03d44069179010e093c7208a79151245849d340f5901e1d2c5a69293157103a6000805f01d21fec04b40e981ea03a2087c32d296a0c7431982c9058e05b4383924d0fae0aa416c861100ca167a07ac05f00ea060440780f18e96430c8fe40e980ea0874043805f03522a2205bd19500bd01f694d880f0ec23c0c03e930c810f00048c7805e80eb000402f852923aa2d3c5c2832d00be01d452980ad157901d655e8b4f212e2e1202fc0b70126021c07a8bed2796017c27491ad17d619bc10b8ab9057619544f1807501d203c4198810f0a3e30cc0c881d281eb02dc04380f501f62af207ac0f5026a4e1405b4135810e279407480b7099613742738bc700f6))) (q (ReplayFast.packedGroup 6 0x6140008a23164e2d5c4738353258e50ac1528231042a06d411a80e7168a133c18f8533017d002e0038181101e1d2c83981fe800f001c2ae8a0b000e006c0848007012601ec2ef800703564a6c40787b502fa00ac73a83850aba016c02440078036001c06e800700620044002801f0cf651c40054031802200c2014c0ed00a100460038011223a006a008c181101e1d2c0028007003e006c0218181101e1ed43a5867b005203740084029800a0e5ca8a8b44800f001c0448181101e1ed400f8005005201f44d78397168901f60c08029101e1d2c00f951500f90226003821d000a00040488b8d16f202245c34091830208740028001003e01f49938b57168a025c044c51f000219ec036807b0bea44ec26883b9107101f60c0880f0e96007c0028042800f0014003801f15ca268403e932715a901f600080051ece2c62017cd9722de045200fc00504f2006c00f898f000a2ac4017801502f2058a017c181101e1f3400285130a5e23cc0b48a7c803f006c13c800514da03a4003401b8002001400f801d158a006c536926714f9006e0c0880f0e960074002867b003601b46fd816a8037001400e801f1562060440687bf102a1fbc0008ac50cc2080c00d867b00f617d426883b9298a00bc00a85550c9219046ba84850b3e455c194820d29c100be03d84d1298a005421891cd268200bc94b405b8e3a124c00a84750c2d006e00f8001000a08742ea801b1589007e00080050cf6007400f805b043a175465a89ed179e37ec116405b803a016c05c82030cf600042fa9021061601ec00f800505e641140ad82810169016e6fd801f003a001433d947125363a2ca00880f02ea1d2c0b5405793b604845de401f803a080c0368131101e1d2c33d80010bea32d4002929305aa0464709806d00f64a7c5ab903707722d1200ec01b0302203c3a5801e800300040828005079201f2000c2a700020b2c00e4029800a01c4553802913a900765b58e570c2653f431240018792007433b810f11a22dac4a785630cee025423a8181101e1f3408280050cf6007402b848300da453c292810f002a47dc91c805b00020a4c04480a528c6110a044c105000a4faa02dc245044206c202bc181101e00148638057219a016a02bc181101e1d2c002804902c2058a022c3a51f52015c78a403180da00c2021d293135d00a69938b3e804b011400292931519007e04981fe80372e6c018401992120052002c0430032006c10e8181101e4ddc1c2874b252605cc002801f04d6467c048401f8036010c0c0880f0e964a4c0b980df012100660b9856d0cf6007c0128019044218a200cc67b000a05cc00f80250ada09140bf80890a4a10bc7b48e67014a10d400c4025800a006c2929323004a395cabb856304ba091421780292271009600d817300f6010c0c0880f043a15b433d85f52276045c012401f830605cc00d8181101a45e4002856d0cf6061c19e801f16d60dbc15a401f82e601ec33d801b0302203c3da80050322146c2188137117a55dc088801f0166096c069418782e601ec00d821d000a15b433d818702fa065c2769044832f05cc03d801b0302203c3da856d0cf617d4abb8431032300549968010830f2dac791418382e600142b6867b06420acc6fe80d3086e05fe48c862882e7006c6fd82a6822f0e149bb4045830220643bd92c527b20112021c11702e6010a088c51b24e63f5caa48f8f0c2e072439791f50c820364088830882e700142b6867b0a422dac06f817304d220f20b9c67b0ada001400d852116d646640c0919f02e60ad47b9862082e7182c8b0909b101904de12285a6822f0014074c0dd02c500a62929184800b04dc014856d000a181c12780871caa4e14ab1811708620d246878e86800b04dc2b680290406060440787cd0e961f7c10e867b02fe27d400286470aaa475c2b185790af625c434c838501d227ec8e6801508f205a427c8c4f03fd03a6036818303ce17d400a8c5325e1001609b817f13ea15b40148203043a19ec0c3806d0a4a4d044408173002a314c4b881691eae3d7407481550bea3b8c002418782fe04dc0148181101e1d2c4fd8187071a01ec6fd81fe830f04dc0148181101e1ed43ef821d0afe15ec34c86310aae124c50184d3079201ea0b9c13713ea00a40c0880f0f9a1f7c10e9341110200544b8851302d205cc1c2857b0c6213d429789fc82e701b403d8525096227f4265817282ff04dc0148181101e1d2c94981ff011625d47e79563143505de282801482db340c00a413782ee04dc04b81371c76010a09bc17f030e38ec00d813702da27da0c3d073030d05b610e816c830f1f640bf801b043a181c72a88dd00f61ed42b68349002a4cb41bd816d865a05b20bfc01b1caa237410e856d02fe181c6359073067e0d24288801482ff0d1c8398a1a826f181c00d8181101a45e429189f5026e27da0bbc177064e037a0bbc2a703e505ce40687bf22f2203c3e6940f0a5e05cc145920e822f087408b835a82e711f4263920704e645b20b6cc6b2756143c914416b82c600440b0cfcf13cd052e266807a816f2fcc0a580b702d5052e0a5956317e5052e56389ef16b22f44090814b002a11e48ec8af682972fcc2168dfb069102de56380b706962d645ff8be323b219a482186aa816f0d2c5ac8bff17c62fcc33480b713de2b1c74288370d56) (q (ReplayFast.packedGroup 6 0x39d205dc0bb01b602ec04980b71bf6046a06dc163017e00049af40bb8176012404a80b30132024c05b80db04ed0046086801081773c7409b80990002235c04c800103b63472050d577084606c40b481b48003028400080dd0302028e0c98e56800303ac051811d057a02ec01c80a1000202dc34c8165065a046ca5b833d02d64ea206ec667023a02ec01c80a101d6037406f86ab10621d2c078823e81bf059c29580c104260a7c0b480be81bb03ac08e82bd0176028418d85a90ec604648ed90a3047902ee05d80a181d6028c00080b70c0e028404a80dd0296009206ec0b70c0e1a6405b811b022e00949b287b324e201ec4388e570cee08dc986804280f702dc08d93650f721fbc3cb8669030232d42ab807a8143000405b80df01d6028c303803916d605cc0c082b5023a199c30582bd12da041c06e816501421aa2083c11b1a9a0472075c0a3000202dc34c809701d62dac0c08cb5056a014408885570cce0724305811b02964d9493c859a81d7000405b860700f901ee0e491dd0b3e166c106807b0a6614d414480eb05fd028e6fd80a30177000405b86070121028e00080b70d32028c0288111020e00c404b852116d6060408e85d1047e07343a483850f9608bc05d843a820f0e6404b40a39bf6043c6fd80491bf6028c19e80be814737ec01c8001016e0474083821903021ddc2f4861301460302083c2bd08ee1e6ca8a41058072024200dc1c9021d00060498049020a024c51f811d17364dfc2ae80010222006c08382e903620e149e8858c8003047434c8477000212549648208820b1574a4f809302122e6c08291cb1b1a4dfc2768181070a07948ab817f039206b211fd29303b60b5211ec001041108e637781c4828305040f98d50846b2a8c6b482011ac9060e0c18d5103f643ec7bb84f121e908c629780fe842b08540f682051b5d085610a8db481df03bc760422f808206c421d401582ce01040d8852b002908b66938ee903da3b5a115c1cf1b5507f68758daf03fe43da0c3c62d030d06d632981b483b700c4090805083b3072426341b58a2242320c1c22b2201033606b80c7019a1172077cd1f03fe3b0a052cdfb014902a617386d4814b03ec04980b7019e4e1406f80fb0072024c101834b014a03947d281db052a0d5c30f901b0b22404c81180ef036a113c14581d90e2e1f5c30840a58996022c07d95630072060c04980b70132056c1858355015207f408d80a5205207cc6bc41fd8c0e07f42bf80b31aba03a20edc11906960d8c7d2822d1b2e076c71f422d82ba3694a41422ba21a13c47bd422182fa05da0fbc65103ed016e02d82d0843f00140be84ac843b07940678b18842b07ec8874213808206c400a420f87ae0f0a03dc40300f50836200807a84170f6403d420587c601ea100c3e100f507fe1ef807a83f70f9403d41f987d201ea0f9c3f100f507be1fe807a83db0fac03d41eb87ea01ea0f3c3e700f507962eb807a83c30fbc03d41df87ba01ea0ebc3f700f5074e1ed807a83a30fcc03d41cf87f601ea0e4c3b900f5071e277921c802b142400a41c58a1600520e0c50d002906c621880148323147400a417d8a3200520bcc517002902be24580ae82930de40a4412b80d204aa0bac54300f504de0b180e9016a09e48db8039023a0e6404c80b9065a48340bc8014823b04dc0ba816302f204720bac01d02ea02dc303833d003d05d651f801c823b005408e8039026f007c3038279016d047634c80b501720cb486e80e8815f026401585110646047400a40998132558c0574099815e06442b68175086202bc28781792aee4d0c04c40dd812a037403840af815e04dc01583a9239902be05b802b026e1a640be80af00da01ec2ee82630f2106beac182d4835b03a408882bd01d2006c9bf8d4c814b02941998050835301ec2d88d67254621445fc41a19362264447589c0833b3efc3448fd88333058c0cbc8d7012d03260f5807a813f032411e405b857a0aec02d405382c616a404b403980a60acc01c8625223218a2017c321007200bc19b4053a5de014c04f8329032708dc148409f813e014c0c980d7173e1bd20c9ce1f0795014e19080d31c3e0acc01c827104da014c21b8d490b85027e15986250072434404f8193074633c20c8c093016d061e41886aa80030004acb40b7800202da0b8c00102e102ae00080aa815300040544101800204020c1c00113010606000882082ff0004976417d80022d520bac00124dd05ce00087b682d7000439541658002539a0b0c00127e504de00093f08263000445441178002221208ac001161104460008b48821f00045ef40e980022ad2073c001165503060008b8a817f00044f540b980022a4205ac001150102ce0008aaa814b000458040958002291a048c00114ad02260008a3480fb0004513405b80022b62028c0011681010e0008a14806300044d940258002293200fc001140900760008992803700044ef40118002275a005c5cf00f5001e0608258800b11fc00a4001800e0cf4008801d000e0004002800b00362d5c56282bd066630840438b8c8037002c00e80051ece499c407887314f9002e00e800b000200145368ad512422c62008c01d001600040028a1114b1002e003867b147e001c29481650302203c3a58025000a001c29481650016060440c877b101a1efc40a8727043a) (ReplayFast.packedGroup 6 0x442c0f3910f03f236bc0e990eb0dba42c407180690d1e00b42da8675018a030c0638fc3270a52141128545028e437c8868f2505ba09f422b84b705ed02be0f5922321d502ae0fd903481134ee4000408789c60002042c52524460dfa02bc001023e058a025c36d0001012600080fb009100be0008311000201a400080fb28ae022c057802f015607945f8402f800202bca2b808b010e024c02584cb011200bc04283852446370480b8ddf1d4e015c0e489ed0d222f3a042c001005e515c043804b0162055c0428ea6816302c480a402f80020224a2b8087040635249ab8a5f005e349409e808501dd02be00094570116022406780ab015e02cc1019357064200bc1598da906ba42ac114800281670004a2b80cf015602bc0458089202a488c6e08925202e406c0fd8d7718d2013c6cb925b090102be000945700960e1408d80af0162055c6cb81511f4a3a9c71f8e951e0902c66bb81f3203502be00094570406297c017813d015902aea8f80e4814b046c0e54085814a024c04480850091015e049808900ad028e2c083388143199c33480fe813b046c9d4409984064052049c09300010256067939c812703ec0b140919a3e07ec761408ba8b60002044c27b0001020e0eb81df1ba901f603e81ef03c208146e2407d80fa373c1058dda8103454c0ff8de880fb07cc0fd914280f743cc888820b21fd019e112822301aa00cc0a3405d842e08c202dc05b00ba36e40f5912680bb074c0ff8dbe80b744846db81f9223501462f38000808b00042f383d28087285c2e88bf8807f08c49bc8b14804b032c5c38ae3044e2e2200fd1ad0001006e2f98000803345448b181f91bcd005e000868b0ce60322008c069000100164f38ffb13d100060088005013a0002008c011000a0004360817d003204ac0584011800a00041d4806d0a4a024ca758ba502c20604099801b000a00041d4806d035601748a08dd903e64542002c011000a005c19680968023005c0124005802e0014008810f125a025a008c011002e02fa002c01702c6005c04b8019002e001419680c0800b005c0028669021d0016000800502ce256c3b488370d5614ac01c4017aac60002008c0b70032004402d8017007e02e400f806703aa060201fc011026d005e0b1801180a2010c0008011002e18541294011800201b40288e551cda010c0228011174a058487d803f1dca190c4388cb50bea456201fc1850002122c0978edb02b6054c6ec8fdb1e6e00fc0d980fd024e1bb49299379027101468fb8000808b010c012c01901810046000802523ee00940009073012e011402882bd00f6004400c80cb0392060400c8067018101ee1968c2080ef19a4355852b0a5e05b2028c025000241cc0484045808a04dc00f4045849200040b180e900da07240338180804b01440228099016e01dc012807b1aae060203dc0b70c0e1944abb8067084606c40b093cf030e462a03bc7e1013202dc3289173004b000403680250392060404880678002149400c8f3080a3014400c8045013202dc02d82770201016e00c80b9065a02d2028c0b7000201b40674045800201b40228051026e016c0b9806716d6028a033c019000201b40c081c901963a1441b808122bd016e808800080a30144000806d00320cb406581c9030200645b580c080a300040368045822207240c08b6b012d001600080050a4a06c40e240198002558c00c4043a0e6000200cc10500320004a7580b70c0e46dcabb8087084606c404c810f02c237da00bc525000a06c400b80398362010a00ec17d0471006601c801d00020ea402892a500320114292813300ee0002028c01d24d2000200cc001003a078c000801d012601442c3801902c217bc91083d110ae02640c093d1084614944a38e97026611d426584f30f9e476c3e1806700b60c2c056406783b203a2028c01d09860002021c0050441007605b81810ba2060400e8051000244748db80b70c0e009402182eb00f9014600e8001223a01b40c080b70aae15e43f38753040617d40c092ab00ce40dc0b881c9261e045200ec001223a0c2c03685f5196a0392008c06d000300040088162800300440158001032d00460288011010603a4045801d002202bc0988093000237ec05a814b014201ea041c001012602dc00880a505aa1d3c3f1808303020f2405780cf023637ba028c0b3012602dc0088039012a029416a874f0fc61cf405540318ca611dc33486be802300440b18011012e0004008802b11ad00460448f1d000200c405980bb012a014414f8099002102ee01880b3011201440b294ae806302240188137003e02d419690b90a5603a433486ab127620da018c093016e022405d80db0e9e1d243a587e322f21ddc06f80310a5204b403e939d0376037206fc32d258a0a8485c912d0c4903762e590a10301036e9498089012602dc05d8001006214a4096807d01b60b443f38fe281b71d043bd8093030a02dc16a81f702460a9412b4031817600040858030811302e407380bb0002037404980b701b602641cc80890f224a4c2e5874f0fc642840dd818081b73c7400080da81bb3c74000802b01b71a6c3a980e7252602e205dc0bb017201c41c28f1d0002039c94987530d36144411740bb8176036c02880b3057a0cb414f8c210129036e05d838501b602dc08d88dd000200ac0cc40db90ae)))) (q (q (ReplayFast.packedGroup 6 0x466c89d83b300821cbc0a040078022008c0438105004a03c49ab8a5f25220f4400380ac804b008c082808b004a008c0338151029a0404043802d002200cc01a803f032204b41018027290500d604880468067022c012802300ce000c865814d02a20404043802d00222e9401981a3007e3b2402e8044806702b421a8182805f060c0e0402d87a20f4c01a80d7028d00960458023020a0094294802d002204b41018d472906045c01b8027a1aa009a016c023010e009408280111b2e02c2012c023010e0092013c0df005d009600880250056022c0168033008a012401184cb02c60aec04e8026808b00ac01184cb009208740b180a5004d00ce016808b004a0464019803f800601240b181212aa500e65378121134500ce1128223018a008476e402d820a008a013cb13271a2f6a012c1010047007c0448047005a4e14012802318d2009a017c00320260344093401da66e013400e8206804b00e46cb8023003e042405c804701c603c410080270b6a00240629167245e43ec017823b044a009422681b700060a1c07282fe804f080401380b901e2042487380451ad600ca01cc01f00720422016c02d0191008e00f80110112042401186252152011c87c802d041643b42da804f003a081c80e402382120224023802d01ee31a403c90ed0046082c7ce4039805a011a01bd00b25ba10ea016c037005a002411590f8806f00dc01381cf1b5100de87681f31b6100ce10090e708ca118c86c402d840207ec6d84029a33614b40bb4025a1b60804870401d806e031c00c80f701e6004400f83cf007e48bc00e8155004a222c01440258032007c063801d029e055401f922f006e0f3c07980c300664da4ab1821f0f4a1514ab5802502621e3c4ec401d803e031c00c80c5007e089491780f3018600cc01685250152558c2a280392ad600740018e592aa500b600c801f018e00fc9178037079e0044445802c807f03c408380b8805f3f141008fbe805b05c40164029805a047c0218029029604f2014d1451da644fc8608fd31cd20194225818f005100b60169127226a082c890402d805a44940e9911e805b009c100911a804b211c1ca82010319006600f80c7006e0f3c00c80110049006609b8011018e00dc00f83cf018600cc00c817b038e06444768025924a04ea00cd3850186007c06385450066051c01b83cf02be046409d8019124a04bc0b68097027e058c0538e18803b154c09f40018b9605ac0e781fb0001006600c801d1bb208046f6401d839e07ec8aa4017a07e07e4819400f801e020c040400f9b9245240f6913c800b011c0078159270a003c0238159003e003c0428047005e05540ac801701f6041c0088d4701ea009401f80b3025e011c0ac802d02920e140b18107012e007409f8d01000a10d47e48e6303123e1201fc16d02ce04fc0294025810a0e140b1802f008e003c0aa8159002e172c0838025174a00fc48a8113277e422a042c047001e056404240f581ea4a0a051cf4301464a0a042c02f001e02140088172810b011c0aa813b003e02120b9c02f001e011c083815501be05cc09f911e82e7037c021913503d636f2021c11f023604aa017c02f020a006c021402f801e05540234025805e0092000c19d000105c601781a882d708d40004169a6fa00020b2c02f034104d609a800082c300bc6b3415b805e48620abc18b000101ce039800082a74dec000413f805e2eea09ec02f0b6104e67c68000826f480c0004133a6920002098c02f134d04ae0178bf8824f00bc50b4123922e000208fc02f2545047667b8000822f00bca134115805e378a088d1f30001043ea088000821b47c4000410b805e47d2084d19d0001041e1878000820b13ac000410189d2000207dc685000103c633a800081df19cc00040eb805e265a074c02f1711039e01789c081cb00bc4834071805e01c206fc02f068103760178b8681b700bc54740d9805e2e32065c02f15cd03060178ae4817f00bc15c40bb8d12000205cc68f000102de0178a32816b00bc5934069805e2ca2021c421083e0dd40008cad103900f67f98d552019003e000800f0be6000401e8047061e00bc1a08bbb1d9900f6000802f00d23ba400784e50bd64d249d792d52106010c766400f8002011c05a8ee90d1204fc05b80b91dae07e46938d970b6a053c750800f01863a0c25c80bb0a4a087c25687a5090655ac01e8e90817702d477480b71d5a161c9ab40b9816e488c00080b50bce3ba205bc001008e02d4774813f0d123b440f581d31a4e3b5c6cb91ad201610fa05ac047016e172c05a83752816188205ac5cb008e3b5c11681e7016902de76881d703a2349c05ac15b1dcd02ce01781f0815f00bc06540a992860002023c001275a011c05490f6808f00bc00080af233602d405980032036138c02380d9018e4cdc6d7937d193e08a40cd90b0816b00bc02380a921ee118c2329137299102a6000901b008e031c99b8daf015e138c1d8821503fe07f414c9356808f000403480010166000c031901b015e138c9ab8a5f040643ac1e6824921ee02b41b4815102ae365c0268f251d8e397c7e1820701fa011c6cc81dd015102ce000901b28b607a2058ce39009e37044928f8910f502be00091ad221602c405980af1b5d02ce00080b1233a01141e880c71d2502c688590f703f236bc6cb8001005e) (q (ReplayFast.packedGroup 5 0x3a408680950236558c038400980020cc40038a030c0e086c7fc87770eea08dc3ef917900be24d432085790222033a003c33100024c3c9bc874900ea4f4c22d8755036e09fc07680130c21000e0008003000b2c640258b128007000430580df00e6032c56b812714de4a4ca5790bb11de1d3c3a4823705421f8c8bc86230b96001c00d824d126a026c835823303d615ea000cf6d003600447b68001000a002430580030a4a034c00b8203013e097c343400380020014037801926ae000a00ccf6d0002001400bc007002e073c05540058b2200bc01640019eda006c2c8802d1eda000400d8f6d001e001400882030b22350c003860b037e389488380df00b601ac74b8042800b001c008801c8003003c7b68009004618343078111000e006401080011b2e009c0e480051f5a3c3472480e105ed009e7548fa71e0e390c07e80e103660bea002c5910b320724100803d000a3eac05e8f0a803316440139087044608940fa801901aa06e2016c3d31aea0332013cd710b3235ea011c0231eda001c9c281628047009c08180271db2008c0038027057611d401680710a4a12b42558119070a400c42f4029810e087a011c2170046009c15d8667005e00a403880af0236002c2ab814b08ee1ffc34c87228053009c017800b0aae0aec32a86670b2202bc0e4859f0fd61fc440086c708ea11f4172817d096600a40439156805f182c086402d88ee02ba013c2bb0c16009419890b50eb21de4a77402580220b5c05a812b0119008e15d83310cce0b8443987568003053c000402182aa0002007c1070001002607d8000800f02ec0004003800204ec05d807d001d00060118101011600940118105000605a400380010012009a000c023000e00940a28105000602b40108001174a117c0208fe90882049408b40018046001c0a68105008e00940018091015a050c0a280008043009400381450a8a008c0a68105008e000c04880ad028600060088001086a01540e1802080030094011810502d2011c000802d03f636cca818d04805b43eca818e5a804300bc39781c70a5205da003c023020a000c0438007015a05d41e88f4302b9001e0128023020a000c0b4808701e20574051852901a6067c0128023020a000c0b480f1010e0574051887b06ee00440b74003804a008c0a881a501e2000c08e830324aa0b2ca6786008007001c0118105021604540ad83d3004604146cb802502a206944b580790042004407894c1060a000c01d8329010e10fc71c815320a601fc0de84451dbe00b430f85fb25fa03e404c897f023625e2016c04700c6189403d82a1017e0a24124816519fe0162013c0470a5a) (ReplayFast.packedGroup 4 0xc43a440238ba22b3c011813504ee0cf450340238002199c2e88557023607249bb94768043000433380930ba2155c2c8801b02364ddc3f588310b360584354401d812609442e885c70aae245400582d507160e443a487510f7620c43f5866700021a9c2cd8021003a11dc83f40218caa0b0423d86be803b20c43f580010d4e166c2ce845700ca0844094820e8033024c00085d11db2316400c848d035d00669bb87eb18b1005e0008217066242fc69688330c661fb200ac1012709004e9bc90e3261e4f4c99980750a5606dc22d827f23b603b40308013058a182440240138012143c2a7802a8017033c0524009801e0024ab1813e801301b40099563012e2c0c008800917b603fc2ab800b004616f2009d56301be004c043801500ee069c41840158a4a558c0b390cb00a61e3c08c8df5096212b408790b3080e035c1e64013974a14ac33486ab10621d2c10481190051001e00390e28013021c00f4003800601447b64003800600040048ac501b24de4009852b17e204042a6401381b24de4118817917e1002600480010006004c06d930f067a1d24093806901ce45e4938921718f200548fd40138006182c0008331000e043453f80cf00ae012408d94ef0eee1dd43ef876122f206542bd40098c160004001800901b602dc987874f0fc6))) (q (ReplayFast.packedGroup 3 0x7c9c28bf08017005c0ab8015001200ac00080490126003c00580070071005e0ab8017003200240008093002e01c4294806925261d3c3f1801d0236033c9ce812d016d007646e80e880330024000807101ce145400c8dfb01d1006600480710236000404980e7019e073200bc00101b2014400080d901de048c06e40018022007404980190002199c00b800f0f7a2b5200ec011002e006400780c08033000400b80930576085c43e8024802f002400c80710002024c33387bd0ba2005c004800f159900660078009012600740908019004203ac33380010f7a2652010c667012600642ab80210046023c15e9293015e) (q (ReplayFast.packedGroup 2 0x5a002c01102ae003c04980170006002487180048013003c0058093002e033c003800d02720022006c093000209dc19e8a1280130024015400580020012005c093002e19540058015001e2684001800d0025005600780090016012404981210a2a000400c80151626257c3a887bb092a11dc5ed40198996) (ReplayFast.packedGroup 1 0x9000a0f240008011000a001c050801b0266000c31482a1024e4dca003c093001e001c58a40098022)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38223 : (runProg 6 (evenMask 217) (s38223,get4 s38223 0) p38223).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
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
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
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
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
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
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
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
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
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
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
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
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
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
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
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
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 35] [2] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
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
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6001 := (m.poolC false [3, 34] [57] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 36] [57] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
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
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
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
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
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
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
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
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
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
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h18 h20 h28 h30 h48 h63 h64 h76 h80 h84 h90 h93 h102 h104 h107 h117 h120 h127 h128
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u38 := (R u102 Z1924 102)
  have u53 := (R u117 Z2719 117)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u118 := (R u126 (R u120 (R u117 Z2800 117) 120) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s38223 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3835,(R Z7508 u18 18),(R u1 Z3 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R Z5201 u48 48) u90 90),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1839,(R Z5970 u80 80),Z1839,Z1839⟩,⟨(R (R (R u117 Z2767 117) u118 118) u125 125),(R Z6891 u28 28),(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R u117 Z2767 117) u118 118) u125 125)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4228 u48 48),Z7619,(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1141 7),(R (R Z5338 u90 90) u93 93),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2117 121),(R Z6354 u18 18),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R Z3094 u28 28) u64 64),Z7047,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4435 u107 107),(R (R Z7754 u28 28) u104 104),(R u1 Z398 1)⟩,⟨Z1389,Z5471,Z1389,Z1389⟩,⟨Z2334,Z6719,Z2334,Z2334⟩,⟨Z3443,(R Z7202 u18 18),Z3443,Z3443⟩⟩,⟨⟨(R Z650 u93 93),Z4935,(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R u65 Z1701 65),Z5626,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2589,(R Z6804 u18 18),Z2589,Z2589⟩,⟨Z3633,Z7363,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3874,(R (R Z7529 u18 18) u28 28),(R u65 Z22 65)⟩,⟨(R Z966 u84 84),(R (R Z5228 u48 48) u93 93),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z1870 u104 104),Z6038,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R (R u120 (R (R Z2925 u104 104) u118 118) 120) u128 128),Z6924,(R (R u120 (R (R Z2925 u104 104) u118 118) 120) u128 128),(R (R u120 (R (R Z2925 u104 104) u118 118) 120) u128 128)⟩⟩,⟨⟨Z290,(R Z4289 u90 90),(R Z7673 u104 104),Z290⟩,⟨Z1182,(R (R Z5373 u90 90) u107 107),Z1182,Z1182⟩,⟨Z2167,Z6426,Z2167,Z2167⟩,⟨(R u126 Z3209 126),(R (R Z7077 u80 80) u104 104),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z459,(R Z4477 u107 107),Z7772,Z459⟩,⟨(R u126 Z1541 126),(R (R Z5512 u93 93) u107 107),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u126 (R u102 Z2388 102) 126),Z6740,(R u126 (R u102 Z2388 102) 126),(R u126 (R u102 Z2388 102) 126)⟩,⟨Z3503,(R Z7250 u28 28),Z3503,Z3503⟩⟩,⟨⟨Z696,Z4960,Z696,Z696⟩,⟨(R u102 Z1750 102),(R (R Z5673 u48 48) u107 107),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨Z2638,Z6831,Z2638,Z2638⟩,⟨Z3666,(R (R Z7399 u18 18) u80 80),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4059 u90 90),(R (R Z7559 u18 18) u104 104),(R u1 Z39 1)⟩,⟨(R Z1047 u53 53),Z5256,(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨(R (R (R u102 Z1974 102) u104 104) u118 118),Z6118,(R (R (R u102 Z1974 102) u104 104) u118 118),(R (R (R u102 Z1974 102) u104 104) u118 118)⟩,⟨(R u121 Z2955 121),(R Z6950 u18 18),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4343 u48 48),Z7708,(R u71 Z319 71)⟩,⟨(R u57 Z1245 57),(R (R Z5398 u48 48) u90 90),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2207,(R Z6542 u28 28),Z2207,Z2207⟩,⟨Z3328,(R Z7129 u28 28),Z3328,Z3328⟩⟩,⟨⟨(R u76 Z520 76),(R (R Z4595 u48 48) u107 107),Z7800,(R u76 Z520 76)⟩,⟨(R (R Z1601 u93 93) u127 127),(R Z5549 u93 93),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R (R Z2450 u107 107) u127 127),(R Z6759 u104 104),(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,⟨Z3534,(R Z7294 u80 80),Z3534,Z3534⟩⟩,⟨⟨(R u7 Z723 7),Z4986,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1782,(R Z5759 u107 107),Z1782,Z1782⟩,⟨Z2661,Z6853,Z2661,Z2661⟩,⟨Z3718,(R (R Z7447 u28 28) u80 80),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4191 u90 90),(R Z7594 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1108,(R Z5314 u90 90),Z1108,Z1108⟩,⟨(R u71 Z2019 71),(R Z6214 u104 104),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z3020 57),Z7003,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4394 u48 48) u93 93),(R Z7737 u28 28),(R u7 Z336 7)⟩,⟨(R Z1363 u28 28),Z5435,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u76 Z2283 76),Z6642,(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨Z3382,(R Z7158 u104 104),Z3382,Z3382⟩⟩,⟨⟨(R (R u76 Z595 76) u80 80),(R Z4667 u48 48),(R Z7836 u104 104),(R (R u76 Z595 76) u80 80)⟩,⟨(R (R Z1656 u80 80) u128 128),Z5590,(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨(R u121 Z2542 121),(R (R Z6783 u28 28) u80 80),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3591,(R Z7322 u28 28),Z3591,Z3591⟩⟩,⟨⟨(R u1 Z825 1),(R Z5029 u48 48),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1823,(R Z5802 u107 107),Z1823,Z1823⟩,⟨(R u120 Z2693 120),Z6872,(R u120 Z2693 120),(R u120 Z2693 120)⟩,⟨Z3778,(R Z7476 u80 80),Z3778,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3841,(R Z7515 u18 18),(R u1 Z7 1)⟩,⟨(R Z915 u90 90),Z5209,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1848,Z5986,Z1848,Z1848⟩,⟨(R (R (R Z2795 u38 38) u53 53) u56 56),Z6895,(R (R (R Z2795 u38 38) u53 53) u56 56),(R (R (R Z2795 u38 38) u53 53) u56 56)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4259 u90 90) u93 93),(R Z7623 u104 104),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1148 7),(R Z5344 u90 90),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2131 u107 107),(R Z6370 u18 18),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3117,(R Z7058 u28 28),Z3117,Z3117⟩⟩,⟨⟨(R u65 Z421 65),(R Z4442 u48 48),(R Z7758 u28 28),(R u65 Z421 65)⟩,⟨Z1393,(R Z5479 u107 107),Z1393,Z1393⟩,⟨(R Z2345 u125 125),Z6723,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3452,(R Z7209 u18 18),Z3452,Z3452⟩⟩,⟨⟨Z654,(R Z4942 u90 90),Z654,Z654⟩,⟨Z1715,(R Z5633 u48 48),Z1715,Z1715⟩,⟨(R Z2607 u118 118),Z6809,(R Z2607 u118 118),(R Z2607 u118 118)⟩,⟨Z3642,Z7367,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3878,(R (R Z7534 u18 18) u104 104),(R u65 Z26 65)⟩,⟨(R u20 Z976 20),Z5235,(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R u102 Z1899 102),Z6054,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R (R u120 (R (R Z2930 u104 104) u118 118) 120) u128 128),Z6928,(R (R u120 (R (R Z2930 u104 104) u118 118) 120) u128 128),(R (R u120 (R (R Z2930 u104 104) u118 118) 120) u128 128)⟩⟩,⟨⟨Z294,(R Z4305 u90 90),Z7677,Z294⟩,⟨(R u20 Z1199 20),(R Z5377 u90 90),(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨Z2180,(R Z6454 u28 28),Z2180,Z2180⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z7088 u18 18),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u76 Z470 76),Z4494,Z7779,(R u76 Z470 76)⟩,⟨Z1553,(R Z5516 u93 93),Z1553,Z1553⟩,⟨(R u126 (R u102 Z2394 102) 126),Z6744,(R u126 (R u102 Z2394 102) 126),(R u126 (R u102 Z2394 102) 126)⟩,⟨Z3515,(R Z7255 u28 28),Z3515,Z3515⟩⟩,⟨⟨(R Z702 u80 80),(R Z4967 u93 93),(R Z702 u80 80),(R Z702 u80 80)⟩,⟨(R u102 Z1755 102),(R Z5680 u48 48),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨Z2644,(R Z6840 u28 28),Z2644,Z2644⟩,⟨Z3690,(R (R Z7405 u18 18) u80 80),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4071,(R Z7568 u28 28),(R u65 Z62 65)⟩,⟨Z1076,(R (R Z5278 u48 48) u107 107),Z1076,Z1076⟩,⟨(R u7 Z1981 7),Z6142,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2962 121),(R Z6955 u18 18),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z324 71),Z4364,Z7716,(R u71 Z324 71)⟩,⟨(R u57 Z1254 57),(R Z5410 u90 90),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2213,(R Z6558 u28 28),Z2213,Z2213⟩,⟨Z3341,(R Z7134 u28 28),Z3341,Z3341⟩⟩,⟨⟨(R u76 Z574 76),(R Z4615 u107 107),(R Z7810 u104 104),(R u76 Z574 76)⟩,⟨(R (R Z1605 u93 93) u127 127),(R (R Z5557 u93 93) u107 107),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨Z2481,(R Z6764 u80 80),Z2481,Z2481⟩,⟨Z3563,(R Z7300 u80 80),Z3563,Z3563⟩⟩,⟨⟨(R u71 Z746 71),Z4994,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1791,(R Z5768 u48 48),Z1791,Z1791⟩,⟨Z2665,(R Z6858 u104 104),Z2665,Z2665⟩,⟨Z3729,(R (R Z7456 u80 80) u104 104),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4199 u93 93),Z7599,(R u71 (R u65 Z125 65) 71)⟩,⟨Z1116,(R Z5319 u90 90),Z1116,Z1116⟩,⟨(R Z2024 u104 104),(R Z6234 u80 80),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u63 (R u57 Z3030 57) 63),Z7012,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4399 u93 93),(R Z7742 u28 28),(R u7 Z340 7)⟩,⟨Z1369,Z5441,Z1369,Z1369⟩,⟨(R u76 Z2287 76),(R Z6678 u104 104),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3388,(R Z7165 u104 104),Z3388,Z3388⟩⟩,⟨⟨Z609,Z4687,Z609,Z609⟩,⟨(R u1 Z1663 1),(R Z5608 u107 107),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z6788 u80 80) u104 104),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3596,Z7329,Z3596,Z3596⟩⟩,⟨⟨(R u65 Z840 65),(R Z5037 u48 48),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1827,(R Z5821 u48 48),Z1827,Z1827⟩,⟨(R u120 Z2698 120),(R Z6876 u104 104),(R u120 Z2698 120),(R u120 Z2698 120)⟩,⟨Z3784,(R Z7490 u18 18),Z3784,Z3784⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3860,(R Z7520 u18 18),(R u1 Z13 1)⟩,⟨(R u20 Z921 20),Z5216,(R u20 Z921 20),(R u20 Z921 20)⟩,⟨Z1858,Z6002,Z1858,Z1858⟩,⟨(R (R Z2848 u53 53) u56 56),Z6899,(R (R Z2848 u53 53) u56 56),(R (R Z2848 u53 53) u56 56)⟩⟩,⟨⟨Z268,(R Z4267 u90 90),Z7634,Z268⟩,⟨(R u71 Z1163 71),(R Z5350 u90 90),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2151,(R Z6386 u18 18),Z2151,Z2151⟩,⟨Z3121,(R Z7063 u104 104),Z3121,Z3121⟩⟩,⟨⟨(R u65 Z428 65),Z4447,(R (R Z7762 u28 28) u104 104),(R u65 Z428 65)⟩,⟨(R u76 Z1439 76),Z5486,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u62 Z2354 62),Z6729,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3470,Z7218,Z3470,Z3470⟩⟩,⟨⟨Z665,(R Z4947 u90 90),Z665,Z665⟩,⟨Z1732,Z5645,Z1732,Z1732⟩,⟨Z2613,(R Z6813 u104 104),Z2613,Z2613⟩,⟨Z3649,(R Z7378 u104 104),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3882,(R (R Z7541 u18 18) u104 104),(R u65 Z30 65)⟩,⟨(R (R u20 (R Z992 u18 18) 20) u28 28),(R Z5240 u48 48),(R (R u20 (R Z992 u18 18) 20) u28 28),(R (R u20 (R Z992 u18 18) 20) u28 28)⟩,⟨(R u117 (R u102 Z1905 102) 117),(R Z6082 u104 104),(R u117 (R u102 Z1905 102) 117),(R u117 (R u102 Z1905 102) 117)⟩,⟨(R u57 Z2945 57),(R Z6937 u80 80),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4316 u93 93),(R (R Z7692 u28 28) u104 104),(R u7 Z306 7)⟩,⟨Z1222,(R (R Z5384 u90 90) u107 107),Z1222,Z1222⟩,⟨Z2188,(R Z6494 u28 28),Z2188,Z2188⟩,⟨Z3317,Z7100,Z3317,Z3317⟩⟩,⟨⟨(R u76 Z481 76),(R Z4554 u107 107),Z7785,(R u76 Z481 76)⟩,⟨(R u63 Z1560 63),(R Z5524 u93 93),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R u63 Z2415 63),Z6748,(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3522,Z7262,Z3522,Z3522⟩⟩,⟨⟨(R u7 Z707 7),(R Z4974 u93 93),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1765,(R Z5688 u48 48),Z1765,Z1765⟩,⟨Z2648,(R Z6844 u28 28),Z2648,Z2648⟩,⟨Z3696,(R Z7416 u80 80),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4090,(R Z7578 u28 28),(R u65 Z66 65)⟩,⟨(R (R Z1097 u18 18) u30 30),Z5286,(R (R Z1097 u18 18) u30 30),(R (R Z1097 u18 18) u30 30)⟩,⟨(R u7 Z1990 7),Z6162,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6976,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4374 u93 93),Z7721,(R u71 Z328 71)⟩,⟨(R (R (R Z1310 u18 18) u28 28) u30 30),(R Z5423 u93 93),(R (R (R Z1310 u18 18) u28 28) u30 30),(R (R (R Z1310 u18 18) u28 28) u30 30)⟩,⟨Z2250,Z6590,Z2250,Z2250⟩,⟨Z3355,(R Z7147 u104 104),Z3355,Z3355⟩⟩,⟨⟨(R u76 Z581 76),Z4643,(R Z7824 u104 104),(R u76 Z581 76)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5566 u48 48) u93 93),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R (R (R Z2505 u80 80) u104 104) u128 128),(R Z6769 u28 28),(R (R (R Z2505 u80 80) u104 104) u128 128),(R (R (R Z2505 u80 80) u104 104) u128 128)⟩,⟨Z3569,(R Z7307 u18 18),Z3569,Z3569⟩⟩,⟨⟨(R Z754 u80 80),(R Z5012 u107 107),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨(R Z1815 u107 107),Z5777,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u20 Z2670 20),Z6862,(R u20 Z2670 20),(R u20 Z2670 20)⟩,⟨Z3739,(R (R Z7463 u80 80) u104 104),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z4207,Z7605,(R u20 Z160 20)⟩,⟨(R Z1126 u118 118),(R Z5325 u90 90),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R (R Z2055 u48 48) u56 56),(R (R Z6294 u18 18) u80 80),(R (R Z2055 u48 48) u56 56),(R (R Z2055 u48 48) u56 56)⟩,⟨(R u57 Z3034 57),(R Z7022 u104 104),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4415 u93 93),(R Z7746 u28 28),(R u7 Z344 7)⟩,⟨Z1375,(R Z5447 u48 48),Z1375,Z1375⟩,⟨Z2310,Z6698,Z2310,Z2310⟩,⟨Z3415,Z7175,Z3415,Z3415⟩⟩,⟨⟨Z625,(R Z4921 u90 90),Z625,Z625⟩,⟨(R u1 Z1672 1),Z5612,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2563,(R Z6793 u18 18),Z2563,Z2563⟩,⟨Z3611,Z7347,Z3611,Z3611⟩⟩,⟨⟨(R u65 Z849 65),Z5049,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1831,(R Z5838 u48 48),Z1831,Z1831⟩,⟨Z2706,Z6881,Z2706,Z2706⟩,⟨Z3792,(R Z7495 u18 18),Z3792,Z3792⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3864,(R (R Z7525 u18 18) u28 28),(R u1 Z18 1)⟩,⟨Z928,(R Z5223 u93 93),Z928,Z928⟩,⟨(R Z1865 u104 104),Z6022,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u120 Z2857 120),(R Z6918 u18 18),(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨(R Z272 u38 38),(R (R Z4285 u48 48) u90 90),Z7654,(R Z272 u38 38)⟩,⟨(R u71 Z1171 71),(R (R Z5356 u48 48) u90 90),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2161,(R Z6409 u28 28),Z2161,Z2161⟩,⟨(R u62 Z3191 62),(R (R Z7072 u28 28) u80 80),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z440,Z4462,(R Z7768 u28 28),Z440⟩,⟨(R (R Z1469 u30 30) u61 61),Z5494,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u126 Z2380 126),(R Z6734 u18 18),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3475,Z7231,Z3475,Z3475⟩⟩,⟨⟨Z685,Z4954,Z685,Z685⟩,⟨(R u102 Z1743 102),Z5666,(R u102 Z1743 102),(R u102 Z1743 102)⟩,⟨Z2632,Z6823,Z2632,Z2632⟩,⟨Z3658,Z7385,Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3899,(R (R Z7552 u18 18) u104 104),(R u65 Z34 65)⟩,⟨Z1025,(R Z5249 u107 107),Z1025,Z1025⟩,⟨(R u102 Z1968 102),Z6098,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u121 Z2949 121),(R (R Z6941 u80 80) u104 104),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u7 Z315 7),Z4331,Z7699,(R u7 Z315 7)⟩,⟨(R Z1229 u84 84),(R Z5391 u90 90),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2198,Z6518,Z2198,Z2198⟩,⟨Z3323,(R Z7118 u28 28),Z3323,Z3323⟩⟩,⟨⟨(R Z514 u12 12),Z4570,Z7791,(R Z514 u12 12)⟩,⟨Z1574,(R (R Z5542 u93 93) u107 107),Z1574,Z1574⟩,⟨Z2429,Z6755,Z2429,Z2429⟩,⟨Z3528,(R Z7278 u104 104),Z3528,Z3528⟩⟩,⟨⟨(R u7 Z716 7),(R Z4982 u107 107),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1773,Z5700,Z1773,Z1773⟩,⟨Z2656,Z6849,Z2656,Z2656⟩,⟨Z3712,(R Z7437 u80 80),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4096 u48 48),(R Z7590 u28 28),(R u65 Z70 65)⟩,⟨Z1103,Z5298,Z1103,Z1103⟩,⟨(R u7 Z1996 7),Z6182,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6992 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4387 u93 93) u107 107),(R Z7733 u28 28),(R u71 Z332 71)⟩,⟨Z1353,(R Z5429 u93 93),Z1353,Z1353⟩,⟨Z2279,Z6622,Z2279,Z2279⟩,⟨Z3375,Z7154,Z3375,Z3375⟩⟩,⟨⟨(R u76 Z588 76),(R Z4652 u48 48),Z7830,(R u76 Z588 76)⟩,⟨Z1637,(R Z5575 u93 93),Z1637,Z1637⟩,⟨(R u57 Z2522 57),Z6773,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3575,(R Z7311 u18 18),Z3575,Z3575⟩⟩,⟨⟨(R (R Z783 u12 12) u48 48),(R (R Z5022 u48 48) u107 107),(R (R Z783 u12 12) u48 48),(R (R Z783 u12 12) u48 48)⟩,⟨Z1819,(R Z5794 u107 107),Z1819,Z1819⟩,⟨Z2680,Z6866,Z2680,Z2680⟩,⟨Z3757,(R Z7470 u80 80),Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4221,(R Z7613 u104 104),(R Z190 u84 84)⟩,⟨(R u7 Z1132 7),(R (R Z5332 u90 90) u93 93),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u57 Z2089 57),(R (R Z6330 u80 80) u104 104),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R Z3069 u107 107) u127 127),Z7026,(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩⟩,⟨⟨(R (R Z386 u80 80) u104 104),Z4424,(R Z7750 u28 28),(R (R Z386 u80 80) u104 104)⟩,⟨Z1384,Z5465,Z1384,Z1384⟩,⟨(R Z2320 u61 61),Z6715,(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3425,Z7185,Z3425,Z3425⟩⟩,⟨⟨Z638,Z4927,Z638,Z638⟩,⟨(R u65 Z1694 65),(R Z5619 u107 107),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2582 u18 18),(R Z6797 u18 18),(R Z2582 u18 18),(R Z2582 u18 18)⟩,⟨Z3616,(R Z7356 u28 28),Z3616,Z3616⟩⟩,⟨⟨(R u65 Z856 65),(R Z5196 u90 90),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1835,Z5954,Z1835,Z1835⟩,⟨(R u117 Z2758 117),(R Z6887 u18 18),(R u117 Z2758 117),(R u117 Z2758 117)⟩,⟨Z3824,(R Z7501 u18 18),Z3824,Z3824⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3837,(R Z7510 u18 18),(R u1 Z4 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z5203 u90 90),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1842,(R Z5974 u18 18),Z1842,Z1842⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),Z6892,(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4231,Z7620,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1143 7),(R Z5340 u90 90),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2119 121),(R Z6358 u18 18),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R Z3097 u28 28) u64 64),(R Z7048 u104 104),(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R u1 Z402 1),Z4439,(R Z7755 u28 28),(R u1 Z402 1)⟩,⟨Z1390,(R (R Z5474 u48 48) u107 107),Z1390,Z1390⟩,⟨Z2336,Z6720,Z2336,Z2336⟩,⟨Z3445,(R Z7203 u18 18),Z3445,Z3445⟩⟩,⟨⟨(R Z651 u93 93),(R Z4937 u90 90),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R u65 Z1703 65),Z5627,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2590,Z6806,Z2590,Z2590⟩,⟨Z3635,Z7364,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3875,(R (R Z7530 u18 18) u28 28),(R u65 Z23 65)⟩,⟨(R Z967 u84 84),(R Z5229 u93 93),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1871,(R Z6042 u80 80),Z1871,Z1871⟩,⟨(R (R u120 (R Z2926 u118 118) 120) u128 128),Z6925,(R (R u120 (R Z2926 u118 118) 120) u128 128),(R (R u120 (R Z2926 u118 118) 120) u128 128)⟩⟩,⟨⟨(R u102 Z291 102),(R Z4291 u90 90),Z7674,(R u102 Z291 102)⟩,⟨(R u20 Z1187 20),(R Z5374 u90 90),(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨Z2171,Z6434,Z2171,Z2171⟩,⟨(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),(R Z7078 u80 80),(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128)⟩⟩,⟨⟨Z460,(R Z4478 u107 107),Z7776,Z460⟩,⟨(R u126 Z1542 126),(R Z5513 u93 93),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u126 Z2390 126),Z6741,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3505,(R Z7251 u28 28),Z3505,Z3505⟩⟩,⟨⟨(R Z699 u80 80),Z4961,(R Z699 u80 80),(R Z699 u80 80)⟩,⟨(R u102 Z1751 102),(R Z5674 u107 107),(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨Z2640,Z6833,Z2640,Z2640⟩,⟨Z3668,(R (R Z7400 u18 18) u80 80),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4064,(R Z7561 u18 18),(R u1 Z40 1)⟩,⟨(R Z1049 u53 53),Z5269,(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R (R u102 Z1975 102) u118 118),Z6126,(R (R u102 Z1975 102) u118 118),(R (R u102 Z1975 102) u118 118)⟩,⟨(R u121 Z2956 121),(R Z6952 u18 18),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4344 u48 48),Z7712,(R u71 Z320 71)⟩,⟨(R u57 Z1248 57),(R (R Z5401 u48 48) u90 90),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2208,(R Z6546 u28 28),Z2208,Z2208⟩,⟨Z3333,(R Z7130 u28 28),Z3333,Z3333⟩⟩,⟨⟨(R u76 Z522 76),(R (R Z4596 u48 48) u107 107),Z7801,(R u76 Z522 76)⟩,⟨(R (R Z1602 u93 93) u127 127),(R (R (R Z5552 u48 48) u93 93) u107 107),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R Z2451 u127 127),Z6760,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3545,(R (R Z7297 u28 28) u80 80),Z3545,Z3545⟩⟩,⟨⟨(R u7 Z725 7),Z4989,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1787,(R Z5761 u48 48),Z1787,Z1787⟩,⟨Z2662,Z6854,Z2662,Z2662⟩,⟨Z3719,(R (R (R Z7448 u28 28) u80 80) u104 104),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4192 u90 90),(R Z7595 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1110,(R Z5315 u90 90),Z1110,Z1110⟩,⟨(R u71 Z2021 71),Z6218,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z3021 57),(R Z7004 u104 104),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4395 u48 48) u93 93),(R Z7738 u28 28),(R u7 Z337 7)⟩,⟨(R Z1364 u28 28),(R Z5436 u48 48),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u76 Z2284 76),Z6646,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3384,Z7160,Z3384,Z3384⟩⟩,⟨⟨(R (R u76 Z597 76) u80 80),(R Z4668 u48 48),(R Z7843 u104 104),(R (R u76 Z597 76) u80 80)⟩,⟨(R (R Z1657 u80 80) u128 128),(R Z5591 u48 48),(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6785 u80 80),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3593,Z7323,Z3593,Z3593⟩⟩,⟨⟨(R u1 Z827 1),Z5030,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1824,(R Z5805 u107 107),Z1824,Z1824⟩,⟨Z2694,Z6873,Z2694,Z2694⟩,⟨Z3780,(R Z7477 u80 80),Z3780,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3854,(R Z7516 u18 18),(R u1 Z9 1)⟩,⟨(R (R Z916 u84 84) u90 90),Z5210,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1852,(R Z5990 u28 28),Z1852,Z1852⟩,⟨Z2825,(R Z6896 u104 104),Z2825,Z2825⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4260 u90 90) u93 93),(R Z7624 u104 104),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1149 7),(R (R Z5345 u48 48) u90 90),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2136,(R Z6374 u18 18),Z2136,Z2136⟩,⟨(R Z3118 u128 128),Z7059,(R Z3118 u128 128),(R Z3118 u128 128)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4443 u48 48),(R (R Z7759 u28 28) u104 104),(R u65 Z422 65)⟩,⟨(R u76 Z1426 76),(R Z5481 u48 48),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R Z2346 u125 125),Z6725,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3454,(R (R Z7210 u18 18) u104 104),Z3454,Z3454⟩⟩,⟨⟨Z656,(R Z4944 u90 90),Z656,Z656⟩,⟨Z1720,(R Z5636 u48 48),Z1720,Z1720⟩,⟨(R Z2608 u118 118),Z6810,(R Z2608 u118 118),(R Z2608 u118 118)⟩,⟨Z3644,Z7370,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3879,(R Z7535 u18 18),(R u65 Z27 65)⟩,⟨(R u20 Z977 20),Z5237,(R u20 Z977 20),(R u20 Z977 20)⟩,⟨(R u117 (R u102 Z1900 102) 117),(R Z6062 u28 28),(R u117 (R u102 Z1900 102) 117),(R u117 (R u102 Z1900 102) 117)⟩,⟨(R u57 Z2939 57),(R (R Z6932 u18 18) u80 80),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4307 u90 90),(R Z7689 u28 28),(R u7 Z302 7)⟩,⟨(R Z1206 u56 56),(R Z5380 u90 90),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2183,Z6478,Z2183,Z2183⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z7089 u18 18),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨Z473,Z4495,Z7780,Z473⟩,⟨Z1554,(R Z5519 u93 93),Z1554,Z1554⟩,⟨Z2401,Z6745,Z2401,Z2401⟩,⟨Z3517,Z7258,Z3517,Z3517⟩⟩,⟨⟨Z703,(R Z4971 u93 93),Z703,Z703⟩,⟨(R u102 Z1756 102),Z5681,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨Z2645,(R Z6841 u28 28),Z2645,Z2645⟩,⟨Z3691,(R (R (R Z7406 u18 18) u80 80) u104 104),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4082,Z7569,(R u65 Z63 65)⟩,⟨Z1079,(R Z5280 u107 107),Z1079,Z1079⟩,⟨(R u7 Z1984 7),(R Z6150 u104 104),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2963 121),(R Z6961 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4371 u93 93),(R Z7718 u104 104),(R u71 Z325 71)⟩,⟨(R u121 Z1276 121),(R Z5419 u93 93),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2242,(R Z6562 u28 28),Z2242,Z2242⟩,⟨Z3351,Z7139,Z3351,Z3351⟩⟩,⟨⟨(R u76 Z575 76),(R Z4622 u48 48),Z7813,(R u76 Z575 76)⟩,⟨Z1606,(R (R Z5559 u48 48) u93 93),Z1606,Z1606⟩,⟨(R (R Z2501 u104 104) u128 128),(R Z6765 u18 18),(R (R Z2501 u104 104) u128 128),(R (R Z2501 u104 104) u128 128)⟩,⟨Z3564,(R Z7301 u80 80),Z3564,Z3564⟩⟩,⟨⟨(R u71 Z748 71),(R Z4995 u48 48),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1797,(R Z5769 u48 48),Z1797,Z1797⟩,⟨Z2666,Z6859,Z2666,Z2666⟩,⟨Z3733,(R Z7457 u80 80),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4200 u93 93),Z7601,(R u71 (R u65 Z126 65) 71)⟩,⟨Z1119,(R (R Z5320 u48 48) u90 90),Z1119,Z1119⟩,⟨(R (R Z2052 u38 38) u48 48),(R Z6238 u18 18),(R (R Z2052 u38 38) u48 48),(R (R Z2052 u38 38) u48 48)⟩,⟨(R u63 (R u57 Z3031 57) 63),Z7016,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4400 u93 93),(R (R Z7743 u28 28) u104 104),(R u7 Z341 7)⟩,⟨Z1370,Z5444,Z1370,Z1370⟩,⟨(R u76 Z2288 76),(R Z6682 u104 104),(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3390,(R Z7166 u104 104),Z3390,Z3390⟩⟩,⟨⟨Z620,Z4688,Z620,Z620⟩,⟨(R u1 Z1666 1),Z5609,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6789 u80 80),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3608,(R Z7333 u28 28),Z3608,Z3608⟩⟩,⟨⟨(R u65 Z843 65),(R Z5040 u48 48),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1828,Z5823,Z1828,Z1828⟩,⟨Z2700,(R Z6877 u104 104),Z2700,Z2700⟩,⟨Z3786,(R (R Z7491 u18 18) u28 28),Z3786,Z3786⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3861,(R (R Z7522 u18 18) u28 28),(R u1 Z14 1)⟩,⟨(R u20 Z922 20),Z5217,(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z1859,(R Z6010 u104 104),Z1859,Z1859⟩,⟨(R u120 (R u117 Z2852 117) 120),Z6900,(R u120 (R u117 Z2852 117) 120),(R u120 (R u117 Z2852 117) 120)⟩⟩,⟨⟨(R Z269 u38 38),(R Z4275 u90 90),Z7637,(R Z269 u38 38)⟩,⟨(R u71 Z1165 71),(R Z5353 u90 90),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2157,(R Z6390 u18 18),Z2157,Z2157⟩,⟨(R Z3123 u128 128),Z7064,(R Z3123 u128 128),(R Z3123 u128 128)⟩⟩,⟨⟨(R u65 Z430 65),Z4448,(R Z7763 u28 28),(R u65 Z430 65)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5488 u48 48),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u62 Z2358 62),Z6730,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3471,Z7220,Z3471,Z3471⟩⟩,⟨⟨(R Z677 u30 30),(R Z4950 u90 90),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨(R Z1734 u38 38),(R Z5663 u107 107),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2619,(R Z6819 u28 28),Z2619,Z2619⟩,⟨Z3651,Z7379,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3883,(R (R Z7547 u18 18) u104 104),(R u65 Z31 65)⟩,⟨(R (R u20 (R Z994 u18 18) 20) u28 28),Z5242,(R (R u20 (R Z994 u18 18) 20) u28 28),(R (R u20 (R Z994 u18 18) 20) u28 28)⟩,⟨(R u102 Z1955 102),Z6086,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u57 Z2946 57),(R Z6938 u80 80),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z308 7),Z4318,(R Z7693 u28 28),(R u7 Z308 7)⟩,⟨(R u120 Z1223 120),(R (R Z5385 u90 90) u107 107),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2193,Z6506,Z2193,Z2193⟩,⟨Z3318,Z7101,Z3318,Z3318⟩⟩,⟨⟨Z484,(R Z4555 u107 107),Z7786,Z484⟩,⟨(R u63 Z1566 63),(R (R Z5525 u48 48) u93 93),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R u63 Z2418 63),(R Z6750 u18 18),(R u63 Z2418 63),(R u63 Z2418 63)⟩,⟨Z3524,(R Z7267 u104 104),Z3524,Z3524⟩⟩,⟨⟨(R u7 Z710 7),(R Z4977 u93 93),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1766,(R Z5691 u48 48),Z1766,Z1766⟩,⟨Z2649,(R Z6845 u28 28),Z2649,Z2649⟩,⟨Z3707,(R Z7417 u80 80),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4091,Z7582,(R u65 Z67 65)⟩,⟨(R (R Z1098 u18 18) u30 30),Z5290,(R (R Z1098 u18 18) u30 30),(R (R Z1098 u18 18) u30 30)⟩,⟨(R u7 Z1992 7),Z6166,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z6982 u28 28),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4375 u93 93),Z7722,(R u71 Z329 71)⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R Z5424 u48 48) u93 93),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2256,Z6602,Z2256,Z2256⟩,⟨Z3359,Z7148,Z3359,Z3359⟩⟩,⟨⟨(R u76 Z582 76),Z4644,(R Z7825 u104 104),(R u76 Z582 76)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5567 u48 48) u93 93),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R (R (R Z2506 u80 80) u104 104) u128 128),Z6770,(R (R (R Z2506 u80 80) u104 104) u128 128),(R (R (R Z2506 u80 80) u104 104) u128 128)⟩,⟨Z3570,(R Z7308 u18 18),Z3570,Z3570⟩⟩,⟨⟨Z772,(R Z5014 u48 48),Z772,Z772⟩,⟨(R Z1816 u107 107),Z5781,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2674,Z6863,Z2674,Z2674⟩,⟨Z3741,(R Z7464 u80 80),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4216,Z7606,(R Z163 u12 12)⟩,⟨(R Z1127 u118 118),(R (R Z5327 u90 90) u93 93),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R (R (R Z2056 u38 38) u48 48) u56 56),(R (R Z6310 u28 28) u80 80),(R (R (R Z2056 u38 38) u48 48) u56 56),(R (R (R Z2056 u38 38) u48 48) u56 56)⟩,⟨(R u121 Z3046 121),Z7023,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4416 u93 93),(R Z7747 u28 28),(R u71 Z361 71)⟩,⟨Z1376,Z5448,Z1376,Z1376⟩,⟨(R Z2316 u61 61),Z6702,(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3417,(R Z7178 u28 28),Z3417,Z3417⟩⟩,⟨⟨Z626,Z4922,Z626,Z626⟩,⟨(R u1 Z1674 1),Z5615,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2566,(R Z6794 u18 18),Z2566,Z2566⟩,⟨Z3613,(R Z7353 u28 28),Z3613,Z3613⟩⟩,⟨⟨(R u65 Z851 65),(R Z5193 u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1832,(R Z5841 u48 48),Z1832,Z1832⟩,⟨(R u120 Z2709 120),Z6884,(R u120 Z2709 120),(R u120 Z2709 120)⟩,⟨Z3811,(R (R Z7496 u18 18) u104 104),Z3811,Z3811⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3866,(R (R (R Z7526 u18 18) u28 28) u104 104),(R u65 Z19 65)⟩,⟨Z943,(R Z5225 u93 93),Z943,Z943⟩,⟨(R Z1866 u104 104),Z6026,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u120 Z2858 120),Z6919,(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨Z287,(R (R Z4286 u48 48) u90 90),Z7661,Z287⟩,⟨(R u71 Z1172 71),(R Z5357 u90 90),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2162,(R Z6410 u28 28),Z2162,Z2162⟩,⟨(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64),(R Z7073 u80 80),(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64)⟩⟩,⟨⟨Z446,Z4463,Z7769,Z446⟩,⟨(R (R Z1470 u30 30) u61 61),Z5501,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u126 (R u102 Z2382 102) 126),Z6735,(R u126 (R u102 Z2382 102) 126),(R u126 (R u102 Z2382 102) 126)⟩,⟨Z3498,Z7232,Z3498,Z3498⟩⟩,⟨⟨Z686,(R Z4957 u107 107),Z686,Z686⟩,⟨(R u102 Z1744 102),Z5667,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨Z2634,(R Z6824 u104 104),Z2634,Z2634⟩,⟨Z3661,Z7386,Z3661,Z3661⟩⟩⟩,⟨⟨⟨Z35,Z3923,(R Z7555 u18 18),Z35⟩,⟨Z1028,(R Z5251 u48 48),Z1028,Z1028⟩,⟨(R (R (R u102 Z1971 102) u104 104) u118 118),Z6102,(R (R (R u102 Z1971 102) u104 104) u118 118),(R (R (R u102 Z1971 102) u104 104) u118 118)⟩,⟨(R u121 Z2951 121),(R Z6942 u80 80),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4334 u107 107),Z7705,(R u7 Z316 7)⟩,⟨(R u57 Z1239 57),(R Z5392 u90 90),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2200,Z6522,Z2200,Z2200⟩,⟨Z3324,Z7121,Z3324,Z3324⟩⟩,⟨⟨(R Z515 u12 12),Z4571,Z7794,(R Z515 u12 12)⟩,⟨Z1584,(R Z5543 u93 93),Z1584,Z1584⟩,⟨Z2431,Z6756,Z2431,Z2431⟩,⟨Z3530,(R Z7285 u104 104),Z3530,Z3530⟩⟩,⟨⟨(R u7 Z719 7),Z4983,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1776,(R (R Z5754 u48 48) u107 107),Z1776,Z1776⟩,⟨Z2657,Z6850,Z2657,Z2657⟩,⟨Z3713,(R Z7438 u80 80),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4102,(R Z7591 u28 28),(R u65 Z71 65)⟩,⟨Z1104,Z5301,Z1104,Z1104⟩,⟨(R u7 Z1997 7),(R Z6194 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6994 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4391 u93 93),(R Z7734 u28 28),(R u71 Z333 71)⟩,⟨Z1355,Z5431,Z1355,Z1355⟩,⟨Z2280,Z6630,Z2280,Z2280⟩,⟨Z3376,Z7155,Z3376,Z3376⟩⟩,⟨⟨(R u76 Z592 76),(R Z4654 u48 48),(R Z7833 u104 104),(R u76 Z592 76)⟩,⟨Z1643,(R Z5579 u93 93),Z1643,Z1643⟩,⟨(R u121 Z2535 121),(R Z6774 u104 104),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3577,(R Z7314 u18 18),Z3577,Z3577⟩⟩,⟨⟨(R (R Z784 u12 12) u48 48),(R Z5023 u107 107),(R (R Z784 u12 12) u48 48),(R (R Z784 u12 12) u48 48)⟩,⟨Z1820,(R (R Z5796 u48 48) u107 107),Z1820,Z1820⟩,⟨(R u20 Z2681 20),Z6867,(R u20 Z2681 20),(R u20 Z2681 20)⟩,⟨Z3763,(R Z7471 u80 80),Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z194,Z4224,Z7614,Z194⟩,⟨(R u7 Z1135 7),(R (R (R Z5333 u48 48) u90 90) u93 93),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u57 Z2093 57),(R Z6334 u80 80),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3071,(R Z7029 u104 104),Z3071,Z3071⟩⟩,⟨⟨Z387,Z4429,(R Z7751 u28 28),Z387⟩,⟨Z1385,(R Z5466 u48 48),Z1385,Z1385⟩,⟨(R Z2321 u61 61),(R Z6716 u80 80),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3427,(R Z7193 u80 80),Z3427,Z3427⟩⟩,⟨⟨(R Z646 u93 93),Z4929,(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R u65 Z1695 65),(R Z5620 u107 107),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2584 u18 18),(R Z6799 u18 18),(R Z2584 u18 18),(R Z2584 u18 18)⟩,⟨Z3619,(R (R Z7357 u28 28) u104 104),Z3619,Z3619⟩⟩,⟨⟨Z859,(R Z5198 u90 90),Z859,Z859⟩,⟨Z1836,Z5958,Z1836,Z1836⟩,⟨(R u117 Z2761 117),Z6888,(R u117 Z2761 117),(R u117 Z2761 117)⟩,⟨Z3825,(R (R Z7502 u18 18) u28 28),Z3825,Z3825⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3839,(R (R Z7512 u18 18) u28 28),(R u1 Z5 1)⟩,⟨(R Z913 u84 84),(R Z5206 u90 90),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1846,Z5978,Z1846,Z1846⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),Z6893,(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4245,Z7621,(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1145 7),(R Z5342 u90 90),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2126 121),(R (R Z6362 u18 18) u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3106,(R Z7054 u18 18),Z3106,Z3106⟩⟩,⟨⟨(R u65 Z415 65),Z4440,(R Z7756 u28 28),(R u65 Z415 65)⟩,⟨Z1391,(R Z5475 u107 107),Z1391,Z1391⟩,⟨(R Z2342 u125 125),(R Z6721 u28 28),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3446,(R (R Z7205 u18 18) u28 28),Z3446,Z3446⟩⟩,⟨⟨Z652,(R Z4939 u90 90),Z652,Z652⟩,⟨Z1712,Z5630,Z1712,Z1712⟩,⟨Z2596,Z6807,Z2596,Z2596⟩,⟨Z3637,(R Z7365 u104 104),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3876,(R Z7532 u18 18),(R u65 Z24 65)⟩,⟨(R Z968 u84 84),(R Z5230 u93 93),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R (R Z1894 u38 38) u53 53),(R Z6046 u18 18),(R (R Z1894 u38 38) u53 53),(R (R Z1894 u38 38) u53 53)⟩,⟨(R (R u120 (R (R Z2928 u104 104) u118 118) 120) u128 128),Z6926,(R (R u120 (R (R Z2928 u104 104) u118 118) 120) u128 128),(R (R u120 (R (R Z2928 u104 104) u118 118) 120) u128 128)⟩⟩,⟨⟨(R u102 Z292 102),(R Z4294 u90 90),Z7675,(R u102 Z292 102)⟩,⟨(R u20 Z1193 20),(R (R Z5375 u48 48) u90 90),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z2173,Z6438,Z2173,Z2173⟩,⟨(R u63 Z3231 63),(R Z7082 u18 18),(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R Z461 u12 12),Z4482,(R Z7777 u104 104),(R Z461 u12 12)⟩,⟨(R u126 Z1546 126),(R (R Z5514 u48 48) u93 93),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u126 (R u102 Z2391 102) 126),Z6742,(R u126 (R u102 Z2391 102) 126),(R u126 (R u102 Z2391 102) 126)⟩,⟨Z3509,(R (R Z7252 u28 28) u104 104),Z3509,Z3509⟩⟩,⟨⟨(R Z700 u80 80),Z4964,(R Z700 u80 80),(R Z700 u80 80)⟩,⟨Z1752,(R Z5675 u107 107),Z1752,Z1752⟩,⟨Z2642,(R Z6834 u104 104),Z2642,Z2642⟩,⟨Z3670,(R (R (R Z7401 u18 18) u28 28) u80 80),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4067 u93 93),(R Z7562 u18 18),(R u1 Z42 1)⟩,⟨(R u117 Z1056 117),(R Z5270 u48 48),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R (R (R u102 Z1976 102) u104 104) u118 118),(R Z6130 u28 28),(R (R (R u102 Z1976 102) u104 104) u118 118),(R (R (R u102 Z1976 102) u104 104) u118 118)⟩,⟨(R u121 Z2957 121),(R Z6953 u18 18),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z321 71),Z4348,(R Z7713 u104 104),(R u71 Z321 71)⟩,⟨(R u57 Z1250 57),(R Z5403 u90 90),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2209,(R (R Z6550 u28 28) u104 104),Z2209,Z2209⟩,⟨Z3337,(R Z7131 u28 28),Z3337,Z3337⟩⟩,⟨⟨(R u76 Z525 76),(R Z4602 u107 107),(R Z7808 u104 104),(R u76 Z525 76)⟩,⟨(R (R Z1603 u93 93) u127 127),(R (R Z5553 u93 93) u107 107),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R (R Z2452 u107 107) u127 127),Z6761,(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3546,(R Z7298 u80 80),Z3546,Z3546⟩⟩,⟨⟨(R u71 Z742 71),Z4992,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1788,Z5762,Z1788,Z1788⟩,⟨Z2663,Z6856,Z2663,Z2663⟩,⟨Z3722,(R (R Z7449 u28 28) u80 80),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4195,(R Z7596 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1113,(R Z5317 u90 90),Z1113,Z1113⟩,⟨(R u71 Z2022 71),Z6222,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z3022 57),Z7010,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4396 u48 48) u93 93),(R Z7739 u28 28),(R u7 Z338 7)⟩,⟨(R Z1365 u28 28),Z5437,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2285,Z6650,Z2285,Z2285⟩,⟨Z3385,Z7162,Z3385,Z3385⟩⟩,⟨⟨(R (R u76 Z598 76) u80 80),Z4675,(R Z7844 u104 104),(R (R u76 Z598 76) u80 80)⟩,⟨(R (R Z1658 u80 80) u128 128),Z5592,(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨(R u121 Z2547 121),(R Z6786 u80 80),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3594,Z7325,Z3594,Z3594⟩⟩,⟨⟨(R u1 Z828 1),Z5034,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1825,(R Z5809 u107 107),Z1825,Z1825⟩,⟨Z2695,(R Z6874 u104 104),Z2695,Z2695⟩,⟨Z3782,(R (R Z7481 u80 80) u104 104),Z3782,Z3782⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3858,(R (R Z7517 u18 18) u104 104),(R u1 Z11 1)⟩,⟨Z917,Z5214,Z917,Z917⟩,⟨Z1853,Z5998,Z1853,Z1853⟩,⟨(R u63 Z2842 63),Z6897,(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨Z247,(R Z4263 u90 90),(R Z7625 u104 104),Z247⟩,⟨(R u71 Z1158 71),(R Z5346 u90 90),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2145,(R Z6378 u18 18),Z2145,Z2145⟩,⟨(R Z3119 u128 128),Z7061,(R Z3119 u128 128),(R Z3119 u128 128)⟩⟩,⟨⟨(R u65 Z424 65),Z4445,(R (R Z7760 u28 28) u104 104),(R u65 Z424 65)⟩,⟨Z1427,Z5482,Z1427,Z1427⟩,⟨(R Z2347 u125 125),(R Z6726 u104 104),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3456,(R Z7211 u18 18),Z3456,Z3456⟩⟩,⟨⟨Z657,(R (R Z4945 u48 48) u90 90),Z657,Z657⟩,⟨Z1726,Z5638,Z1726,Z1726⟩,⟨(R Z2611 u118 118),Z6811,(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3645,Z7371,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3880,(R Z7536 u18 18),(R u65 Z28 65)⟩,⟨(R u20 Z980 20),(R Z5238 u107 107),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R u102 Z1902 102),Z6070,(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨(R u57 Z2940 57),(R Z6933 u80 80),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4308 u90 90),(R Z7690 u28 28),(R u7 Z304 7)⟩,⟨(R u120 Z1212 120),(R (R Z5382 u90 90) u107 107),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2185,Z6486,Z2185,Z2185⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R Z7090 u18 18) u104 104),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u76 Z477 76),Z4506,(R Z7782 u104 104),(R u76 Z477 76)⟩,⟨(R u63 Z1557 63),(R Z5522 u93 93),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨Z2412,Z6746,Z2412,Z2412⟩,⟨Z3519,Z7259,Z3519,Z3519⟩⟩,⟨⟨(R Z704 u80 80),(R (R Z4972 u48 48) u93 93),(R Z704 u80 80),(R Z704 u80 80)⟩,⟨(R u102 Z1757 102),Z5685,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨Z2646,(R Z6842 u28 28),Z2646,Z2646⟩,⟨Z3692,(R (R Z7407 u18 18) u80 80),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4086 u107 107),Z7572,(R u65 Z64 65)⟩,⟨Z1080,(R Z5283 u107 107),Z1080,Z1080⟩,⟨(R u7 Z1986 7),Z6154,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R u121 Z2964 121) u125 125),Z6964,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4372 u93 93),Z7719,(R u71 Z326 71)⟩,⟨(R u121 Z1277 121),(R Z5421 u93 93),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2244,Z6574,Z2244,Z2244⟩,⟨Z3352,(R Z7140 u104 104),Z3352,Z3352⟩⟩,⟨⟨(R u76 Z576 76),(R Z4623 u48 48),(R Z7818 u104 104),(R u76 Z576 76)⟩,⟨Z1614,(R Z5560 u93 93),Z1614,Z1614⟩,⟨(R (R Z2503 u80 80) u128 128),Z6766,(R (R Z2503 u80 80) u128 128),(R (R Z2503 u80 80) u128 128)⟩,⟨Z3566,(R (R Z7302 u80 80) u104 104),Z3566,Z3566⟩⟩,⟨⟨(R u71 Z749 71),Z4996,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1813 u107 107),(R Z5772 u48 48),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2668,Z6860,Z2668,Z2668⟩,⟨Z3735,(R Z7461 u80 80),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4203,Z7602,(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1124 u118 118),(R Z5321 u90 90),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R (R Z2053 u38 38) u56 56),(R Z6254 u28 28),(R (R Z2053 u38 38) u56 56),(R (R Z2053 u38 38) u56 56)⟩,⟨(R u57 Z3032 57),(R Z7017 u104 104),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4403 u93 93),(R Z7744 u28 28),(R u7 Z342 7)⟩,⟨Z1372,(R Z5445 u107 107),Z1372,Z1372⟩,⟨(R Z2289 u107 107),Z6690,(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨Z3412,(R Z7173 u80 80),Z3412,Z3412⟩⟩,⟨⟨Z621,Z4703,Z621,Z621⟩,⟨(R u1 Z1668 1),(R Z5610 u48 48),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2560,(R Z6790 u80 80),Z2560,Z2560⟩,⟨Z3609,Z7337,Z3609,Z3609⟩⟩,⟨⟨(R u65 Z845 65),Z5042,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1829,Z5826,Z1829,Z1829⟩,⟨(R u120 Z2703 120),Z6878,(R u120 Z2703 120),(R u120 Z2703 120)⟩,⟨Z3787,(R Z7492 u18 18),Z3787,Z3787⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3862,(R (R Z7523 u18 18) u28 28),(R u1 Z15 1)⟩,⟨(R u20 Z924 20),Z5220,(R u20 Z924 20),(R u20 Z924 20)⟩,⟨Z1860,Z6014,Z1860,Z1860⟩,⟨(R u120 (R u117 Z2854 117) 120),Z6910,(R u120 (R u117 Z2854 117) 120),(R u120 (R u117 Z2854 117) 120)⟩⟩,⟨⟨(R Z270 u38 38),(R (R Z4278 u90 90) u107 107),(R Z7646 u28 28),(R Z270 u38 38)⟩,⟨(R u71 Z1167 71),(R (R Z5354 u90 90) u107 107),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2159,(R Z6394 u18 18),Z2159,Z2159⟩,⟨(R u62 Z3188 62),(R (R Z7068 u18 18) u80 80),(R u62 Z3188 62),(R u62 Z3188 62)⟩⟩,⟨⟨(R u65 Z431 65),Z4450,(R Z7765 u28 28),(R u65 Z431 65)⟩,⟨Z1461,(R Z5489 u48 48),Z1461,Z1461⟩,⟨(R u62 Z2367 62),Z6731,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3472,Z7221,Z3472,Z3472⟩⟩,⟨⟨Z683,(R Z4952 u93 93),Z683,Z683⟩,⟨(R Z1738 u38 38),Z5664,(R Z1738 u38 38),(R Z1738 u38 38)⟩,⟨Z2620,Z6820,Z2620,Z2620⟩,⟨Z3653,(R Z7383 u104 104),Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3885,(R Z7548 u18 18),(R u65 Z32 65)⟩,⟨(R (R u20 (R Z996 u18 18) 20) u28 28),Z5245,(R (R u20 (R Z996 u18 18) 20) u28 28),(R (R u20 (R Z996 u18 18) 20) u28 28)⟩,⟨(R u102 Z1957 102),Z6090,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u57 Z2947 57),(R Z6939 u80 80),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z309 7),Z4319,(R Z7694 u28 28),(R u7 Z309 7)⟩,⟨(R u120 Z1224 120),(R (R Z5388 u90 90) u107 107),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2194,Z6510,Z2194,Z2194⟩,⟨Z3319,(R Z7102 u104 104),Z3319,Z3319⟩⟩,⟨⟨(R Z491 u90 90),(R Z4562 u48 48),(R Z7787 u104 104),(R Z491 u90 90)⟩,⟨(R u63 Z1571 63),(R Z5526 u93 93),(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨(R u63 Z2420 63),Z6752,(R u63 Z2420 63),(R u63 Z2420 63)⟩,⟨Z3525,(R Z7273 u104 104),Z3525,Z3525⟩⟩,⟨⟨(R u7 Z713 7),Z4979,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1767,Z5693,Z1767,Z1767⟩,⟨Z2651,(R Z6846 u28 28),Z2651,Z2651⟩,⟨Z3708,(R (R Z7418 u80 80) u104 104),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4093 u48 48),(R Z7588 u28 28),(R u65 Z68 65)⟩,⟨(R (R Z1101 u18 18) u30 30),(R Z5292 u48 48),(R (R Z1101 u18 18) u30 30),(R (R Z1101 u18 18) u30 30)⟩,⟨(R u7 Z1993 7),(R Z6174 u80 80),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6985,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4383 u93 93),(R Z7723 u104 104),(R u71 Z330 71)⟩,⟨(R (R (R Z1314 u18 18) u28 28) u30 30),(R Z5425 u93 93),(R (R (R Z1314 u18 18) u28 28) u30 30),(R (R (R Z1314 u18 18) u28 28) u30 30)⟩,⟨(R (R Z2264 u12 12) u48 48),(R Z6610 u104 104),(R (R Z2264 u12 12) u48 48),(R (R Z2264 u12 12) u48 48)⟩,⟨Z3372,Z7152,Z3372,Z3372⟩⟩,⟨⟨(R u76 Z586 76),(R Z4650 u48 48),Z7827,(R u76 Z586 76)⟩,⟨Z1633,(R (R Z5570 u48 48) u93 93),Z1633,Z1633⟩,⟨Z2507,Z6771,Z2507,Z2507⟩,⟨Z3572,(R Z7309 u18 18),Z3572,Z3572⟩⟩,⟨⟨(R Z779 u12 12),Z5015,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R Z1817 u107 107),(R (R Z5789 u48 48) u107 107),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u20 Z2675 20),(R Z6864 u104 104),(R u20 Z2675 20),(R u20 Z2675 20)⟩,⟨Z3754,(R Z7468 u80 80),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u76 Z182 76),(R Z4219 u107 107),(R Z7607 u104 104),(R u76 Z182 76)⟩,⟨(R Z1128 u118 118),(R (R Z5328 u90 90) u93 93),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z2083,(R Z6318 u80 80),Z2083,Z2083⟩,⟨(R u121 Z3048 121),Z7024,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z363 71),Z4422,(R Z7748 u28 28),(R u71 Z363 71)⟩,⟨Z1377,Z5449,Z1377,Z1377⟩,⟨(R Z2318 u61 61),Z6713,(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3422,Z7179,Z3422,Z3422⟩⟩,⟨⟨Z629,(R Z4923 u93 93),Z629,Z629⟩,⟨(R u65 Z1689 65),(R Z5617 u107 107),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2572,(R Z6795 u18 18),Z2572,Z2572⟩,⟨Z3614,(R Z7354 u28 28),Z3614,Z3614⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z5194 u90 90) u93 93),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1833,(R Z5845 u48 48),Z1833,Z1833⟩,⟨(R Z2716 u84 84),Z6885,(R Z2716 u84 84),(R Z2716 u84 84)⟩,⟨Z3818,(R Z7497 u18 18),Z3818,Z3818⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3868,(R (R Z7527 u18 18) u28 28),(R u65 Z20 65)⟩,⟨Z958,(R (R Z5226 u93 93) u107 107),Z958,Z958⟩,⟨(R Z1867 u104 104),Z6030,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u117 Z2863 117),(R Z6922 u28 28),(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R u102 Z288 102),(R (R Z4287 u48 48) u90 90),Z7667,(R u102 Z288 102)⟩,⟨(R u71 Z1174 71),(R Z5358 u90 90),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2164,Z6422,Z2164,Z2164⟩,⟨(R u126 Z3205 126),(R Z7075 u80 80),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z450,Z4474,Z7770,Z450⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5509 u93 93),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u126 Z2384 126),Z6737,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3500,Z7241,Z3500,Z3500⟩⟩,⟨⟨Z687,Z4958,Z687,Z687⟩,⟨Z1746,Z5670,Z1746,Z1746⟩,⟨Z2635,Z6826,Z2635,Z2635⟩,⟨Z3663,Z7387,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z3947 u48 48),(R Z7556 u18 18),(R u1 Z36 1)⟩,⟨Z1044,Z5252,Z1044,Z1044⟩,⟨(R (R u102 Z1972 102) u104 104),(R Z6110 u80 80),(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨(R u121 Z2952 121),(R Z6947 u18 18),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 Z317 7),Z4340,Z7706,(R u7 Z317 7)⟩,⟨(R u57 Z1242 57),(R Z5395 u90 90),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2202,(R Z6534 u28 28),Z2202,Z2202⟩,⟨Z3326,Z7122,Z3326,Z3326⟩⟩,⟨⟨(R Z518 u12 12),(R Z4592 u107 107),(R Z7798 u104 104),(R Z518 u12 12)⟩,⟨Z1585,(R (R Z5544 u48 48) u93 93),Z1585,Z1585⟩,⟨(R (R Z2448 u107 107) u127 127),Z6757,(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,⟨Z3531,Z7290,Z3531,Z3531⟩⟩,⟨⟨(R u7 Z720 7),(R Z4984 u48 48),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1777,(R Z5755 u107 107),Z1777,Z1777⟩,⟨Z2658,(R Z6851 u104 104),Z2658,Z2658⟩,⟨Z3715,(R (R Z7444 u28 28) u80 80),Z3715,Z3715⟩⟩⟩,⟨⟨⟨Z88,Z4114,(R (R Z7592 u28 28) u104 104),Z88⟩,⟨Z1105,Z5305,Z1105,Z1105⟩,⟨(R u71 Z2016 71),Z6202,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3018,(R Z6995 u28 28),Z3018,Z3018⟩⟩,⟨⟨Z334,(R Z4392 u93 93),(R Z7735 u28 28),Z334⟩,⟨Z1358,Z5433,Z1358,Z1358⟩,⟨(R u76 Z2281 76),(R Z6634 u104 104),(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3378,Z7156,Z3378,Z3378⟩⟩,⟨⟨(R (R u76 Z593 76) u80 80),(R Z4655 u48 48),(R Z7834 u104 104),(R (R u76 Z593 76) u80 80)⟩,⟨(R Z1654 u128 128),Z5588,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R Z6779 u18 18) u80 80),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3579,(R Z7318 u18 18),Z3579,Z3579⟩⟩,⟨⟨Z811,(R Z5024 u107 107),Z811,Z811⟩,⟨Z1821,(R (R Z5797 u48 48) u107 107),Z1821,Z1821⟩,⟨(R u20 Z2682 20),(R Z6869 u104 104),(R u20 Z2682 20),(R u20 Z2682 20)⟩,⟨Z3775,(R Z7472 u80 80),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4226 u48 48),Z7616,(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1137 7),(R (R Z5334 u90 90) u93 93),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u57 Z2095 57),(R Z6338 u80 80),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R Z3092 u64 64),(R Z7039 u18 18),(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u1 Z389 1),Z4431,(R Z7752 u28 28),(R u1 Z389 1)⟩,⟨Z1386,Z5467,Z1386,Z1386⟩,⟨Z2325,(R Z6717 u18 18),Z2325,Z2325⟩,⟨Z3430,(R Z7195 u80 80),Z3430,Z3430⟩⟩,⟨⟨Z647,(R Z4930 u48 48),Z647,Z647⟩,⟨(R u65 Z1698 65),(R Z5623 u107 107),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2585 u18 18),(R Z6800 u18 18),(R Z2585 u18 18),(R Z2585 u18 18)⟩,⟨Z3620,(R Z7358 u28 28),Z3620,Z3620⟩⟩,⟨⟨Z897,(R (R Z5199 u90 90) u107 107),Z897,Z897⟩,⟨Z1837,Z5962,Z1837,Z1837⟩,⟨(R u117 Z2764 117),Z6889,(R u117 Z2764 117),(R u117 Z2764 117)⟩,⟨Z3830,(R Z7503 u18 18),Z3830,Z3830⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3840,(R Z7513 u18 18),(R u1 Z6 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z5208 u93 93),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1847,Z5982,Z1847,Z1847⟩,⟨(R u62 Z2790 62),Z6894,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4247,Z7622,(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1146 7),(R (R Z5343 u90 90) u107 107),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2128 121),(R Z6366 u18 18),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3107,Z7055,Z3107,Z3107⟩⟩,⟨⟨(R u65 Z418 65),(R Z4441 u48 48),(R Z7757 u28 28),(R u65 Z418 65)⟩,⟨Z1392,(R Z5476 u107 107),Z1392,Z1392⟩,⟨(R Z2344 u125 125),Z6722,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3447,(R Z7208 u18 18),Z3447,Z3447⟩⟩,⟨⟨Z653,(R Z4940 u90 90),Z653,Z653⟩,⟨Z1714,(R Z5632 u48 48),Z1714,Z1714⟩,⟨Z2602,(R Z6808 u28 28),Z2602,Z2602⟩,⟨Z3641,Z7366,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3877,(R Z7533 u18 18),(R u65 Z25 65)⟩,⟨Z969,(R Z5233 u93 93),Z969,Z969⟩,⟨(R Z1897 u53 53),Z6050,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R (R u120 (R Z2929 u104 104) 120) u128 128),(R Z6927 u104 104),(R (R u120 (R Z2929 u104 104) 120) u128 128),(R (R u120 (R Z2929 u104 104) 120) u128 128)⟩⟩,⟨⟨(R u102 Z293 102),(R Z4295 u90 90),Z7676,(R u102 Z293 102)⟩,⟨Z1196,(R Z5376 u90 90),Z1196,Z1196⟩,⟨Z2177,Z6446,Z2177,Z2177⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R Z7085 u18 18) u28 28),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z462 u12 12),(R Z4486 u48 48),Z7778,(R Z462 u12 12)⟩,⟨(R (R Z1547 u90 90) u93 93),(R Z5515 u93 93),(R (R Z1547 u90 90) u93 93),(R (R Z1547 u90 90) u93 93)⟩,⟨(R u126 Z2393 126),(R Z6743 u104 104),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3512,(R Z7254 u28 28),Z3512,Z3512⟩⟩,⟨⟨(R Z701 u80 80),(R Z4966 u93 93),(R Z701 u80 80),(R Z701 u80 80)⟩,⟨Z1754,(R Z5678 u107 107),Z1754,Z1754⟩,⟨Z2643,(R Z6839 u28 28),Z2643,Z2643⟩,⟨Z3689,(R (R Z7404 u18 18) u80 80),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4068 u93 93),(R Z7563 u18 18),(R u1 Z44 1)⟩,⟨(R Z1070 u93 93),Z5275,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z1977,Z6138,Z1977,Z1977⟩,⟨(R u121 Z2961 121),(R (R Z6954 u18 18) u104 104),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z322 71),Z4352,Z7714,(R u71 Z322 71)⟩,⟨(R u57 Z1253 57),(R Z5406 u90 90),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2210,(R Z6554 u28 28),Z2210,Z2210⟩,⟨Z3339,(R (R Z7132 u28 28) u104 104),Z3339,Z3339⟩⟩,⟨⟨(R Z545 u107 107),(R Z4603 u107 107),(R Z7809 u104 104),(R Z545 u107 107)⟩,⟨(R Z1604 u127 127),(R (R Z5554 u93 93) u107 107),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R (R Z2453 u107 107) u127 127),Z6762,(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨Z3550,(R Z7299 u80 80),Z3550,Z3550⟩⟩,⟨⟨(R u71 Z745 71),(R Z4993 u107 107),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1790,Z5766,Z1790,Z1790⟩,⟨Z2664,Z6857,Z2664,Z2664⟩,⟨Z3725,(R Z7455 u80 80),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4196,Z7598,(R u71 (R u65 Z115 65) 71)⟩,⟨Z1114,(R (R Z5318 u90 90) u107 107),Z1114,Z1114⟩,⟨(R u71 Z2023 71),Z6226,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z7011 u104 104),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4397 u93 93),(R Z7741 u28 28),(R u7 Z339 7)⟩,⟨(R Z1366 u28 28),Z5438,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u76 Z2286 76),(R Z6674 u104 104),(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3386,(R Z7163 u104 104),Z3386,Z3386⟩⟩,⟨⟨Z599,Z4676,Z7849,Z599⟩,⟨Z1659,Z5596,Z1659,Z1659⟩,⟨(R u121 Z2548 121),(R Z6787 u80 80),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3595,Z7326,Z3595,Z3595⟩⟩,⟨⟨(R u1 Z830 1),(R Z5036 u48 48),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1826,(R Z5817 u48 48),Z1826,Z1826⟩,⟨(R u120 Z2697 120),(R Z6875 u104 104),(R u120 Z2697 120),(R u120 Z2697 120)⟩,⟨Z3783,(R Z7489 u18 18),Z3783,Z3783⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3859,(R Z7518 u18 18),(R u1 Z12 1)⟩,⟨(R u20 Z919 20),(R Z5215 u48 48),(R u20 Z919 20),(R u20 Z919 20)⟩,⟨Z1854,Z6001,Z1854,Z1854⟩,⟨(R u63 Z2843 63),Z6898,(R u63 Z2843 63),(R u63 Z2843 63)⟩⟩,⟨⟨Z261,(R Z4266 u90 90),Z7627,Z261⟩,⟨(R u71 Z1161 71),(R Z5347 u90 90),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2149,(R (R Z6382 u18 18) u104 104),Z2149,Z2149⟩,⟨(R Z3120 u128 128),Z7062,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u65 Z427 65),Z4446,(R (R Z7761 u28 28) u104 104),(R u65 Z427 65)⟩,⟨(R u76 Z1430 76),Z5483,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2348,Z6728,Z2348,Z2348⟩,⟨Z3469,(R Z7217 u28 28),Z3469,Z3469⟩⟩,⟨⟨Z663,(R Z4946 u90 90),Z663,Z663⟩,⟨Z1727,Z5641,Z1727,Z1727⟩,⟨(R Z2612 u118 118),Z6812,(R Z2612 u118 118),(R Z2612 u118 118)⟩,⟨Z3647,Z7377,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3881,(R Z7537 u18 18),(R u65 Z29 65)⟩,⟨(R u20 Z989 20),Z5239,(R u20 Z989 20),(R u20 Z989 20)⟩,⟨(R u117 (R u102 Z1903 102) 117),Z6074,(R u117 (R u102 Z1903 102) 117),(R u117 (R u102 Z1903 102) 117)⟩,⟨(R u57 Z2941 57),(R (R Z6936 u28 28) u80 80),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4315 u93 93),(R Z7691 u28 28),(R u7 Z305 7)⟩,⟨(R u120 Z1217 120),(R (R (R Z5383 u48 48) u90 90) u107 107),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2187,Z6490,Z2187,Z2187⟩,⟨(R u63 (R Z3237 u61 61) 63),(R Z7097 u28 28),(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩,⟨⟨(R u76 Z479 76),Z4508,Z7783,(R u76 Z479 76)⟩,⟨Z1558,(R (R Z5523 u93 93) u107 107),Z1558,Z1558⟩,⟨(R u63 Z2413 63),Z6747,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3521,Z7261,Z3521,Z3521⟩⟩,⟨⟨Z705,(R Z4973 u93 93),Z705,Z705⟩,⟨Z1762,(R Z5687 u48 48),Z1762,Z1762⟩,⟨Z2647,(R (R Z6843 u28 28) u104 104),Z2647,Z2647⟩,⟨Z3694,(R (R Z7413 u28 28) u80 80),Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4087 u107 107),Z7575,(R u65 Z65 65)⟩,⟨Z1086,(R Z5285 u48 48),Z1086,Z1086⟩,⟨(R u7 Z1987 7),Z6158,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6965,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4373 u93 93),Z7720,(R u71 Z327 71)⟩,⟨(R (R Z1282 u90 90) u93 93),(R (R Z5422 u93 93) u107 107),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨Z2245,Z6578,Z2245,Z2245⟩,⟨Z3353,Z7145,Z3353,Z3353⟩⟩,⟨⟨(R u76 Z580 76),(R Z4624 u48 48),(R Z7823 u104 104),(R u76 Z580 76)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5564 u93 93),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R (R (R Z2504 u80 80) u104 104) u128 128),Z6767,(R (R (R Z2504 u80 80) u104 104) u128 128),(R (R (R Z2504 u80 80) u104 104) u128 128)⟩,⟨Z3568,(R Z7303 u80 80),Z3568,Z3568⟩⟩,⟨⟨(R u71 Z751 71),Z5000,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1814,Z5774,Z1814,Z1814⟩,⟨Z2669,Z6861,Z2669,Z2669⟩,⟨Z3737,(R Z7462 u80 80),Z3737,Z3737⟩⟩⟩,⟨⟨⟨Z141,Z4205,Z7603,Z141⟩,⟨(R Z1125 u118 118),(R Z5322 u90 90),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R (R (R Z2054 u38 38) u48 48) u56 56),Z6266,(R (R (R Z2054 u38 38) u48 48) u56 56),(R (R (R Z2054 u38 38) u48 48) u56 56)⟩,⟨(R u57 Z3033 57),Z7018,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4404 u93 93),(R Z7745 u28 28),(R u7 Z343 7)⟩,⟨Z1373,Z5446,Z1373,Z1373⟩,⟨Z2295,Z6694,Z2295,Z2295⟩,⟨Z3413,(R Z7174 u18 18),Z3413,Z3413⟩⟩,⟨⟨Z623,Z4704,Z623,Z623⟩,⟨(R u1 Z1669 1),Z5611,(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨Z2561,(R Z6791 u80 80),Z2561,Z2561⟩,⟨Z3610,Z7346,Z3610,Z3610⟩⟩,⟨⟨(R u65 Z847 65),Z5045,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1830,Z5830,Z1830,Z1830⟩,⟨(R u120 Z2704 120),Z6879,(R u120 Z2704 120),(R u120 Z2704 120)⟩,⟨Z3789,(R Z7494 u18 18),Z3789,Z3789⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3863,(R (R Z7524 u18 18) u28 28),(R u1 Z16 1)⟩,⟨(R u20 Z926 20),(R Z5222 u93 93),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1864,Z6018,Z1864,Z1864⟩,⟨(R u120 (R u117 Z2855 117) 120),Z6911,(R u120 (R u117 Z2855 117) 120),(R u120 (R u117 Z2855 117) 120)⟩⟩,⟨⟨(R Z271 u38 38),(R Z4283 u90 90),(R Z7649 u28 28),(R Z271 u38 38)⟩,⟨(R u71 Z1169 71),(R Z5355 u90 90),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2160,(R Z6398 u18 18),Z2160,Z2160⟩,⟨(R u62 Z3189 62),(R Z7069 u80 80),(R u62 Z3189 62),(R u62 Z3189 62)⟩⟩,⟨⟨Z436,Z4452,(R Z7766 u28 28),Z436⟩,⟨Z1464,(R Z5492 u48 48),Z1464,Z1464⟩,⟨(R u126 Z2377 126),(R Z6733 u80 80),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3473,Z7224,Z3473,Z3473⟩⟩,⟨⟨Z684,Z4953,Z684,Z684⟩,⟨Z1740,(R Z5665 u48 48),Z1740,Z1740⟩,⟨Z2623,Z6821,Z2623,Z2623⟩,⟨Z3656,Z7384,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3886,(R Z7550 u18 18),(R u65 Z33 65)⟩,⟨Z1023,Z5248,Z1023,Z1023⟩,⟨(R u102 Z1959 102),Z6094,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R (R u57 Z2948 57) u61 61),(R Z6940 u80 80),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u7 Z310 7),Z4322,(R Z7695 u28 28),(R u7 Z310 7)⟩,⟨(R u120 Z1228 120),(R (R Z5390 u48 48) u90 90),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2196,(R Z6514 u104 104),Z2196,Z2196⟩,⟨Z3321,Z7112,Z3321,Z3321⟩⟩,⟨⟨Z493,(R Z4564 u48 48),(R Z7789 u104 104),Z493⟩,⟨(R u63 Z1572 63),(R Z5530 u93 93),(R u63 Z1572 63),(R u63 Z1572 63)⟩,⟨(R Z2423 u48 48),(R Z6754 u28 28),(R Z2423 u48 48),(R Z2423 u48 48)⟩,⟨Z3527,Z7275,Z3527,Z3527⟩⟩,⟨⟨(R u7 Z714 7),Z4981,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1770,Z5696,Z1770,Z1770⟩,⟨Z2652,Z6848,Z2652,Z2652⟩,⟨Z3710,(R Z7428 u80 80),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4094 u48 48),(R Z7589 u28 28),(R u65 Z69 65)⟩,⟨(R (R Z1102 u18 18) u30 30),(R Z5296 u48 48),(R (R Z1102 u18 18) u30 30),(R (R Z1102 u18 18) u30 30)⟩,⟨(R u7 Z1995 7),(R Z6178 u18 18),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6986,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4384 u93 93),(R Z7725 u104 104),(R u71 Z331 71)⟩,⟨Z1341,(R Z5426 u93 93),Z1341,Z1341⟩,⟨(R (R Z2267 u12 12) u48 48),Z6614,(R (R Z2267 u12 12) u48 48),(R (R Z2267 u12 12) u48 48)⟩,⟨Z3373,(R Z7153 u104 104),Z3373,Z3373⟩⟩,⟨⟨(R u76 Z587 76),(R Z4651 u48 48),Z7828,(R u76 Z587 76)⟩,⟨Z1634,(R Z5572 u93 93),Z1634,Z1634⟩,⟨(R u57 Z2509 57),Z6772,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3574,(R (R Z7310 u18 18) u28 28),Z3574,Z3574⟩⟩,⟨⟨(R (R Z780 u12 12) u48 48),Z5019,(R (R Z780 u12 12) u48 48),(R (R Z780 u12 12) u48 48)⟩,⟨Z1818,(R Z5790 u107 107),Z1818,Z1818⟩,⟨(R u20 Z2676 20),Z6865,(R u20 Z2676 20),(R u20 Z2676 20)⟩,⟨Z3756,(R (R Z7469 u80 80) u104 104),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u76 Z185 76),(R Z4220 u107 107),Z7612,(R u76 Z185 76)⟩,⟨Z1129,(R (R Z5330 u90 90) u93 93),Z1129,Z1129⟩,⟨(R u57 Z2086 57),(R Z6322 u80 80),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z3059 121),Z7025,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z366 71),Z4423,(R (R Z7749 u28 28) u104 104),(R u71 Z366 71)⟩,⟨Z1379,Z5452,Z1379,Z1379⟩,⟨(R Z2319 u61 61),Z6714,(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3424,Z7182,Z3424,Z3424⟩⟩,⟨⟨Z632,Z4925,Z632,Z632⟩,⟨(R u65 Z1692 65),(R (R Z5618 u48 48) u107 107),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2581,(R (R Z6796 u18 18) u28 28),Z2581,Z2581⟩,⟨Z3615,(R Z7355 u28 28),Z3615,Z3615⟩⟩,⟨⟨(R u65 Z854 65),(R Z5195 u90 90),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1834,Z5855,Z1834,Z1834⟩,⟨(R u117 Z2757 117),(R Z6886 u80 80),(R u117 Z2757 117),(R u117 Z2757 117)⟩,⟨Z3823,(R Z7499 u18 18),Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3873,(R (R Z7528 u18 18) u28 28),(R u65 Z21 65)⟩,⟨(R Z964 u84 84),(R Z5227 u93 93),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z1869 u104 104),Z6034,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R u120 Z2911 120),Z6923,(R u120 Z2911 120),(R u120 Z2911 120)⟩⟩,⟨⟨(R u102 Z289 102),(R (R Z4288 u48 48) u90 90),(R Z7668 u104 104),(R u102 Z289 102)⟩,⟨(R u71 Z1175 71),(R Z5361 u90 90),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2166,Z6425,Z2166,Z2166⟩,⟨(R u126 Z3206 126),(R Z7076 u80 80),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z457,Z4475,(R Z7771 u104 104),Z457⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5511 u93 93),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u126 Z2386 126),(R Z6738 u28 28),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3501,Z7242,Z3501,Z3501⟩⟩,⟨⟨Z695,(R Z4959 u48 48),Z695,Z695⟩,⟨(R u102 Z1749 102),(R Z5672 u107 107),(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨Z2637,(R Z6829 u28 28),Z2637,Z2637⟩,⟨Z3665,(R (R Z7398 u18 18) u80 80),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4056,(R (R Z7557 u18 18) u104 104),(R u1 Z37 1)⟩,⟨(R Z1046 u53 53),Z5253,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R (R (R u102 Z1973 102) u104 104) u118 118),(R Z6114 u18 18),(R (R (R u102 Z1973 102) u104 104) u118 118),(R (R (R u102 Z1973 102) u104 104) u118 118)⟩,⟨(R u121 Z2953 121),(R (R Z6949 u18 18) u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4342 u48 48),(R Z7707 u104 104),(R u71 Z318 71)⟩,⟨(R u57 Z1244 57),(R (R Z5397 u48 48) u90 90),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2204,(R Z6538 u28 28),Z2204,Z2204⟩,⟨Z3327,(R Z7123 u104 104),Z3327,Z3327⟩⟩,⟨⟨Z519,(R (R Z4594 u48 48) u107 107),Z7799,Z519⟩,⟨(R Z1600 u93 93),(R Z5545 u93 93),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R Z2449 u107 107),Z6758,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3533,(R (R Z7293 u18 18) u80 80),Z3533,Z3533⟩⟩,⟨⟨(R u7 Z722 7),Z4985,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1779,(R Z5756 u107 107),Z1779,Z1779⟩,⟨Z2660,Z6852,Z2660,Z2660⟩,⟨Z3716,(R (R Z7446 u28 28) u80 80),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4116,(R Z7593 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1107,(R (R Z5313 u90 90) u93 93),Z1107,Z1107⟩,⟨(R u71 Z2018 71),Z6206,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u63 (R u57 Z3019 57) 63),(R (R Z6996 u28 28) u104 104),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4393 u48 48) u93 93),(R (R Z7736 u28 28) u104 104),(R u7 Z335 7)⟩,⟨(R Z1362 u28 28),(R Z5434 u107 107),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2282,Z6638,Z2282,Z2282⟩,⟨Z3380,Z7157,Z3380,Z3380⟩⟩,⟨⟨(R (R u76 Z594 76) u80 80),(R Z4666 u48 48),(R Z7835 u104 104),(R (R u76 Z594 76) u80 80)⟩,⟨(R (R Z1655 u80 80) u128 128),(R Z5589 u107 107),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u121 Z2541 121),(R Z6780 u80 80),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3589,Z7320,Z3589,Z3589⟩⟩,⟨⟨(R u1 Z823 1),(R Z5027 u107 107),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1822,(R (R Z5800 u48 48) u107 107),Z1822,Z1822⟩,⟨(R u20 Z2686 20),Z6871,(R u20 Z2686 20),(R u20 Z2686 20)⟩,⟨Z3776,(R (R Z7474 u80 80) u104 104),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4227 u48 48),(R Z7618 u104 104),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1139 7),(R (R Z5335 u90 90) u93 93),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2115 121),(R Z6350 u18 18),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R Z3093 u28 28) u64 64),Z7046,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4434 u107 107),(R Z7753 u28 28),(R u1 Z392 1)⟩,⟨Z1388,Z5468,Z1388,Z1388⟩,⟨Z2332,Z6718,Z2332,Z2332⟩,⟨Z3441,(R Z7196 u80 80),Z3441,Z3441⟩⟩,⟨⟨(R Z649 u93 93),Z4931,(R Z649 u93 93),(R Z649 u93 93)⟩,⟨(R u65 Z1700 65),(R Z5625 u48 48),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2586 u18 18),(R (R Z6801 u18 18) u104 104),(R Z2586 u18 18),(R Z2586 u18 18)⟩,⟨Z3632,(R Z7359 u28 28),Z3632,Z3632⟩⟩,⟨⟨Z909,(R Z5200 u90 90),Z909,Z909⟩,⟨Z1838,Z5966,Z1838,Z1838⟩,⟨(R (R (R u117 Z2766 117) u118 118) u125 125),Z6890,(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R u117 Z2766 117) u118 118) u125 125)⟩,⟨Z3833,(R Z7506 u18 18),Z3833,Z3833⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38223 ok38223)
