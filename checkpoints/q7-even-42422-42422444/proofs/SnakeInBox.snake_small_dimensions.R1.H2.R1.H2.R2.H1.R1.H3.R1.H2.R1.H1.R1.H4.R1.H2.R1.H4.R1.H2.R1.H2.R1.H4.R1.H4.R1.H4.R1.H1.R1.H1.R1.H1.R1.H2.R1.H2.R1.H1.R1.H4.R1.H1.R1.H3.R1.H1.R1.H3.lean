import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1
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
private def s40684 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1008900880973791243) (lf 96768029818916) (lf 90117)) (node (lf 10805829789) (lf 126450682822708) (lf 10805829789) (lf 10805829789)) (node (lf 48933703852101) (lf 1130507969201946632) (lf 48933703852101) (lf 48933703852101)) (node (lf 135805726941351) (lf 792714907673067532) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 42334217707533) (lf 1008926169741606923) (lf 12349472856) (lf 42334217707533)) (node (lf 90068884532267569981440010) (lf 900819988146356278) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 8707854107422429315212) (lf 137999044771866) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 852048) (lf 101164465717260) (lf 852048) (lf 852048))) (node (node (lf 14161191059) (lf 9150422815860589019164) (lf 1071964470836396100) (lf 14161191059)) (node (lf 837769598262853778) (lf 9150593969139103825978) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1098995421161226388) (lf 134702926594110) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 2105533) (lf 7674728321559367811092) (lf 2105533) (lf 2105533))) (node (node (lf 102815008776339) (lf 900814488306450476) (lf 102815008776339) (lf 102815008776339)) (node (lf 105015844192430) (lf 1035937872572366920) (lf 105015844192430) (lf 105015844192430)) (node (lf 53332690018385) (lf 7453178234893030866952) (lf 53332690018385) (lf 53332690018385)) (node (lf 3195179) (lf 792727003240677402) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1335435) (lf 837769590141796363) (lf 8781587017975575740452) (lf 1335435)) (node (lf 11208532131) (lf 112157300195380) (lf 11208532131) (lf 11208532131)) (node (lf 114912455598217) (lf 1130496974353940492) (lf 114912455598217) (lf 114912455598217)) (node (lf 7047258185) (lf 7674521151578461880332) (lf 7047258185) (lf 7047258185))) (node (node (lf 7527046280383705464964) (lf 1117018059967332359) (lf 114361021169744) (lf 7527046280383705464964)) (node (lf 103915728511147) (lf 8412697182392592056374) (lf 103915728511147) (lf 103915728511147)) (node (lf 1827023) (lf 1130534359092019232) (lf 1827023) (lf 1827023)) (node (lf 2023603) (lf 8560226075896518934540) (lf 2023603) (lf 2023603))) (node (node (lf 14295408787) (lf 7822338307344378200092) (lf 14295408787) (lf 14295408787)) (node (lf 100617327796375) (lf 1026932871938015296) (lf 100617327796375) (lf 100617327796375)) (node (lf 1549304248956297300) (lf 1130531062570352702) (lf 1549304248956297300) (lf 1549304248956297300)) (node (lf 17249009888) (lf 8191048005539336503318) (lf 17249009888) (lf 17249009888))) (node (node (lf 17594132365324) (lf 7822338316140471222316) (lf 17594132365324) (lf 17594132365324)) (node (lf 13624713411) (lf 1026932872340865100) (lf 13624713411) (lf 13624713411)) (node (lf 1153045214564941984) (lf 792724803009429512) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3260747) (lf 8560226083593100328986) (lf 3260747) (lf 3260747)))) (node (node (node (lf 4630814725) (lf 981886982677020730) (lf 1044936279760633894) (lf 4630814725)) (node (lf 55528894341157) (lf 1117015860944044084) (lf 55528894341157) (lf 55528894341157)) (node (lf 120410416455883) (lf 1103489670777962516) (lf 120410416455883) (lf 120410416455883)) (node (lf 136355080077512) (lf 6125039685380314759180) (lf 136355080077512) (lf 136355080077512))) (node (node (lf 1302667) (lf 819740897712701468) (lf 936859785516154954) (lf 1302667)) (node (lf 8707709976289488437388) (lf 954865381221597242) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1008921229322191048) (lf 134701986922534) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 974903) (lf 7674539170375017906196) (lf 974903) (lf 974903))) (node (node (lf 1499287) (lf 8486529180390187106332) (lf 1499287) (lf 1499287)) (node (lf 34088820293658) (lf 123152416636992) (lf 34088820293658) (lf 34088820293658)) (node (lf 122610245001371) (lf 138004682096728) (lf 122610245001371) (lf 122610245001371)) (node (lf 3260685) (lf 7231979443291280621590) (lf 3260685) (lf 3260685))) (node (node (lf 8117414155484147122316) (lf 8486511174787770613804) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 97926681079912863791333380) (lf 9150621005030519259220) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15504007331) (lf 855785093397463048) (lf 15504007331) (lf 15504007331)) (node (lf 3277151) (lf 936845490254381088) (lf 3277151) (lf 3277151)))) (node (node (node (lf 9740205138888510980100) (lf 126453166161984) (lf 1044931881982558250) (lf 9740205138888510980100)) (node (lf 127005875364007) (lf 9150422830154240180278) (lf 127005875364007) (lf 127005875364007)) (node (lf 114912724082885) (lf 1130507970141470742) (lf 114912724082885) (lf 114912724082885)) (node (lf 909415) (lf 747674509863337996) (lf 909415) (lf 909415))) (node (node (lf 11879456909) (lf 7822239228152575868956) (lf 8191291221909447508030) (lf 11879456909)) (node (lf 16040452263) (lf 8265060181606887161914) (lf 16040452263) (lf 16040452263)) (node (lf 1794259) (lf 1130531061228175402) (lf 1794259) (lf 1794259)) (node (lf 136905775456441) (lf 792724803814735892) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 101165137297544) (lf 819749694476828716) (lf 101165137297544) (lf 101165137297544)) (node (lf 103916332482716) (lf 8412670170690432434248) (lf 103916332482716) (lf 103916332482716)) (node (lf 14832738461) (lf 630578720528236552) (lf 14832738461) (lf 14832738461)) (node (lf 3293463) (lf 6051252716781923729434) (lf 3293463) (lf 3293463))) (node (node (lf 14966595743) (lf 1035927976698888244) (lf 14966595743) (lf 14966595743)) (node (lf 125907840311429) (lf 1117015860944126048) (lf 125907840311429) (lf 125907840311429)) (node (lf 9003074085041039229092) (lf 7674755336560062316552) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 981870486713761803) (lf 7674755349754201849888) (lf 981870486713761803) (lf 981870486713761803))))) (node (node (node (node (lf 155655) (lf 1116987274916986924) (lf 882806693040783396) (lf 155655)) (node (lf 15100813469) (lf 954873077803057204) (lf 15100813469) (lf 15100813469)) (node (lf 48933166948361) (lf 1130525561388253192) (lf 48933166948361) (lf 48933166948361)) (node (lf 1908841) (lf 7453151215494289850380) (lf 1908841) (lf 1908841))) (node (node (lf 81000833945388945089052676) (lf 119853881704459) (lf 909831590145245246) (lf 81000833945388945089052676)) (node (lf 102816082649251) (lf 8265060179407863906358) (lf 102816082649251) (lf 102816082649251)) (node (lf 6376005711) (lf 1130493677161185312) (lf 6376005711) (lf 6376005711)) (node (lf 811091) (lf 7674701295563557027852) (lf 811091) (lf 811091))) (node (node (lf 14161240211) (lf 981870486714056732) (lf 8560226109981379395658) (lf 14161240211)) (node (lf 3557064724) (lf 9150620990736868098106) (lf 3557064724) (lf 3557064724)) (node (lf 14967005335) (lf 134704134553680) (lf 14967005335) (lf 14967005335)) (node (lf 1941725) (lf 7674755343157132083220) (lf 1941725) (lf 1941725))) (node (node (lf 8043618172539944263818) (lf 1026915279751872556) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 860289795624386718) (lf 954875278302806092) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 53332622901328) (lf 6125039683181291503624) (lf 53332622901328) (lf 53332622901328)) (node (lf 3244351) (lf 855785094605422618) (lf 3244351) (lf 3244351)))) (node (node (node (lf 1597603) (lf 900819990360948790) (lf 828755801064947750) (lf 1597603)) (node (lf 11476983971) (lf 1026937269984591924) (lf 11476983971) (lf 11476983971)) (node (lf 1663051) (lf 1130517865075179532) (lf 1663051) (lf 1663051)) (node (lf 991337) (lf 6125012663782550487052) (lf 991337) (lf 991337))) (node (node (lf 139271) (lf 126453166194790) (lf 127555160834136) (lf 139271)) (node (lf 103915460059277) (lf 8412724203990356328502) (lf 103915460059277) (lf 103915460059277)) (node (lf 53331750412361) (lf 138000521789476) (lf 53331750412361) (lf 53331750412361)) (node (lf 1859795) (lf 8781695091172493295628) (lf 1859795) (lf 1859795))) (node (node (lf 14295408773) (lf 8043735265026314502172) (lf 14295408773) (lf 14295408773)) (node (lf 9076653869361651925158) (lf 1008922871206674496) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1794139) (lf 1103509465208782916) (lf 1794139) (lf 1794139)) (node (lf 3252619) (lf 792723704437309462) (lf 3252619) (lf 3252619))) (node (node (lf 86322065875085) (lf 918828889097732140) (lf 86322065875085) (lf 86322065875085)) (node (lf 1728707) (lf 8265123246295321624660) (lf 1728707) (lf 1728707)) (node (lf 1859683) (lf 7674593206973476683784) (lf 1859683) (lf 1859683)) (node (lf 3244369) (lf 792723705108398112) (lf 3244369) (lf 3244369)))) (node (node (node (lf 13221568645) (lf 102261695397899) (lf 7674728331454972461094) (lf 13221568645)) (node (lf 125355869642914) (lf 126450951569460) (lf 125355869642914) (lf 125355869642914)) (node (lf 927853687049044106) (lf 1130525562193559572) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 60480320978986) (lf 7231844329804901122060) (lf 60480320978986) (lf 60480320978986))) (node (node (lf 1695903) (lf 918820090991247388) (lf 1044949475108126800) (lf 1695903)) (node (lf 7449468971) (lf 1035930175722225722) (lf 7449468971) (lf 7449468971)) (node (lf 1008921229322158224) (lf 1130507971215212582) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 16712130743) (lf 6125039689778361270292) (lf 16712130743) (lf 16712130743))) (node (node (lf 10134659209) (lf 9150620974244193681436) (lf 10134659209) (lf 10134659209)) (node (lf 103916399648923) (lf 1117018059967332416) (lf 103916399648923) (lf 103916399648923)) (node (lf 9224371956933029609626) (lf 1130534363923857512) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3244303) (lf 7453367393773962166294) (lf 3244303) (lf 3244303))) (node (node (lf 2214846487) (lf 1026915280154820652) (lf 2214846487) (lf 2214846487)) (node (lf 117111478853827) (lf 1008926170412744794) (lf 117111478853827) (lf 117111478853827)) (node (lf 57181383442500) (lf 999900281473581064) (lf 57181383442500) (lf 57181383442500)) (node (lf 3252619) (lf 855785095008075808) (lf 3252619) (lf 3252619)))) (node (node (node (lf 109960827576452) (lf 918844284475113544) (lf 101166478983210) (lf 109960827576452)) (node (lf 126456052433063) (lf 981884780365217846) (lf 126456052433063) (lf 126456052433063)) (node (lf 130305886871693) (lf 1103509462121775126) (lf 130305886871693) (lf 130305886871693)) (node (lf 7449927759) (lf 7453250294686092181516) (lf 7449927759) (lf 7449927759))) (node (node (lf 14026940553) (lf 8486322014807327686684) (lf 1044939574134636606) (lf 14026940553)) (node (lf 97318457409680) (lf 8265096210403906191418) (lf 97318457409680) (lf 97318457409680)) (node (lf 14698569875) (lf 138001461411902) (lf 14698569875) (lf 14698569875)) (node (lf 1153058410315284664) (lf 7674611227969055965204) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 50029859676187) (lf 8412535047308448284716) (lf 50029859676187) (lf 50029859676187)) (node (lf 4362592315) (lf 8265123239698251857992) (lf 4362592315) (lf 4362592315)) (node (lf 6510338079) (lf 792714907404632072) (lf 6510338079) (lf 6510338079)) (node (lf 3244315) (lf 7010483408616565243930) (lf 3244315) (lf 3244315))) (node (node (lf 12819095703) (lf 900822184887795764) (lf 12819095703) (lf 12819095703)) (node (lf 8412634141899923931268) (lf 1117019159479009382) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1892455) (lf 8191291192222633558024) (lf 1892455) (lf 1892455)) (node (lf 1035913685531148316) (lf 8560226086891635212320) (lf 1035913685531148316) (lf 1035913685531148316))))) (node (node (node (node (lf 548883) (lf 109960491499572) (lf 7674701308757696561188) (lf 548883)) (node (lf 1335331) (lf 1035937872303685684) (lf 1335331) (lf 1335331)) (node (lf 57729796874249) (lf 1103463281961631756) (lf 57729796874249) (lf 57729796874249)) (node (lf 7047274597) (lf 8559955859918876213260) (lf 7047274597) (lf 7047274597))) (node (node (lf 112710479126669) (lf 1117012563684425818) (lf 1044939578966605886) (lf 112710479126669)) (node (lf 837765199679471754) (lf 9150503894947532996662) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 7449862223) (lf 138001058627616) (lf 7449862223) (lf 7449862223)) (node (lf 2023669) (lf 882782498684698636) (lf 2023669) (lf 2023669))) (node (node (lf 46732801122323) (lf 85769021030428) (lf 1044949469739286608) (lf 46732801122323)) (node (lf 531458844581576726) (lf 1008916274136809536) (lf 531458844581576726) (lf 531458844581576726)) (node (lf 16577716375) (lf 134705745166440) (lf 16577716375) (lf 16577716375)) (node (lf 7986864223) (lf 8781587009179482718228) (lf 7986864223) (lf 7986864223))) (node (node (lf 18143888236565) (lf 7527172396562072010796) (lf 18143888236565) (lf 18143888236565)) (node (lf 4362584096) (lf 8486484170782192386124) (lf 4362584096) (lf 4362584096)) (node (lf 123710025212113) (lf 7674566185375712411656) (lf 123710025212113) (lf 123710025212113)) (node (lf 3178821) (lf 855768597501820954) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1409359877) (lf 1008906381418037302) (lf 96768164036646) (lf 1409359877)) (node (lf 15235113123) (lf 1008926169741606964) (lf 15235113123) (lf 15235113123)) (node (lf 58829979623499) (lf 1130488178797658132) (lf 58829979623499) (lf 58829979623499)) (node (lf 128108608659657) (lf 7231817308207136849932) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 647179) (lf 136348770959466) (lf 909831590682116158) (lf 647179)) (node (lf 103915728511117) (lf 8486529194683838267446) (lf 103915728511117) (lf 103915728511117)) (node (lf 6510223437) (lf 1103489671851704356) (lf 6510223437) (lf 6510223437)) (node (lf 2040053) (lf 675621313871790100) (lf 2040053) (lf 2040053))) (node (node (lf 10256632915856606773254) (lf 9150539909450900865052) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 9076653868811560468630) (lf 1117009263874179136) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 51683154083914) (lf 1130525565817438282) (lf 51683154083914) (lf 51683154083914)) (node (lf 3178761) (lf 7674593214670058078230) (lf 3178761) (lf 3178761))) (node (node (lf 103914654638221) (lf 8412670155297269645356) (lf 103914654638221) (lf 103914654638221)) (node (lf 1613893) (lf 9150566961834990714964) (lf 1613893) (lf 1613893)) (node (lf 7181492323) (lf 765686709349597192) (lf 7181492323) (lf 7181492323)) (node (lf 3211609) (lf 738678305724858400) (lf 3211609) (lf 3211609)))) (node (node (node (lf 11074183301) (lf 112155286831115) (lf 8560226090190170095654) (lf 11074183301)) (node (lf 1368103) (lf 7379535399074901999670) (lf 1368103) (lf 1368103)) (node (lf 44535388921925) (lf 1130488178931875862) (lf 44535388921925) (lf 44535388921925)) (node (lf 15906676909) (lf 7010501415318493364236) (lf 15906676909) (lf 15906676909))) (node (node (lf 1140957193) (lf 1026906483658752028) (lf 1071984267011932264) (lf 1140957193)) (node (lf 11879702699) (lf 7822320309438543102010) (lf 11879702699) (lf 11879702699)) (node (lf 5704933443) (lf 1103509463195516966) (lf 5704933443) (lf 5704933443)) (node (lf 2039929) (lf 7231844334202947633172) (lf 2039929) (lf 2039929))) (node (node (lf 12416376969) (lf 900814488306352172) (lf 12416376969) (lf 12416376969)) (node (lf 9224227824150620029098) (lf 7822338331533634011208) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 14832853205) (lf 5903588682303826657288) (lf 14832853205) (lf 14832853205)) (node (lf 3195157) (lf 8560172038198548529174) (lf 3195157) (lf 3195157))) (node (node (lf 4228112411) (lf 837769590141796404) (lf 4228112411) (lf 4228112411)) (node (lf 125908377182403) (lf 1035947768177016922) (lf 125908377182403) (lf 125908377182403)) (node (lf 128108474425541) (lf 855758701897170952) (lf 128108474425541) (lf 128108474425541)) (node (lf 774704900767711243) (lf 855771896036704288) (lf 774704900767711243) (lf 774704900767711243)))) (node (node (node (lf 352267) (lf 981896878281670732) (lf 909820589123387434) (lf 352267)) (node (lf 7046750217) (lf 100062672191542) (lf 7046750217) (lf 7046750217)) (node (lf 121510062301325) (lf 1130493676758532122) (lf 121510062301325) (lf 121510062301325)) (node (lf 16040706222) (lf 8781415867995595816972) (lf 16040706222) (lf 16040706222))) (node (node (lf 7674638256168252833928) (lf 7379535384781250838556) (lf 909834882774548548) (lf 7674638256168252833928)) (node (lf 3691421747) (lf 9150539925943575281722) (lf 3691421747) (lf 3691421747)) (node (lf 48384216547396) (lf 138002669371472) (lf 48384216547396) (lf 48384216547396)) (node (lf 2056379) (lf 936849887495585812) (lf 2056379) (lf 2056379))) (node (node (lf 85231410240267290920763402) (lf 837764092986343468) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 4362592287) (lf 9150566955237920948296) (lf 4362592287) (lf 4362592287)) (node (lf 123710025195727) (lf 7231799291609604079624) (lf 123710025195727) (lf 123710025195727)) (node (lf 3244321) (lf 8191075029336124031002) (lf 3244321) (lf 3244321))) (node (node (lf 1318945) (lf 1035930175722176564) (lf 1318945) (lf 1318945)) (node (lf 1646787) (lf 1130491476527284232) (lf 1646787) (lf 1646787)) (node (lf 16040927463) (lf 8560289124092278980616) (lf 16040927463) (lf 16040927463)) (node (lf 1116978478823964700) (lf 792724804888477732) (lf 1116978478823964700) (lf 1116978478823964700))))) (node (node (node (node (lf 1204357) (lf 136347495333895) (lf 909817290588504100) (lf 1204357)) (node (lf 3422871587) (lf 981896874993221684) (lf 3422871587) (lf 3422871587)) (node (lf 13490495625) (lf 1103469879031496716) (lf 13490495625) (lf 13490495625)) (node (lf 66527500755017) (lf 6124994649384040972300) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 112711552835717) (lf 1117015860944044039) (lf 1044942877501489220) (lf 112711552835717)) (node (lf 3020242956) (lf 8486457137089800208438) (lf 3020242956) (lf 3020242956)) (node (lf 16040730831) (lf 1130514567882424352) (lf 16040730831) (lf 16040730831)) (node (lf 2007219) (lf 8191264172823892541452) (lf 2007219) (lf 2007219))) (node (node (lf 10182981046450943836164) (lf 8265042150715703230492) (lf 8781695128555888640080) (lf 10182981046450943836164)) (node (lf 105015777091751) (lf 1117002666804314176) (lf 105015777091751) (lf 105015777091751)) (node (lf 66526963769429) (lf 1130517868430622782) (lf 66526963769429) (lf 66526963769429)) (node (lf 7919747134) (lf 8781695095570539806740) (lf 7919747134) (lf 7919747134))) (node (node (lf 144131132739452940) (lf 8412616112101741101100) (lf 144131132739452940) (lf 144131132739452940)) (node (lf 5570601027) (lf 8486511192379956658252) (lf 5570601027) (lf 5570601027)) (node (lf 123709890896033) (lf 828752500516749320) (lf 123709890896033) (lf 123709890896033)) (node (lf 3342661) (lf 7674755346455666966554) (lf 3342661) (lf 3342661)))) (node (node (node (lf 2483134469) (lf 1116992772475125814) (lf 909828290939273254) (lf 2483134469)) (node (lf 55528894275619) (lf 1117012562409111604) (lf 55528894275619) (lf 55528894275619)) (node (lf 99740291179273090748661770) (lf 1103475377126588436) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 136355080093924) (lf 8191048000041778364428) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 1187979) (lf 8264916049926136627228) (lf 909834889216999492) (lf 1187979)) (node (lf 8707709976289488486564) (lf 9150620988537844842550) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 123709085573325) (lf 1130525563267301412) (lf 123709085573325) (lf 123709085573325)) (node (lf 991351) (lf 6272586620770541846548) (lf 991351) (lf 991351))) (node (node (lf 10256632915856606773254) (lf 9150566931048665137180) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 34638576115739) (lf 119853881704512) (lf 34638576115739) (lf 34638576115739)) (node (lf 423388398255423514) (lf 1103509466014089296) (lf 423388398255423514) (lf 423388398255423514)) (node (lf 3326217) (lf 96767090294806) (lf 3326217) (lf 3326217))) (node (node (lf 6936696433977169445004) (lf 8265123224305089069100) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 55530505183301) (lf 9150593983432754987092) (lf 55530505183301) (lf 55530505183301)) (node (lf 15504023779) (lf 936845488643768328) (lf 15504023779) (lf 15504023779)) (node (lf 3342681) (lf 7010510433512864399392) (lf 3342681) (lf 3342681)))) (node (node (node (lf 188423) (lf 119856096297024) (lf 855780697632653354) (lf 188423)) (node (lf 88859811120685952352403462) (lf 8264979114614571089974) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 43985633099844) (lf 1130494776001740822) (lf 43985633099844) (lf 43985633099844)) (node (lf 7449960551) (lf 792724803277864972) (lf 7449960551) (lf 7449960551))) (node (node (lf 5435957257) (lf 6863008536317934354460) (lf 8781532989073698357310) (lf 5435957257)) (node (lf 11745452199) (lf 8486403096093294919738) (lf 11745452199) (lf 11745452199)) (node (lf 1745107) (lf 1130507971483648042) (lf 1745107) (lf 1745107)) (node (lf 8121139288) (lf 8560009907512451268628) (lf 8121139288) (lf 8121139288))) (node (node (lf 12416458889) (lf 1008900880973856812) (lf 12416458889) (lf 12416458889)) (node (lf 9224227823600260169882) (lf 918844282260521032) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15101305037) (lf 7010393326728413020168) (lf 15101305037) (lf 15101305037)) (node (lf 3162391) (lf 8191291199919214952470) (lf 3162391) (lf 3162391))) (node (node (lf 6375858207) (lf 954863182198259764) (lf 6375858207) (lf 6375858207)) (node (lf 117111478853765) (lf 1026943867457142880) (lf 117111478853765) (lf 117111478853765)) (node (lf 130307766132901) (lf 882780299661443080) (lf 130307766132901) (lf 130307766132901)) (node (lf 85766202163211) (lf 7674728328156437577760) (lf 85766202163211) (lf 85766202163211)))) (node (node (node (lf 1400971) (lf 112157300195339) (lf 1044928579018358826) (lf 1400971)) (node (lf 1400875) (lf 8043681236124437119030) (lf 1400875) (lf 1400875)) (node (lf 8707854109071898132676) (lf 138001058578458) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7382827088) (lf 855785093665898508) (lf 7382827088) (lf 7382827088))) (node (node (lf 1812127763) (lf 8264979100320919928860) (lf 8560226106682844512324) (lf 1812127763)) (node (lf 12282388643) (lf 9150566947541339553850) (lf 12282388643) (lf 12282388643)) (node (lf 117112149942421) (lf 134705745100904) (lf 117112149942421) (lf 117112149942421)) (node (lf 2056381) (lf 855765298966937620) (lf 2056381) (lf 2056381))) (node (node (lf 102815008792731) (lf 8264979109117012951084) (lf 102815008792731) (lf 102815008792731)) (node (lf 96111964126363120197550110) (lf 9150593976835685220424) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 14967070927) (lf 6125012661583527231496) (lf 14967070927) (lf 14967070927)) (node (lf 3227943) (lf 828753601236353050) (lf 3227943) (lf 3227943))) (node (node (lf 53330676293649) (lf 116553870213172) (lf 53330676293649) (lf 53330676293649)) (node (lf 1892547) (lf 134701986676744) (lf 1892547) (lf 1892547)) (node (lf 16040911075) (lf 5903624713299868942348) (lf 16040911075) (lf 16040911075)) (node (lf 94562295316491) (lf 101166882258980) (lf 94562295316491) (lf 94562295316491)))))) (node (node (node (node (node (lf 155653) (lf 1026915279751708683) (lf 1044931881579905060) (lf 155653)) (node (lf 123705863954589) (lf 7114063924) (lf 123705863954589) (lf 123705863954589)) (node (lf 57729796874309) (lf 1103489669972656136) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040911015) (lf 828743704692031500) (lf 16040911015) (lf 16040911015))) (node (node (lf 24740957888517) (lf 1008926172627337306) (lf 122058140155998) (lf 24740957888517)) (node (lf 96218878664867) (lf 9150485880549023481910) (lf 96218878664867) (lf 96218878664867)) (node (lf 8707854109071898083468) (lf 1130525562596212762) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 974947) (lf 1044936278015803404) (lf 974947) (lf 974947))) (node (node (lf 10403111059) (lf 900805692213428252) (lf 8560289157077627813956) (lf 10403111059)) (node (lf 3557179428) (lf 1026922976736215098) (lf 3557179428) (lf 3557179428)) (node (lf 9003002017000365523092) (lf 138001461477438) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2007277) (lf 882786896731209748) (lf 2007277) (lf 2007277))) (node (node (lf 120409073868947) (lf 918828887084367916) (lf 120409073868947) (lf 120409073868947)) (node (lf 105015844192414) (lf 9150620998433449492552) (lf 105015844192414) (lf 105015844192414)) (node (lf 53332690018337) (lf 7674539163777948139528) (lf 53332690018337) (lf 53332690018337)) (node (lf 3244331) (lf 765696604954247194) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1597579) (lf 837769595577647158) (lf 999889283538681892) (lf 1597579)) (node (lf 11476967587) (lf 1117004865827602484) (lf 11476967587) (lf 11476967587)) (node (lf 128106595131529) (lf 138000521592844) (lf 128106595131529) (lf 128106595131529)) (node (lf 860261) (lf 675616915825278988) (lf 860261) (lf 860261))) (node (node (lf 7527046286980976582794) (lf 1117018059967332363) (lf 999913478297469008) (lf 7527046286980976582794)) (node (lf 97318390292621) (lf 8486484158687564480566) (lf 97318390292621) (lf 97318390292621)) (node (lf 1958095) (lf 1130494776941264932) (lf 1958095) (lf 1958095)) (node (lf 2056419) (lf 8781587004781436207116) (lf 2056419) (lf 2056419))) (node (node (lf 117108525670547) (lf 8265060165114212745244) (lf 117108525670547) (lf 117108525670547)) (node (lf 105015642742935) (lf 1035940071326974016) (lf 105015642742935) (lf 105015642742935)) (node (lf 1549304248486494280) (lf 1130534361105285182) (lf 1549304248486494280) (lf 1549304248486494280)) (node (lf 3162371) (lf 7674566193072293806102) (lf 3162371) (lf 3162371))) (node (node (lf 88521223397525) (lf 8265060173910305767468) (lf 88521223397525) (lf 88521223397525)) (node (lf 14161584323) (lf 9150611993433217990732) (lf 14161584323) (lf 14161584323)) (node (lf 9445746397716005126304) (lf 828753600028393480) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3293515) (lf 999883785980543002) (lf 3293515) (lf 3293515)))) (node (node (node (lf 9463472261) (lf 1026922978950807610) (lf 1071957877524906022) (lf 9463472261)) (node (lf 125905692565667) (lf 1035953265466703924) (lf 125905692565667) (lf 125905692565667)) (node (lf 120410282221763) (lf 1103492969312894996) (lf 120410282221763) (lf 120410282221763)) (node (lf 61030076801099) (lf 6272613637970259607564) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 1433739) (lf 837755296490618908) (lf 1044946176573243466) (lf 1433739)) (node (lf 1433647) (lf 981886979388473402) (lf 1433647) (lf 1433647)) (node (lf 8265082710607389065360) (lf 138000521805862) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 7986798647) (lf 693635712381304852) (lf 7986798647) (lf 7986798647))) (node (node (lf 12282159251) (lf 1026906484061798428) (lf 12282159251) (lf 12282159251)) (node (lf 34088820228122) (lf 1117015860944044096) (lf 34088820228122) (lf 34088820228122)) (node (lf 120410684874907) (lf 1130531064717836382) (lf 120410684874907) (lf 120410684874907)) (node (lf 3326221) (lf 7674701301061115166742) (lf 3326221) (lf 3326221))) (node (node (lf 8117414157133615890572) (lf 1008900881645305900) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 97926681115941660810297348) (lf 1117009263874359380) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1035953273856082082) (lf 882806691161735176) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3318163) (lf 96767761383456) (lf 3318163) (lf 3318163)))) (node (node (node (lf 9731907717) (lf 7114063883) (lf 1071953479746830378) (lf 9731907717)) (node (lf 100067236438178) (lf 900819985864589366) (lf 100067236438178) (lf 100067236438178)) (node (lf 114912724082829) (lf 1130514567211335702) (lf 114912724082829) (lf 114912724082829)) (node (lf 7449960551) (lf 8560036924712169029644) (lf 7449960551) (lf 7449960551))) (node (node (lf 14026940557) (lf 8043600157037493141532) (lf 8560226103384309628990) (lf 14026940557)) (node (lf 16040583343) (lf 918836585679126586) (lf 16040583343) (lf 16040583343)) (node (lf 1728707) (lf 1130534359763107882) (lf 1728707) (lf 1728707)) (node (lf 141303956185273) (lf 828753600833699860) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 101165808402568) (lf 7379517379178834346028) (lf 101165808402568) (lf 101165808402568)) (node (lf 1564735) (lf 8486457146985404858440) (lf 1564735) (lf 1564735)) (node (lf 8265136760400524181660) (lf 8559919828922833928200) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3326231) (lf 6125039693076896153626) (lf 3326231) (lf 3326231))) (node (node (lf 10671579287) (lf 100062672109620) (lf 10671579287) (lf 10671579287)) (node (lf 125908377182341) (lf 1035953265735155812) (lf 125908377182341) (lf 125908377182341)) (node (lf 9003056068993060733092) (lf 909801897425715208) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 1008892084880637963) (lf 909815091565248544) (lf 1008892084880637963) (lf 1008892084880637963))))) (node (node (node (node (lf 155659) (lf 102263909990452) (lf 936849888569327652) (lf 155659)) (node (lf 123705863938193) (lf 981894675969933364) (lf 123705863938193) (lf 123705863938193)) (node (lf 57729259970569) (lf 1103509461182251016) (lf 57729259970569) (lf 57729259970569)) (node (lf 7047274597) (lf 7674512144379207122956) (lf 7047274597) (lf 7047274597))) (node (node (lf 81000834017446539126980612) (lf 119856096428122) (lf 936853187909517374) (lf 81000834017446539126980612)) (node (lf 783720904639398026) (lf 8412634131997808754742) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 7449747535) (lf 1130494776672829472) (lf 7449747535) (lf 7449747535)) (node (lf 811059) (lf 855760900920426508) (lf 811059) (lf 811059))) (node (node (lf 7748434236364146507923) (lf 1008892084880932892) (lf 8781587038866296668234) (lf 7748434236364146507923)) (node (lf 1499191) (lf 1116994970223198266) (lf 1499191) (lf 1499191)) (node (lf 1728663) (lf 138002669437008) (lf 1728663) (lf 1728663)) (node (lf 1941693) (lf 936830092259754004) (lf 1941693) (lf 1941693))) (node (node (lf 8043618171440365453450) (lf 1035922479140831276) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 532542) (lf 9150539935839179931724) (lf 532542) (lf 532542)) (node (lf 53332622901280) (lf 792721504474497032) (lf 53332622901280) (lf 53332622901280)) (node (lf 3277119) (lf 936849887898239002) (lf 3277119) (lf 3277119)))) (node (node (node (lf 873787397950750852) (lf 918834388870463542) (lf 101166882275366) (lf 873787397950750852)) (node (lf 12013854883) (lf 1035944469373550644) (lf 12013854883) (lf 12013854883)) (node (lf 50033081294923) (lf 1130525561656688652) (lf 50033081294923) (lf 50033081294923)) (node (lf 860233) (lf 6272586616372495335436) (lf 860233) (lf 860233))) (node (node (lf 253969) (lf 1117019160754192486) (lf 130853695766616) (lf 253969)) (node (lf 103915728511141) (lf 8486511180285328752694) (lf 103915728511141) (lf 103915728511141)) (node (lf 6510223439) (lf 134702523777060) (lf 6510223439) (lf 6510223439)) (node (lf 1859763) (lf 5682272796012252938260) (lf 1859763) (lf 1859763))) (node (node (lf 117108525670533) (lf 8265096193911231774748) (lf 117108525670533) (lf 117108525670533)) (node (lf 9076653869361651925142) (lf 1026937269984591936) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 52232909905995) (lf 1130534361507938372) (lf 52232909905995) (lf 52232909905995)) (node (lf 3260675) (lf 828752501456273430) (lf 3260675) (lf 3260675))) (node (node (lf 103914386186389) (lf 9150503889449974857772) (lf 103914386186389) (lf 103914386186389)) (node (lf 1859779) (lf 8412697198885266473044) (lf 1859779) (lf 1859779)) (node (lf 6913040483) (lf 747672310840082440) (lf 6913040483) (lf 6913040483)) (node (lf 3260753) (lf 7010501426313609642016) (lf 3260753) (lf 3260753)))) (node (node (node (lf 10000375941) (lf 102263910383674) (lf 882796792335859750) (lf 10000375941)) (node (lf 1026915284114751620) (lf 1117019159478976564) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 981897982156300426) (lf 1103509461987557396) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 60480320782378) (lf 7674566187574735667212) (lf 60480320782378) (lf 60480320782378))) (node (node (lf 1695919) (lf 954848888547082268) (lf 1071971072872398928) (lf 1695919)) (node (lf 4228243495) (lf 102261695447098) (lf 4228243495) (lf 4228243495)) (node (lf 1008921229187940496) (lf 1130514568285077542) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 2023655) (lf 6272613642368306118676) (lf 2023655) (lf 2023655))) (node (node (lf 12416376981) (lf 1116978477548781596) (lf 12416376981) (lf 12416376981)) (node (lf 105015911276699) (lf 126450951569472) (lf 105015911276699) (lf 105015911276699)) (node (lf 9224362949183415074970) (lf 5460866824533992112136) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3260687) (lf 7674728322658879438870) (lf 3260687) (lf 3260687))) (node (node (lf 4228128799) (lf 9150611975841031946284) (lf 4228128799) (lf 4228128799)) (node (lf 125907571876035) (lf 9150593986731289870426) (lf 125907571876035) (lf 125907571876035)) (node (lf 57181383442468) (lf 1044936277747367944) (lf 57181383442468) (lf 57181383442468)) (node (lf 3187075) (lf 101165807894560) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1138699) (lf 1008916274136809483) (lf 1044936280029069354) (lf 1138699)) (node (lf 1035927981531652258) (lf 1008906378532094006) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 121510062301381) (lf 1130534358420930582) (lf 121510062301381) (lf 121510062301381)) (node (lf 16040902862) (lf 765688908372852748) (lf 16040902862) (lf 16040902862))) (node (node (lf 11879587985) (lf 819740901202378780) (lf 1071961172301512766) (lf 11879587985)) (node (lf 11879694480) (lf 8412670162993851039802) (lf 11879694480) (lf 11879694480)) (node (lf 1744981) (lf 138001864065092) (lf 1744981) (lf 1744981)) (node (lf 1121531563521933496) (lf 936845489449074708) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 50029725442067) (lf 8486322023603420708908) (lf 50029725442067) (lf 50029725442067)) (node (lf 35738356211759) (lf 8412697192288196706376) (lf 35738356211759) (lf 35738356211759)) (node (lf 6376087631) (lf 7010429355525432049672) (lf 6376087631) (lf 6376087631)) (node (lf 3277083) (lf 7231844337501482516506) (lf 3277083) (lf 3277083))) (node (node (lf 14966579351) (lf 981886979388424244) (lf 14966579351) (lf 14966579351)) (node (lf 8412670170696942895236) (lf 1130480481410842632) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 61029942616103) (lf 8560226073697495678984) (lf 61029942616103) (lf 61029942616103)) (node (lf 85769020735499) (lf 8781587015776552484896) (lf 85769020735499) (lf 85769020735499))))) (node (node (node (node (lf 548899) (lf 123154631229492) (lf 855774095059959844) (lf 548899)) (node (lf 2617548835) (lf 109958276907060) (lf 2617548835) (lf 2617548835)) (node (lf 57730333745161) (lf 1130484879725854732) (lf 57730333745161) (lf 57730333745161)) (node (lf 8121032807) (lf 8781316788803793485836) (lf 8121032807) (lf 8121032807))) (node (node (lf 112711552868493) (lf 1026943869671735392) (lf 1071961176730878014) (lf 112711552868493)) (node (lf 1417261) (lf 8043735279319965663286) (lf 1417261) (lf 1417261)) (node (lf 14027448523) (lf 1130507970812559392) (lf 14027448523) (lf 14027448523)) (node (lf 2056437) (lf 8191237151226128269324) (lf 2056437) (lf 2056437))) (node (node (lf 29139004465157) (lf 1116978477548437532) (lf 1071971067906162768) (lf 29139004465157)) (node (lf 531454995955236886) (lf 1026930672914726976) (lf 531454995955236886) (lf 531454995955236886)) (node (lf 2023575) (lf 138004682702958) (lf 2023575) (lf 2023575)) (node (lf 7986864191) (lf 1044916484390453268) (lf 7986864191) (lf 7986864191))) (node (node (lf 18143888236557) (lf 7822320301741961707564) (lf 18143888236557) (lf 18143888236557)) (node (lf 532512) (lf 981896876067078220) (lf 532512) (lf 532512)) (node (lf 141302345490641) (lf 720650713075810312) (lf 141302345490641) (lf 141302345490641)) (node (lf 3195205) (lf 8191210137324945391642) (lf 3195205) (lf 3195205)))) (node (node (node (lf 2483101701) (lf 1026920779927552054) (lf 1044931881714122790) (lf 2483101701)) (node (lf 8338730055520019054755) (lf 1026940568519524404) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 58829979639883) (lf 1130491477332590612) (lf 58829979639883) (lf 58829979639883)) (node (lf 136904835915977) (lf 7453178237092054122508) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 647199) (lf 774704901304713244) (lf 936853188446388286) (lf 647199)) (node (lf 103915460010125) (lf 1026920777712959542) (lf 103915460010125) (lf 103915460010125)) (node (lf 6510223433) (lf 1130514568150859812) (lf 6510223433) (lf 6510223433)) (node (lf 2007269) (lf 8559964871516177481748) (lf 2007269) (lf 2007269))) (node (node (lf 1252017190627065862) (lf 8265123215508996046876) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 16711622839) (lf 1008926169741606976) (lf 16711622839) (lf 16711622839)) (node (lf 51683154083866) (lf 1130531063375659082) (lf 51683154083866) (lf 51683154083866)) (node (lf 3211529) (lf 792727002972241942) (lf 3211529) (lf 3211529))) (node (node (lf 121506840682637) (lf 8486457131592242069548) (lf 121506840682637) (lf 121506840682637)) (node (lf 42336097181763) (lf 8412724220483030745172) (lf 42336097181763) (lf 42336097181763)) (node (lf 6913024035) (lf 101166882029576) (lf 6913024035) (lf 6913024035)) (node (lf 3227993) (lf 8191093047033168429088) (lf 3227993) (lf 3227993)))) (node (node (node (lf 13221666949) (lf 112159514787904) (lf 1044926379995103270) (lf 13221666949)) (node (lf 3691372583) (lf 7527109351664846848054) (lf 3691372583) (lf 3691372583)) (node (lf 44535388921869) (lf 1130491477466808342) (lf 44535388921869) (lf 44535388921869)) (node (lf 15906480301) (lf 738667310608580620) (lf 15906480301) (lf 15906480301))) (node (node (lf 2214731789) (lf 1035913683047710748) (lf 7674728344649111994430) (lf 2214731789)) (node (lf 11879702695) (lf 8043681238323460374586) (lf 11879702695) (lf 11879702695)) (node (lf 5704933395) (lf 1130534359494672422) (lf 5704933395) (lf 5704933395)) (node (lf 66528440295513) (lf 7674566191972782178324) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 10805747849) (lf 918828887084269612) (lf 10805747849) (lf 10805747849)) (node (lf 9224227824150620029082) (lf 8043699260418551283784) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 14832853197) (lf 6051162634893771505672) (lf 14832853197) (lf 14832853197)) (node (lf 3227925) (lf 7674755344256643710998) (lf 3227925) (lf 3227925))) (node (node (lf 6375596059) (lf 100059853537332) (lf 6375596059) (lf 6375596059)) (node (lf 117111747322053) (lf 9150621008329054142554) (lf 117111747322053) (lf 117111747322053)) (node (lf 128108474425509) (lf 8781505937789120135176) (lf 128108474425509) (lf 128108474425509)) (node (lf 819740903416971292) (lf 8191210140623480274976) (lf 819740903416971292) (lf 819740903416971292)))) (node (node (node (lf 614411) (lf 1008918473160097803) (lf 936842186887659562) (lf 614411)) (node (lf 7046733833) (lf 1116992771199598646) (lf 7046733833) (lf 7046733833)) (node (lf 130306155323533) (lf 1130494776270176282) (lf 130306155323533) (lf 130306155323533)) (node (lf 131407076245678) (lf 855780695619387404) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1204243) (lf 7527109337371195686940) (lf 8560199085085080240196) (lf 1204243)) (node (lf 3959857203) (lf 8265123232001670463546) (lf 3959857203) (lf 3959857203)) (node (lf 48384216547348) (lf 16443113560) (lf 48384216547348) (lf 48384216547348)) (node (lf 2105595) (lf 101165002588180) (lf 2105595) (lf 2105595))) (node (node (lf 85232590831888008332066826) (lf 7379535393577343860780) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 4228341815) (lf 8412724213885960978504) (lf 4228341815) (lf 4228341815)) (node (lf 123710025195679) (lf 7674521149379438624776) (lf 123710025195679) (lf 123710025195679)) (node (lf 3277089) (lf 8781370839695903424538) (lf 3277089) (lf 3277089))) (node (node (lf 53330676293663) (lf 1116994970222805044) (lf 53330676293663) (lf 53330676293663)) (node (lf 15503794371) (lf 1130493675550572552) (lf 15503794371) (lf 15503794371)) (node (lf 131407277777063) (lf 8781695088973470040072) (lf 131407277777063) (lf 131407277777063)) (node (lf 94561490010123) (lf 828753601907441700) (lf 94561490010123) (lf 94561490010123))))) (node (node (node (node (lf 1335429) (lf 136347495333899) (lf 936838888352776228) (lf 1335429)) (node (lf 6644097059) (lf 1008918473160097844) (lf 6644097059) (lf 6644097059)) (node (lf 15638077641) (lf 1130491476795719692) (lf 15638077641) (lf 15638077641)) (node (lf 8121032807) (lf 792716007184711692) (lf 8121032807) (lf 8121032807))) (node (node (lf 112711552966797) (lf 1117015860944044043) (lf 111062486286410) (lf 112711552966797)) (node (lf 24741830492172) (lf 954863183674900534) (lf 24741830492172) (lf 24741830492172)) (node (lf 1695947) (lf 1130517866417356832) (lf 1695947) (lf 1695947)) (node (lf 2056439) (lf 8781559983183671934988) (lf 2056439) (lf 2056439))) (node (node (lf 10182981059645553156114) (lf 8412616103305648078876) (lf 1044957166320730200) (lf 10182981059645553156114)) (node (lf 105015777091735) (lf 954875276826345536) (lf 105015777091735) (lf 105015777091735)) (node (lf 66526426865737) (lf 138001460691006) (lf 66526426865737) (lf 66526426865737)) (node (lf 7919616062) (lf 5903651740395191353366) (lf 7919616062) (lf 7919616062))) (node (node (lf 17594132414484) (lf 8486403088396713525292) (lf 17594132414484) (lf 17594132414484)) (node (lf 5570650179) (lf 1008918473831350348) (lf 5570650179) (lf 5570650179)) (node (lf 141302345375905) (lf 7674584199774221926408) (lf 141302345375905) (lf 141302345375905)) (node (lf 3162443) (lf 909811793030365210) (lf 3162443) (lf 3162443)))) (node (node (node (lf 4630618117) (lf 102258876825611) (lf 936849888703545382) (lf 4630618117)) (node (lf 3557138469) (lf 1026943867054456884) (lf 3557138469) (lf 3557138469)) (node (lf 99740291233317385855918090) (lf 134701986775060) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 128108541542600) (lf 8559982881516640485388) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 1302673) (lf 8412490002516081475612) (lf 936856486981271620) (lf 1302673)) (node (lf 8707655931444491223180) (lf 1116992771199942710) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 123709085556937) (lf 1103509463061299236) (lf 123709085556937) (lf 123709085556937)) (node (lf 8121147495) (lf 828747003763834900) (lf 8121147495) (lf 8121147495))) (node (node (lf 12282159251) (lf 8412724189696705167388) (lf 12282159251) (lf 12282159251)) (node (lf 34638576050203) (lf 1117012562409111616) (lf 34638576050203) (lf 34638576050203)) (node (lf 122610379350171) (lf 1130534362313244752) (lf 122610379350171) (lf 122610379350171)) (node (lf 3178765) (lf 1044931880640380950) (lf 3178765) (lf 3178765))) (node (node (lf 8117288054694580748428) (lf 981879283881033772) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 55531042054213) (lf 1026937270387376212) (lf 55531042054213) (lf 55531042054213)) (node (lf 15369789635) (lf 96766150770696) (lf 15369789635) (lf 15369789635)) (node (lf 3162463) (lf 747685504979615776) (lf 3162463) (lf 3162463)))) (node (node (node (lf 319495) (lf 123151745286155) (lf 882802295396925482) (lf 319495)) (node (lf 100617059360931) (lf 8412553067204515938358) (lf 100617059360931) (lf 100617059360931)) (node (lf 43985633099788) (lf 1130496975025029142) (lf 43985633099788) (lf 43985633099788)) (node (lf 909419) (lf 828753600296828940) (lf 909419) (lf 909419))) (node (node (lf 5436088337) (lf 819740898383806492) (lf 7674755366246876266558) (lf 5436088337)) (node (lf 12819226795) (lf 900822187169611834) (lf 12819226795) (lf 12819226795)) (node (lf 14698586323) (lf 1130514568553513002) (lf 14698586323) (lf 14698586323)) (node (lf 8121024600) (lf 8781370836397368541204) (lf 8121024600) (lf 8121024600))) (node (node (lf 828750302433935496) (lf 1035922479140732972) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 12685107373) (lf 9150503904843137646664) (lf 12685107373) (lf 12685107373)) (node (lf 15101304989) (lf 7231754255613330292744) (lf 15101304989) (lf 15101304989)) (node (lf 3211543) (lf 999881586957287446) (lf 3211543) (lf 3211543))) (node (node (lf 10805829787) (lf 981884780365135924) (lf 10805829787) (lf 10805829787)) (node (lf 125907571875973) (lf 9150612004428334268512) (lf 125907571875973) (lf 125907571875973)) (node (lf 128108474179749) (lf 8191237149027105013768) (lf 128108474179749) (lf 128108474179749)) (node (lf 85771235622940) (lf 882793493800976416) (lf 85771235622940) (lf 85771235622940)))) (node (node (node (lf 1663115) (lf 1117004867103031372) (lf 104465954111550) (lf 1663115)) (node (lf 58827831877675) (lf 8265042165009354391606) (lf 58827831877675) (lf 58827831877675)) (node (lf 8117504253868195217548) (lf 1130507970409906202) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 901224) (lf 882806691430170636) (lf 901224) (lf 901224))) (node (node (lf 10134659219) (lf 8412553052910864777244) (lf 8781587035567761784900) (lf 10134659219)) (node (lf 12282388627) (lf 8412724206189379584058) (lf 12282388627) (lf 12282388627)) (node (lf 121510330671253) (lf 138004279984232) (lf 121510330671253) (lf 121510330671253)) (node (lf 2105589) (lf 8560145015501272629268) (lf 2105589) (lf 2105589))) (node (node (lf 102814874558611) (lf 8412553061706957799468) (lf 102814874558611) (lf 102814874558611)) (node (lf 105015911309487) (lf 8486529204579442917448) (lf 105015911309487) (lf 105015911309487)) (node (lf 14967070879) (lf 792718205939564552) (lf 14967070879) (lf 14967070879)) (node (lf 3260711) (lf 7010510430214329516058) (lf 3260711) (lf 3260711))) (node (node (lf 10625612834976808796176) (lf 119852807749684) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 1892559) (lf 138000521560072) (lf 1892559) (lf 1892559)) (node (lf 131407143526567) (lf 6051198665889813790732) (lf 131407143526567) (lf 131407143526567)) (node (lf 900814492802809900) (lf 855780697230000164) (lf 900814492802809900) (lf 900814492802809900)))))) (node (node (node (node (node (lf 286725) (lf 94565113888779) (lf 1071953479344177188) (lf 286725)) (node (lf 15100813471) (lf 136347495432244) (lf 15100813471) (lf 15100813471)) (node (lf 44535120437257) (lf 1130514566271811592) (lf 44535120437257) (lf 44535120437257)) (node (lf 16577781927) (lf 7010429357724455305228) (lf 16577781927) (lf 16577781927))) (node (node (lf 42334217805837) (lf 1026940571136852058) (lf 127555698294888) (lf 42334217805837)) (node (lf 102816082665643) (lf 7822338321638029361206) (lf 102816082665643) (lf 102816082665643)) (node (lf 1695823) (lf 1130534358689366042) (lf 1695823) (lf 1695823)) (node (lf 974931) (lf 7231979437793722482700) (lf 974931) (lf 974931))) (node (node (lf 12013723795) (lf 918820090991345692) (lf 936859779073704010) (lf 12013723795)) (node (lf 3557179412) (lf 9150611983537613340730) (lf 3557179412) (lf 3557179412)) (node (lf 1098999269653250196) (lf 134703329247300) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 2007261) (lf 8191237155624174780436) (lf 2007261) (lf 2007261))) (node (node (lf 6862900449933387776138) (lf 954857684640202796) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 105015844126878) (lf 1117002666804592712) (lf 105015844126878) (lf 105015844126878)) (node (lf 53332689952801) (lf 693629115311538184) (lf 53332689952801) (lf 53332689952801)) (node (lf 3260715) (lf 855780696558911514) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1335443) (lf 100059853537291) (lf 1044925280483475492) (lf 1335443)) (node (lf 12013838499) (lf 981901273039798324) (lf 12013838499) (lf 12013838499)) (node (lf 128107132035209) (lf 1130507969470382092) (lf 128107132035209) (lf 128107132035209)) (node (lf 8121032805) (lf 8559964867118130970636) (lf 8121032805) (lf 8121032805))) (node (node (lf 7527046286980775231620) (lf 1117018061242564708) (lf 1044949474571255888) (lf 7527046286980775231620)) (node (lf 130304007577771) (lf 981884781439172662) (lf 130304007577771) (lf 130304007577771)) (node (lf 16040845519) (lf 1130496975964553252) (lf 16040845519) (lf 16040845519)) (node (lf 2056403) (lf 1044912086343942156) (lf 2056403) (lf 2056403))) (node (node (lf 10537312389) (lf 8412634117704157593628) (lf 10537312389) (lf 10537312389)) (node (lf 135802505322663) (lf 112157300195392) (lf 135802505322663) (lf 135802505322663)) (node (lf 1549304248956297288) (lf 1130514570298343492) (lf 1549304248956297288) (lf 1549304248956297288)) (node (lf 3187075) (lf 720658409657204758) (lf 3187075) (lf 3187075))) (node (node (lf 88521223397517) (lf 8412634126500250615852) (lf 88521223397517) (lf 88521223397517)) (node (lf 15235326147) (lf 9150621000632472748108) (lf 15235326147) (lf 15235326147)) (node (lf 1153045214564843680) (lf 7010510420318724866056) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3178833) (lf 1044919782925336602) (lf 3178833) (lf 3178833)))) (node (node (node (lf 10000343173) (lf 1035930178205564986) (lf 7231979452087373643814) (lf 10000343173)) (node (lf 125905692565637) (lf 125351439925300) (lf 125905692565637) (lf 125905692565637)) (node (lf 120410416439491) (lf 1130514567077117972) (lf 120410416439491) (lf 120410416439491)) (node (lf 61030076604459) (lf 828750301761896460) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1695883) (lf 85766202359836) (lf 114361558040656) (lf 1695883)) (node (lf 3154468903) (lf 1008908577555349562) (lf 3154468903) (lf 3154468903)) (node (lf 941365585509941392) (lf 134702523793446) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 16712130791) (lf 8781343814799604269076) (lf 16712130791) (lf 16712130791))) (node (node (lf 12282224791) (lf 9150611967044938924060) (lf 12282224791) (lf 12282224791)) (node (lf 32438948806682) (lf 1035953265466703936) (lf 32438948806682) (lf 32438948806682)) (node (lf 9224371956933029675210) (lf 1130534363252768862) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3162383) (lf 855766398478565398) (lf 3162383) (lf 3162383))) (node (node (lf 1302559) (lf 9150593961442522431532) (lf 1302559) (lf 1302559)) (node (lf 97926681115943859833552900) (lf 8412724223781565628506) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1876069) (lf 936849886690279432) (lf 1876069) (lf 1876069)) (node (lf 3342687) (lf 1044931881311469600) (lf 3342687) (lf 3342687)))) (node (node (node (lf 13490004101) (lf 9329000512) (lf 855785095679164458) (lf 13490004101)) (node (lf 126455515504802) (lf 918834384642506806) (lf 126455515504802) (lf 126455515504802)) (node (lf 112713566560397) (lf 1130517865746268182) (lf 112713566560397) (lf 112713566560397)) (node (lf 61030076833871) (lf 828755799320117260) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 10805715081) (lf 8264961085922410414108) (lf 8781587032269226901566) (lf 10805715081)) (node (lf 97318457409680) (lf 9150503897146556252218) (lf 97318457409680) (lf 97318457409680)) (node (lf 1728659) (lf 16443179184) (lf 1728659) (lf 1728659)) (node (lf 1153058410315284712) (lf 7010510426915794632724) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 101165808386184) (lf 7527091331768779194412) (lf 101165808386184) (lf 101165808386184)) (node (lf 35738356244535) (lf 954873079279550536) (lf 35738356244535) (lf 35738356244535)) (node (lf 1826911) (lf 5682263782215928414216) (lf 1826911) (lf 1826911)) (node (lf 3162395) (lf 6272613645666841002010) (lf 3162395) (lf 3162395))) (node (node (lf 12819095707) (lf 1116992771199516724) (lf 12819095707) (lf 12819095707)) (node (lf 8412670172896167502018) (lf 9150621013826612281444) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 9003074083391570215076) (lf 8560199052099731406856) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 1008892087766876188) (lf 936836689329520672) (lf 1008892087766876188) (lf 1008892087766876188))))) (node (node (node (node (lf 286731) (lf 4295393291) (lf 101166076330020) (lf 286731)) (node (lf 15100813457) (lf 1008916274136809524) (lf 15100813457) (lf 15100813457)) (node (lf 57730333810761) (lf 1130531058946473992) (lf 57730333810761) (lf 57730333810761)) (node (lf 66527500755045) (lf 666609716570521612) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 81000834017453136196747268) (lf 1117012562409111559) (lf 104465416519742) (lf 81000834017453136196747268)) (node (lf 837765199746654346) (lf 8486421108292781178934) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 6375989323) (lf 1130496975696117792) (lf 6375989323) (lf 6375989323)) (node (lf 679987) (lf 8560145011103226118156) (lf 679987) (lf 679987))) (node (node (lf 1220629) (lf 1026906483658850332) (lf 1044946171204403274) (lf 1220629)) (node (lf 34638307581975) (lf 954873077803057216) (lf 34638307581975) (lf 34638307581975)) (node (lf 2023647) (lf 134705074077790) (lf 2023647) (lf 2023647)) (node (lf 1810621) (lf 8191291198819703324692) (lf 1810621) (lf 1810621))) (node (node (lf 8043618172539877081226) (lf 94565114052652) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 4362584096) (lf 8265123241897275113548) (lf 4362584096) (lf 4362584096)) (node (lf 53332622835744) (lf 828750301493461000) (lf 53332622835744) (lf 53332622835744)) (node (lf 3309887) (lf 101165405241370) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1089541) (lf 954863185889493046) (lf 855780697364217894) (lf 1089541)) (node (lf 15235080355) (lf 116555346772020) (lf 15235080355) (lf 15235080355)) (node (lf 58829174317131) (lf 1103509461450686476) (lf 58829174317131) (lf 58829174317131)) (node (lf 8121032777) (lf 828747003226963980) (lf 8121032777) (lf 8121032777))) (node (node (lf 385041) (lf 136347495776263) (lf 1044957171152650334) (lf 385041)) (node (lf 97318390243469) (lf 1008906379203444790) (lf 97318390243469) (lf 97318390243469)) (node (lf 53331750395977) (lf 138001058660388) (lf 53331750395977) (lf 53331750395977)) (node (lf 1728691) (lf 7010438369321756573716) (lf 1728691) (lf 1728691))) (node (node (lf 954848892909928580) (lf 8412670146501176623132) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 9076626847213796245654) (lf 1035944469373550656) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 52232909840411) (lf 1130517869235929162) (lf 52232909840411) (lf 52232909840411)) (node (lf 3293443) (lf 738672808166719510) (lf 3293443) (lf 3293443))) (node (node (lf 121506572230805) (lf 8043735273822407524396) (lf 121506572230805) (lf 121506572230805)) (node (lf 14161633475) (lf 8486484175180238897236) (lf 14161633475) (lf 14161633475)) (node (lf 7181475939) (lf 8781397851398063046664) (lf 7181475939) (lf 7181475939)) (node (lf 3342673) (lf 7453223284083444187168) (lf 3342673) (lf 3342673)))) (node (node (node (lf 11074117765) (lf 1116994971498381370) (lf 936839987864404006) (lf 11074117765)) (node (lf 125355399856260) (lf 136347495776308) (lf 125355399856260) (lf 125355399856260)) (node (lf 981897982089117834) (lf 1130531059751780372) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 58830449360938) (lf 720652912099065868) (lf 58830449360938) (lf 58830449360938))) (node (node (lf 927837191354318986) (lf 981870486713958428) (lf 130854232637528) (lf 927837191354318986)) (node (lf 7449468967) (lf 1116994970222854202) (lf 7449468967) (lf 7449468967)) (node (lf 1728595) (lf 1130517866820010022) (lf 1728595) (lf 1728595)) (node (lf 16577781943) (lf 828750302298767380) (lf 16577781943) (lf 16577781943))) (node (node (lf 10805764233) (lf 819749693805723692) (lf 10805764233) (lf 10805764233)) (node (lf 105015911211163) (lf 1117019159478976576) (lf 105015911211163) (lf 105015911211163)) (node (lf 9224371956382669815962) (lf 5534653800828964536328) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3293455) (lf 882787996242837526) (lf 3293455) (lf 3293455))) (node (node (lf 6375612447) (lf 9150620983040286703660) (lf 6375612447) (lf 6375612447)) (node (lf 117111747289283) (lf 1026940568922259546) (lf 117111747289283) (lf 117111747289283)) (node (lf 55531914428452) (lf 7231979435594699227144) (lf 55531914428452) (lf 55531914428452)) (node (lf 3219847) (lf 7231979448788838760480) (lf 3219847) (lf 3219847)))) (node (node (node (lf 106507) (lf 1035937874786959432) (lf 7674728333653995716650) (lf 106507)) (node (lf 2617548809) (lf 1026920777310011446) (lf 2617548809) (lf 2617548809)) (node (lf 130306155323589) (lf 1103469879971020826) (lf 130306155323589) (lf 130306155323589)) (node (lf 16040902830) (lf 8191120057635816423436) (lf 16040902830) (lf 16040902830))) (node (node (lf 14027071633) (lf 9150404801462079504412) (lf 8781695118660283990078) (lf 14027071633)) (node (lf 11879678096) (lf 8486457139288823463994) (lf 11879678096) (lf 11879678096)) (node (lf 48933972369429) (lf 138002266718282) (lf 48933972369429) (lf 48933972369429)) (node (lf 1153058410180968632) (lf 96766956077076) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 50031738724379) (lf 819749697295401004) (lf 50031738724379) (lf 50031738724379)) (node (lf 4362592311) (lf 8486484168583169130568) (lf 4362592311) (lf 4362592311)) (node (lf 12913153249393756454942) (lf 7674512142180183867400) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3178785) (lf 7674566195271317061658) (lf 3178785) (lf 3178785))) (node (node (lf 14966841503) (lf 1008908577555300404) (lf 14966841503) (lf 14966841503)) (node (lf 8412670172895966150788) (lf 1130485978969063432) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 4353927054535982596134) (lf 1044909887320686600) (lf 4353927054535982596134) (lf 4353927054535982596134)) (node (lf 85771235967004) (lf 1044923081460219936) (lf 85771235967004) (lf 85771235967004))))) (node (node (node (node (lf 77978150488493595035746308) (lf 125351036878859) (lf 8191210142822503530532) (lf 77978150488493595035746308)) (node (lf 2885984291) (lf 1117002666804314164) (lf 2885984291) (lf 2885984291)) (node (lf 14027399365) (lf 1103466580496564236) (lf 14027399365) (lf 14027399365)) (node (lf 7047274569) (lf 5682272791614206427148) (lf 7047274569) (lf 7047274569))) (node (node (lf 95118293049477) (lf 1035951068926492768) (lf 936856486444400708) (lf 95118293049477)) (node (lf 24741897609229) (lf 8265096208204882935862) (lf 24741897609229) (lf 24741897609229)) (node (lf 1712335) (lf 1103489671583268896) (lf 1712335) (lf 1712335)) (node (lf 2007267) (lf 8560172032700990390284) (lf 2007267) (lf 2007267))) (node (node (lf 46732801187861) (lf 7527172387765978988572) (lf 8560289163674697580624) (lf 46732801187861)) (node (lf 105015777091763) (lf 1035937872303685696) (lf 105015777091763) (lf 105015777091763)) (node (lf 135254830104726) (lf 1130511271360757822) (lf 135254830104726) (lf 135254830104726)) (node (lf 7449862207) (lf 1071938082557329428) (lf 7449862207) (lf 7449862207))) (node (node (lf 15944730714125) (lf 8043681230626878980140) (lf 15944730714125) (lf 15944730714125)) (node (lf 1597507) (lf 9150566957436944203852) (lf 1597507) (lf 1597507)) (node (lf 123710025113761) (lf 8560009900915381501960) (lf 123710025113761) (lf 123710025113761)) (node (lf 3227973) (lf 7674728324857902694426) (lf 3227973) (lf 3227973)))) (node (node (node (lf 4630585349) (lf 1035927979182309430) (lf 855785095410728998) (lf 4630585349)) (node (lf 1351717) (lf 1035947767908483124) (lf 1351717) (lf 1351717)) (node (lf 58829979607107) (lf 1103472078591655956) (lf 58829979607107) (lf 58829979607107)) (node (lf 136904835899593) (lf 7674539165976971395084) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 647215) (lf 6715389547731715719196) (lf 104465953390654) (lf 647215)) (node (lf 130303739076749) (lf 9150611981338590085174) (lf 130303739076749) (lf 130303739076749)) (node (lf 101553310987325458780586000) (lf 1103496268921569316) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2007253) (lf 6051225691885624573972) (lf 2007253) (lf 2007253))) (node (node (lf 1252030384766599174) (lf 8486484144393913319452) (lf 1252030384766599174) (lf 1252030384766599174)) (node (lf 16644513974) (lf 1026940568519524416) (lf 16644513974) (lf 16644513974)) (node (lf 51683154018330) (lf 1130534361910591562) (lf 51683154018330) (lf 51683154018330)) (node (lf 3227913) (lf 765694405930991638) (lf 3227913) (lf 3227913))) (node (node (lf 103914386137229) (lf 954857686116761644) (lf 103914386137229) (lf 103914386137229)) (node (lf 46734143692867) (lf 8486511196778003169364) (lf 46734143692867) (lf 46734143692867)) (node (lf 7181459523) (lf 855780695350951944) (lf 7181459523) (lf 7181459523)) (node (lf 3277145) (lf 792724804620042272) (lf 3277145) (lf 3277145)))) (node (node (node (lf 13221798021) (lf 116557561364544) (lf 8781695105466144456742) (lf 13221798021)) (node (lf 6912598055) (lf 7822257256844736544822) (lf 6912598055) (lf 6912598055)) (node (lf 42336231399437) (lf 1103472078725873686) (lf 42336231399437) (lf 42336231399437)) (node (lf 130307430383788) (lf 8560027917512914272268) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 5435957261) (lf 85769020932124) (lf 882809986475393086) (lf 5435957261)) (node (lf 12819243183) (lf 8265042167208377647162) (lf 12819243183) (lf 12819243183)) (node (lf 6107586627) (lf 138000521838634) (lf 6107586627) (lf 6107586627)) (node (lf 66528373178456) (lf 720657310145576980) (lf 66528373178456) (lf 66528373178456))) (node (node (lf 12416458901) (lf 954857684640104492) (lf 12416458901) (lf 12416458901)) (node (lf 9224227824150619963546) (lf 8265060189303468556360) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 14832853149) (lf 6124949611188743929864) (lf 14832853149) (lf 14832853149)) (node (lf 3277077) (lf 909809594007109654) (lf 3277077) (lf 3277077))) (node (node (lf 4228112407) (lf 900819985864507444) (lf 4228112407) (lf 4228112407)) (node (lf 125907840344261) (lf 1117012562409242714) (lf 125907840344261) (lf 125907840344261)) (node (lf 125909316706469) (lf 7453367386077380771848) (lf 125909316706469) (lf 125909316706469)) (node (lf 837755296490422283) (lf 8560145022098342395936) (lf 837755296490422283) (lf 837755296490422283)))) (node (node (node (lf 1155211) (lf 1026932874555457612) (lf 8191291210914331230250) (lf 1155211)) (node (lf 6979633188) (lf 7527172402059630149686) (lf 6979633188) (lf 6979633188)) (node (lf 121509793800333) (lf 1130496975293464602) (lf 121509793800333) (lf 121509793800333)) (node (lf 131407076245678) (lf 96766419206156) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1543675923) (lf 7822257242551085383708) (lf 936856480538820676) (lf 1543675923)) (node (lf 3959873587) (lf 8412697184591615311930) (lf 3959873587) (lf 3959873587)) (node (lf 46734747664404) (lf 16845766744) (lf 46734747664404) (lf 46734747664404)) (node (lf 2056429) (lf 7231979442191768993812) (lf 2056429) (lf 2056429))) (node (node (lf 85232590957989897477251082) (lf 7822257251347178405932) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 4228309039) (lf 8486511190180933402696) (lf 4228309039) (lf 4228309039)) (node (lf 15101321423) (lf 675614716802023432) (lf 15101321423) (lf 15101321423)) (node (lf 3326241) (lf 792723704705744922) (lf 3326241) (lf 3326241))) (node (node (lf 35736342732817) (lf 109955995140148) (lf 35736342732817) (lf 35736342732817)) (node (lf 1695945) (lf 1130494775062216712) (lf 1695945) (lf 1695945)) (node (lf 16577798375) (lf 5534689831825006821388) (lf 16577798375) (lf 16577798375)) (node (lf 819749693805658123) (lf 7674593222366639472676) (lf 819749693805658123) (lf 819749693805658123))))) (node (node (node (node (lf 1597573) (lf 136348770959412) (lf 8191291207615796346916) (lf 1597573)) (node (lf 3422904355) (lf 1026932871938015284) (lf 3422904355) (lf 3422904355)) (node (lf 14027399305) (lf 1103472078054785036) (lf 14027399305) (lf 14027399305)) (node (lf 7047274569) (lf 7231799293808627335180) (lf 7047274569) (lf 7047274569))) (node (node (lf 6346382602072256233604) (lf 125351439925259) (lf 1044946176036372554) (lf 6346382602072256233604)) (node (lf 3020193804) (lf 9150539923744552026166) (lf 3020193804) (lf 3020193804)) (node (lf 14966972619) (lf 1130525562998865952) (lf 14966972619) (lf 14966972619)) (node (lf 2023651) (lf 936825694213242892) (lf 2023651) (lf 2023651))) (node (node (lf 10182981059645083369476) (lf 8486403079600620503068) (lf 1071984262045827160) (lf 10182981059645083369476)) (node (lf 101717107859607) (lf 981896874993221696) (lf 101717107859607) (lf 101717107859607)) (node (lf 66526963769417) (lf 1130525565012131902) (lf 66526963769417) (lf 66526963769417)) (node (lf 7382745150) (lf 7010456384819777716246) (lf 7382745150) (lf 7382745150))) (node (node (lf 17594132414476) (lf 900814490588217388) (lf 17594132414476) (lf 17594132414476)) (node (lf 6644392003) (lf 9150593979034708475980) (lf 6644392003) (lf 6644392003)) (node (lf 1153045214564942032) (lf 8560027915313891016712) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3195211) (lf 936833390794637338) (lf 3195211) (lf 3195211)))) (node (node (node (lf 2483200005) (lf 102263910039610) (lf 101166210547750) (lf 2483200005)) (node (lf 6778363941) (lf 1035951066443415604) (lf 6778363941) (lf 6778363941)) (node (lf 99740291233317385788735498) (lf 138000521658388) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1117020816129425608) (lf 8781343810401557757964) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 1433745) (lf 774704904928591900) (lf 107764488273988) (lf 1433745)) (node (lf 8707709976289488486540) (lf 900822184887844922) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 114912724066449) (lf 1130534359360454692) (lf 114912724066449) (lf 114912724066449)) (node (lf 8121147447) (lf 7010456383720266088468) (lf 8121147447) (lf 8121147447))) (node (node (lf 1237139) (lf 8486511165991677591580) (lf 1237139) (lf 1237139)) (node (lf 32439015923739) (lf 1026943867054456896) (lf 32439015923739) (lf 32439015923739)) (node (lf 121510733373595) (lf 138003608223832) (lf 121510733373595) (lf 121510733373595)) (node (lf 3195149) (lf 1071953478404653078) (lf 3195149) (lf 3195149))) (node (node (lf 8117414157133615939732) (lf 9150566939844758159404) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 55531042086981) (lf 9150611997831264501844) (lf 55531042086981) (lf 55531042086981)) (node (lf 15369789603) (lf 1044931879700856840) (lf 15369789603) (lf 15369789603)) (node (lf 3211615) (lf 765699903489130528) (lf 3211615) (lf 3211615)))) (node (node (node (lf 1122313) (lf 123154631229504) (lf 936845490925469738) (lf 1122313)) (node (lf 127005338427555) (lf 8486340043499488362550) (lf 127005338427555) (lf 127005338427555)) (node (lf 42336164282380) (lf 138000521674774) (lf 42336164282380) (lf 42336164282380)) (node (lf 7449960527) (lf 7010510422517748121612) (lf 7449960527) (lf 7449960527))) (node (node (lf 9731940489) (lf 7379517370382741323804) (lf 909831584239665214) (lf 9731940489)) (node (lf 16040452267) (lf 9150485882748046737466) (lf 16040452267) (lf 16040452267)) (node (lf 14295916739) (lf 1130517867088445482) (lf 14295916739) (lf 14295916739)) (node (lf 141303956300009) (lf 7674584206371291693076) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 87970997764232) (lf 1116987273641361452) (lf 87970997764232) (lf 87970997764232)) (node (lf 12685107357) (lf 8043735289215570313288) (lf 12685107357) (lf 12685107357)) (node (lf 14832804045) (lf 7453115184498247565320) (lf 14832804045) (lf 14832804045)) (node (lf 3227927) (lf 1044917583902081046) (lf 3227927) (lf 3227927))) (node (node (lf 10805829783) (lf 1008906378532012084) (lf 10805829783) (lf 10805829783)) (node (lf 125908377247941) (lf 1035951066711900256) (lf 125908377247941) (lf 125908377247941)) (node (lf 130307497435301) (lf 8560172030501967134728) (lf 130307497435301) (lf 130307497435301)) (node (lf 918820090991050763) (lf 8191237162221244547104) (lf 918820090991050763) (lf 918820090991050763)))) (node (node (node (lf 1155085) (lf 1008922874092453972) (lf 111063023878218) (lf 1155085)) (node (lf 90067113590792198824411146) (lf 8412616117599299239990) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 8707800064226900869260) (lf 1130514567479771162) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 901200) (lf 909828289194442764) (lf 901200) (lf 901200))) (node (node (lf 10403094675) (lf 8486340029205837201436) (lf 999906875724726340) (lf 10403094675)) (node (lf 12550824099) (lf 8486511182484352008250) (lf 12550824099) (lf 12550824099)) (node (lf 1098999269653364932) (lf 134706147754094) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 2105581) (lf 8781505944386189901844) (lf 2105581) (lf 2105581))) (node (node (lf 120407060603027) (lf 837764095804915756) (lf 120407060603027) (lf 120407060603027)) (node (lf 105015911309471) (lf 1026930673317609544) (lf 105015911309471) (lf 105015911309471)) (node (lf 1008928926708908190) (lf 7010456377123196321800) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3309863) (lf 7674593216869081333786) (lf 3309863) (lf 3309863))) (node (node (lf 10625756950164884652048) (lf 123151745286196) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 126457663258818) (lf 134702523547656) (lf 126457663258818) (lf 126457663258818)) (node (lf 15504007335) (lf 6124985642184786214924) (lf 15504007335) (lf 15504007335)) (node (lf 954857684640038923) (lf 882802294994272292) (lf 954857684640038923) (lf 954857684640038923)))))) (node (node (node (node (node (lf 548869) (lf 94567328989228) (lf 855785095276511268) (lf 548869)) (node (lf 10805813393) (lf 918844280247222324) (lf 10805813393) (lf 10805813393)) (node (lf 57730333745221) (lf 1130517864806744072) (lf 57730333745221) (lf 57730333745221)) (node (lf 9076870068535266394278) (lf 7231790286609372577804) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 80999653353768227677749252) (lf 1035947770391609434) (lf 130854233178222) (lf 80999653353768227677749252)) (node (lf 102815948431523) (lf 8043699250522946633782) (lf 102815948431523) (lf 102815948431523)) (node (lf 5436465227) (lf 1103472079396962336) (lf 5436465227) (lf 5436465227)) (node (lf 974899) (lf 7453340366678639755276) (lf 974899) (lf 974899))) (node (node (lf 12013756563) (lf 954848888547180572) (lf 8191291228506517274698) (lf 12013756563)) (node (lf 29140413874196) (lf 1035930175990972474) (lf 29140413874196) (lf 29140413874196)) (node (lf 1827027) (lf 138002266783818) (lf 1827027) (lf 1827027)) (node (lf 2007229) (lf 8560172037099036901396) (lf 2007229) (lf 2007229))) (node (node (lf 8043492070650799079562) (lf 981879282807078956) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 105015575691422) (lf 8265096220299510841420) (lf 105015575691422) (lf 105015575691422)) (node (lf 53332287299617) (lf 8559982879317617229832) (lf 53332287299617) (lf 53332287299617)) (node (lf 3309867) (lf 96767358730266) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1597587) (lf 100064886784054) (lf 8781695104366632828964) (lf 1597587)) (node (lf 15235063971) (lf 1008922871206674484) (lf 15235063971) (lf 15235063971)) (node (lf 1044949476249731208) (lf 1130514566540247052) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 8121032777) (lf 6051225687487578062860) (lf 8121032777) (lf 8121032777))) (node (node (lf 139275) (lf 126450951569419) (lf 122057602613336) (lf 139275)) (node (lf 95119232770189) (lf 9150566945342316298294) (lf 95119232770189) (lf 95119232770189)) (node (lf 1712209) (lf 134701986906148) (lf 1712209) (lf 1712209)) (node (lf 2056371) (lf 8560289126291302236172) (lf 2056371) (lf 2056371))) (node (node (lf 14295474325) (lf 9150503880653881835548) (lf 14295474325) (lf 14295474325)) (node (lf 7010591510958326464662) (lf 981901273039798336) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12691900407449987481672) (lf 134703328460868) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 3195139) (lf 8191075027137100775446) (lf 3195139) (lf 3195139))) (node (node (lf 103914654638235) (lf 8486421102795223040044) (lf 103914654638235) (lf 103914654638235)) (node (lf 1663171) (lf 1117004865827848268) (lf 1663171) (lf 1663171)) (node (lf 1153045214430625952) (lf 7231871349203642138632) (lf 1153045214430625952) (lf 1153045214430625952)) (node (lf 3211601) (lf 8781695098869074690074) (lf 3211601) (lf 3211601)))) (node (node (node (lf 11074084997) (lf 102261695397895) (lf 7674701309857208188966) (lf 11074084997)) (node (lf 94569074278532) (lf 1117018059967332404) (lf 94569074278532) (lf 94569074278532)) (node (lf 8043708269824413548682) (lf 1130517865612050452) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 60480320979018) (lf 7010483400919983849484) (lf 60480320979018) (lf 60480320979018))) (node (node (lf 1433759) (lf 900805692213329948) (lf 999913478834339920) (lf 1433759)) (node (lf 4228243499) (lf 1026922976333267002) (lf 4228243499) (lf 4228243499)) (node (lf 1008921229322190992) (lf 138001058676774) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 2040055) (lf 6051252713483388846100) (lf 2040055) (lf 2040055))) (node (node (lf 10805764245) (lf 1035913683316555804) (lf 10805764245) (lf 10805764245)) (node (lf 105016045559963) (lf 125351439925312) (lf 105016045559963) (lf 105016045559963)) (node (lf 9224371956933029675162) (lf 1103512766159634536) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3211535) (lf 8191210135125922136086) (lf 3211535) (lf 3211535))) (node (node (lf 2214846491) (lf 8486529189186280128556) (lf 2214846491) (lf 2214846491)) (node (lf 97926681115943860034904068) (lf 8486511200076538052698) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 57731139018789) (lf 101164197281800) (lf 57731139018789) (lf 57731139018789)) (node (lf 3285391) (lf 1071953479075741728) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13490069641) (lf 136348770959424) (lf 936849888971980842) (lf 13490069641)) (node (lf 126456052375714) (lf 954863182198341686) (lf 126456052375714) (lf 126456052375714)) (node (lf 121509793849485) (lf 1130525562327777302) (lf 121509793849485) (lf 121509793849485)) (node (lf 7449960527) (lf 7010528436916257636364) (lf 7449960527) (lf 7449960527))) (node (node (lf 11879456905) (lf 8412535038512355262492) (lf 999903577189843006) (lf 11879456905)) (node (lf 11879694508) (lf 8043735281518988918842) (lf 11879694508) (lf 11879694508)) (node (lf 14698569923) (lf 16845832368) (lf 14698569923) (lf 14698569923)) (node (lf 9445854497302812360888) (lf 7674593213570546450452) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1269787) (lf 8264961094718503436332) (lf 1269787) (lf 1269787)) (node (lf 35738356244527) (lf 9150539933640156676168) (lf 35738356244527) (lf 35738356244527)) (node (lf 6510338139) (lf 5903624711100845686792) (lf 6510338139) (lf 6510338139)) (node (lf 3195163) (lf 828750302701420570) (lf 3195163) (lf 3195163))) (node (node (lf 14966579355) (lf 102258876825652) (lf 14966579355) (lf 14966579355)) (node (lf 7822338331541218279556) (lf 1117018059967381604) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 9003074085041038983332) (lf 936823495189987336) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 1026906486276390940) (lf 8191291205416773091360) (lf 1026906486276390940) (lf 1026906486276390940))))) (node (node (node (node (lf 286739) (lf 9328656436) (lf 1044936279626416164) (lf 286739)) (node (lf 1008894837821505680) (lf 1026930672914726964) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 48933703852041) (lf 1130534357481406472) (lf 48933703852041) (lf 48933703852041)) (node (lf 57731273498697) (lf 8191020978444014092300) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 95118293082253) (lf 1117012562409111563) (lf 999903582692819006) (lf 95118293082253)) (node (lf 837764100167843978) (lf 918834386655871030) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 7449731147) (lf 138000521756704) (lf 7449731147) (lf 7449731147)) (node (lf 64877763379250) (lf 7674728317161321299980) (lf 64877763379250) (lf 64877763379250))) (node (node (lf 29139004465171) (lf 1035913683047809052) (lf 999913472794493008) (lf 29139004465171)) (node (lf 531458844581576742) (lf 981894675969933376) (lf 531458844581576742) (lf 531458844581576742)) (node (lf 1826967) (lf 138003608961118) (lf 1826967) (lf 1826967)) (node (lf 9445858999802391134396) (lf 8560226080294565445652) (lf 9445858999802391134396) (lf 9445858999802391134396))) (node (node (lf 1286173) (lf 1116987273641459756) (lf 1286173) (lf 1286173)) (node (lf 4362584096) (lf 8412697194487219961932) (lf 4362584096) (lf 4362584096)) (node (lf 53332220182560) (lf 7010483398720960593928) (lf 53332220182560) (lf 53332220182560)) (node (lf 3350935) (lf 7674701303260138422298) (lf 3350935) (lf 3350935)))) (node (node (node (lf 872488965) (lf 981884783653765174) (lf 936845490657034278) (lf 872488965)) (node (lf 12013887651) (lf 1117009263874179124) (lf 12013887651) (lf 12013887651)) (node (lf 50032947060803) (lf 1130534357749841932) (lf 50032947060803) (lf 50032947060803)) (node (lf 136904835916005) (lf 7010456379322219577356) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 647185) (lf 136347495776267) (lf 1071984266475061352) (lf 647185)) (node (lf 130304007577765) (lf 9150593966940080570422) (lf 130304007577765) (lf 130304007577765)) (node (lf 5436448841) (lf 1130507971080994852) (lf 5436448841) (lf 5436448841)) (node (lf 9224480056518695862450) (lf 7674521155976508391444) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1237015) (lf 8486457122796149047324) (lf 1237015) (lf 1237015)) (node (lf 9076653869361651826838) (lf 116555346772032) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 50033349713947) (lf 138002265997386) (lf 50033349713947) (lf 50033349713947)) (node (lf 3318163) (lf 828753600967917590) (lf 3318163) (lf 3318163))) (node (node (lf 88521223348365) (lf 8265096202707324796972) (lf 88521223348365) (lf 88521223348365)) (node (lf 15235375299) (lf 981901274113589332) (lf 15235375299) (lf 15235375299)) (node (lf 6778806307) (lf 7231889363602151653384) (lf 6778806307) (lf 6778806307)) (node (lf 3178841) (lf 7674584212968361459744) (lf 3178841) (lf 3178841)))) (node (node (node (lf 13221601413) (lf 109960491499584) (lf 8191291208715307974694) (lf 13221601413)) (node (lf 125355869642884) (lf 837769590544482358) (lf 125355869642884) (lf 125355869642884)) (node (lf 1679437) (lf 1130534358286712852) (lf 1679437) (lf 1679437)) (node (lf 15906676941) (lf 6125057699778824273932) (lf 15906676941) (lf 15906676941))) (node (node (lf 1187857) (lf 1008892084880834588) (lf 1044957171689521246) (lf 1187857)) (node (lf 7449600047) (lf 7527172404258653405242) (lf 7449600047) (lf 7449600047)) (node (lf 6107603027) (lf 1130525563401519142) (lf 6107603027) (lf 6107603027)) (node (lf 2023607) (lf 7010483405318030360596) (lf 2023607) (lf 2023607))) (node (node (lf 12416458903) (lf 94562295382060) (lf 12416458903) (lf 12416458903)) (node (lf 102816351084699) (lf 136347495776320) (lf 102816351084699) (lf 102816351084699)) (node (lf 15101305051) (lf 5682227753418909384712) (lf 15101305051) (lf 15101305051)) (node (lf 3178773) (lf 8191237156723686408214) (lf 3178773) (lf 3178773))) (node (node (lf 2080595991) (lf 1116987273641803820) (lf 2080595991) (lf 2080595991)) (node (lf 125907840311491) (lf 9150612001129799385178) (lf 125907840311491) (lf 125907840311491)) (node (lf 57181383196708) (lf 7674701293364533772296) (lf 57181383196708) (lf 57181383196708)) (node (lf 9329000455) (lf 7674701306558673305632) (lf 9329000455) (lf 9329000455)))) (node (node (node (lf 221195) (lf 1117002668079775816) (lf 882798991359115306) (lf 221195)) (node (lf 7046750245) (lf 1035927976698970166) (lf 7046750245) (lf 7046750245)) (node (lf 114912724033677) (lf 1130491477735243802) (lf 114912724033677) (lf 114912724033677)) (node (lf 131407076245678) (lf 8560054939110678544396) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 14027202705) (lf 837755296893321244) (lf 7674755369545411149892) (lf 14027202705)) (node (lf 1466419) (lf 954865382698156090) (lf 1466419) (lf 1466419)) (node (lf 48933972254741) (lf 134704134488144) (lf 48933972254741) (lf 48933972254741)) (node (lf 2056411) (lf 1044931880506163220) (lf 2056411) (lf 2056411))) (node (node (lf 50031738707987) (lf 9150404810258172526636) (lf 50031738707987) (lf 50031738707987)) (node (lf 4362592303) (lf 981894677043822664) (lf 4362592303) (lf 4362592303)) (node (lf 15101321435) (lf 666607517547266056) (lf 15101321435) (lf 15101321435)) (node (lf 3211553) (lf 720660608680460314) (lf 3211553) (lf 3211553))) (node (node (lf 8191210140627843104918) (lf 1026922976333217844) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 8412670172896167501956) (lf 1130488177992351752) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 15638257891) (lf 1071931485487562760) (lf 15638257891) (lf 15638257891)) (node (lf 1116978477548142599) (lf 8560289137286418513952) (lf 1116978477548142599) (lf 1116978477548142599))))) (node (node (node (node (lf 1138821) (lf 7113965579) (lf 7674728330355460833316) (lf 1138821)) (node (lf 2886000675) (lf 954875276826345524) (lf 2886000675) (lf 2886000675)) (node (lf 15638012101) (lf 1130488178260787212) (lf 15638012101) (lf 15638012101)) (node (lf 860263) (lf 6051207673089068548108) (lf 860263) (lf 860263))) (node (node (lf 112710479093893) (lf 123152416636939) (lf 107763951403076) (lf 112710479093893)) (node (lf 3020242980) (lf 8412670160794827784246) (lf 3020242980) (lf 3020242980)) (node (lf 14966989007) (lf 1130511269347491872) (lf 14966989007) (lf 14966989007)) (node (lf 2007251) (lf 7674755338759085572108) (lf 2007251) (lf 2007251))) (node (node (lf 46732801122309) (lf 7822320292945868685340) (lf 8781650092559614853200) (lf 46732801122309)) (node (lf 101717107957927) (lf 109958276907072) (lf 101717107957927) (lf 101717107957927)) (node (lf 53332287332425) (lf 1130514569895690302) (lf 53332287332425) (lf 53332287332425)) (node (lf 7919747166) (lf 8560289130689348747284) (lf 7919747166) (lf 7919747166))) (node (node (lf 18143888187405) (lf 8265042159511796252716) (lf 18143888187405) (lf 18143888187405)) (node (lf 5033730115) (lf 8412724216084984234060) (lf 5033730115) (lf 5033730115)) (node (lf 141302345490593) (lf 792723703497785352) (lf 141302345490593) (lf 141302345490593)) (node (lf 3260741) (lf 8560172040397571784730) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1409392645) (lf 100064887128118) (lf 882806693175001126) (lf 1409392645)) (node (lf 29140078338083) (lf 119853881704500) (lf 29140078338083) (lf 29140078338083)) (node (lf 99739700883462732043010058) (lf 1130494775867523092) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1117020816129425608) (lf 693631314334793740) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 81605370723245044590002182) (lf 8043555121041219354652) (lf 1044939579503476798) (lf 81605370723245044590002182)) (node (lf 6936768500368374268044) (lf 1035927976967716918) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 114912858317001) (lf 134701180977188) (lf 114912858317001) (lf 114912858317001)) (node (lf 2023543) (lf 6125012668180596998164) (lf 2023543) (lf 2023543))) (node (node (lf 1252030385236402182) (lf 981870487788011548) (lf 1252030385236402182) (lf 1252030385236402182)) (node (lf 1531963) (lf 1035947767908483136) (lf 1531963) (lf 1531963)) (node (lf 50033282596890) (lf 1130525566220091472) (lf 50033282596890) (lf 50033282596890)) (node (lf 3260681) (lf 936845489583292438) (lf 3260681) (lf 3260681))) (node (node (lf 121506572181645) (lf 9150539918246993887276) (lf 121506572181645) (lf 121506572181645)) (node (lf 46734412161093) (lf 1008922871877861460) (lf 46734412161093) (lf 46734412161093)) (node (lf 7181459491) (lf 882802293115224072) (lf 7181459491) (lf 7181459491)) (node (lf 3293529) (lf 828753601639006240) (lf 3293529) (lf 3293529)))) (node (node (node (lf 73735) (lf 119852807749643) (lf 101166882308138) (lf 73735)) (node (lf 6912663591) (lf 8043618185729653817398) (lf 6912663591) (lf 6912663591)) (node (lf 44535388872717) (lf 1130493676490096662) (lf 44535388872717) (lf 44535388872717)) (node (lf 1957999) (lf 8781388846397831544844) (lf 1957999) (lf 1957999))) (node (node (lf 2214731785) (lf 1116978477548339228) (lf 8560172060188781084734) (lf 2214731785)) (node (lf 16040468655) (lf 8412616119798322495546) (lf 16040468655) (lf 16040468655)) (node (lf 6107586579) (lf 138001058709546) (lf 6107586579) (lf 6107586579)) (node (lf 8121139304) (lf 8191075026037589147668) (lf 8121139304) (lf 8121139304))) (node (node (lf 12416360585) (lf 981879282806980652) (lf 12416360585) (lf 12416360585)) (node (lf 9224218816401005428890) (lf 8486421118188385828936) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 15101305045) (lf 792710509358055432) (lf 15101305045) (lf 15101305045)) (node (lf 3326229) (lf 936831191771381782) (lf 3326229) (lf 3326229))) (node (node (lf 6375596055) (lf 918834384642424884) (lf 6375596055) (lf 6375596055)) (node (lf 125908377215173) (lf 8486529217773582450784) (lf 125908377215173) (lf 125908377215173)) (node (lf 130307766132933) (lf 7674728314962298044424) (lf 130307766132933) (lf 130307766132933)) (node (lf 837755301926486044) (lf 8781505950983259668512) (lf 837755301926486044) (lf 837755301926486044)))) (node (node (node (lf 1269899) (lf 1035940073810214988) (lf 999892582073565226) (lf 1269899)) (node (lf 6979616776) (lf 7822320307239519846454) (lf 6979616776) (lf 6979616776)) (node (lf 130305886822541) (lf 138000521707546) (lf 130305886822541) (lf 130305886822541)) (node (lf 7449944145) (lf 1044931879969292300) (lf 7449944145) (lf 7449944145))) (node (node (lf 1812111379) (lf 8043618171436002656284) (lf 8191291225207982391364) (lf 1812111379)) (node (lf 12550856883) (lf 981886980462428218) (lf 12550856883) (lf 12550856883)) (node (lf 48384216432660) (lf 138003608895582) (lf 48384216432660) (lf 48384216432660)) (node (lf 2056413) (lf 7674701299961603538964) (lf 2056413) (lf 2056413))) (node (node (lf 85232590957989897410068490) (lf 8043618180232095678508) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 4228309023) (lf 1008916274808094792) (lf 4228309023) (lf 4228309023)) (node (lf 15101321375) (lf 5903651732698609958920) (lf 15101321375) (lf 15101321375)) (node (lf 3211559) (lf 738675007189975066) (lf 3211559) (lf 3211559))) (node (node (lf 53330676293661) (lf 112155286831156) (lf 53330676293661) (lf 53330676293661)) (node (lf 1892553) (lf 1130496974085505032) (lf 1892553) (lf 1892553)) (node (lf 15638257831) (lf 5682263784414951669772) (lf 15638257831) (lf 15638257831)) (node (lf 837764092583575563) (lf 8781397866791225835556) (lf 837764092583575563) (lf 837764092583575563))))) (node (node (node (node (lf 1204363) (lf 837769590141796359) (lf 8560226089090658467876) (lf 1204363)) (node (lf 6644129827) (lf 1035940071326974004) (lf 6644129827) (lf 6644129827)) (node (lf 15638012041) (lf 1130494775330652172) (lf 15638012041) (lf 15638012041)) (node (lf 8121032805) (lf 7453160222693544607756) (lf 8121032805) (lf 8121032805))) (node (node (lf 7526974222789667537028) (lf 125353654567012) (lf 1071967773800644682) (lf 7526974222789667537028)) (node (lf 97318390292645) (lf 8265123229802647207990) (lf 97318390292645) (lf 97318390292645)) (node (lf 16040714443) (lf 1103509462792863776) (lf 16040714443) (lf 16040714443)) (node (lf 2023635) (lf 8191291194421656813580) (lf 2023635) (lf 2023635))) (node (node (lf 10537312403) (lf 9150485866255372320796) (lf 10537312403) (lf 10537312403)) (node (lf 105015642841255) (lf 1008918473160097856) (lf 105015642841255) (lf 105015642841255)) (node (lf 1549291054346960968) (lf 1103509464806129726) (lf 1549291054346960968) (lf 1549291054346960968)) (node (lf 17249018081) (lf 693636811892932630) (lf 17249018081) (lf 17249018081))) (node (node (lf 15944663597068) (lf 9150485875051465343020) (lf 15944663597068) (lf 15944663597068)) (node (lf 1614019) (lf 8486529206778466173004) (lf 1614019) (lf 1614019)) (node (lf 1013431976714698912) (lf 8781388844198808289288) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3244363) (lf 8191291202118238208026) (lf 3244363) (lf 3244363)))) (node (node (node (lf 4630683653) (lf 918836587893719098) (lf 999900283486847014) (lf 4630683653)) (node (lf 6778429477) (lf 123152416636980) (lf 6778429477) (lf 6778429477)) (node (lf 113813212455107) (lf 1130507970007253012) (lf 113813212455107) (lf 113813212455107)) (node (lf 136355080093896) (lf 6051252709085342334988) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 1695889) (lf 9150359765465805717532) (lf 1071964475802632260) (lf 1695889)) (node (lf 8707709974640019669132) (lf 918836583665762362) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 123709085556881) (lf 1130496976098770982) (lf 123709085556881) (lf 123709085556881)) (node (lf 974951) (lf 7231817312605183361044) (lf 974951) (lf 974951))) (node (node (lf 1302679) (lf 9150593952646429409308) (lf 1302679) (lf 1302679)) (node (lf 34088820293674) (lf 1035951066443415616) (lf 34088820293674) (lf 34088820293674)) (node (lf 122610245066907) (lf 134705744511064) (lf 122610245066907) (lf 122610245066907)) (node (lf 3244301) (lf 101165136805910) (lf 3244301) (lf 3244301))) (node (node (lf 8117414157133615939724) (lf 8412724198492798189612) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 97926090784102505085681668) (lf 1035944469642133588) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15504007363) (lf 1071953477465128968) (lf 15504007363) (lf 15504007363)) (node (lf 3244383) (lf 101166882226208) (lf 3244383) (lf 3244383)))) (node (node (node (lf 4899086345) (lf 125353654517824) (lf 96768432472106) (lf 4899086345)) (node (lf 127005875298467) (lf 837769593363054646) (lf 127005875298467) (lf 127005875298467)) (node (lf 43985633050636) (lf 138001058545686) (lf 43985633050636) (lf 43985633050636)) (node (lf 7449960495) (lf 7453232280287582666764) (lf 7449960495) (lf 7449960495))) (node (node (lf 10805715085) (lf 7527091322972686172188) (lf 936853182003937342) (lf 10805715085)) (node (lf 12819226791) (lf 8043699252721969889338) (lf 12819226791) (lf 12819226791)) (node (lf 14295916691) (lf 1130525563669954602) (lf 14295916691) (lf 14295916691)) (node (lf 141303956299961) (lf 738671708655091732) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 101165808402580) (lf 6863008545114027376684) (lf 101165808402580) (lf 101165808402580)) (node (lf 12684992669) (lf 8265096218100487585864) (lf 12684992669) (lf 12684992669)) (node (lf 14832803997) (lf 7674476113383164837896) (lf 14832803997) (lf 14832803997)) (node (lf 3277079) (lf 8560289131788860375062) (lf 3277079) (lf 3277079))) (node (node (lf 12819112095) (lf 1026920777309929524) (lf 12819112095) (lf 12819112095)) (node (lf 117111747289221) (lf 9150621011627589025888) (lf 117111747289221) (lf 117111747289221)) (node (lf 9003074085041039229124) (lf 8781532959386884407304) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 954848888546885643) (lf 8560172043696106668064) (lf 954848888546885643) (lf 954848888546885643)))) (node (node (node (lf 24740152582149) (lf 116555346771979) (lf 114361558761552) (lf 24740152582149)) (node (lf 90068884478223274941366282) (lf 8486403093894271664182) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8707854109071898132620) (lf 1130517866014703642) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7382827088) (lf 936849886958714892) (lf 7382827088) (lf 7382827088))) (node (node (lf 12013707411) (lf 837755299711893532) (lf 1044942872669519940) (lf 12013707411)) (node (lf 12550824083) (lf 1008908578226700346) (lf 12550824083) (lf 12550824083)) (node (lf 1098999269653364884) (lf 138004682637422) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 2105565) (lf 7453367392674450538516) (lf 2105565) (lf 2105565))) (node (node (lf 120409073885339) (lf 9150422824656682041388) (lf 120409073885339) (lf 120409073885339)) (node (lf 860289795624386718) (lf 9150611991234194735176) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 1843297) (lf 7231817306008113594376) (lf 1843297) (lf 1843297)) (node (lf 3162411) (lf 747682206444732442) (lf 3162411) (lf 3162411))) (node (node (lf 10625756967207516225552) (lf 125351036977204) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 1646665) (lf 138001058430984) (lf 1646665) (lf 1646665)) (node (lf 16577847527) (lf 6272559594774731063308) (lf 16577847527) (lf 16577847527)) (node (lf 981879282806915083) (lf 936845490522816548) (lf 981879282806915083) (lf 981879282806915083)))))))
set_option maxRecDepth 524288 in
private def p40684 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x481490752a385e60c1294ec2f306814a5e378929d252d4a86378929d15954a7e6398c7b0d4e1a6c3788c5106620c3452f929d86e60da4538529b8c0e4a662518670a52f0db452f52959a2e123c691529180ee1bc4948529383ca0e22948c28f051a009406391c2a51f03f40c6528d83b648528b0c1e322c14a2603b86ef0de24a22945c0770dde1bc40178031184a30fc944c0fd0352062a943c2f506e60d028eec0df23b94a1624c86708ea31d443e68732a50731d43228c7ca287450c5f75281894a19c293fc499019949f6246925aa4f70374921527985c619c293bc0fd23dd49d61108246986730cc93a8c130322305a93ac197032630c2619cc3318de065460d52738de20ccc1c05271819219c2937c2f3060549469288c51038e314a936c13101f203d4618466980b61d2c3bd80b70cd20962903c27f016e481c3c0477f8f961dfa935c6ef24d3462c66d5267805e0222932c7c90ef1498e3b887358f921cd2930c6ef2316301291cc6f100d601bc0388c73197e079491c525f80b204ca92ec6ef091e496e8c58cca8e530164394525981e603e48f78c72a4af1bbc8c552558cc22d2a929c15917ed49460e481cf18dd493e3e6873ca49b143c69b524b809a0272924c777248f1f343c052458e8a1f2c39d524380ea010c04e52418de2196c583523f8df21bdc0a68149037948f637c86f7008601140e05171892645c291dc749016d45c603a86ef22e148e68e182db246f0094148521b8de2486a91ad215191d4896377848f23c7462c676516180ee478a3d0c04722c1093e3d0824f19cd22de03d84930199093e907824f05be1be437b86f10dde0c648fc838904c6030406481ed03ca00a411081bf089a323c63b8c231952335467b8ced032614b414a88b68f430b7c3d08221244948c691880b6a4671f243ae52318eba1f243a44729816e1d24394875d027148be037807118e948b60268246a45731dc0e78c5ca3bb01d40d791dca4531f2c3ac47a18f420b7c912c2630632339a8fac05923e9478605b91e10e61488e16f831904c51e8637c86f505be01d491082b9236e1bbc00d8029244a02ec06481c503da028404e844d089e063c66a802523de01c49118c7719ee33b407c84910a5a191421d87a102e5489e3e3876aa44b0b7c909522385be1bc4911838906320c8c62f522383d23172910c6f104520a4290fc41507d1487637883190701486e1858380a433073c098521785be0cb290ac1a523f91c9639287590265484e3788384a4231f343b3520f8df21bd437882bd058201e416d9208a41b1bc48e4c0bb2391482e160920984460a42903c7cd0e8d48160ef92038de2480616a83848f431dac3e387a0a3ff1db40fe51fd8de21bbc8fdc0770311477e8ef819300ea30ba8fcc6f123ef077c1c251f581f247ce05b874923e31ca43ae8132a3df07948e151ed8ebe1f1c3bd51eb8eb21f2c39851e98ede479e3e68750849f1bc403c824ea2e3118c225477d80f645c2397c72f0ef9478e37886ef23c5093e16d828c8493092400d824ea3cb01dc8f1c103031947863e58744a3bf063c0c88193189e30bc8eec04b0139476e377848d237b462c69a51b7a37a46dc378838903da07a48ecc6a5228d475e37891d58176474e05e8388a3a30b7c8e7c22104c5473616f91cb844209928e4c0bd0709471e00e8029048d44ee024913aa37f1afc38c51b7a36e46fa8e2c4a708f1470e37886ef238301dc0c651bf8de21a9434d851503da0e148dec2d519fd46ee35c86d6a37312842ce51b78636344a1c1c6f107030e0c0638380a36b147431386d4a3671ad41e9855d09f946c635a86e8a35f08ac11686aea35b050419651ab8122120a8d4c16d0335469e35c871aa34b12cc2c451a3a2ee00aa8d0c6c10e35467e35a84d90abe049c27f519d8de20d4c1aa82fd0515466e3579199804a009c2e151978ac2024410581be8e470b6414544d78aba193c1ee84788997133c26b83bf002a1e443e587228983130405f84caa32b1acc2ef870909f9464e00c802707cd46461128223230d463e1a9918700f2088c16d828aa31b0e9c8a4518b80f6126c1d3844c973f2e7c305861f17492e7e5d18613173d1bb638f86eca3131c7c32043578de20d6c1ab51878de20d5a8c2c0bb017e15f28c1c6c70dd5460636583fca2ff1f1c3af517d893645ee1fe85f58bde17d43575179818a00aa8bbc225044e1aba8bac6cb09360ff28b9c07b181245c624e844ca2df1b1c372516d894a03328b5c55908fd45a634e86a90a29459e36286ea8f771f2c3dd51658ab2120a8b1c98f06b62b328b0c42500d1457e35886eca2bb16548adc497099145661759157818e083a8aac6410c761b1437486f30d5d454e0738068a2a3108c034514f81d60baa8a6c7cb0f49452e16b8672a29301ec24d8446a28f1a6c28a459b8de61bdc2d345998b36166438745918b2616443875145892e132405d857ca28730142968c08a2831454365913ea26701ec1d09132a27f125420a913d873e0ff2898c495226144ee0749139884201a289bc1e10b2a125c2be5135892a10741fe513388c2124c2235131883a1322897c56106be1c3a896c5610e1d44ae2188530a25310c432545398ad614e42478716a24f10c429b51258212061a891c6bd0db1137e26e84df0055448611482d904d5447e25784b31739) (ReplayFast.packedGroup 6 0x71402b80870e7e33863e4875d026d312696f836b228e076c0f381e5038a02ec06380c100ae1bbc3788d1d193a337c06b8071058e338405b87450e921f2c3e4873b0eba04c4079800301ea33dc0c58c4905ca063c9448293010e30aa670c1e70dde33846a1d18b1a61338606480c7091e4b3c6a2436b86d6079c1858665199e4c7465c92df19be059c0ad80c9018e0304377827304c6350c0149319089a351439ec6451a610dae33281db03ca071406480c70182015c37786f119c24b946648c8b24fa30dc9918cbf25220a4414980250052062c226818f199601cc1b587cd0e7a021c60f9325a5e2330a1b5c7470ede02dc1b581faa64719940b3815b0192031c92b8ccb0c8a4c863388cd2986f00bc0188c1f251230da93ec6ef24f94c7e248867123b54c6e1678ce2a61719149854ce18616031c670931b239e1bbc8c58cb2a637338418580c9018e0304377826304d200a422682730bee34ca670d2df0616059c0ad80c72636191498e8ca504e609a42fb8ce0a63b031c8e7531b8616031c13182690442180c65e85f704e6352298cc0c9018e17cc33a4665a28e076c98286652613035c6474665a60a4c240b3815b03ce071406480c700ae09b43c686650f8e4c4a98bc49123b54c5637786f106d2295a989c75f038a4c4602b8136a61f1c54671530d991a0a3c64452bf8176031c06b80d119124afc60d530b8ce23282984c16702b6079406480c70dde451c186826d19d232bc1478cd90ce2348c983c6452316345a982c0bb018e0baa8a3d16103ca31840639146a60730fc07a8132a60333a41868c5ca5fb02ec06386f90dea0afc1724665858a085c038874b0ef602dc12c85e90cca19d497e52ff819e034460b82ad05d94bf68ed8d44a41303e40e7807106760c340b89213195348cc3b447c3a52e2b2a3c3c7c30f0d1e363788ca919aa01e4904474d842e1d341bc833b0e2a4bb4642474d8f121e343e487c30ef21d3412c80b70bd212448a591daa5f34be4642428f84460a3a97dc0cb09914be619d8ce28f2b1f243ca52f784460af297ac2c325e7038417552f180ea1bc4151828ca5df121492e8cd325db0b5c3385245a48a02da975c223048d4ba63e692e78e8e02da8a6c0b7096a45343a252e581ae0344645928d183d4b8666a833b19d14b7e03c9276a5b70384172428f8de201e414f828ea5b3088491152d580a249d2952c7350e7d484e07c813092fb0cec13e462d83ca48020c4c07104f9056e57788d5031225f496f921302b6017495292dd049a1a4c37a86a30bbe458403b86f1237618b40ae80fd00560f2c56d8b172592284a952c8d515de0624909815b0c1246ea909d16100ee1be4353869b0dea076c90a92a525b525f60c488d500ee25f40ed91c3242a009496a497d91aa45840c4807715de017437c86a70d361bd44be833124ee0afc944815c92fb1be437a81e524260b6c16a82b8831325f446a8aef25c24b640c481e524260b546544189a2c21a9c34d8331195201dc37c86f70dde1bc416982e5017603840c492e3a38603f40e152d991aa45844be92e100ee2bbc37786a70d361bc40ed8189040e4b8c19892d919514b8e9028ca8a5c3235457792dd048e4b7e8b086a70d36009411091ef06614b7603b86f90dee1bbc378801900a201340c5818d03b6070a96dc33124ee4b2c15e52d985a60b924bec97d25af09cc8dd52d186d20e2a4bec23511aa01dc378815b03e2076c8e19215004a4b4411d92d512fa4b244c652d58df21bd437882c1057e4b4e1688290a5a30e4c50152c58d0e1c6a0adc8d515de0174962815b06662932962caef11aa01740ad83330de22d3c9648b0aa4ef1bc4962415ba2c21a9c34d815b24ee0caa967c6030ce94b3602b80d7039207ec09892b3a4661dc294fc7c70f09235646a8c7699031eb43c7874291ab2354618c69b0de21a9416a838503d24aca46ac8d518622bbc353869b18f63204936832902964a7a640cc810dee1bcc37880ef01d631fc63785a70b0e2bfc1b48b40a44331c463cc0e1257d235663c88d5029e488494f8c77259703ac936c2d305d548869028c7691ab31e45778c6f11aa072c928831b18f5235663b86f90dee04340de8c7915de2354619924b18e2038403a830b259a31ec967831d05a6314491082e500b249b463a922f05261d7c16382150f8e4b2a967cc7918e64a7c136815117dd4b3663b86f90dee04340de8c7915de2354619924b18e20384185831906360b546398c5105ca016c109926d05260a8c3af8c75245e1f1c16292cb8f0a09fa46ac6f111aa244447f92c985e64b1e1b48340a49701d407082ad24954b1611482d905214b0e250857ca58345848ec472d8f0e00543e1872ca28f45848a352bf855a0ba295ec2d304c54aee0fd92b9a3e21dc295bc0190086070c0c54aef95de4a5c95052b58dee1a4c35284fea5570b5c94251478192079c63387150ce231aa89cc2d3239d2bbe9558383254e31ec37786f1109604bc95a8c3f228e063400c81890df21bdc34986f30d4a346c27f8aef09de345495b8aff0412070c0ae85a701ba44e295bc6930d361bcc37885190a2e2c2c56d84170dc9451e09786a5228d4ad635280fd2386451e0f39146a56707b428a52b18b4e15f2957c6570c0d4aae95592ad85ea0d02955d29d13c54aa63a680b6a54f31ec8b08c60a54b)) (q (ReplayFast.packedGroup 6 0x15c8ed80b70e8e1f343c0876701761bbc19d821704fa0a4c8ef81750a5a46f21b3c66906f207a40f7836b0dde0d9c6678d1d190631bc66f833b194632962478d42994731bc66f821706d6320c03781c500ae1bbc05b87470f9a1e0414086451a8531be06380c10de20a443c5c22304da32e21b3c37903d231bc3c58367018e1e36136878c8f1731bc1b5878b18ed31be1b586ef18de056c6398ca323164a0a651c36b18e30a3c1368c7098df0de40ee81e918de1c546494c6f892219a40e2805700de02dc3c587450f961cec1bc81e90e2a01bc06380c10de2336414692f10526451c6124c578e2a33623c5c4910cd2071402b806f016e1d1c3e6879d06f207a4377918b00de124437786f10e2a345c29687898c8a2bdc21e81fb867a1c440fd46658dde1bc43328c928e9b191457b466986f207740f481ef06d6031c37786f101ae034406c8c6f192632746508c8f1836326c9789171191a199664c833b0c8a14b457b437983de47620fdc39b073a1a3a0f7c1ef03d6316462e8c3f06d631440f68c6104da315c1478c5b067607ec03782cb03c2314c06b81c500ae0de463586ef05021e043e6918b0e8e318c24780b686f307ac0f78c3f0cb631aa0fdc0c701821bc410882170522316a0f7c1fb0cca07bc670812f0d4e1a6c1b18331061a0b2c1b581c50192015c1368379194a31dc638828f25fe20943a68c7486f309b418682cb038a0324063805700de328c64792bf261a085c19d83790f121e2c3e487c70ef219a412c8cb31941328e18681e12442328c60f816d0ace236c1018a6a99471bbc3788ca314ad47c63228cd883df07bc670c1fb0176031c8f891f919c147c605d80c705d633a20f7c66503f604bc353869b06c60cc40f791f1244302ec06382eb19ed47c60f080bb018e33861758c8e994b320c0f08c6e83df0c341b1812f06d615940f7931506d2328e3788567040a2962624c36d2629199606380c90cca4c8260fc6ef0de229a41b98ac28ccb07ec64581e1199e031c8fc83678e2a33220fdc1fb243631241b381fb0cca07b4667927d24b248e41b58c7301ae071406480c700ae484c966875f03261f1c60f874b25e202dc65f82c9264131260fd866519851c9607c81328ccb486c33241fb83f61c94332465d8cba2a920fdc72506d60d9c0e280c700ae31cc664921303f61d7460f87c90f124c9465f82c706760de2392c12f0d4e1a6c19883670e4a33249508c3f0cb6334a61fc0c9018e19c20fdc36b18e601bc1b380d7038a031c06080570de2064c0fd8c3f0ee60cec3e38cbf0e820a34149802f010d30fe07c806f19451c961b580d7038a015c1868c7b01f21c940c792ba8e4b0c34097872486cf04bc378836706160e04652830d18921c9661f8725005e00cc6128caf24964c02392c36b18f603e406b81c500ae01843928730987f0ffc6708d19187e34542048d1a99c3103c68d4c3f86d631ec07c806f01ae071406480bb00ae04cc3ac87cb0e761db461f81fd0afe130c227846f24ce309261fc0bb018206440c98c3f184a012c237809e98930dac378830b07020c3463d80f901ae071402b818f18924ae40fe4c498df21bdc0f8836b037e1bc41858381061a31ec07c81c500ae04cc3ac87cb0e62312468d83ff0afe032405d85871a321024261846f1a29312637c86f703e20dac0df818f0de20c2c1c0830d18f604bc0f7856501ae015c030803318924c02652c6f106ce0c2c1c0836d1991328e0b891f10ed10d9e06b836b038a02ec063805706ce1994639806f24261d643af87cb0f8e1cec3a58ce1016e4884651803319860b9497a8293194a307a910c36b18e601bc06b80bb018e330c92582e5183e0a4c8a3c02f194933869778cc28ccb0dac05d80c70cca0bac63b4665838a035c02b806f24261d7c3e3874b0ef64c141368664996717a433a4ca58326021a61bcce3051e32f2332c1c50192031c3c68217058a02dc12c92250bd219d467f436783e20dac37c86f7037e0d9c61b806f0df21bdc0f8836b037e015c0e28c37242609b43ae87c90ed203e40c780c70cca05cc0b8852d18921e3467b827903da4b82624c0c725e231e465c8ca503da48246574c3786d6031c1368c368ccb07c43324c37a44231da332c6f90dee0dac0df80c704da495c6598c7919d90d9e1b5818f01ae04bc0e280570dde31cc03780f924261d7c3ae87c70f921d2c3b4817102e6496c03781c50d4e1a6c2968ccf03da0cc4664929706ce10cc05b436b8192031c06086ef0de219948a3836b18924b9461b9323197e4a441488293004a00a40c5844d031e332c0398cc326264bc43e38c1f0e82021a624c0c9018e4b7c6249269263e3382934c6ef00e201cc9344ce1a5be076c0f281c500ae4a2c66c8c8d01ae338496f80c9018e0b3c9678ce2a5174bf41b5914703ca071402b92dd00064a2c09882c724614b7697e836b228e07940e280c70182015c37786f125ba062c01280f302621d7c3e3874b016e0b1c16482650c06348a97ec0d125f94b760ed92dd2612079496e9319038a015c670cce1016d4c661638ce8a5bb07940e280c9018e015c96e92fd19c202dc985c2c705924b3c6914ce186d6451c0e2805719c21d2297ec16702b6076c06480c701ae036464d8c1b22e24c2c64c52dd831e4b7c03e931905264bf411092dd048d4c66068836b228e) (q (ReplayFast.packedGroup 6 0x73c8f9533fa4821e2e976878aa67b10ac674533b8dde4cea3c5c42b0f154cee68c913719251e2e3c58670a673059c37881c724a2324c1918388a66f038499853358dde44dc9028d18a6671bbc997c07b08994906250842e999b19849204c8b859a330a215c42f015a1bbc353869b0de20d8c21580cf01ae034406c932d26560cec997807509424cc492b8ccd226e3264645850f25da0cc46298ca1249b0c343228a5e999b12841b185650d4e1a6c3788d2d249a31946668331061a4bb452f86451a754cc616980cca65f1bbc614913718354cb63778c8f226e33c2995c6ef265244dc64692b918354ca661492b919b94c9e67192b9185d08763c0821c88571bbc8c5842aa64b122c91cd30d23792b8e20284b48e4b01ec377844d0742112c37a82d325fa03340709164885748e419d81d1085e01bc05680570dde1c94242842b0a1e318c07c81330ebe1d743e387c90f0a1da40b88ae3261a34d42458d2d226e32640c98c2719da01d4169930e95c712141638ccb042e0a043338d3525da33b2215c42f24721c9437780ad090a15f419d86f1091e121c215843315c6212c992930d1a7612fc06682d319fd4c961b186a70d361bc4978c50f06621f0a392d239058e0744217806f00ae02dc3a387490f9a1f243c0875d25e20874287872518c54bc691c82c700de074402b80b70e921f243ae842f09424c4c98692f0a627015c3929312a6470b4c33852f1885e128491c82c700de074402b80b70e921f243ae833b263e2b6c98992f126434c543354c65a49a319298ac2710cd14bc616b92f0a627143c6354adb83a201bc56d52f189420d8c05686a70d361bc4338850f261e0cc4635830d10454b3605f80cb05d1087619d82c700de0872389c7130d1d48e6377918b085e02b497892cd262a123c91c8079262633b298ad2cd059e0744217806f00ae02dc3a487c90eba4c5496f931d8a1e1c9462d5315a59a10bc64b9315085e0744167806f00ae02dc3a487c90eba4c7498fc0570a1e1c9462c531d859e015c05b87490f921d741b1931b8a1e015c980813718b94c5603c842f015a4c4e168930f8dee1bbc37984a10afa033407780eb0b4d325e167806f03a232fc2878c96a59b10bc97883630dde1a9c34d86f119c634d403c927719a64c3c24384330a1e34ec1988c6b226e4a5c07c830d1942297c0b692cca61f338c03c927719a60d8c1b381d100de143c56d8c6a986f338c03c927719a609b461b530d85c219c2978c4a5160e087c66a52e58596330a64bcadb18b52c1e25292ec95b703e41868728885f495c64b92e51a8a34c421780d701a2327467b8c2b240a347495c8cdf0c8a0cec96580d91a6e351433086a30d361bc4583805f0c0e106c56d52b985a24bc2217d2e51a6210bc68e92e519ee480e0569202885f325c9728d45091e01bc02b81d1059e02dc3a387cd0f0210bc96f92b919bd10be64b92e51a8a123c03781d100ae0b3c05b87470f9a1e04667842f19be191419d8217050110be9728c971a8a123c03781d100ae0b3c05b842f19ed4c2e321868e885f01e43a387cd0e4e1d143e5873b25ca01bc02b86f105a24bc4146829118560a4c108802f25ea021c217816b00294c261278ce8a5fb01ec97e52ff8742038424152fd892603bc06652e58dde462c9724d23a36e348a97ac02f01154b9629692e525ea345c16a8ceca5eb14b464b922ca5cb325c29692e51a69322606b8c8919314bbe05f82eaa5cb02b43788715070a345a916c7151a69478e39a8782992f325c94c82d719ed47662f4866c8ccb1bc493b8664a28f03446114c97a5320b5c2968c918dde478a644d20519d90dae37c86f50de201e41468291019a088c1b5478b85c633a2396c2e307091996148878b199d0dae07182c0843f0b7433840ad818e03241b5821f01a203640568c1718fe45c4338914683df03e48ed40ad815a07840ee91d8815b087c06b81ef015a487464840ad843e035c0688c1b01b2326c8b88c9903de4b7c6468c3f1942191437786f1192602b419d839715ee325c217846f15c502b610f80d701a2306c06c8c9b22e232640f792df191a30fc6508645191e02b41b5922f1926199419d8c9d03d6314c07c872d19120884156922c8e5b015c01982150e5a0a0296ec00700c14b3e6308c63002610f239ec7150e794afe66c930f19bd4aee38a8d30a5730cec10ec64504394a2e633852d18c549f66a2852d237949ae635848f18c5499e96f92cf2471496e98592df19b24b3c65c52598f921d748ed5239a4d6123c67151df9972477a8dec6ef237948863778d1d231614b468b51df99b20b2469151db80ae04ca10fd305043d0b9605d80c705c9451e0f792df06d633860ad8cbda506321221ec645087932e6163931a99671cd43d4421f83de0324063821f19d24b3c127421f8192031c10f92250ce233fa10fc1ef25be3354163836b18ee0cec91781c50192031c02b86ef0de202dc3a387cd0f02462c67692cf19fe191457b821d85021c4c297821f043a1a3a009c2c7067600440098177086a0a02651c71519bd31be3a280b683df0324063867103dd19a62f88cfa86f30cec57941ef86f207a40f7836786ce0b341678cc886cf334c1658d2283df19a41bc81dd03d207bc06380c10de20d9c6698ca11a4635146378ce30522088c1368cbc98df0dac642806f038a) (ReplayFast.packedGroup 6 0x10ac037805719d233fc1cd81d1059e01e493b80b719861d243e4875d2636199a3a2c01309464c349908cc28e4b33a467f86678e2a33da1cdc6ef0de24b843a28cfe83f70d9c64591b6802710ac05686ef00264b7c16981fb090a0e6c9338671262e1d34691848f0e4a03bc066866711151d3698b842b015a1bbc3788c5306f11c963778d371a5a1c942be439b890a122c243923883f7004c16980ad03f60e6c0e89339240a4cd439e439b80260b4c05686f1070a07ec00982d325be10ac03780ad00ae0e74338925b016e1d243e4875d0cba1d341cd87888cbb346469180ef25fa1974066439b8dde1bc41cd478998ae338a1cec4a109460e740ff871506f10e7625184951a750e6e19d88410e2a03340778d3a83f7004c16980ad03f607440e79339240a0c8e39e850f18c107ee0fd8013015a0b4c378838906460c2c90e8363073a4b7c3c4839a9107161444141fb873a004c169842b00de02b402b86ef24b602dc3a487c90eba07ec986874d1a4634748c5930f0cbb197468b474d85a64b7c21580ad0dde1bc41bc874d18a70cec420930e8e9b015c98e43798dde1bc466f8d4523160cec3a68d3083f701bc02b839d00260b4c92d80b70e8e1f343ce92df08561bbc3788c5306f23364691918b03f6345a1bcc39d00260b4c96f842b02ce02b437786f106f203ac06688410e2a4be21bcc5650e2a0de2629c39d2646004a438c45310e11e26037805719ae0b2405b87490f921d749098c5e83f7191492881fb15ed1d1632d8af68e7b07440e98d1c873b02fc9368013815a1bc49008012873719c469141ef9792198c5e340138dde004c0f7848525da4d0a0f7c39b002634640378057073a347499d8497038e4bb41b380b70e92143c3e48c610eba07ba1cec39b00263464077842b00de02b402b86ef0de2074c1ce92ed06ce348c05b87470f9a1e748c58d170cba0334168878919b11976377807923e2222a1cec39b002607fe24a8d1880270e6c21580ad0dde1a9c34d81d1002612140ff857d25da15fc8c5850f066249ac624839d24ba0c3432e439d8dde34ec98991370eb232843e5934883ff1bbc0ff9317194a35120ffc48525d9004e0e8806f00ae004c25092ed06ce02dc3a487c90eba4c7c009839b094207440378057015a10ac9768367016e1d143e5876d0dde15f42bf85650d4e1a6c56d8c65226e143c1988c53189207fa009c39d25da49041cd839d25da0d9c21586ef0de2462c0098c9706761cf457b4c97815a30de38a8d3719be03bc3c5401383a201bc02b80b70e8e1f343ce87810ece10ac37786f11a7630dc8de80ef0676085c0098437108205d413e844f010a063c14980a3185d0e761cd84a3092a34dc38a8d3a8737325c1ce839b00de015c25092ed06ce4d0268ac7cd0f390e761ce8c97890a122c24392ed23790e760e8839b094e10ac03780ad00ae1bdc37786f3073a15f49768367016e1d1c3a487cd0f921d9c3c0879d0eba4c4c98f918b0a1e2b6c96785a7192e03ac3c5c07905a20332332c07b08950e76250839b894e10ac03780570dde0e6c332839d1a3a33240e9918b1a2e4bb41b38d23016e1d1c3e687670f3a345492846658dde12242438d42873b0e6c97683670dde462c03781d100ae02dc3a387cd0f3a10ac332840f0f160e7490d8d408f1701bc0e88057016e1d1c3e68767085600440bb833b1a7a30da332c7470f9a1d9c3a287cb0e620744215806f00ae1e2c332833b02ee000c030521b887a4aea332c6ef23160e763a387cd0f3a10ac037921b186d0e6e215806f00ae1bbc06280cb090a199468e81d32316128c68b83671a4602dc3a287470f961f3439d87670f3a4944003801107360e740bb929519b20cf4388868ea52b1bc495c828d184a0a4c229808aa4a310f421b8cd908a64ae46124d158dde462c68b842b00de1bdc37a839500220e5c0b98d1504e209b40c78d21195e105c2ed8055249611fc1f4521b8e2a34c466f84372572114c615466580ae128c242806f03a20d9c05b921b0cca103c69ec7151a79486e3a387cd0f021d9c0e8806f237a30dc009921aa483333c38a8cd28ccb1e2c332521b8e8e1f343ce876703a2121405f80c5085601bc8de8c37086e0cec227845108a605d46958c2f031e013c04f46658dde462c3a387cd0f3a10ac3788665186e0cec1fa8ad28ccb121406580c5085601bc38a86651a6210f466f478b8e8a1f2c398805725b90de625386f30dee168c21586ef0de235146508c370b0a0de2217cc2525723362215c0ad0de210bc215878b01ae036499d920126591e2e217878b2436490416f9281049d490699e921b8f16486c21780ad0856017437882d3266a490490e83890646058a920d2410f160b4c33880ad0dde10bc2be872508564a5499f478ba4361bbc21781670f164d146458cf1226e143c9289225268d4d263b681fea68f01bc02b80b70e921f243ae81ef18b94d16901878b0cae10ac37793492687462c94a478ba48210ac3c58d22a61349e4691521ba48210ac90d930d2612490421786ef015a15f490d84a70dee1bcc16993450856490490d930d1a46122c99fd25b2685486e253842f015a4904215933f1a46122c9a493471916143c03781672456317407c921b0e514d261b39342a68f1bbc2be86f70de64d1690285a6a68710bc215806f00ae4d062878c6101f2)))) (q (q (ReplayFast.packedGroup 6 0x1dec68b92211a3221c4612477b8dde1bc419d88231082212c41f928b08620c34665443d8d4e1a6c19880130dde1bc45fa8bed1802450c21e4755a5560b5c353869b0662004c37b86ef0dea2fdc66c8cdb197e316c073830d0946033403a8837105e1d3623f843110551136226874d073a1dec0a6844d0e9a0e74287877b08961bbc3c48d17192648846918645182e107491f8755126e064c6124c179a3a324c37b86ef0de6168c68c858517911e26287839d245e305c60f87150f11307e19d850f025e1bbc378848f0c8a211c57b852d043a32743e68747016e034c06d8c2b18ca10743aa4c178676143c37786f1194249f4569841d247e1d5447b8193185d2b4e6a286f70de6168c60b8d3a873b32f446a4379892a2b4c37986f70b461214225839d1a3a333c6a28c9d1a6e0de402d80db25d208721cec6ef0a5a0e7460b8c931a4616143228bc8982f1bbc378833b0e2a2bcc2c28ca095a7345c441d22d1a611dee00986ef0de230046028c0f0676191457b850f22851d6668c80db19251c960098bf101b6301a226c44d0e491d5602191528e4b143c95f444d80262fdc0a692ab19ba0b5c0098bf701ce31d466d86f70dde1bcc64684a3160e03342d18cdf0a5a220a225c44b058e0b14664444b8e4a3362217cd070a5a343a0adc2d705d502b63e387548027004c03d80ad0dde1bc4225818d004e1134065877a8027004c0ad8759085e1dec16d82e3183d1dee37880ad070a10ba225c44b0eb3480c217c42f19d2495c009815b0ef6305c96f8c5722c22b4c3bd8c1725be315c37786f100ee02b40c680fd01e610bc3ac91611972015c02e8c3718c6336c0388c4f016e121499293171a5a31846984c378ef6305c96f8c570dde1bc403b80ad031a03f4079842f0eb2458465c805700ba01cc61b80b7091a123c2438d451a76318689b815c986f004c0ad92df186d313e92c8748982f10bc2259161182e10bc648877b06ce10bc225866700e61bbc3788077015a0634079875922c2015c05b87490f921d7402b8c5d188b1e746614c378e921f243ae91db1117222c6354c1f99da33543228cfe8ef7128c986842f089645843bd8c1783aa31723bdc42f0946112c03b9161015a1d6437786f1031a19c416e80f325ca015c3bd8cbf18b2332c03881330ebe1f1c3a58c17016d1dee251877b0cd5305e353869b0662004c0ad843307351dee21793148eb302b406b9235228d197698c8cd48897004c63b442f8026056c377874d0896348c983844b085e0b4466c444b8e9a02b437b86ef0dea314c3ac92df05a6197461b8c57094e01ec225844d25fe4cc23acc6ef23161d341b38c530026056c05680570dde1bc460f807722c247f40c6865d031e009c07980fd05a2305c62786451996318c6228217061a00c469781350eb21d7c3e587c70e9e1dec08c825909de17a42f58d2507fa105c6994c4fa2c2336c62d81d518c1305e02b8c6b189e338c66981d5061a00c410b8c171a821d643af87cb0f8e1d3c3bd811904b213bc2f482711a560ff420b8d4898cf04c43af87c70ef6196412c4c618dde1bc403b80ad031a03cc8b0801302b6015c039848f0c8a32fc62d830d02621d7c3e3874b016e035c0688c8d242a308232ec6f90dee1bbc378865c98af004c6704c53817e312606582ea986f004c0ad80ad18fe321497e9282983f004c0ad8c8518e631c49414c1780ae31ac3ce8cd295a707546358c631117191462d479d861a04c23c6c71519051d3616b92988e8b1bdc37786f500ee01d403d8c1708fe21c463e4725859632fa32ec07723fa063407e80cd01c203ac0e1442f802602b437786f118f63364215c077246e06321b5c1d503b2319c8b08c82802702b4377842b0026035c06c836b085e451c6478cf122e2322432e91b7049e330c24a874d19aa191402f82710f1a2dba32ec2e323f110be901836b8026036406b836b0e4a10ac009836b085e0364056879d05a607fc32e442f885e0cec056842b0026034406c836b0e8a033c3ce86f10dde210424a93308f3b1e74664842f06d6348c215801301a203643a28c2522e2345c32286ef00be09c45b7841b1a411e7621782790856004c06880d906d61d1406b86ef0de20cec57b918b0f3a1c543228379226e32623cec42f06760dac669842b0026034406c836b0e8a1bbc378805f04e22b4c20d8d48885f004c06c836b01ae10bc392d32d0e4910be00980d1085e004c06880d701b24cac1b59327015a30dc215801301a203641b584950e8b1bbc3788cf11a3234ec994833b15ee19148c58d2c86d7004c06c80cf015a1d1424c92ed06d6451c6748075067603341708cc3002610ac37786f100be09c4569878d883633ea3a2c01301b2034406780ad19e230a416b807503f7128c0664013802607ec3a286668f131bbc6a14667a44a33fa1b5ccf119aa0b741b5439b9892307a19ec44f098907ee0fd8013085602b437786f119e20e6c3338cff049e330c64884950e9a33543228af7067a09b41818a368e9b0b6c1b5466787360d8c0fd801319e2195c24c930883f7004c0fd8487192110f619d830d14ad07ee00987450736093c8db81fb00de059c02b8cc3087a02dc0e9922b0a1e33da21ec7470f9a1e7421e8cd505b61e3221ec6ef231633b4215806f0c8a10f421d839704e212bc6758cfb082e2dba1cdc0130e8a) (q (ReplayFast.packedGroup 6 0xa3e66a828f19ed210637b86ef0dea1bc40228043247a0124619848111ee23fc21888f28ecf01fc170821d25be4c3406280c9094a1d9c438421d843a01fc1bcc0130e8e300210ec21d002630143a3807e843b01fc96f922f06f208743a3c0e724d908760e892df23be004c37786f1181e2fdc5f8848f0c8a0cec57b8847043a1f343a380b7019e034c5f5801325be2fdc19d864505a633342fb8c0d0de21a4c35186f505d2188c15685e116050de61bc807f05a64a0239ec73d1936035460d473d81b6034c614437980fe4b7c009873d1802345c66c80e703ea348c3228378905702dc3a587c70f8215b239ec07f05a620ac39e883f81ce0baa415c07f03eb128c986407f83ea01fc63b479d8026056460041f583ea01fc67447818d821a3a334c2dd0ce914be023806883eb01fc0fa827d19cd04e61b48138886b1bc419d8434867314bc347427d802605645fd41f580fe33b413e807f03ea25dc0f586a70d360cc46618cff26020ce432d929686730e6c29786f106724a8213ec07f19da01fc0fa827c8673190c19c8a4e8ccf03e43ce427d8de64b9400986f70dde2fec6618c8f0cce09f467b866900860374250857d087a169a334cc2301a62b6c2878c5c83ff01e437c86f50de2482c14641f580261e040fa866903fe30120fac1f505ba49c2334c6f50df201fc0fa807905ba1bc4146829104460b043c080df019a1294334478180fe33b403f81f505ba49c437a86f900f20b74378828d0522088c16080130ece129406680dd17f51d9e00986f70dde1bcc3788bfb191e33dc06e852d019a12642d18cf10b0a2ccc1b48af283eb30fc0fa443d883a01a213ec52d11a907d603f81f519d907fe0ac8d0683eb07fc0fa827d087a20ac37791370a5a0564687443d8dde44dc009843d2286053c3b34669802621045fd427d8dde44dc66f852d0ece004c92941f580fe330c03f81ff00b625dc97284990dde15f456f8cd50676038c0098bfb191e33d4583878104fa19a40fa8ce72412054462e466989321bc45658431157e11bc25d8ceb0cd62af420386688f031a9c34d86f108664bc213ec01317f6085c19d805b03a201bc05b8adb0e8e31743e6878104fa0a4c41f4b078d4e1a6c1cd814106612b7e37c86f7037e335419d86ef0de2323c61180d3032623fc47b88ef08660db456d88d902823172569c74b016d25de03f8977106d2356353869b11a925de353869b19ee14b446ac7670736054419848718df21bdc0df8cd506761bbc3788c8f184633dc0c9852d11ed07fe0ff807f198507fe03f883703fe0564673484199ee14b4415c1590ecf1a9c34d8329073507fe03f883725ca1bdc37786f303fe20ac06e805b03a201bc66a833b042e212c3a387cd0ece1e0413e8293248621040c7817502e203e4945484b99e2121c05b80db191d210606e883fa47e490a0ffc6f30df201fc37b86ef0dea11fc0df882b0df21bd415e86f70dde1bcc37885a319aa0cec0ff852d11ee2b7c5798ac312ee02140fb8c1a906f004c5fd482b894a4ac23e1c1dd0a291e360ac8d028e2734ec6178d4908a62e7a21ac6450f8501fe982807e851f14b438a8ad283ff1bc46158c9d1a6e064c22988f282731bbc3788a5f14ae10c4529407f80fe01e41688435027231ec642930f0f1904e621a86f100fe01e41688291002604e46008d2301ce033441581ff0cee348209cc06f086a1bc403f807905a20a3414992b9051e07443bd8713027120ae073801b103f107c0344139802604e4602477b81de1d3624a80cc8e2701fc03c86f105a20a4400d80e7019a0fd403441398026303c2478bf500b604e219cc3390e251d16077849701991cf60098c0f089b1c54604443580fe128c168867086470354394413980262fd46038bf317d60b2c01c845301aa022e922808a80ff01fc09c839d03a2073c1914139827231ec583836a82732c1c39e407fa45e004c37c86f70dde1bcc37a844d0e8a0e743a6807f1802345c69180e70c8a340c0ac813906f215f42d3841d00d201140238043247a30cc15f8caf184a0a5445e4379802630043779221182e10740348045008648f46198936827312841bc407f8d4e1a6c198844b0de20cec03f8ccb18c634d402d821701f20c346338a5e80ff0cec353869b0662112c37786f10ef6039c03f813915ee222c322830d19a504e619d877b01ce01fc09c8cd318b2087402c80f90f9a1d6c099413986761bc4186888b0f8501fe19d86ef0de2207c4118a5714be10cc4458645086a03e4669821715b604e43af875d0f8e1f2439587850ed2005413e8171005a01fc149818f013a30ba3c4c8d906da23ba3bdc0130de22fd45f6924d181d1d363a2839d089a112c00986ef17ee336466d8cbf18b6338c073848f19462b6c3a69137083a32340698c21008601a23a6c6ef094215f40098bf701ce1bdc37986f519ba169c06a8c2100861d3423c8755883201a23a6c04300ea039c104809e8e8b1a9c34d844d0662004c37b86f505ae4aac3aa88d518f631f45f78c7318a231fc073830d0946033403a874d0e891d5695582d70d4e1a6c22683310dee1bbc37986f50eaa128c33a85f10ef64c3c2be807507ee11fc2d381f10f12345c99d8d21184a346c229840d10d11e26378833b10460db441e477ba5560b5c353869b06621bdc37786f5087a039c066807508fe) (ReplayFast.packedGroup 6 0x5de0378176810f01b4043443980e610e20bac06f02e9096602d8258826b016409a413780b204da098c059026110de0398436887701cc21d408980da02223e2c4b108b10a0603882808f831ac48b747b38f921eca3a9c7c90ea51ee63e58c6e8f371f2c3cd478f8f1e1f123dac78f0f711eb63c787ac8f331e3c3cc47a18f8e1f023c9c7c70f691dce3e387728e4f1f34393472b8f9a1e4a00ac72b00291c9e39380148f3b03e402c9218886b071c21a478d8d8e46c2391c0790e451bb635886ec8f071ac48b3477981d244c23b5c0ed22b9111e03d8446814b01d405240a180ea02822f0c6b30bc1112603d8448852301e4148428b80f20a2a146c07905190d4e37883528dcb1ac437244ff8d6a13fa2a3c6ef0a8d152637785488a971bbc2a545458dde151204fc075013d027603a809c814701d405145df8d66177a2f3c6b30bcd178e35985e28bcb1acc2f245058d6a1412280c6b50a0113f635a84fc8a071ad428146e78d621b9a375c6b10dd51ba635886e886b31bc41ac43558de20d521a8c6f106a11d9603b9124830f01dc0c3418580ee06120c5c07703151536377854c826710a4099432380f20c8a3afc01324c11d7602391528eb303a43d0474b8026303a3a4c013180d1cf60098c048e4b004c5fa471380262fca333c01317d519760098bee889b004c606444b8c9e1c3a21ac06f01ee06440b844338e421c3a0ddc4730b3106e60dd870d03710e6e32982b8843b01c40e8833b043a05c21bcc0bd0ce509f63c187c90eba09f2147c65308f109f60e8805b0ccd087609c8280831b15f4270854a82734a7c3b54133986201fa05bc7cb0ec901fe05b8d0700fe02dc681407f80fe458405b813303b6059c353869b06562bbc09c92df0dde1bc403b818d004a098c170821c827301fc0b386a70d36458405b832b15de04cc37781db242a1bdc37a86a5086a113423f91370a2904ce03f80b702660a3c8e14133a2c203f40af40b7827209f409c8ce9027233b409c80b700fe20dc0ab8133051f079c960413380fe04e437c92df0cba20dc14781d500b21de403b86f70dde1bc48fe818d038603cc06e806902661d7c3e3841d0e961c4a147c13906f201fa05bc13919d204e4676807f22c21a9c34d833102720e6c972816715de0a3c039843306f2075422580bb019e1c9405b444b80fe04e48b086a70d360cc4379883702ae1de434980690896109437283348897458414792e506f20754389844b01ea30f2392d161051e01dc37786f1031a03cc225471380e6212a225c1d50e921f243ae8c4486f3458462e41c581ea04c209cc139038a0de2217d2f3057d071609c82d3107e07120fac02707d9071609c807f002607d40e28c0e86d703bc17541c585a6004c03b87151812079c987413980fe01dc37786f1038a076c0c6802502720c8e37892d2827301fc0e291610d4e1a6c1988013089610bc37786f100ee076c0c680f3003203ac90a816715de458409c839d00d210d4191841d051e1bdc37a847f0e7a336c69a8c631a5a309c03881d50262122c06a923086471bbc3788077031a03cc0b38aef22c21bdc37a82d72556033423f8485094a0dac2268cdb18c634b4613807106451136226839a886b10d462f439d80262ffa09cc1590736004c37b86f517ea30145f68bf7061a10c43228139181e4aac23f41c580fe071468b8013180201dc37c86f70dde1bc41ce92b905a20a44012818b0386055c681439d80e6324c0b392a70392458414786a70d360cc4577844b19b2191469192ab1a321d6424380b70e921f243ae8d030392004c60081572605087666b86451a25071603f91610d4e1a6c198821d01ce07141b3c2d105d5071603f91610d4e1a6c198821d073a0d9c0e28725043a039c3894779808a1de2392c0e722c21be437a872505d91c4e03b86ef0de20bac38980c7251d071610e80e702ae071421e877980ee1be437b86ef0de24ada39ec39b111610c43bc8138838b08740ab80e70d261a6c37981c500860cd440f86e4838b1be437b81c3038a47f2389c6f90dee0bac17680c7055a070c8fe41c583ce07140b38aef22c201dc37c86f70dde1bc439e81c3031603cc441828f00e6222c38980b70e921f243ae81310ef30c3465f864519a50e7603f91610d4e1a6c198839c8e4b0afc944815e889b10c409c4435861a331a09cc13914c90e7616b883f04390a3e02c805b18b108760b38aef22c201dc00986f117ea30145f88bed0596072c186821d181e19145fb82d1052200948e181e708990876039805b00261bc416b92ab180e1c9424380b70e921f243bc821d04b2084410b829117ed087616b91d880ff087403f92df03ea0e7210ec28f1a060a3c3ce821c885f1e34600428f851e087403f86a70d3621040ac814d065610d417086a70d360cac1cd9281085d210641b821d259601fa21acd13086a341a3b3c1dd01990a3e03f821d00264b7c5fb815919ad087610e8ce9043a33b410e807f106e0a3c07487670676210421e487184420932423c13b02151d9e96f8cd48e27121c2478d3a851f01fc10e86f30df220dc96f876719aa0cec420828f0dee1a4c37786a70d461a6c37a86f1108e01a4250841f0832169c37284790bbe15f428783f70182031c132826904420cac15c8157014206f461987130c8a23fa423c6f70dde1bcc05d80bf2561))) (q (ReplayFast.packedGroup 6 0x49c441685191061217642a851910b949de03a80770ab608240df526da0d2467c386926d24e2215428c885d041216842b28373234d49c635e82f506ca0c42936c70d233e209c4168519106208242d0856524cf0da48d3506980f201dc7c69069067642d2832c0c124d6202c06192670e020d7c1bf9064a4d701d403b814f029606e2832c07924c220e4433880906ca419413d88b0a4cf202c03a807724ce07c40a3814f03821bfc930883910ce0d941c6526780ea01dc0dc81bf021a052c37f926125462072930c6c70dd138d60cb81911c69202e405883ca4bb3af40cb8e2e9c9b06440c98e0490470654726480b904604bc405925b86da0bc47e4c6c1062139e673c81931f91496616c822904c9495e16991caa4a7013c05052518282136427e8515094231aa926c6ff0df61bcc0a084d90a2a13f41cf84a122f5491633191bea4871bec379822f845e08c435752418d5e08c48c34c6b873e31aa91fc449265e154c66e523d80e612343dc523981b23ffa91bc45108ae3a1a87ed0fd0b02161c7ee50fda1fa16147ed523581d648c60ef80cca45f03ac916c1e1019948ae24a84c4a0df41bc1689096a44b41cc16890a0a4430eec2e7521b899e14ca1d5c4e30a1a0eac35752198b5a173290ad1f1019a01dc8c3521388a61144703520b8a4a3a8e3da873898cf319c751848f1d2d4826017845301114816296843698cf121c63352038c8a10e28ffd2270e8202228fec1cf01f205c28fcc4cf225547ce06c848723612fde01f8bf6a3e301e416d80cca3bf036420780608ea31024277875100c1476e07a80f91bed476616a83868ea31d4408c51bd88e6131a8dbc107238146c602c91f2a32b01542ed824c95bf073c56f876902e1463e02a802aa307085414a8188a2fb16fc36686aea2eb17943278651014945ce06580bf04ca006c03443ef89360fba8b7c1c9246204da8b6c64922cf0d8c13c8350a2cb1a0c38b42ed81c20282173c2ed017a0b9a8b0c5610136070a8aec6290c46291a8acc2d50711454e33091518c2e19ea8a3c5ab0b95450e2ad85a0a26f155c27e513181fa0612892c65b0e313e4e38f87c09e8f18d43e04f2189fa1aa42ef4f1d85b60e1a6a4c4db09f9351607184c687df0e9c1fe43e587ca00741f74d43809e11946a0c3a107cd34f617883029a770db41c54d378ace469269ac55109b613fa699c68b0b9134c626d850286870da41a14d2f80da01c414c48a780e601c44534d2d8aa6026c695c17f038134961ee85029a471b3c1954d2187ae347626c85009a3718a48dd4d1985e20db41884d178d5217842ef805507460f9a689c4d909fd343e1ee85e49a0f1b3c0a0832a914f229c681c65b0c9533de2aa8cf699ff0ec427e4cfb8d9e050428a4cf782fe151a67ac3d7232933c62de802a99db159c29a4ceb8d721b62674c2db0709339e2a986b30895338e095850299c316f42dd802a99bf05fc66ec4e10a8d33661ad870e8417082c10180cc99af049c27f4cd5822a067a669c36307190d161798344999b01cc0368ccc999f01cc0388cc8999b12c422d4ccb80de01b40fb819c999316b43264cc3899e14da65fc2db069a4a4a65ec07501be033265cc019048d32be385870d08f132962a9854a9947013c04f4ca18cca4cbc1d09164993b014412641c5993a073c0e24c9d993a3c740eb8f92993b07540e881d91e41316e0768c5a838b074c0e88f46810f00dc02c80d3010e0714914873a810f065c0434c9b8d66093264cc55b0385325e021809e8cdf12643374c938af213842a24c9183c6040c0c24c8f8ca61202646c53f0ec9169605e86708b3f169437f859e986f021c61b81fc8ddb1bb41074c8b81ce32260249150990b13842a7856f0a89320e07e81db03460612581d24f248e2c0a2ffc0cb098917e62fc85ff0d5d31fe2e186ae98f70eac1d4c3a90d5d31de16a836a98eb06c42cc82eb05da032c04d84c698e712541fe4c7189b213f2637c35f057d31ae20b83fc98cf122c74d4c6589121ee2631c5db0c813186017840508ae317e0308c5da54a0222628c385070e0d746284c5b8b2a083a62cc55d0e1d315e1c38c5185ee461a627c2d505d51d1616a81ed0e8931160f68c30987f13648d94c3d83fa022461bd24f0edd30ce56d83ea98630b8c8b64c2f8ea61cfa615c2f3067d30a622b8088984b157427f4c238e6248a415d4c1f8052093260dc58703f9305e8bb824c981f497c8f68258981b497c604d17f002911c624a84c2836f038c0db8471013d301e2f4863e980b0e7c1f34c0180520fa25ffc58303fa4acc92f4bfb8f7247fa5fbc4ef02312fd68c8824697e70b8c3394bf1a4be32a40b9413982e204e41404bef894644f25f6c09f0376083a15dc1cf01f2497a15bc2bb0e160ada5f5c39f082e0faa5cfc7a509692c1e20b917a9607021c002827e95ef0e7c1f44aef873e0faa571c73f15bf48cc92f4adb874a0e8c35742b5809a0ad423b80a092fb0b8c1c34977883e14ba47fc4cf076e13c226ac6cf06610cbe9198130843b03dc10e4327864e1a84197408b80da022a265c4d5099523568ba851491170e9c8be421d858e0872441c07112f9212e06c8ae290831ac48c147cd8de2463a3e5c0eb22b107160e481c48f9301b497a47c78dde45ca030c05700c105c60378170811b01b4046427f80e209fa0b9c06f02e5) (q (ReplayFast.packedGroup 6 0x4f5c2b28ccf00de01cc03687fd113a333422e8535112e0ec41de8889102e21fa3fed3d70aca333c037807300da34bc4028ccd08ba14d444b83b1077a1ffc40b87fc88b72054667807300da4f7422d93d7112e1c2437e93df894e16729eecccd199d2016402889d8ca222729edc06f00e6133426d85371101333e0398071199e193c43ccd0310f1333e667889d27af01cc0388d02999f4f6c9eb8653199e21e29edc07100da4f66120829aa7af333c40253d585ee0ca273cc23f1cf14f4e2ce85a1028e450240ac81527a334bc3f9481789b644da40ac651102a333c40b53cf8c2208f48a353cd85a609a29e5c4ef02394f26012801904994f1e01286f106b20d448d7835d09c2061a9e2c0fb0032009c1f5934107d14f0e18b8266a783088413353bf98f631ca9dec0e301454eee0f6857ca60f085c98353b980a204b2861d0c321a21914835537f877a4862411d37f10463dba9dbc55709fd4ed607780eb0b3d4ece31086150c4e2f929d8c6610cb62e025c1c6290c2e2e0a9d7ca0f16c2045448d53ad8c5618a45bf53ab8c16188430f8b82a7532dfc3098b7a8a7f042429f4c3181ba30c29d3d1ed026d4e96021842525fd325e06e8c96a7470a7c2ed824b8446092a9d0c4db0a8d4e7e0f39130a73b0354245808aa7371abc56d93998b8200aa9cbc39708a210da9cac5f126311c8e1148722a68f04242a191c09177010420185c7078122ce24e93468cdb19b4459823f117519b611d823d11a119ae33580cb0cd94e4e3308718a7230b4c132538f995205da35dc6bb0dad4e36178868ea71715840e15389834a027a9c3c1a5030d4e1626784f0a6d300dc9b44ae3806e03d457153838386061a9c0c541030d4dfe0cb81911c6d2b8e0e48ae326e14df60e4937b81ea497a9bcc46122664dde69a83e6a6eb157c282537383621c3a9b8c19701a602229b7c55f1a254db601b819502314dae3a98768a6d3065c61e53678bbe4d963548502a6c7157428253618b72177a9afc56d0f1e1d8a9aec66106da46fa9adc35d030d49463679250a6b304b439ec4d9226d04ce099873ca6af378422a8d5ea6ab05fc9a9c2f706a54d46136900aa68b4d14826534f87fe19029a6c55d18e1086e34383048433086c10c868ea69716e42f053498c8218fc2dc85e4a68f15042be534584da406a9a1c5db19394d062ae8d12a67f09b476e4c2f832e30ba692c4d90aba34928fac6b90e2d35de18682cb22dd359e329809b090535960e791f49aa308fc9374d4f9a9e359c6a581931ac9353e6a78d51032a35da6a7c1970322353a617c089185e0462994c35d26514cf601a806107821cac399533b8ca21c3a99cc26d1b754cd639583bea65b198438b532b86da46828b0c35f22c14ca62aa817f03793bbe07a91b09dc309c47da4d699dde35a41388ee0a64f09b47fc53258d9e31ea991c2f726430d6c1a9531f890e114421b83bf263b1e543cf531ba2f20ff298cc4a307f90a9616c82a505d10de605f8378a62f0e84223531581ee06540b9453f8a7e4702989d1af04c544b61ae912ca61f037c0d2809ca61b138c1d786aea61315048c65307858a0962981c1d50261324e2a9844119254c060e780f903222fc297fc0dd00d14be61af81bf193203f48e052f584ca008406652f189b24bb636786aea5d30eec972c5ad0b914b863678514a5bb1a1427945a38ab6168a969c1df23e14b3e95d86890c8d4b2e3858709037e06f402580a0a53316e494c4d418bc2177c02a8d409a6734cc18252c18cb64afe2d68646a577159c29852b98cb216c432352b786be194c04d82bc87970f2c1ed802a83eb00640fa52b386da0e32958c04f01494a9e11a926ea54b40a481c864520854a8630b88aaa53f043418352998c62177a94bc6c30b621a3a94ac4af0cf138862d5868e9c3b4a5471084511c394a5622984551e954a4e2598678a51f0084131465f8c921c9c32f92e6a51712ec2d35289821a13d2766c56108fd3aee7668ebb0326380a7b4c3d3099120b67218f69067620b2941c07500f20af415b865124b94a0617883049f9301d403b855f024e07027b2c10d03813c6e2ab8d129d973b1c0c98dfa905b01d403b882d1ed139ce14a8e729d7316b42e54e4380f23ae47218193032a3b2a721ceb900ea01e46ff81911c853aae31486d69cf3188c2e54e15899e13ca583c6b109b2344c3638d1d0dee2c1c372483980f601dc2a884db0a9520be00b8021048d20b67b2830d1d563c6c0cb8e1490174a0473c882d1016030409780c306fe20bc17a8fc890630bac15b482f818202e43e988392506498437f871f20d2083c418882ea507053c0a58f68a503209c4054f6580ea01dc7b18eb7032e38a273cc80b104e39e275cc07500f201dc7158f65032e3ae2413c37306d2209a93ec2bd24ef030c05c82eaa4e316e4357525d802e3e26010824c9cf320b406180c106fe49743e9882700ea01dc1c681f11ed2052c73c8f88a4bb202c09782f50d7a0c427b4c07500ee391e723925c9c9b0bd4938483180ee1f4c413883102da07dc7b44e479c9a3b3c0ca8e46a4bb49747b4527182da0d02936c4c908fd49ae2b38532a0d301ec03b906589c2152a42ec02f00c24a943e4482d901604bc03a807724d64194834882d0dfe1c0442e50698182030c1bf485d837e051c0e0482da0d2467c936927710ba) (ReplayFast.packedGroup 6 0x55361a9835500f25502aa5c07700f20d52aa4c35d2a82551e015954582f65332a91d52317953f4eaa290e10b0e3f4aaa2c5830b023f3aaa1cfd121be1614873554185fa0bfc015553f80ee01d40e051f380e647caa9ec207038603740ae553b8b7a08caa31d463090154e624080e3099154de1c58b40aa6b04648f481fcaa672a7c8938a88aa630bbc182552f87421122a96c431257554ae35986f105fa16f43575523973a548c5bc51bf88624b3a8b6c5b10cc645b48df55298d0a0d8c3248533295709e4a5555278c5e1baaa92c55f024e1412a91c431095e1162a90c2ef0605547e33590caaa3b18bc5e3551b84760c0aa8cc5bd0b724c6a894c65b086244a4a83864704f20d8c344835502ce449a58fcb1f28962a22a50c5df2942179aa8bc4311a0609e41a883632a0d545633086130cf1544e2068458aa23031c0f6919ca877193ca1d550f8c2646eaa86c6b30c9e44b2219c35d0d661bc4327856108655326304867aa577159c67692bb02ce1a24342864d0e3609e4a645509aa122a7aa85d177048d542632d8d032a0e191c13c83630d120d540b38536aa0f196c32386830e31541608a93f49ecb0454184429b860e0a6c03e8f64aa070ccc3c155018a3a53fe31386daa9fb2aeca7dc23b1a79509659c8b1724aa50929a9c36326a553e60b3923ea9ef198433e54f586c60e2aa79ccdf231553c65d794e9177d53be378802b05fa4e6aa76c3dd09f953ae1d09148a9d3159ca1554e793762f34a478aa4a9cb0f749a654e3821a1402a70c04b0139537e2b3871aa9bb07dc2c554db821a344aa62c6f1298935262a88d48a9b326f4a478aa6a9af16c45f254d5954e0db459d54d38ace4caaa68c6cd0b821abaa67c72306a153368c3835305b60a2aa65c4ad0b1153261b18354a98f07dc1c954c585ee4bc2a5dd4bb2501530e10d86d8a9830bdca5fc37b06a152f695c8bdea977043427f54b983ee4acaa5bc6b10de20bdc36486aea827504c14554b585ee0d62a59c23f1a7946ae2b091aaa82716f4a0954b1877a173a896c6f1225952be02a83eaa95b198c35f8716834302140d054ab82ce0d52a54c2411d71529e38a838a98af061c62b8354a94b006c95e54a386fa47c2669c1f119a533c62f385e107c233c240ac35d0aa611040bf88150a8e1aa435687cd06a6179423281bf293a4b4aa50c6ab0f99527e366832ca4e31b3c938548b8de20d740bf948aa93b024410381bea9370c24182868d0d0e13d42e386d6a93307c41c954978cc6292aa4ac6631479524e02680a4a9230bc43c0548f848234f2a46c3bd1992117414a937e902b15541ae8814a917151c34b870ea913021422e54878a32521608a947ca907013404f548183ee0e32a3fc51928fb4b7436c547b860a1a3427a547981c6027a76dc23506053b167628edb0326384aa19c6b9286551de08a84f2a8eb1bc417b917ca8e70e9c24d844898af061c62b547185ee0df41a8546f86a207940c3546d8b7251ae36586ae99b31bc466c546989261322a33c0bf265d5196951830505e2296aa31d32f0926120aa30c0c9070d517e013932e99c715741ef8ce2a8bb4d242f3545b85a20a42a2cc025004e0a44065932ea87f031c064943ea8af0b6c0f28384a8ab04349515453896618ac33c5451897a0332a27c6b10e3e1c3aa26c4e30055512e360836d0e31512610080cca88f04549515445893e0b74a1f489d913a1932a21c3af0742177aa20c23104461782a1fc29100524cbaa14ca25285228b2a1ec5190a362ddaa1dc3d5253150e60f194378206061aa1ac36d13c550ce28c86d8a86303b4264542f84361b5aa16d30d265d4d863179360a8571afc9965429a59e289aa13c661177d3efe83f8fbf0b0a420aa12c5670966445aa11c4cf2575508608a9280a83f00ac17f941d89ca1aba423c6a9108d506e0a184e5021550665f0856717a9505e00e824ca82b0da4582541384461792a08c4bb0b39503e30f86daa81b0154241540b87c2502612285e4a80f19848df540583b60332a01c3e10905500602a82c0a7ff187c8dd516f80b245ba9fec5170a32247a9fdc5170a322e129fcc6c70d5d4fde31092e8a7eb07dc0cd53f389661a029f8c22905b20a429f7c0fd02594fb69519162a797076c1074fd98446093276bcfd90b02161c87e84ef1dad3f669e590f70b063f629f5c5170a3228529e5c4ef1e1a160c76952f98ab64be261bc0d3186d2ffe0e68bfea6d300fc9e546bb8c1a1aea98fc0d326d13fee1cb931e9dc33b847e24e739ce63fea9f4c4e119f54f9e06b81fca7cb03ac1074c3180ea30c29b6c0f726d94b3e32d92cea5e31ad497851bd81c646f28a1c209228530a606a8c28a7c703bc915523585aa48d256fc0f915bd34b61ae8d2c98c303546304883858e220a40bc555102d4f0e11593c2a74701549d15397890e4e5a459c1e711654f860f39380a6e300dc9b84d678ac2359a8a3c60b228d337e2aa8cde98b7078462d481f81ce207a3e4c0d10f911f1e00987c698fb01bc3778073231631f29eec6ef0de2062c01391fb01924cbc0f2807e8a7f079c29f52ff8e3e4982667c04325fd32360f38c8c836f012c0db4805900a028400d801d0516032c224489d8d1214da40bc17f0a9120560bf85470d5a461a402c0bd017e0a2c01484488fff128406647fd8962162222dc81508b6))))) (q (q (q (ReplayFast.packedGroup 6 0x1c4437e8d1786661b9a388c62f07ee345a321c643166634ec54f4643899e330c89385332a662c7c3888642a33b2ea48948b8696bb2edc5e48b41099e14cc5ae8aad06da54da5aec6c716ba19ec3048b9096bb1c54a9b496782fe10cca868b5d2846196c8ce8b6912ce4e36599944b153d259e32d817f06ba193cabf816700ee330c214896714d61b04ab887190bc20d8cabc49678ac2512c9c68966a33b508c32d919ca7f7196c2b0938daae24fea321c6432719508e2b0817f2afe059c03b8bc913862d0426795710a6e14cc21494a727f7193c33e867b094e182423f85e100fa08d414e52cb8cae19845ee862f04be181a5aed19f176e53cc32d8b5ca33b54345b48d418d922e4619986ea96d318bc37182e70cd6421a5aed19f0ac2193c33e867b094e11e41ea862b16bd20161ae95630de206fc9658075017a02fc8ce8c51100a06324d6c65b0d821c5a219cb5d16d210cc0408cdf0aca2e445a7865b0e3a0d8c4d64b918d660d7437885550e421c3c0bf95630aca35045c884b10b1a07c496580b9017a4d4e1c3919c97232a441b68b909a830d740bf82f7299a1384367952a97232e9c32d871c971313843574b6996ba2d0c0408be102fe0d7466f85650cb64cac38e9353155d2d9624e84488517461c1a982db05152d76040843319be15944d68a8986c6469a4d6c35d0aaa05fc1a986ad0b6b51cc2a544d19a82345c2a5411186aa09e432440818866020408884d1143228c451c84b12a2a0fdc51a44d1822213445268433144610c42da8a4089a310cc088919f11361344a198a2c91370d7451f9129143505c6ac594a105fa0bfc1e54111886602040888171172a2f2c5ea889989620ce632d867c82e305c444c835d113649ac19c942305ee23fe8b683f71749226e5ce843107ee52f244ccbe1139e0d74935856702ce53f4447c9cf05ee0d4c1b1871b0c9b1a1ca8d4339a8460ce20b8d19f2b290446040811102e250cc326488d8dfa179a32fd16d172119368cf89ad175e0d7432694fb1525193617b916d07ee2eb20b8c9b917920d740b894fb153d05c617b916d07ee2f1a088c43301020444a198170843316e42f141718cbe193444684cf224e063c19b8adf224e01bc218835d031e0cdc35c950905e20c4c181830500b6086401e8170911b268ca7d8a888c9b0bdc32f84cf06ba2234218912702ce461c13c864d0d061a2c1ae94cd00361b5c1828609021a55f4ac5488d85ee45b41fb8b988cbf46ec1fb861b17b915a60d1816289a70d8ca9b411189a604448cf85690cbe26d4a7d8a9a8ad304441ae85688cbf10c42dac35d257515a617b86b90ace1c6c1b183510e461352269c111233e2e24268c6b908bb159c11bc65b0e2d04468cf8111170d05c6895868f224e074c2da80f702e104468cf8bb706ba44a2040c4330102467c9f581111446285451788ff147104460408433233e4fec9f58111046e448c4ed4237846e23fc89189d4846f448c4eb41118102467c9fd93eb22462762040d3fb0866467c1ae8b5d02220d74a19845d16e22a9c5ea888d111e26f45ca8517076e12b417884f109ee117c2c484590d1213442698117010212342b48303046e0a5432f445da4d60ce422e85b78a2e23fa22ed42317090ce65d38a9125761b042b382f10672190c38b411186ba467c5ae818f066e2d945578b9d16f2226c44c956b17962f84a9182f1076e1b04895868f08621174ab481d30b6e16d401b811102e305c4913801496cb2d9428d943d16aa44a45b44b65a2462a2453d88ff153d2d76a898b6516ba54045d84b6596ca564aa89cb8717722a545af8ba9176e10c435e86d92376101ca8954238862508aac4c35d099e49ac9c284f302ce0ec4086956f0f9a53342f2801b2afb1c24acc5575942e2894a14ca2d086250a29fdc4332b124feaa91cb9d2ad62f2c8938be0a7f7467caca82f706ba548caba87232b2e55bc3e694cd003600a414483e72826178c38486092afa133cacc810d09e64fec28b912916b556660de81c101be0282acbc2f7069a13560a084d4aaeb0bdc378918706a2059c1b1926b172a2dc4aba83b70a2e49c426684f0aa472e745bc8be1076e548aacac35d17622ee4ac9cbc32a5a2e2aac8c4cf224d563e32d86788517504c145958d803600a41f3558985ee10cc8cf835d2b1233ac28c851b287a2d54a8b8b68ab1346ecac48b6519d6101c5af558baade1f342f052718d6649c2ac4d58916cb33ac28e8b5116ba54b45b25589970e2d7c5d48bb719d610c4a89558786061a1c36c526b899e49aaac2c35d2ade193c2ef85e1079e4644aa45583879e1792a01c5610c9e025ca0155818d821c6294dc6cb253555fe2b0864f003a025c1f09462aafb2f545b8957b8cb64a4aabcd2eb048e0bf41a853938d824e4aabbcaaf0a2e2a0aabacbd5248a2f4aa79c8b329e555ce03b95718b7a16ecaa4556f8d5616f4a665567aace2ca2ab6c35d06a6558417e9548aad72f2c2678bb8aad313d45dc53eba7d628545208517145d4faeab493eb0a3a2822ab4ca0d0a36289aab3c51d1619559654a851b14f5558e0609510902b193c40a8816a4db01d403d80b9018a49b2ab0c0772a99557e8888fed0b0a446aaaed54106a1556e11982890199556603b80212999555e4099548aaab12c42598a06aaa7159c51b5551896219e2aa7c1df0379) (q (ReplayFast.packedGroup 6 0x495632d9128a48316b432d91c58ace1c74935864906c652aa269c56109a6280c5978241187e31c458b83b11e39134e36385610d62196c2698c3f09b231c4689812302560f34a7791c513ea2c5430594a889a7188c26951c58c424a4a894c6230cf52c7e214829d00fa0a5c90c864507622c7c33e512786ba461c0e082ef253d3c7631085ce9db74b9c68a93968537090414d421b84361c6a2dac17f0aaa3b6c27085b49db715540bf86b106ba1b1c83484e1194a110c7488bd197a25502748c6f1248253325fac3330dd12f46092809703812d762aa817f06ba55645b782012a22152423481be963f129c23d4b0f8b5a19222f6c98729522cd22d8c5b10d86196412b85ec950f052c0a781bc896f12dca284a1984820c0a22cc43108b1259e540899d291e284a44dc58108b120561dd9384900b0ef49c24711847e451a32fc4b10d01134e59589f929522612219d2c30a290a2e1db90f521e2114c74841118bbe01541234081810205fc088835d09a610cc51f828b16ba259c31789dd13fa28f41b6924489a702040bf843309a62d742dbc6090c5e18d440a44d381020a2e219835d02fe55bc2aa8cdf2ac62fd414584d289a30324261433988524712040c11109a228fc19c85b709a2020419c86350222554c51084b10222280c33e866114924cac38889e289a304442688a31067216dc268811111322862268c3390222134432f957f0102193c1ea86350bbe16f42dd95568cbf1344088889a89a30ce426885b787aa55fc327808106ba18d494494a089a3020419c8111233e55d426784d105ee159c89589ad13ad134631a835d0ace545c4fb932b24d6275c0b384d08673020419c862f0c12044440a8a3f292a19ea19cc111233e16dc2b0957f0c9e49b419c8a3f144e25645188b5d02ce330c21493fa867304448cf865f145a0ce4504465f8b6e044432f8a3714160ce625983388cbf2d742b3864382ce486a2dbc5b70222286c8cf85b70222285c2db8111143216dc08886430a2e27dc2b3932b2b120bdc4eb46438222281a2dbc111233e0d742db8a3f225228c22dbc5b7146e282c25683388b6f50a42db952d142505c6acc804f03810446219919f06ba190c088855502fe337cab18b5d09a62dbc35686a10a9601ec5e8817089a705fc1ae84330aaa337c5ae82f70d925334ac5801b0dfa2014acc81550dcd044632181110866467c269865f0b721b143888b1f161e196c543929b16392a1ea25929b150d2c3e1ae8edb1e39197e2698643022210cc92a8d4106ba4b2c32f86ab05fa0bfc89386bf0cc616c438c864906c609e41aa8077161e1f0437e938d8796177a587d12709822c3a893caa3166e446632d944a961f19ac3319127161e2c7425886152231449ea25912714f14b2e95d8567086252b4591932b1519197e44c865ea53712c433e525589a6190c088929b233e55fc5ae816700ee495496583cf02f65504327835d19e208d469e916d15454b2e2b3926b295a196c54c944b16594a6e3218d4108654956abf864f2ae2177a78ed2bb24d6159c2188b1b26562a12269c643022210cc8cf84d30b721b143888f1d1db7059c1ae8bd12b1617841778eda963f10cc36285b906ba193c2b0957f28762d742f085df24da05e41e795492af208844be86068e2310cc2dc919f296e2c7c3884bd18dfa1b925dfc72306320d4258fc35d05ee55642dc864f2afe17842ef83cf2a9255e4110837b2535134e8cf8d41163e53c41ae8bd1177e49540b38b392ade134a92ac56724a92c7e8cf864f2afe2d740b392cb163d2f469358b9317a212c4a7b52cb87aa4a26ab985de963f2c7ca7851278c2a205278ecbaf24d62ce469d8aa4975f2ebc59794d315352fd65b786ad0d42152c24e8449003a0e84acc8bf50bca1bf440281550dd12dbe8c38f1d06a5190e8ce8642902b1a0433d84b32761190e219862f0c86205466f856524aa0a2e219833306ba05fc8cf84330c6a0bdc364828b0dfa1ba240ac4330c6a190c260862f0c1204448cf94f1163e059c5b7833310292dbe893866b24aa2efc2b2836d2849205621986c916dd190e219835d0c8605fc40a85650c5e259c92ad2890d824cac92a8716a51350ac55b46438222467c219862f2a1a1b8c32186dd0c9e18d4304835d2afe2c7c0b3956f17ea17945b783cf2ada0d8c893cbbf0d821c649f993b0977f2a94a748ab696df0d7417b8b69a30e1c8c8d64b1fa4d62f445b7866128a5190e33582e7177e198484344d385e234f41c98305046a07c408685e10e1206f2088cb690c8610cc1ae84d3233a2c7c66f85650cb61c5c38e868306c6044258fc35d0cb6134458f91292719134617b91272b1505c6ab7817109a146763048bc98cb619ea5e3c9a3225226e2269cb6906ba190cab7843317362d045e384d319be1594a15932b17ba2ab436282f706a653341b192cb0e39134e4e1919f176e0d74ab78bc9099e134c13c8297053208d403e85e10bc61c241d892890381134e2698354978f182431a8681095e2dda5b4c64316ba10cc3218bc72a1a196c5b44bc796ba18243178bdd1733198433d4b5d8ac2193c1ae94a107aa0f84936958492cf55bc27094b68c8705fc0b38433233e0d74378896716ba467432182f70d922e648b69423178d1c4638891278dfa1f025ccc6c905ee1bc4267912722da2e64a11c62f24e2) (ReplayFast.packedGroup 6 0x2c7c040823117b2224c1ae86f117a226ac35a855f14762c94554916d17ae1b3426c8d1309fa04ac9cd4b258abe2d024d5c9bb163e02041188bd9043a2f6c1ae8bb30a362dcc8b6895787ee2f5a118cb1f043a02041188be712ae14648cf8bba92af020458f8231043a33ac5f3423184622c7c040895705ee2e4c8cf89aa92af467c1188b1f01020d742bc89ab0d9e33ac28c8bab0d72159c0a0871b164a0d8c4ab49ab99d6146454b8b2b29a62eaa118cb1f043a02045a4823105ee2ad4360836d1726537c5e74231963e08740408b4904621ad4452835d0de22f444d58bcf0ace54b45d1916d265613645f28b5d156933262af8cd6953728b454d948f13692e3e5c784fe94330bbc50c4baf8d961abc5c8c5bf27312d76671947529a200aa4d5c6b506ba136c0bf8e910d9e26aa4ddcceb13752c7e9ff89ba944345f4a68954893570d740bf89ab19bd26ee8cf8230935715ec5b749578e460cc2118c21d01020d741188bdb177a2f9c4d586ad05de0bdc55a86c113762f3c26792bb2616255a4ddcab517ce33dc2b289ac935708c410e808117b62ef45f3835d0af22e445e7457986ba05fc2aa8353230e53340148cdf09c2558c2bc854b23e252742244231843a08c44e28a411356090417b8d3d155d26ae10e8231138a29041208be113760d744d58bcb175e15845b48279163e461a4d5c21d04622714520824117c226ec5ae937f1739223e2d6829b8cb61922118c9bb043a0d74664829b139e20244c789bd0ace54b44ab89ab0cc61584995926b139a25bc0b382f706a6461c3e694cd06fa1c8c118949d07f6556a14dccc9043a26ec44782ef05ee4a6c94f926b02ce133c1ae85ad24821a3c2b092bb12ae1b04322829b13c9223e10e89bb19920d745108a4d17aa523c2b3926b1576059c4474a21843a26ec664835d22da4b2c5109241172a288c5d2895724d62c94a5486cd0cae059c39186090c0e08c4a664a2186ba08744dd8cc922da28840b3926b14722f4c120921907760fdc5b84a21843a26ec664835d2ab2461c3e694cd0e462882965d52d255f4dfc1208a38a4834a7c42f9240944316b41ae918704f219241a98363046245b42b0949d14420df4aad92af0ace1c6c343829b07f6525a957c3fb17a528861ae918704f20d4c5b7929f03be133c2b381bf144201f49ec89e4963f059c58f8cc2999308741ae817f0aaa2e4c8c392af04f2273c664842920c92e4e2aa817f0d5a152c8348b9328e54abe10e817f06ba461c13c92af16d22932957c17f06ba461ca66823100361c8c13c835305b60d8caac821d137615545ae8cdf2b321594ab1810d161e4d4c32b8663255e0ef438d868509e94abe5118ba529521b3c304860696bb0d74aac817f06a6461ca6682310e461f342aa949d16ba0df4649955a96bb0d74aac855502fe08745b78b5d2a221c84a4549bb843a2f0c5dc835d255e26ec5d852af843a28bc1ae817f136e09045e194a91a7a182454e82f7230e53348b682790e4608c45e08b0f0d9a4aba640cc8109694a7ea6c8a38a5372934a478abaa483288ca478a90978f13bc1844baf97c22f2c4e2885f17392d0617885b5a9b60c1210ec21d010216d459e8b411552087404085b506ba28eca7a82f7137e2ebc1a84b418b6a08740408b3d22322f622dac21d0b6a2d044e18a3f06ba090469e8aad24820a5a2dad29b0b6a08741ae8bc7224f08f4893529b843a4a6c2698958a537158411e92558cb645928e2c2f7299e4f528b2cb1f257d449e3118eb897a30d740129544979b01ec0664b938aaa05fc1ae844317a12e3e086830494431b048d0868f06c628824e4c5650e3522660b381bc8bdb18cc3e0421d81020d742da821d0bda2e4c44c8567171e46fc52289c926562acc17b8b25175f09e45d0c23b052d2e3e2b38ba126562a2c17b8b2504f2196c8b2864891332f3444c8b8e97270d745a38b212a5a2cd25b4c241052d2886177835290bf10c4a4645ed810208742da835d0bda217c2b389bb224e2884120829704f25484592c56706a2461c1b181670e362a9634285329443159ca15932b144212c434086091492540c4f1485f8b6a087492a8b930962188c34045ed8bda217c1ae89bb164a280c120919f0c4652c459745ed963a2ce44fd8987048217b4304921926fe1f041d88b270dfe31c242fc983237e263210ec21d01020d742b086c70b6a467c42f8b6915492e4632d895696d3159c3638b9117764cac9358b6915652e462b3865b12ae19ec995860917222a5a552cbcd0cb619eca25860917222a8242fc85f0d8e1ac41ae8b47166a159c32d8957165626b4a1584d918e2344c091812b14da2d14a3a94ee92af159c8b291c4843b0d7410e89570ace2a945d79127a65625b48cf89b524d62da60b38b68975f255c1ae89ba954b255c2b3821d06ba15842da932b1376467c552926b02ce2da44f18241052e0a7413c807d224d2da636382f706662da2552c6c7145a2ebc12082f7066646b437582510c1209d24ddc5670b5a196c38e95290e2d255e2da8aa512ae134c4dd4aa5843a0d742da9255146e090469e8297154a490613c82f70b5f53d41a8421d810216d4944821d131a253c269c623060f08fc75c421d8ace467c1ae8561031e134c9208a03048249ac0b386230b961a0c34585af0e360c1c10e829a89a7215426952899672))) (q (ReplayFast.packedGroup 6 0x41629a9c07b26a54fee0f68352a7ef417c73a82952001257e1b6836912bd134e0be84d2a5db138497652e38e1e4b8c0df53df831a1522268c0bb09a14f6602a85de985300ec61441118d560894088539983ca470265cc02519714d4e1d0802a95a32b4456a851b15d12b4628c8ad0a64f160c38a85811fd54c2e92f800b0f714be616d8290a597191413f51ef8052009437791c123de032495dd33300fd0eb61d68446a433559428e9218a55f05045ae8d23253f0b7c132529b834a06a40b2525589420ff2920c331066948861b4838c902f1554274817d102e2d942a548178aaa205c2a3844902fa45e290cca7714f614645414acd8d9a33dc35749e393c62b328d6c36914a1465e1b48a5e84eb08ec13a4ad18a3a2b428b2cb3106d22bc288dc6cf283940364cb8519132533de17c8cf69e3b267c4e28517136d3a4619a81649cf344748748715223533de17d802a8987125c26142e185c20992671d07921d20cec7d24cd78e2e1c7435f8b0906d22d32566cacd06e629ca669c4ad0b1d328681e900d04da371a5fac3cb178f1b3c27282fb0d5d2eae2af84df0056048c27f4b8b8386070410091c096bb1b3c8d64b5381363b32588c141064d2a76abb8a9c9537146452a4a7994f22c645988517168529e6ab3851b0a322c42510d02b264e36ca50cc30115b5285e560837314cd278e1b6836914c126ee59d8567168526562ad944e931f03fc08086ae931b081ca2448ffa05609c46d9485f8ac2323a40bc5550a89201617982f114b115ce1b494068ae312bc340420b8416033404792f889a713a42a344b993a60dcc4f34231896612c45a9420389a608c435a820306ba0bdcaac80810ab61bc478d84d90d9e4bc409584fd1d2215cc1e6885e8463134c367881704624ffc0408571139d08c69ff80810462134c10186cf102e23fc4c6835d05ee55642ad86f1097229341208297053a09e403e947106a20d8c1bd838d03e2201225cc0810ab61c7c3728609097126365018b4f04821c7c372860912db2f1c2e748ff8d9e02042b88bc2902f4ffc2d684d30102449c73c88158d9e15c638f8bf489731a041c984a703e2169a101c2f701020d740bf8203232e461c1a984b92945080e1ae817f230e53341018289102d10fe8b58ca1087e1df2269d3ff09a615c440a898f223225ba40ac5710102156c40a824124a92056502911913c9080e040835d2ac6080c2cf44d3a33e134c040871f102a26344b686c106da1c6c2b29142902b020438f855b17a21b1c37288150c1226ec4ca84cf11fe16b450b48ffa7ee2542269d19f01021c7c2ad86c70dca20543048a1909a6278c47f82412441134e040871f0d8e1b9430488150ab652a42694a198102156c4dd8a9a92cf1b2c30348ff962e2eac540485f8b8605e40d181a9045e52fc402c21d19a508c68cf82308f0302f405d83868ae70d74aac86f1144115c694d89ce846333ac118452b8d9a181a118c231100a0bdc34c82ef0102156c1ae86f111fe195438785710a5615cca6c84cf270a0ef45d38a910b5a1e022b9ca23149a257442f8a388ae3020417b86ad0ab60d740bf8cf70a9615cc2b8859700f611240df9353003a02f4050452b97862a745d885ad0f02196c95f852b135923fe0408bd105ee1a642ad835d0de223fc50c94d9099e4e141d883bb09e6043410481bd2716059c2998cc30aca10a453c86fd08f212ec4cf8b5d12cd29e62ad870f08e6168a50cca4d12ba338c51c48ff936e28bca478a9c900b02042ad835d0de2513c32a80810e3e0bdc3508bd10dca18244028a19102a23fc54d4a198e3e156c4f1c9e31756280a402c08105ee2f442d6871f0d421b94304855b102a26ec2698805099e286450bd2e5077652444b14805900a26569fb899489a74b941dd84d29377182438f830713f22eac4ec48ffa9ce133c4b348158ab608244dd48058482285c1208d3d14f1134e4ea8bab13e908c6040823109a62f445c58815174e20145ea48158462134c5c5808117a20d7447f808117a2335c402881516b523fe66b880511fd335e4de92af17292e2e11884d301022f0c5c58bd117620d74a8b4bd18ade337a269c0810ab60d743788655289d08c626982308af3156c2d342318102156c2bc8bd119ae2d3c5ea84cf270a0ec41dd84f3170a043425d8231099e156c0b3853319861594214859f034a11ea66bc5ad19ae39e673c895c99af2f44040855b19ae338e2678b5d8cb62d7266bcbd10af2020451c82411a7a2a9c3678ce316e212ec66b4ce387763c7266bca390482335c03e829c99af02042ad86f10412334e2cf85a70aea1bf437d942d22d52f464db91271785259e27883bb12cd2e4e2ad871f0412169a269c4d301021c7c36386e50de20d742ad944f0d6208244dd85a10b4e11cc9c5810d1726133427944d389a626d41738249047a40025d5d32b0d0215949ef44d381021c7c36386e50c122eac2698954975708f475c4b938d5e0eac2f78c72942f0eec90c43b9942e0ee45044b5da2ca13c42e3867a964b34543d34b1f8d8a1c7c31986e493771c7c945481786ba5564040817f232e03342208571102d26ae1dc921884630d741a98cd30379087625f84b9019902064dd8b1f010208c45ec821d17b626ac35682ef05ee28ec5548305021a2c945d98b418abe13fa592c51b09da2dcc94b89569357) (q (ReplayFast.packedGroup 6 0x1bec01e84ef023211f46888d2902a244ec63485a71a724df40e492330ee2306c0c78419084911f620f8c1c884b1ac435a93eb022a4ff449f851b2bc5046635986b5193e32540248bea807b573c35986b1007a327c20f8640807b00f408c95eb2b9e161c23e81511a2234242128c1c88fb57ac2c395cf0d221a5c28a8c55199e30746168d3918d2034c07484c301ea113c23e4c55883e57c260ec6b30d62190208cd5cf190e57b465d8cab02a2315407a937d0eb61d8c8f387b5196a333c60e8037032e046265ac3ff084a147c2c38cb4abdb573caf783ff2bda34440a88c6926fa1d8c3da851f0b0e57c620e8d38abdb1accaf655ef8d66011c126822304921c1c3818ccf0eba0af2643c6b3193e321caf6c249008e093411187070e06107c40f8ccf057900f6ae787050df615fc2d3803d2bda327c3ac8c86abdb03a4af7852f199e01a46558c1d005a054406981972a6a315201ec7050df6169c2bf95cf0d661ac401e95ed2bde333c3208d11185a054406981972a6a31a2af7d5cf07fe109428f8d110f5e0544914937d18d157b635986b1193e109432055eb8d661ad45d9823f144d57a61fb8638abcf1a4434b857b028a1452af2cd2900aa1f0a98fc1cd263d578e5af8115123157862378ca2abbf493c04455dd8d661ac452381151289300e60584171805576e0ea937aabb316ac2e455d79a22105c68255d581b25362ae9c2050aee1682514c6b10d6a2d9c50a8115123d0ee635986b5077228a2a1bd43716dd1af635e86d68e9b16cc3a647c38d661ad457745b38d221a5c0f087c2862716cc18955d18d321c1ca11880aab9f188c31586b30d6218a45bf83f70d661ac4ace55cd8c522ef2ae5c6cd066157264b395c787ee1902ae2c6c106e61c62ae1d39f0a89570614383569803006c60055bf809602927b3cf671a2556f616f8319262556ee32885e0a9db1574a7654a7a94e00aaa5fc4a5297d4fee0f393fa875b13841d650339b7a40cc1369002ab73073c0e381d31e4d56de384870b037d56d6014802100360d74aae55b384423272ad8c6b50dde1544387553581ea0724a9a55af8a9e156c0c3531d8e121c3415e43c1872e10e498e83c0ab5b4aec1d0807eab57052c68955a989b233eaab1cf1b0aae3d9e02984fc9c8b558c7b38e44ab4f193c2f355a58abe140aab1c1971c8938a60cb81911c5153a6564837314dd3dae14a84552ac53926361825729d131b62b38aa50e2d30662ce80ed0b41305660c8c6d032e305260cc19503223062718ce31032a06447244e319c62065c7b54eb79d6e37f2768c01d00d13b267068ec303263b5275fcebf03263b4275bceb703263b22722ce45032238b27b3c1951ecd5676314959cab4708ec11e8a46ab4356844ef823b12d1568611f823d1299567e1b98e46aa17011ca85559d8c46185c5f2528fa51e0332acdc03300c1566601183e8ab2f45dc64e559581f205caac9c49d0a824c5aac5c529030d56268d78f7e8cbb4f7432e55858e6e1e4c28f557d805e0182a97c4932a5d55e62ab85a6aae70064ab9557783ce0612abac07100de38aaab9c02707d128660148027143155c689d85a68e871e643a1556f808e093412386510bbd55b607484250992333c2608493090155ae38f85a69837036c60d55439fa6550aab4c5b90c5e1782ab3c22905b2098a977c2d725de452aab2c3af0a96151c2f1956187422d92604c49109161622189c3132ac201646045563aac6185c1fb89a6aac718ac4c843af8d52151c2a583af16c95586187831303aa497aaadc49d088d556635686a10a29555e2b6817324221ef2aa9c05526a535162318d44aa931c7c372554591fe4212a9bd54d020600aa9b9c285010106ce0d99372aa67194c17347a38f0e1e8a00ac39700820052a96d1af04cd54a62fb8c6aa91f00c407b819101ae05cca478060aa47075c9bd551780f20b64066551381ee071c0b94c5f8812115462f55118b0607349f3550982064f823a8c0310ea1389627783be9c33038c2498463013e00742234d4d9c4a35341388e18a74315449d0550186ca4a72a7ec35d06a553ce2ae84fca9e315442a254e985ea0d9418754e787ae3522a08c5592821217e04d885ea817194ca054d0f8c9e343a618c1ed1861450e38f9142a7c7106c9f1506b8a9e41aa269c55509a5522e328948aa3df1bc48f753c7a31601fa5f6c0e317d935de17e93c698eb016c6bb4c2f81c631d223ec037185d11ee23e870908f55366202803500c135960378d64a99f011c8d154cd80a60f9aa5fc2d7245d3ec62b391a09dbf3ec476f8e53010e3cb27bfcd851eee09b47bf54bd86d21c62a58c07500f61202a56c07700f6152aa55c1432953495428a54a799ee446aa51c13b065952860a08cfb293b1ab46914c5186ba01dc03c80c101863144ab054978b760f442ef5495a6a6152aa48c6ab0d3a0caaa47d2110e6541a62aa90688c031804357521983da0e1254ed219153952368a4807ea91716f412185e0a8eb5104148547182fa047c0e0545385f64702834d069102e00aaa28d03504da3702a24c02b02f65532581cb0325cd414e17b8b5c87531b3c1d45025a04a37b41369052a87b077c5b7542d84f60a5a835c56f19b93a0e8078e83052a41aaa14c3d109ba140aa12c68706815076365941ca84701dc03c9186a0b31c040e14e739ce6) (ReplayFast.packedGroup 6 0x1b2c6b28df7242612d42279309075a1452909c7a90f4a48cc985514d890e01cc06d841f191201a47039213003a4e5470996171bfa016c1668e0302a238346fa8587080207248a65617883e17dc8b983fcac2b039c066561380e20b1c91d518f95b6463ab08c48b1c25583e05f8068ac1b1ed4292560b82b2380aa52d4a500d1582618c8e02ac0f10649414cbf861637fc65f8df6aa5f1184a9756058a82462ab01c35d271558068fe81cd0a1e383a8fec14f1bf132a60a88e028f3b1e7465491fcabff105c9ca55fd86be023c0e14ebb8b0e16047d94e459c8a3aeaa0ad415169157ee595836915d553a64b88a6d06e62b1a4b8c36d06d2296a4b0d4e906da0da452e495f92be25841b98970abf3141c28691ae9e4f3c8c2c08f269537278cafc836920660db454d55f9942e1464794ca6b06e62b1272cc35b1cb1386e79482951c3557de28c89fd0a32045448555f59662244c08a8a049a4733dc69155eb827e0582af4c09d0ac211e2af2d2131e012c0e5818f0908aa382a581c45708a2382200ad17f00291f3e03582c90c8a123c3e78b0290e31acc43855dd803a0ff2aebc0db091645ba897c071225d4ebe3ad924711052176068885c9453012c09646258d661ad45148625275d567e3d38d15087155de029812ca01f11540454dcb88c651ca6cccd99201e41041368dca9b3355dc138826f1b3155de7f982731b4539661ab81e506a10816102859e9aaf39dc6ab82711cb154fe0f3853b23f53b867708d8aa9630444124546b9c8e22e26cfc26f04e2367a9efc4cf0a6140ce1b4836d14b136860838184912740cc6d088931b2d46b61b691aca637064c61b4da1a06609cc1378da09a2f1b2468b52a181ce4a0e0248068a4db006c01483ea9d970454a3d4ec989b251aa720c4150bbd21d608a8304905b193c41646118c521842411c8231d9120b62ae83dd296118463088e408fcf0f5c63846119d96031406180c1017201ec03a8023003e005c03c802100ee1824936931b10821f0437e86f30dfe1c0443b818d2506083c62b838510ea0ccc7f8826505d6202c416815d057a45a43088419048e178c3f34875987e136427e83d710e94a0e3639282a4db49b430486c52507467c37286eb0dfe1c047f8953ea4db03143628ecb0186030403d801f00f2008403b86090dca1bacabb86f30dfe1c041999065031a315c131880b22d2181a897c2c70e513fc603a801f002e01dc0968155037d3b2e3048f931c813b1e329912e9d6b098c3034e41a5420fdc315886e9c7f0db472348a985d64a0a44fcecb1d69225671f8f61032a3b1a449c27104e63fc2443c6091a812216327926d07aa52c2422c2f72845210e03c807705ee0d5a41ac1951c8120ce11a8d3c905b01d403b81b90fd22114acf88348fcf01d403b81b910661f9c416884290ef0314060807b00ee1b1caa486e50dfe4f7a43ac877110a182c43a48858c16224c44f91bf110921de44a88a9110e46fc43b55d1832607f2ae7c07900ee0d6c1aa5577818a030c3384cf18c9e33c2a04c3ef18e611fa9b2c029004e0c029a7c64f0bbd4906090813d02c134362ae83dd26ca343a684c02709ce3294abb85449a0b0d6c68282872ab9341601581832a99325632883e32811321e15f8bfd81c2027a3a6c5bd0486343a348c34f0d5d0e462c183908b67188494a43b98e0a1bec2d34207880a5792087c9d5022a237201ed5cf021a081c1dc803d02c2107c688403d8772081c087803d021a1a442d983f50e991a4634883b90d661ac4af44691ab9e33e21dcc03d2b9e0ee40ac8c1d0d22302a3a6c7050e0e4f94075953f17f91a4601895cf007a081c358810f07721d3463480f50d2234e406c80610e6248a464381348d231a4434b8515094250c25fec6910d321ac491a933124811d36103810f007a573c348869707fe145425083b902b23254605840f286234e2212d3310c0d0ee635986b10c823442103c1412ba200f40a7814d17fa573c68883b9084a32541038d0901b23412103c03d029e573c6888207021e1d34065841b0991341601e814f029a2ff401895cf00c21cdc3c991bb0a45325635986b1269d109601e814f2b9e13bcafa43b9807a053c0a68bfd0062573c0ee810f041e033c0768d09081e018439b8793077213bcaeb8424877300f40a7814d17fa103c28f85810a1e3432087c03d2b9e1acc358857f021e053c0a68d1117fa00c4afa84ef0812147c3c9873700c203646168d08821f573c8dd95cf007a08241dc86910d2e14542b28c950d621ad42bf86b30a422cc449887af2656043c914813518d257a43204c95877200f410495cf192a46ecaf54c95807a082427795cf192a173caee4c95ab9e46ea1dcc03d041a573c08686b1192a57dc19a81611a221c1434887030d2e145420f8595199e01a40248d05090613bc1dc55f7992a00f4106820503e2573c35895f723762812afbc6910d2e145425091bb071a1a4434c87070d620d8c1b4833113e6545c1a84c95807a053c35895cf0d6a57d42778a2f0d7a3252afacd112bae3072af9cc0b04da3342af8ca3b047a2562af7c6b10669307e02a8c1f07d557b611f823b137d57ae11f95dc996b1a2c1814c958d6a05044ec4c8786160cd262ac6b30d6218e2616c41b0c8111f6ac28060807b043401e815d02821ac4748411981ae018201ed5cf0e0a)))) (q (q (ReplayFast.packedGroup 6 0xb541498e050f3e1ddc92388bb110638246fb8e132c0a58923cfc2e70426352c609826d260e37ec18582ab1c06513c19a43c185a617dc97a41d9aace44e415f40058bd232a4708800507de076470593e3227e1254173832f191d07661b38ca91c22056c70985e9000a0fbc70482131a9637fc0ec8e07189231aa0ecc645094e123c01a840516060f042e2863a800b0ffc0028dfd195238440ad8e13059a106c20b8e0b1c0e0764b13878b1bfe084c6a580351c1658b40028dfd09161e7c03d80cd05aa4b2c030479f9c16122cb1682131a96382458183970c8a10e4b1a879e83b3128424d8e0f1c1201cc20b8e071c1a0ffc1098d4b03b258da002c5e92c4e0b4c97a82d30426352c8a68004995318441098d4b2c4e32a413882731bfa37ec701933125b2381470984a12c4948f68d7826499531844b1381fb85ae07ea109cca91c02084c8f6c15b1c2532a60738e008427084c7088ca90bd247b4b0d517380d245ccaee51ed81d258728f5ce011bf60b44b1151d385d20a4c45d4ca999521254705821323d932a670082131c2218448e9960b1bf2589c073878b2c2a4cc46ff82d51bfa01c410b8ca91c0a016cb1f8df5039610741868e0b04b258b4932931084273804073841f00d20074b0b82131bf945368a684a31c2647ac8f6c6771c2147aeacf9628a29b1decb1392f4981f589c2508e0105a64bd43bdd3cd01de382c3b0ce0306160c7418c8df523d638122f9c033023237e40758e008bd74aac7004395873e57fa197c4c50ab21322057c1cd247900360778c0e800b12547054001827a37d400080051bfa0c34702830b2c4e0e1c16a8e00800b00041858025257a3802000c13d1bea17cc0798001090a128424d84951c1e382470581d700e658b439440019c0200147058027015e0ff400f9627000203bc3bd8c0f2c31001601380af07fa17a42f9962d001a383c70683951a960cbc2078e010ec245fc2f5872f0e6e37f4030800504b10036b168027015e0ff42f484e5027a37d42f980f3182630440eb84890e5201bc0068df71bfa041c2fd40af815e37f470085eb804a589c00082d3274d02be8a68d4b065e45fc39b85eb1c0202bc000514d883a382c7008001229a58422f5c2711c22106c20b96391c150cbe09e8df501e604d2000c13d1bea01642f980f3004e000416b82d305aa0b447098dfd1c0a37fc0ea8071065e48ecb168e0b2606106c70885eb23d94c0e1fe85e923db4c0c8f69306800304f46fa85f301e6009c00f962718263044066877b2c2a033c0758e0b1a9637e40e481310e5245fc03780010e6e37dc030810702120ffc208917b1c214e9e97e8e130c060992985d62704e24e9a300d32f0892154c2a345fb8bfa181435745f3ac660b0c01282632c6617cc70982cf2c5517ce25196330586007c0129627019a17ec1488dff058e381413285f3261517ee00f82c32c66009c00c802518263044aa084e504ca17ec300563da6421c8c1ac5633858637f41668e130ce237f416684a31c2549fe1f78d4b0b021224b168e0124fe384420b8e0729b2076439887390f761eb42b6884b0a52113c8c6527f893619dcb1941d987fe1604b1681d3039a07646fb8df91c0a01dca6c87390f5a49fc24d92351c0158de02b8581091258b43dc87a5109649fc227918d0a5220aaacfcc13182257e47078e0d0b02384c1148dff059201c4245962d0052006cb1e83fd2a520ffc20f8e071a96015cacf918b09c246bc2898df503ae58daacfc48b094e3824581927f0c8a0e5cacf563d9c2602fc1fa963d00d2352ab1ec40f27614bf6245848f1c164bf470451eb83aa58f48f59641ac5a58eeb1d8060ac7b075402c962d0002000c01981311bf648cc92b86031c264c4624582cf24754b2e02d8dff00e21cc43dc8e0323fb38140ea8df5039647f293fd62d094e3824581848709694536251962705ae585400b8611103e3842768c5290ad9303e16b927e91770b249654395981e0e54708801d103e38021cacc0f074e38241cf8e07072a3b447058b03090e382c201962d2c1637e47068587096a1ea43ca88bb2c793b4660780e91da1303e2509255181e37f430185f71c26384433b914d1c15474eb1382c32621453670886112c4e03a49988e00981f12842878df50a0e49542f49627182630448a68e0b2c8258b4b1f8e110bde17c48bd8e13059a35946078df71c0a084c03b834b00d22b348e95641a29a382c2458e13272a3844b1fc26f2c7b37ec3ae8e00ac77103c7065639a9b2381a165c2cb181d58de91d96358e6a5362b16c0d901b658b2b19d14b1c2558c61178290ac5f1184262562d9bf2582c6a5562bac123812b14c5f704c9589e05d80c705d63802b12c7151c1d588e14f82e889330b3c7008e1301de1264998476781d61d9ab10c4872c3f0e5c21c561d883a3b4489a561b8cee382a607c1d500b20c34006923b0e5249940078258801b002c0068c0eac33384c05e848b0922123c7058e0f1c120fdc8c5856f22b517ce05f80bb017a02e42f993a79a964c46b0a8e008be717cc1398e10a3d747ac988530b9c064b646fd514d883a03a40348213808e37ec7008ca91bea380c07381591bf207241378e110426016c0248e07003a4e5470982cd229a382c63b8c731c0a17a418693a704b145366fa81c91c1a036c8a684010b0e122c704849b07de) (q (ReplayFast.packedGroup 6 0x47ae2a9864f08860f3c24051e984f21e2c91285951f85474e042829ca3a30414180486b8cc221aa8a6c071240d436e26d8f1b0ade32141d0952f11aa051c2cf505d99724ee282dd36518f516c630b85b095ef0cac19682df2479271e814833b206926ce2eb863a932716ac632496989b2344c27e895b80a62bda4a6d05920ba264c4a6895b13660ccc4b449b385ce1b1c4d986b10c1249843798969138e18d45cc899a938f05044e38661210e501c1b18b11293a46bc17049b38c5e18cc4cc496992d226644b1836d0c5e501c4cd49698c6a18cc4e3935d12d125364d986e3129a256e4c0863321b6262a4a6c60912da2544319895b0cc2512ca03942b129a0d8c2b294a0936749844d9860912da2544319833312b64d744a649b3930217b482d898a9327417482c8609132618cc5cc89b2a0bb417482c8519132618245cc89b30c62452e9ff89b0a0bb26dc2bf8f1d0c12257482e8631139625b611f896ca0bb26dc304851920ba273288dc23f1969436e304905d8cc250ac2c08678a0b71c444a750598966409e30486808cff198433f4391a34e0e44675474380760efc3a18088996b32d42e54b8f85e61c345c74d198d820db4178871b060a159c68c922126024b1a80acb3120270ccc9304ffd8f820cd27fbc1c903f93f861ea95a69f6b06140c581e70a8900ce24780329e93375c2298dd49e6738747a44e1b9c363cca7d5c0250052563467883ea9867014c6194fa988ae115486d40a381be028a7c0c4830aa64cbc23d4e77891a160c2b64e1388123846a8892630231383e60d91e917ed383607b87509c1712349024e09837e012c0de4e0780a201340e04e059eea0a547c0427d842e09f44414e03817203041074e01820251326ffc575092a167a6fec3f10d9e136435a83d90832105c67b844d24822d748d7802a9bf7570c8324df981fa061a6fbc04b28f137d67f08f9903263a5a6f9c0fd03b7076c0c34dad81be367e025809e800b4ecc0024d8b847e0c226a5cfa91b1609b47da4cf58076034c0c991ff02e532fe7d590150b06404a654cca920aa409c1368df29953367c6d682731fed31961de85c8989f1bfc2414c498e021c34ae94c1380a2011c0b04c11862e097c96c95ad2236463a607d35b06a12fc603d849d24592fae5f582951ffa115c7ff4beba0b6115c82e4213842639da5e6c2f728a52d4e218853490d7182c33c43d387a64d8a3cfc6510bc91e1e34e869f19e91dee07c8bf08eef0ec4214885e8ec3194c04045f3890217ae071809c8933194c5a943c185c648c2129c46529d5084e8308295200504c637f9058816b036c6324033872e480a007c47b0ca6462c2a98482800b4eac9d440018002084c6a580051bfa0b141368e011bfe02bc6fd4005800202d400280b90426352cb1381311c0a12647008e0b0ec200ca000ce010002001405f80bd0172589c07792fd1c16384c0078dfd261638442f8914a801f084c6a584890916383c7098603181d000600780011bfa04c6b048005017a084c6a5826923a237ec13985f71c21000600780011bea001406780bf017a02e41098d4b00ae4c2c1368e011c2237ec07780eb1c1637e40e481310f721cc41298003236104c60008df5000a03ac6fc81c900e201bc65f813084a7001406782132c76352a007c0011bea001406780bf0426352c02b8e0503aa38040778e0b04a637f4186827104da38440078dfa84a738041298e050067084c6a591391bf600cc00280011bea03bc70581d5019e015cab38dff2c261cd4b204255817a098a129c2531bfa09540028e0b01de380212ac2551c010c86110918e84ab084c3b08d4a84a70c2c0008df51c0a075400280cf017e084c6a5805704da09c46fd8e111c0203bc705800f82621ee491d87290e62499400794d904b2381c2f48c6a826300140778e0b000237d406782131a9601c40058dff02624e8c8bf8e070e6e5362057c29f05cd00060a08e01000a084c6a580011bfa1dec36583208003001470080eb1bf2143c70781cd01de382c2448e0d0b0e084c6a5840f276a00040678057015e09541fb8a7b10d6094a12acaab114e094e12987b8815f001470080eb1bf203bc7058e0d0a1e383c00080cf0426352c02b85e924fe382412a80ae8643001405e8c131822142c98940019c1a00141098d4b1c020f046fe877b0d961cc40778e0b019e02e40008c131822103c2f994d91bf6381c89c82210642463a1e0c7af0e62001470080eb1bf203bc70580cf0426352c138826d1c2237ec706840f0b0e0464a6c851f005a381c275832f8bb62faa140c53b030d00161098d4b1c0232a4708832f1c1600146fe82d30bee4532002c32f1c163804b138777000a122c2438e131c120b5c5e640059c0247b47008005078237fc162832f1c1658b41098d4b00ae1e7c038923b24ca4c1c3bb96270502382403d80cd05aa38141868df50a1e5892140ce01000a0f046ff82c5065e382cb1682131a96015c3cf80712476499498392a90f0e085c2f5864505aa0a041b98e048f3f380c7008c4f23f91dde1e08dff042e0b141098d4b1c060cbc705962d1c02015c06584850942126c2518e0f1c12384c2f5960103ae37d22f5c07125521e1c8e943c18426352c13691ea865f3804b138ca91c2212541e08dfd0f1637fc10b841b09920cbc2f58e1327c6001417582e72a66) (ReplayFast.packedGroup 6 0x34d456883f70db214643098afc8db3184c57646b9a55a0d6c1af8bd90aca4e7c36c86b9290e33ac28c8d3513f11b664858ceb0a3234d448346b986b6043c1af8bd9273e4ab42b2930123ea1ae469a86d914f214641fb9608a6032b1417988751a6a2ca2956c35b06be2f649cf856502ce043c1498d3525594b16580916329ba2402956d2ad1602458c48089f32a0a2bc2956cc9319a70da496292c6992757d49518a0497b30d7c1ad8c9115ef138428a4a8599d20ada4a3cceb11ad13de27b8a6113c64a7227bd28722c652e4480444386ca4ab2087c35f06b6043c36384e120d615bcab1410f86b60d7c221810f09ee279c46188dfa98e27b227bc35b06be110c087870115ee13dc1af835b0e021c3446f8ac115d207dc959901314a913de380870d11be043c57b8a85157e2b1427b8abd0bda1f044a386090cc25542542c7010e1a237c0878af72026045443a82f1100a0c247658a8527ea08d41d883bd02ce57fca324af791de404c69d88d8821f1c04386870b11be043c57b92d111892bde96889f713fa27e427b89f51e8e17b43e089ff140218244c944f7876e12b428b84f70b1e065c22f410f91be1b1c179810f0dca334c809926f060a324c43a8bd915ee18bc960ca17280e2cb2649cc9325a2496e48185171215334e17988df09c23d1c809926f060a2f6466984290a96059c963928711b52f66179887517b1334e1798305192613bc96889050f8a242a46fc4e118e2344c3e094e31bf625a424d83f718d5043e0878f4711bd2f6657b823f1655237e179926f060a4b4411f93e8821f0bcc270901317b2324c9378305021e2414481890b299608fc2b295c327d1043e29492c92442059c980854724b61594472810f2996237a649c907125634644704bd985e621d41828af71636299c5868b29250e06446694af7a442064496444438e02110c3e0468d8d1a0c12507cfc10cee3f1a221c35b06be110a490c6ab15ed110e490870d0e0e1be4380960b0c5e13842218c932ba215ecabd9065085255f42b2860917b21bacb0c961125824fcc5075611ac2227b2b0cd2c113fd55ee6d0917a97b318245ec961922362cf4abd8b12ac33446c5a34bd98c12446cb0c961b298e2f62b0dc6092c222b5c9f98afaac3323ec4a196118cb60da438e55d189c25742b05c70d1242324c22183fc928f2b245969447121d248636384e10e1a1c04abe89210aca558c66e49218f8218242f689210cf6198432d8bdd298e251aabacbc90dd524862f6892128562802490c5ed1e8e404c490942b14dd2486a599574922b24844918517122958265968663165d58060fb9220abff1c3438583af0bc9578651d88d103ee27faaeec7070df217ec19855d399d657d2ae8d4f10a89570e2708cdd0a8a3244937851522d208d41d3849b2302567e2f284170bc12a1654289d711be511c529557d888632142b7859d097653c2abad4e92341558e6488514aa33138468995191bf64ea41f7552fa35a2c5aa8cc4e1295a544ea688d12a9e3138466e8c9111a9538e3f384e118e2344c3e0878d07a237ec0a5862f24aa235218ac315070153660c89220a90b5214477548793da499c4fe53e9921a04545954aeb8e1a0d6c1af870119ba324464193e9082e10647fe816293df27bc5758afb11f6521c5824fb59f6a152aa68c121025200aa97ac1c725e9523e2ab92049d93071ca474e13806a384a684c6b51d91110e2218d08902f009440b42038b8a080aa52c4512c41525607394a4a66f01d499b547981a255f28fbc2d523ed35162498d44a8a7127c10f544d8322544a628c02318a136b60d78dac9be7068c6f9544980da55d2a1ac4d92ac547960f191e4a7c7128c377918b24f201fa9dac0e32bc1335e8fa8cd6a7670d74a244d77845235da40bc019102d314600b8c50a5db1bbc976528b8ab24a2a9d5c5bb2a314ea617c94d0a74f4d7c9bd53a3849208ca9c4c249049a088c98e5365873e058420c80e523024d6e064820ea677037c6515315882a11c2985d31526d64db2981c4d9233e53c40c352fd81be4e228d1c05123454bd606995d0a49b0b4c917472984ce099418582c30e51487e2ac85a70dfa11e2526c96707f9292602783a108ca0fa2522c4932c5d28fe0f291f08503079c07e81ad05011df62a0877c945b04ac0918b9094270f5423c4a0385be09a236bc39f243d1a0e36b86830d0e172418283b129c51bae5269231147e1bac5228a2d142612cc31086808dd7280c3758a130c6a4c2c524866b0cc2185c88e46eba46228fc25986eb1492185433f46eb8d8e18bc98186eaa3ff28dc0404a03a606280a51bc6532259280e9188a3f140628dc36386eb0c12159ca158a490c664fcc5094a03940628b636393030dd6480c3048b991491280e27086c7246228fc5098517145a332469a85511a9204840948a0326061bac97e8cfb249a15ec8ff4a039406404c97a530ba4064c0e19992fd94064bd6a1a838aa5b3023c07852cb82520f6428052aba4b20d42954c25f046549fe1e484fc86530ca419594392c7949960b685329133043444c52418b72343a918ca03071650d440a8a4d9a362932916c65319b1481e359933aa40b3c6c26c93d3226d480e3198782993b3064262859c844f089c2e98c9ca3ff1ab417b82f9030a52520cdc115033547f62d3913b02b947b632d866117d1))) (q (ReplayFast.packedGroup 6 0x47dc046442d9e3e38dc7bb8039042a15fc7b78dff2402072461b80d31f2204dc41182c70eb6055c8b79247249e36147bf827f0f924cc4216807b1f350c561ad810f06be31248fd801505660ac471b82ab1eee00e4077857f0e1a1c0414983811f2202342d08f6f0aea072c61b882302ae3dfc169928e811b00541ad810f06be31248fd82b305423e0c7c882c70562512471b8c5b02aa053c0ac8fa31d863c7c0e28d852bb601648c580d1246602347cd42b386b6043c1af8c4923f600547c3408d891a48ea00ac70d0e0200542d0808d029e4204380870d002a1684046814f029a0dac15582d3194102365c787010e1a005460c857f021e0a4c24a918b0c1a0a8415882ab05d60b0c159808d083a44ec6478c9c85670c5486e408d82ce07144138785042a0acc15d8f5b1c4635d4068808c85671d6c3b192470f1e220c15990e6971f00542bf810f06b62e3c8c58c770c1b429c84d860d1e712e3e0a08380904f41dc79a860d83a618323c2d0231e5a1836296848d26be0aea18ad07120323d5410a93af05750ace296848d0ad90236037852d091a20ac6b280571ae9005604680151d020c542ca801506be1c045c7816302ca0aa609e8a28802b15dc2ca808d0c1a1e141ad8293104e005471182bb0eb6491c73a82a1055639ac729821504da220c7308e8b05a60e1200ac5950c1a01740468785104e057402b8315021e0d7c70c82a905660ac451493b501e601bc82f90012136425c79c8215002a0aea54dd2330575209e0a588268f0b0174086850f02b90e461b483908c1b02343c2917f057618323c2c08d15361e14306c60d02a2388c1588f388f0b1e14086808d0b2a15dc1af8701025e05745ec8b8f06b60a4c73a82a11cd6220c9008e8a97b32f6473a82a1055639ac10a8e5297b30434097815d06be1c045c7cc972516333a54dc60d02ae209e00082b11dd918366b082b11b7502362ca83150afe043c1af835b0e1a1c04149860d011a064c0e392f5186e1dc401b802f24660aec413814b02ae35d2413ceb102a235ba046c5950aea15dc2b2808d20260e047e88a9b0a1e01f42ca81671046129c792815d15be03a419d88271f7a47a40664a9b8296055c7928d9305761d6c8bf924f0e6e2a6a046c33502823c9415d875b22fe484492791e70e6e02340ab8d9315371f24a3c844f07fe184c7ed8455231a3f8a309d1932aed023679281cf01f201f40b388231daa47f40b9936d006e3f6c267808d08aa14c2306c6130c191f3e36792171a45184e1af8293027a3f2c0c981c7186e00b401b812d1de50c56087835f06b61c3438386f90e020a4c26c8f1b291e1cf40908315028256ac0a4851110162864a6891a3235e328218ac73d22661c04a4785951e364e7ca1a857f062a055c7c6873d0afe50d478d8701291e1654899831502ae4ed474087011e36055ca4785950afe183679f82bb24661dc497a8fca87230dcc46d4315a76a1c1c37c860d02421364286913f073e0c542fc8baf09ee01e43088fed20f24434752911d0326071c06987ce862b058c09083150c2653448d7822f0721184e010807906020c5c1c8c3911c463a2c735827d1cc10e461c886131aea3c94017931a8c270aec919877125ea3f447de827d1f7518360b1939f02421364286913f073e183430980210c220c047d2831726863dfa309c1210e0e1be4a6891a32b11183626c87070df213dc7d28611175d13de2f78d08872307440e78f4483f313648a0913683e710c44fb410f8e021c341ad810f06be3214abe9472821f0d6c1af810f09c21c3414981f30d6e1b2c367839109ee184c0fc8a9b0c1a2e3ca5d88d88c1b46d4a4091bb12c246b430687e729d12a6e675851d15365204575c36d06d2274254dc8d3118e1aec3f388d083f3184c149835b06be043c0f986cf072213dc35b84e10e1a07e44f389d3236a0dcc38d89f51a6a13f42b28aea83f3138438681f92976293a309c35b03e61b3c1c8861305260d6c1af810f03e61b3c1c884f70d961fba309c70d09c207e4a5d8a5889ef1c344f184f714822c045a18aaf100a4cac2b28cdd02ce0d0227bc9e30e1a13dc3099163128f0bcc2da4613a9022f6227bc8d7290228121c8c1f30d9e1adc087835b06be0a4c309894709ee302454d83909813244c5ecc9011a3223b21c8d4330722241a27bc70d18122a6c38d856519ba059c27b929d19d61464560494797b2251c604d4811537278c54d8cea928f235c4a3851911952f665028ceb0a3227e2309c10f03e61b2c3098a410fdf543c51e461383e61b3c1ad8805021e0d7c365861310ea24fca87893c8c2707cc08786cb17720b26a878bb483e71c3427086130a8e4194087835b06be0a4c68d81f305921fbc57689e5171e2982576c56526551fbe270870d09fa0e8438386f92a3230fca3942c9a2c628140fcd4551a6907ce38684e10a8e043c1af829303e6324c8b141f386b60d7c08781f903e624c48b2948083e70d6c1af810f0aca0a4c29481f303f2145c1648add07ee2c243308cd685930da438d86bf290225241fb93fc83f32ee45208b01288e24fa0f9d2c51926334c1b4871d0e361a14343833f059207cc5dc8a4128ee24fa0f9c06f0b16537460481f303f21fbc4988ad309e6489ca2646d982162e4235cd1af09a9184e1ad835f02ce2f642b2939f255a1ae46698ceb2376) (q (ReplayFast.packedGroup 6 0x23aa413c21b13a11f6e3868701092a46e20f9c1f325a2044a3e7c38529411b6e38687010db51e163c285de8db716840f892208d1b501c51541f38e02404c0f9422d91e23d1c88d88fa83e7043c1ad870d0e0207cc2b2822d0b4e346c57c89f30db6043458587cf15ca1a3489547cf894e4a2c56e862b0d011b6e1ad8d1b021e2be40a081f30e1a1c0411685a70aca1c2c78d815d23fa2bc407484cf161644ac572928b199e01a400e94628ceb009c00e812c89ef08d49a542b18d56211a116c1f10726044a0f9c1130e1a1c04a4c85a0822707cc158811306b61be411684f705de0bc49788a4e89ef044c78d810d060a0ac21d2d2f1073e33da116c1131e36043495182b083e707cc089869d0e7a0e9438086f90e0e1c341ad835f021e3c6ca1a84d909ee19d42e19177045a523c2ba873d074a3c6c89f925518d6169c20c81551b3119d634e84d90fce338407d94a889ef0e9403b80210186031430887db107a216443088650b8619d40b686630ba23e9a0f9c1130e7a16a415887010df21c341ad81f307623c6c14985b9021a13dc9518ac689ef04342e4861f27d90ac638086f90e1a044c0f98a052376189c30f89f50fce27fa0f9c73d1e36043426c86c71f264bfcad58417073e145492a856509ee0bbc809830513a626b437541138e1a1c1c37c8701022616740f989f905621b1c7c992ff0c120cbcaac841b18f631cc317843fa2362caa197c14f0b410ac60f981130e021c342ce82b1161a2cc431391ba85632cc4253951507ee2cb20f9c35b06be043c089832f0e1a1c042d081f10b3a129c38386f903e61b1c7c992ff202618240a79559083631ec639862f05621b6c21f8ac72966293a36dd58f12210ac691889ff25d227d20f9c35b06be043c00a8113065e1c3438085a103e20a4c0f986db0f9e0ac48b147cf8a362af421f89f483e70d6c1af810f02260cbc3808293282207ca3c2cce1048a179a25dd48b27190e4620d8e4083e70fdc38687010b4207c42ce84a7072207cc4899515121d07ce0b681f28723458ca8a8ac883e7066c66181f324610cbe484832f1585044e087835f0f0a044c484832f164d044e3c287010722404c2b2835f0226133c59889f9120e05b429a834523ea191459741138f0a15941af811324ca241a089c7850e020e4480984bb02251b6e489851b120512ee2b2801506be12ec36d851b24ca244a36dc35f24ca240a25dc10f0aca12ec1af92650db51e16380839120260d6c00a81130aca043c149916315862b0428d84cf157a12ec55f912b15950e46087835b0aca0d7c3c283910f9e274ca238a668f9f0dcc3e78e4d164d1f3e1b98e4d065f511c4fd416995361dc2089c70106b605a438685a703e2043c1af82931a360cbc97f8155029e0564089878591de10b4560411386be043c00a870d0e02169c0f8835b0aee0e048fd85650afe044c1c8c3912342236a089c7cf142e2c9c4fc85210f0a05b43c981131f1e35f439b91de8f9f1f3c4e9843f14d11f3e1b98785022a27ec3c4c16d24351e1675e8ef71d5a35ac15d840f2c1a1d8a21fc16d033510b6527942113cd05a638687010b4e07c4087856506be0a4c809832f151205a2197d16312262cec158d5f5235105a60b4870d0e02169c0ac85770aea0834158835b02821b3c087835f23f6159438386f90e160cbc066842d087e02648c584790a0e0e7c67b95dd09aa1abc085825b19c2170a216c10f06be0d6c8c6842d164e2b044fc890716362cbc0b684311b024b5c937442d885a1b6ca238ac3157e47e456546db921224448fc8904885b27ec4fb91f90dd50cbe40787db107a511c42a41698e0215dc38685a7041a15d42b2810f0e1605a465e80cd17e211fc42c885510a6133c895886482d315dc38687010b4e15d410682b1028210b40b0401586be0d6c38687010526312400a859d0b4e15d4106816920261e1436d832f22c6279c159948515810ace0618141286a3c6c39e8155073e0aca197c35b06be043c62480150e021c342ce85a70aea05a4809878523f60cbc6759015167657d470a46db819a184436d88668f0b005438687012932169a306c271206110b6216801d07e201a2216c14106b60c54609806500864954130832723ee2a12197c141041a50d478d873d02aa0e7c18a8385019a2c4403c86112a52338a18ac0c3056733dc3e742b186b605541af82b123ee0e1467482df16ba0bec51493b9056d0ac60aa814106be1c1c37c949116222f1ca8b812d14524ee400b924d056d0a8608a8af082d31c3438080150b4e08340f8859d0aea15941ad810f06be31248fd829307020a847c992ff02aa053c0ac8f1b02d248841588ec31ade3be47588f0b00de074402b80d9057648cc8bf93110e6e3c54aea85f118d63c0a158d32b0557274446c811514a905a60b482ab11b6274c5348a67022a3852155c373234105ae02a832e82d347ec56088ef107a279c5618115019a3b0c6b78eb11e164f7c161816b02d247ca150c70118920e0438685a70b3a15948fd82a1055633ac8b142aba65633ac53042a185424cac1508ceb06d223b4553816d1f210a861508ceb14e50a8615081551e360dcc89195f51df10a861b990b4811b0e443c4401586b6043c1af8c4923f600547c682b305420d6c087835f189247ec1589449002a3e0c07782ab05260c541858141085a) (ReplayFast.packedGroup 6 0xd9646f8393071607dc1b289dc8e5f105c92a46bb86b60d7c46181f311a60a8438090131c922302221c9fb118a05b44f3443f8d8e13643c442a1802a043c1af825906b60a844f988d7147205b45028a4103ee163425984b1142a288c61f921b145d0a8600a8259021e28e42b38a4083e7096421f835b03e60a84502801514820e3e0fb8443071d1ae60f391fa888727cc1b48a0483e7096421f829303e6458c150810f167605b400a8b430526458c1a28c6d19da19145a741f383e6005412c843f05420d6c95194c7160107ce00a825906be10fc150835b0e1a043408a844303ee1cbc91081f28887344c5dc443f85421b2c00a870d0e02110c35c86e50c1218bc951810d022a344c21f911b176510fe38682a108861ae438096010d961b94317860905e60c1408681151a2610fa35cc443054200541ad87010d76531c3e086090c5e1ae23c4c78d2b56145235dc5ed157a1f94563862122351ae688d8afa88870a8400a835b0f121ae4150816d0e0217b435d89f50886404c4ea47e58c5e1f0235dc0150e024b4436586e50c124fcc4fe46b9821e1c0435c89fb0f821824317911b16691ae638082a1002a043c1ad86b920261f0431794c7153e52cc5e246b98e0227ac518901313b60d94a4042a184b200541af870105421ae4809893e8d731c041ad835f04b20a8435c86bb0bda24043f887e51aa2251235dc35f04b21aec48f880f8c564fca35dc70120260a8235cd01311ad0a86380835f002a096415088cf11ca24fc3e0862f296624ea150c70106b60d7c12c86b90d76230c15088c08d770d7c12c86bb11da0d7c12c870106b61ae415089008d771c042f687c10c1218bc35d47b7a236239a35dc35f22364fcc48d46b9918a244c3e086090c5e1a0e88d890c8c4f136427e87d72b51096635c862704b24a8a313c7b70d720d6c00a86bb04b21c343418ad50c4e50ba341c4d90fce2bec30f86828f6f1ae41ad80150d760d7c47c82590e162ba43db8609285d1ede1848ecb293608d41d885e715f51aee407835f06b61aec12c88130a321eda409c35f06b651f43db480f8d760d6c12c947f15811f5e1cf92548d770d6c12c86b90df21c1c38687d70d76530a3f7c4d91a2653441cf84fc8d7720f426c851d1a2613f455e87e707922b1ca6886bb29762b249d48a4e8faf13641ad835f0d72096438687070df2531c3eb94c30a3a344c27e88f10fce0f2447d94d10d7652ec47e93a911b11ae600a835b10aa1ae43c4c9ed298e279a35cc0150d72203c3f786d127d61e22407c0150d7227f438687070df2136468984fd0716204c1b18365074a277235cc855021e1ae4b0089fa8d73215412c816d235207dc2b386b9243627e235cc25910aa46a42b381f7101e1c3438386f909b2344c27e91a706c60e941b989d2874b04a426c86cf074a0e7c35586b929a1215600a835f0e1a233c675851d0a32231c46587e711a21aec1fb88d290a744ecab642c981ca14ba12cc0150da21cbc164825927d633aa3c4d4ff141909663978015021e0b243c48ceb0fde14644fc836904b2469a3f7c3f70fdd209e0b6926a8e5f1c34a6d461b802e5662164c10d0e1a344c30d801505921cbc368882710aa299c4298a790fca2196a878b2c90a70b24368835f2ba5209e1af82c9002a57dc675461b859200541af861b09d657dca0793e88c3704343868d1305924ffc59542c9821a00543868d130c36045416494c727fe2eca164c61b022a0054386810d104e344c397885305922a52429d4c70c350b2600a887d05921f9631888528c3733ac086870d1a261e24087835f0c36146493385671251186e00a835f104e1cbc47287e527fe24ec8dd86090c3624f4429c7070df21c2ca4592990b722fd2413c82719d5211e2dc879e904f1c340868d130f120054087835f104e578c28d8ba9125605b494e83690f11209e386810d1a260d7c3c485190a3a580448b478999d61c341ad835f0f1200540868d13104e2ba43dbd4c711e91cbe00a835f06b61cbc3db9123104f146447c811513d91ede386835b06be1cbc08687b71a2623d23dbc70d06b60d7c3978789021a00546898ae903ee1c341ad835f0e5e0e4c3c4c10d11de279c08a8d1315811cbe1af801505421cbcafb91228e5f005408782a1021a0d6c3868d1306162ca45938a170ace469a276c33502bd0a861b2838a84b3289c2b38a24822705b49434015822600541b68aed04b107ce4f982a11201005608981f306b60d7c087801509da1b6e68d8a6089db0da436d856509da499c4768aa702da4b22276d1a713c9096638687010b4207c41c64015a5fe3e4c30486c703e6044c1ad870d0e0200542b2859d0b42481419781f1083614542718c730c5e4acc9108a5514be29449748a5a802b0d6c0f9838125fe3e4c36386d1022600542bf835f0e1a1c1c37c870109da13ac26c8f1b0e7a4814086939f082e28642bb857518d617dc8bd85e90c5e03fc1808969004208440aa85210b4e1edc3d993b5043a1cbc3b882c3265609643c4836912e2362c4e847899f723dec97a8e5c89db044c9958f9303e6044c00a835b09da0da44e88a5506d218244b6942b12e218bc52e44ed86b607cc0898015021e0d7c276882725461e22276c2ab09da1e264ed88c10f122762276c2f309da2384549816d258d13b6276811511c61c742988c2b0c8a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1364477812111ea46bc015935300f201d430882b70426430c40348f5849e56b2477c8711a264d04384934b07d1230e00a82c090e30fac1f3864f269517f6024841900d20e7c20c86cf00921f0c05c80bf19ee0ff4195825f0bfa230a09ac047044221c409a806904aa02e405e80bf23961b3436185fd11de0e7c67b802b027630441d4920d1a45233e7ae8fed1d4a021c78948c3a41a0ea23c2c1c903aa3f3a394c06d00e638ca369cbcd0f6e470209ac6c3026a055c489812f0832088447a93c1253e241a1e1c0f511850b861ad83508563113c2244135919e088448282e124b24f040238265017a09342e280c306164a7c9c88913025e10641ff82470ca225dc20e8d41120e55bc3c28159056245a40799605026a1d6c68a872b0da60f0c8498fc720c6427c0ea80db00e2121c39443c3a1f63c44885803f09de0e5c1e146d3a3da1b4c83090a5213a426449ac64529491b4e3698eaa919f24d448293c1008e088413280bd049a091c32892590586030c185929f2722244c097841912ee1074483956f0f0a056415891692c0a233c85095d71f8524d6482822105c24e44855492f80e201b40398e689253137c28143a98752529a489c41904421b0c48988ef0442011c9e08265027609340618ce12add244e361890504424e4479d890504424e441708f3d083a19dc79b4907a92255ba482c6c311e9240ea68850091f7159447d85831e4d23ee47d8f5691fb1bf42d344e98dde13a247dc5851e4913a635784e909ce00aa47ac419044223be023824d0b7255ba36cc6a90db1239670e8f331c3e115c7a948df825e0724adc81d71ee1236e0ef820e919f01c4039907091870754897489b808e0932433c36b01960a82197c54f0e3e138497f86c70ade0cbc28a4855a77255dc2f2483d88ea328a162c04d049909fe10b82c504fd204e35494730a89201631a88408f6f303c1ac478983061cbe274810a8d87107cb0b85f7005245cc05e82648d7745a44b3468383ca0d2c6d045b581760324264453f8cda023465f4519ab4208fc9958988885b114432343b58d6a31621d2d25522d10d9628d8519132d0ce619c8fe90b02557a12ac25500d1098600c8063019a098416f835506010ce62c1955e86270e04aa08b6e854303bc26442598a7e4e7ca9f84fe845b079c24e91c3004e4cca0f9c6a10d56181a0b7c09b0ca6518a08bd4ed0d52343a087c623223500561af835b0e1a0964150816f022e240417980150b6a24c200ac16f06be096408b81f312920a8400a8711128900560b7835b06be096408b890105424a9c0b7835f04b2045c00a810f127e24e4267822d124e0c4c1d89385129644ac218889a862705bc08b825906be08b4493810f1272133c150835b12020bcc0f989490f3e252c354912b252e159467d88ec845b05bc12c835f002a045c49f810f03e6252449c870d0e1608b42f386091296196495c83390cf108b61d883d527fa4e1208bc01504b205bc150835b022e2c043869447128e2ee208bc259021e05bc150835b045a0c4c150835b022e05b412c816f045a0454275801506be043c940830914c208d411f89ef099e1c2c70a84f50a2e0ec40a08add0bca179c8b48b0b2316106c2b2912b195e2b9208bc2a1045a541408b4313a88e2be2116c22d06260d6c0b78259109a136408b82a10e1a1c1c37c8d1309fa0d941788a61074a0d8ca4043658e1a16d415043138e1a251c150422d822e07dc12c816f06b64884578416f822e05bca63811706be1c041ad81f30542404c3e08609062608b446e8f470f6d08b61b28e4904590d9648e8f4722362502189c70120260c4c08b816f06be1be4383870d06b607cc21f83650a2e34da1b2c92f11ea39244704313822e043c1af870106b607cc18988f7126a404c72488e286271c0437c87070e1a0d6c0f9843f022e043c1898ae7175a1c048098e4915250c4e087870106b60a8408a90132546508452b416f821e00541af87010df21c1c386835b03e610fc08b82a102de2bcc4999447175105be38086f90e0e1c3421f816f11f22ba408a9013100a0c120b7c70102de24f48098e4911c905be380816d288e404ca808a94822f0a840f98259002a0d7c1ad870d0e0e1be43808117158a242c5a1843f288e2ca208bc117021e1c0437c87070e1a0d6c1af81f304b22cec21f8b2715862424a2382a0822f096408b816f166213640f98b4d0e1a0c4c5a4860b19fe5762189c70d04b207cc08b816f16622d343f38b190c2a12cc33c8659169d05be38086f90e0e1c341ad825903e6045c21f90150e021be4383870d06b60d7c12c81f3022e05bc21f8ac102da0a8494e81f3022e1c0437c87070e1a0d6c21f8a1682df244c21f8906822f133c00a835f054207cc1ad8701022e145c0b786c70dca1824189944724b63d1c341431395922af48098f47149e2b1c17886c31c4105be12c8015021e0d7c1499163122605b44dd921a822f09641af829324d6045c8b1816d1225045e1ad835f03e60a84935870106ca05b480988db121e095c70a81170d8605bc179806f099e38844868f4712064e141da83130d1d0d96809842d11dd0a860f98015021e0d7c1ad870d0e0e1be438082a1087e0d944fc89fb13fa110c90d856713f50d961ad82a1002a0d9435d443f887e1f021b2c70120260d9221fd0130d8e31c421f8a190e5d) (q (ReplayFast.packedGroup 6 0x1c64128812f0cae1aea4b6c2bd22ee0b124b3c4d9175d17fe05e85fe92cb02f48ab495592aa259422984511cf5259685c84571cf9227e44f935708a2115c6ae49559cfe430422a90ba92270d7c4894953885e0ae230fc61f15b9251e0f2954e92834a04086949922c124be9168202922b2d840878a088c3f187c56b49138ca6026c15f490788624afa47ad10321e614b47cb48ef86ba34aa467c5d10d5d22e61e694f286cf03ac1b3452b84be14aa44fcf491ab522566c68dc90b0a3712446c64f1425201e2a88d308fff552434f93b68f6f3b840cb8d568cb3196433d472386ba4d5234bc52902e5189632c86ea8c330d7c04d8653058118161af8651132917f661194788bf707340fe45e38cb219e229fc4db0ec914ee8f690ec8a6712cc2588ace8a37193c1ee855d26cd146631a83d70dca1bf437f8f20875b18d444686350dca1a742f143898d661bc4a95941e85b31ad44c784f923450a962de82210bc1098e9f882b684c301140344255abda57c2043c087113d093e127819503263b4a127c0010322392a109ce9d032e3f920e2c677215504ee322907c826b01dca024087912a065c0c88e2680c71d1c361813502760864031878307724212031c6050c0604d409d86c30432055c0ac8ccf038a006c00c9223049e1ab403194952ace098c15b80c71a3a1384283918b0f6e47040dc83350dca3e4c37e86ff0a7e1de423c8619100e23bc3128e47235a1ffa031c24f038a006c911815102b2055c185833300c6333c301813502761b0c10c874707720adc10988cf1a3a141c152808709de0e22031c063002a1c8a031c3330616093c0e2801b00c6333c0a8815902ae04d409d86c30432098438482d904aa0eb2152c00100da0a9477d8f191d663b6424882cf01a645ba1d6c3b91a3a0eb216cc2930e450986199830b2446333c0a8815902ae04d409d86c304c20b6439143b98c464eb21d6c389119e0eb44ae911b13950eb628d93ff13310e268a589b685b31bf466782d8862f2f3c2b38bda810f3a547ef80871ea10a967af8fef1d4e021c78b428b9fde161c88a426b89360eb2130d3f10d4a1a5c38786030c0a070c282827904321ab4266835302ce32342d0826104d61c8c149922d08e20a94145862b275a223c5bb42a5a2ba3b7c11f93ac85174c9caa1426b8e461684149922d119e11c49f583392376446c5ed4261854a1c8c14990ad04d6429c2998af704c109ae7498f4f1fba021c7824261880e2dc49ff8b6a849f1b0c127826b04c24b7cab383170bf509ae30287010df209aa130c24f0c0a1b0c13086f50dfa09ae2fd86e5062e0cd2130c24f038a006c00b815104d6126c8c5933311aa17ec2bd960504c109ae6678135057e180c12781c50036488c031801902a205640ab860502761b0c03f85fb062e525413180c70a2a0a2c64c81c30aaa09aa145c565062e098c06382bf0a0208641c48355030e14ec2b7848109860ee428c93f711720a2c2fe84ad214117f64b2932b13050a2e4d7828b134514662fe88b90a3226bc4df89a3138657b49bf45198a2e26844d889b50a3226aa45cc9630a3234f22fec2130c4a1ffc45c85fd16aa578c042800091734cac46e47ff9626449c58b45fd83ee283a1dcc3b90bfa084c31289d5265627d2312c40d080e42522fec95512a2145c4ac43b9a7ee25544a8828b12a50e2618b8300849f071400d922300c6006400b8ccf02b2055c09a813b0d86086438187070d321c140e1824f07720afc1a8918b0316518c1c48c150cda32c465d8cb7080e18921dccccf0e461c1c38182d9826a09563a382c0849f1c1434c87070e06093c16c956704aa3ed42a293fb0ffd095624d95e72a2d093e1a88fb528e653c42b7915b09050716667815102b2055c302813502761b0c03480b9017a02ec05f80e901ce071401284e504aa488c28a8cf72576577408585fb0e061c141dc82c1090615f44598183051a0e2401e8cf2838b04ec0ab806901d21b0c07380cf017602f405c8ccf02a2056409a802b045608a412f81c5049e1bbcaf785fa849f0adc3018219231611ec12785fb0e0e1c149c185fc849f093c03f45fd83720e2460a803d0cda32da1c4cc391896310c0008c411ed630d20e2c229056e097c68e86050c06086434b84e10a0e462c2cf826b0eca07141c38d76838b11ec2cf82b70712201c29f8619038a23bc7628e471c6217f4a7485c71cad14fe15b93f7104614fc45c41c5920a0714497847b056e186470d88ef1c8e0b3c47a8d651c0924162458491091e441a47acc6723b646c2477c2b7122a19b40468beb1ca1201e2cf82b71cf2084c30cc95f1fa651aa2fec197032a3dca135c1b90102470209dc6c3026a012420c839f027601a405f815711de0ff209dc39f083201242fe826b0c32097c03480b9027600aa3e1c4ff0dee17ea30cc419292a17f4403826b883201243e1839f0d8604d41fe85130a1603140658149028209ac7d592b5235d17f620c8049073e1b0c09a85fd292a23d4890925507fa44d41f78bef018a032c064826b004a08ac7d5930309b2467c28a83870d8e58f448281531bfe18641ee8005219e42dc38a90d08c33300464b948b1f7e18644e0950f1389186683d8e83210e196c8f68bdd0c3254ba482d19f1e364d940af48f5883217f4a4a880780921b0c09a960f073e21c430286030f86) (ReplayFast.packedGroup 6 0x4aa2758c4d90d9e05042194ea782820e925bdc14102bd1b5664a8b7a8c63045496e86d4843318c410c4e938ca20b02748c2cd27393a3e3658c429d074a0c072815e84b7496412d89529d0314ec6cf80bd052139f6a2890069cf7075c9d3454386d6150c24c44e999c213a273ccae508622be2418c07900ea02e406188308047008401185c2997b08747288cbd0d7539de564836a84ff492413f4e7581464ef42d34e6b82b255c2730cc9725fa057272bcba3179e10c45f34e538c46272a63fd17718fd0bb602682ec900f188c58246d98d561b6226bc80709ad321e5ed894503ee2d220b7c56102dd05c65c58c8702e1394610e916a924712cc25789229c6338c475f80009c9b36b46fb85a69c0300ac70080fb0a2917ae2f58478990f013c6434e4ba0663ca25b8cb8516b610c45b84e4986a20e1c723c35103ca461a720c65b174d3866af5820e957f144c0b14a659c321682529ca5306e60db455f4a5394a60da45324e378e1a1c2c24184810b6a03a445b4e33a8d21202714cd1b0cd6278c0024c879716028405d91c094ab032ca3044e389c64fe231bc65b284d14ee64382b8800b18dc002853a942f15bcae8484d942e0da41b68a5484f7202413d884c9b93447c6e44e278e3e1ba2711d2552ab1388695f94d70c8d3876b1882b69c371cf41cf89aa9ad71bdc37786f500fe56b46b5411382262aea70cc4970989381616993129bff169c2cf85772b5d1e263c48d4e9bf70e7c8c04de58a5a37926c5cdfb1b16104c203840d1bad1ede3db8d68930750744c1802a96072c0caf28efe9bf7362c6fd8409080237aa6fdcddd081e43e26f6c02707d5377e27e87090bc9362e6c58ddf080610146f64ddf9bce102c8884dc996b612c45bc4d93a9d601fc90791d729051e26043826d0f11044e4a58b0b02262f526c6c55d0901362e87f90f5082237626c2d031267240026c0c05307d535d67f98e5b052a40a209dd0570276421a6b7c4af076e02147474d6b890619926b0c031005e00026aecdaf1bbe19146ea4d5b838a42a2686c27b0c912a2607684c692531b3c0a086bc905b1bbc2aa92068e9b338454444d79a1a20b41ee855d0c9e50a4a31804d12521d3404e80bf01c64cbc26b4acda2fa2e445664d3782fa00aa698d2c929b24a8a695c3b12911348e8ee809d097e169a68cc07900ea49f2687cc9726763a42682c07900ea0afa67fcccf1b4533ee61f8cf1a1b61cf2607c015181d33b66678c8b0581335e093835b2846335ca684ceb905a26c63a689b129d9338e1ad8cd6900f0f744034cd785fa0a1c8c38e591bf1334e32793492b4d32fea1086ea996f0a1c28e4cb1846a4902657c5b91a1132762ed8d66992718641b3891298ef0afca2d82c0824704ac0918ce098db095c5004c679ace4d4c24c4c5f847e08f44a74c598966178a047c08f019930e60688c388303007c0c043a58b720e92497c561125d30d60108c34840f0ffc1034c4996ee33c24d0c839134114ae2e0852a91df155447742058aee08123c3c6350f0d205e013881696ef16ec5bb472980de1ca2191c6f90dea0b0419182be98871bc4a0f4c4180b2484a61cc03b18bd30de0e99556986b006c7d54c2b839a39da05ac1cd016921de3778876840f10441034c15aa9654da1b2c3651e39279eae78d048a3b552caae4365a01a0d9428e89ae93a3274422480c92262279a608c05307d92b6e3578adb09f25332607c7212b6107160e290a098130f5c39e4bf58dfa1c0415c42ed855a0bb25f8c16501f6058a0f9c6ad0d424c4c0f9483589fe49fca6843f3884e0fcc1f6418186b6009c00c955d2a9a0a140c080cc8f133adc71488351ec50bfe17f878897d704f41d24bdd8cb61baa5ecc9d11a690ed632983b4979b16e436584d9286a1cf41e88388975b15dca474ba981c60af24b3c6b512cd2e3e5c8860696f70f445d54b77879e4d3a5a1c12502c12b2e92c8aca952713945494ac787a22b1a593c3dd269d1cbe08f872e95e70bdc8b64af1a8e63212576c4df158923f638488fc958300a456044bb8ca212ea573c5d507512b06013801d238e19445604acb84ca0b4c15c4ac9817a032c2634ac78b720f8c4dd4ac5a9a24eda281ca790c12525c35986110bbe1aa4351869d0a052a6e638855115361452560c6110c120f2c67085de953707b42194a938d9e52aa396c1e50e592a2667b92f0950b1b3c26c89c294f3184430485e70bc229861f18ce082231aac08885e094bf0584164815e874b16ec1d24a5d87de31cc23d4a5b817e4d6a52bc431257128c68cc8bc6934334d44d08d48943308bc15c4a1385ee4aac26a49efa93a48f24f3d3a1093a274626d85511bf5271602781c293871ad435786f709fd27060998836937f3d9c01549bb8d6a137c56649b7802a0afa4dac55d136213fc27e83cd29a126c62ae84dd09be53441ef85048b7f17042df49ada50605722dfc6a90b7e534427f42c585720b1415e49aba86a0fa439e4503a346140a252c4a505ae03324d0c3c929a1266617d94a28e5f05f4397499786c609e4170498389c62eba4b8c4b116ad23562b2948e8d7b15bc57b46bb8ab2169a32bc8d507f20fba30fc35f0623026c2b081be85eb0bd45418add2b8a0c3e32d8b8485eb4ffc53e83112a1e2dec1b982f523761824187431194a2187c35e430f8d821c6c2b2830f0622))) (q (ReplayFast.packedGroup 6 0x3ed41e791eb10be4c341a7943f236d150e4a4916106be0c4407e80770c32150cabf8ce10f3e0f3c0158287132d150e30c82d106be2524188821d0de61acc0bf85432c610876379894922c20d7c18880fd00ee1acc34f86a10d3a502c10e8c490f3e1b741ea8baf0c7d265e98291c0843b265c4a4916106be0c4407e807701363ed41e791eb10be0874a1f91c0843b25248b0835f062203f403b8fb516ee1b7404d91eb132e05e410e8720932f1a74a0586a1129245841af831101fa01dc04d8913256e090c7da930518ce47ac1b58f6b2381252604d856106be194410089b12806359c7668f8f079e265c0e08c9304863ed40bd817d12925164065914f256d265e32889b11ace0f3c2b08f8f023e265a4d8c209149626c450989b10412292ca4589cd1ea1292e2b08884939b26c404d856106be194408f81c1020605ec0be8c7702de0f5452f82090ac2221404d835f0ca205540e08c931f6a27340be817b02de0f54a188867019651d495b4a139926273604d856106be176c7da947102dd26c6104809b0ac20d7c359802716ee0f3c2dd91eb10be1e7c2498759139a112c4d88720939b1bc45c58155073926c631a9431193a324a4cbcfb51925252677691eb1a6d204e378943f238506365258813142606344a48bc1139a40c4584887517d247b417786872046265c38c481397ca273440988ab1361204e5d28af117be12c45a68a13129207dc8188b092566163455c85650ace53145e9855110252bc65788be897cb2f940878a4a95e32d3488c8ab91d86196c5d28e2108622bc45e94f0389ba15741ad93211e0655324e6c9cd142625248198bc1149608ec7b25033942625244e68a4b047634f48e98ab91e0a2e92509d031161240cc1b1835d169a0db45098ab8a0af10c4a83503387162d32818d2d116991176360845c896f12dc24c502d8d820dcca6f50238c921a2c182501d81ae2fea80cc6b30bca1bd4357501593ea043c589500d8a82556a803c6a90d56042a801c60b13fd3fee2aa857c9fdf03dc7f6c52d186d3fa62778ffa9f8f55fc7e34fe39fc6568c11f895c9fc7568c4e5475f803a3f74378851108521d7a7eec6f1199e01a405f80e923aa35aa7e5c6c52a4d3f1e3278ce12b064eca10ec285050e55fc10e8c668b4315642d04d0785ee0ccc68346e78d8a1b9a7e2c62f1f253f0e1c59167052d3efe11d942c9f7b0c84ab44fbb96320da456e4fb992be02346ab808514a53ed6122824300553eae11291d09ec73d8c6dad0911b6a09c48164fa981be520a627c6fd189d317e30488409313317c4ff823b13113e9e15f82c105a220fa7d2c6230cb643b27d1c7010dfa0b9c982878b057d3e6e31795ba9f2f01540278c769f2302041464f8f80ea01ec23f4f8d9f5248dc7444f878a0e45ea7c1c3bd1d9515c631585709eff13641e883e3071114461c0807e8a13142428891769ef714342839176964b3dcc59293969eef30048ca4f73890e1144425434b869646da157c2af05cd3dc60138f189edf50f49904ded803237b27b5c2d505c13d8e3db808c9ebf1bf437185e69ebb0bec8cd427b84f622c27adc6392b3a1132373c62f0dcd3d561b592b6941f283c7e245f38be6130245cc28711713b0642a8e831ea938d615f83670581093e1278f6d049e38d47604f5594be17927a9c4fd07a253421d4ccf700560ea49ee8f389ea3522c01582451891248e49189189e9f19442de82430bc9137e3548c9509bd3d26667847a9e8f45dc6c64f3f87e253424ccc6cf13313cf65f38e5725713cee2ab8aed09be0f4427e45058ab6049c1ee85049e730beca0d4f3787ae44da79ac5570fdd2c9e30a8aca8a37146c2de8b268a372ddca68851a9e6712b42c64e339c66189a796c3dd19a5298631a8d40824729840914f298bbe178402a83a89e4f158432792e28897158422543e1879e0f8467b49518cd647b485747cf85ce0ee432090028eef252c08a8bc2831b2f0408a8948818b205406280c3018201ec03b90130de61bfc380818d108a1f3a11ec23f047a2542323d2e50eee191a792c9130c320ec4168836b1acd13c627886890b913c8604980f09c6713649d487ee93df38cc26043278d921ac44f783269e3f05b451c4f1da61a452278bc1a505792eae3078f16825713745d583df0256141278ccc2507d2140278bc4b30cfd3636117853a8bd715742f58d8c9d773aec80e4f1580f201d415e4e839d060582789c2872b693c1661f855d0c4d3c0e3568f669dff3ae4375431587e20c5277dc6ad075120d626f883487d701241f540978ac2025ca064ef3823e06f2776d45f23813b7e8d18ed98052505a44cd2a311324a725cfc79b173d3b5600a83609d033a0463b4ec5877a13d2759c5292319138e35884e29527009c54948b98b823aca26ec4dd11711e1e3c3851899eb1bbc8c5807f0de20b5490c443f8d6210fa54dc4d915351f0e35a87c297d716e45f543398aca0ce265dc1c719e9223e13c888e9597198494a4ac7abe632ea4ddc5b90f3e0f4464a86f113762b1a416c35f1059096e12d8aca938b04944e24e8180963a02761c5570fce3b0a481c4d912053b0e2ab862682471aa409195a492431aa435189209d7f179421185e09d7b04b40b24bd987c60f443a649d197b234d46a483a113a12b1e7598ac69d6f263c42a49bb8de20a1c4dd4eb385f2) (q (ReplayFast.packedGroup 6 0x14a409b8f7901f20aec5ff8763031e1eb448c84b4826f03f43cf8919030e12d40f287a9188240d49198375026d1e7e0c781a90f3e396a3c7c0db0f421e3c3d58775096a29347fb47bfa07605a481f8489207a16040a38f2f1362075c7bc8df30a5215b40a987bf1b461cd4aea49b1a076051c79782bb22fe1cdcaea872582a6368a0b4c1691f6e054c0b48fb70a1e3cbc81d8da32baa1cc4914879b0e4a292a0b4c9b1207640f42c380db02ee0ffc0b48919153a3de407e81e727c227340c34a9da07605dc54e8da3207a161c1ff82bb0ec61ed420f85250c5241020b4c1c9207640f40c78c1b0ede493c6148e5b035205a47bc4a9d825e07c452fc05d02c529360c789198d3e113c22b8d9f1cb5221663c8d98890b0b0c21dc2eb20550d9632083b9208105de0938177207a4fac086812702ee40f4182928105de2d7454e417786ca1b4481e8177206e1a7c8ad903b08022f946d195d50e621cdc91487930a4a161c2878fb71e5e078415d820f03463de21b2c6d10d3e498436386fd0dfe1c041b2826184c2368a1b2d03f207a05dc81b869f198a331c01a840906ca3edc21d8581207627bc2da804b035e2fb221dd03d207e05dc81b803508120d947db8525028e1ebc7978af724522e7a1b2c58324160462174d3ef1ef106660a38f2e82ef014c0938cc5198e2bbc1cf83e7089e06647bc82e92aee009407980ff01f63cbc0bb85b9283905de0e7839f07de0ff492a8bef2072032c242903f057614b43ad92111a2a05dc21d833705224a92174c12700a60e7c1f38aef0ac2221408f812700a62bbc1cf83e70d3e00ac6708069043a24645108c351fe640f434f82e9019631ac7e5836504764faa48cc39f0d3e05ac941954505d2032c16b8a4c833340f4093805315de0e7c1f3864f00ee03f467088550d3e049c0298aef073e0f9c327807701fa33840cc81b7005633146638561035208740d594090e1e142c2898fcb2486468c6ba8364836f4a0c0b1419981fa068c42a4127821a13ac0db903b207a297c5e08f2f17be2fa46d18ba5024e058c48c81f10a3e1ebc3c992290e6e0aeca3c8198974b2e941cf84fb09f206dc81d8be91b46036481e8a5f17823cbc5ef8cc5198e161c2c08fb7207e128492a918118923de415d917f0e6e51e4acd8e5b1fe601d47bd95129893014c03b81a301fa53bc9cf4ba597d2368c0db903b207a297c5e08f2f17be13ac81b8d492baa1cc49148c490b0e2e92624d5852ba92fa652f8be58d3e09825efc69f0802103c81b8da300a601a25e9c1491b452f060a48da3207a06dc81d840f01b2297c275850f207e160428f81410f26283453d87372b3634f25d2cfb7173f0aec6f98f78973b35947bc81a327952bc60a38fb694bf06dc52f8af097170aec7974a5f987e0ffc81d84eb0d3e107c20b8da3206e3524a9280352baa46346cf8733207225543958a5e95e30ffc81e81b7207613ac34f8127187e21046cf8e5b169a1e4c39b94791b4610640a98d491f6e161c5784b4d9a36148a147c47b051e49ea578cc97231a255468d8b9c957357542288397266a1cca0dbcab909822bc45a6903907fe40dc1cb84eb18e206dc72d803b08aa0efc3cc873928f22e2620e8da2969b2ae4584c69f0926131a578cab90d3e4c5255cc69f092a3da49a64a5f872e0efa525c2bb1ef128de0a98fb685bb0b748144a138cee410a4a4d25d1dbd244e2458489208652fc81f474388ae1d0a42fc45309691e7e22b8c8118511d667648f788e4b37cc2948541272e40e234fc949017202fc3cf80bd0d3e3edc917902a8df3121c81c469f8df2368c017903d0f3e217c34f903b0b0e046439987370e72493c3b987ad25ea3de43ac90370e4a113c22989128e4b217c34f903b019e02ec9b88089096a3b8c24387248eb31be46d1903d005e217c08c87390f5a1ccc927869f2076161c3cf80bb08ae30a47b993710eb1273681c8529090e2e7c9cb49b18a1e3cba4cbcf791227564c81c479f8d3e40ec81f879f0b0240f23cfd03f1226396c3cf8fb701d640aa3cfc79f039a1a7c81d848910be033c05f89970f521efc25a844f08a6115c81c90371da24c5a4cbc85f0e6a51e24a4ce5b12270384815485f8d3e40ec81e840f0f3f1be46d147599dc61c9636e90388df3039c81546dd831e064c7bc80fd27011a7e077902a8ccf3134625870e8c8f16b4323444b8d66112a32ec66b21a1172e2e585c9046a3c9230ccf4f291618d4ac645438c0e128c10f43118c9e1b2435886ef26c216e41f08b8883ff04fca1b40398d46502c10e8651007256ec2ef83d503fe492c667883683ff1be41888069254202f40ff82bc86231bbc8c589c080731bdc328854300720a7c2ed82a70622120a01cc6f10a864fc410e86f90dde1a9c351869b0d4a113c328829320320f541e78ced0cba1c4c392805b0c320b04333813300721184a2287c70e921d2c0e98e908c330a8c41b45438d46502c37c86ef043a19442a182bf22ea0e6c1298c8b0265150e37b86ef0bb6150c8c58c8e8a87087432885430dde1bdc2ed918b08f1150e92583118eb220da10ec6b306be026c4a49161062203f410e8a371d8e20b4793939923de031c0648d6b05223d5210ec94922c20d7c18880fd00ee026c10e89131f6a0f3c8f5918b10bd087610e86f3129245841af831101fa01dc04d86b30a86) (ReplayFast.packedGroup 6 0x40ec81c8487036e368c06c840f024e1ea43d387351a2a566c0308ff3000e492c15384392a8a0e5409d41b780a61a7c3aa41a98066000c2bf869f01e603ec07e8f2f1ef2016403781cf0352396c6cf93b5207606bc92f87630f5a049c9418da2824f00cc9da903b0d3e367c81e80030afe03642078126835f119481c848707fe106420b8da32082036409387a50f720b0c44288fe835303ec79780fd1ef20e7c0bb83ff083217f46d1417781f63cbc07e8f79039e040407f80f3207a000c2bf8cc5198e497c919917f0ee21cdc97a8fb702a6368ca3c840f082605d681d9041092a45ea044c033000615fc48c95d51966212a019d03d000600cc72d8175011240dc0db903b035e3edc0d48f79038e15fc0c780db03fa1dd43d6840102ee0ad48c684b508a240e20bbc089206e06dc81d80331cb606bc7db81a91ef2071c001857f031e036c0fe87710e6a57546d1876f242214a4aca8176856b121ca39903882eb022481b81b7207600cc72d81af1f6e06a47bc81c7000615fc0c780db03fa1dc439a95d51b461dd43d6876f2422113c81e859f243e100425a848b208630c4a29903520520cec0ba8529231506de04490370066396c0d78fb703523de40e38003031e15fc0db8da3006a035c0fe87710e6a0184125c409207906de0198e5b03523de40da818f00061a7c24a841d02923cbc26280f90afe3314663846308e640e42c8903f0a5a123461b40898066396c34f808908de0b920d5d13b1b45022634f80892c0e368a044c0331cb606bc7db81a91ef2071c001857f031e40ec06d81fd0eea1eb43b88735036a156c34f8cc700ba0224acd8ff3056a513c09382ed2a8a105c6314127889e119437c84b4811304dc81d40338006063c2bf8033206e049c6d181b71f6e022481d813701a251e42b68737207e1dcc2fd408984963de40d581b71f6e049c6d18033206e000c81e818f0d3e0224172c4152455022601780d1198a331c227846d011216443a0903f0ee65442125c1b71f6e049c6d1802f01a201f4001855b031e15fc34f816725ea06fc3b8876f0e021cd4927947901120ffc2278a650af106de1048002834740ec6d18137881e40f2093ca37024e000c01990370d3e07c409b859e82ef052479741378832143c0db4127806640dc059c69f084205240a981b6806700cc06880d3146e368a019d03d00663cbc0598bd31ef2000c2bf840928f21cdc3b992f515e102ce0d18fb700663cbc01d818f000615fc059844f01121d043b981fd039a0662059c1a31f6e01dc01d818f000615fc34f812701121cec3a0879b0ee607f405981cd039640fc81a84a1261228fc6229039254a587a093c45708aa40ec0939038806700ec0c780330e8230a4044903b089e115481c918d0a52049c7bc81cf0ef5049e24a818f0d3e4c240d1903f1f6e384c5c484c48067063c001857f22fe1dcc15d8ff71ef2068c7db400382ee0ffc0018137206e00cc093818f0496113c2318e5b00762e24154d47901a23172125c003161200ca093c03300061a7c09384631b3d049e00181771712396c09380fd1ef205dc1ff94790e6248a407d8b8a824f000c019849302ee049c9dc83ff1cb61a7c263844f10ba0a4c6ba902b05ca1e2a019d03d0066396c09382e905520ba40a481370066396c6d19037031e06bc7db8e13033100ce25590410c220ba40a4813702ee368c81b9039072e000c1ff8c3928f2034422a873110ba4cf43cd82930b8a171c7f98051028e092c7db9029032600cc7bc902b2086078c00644ab8006106c0bb437585860332174c00302ee106c81e82e9008a01446cc42e9800605dc20e8f2f207205dc1ff81271b460dd4242873124520aec17444859b4651e4aa28d992496396a1bac137206e00d40bb83ff031e30e472d81af03523edc7bc8c23023104de001841502ed000e81d903d026e161c7db81471e5e40ec09b903d0b0e3edc2558002826f40ec1ba81471e5e04dc243903900f6244c815413786ea000e001903f03c204dc81b903b02ee1a7c20b8419094241046d1861101b203341618b9c86eb04dc81b8177083240ec7db80db000640fc09b903702ee0ffc6d1848506ea396ca3c856d02c61ce40f587ad0dba40e4243885e86eb036c34f8d9f089e119481c8487096a1ea439a959b06e912166d1903b1f6e000c81f8137206e40f40bb83ff031e15b472d81a91ef2071c60d8771246612145c5456d81b600bca3c87330e6e493c3b9808924124bd42278996890b000c0ccc50f207d000e09b9037207a40ec0bb8485031e000c79781491b4606642b68fb68333000c0cc456d8b020ffca8887710f66149431487a0800712140c7903b091240f42c08137206e05dc1ff81d70f56368c3cf92290ada497c7db80031c211eae09b9037083205da242d03b091240f42c08137206e05dc2428fb7028e3cbc2b6879f87fe1e7c3d0c417208115b60eb92290f760aec2b68f790a5237ca3cfc5810f5e1e3e3148524890b04dc81b8177090a07c420c8162890b40ec06d8489207a160409b903702ee0ffc34f81491b46015c3c784b5089e328c72d806d28f21cc424280b48f1f036c3d4873528f2566c72d83759fe605a6925902a826f40f481d817707fe05a481f858109121efc7db81371e5e05246d195d51c261ce40c787ad1232212a09bc1cd01b612242c0878f0ada)))) (q (q (ReplayFast.packedGroup 6 0x396c21480b320760354021903d0b0215940018ee3192e1194233903726c613bc495859d0e3e24c4314902b103e4102054c0371cb610a4059903b01aa40f42c0848900063b8c0c78c97089e119481b84ef080202a425a87a90f66346c29340a9816640ec81e80371cb6063c21480d5192e119481b840100063b8c01f844f24f6160424481670152029c06d8fb720560534151924b1e5e40a47f982151cf6132c29b40d59b46036409340b3806e372c72d4037a07a000c771869f00fa00dc0598fb701a6065c1538011207e03547bc854103ce44cc45b903709de04bc79795350afe22ca097c5412a1205d48f2835d19322b2206ac0b31f6e0a9c81f80031dc6065c008903d01ee071c08081eb02ee1d4c5fb812f206e1dbc89992110d2d02ce21480d505ba40fc6d1903d000602cc7bc81990022063ca8481608333165445940b3874e03440018ee3032a38340598199206d035606a841d056a462a06ac1fb206e126c0018ee32076004422b81951ef2053479780d50677581481f40d581aa12240db42e98ed640fa172c14d1e5d0a9e21482dd00063b8c01b903d0d3e034c0e681970b0630f4008844f083a0a9a15ac0031dc640f434f82a708c240dc277844f074e126c8c08429056a40fc57b84c90afe0b740a6931f1f6d0b766d180d1024d0ad629480031dc6143c2a08f2f1ef2073c98542a789361312093c1272071074624d9038824f40f40e8903b0b02368c20780031dc600c40938060851f368c81e903b081e000c771803100c21cc491495231e5e0a3c01987a0851f000c77181dd03c61d647db41d1a07a368c34f849303a2131c0018ee300621a7c227846308c2396c81b84090552063c0cb81951f6e4f2c7bc42618e2a410a0e8cda30d3e074420a8a4483a315fc81e80031dc600c481b840909de11f2008c0031dc600dc00881d1033209846d182a9089e51ca130c1fb0021094e1d093772319074600880031dc600dc81d903d2072114c0e88da303f71a7cb0341d1881e0aa2008d03b206e0044200903c802340ec81b80031dc640f4614873f0ea603542778bf700221d0a0afc50f02bd02ce03d80031dc600dca3c82a9089e4634806852901663de20d1c4650d3e328c001936f0d3e119465181a30aaa094a0d1c69f0006068c027846507420fb403d8ca324a6074412986510006138426985471f6a33840d28ebf02c90746232956083471194651936f1a8506661ff869f03464a0c0cc41a387fe0e8434f81d1231a14f40d18a452075068e25383ff0006068c689804907cd07461ff869f08c24a0c0d141b780da000c771869f01ea075c8d8937b05861d6c09a924f26e23eda0cccda303320ffc0db8461034506de1f783a10d3e463483593a119ba4c541f383e50e1240ec02a95690353346c6e4419987fe1a7c81e840f207644cc230854120d6130a059c0031dc6065407b8731016e05cc0e981d1207e40d424e80b282eb50e4b0191e4825f000c771819101ee40f40978bf71b4605d481b41778d3e22dc24980031dc61da421a902b0f160b544e34175874201242109378825f0404a888198820307c4001815e816748d48154089889e114c1f3804f1cb500ce308869f0cee40ac0fd9042800f57546598f728007001c00180890e7a00cc79780fb000e40dc81e81491b4610240d4408980663cbc0039037207a000c2bf87370f2605246d18409016500ce0198cc5198e022401380ff020203f47bc8175025e05dc81d81b7184612120dbc495083645ea0bbc12f1b46022407e8f79000e40dc61195d4825f02240978177083e4104001817501fa3de481e857f05761d8c3da878e82ef1a7c0018007006603f401381771cb641ac6cf918b0ab20a3a097c69f00060224080803302ea03fc0138019003e00940978cc5198e125420e913522f646040bb92ff16ba260c2fc90410a2a396c6e58629170a16e495285930aee53846cf8473197a0a1417a4175820203fc0138007206e40f46628cc707fe100420381748113001c81b903d0d3e02241ff840904c1022609780070066000c0448a5f1b4601149ac408981123de481e80030afe0aec3b1917f0f6a1cdc28f84eb0e4a06a601994791452396a044c059000e40dc0d4903f03ae06dc0a98da3054e40ec2448088854f00cc64180071be635240a98da3066e14a434f8495026a04b416180030afe012c0288e5b1fe601b4a3c80d10e6220ac3bf849123060b7482141b7835204bc001869f0b3e058c022843c835301dc0978059000e40dc019869f0942079c9f08df9019a40e429482c300e606a47db816303920114034841d2076121c06d8eda8353001c81b80030afe16540a9903b164a368a09dc0350231001e00384fb006606a4abb41278e6e1e4c059cd1b0a49001e81e8033000615fc0d480071b4610640a99577029213ac79780b32076167c5ef851f0f5e08142b792291bf2292a059c0070166368a003c1a90066000c003903b082a4bfcabb84f9024e53b41b24127882a125434f84c4800f001c72d81a9073e014c0198003024e113c229903900f6126c9a9918d0276410c33b9041082e31acabb8c01179a285a09dc69f20560b5c98280cc824f40f420794790e721eb439b877301a200cc001857f096a1224243903f20724f8403d8f7920564bd44898fb6800f40f4019869f29c2367c9da8465089e) (q (ReplayFast.packedGroup 6 0xe54821848f00f63edc7718cc5198e11dc055818f036606942cb8f791fde40fa055c57f0132368c09b80068067003481d800b072a410c1cf80092072000c78d92ff0112346c720400d8d3e12542628cc7198a1a7c0198e5b092a002481c800b072a410c247807b1f6e000c771844f08d611b40068f2f0a1e142c81f8545099215fc2cc80ab1ef2069ca1c40ab81ee06547f6400d8d3e00cc72d8495001240e400583952086123c00680ab207d003604c8da301a2000c771803103ae06dc9bd8f790eb60654aef400b8132368c34f9041001640ec0068f2f0066396c09d80031dc603d482086110132368ca3c87312452497caed81d7206a40fc3a29544806711bc915400da082184404c807b1f6e07742878033016e0034aa240b7a06a098481f4033892a4104308809900f63edc91a95448017410403d8fb700163cbc0ee8032801702646d190410822000c771803101b2018439892290e6a129c308807b1f6e1a7c9bd82bb03ae3de481f84a1001604d204cc1fb207a026481d80092072000c7719037007e0e5c200845109de0efc3cb8793016e107c82086290a4502de0018ee3206e002481c80992076114481e84ef080202dc7a48b50816f000c68e4099a27601ec7db82e5207a40dc20e869f0a5e3fcc04c80031dc603d402c800920720e5c01f807b1f6e01cc06a87270eb602da06ac00920720e5c22a80031dc613bc01f80d7078a03d403d8fb70472047406a874e81af000c771807b1f6e1e4406ad229016f548c174400780f63edc004903900063b8c01880d9000e018481b87390f5a12d422784532676396a059c34d25f102ae03d876b1f6d01ee059807b1cb602dc055805719fd02ae05580b32076161406d8009207212340e6807300063b8c06b92e717f6491c0c781911ef202cc06a90372076036c0049039015612340e6807300063b8c1cf81191dde3cba08cc69f016601ec72d80d5206e013c04e829300ea040ca1c8c910056279c19b834d042206248144101844a0c0206bc2c30d3e10ea06ac0b7016601ec72d80ab207616140049039000e33fa05bc0ab016640ec2c280db001240e424680031dc60ffc05b9037007e0e5c22884b50f521e54712903c816f0ffc059807b1cb602ac81d8585039a002481c807300063b8c34f84191b46015c06a81af031e328a059c127001240e405b9037015612340e68073207a02cc6d18779207a02dc81b80092072000c77184ef0156035c7bc812f00e612340e681270166368c08081190a5250e48f2937502be101c820835d03e24e9464c415f815640f42c18b5f25fe053668d8b66825f002481c8073016e40dc055848d039a049c0598b88823302dc81b80ab207a000c77184ef0b0604643d7812f07fe147a097d03d001240e405580b7206e12341cb869f18561ef468a8437092a0cf208cc009207202ac3dd8c2a81af03dc0c8852d17ee4daca2640b7824e02ac05b8f2f00063b8c07a811907fe002481c848d039a01cc8d880d720564a846d140b7816e44ec6d1812f1ef201dc0f1903d00ae002481c80ab091a0734039869f0b0612541ba901c8277104c81e412f9b46035c0018ee300ae002481c80ab091a0734039852d289a489c569812785860dac8154119a07a02dc05581cd00063b8c2c181ab01ab00c408c926327cd02de0018ee3031e065c9da8e5a816b015c8f08118815740fc0f880aa8167015c20480d723c204ea056c0f71ef102ae001815e8133333c72d407b80063b8c0cb80108087184434f86772056129482140378a524cba005c0c72076368c06c80570d3e002c81a81d52056244c3c596132051002e820903b05c6284a004c003006e396c0558043001240dc232841904a5002604c818f074e126c05580091ef2002c81f81d300063b8c07b80371cb640f45fb874f245202dca9181731e5e14a422384632076383c03d4099806e396c0558043001640fc0048f79207a000c771869f013e118c232903b206e10042c084ef0a3e000c77180f70f621ebc8f3922917ee548c0c880988157002c81f80371cb610a406a8dcb2075002e001800b0153143c0b040999e5e01ee0a68fb68017002c01b8e5b00f6026404d80031dc640f4232903709de00fc231903b08024d8c234844f00123de407b80a91fe602ac5fb89170eae107c3cc90410b8e0f1a055c0031dc606447db81e10156207c81540ab80063b8c0c88fb71fe640f481b84ef26c61a7c82085e70dda171cae640a9801600dc72d807b013605a203dc003006e396c0058465206e1a7c77180091ef203dc2278463207602a404e818f00f63edc81e8bf7015a1cdcaea8da3007e100427787570f320efc1cc874f016e1594214853102e605340e78f2e8153000c771903d09de00fc2008043009a368c7f995d50e661cac8f383c7047e4da2005c00b003a2d92005c00b206e12740018ee300123de407b80371cb640f434f809f031e2fdc3a780b700f63edc332852902e602ac0e787511e5e05346d1407b80063b8c81e80091ef203dc5fb8753038e383c81d817703d60402005c0370346396a004c33b016640ec01b8e5b207a10a40018ee30b0202a409381a51f6e07341d380db03fa1dc491995231e5e078c004903708ca0744224400981b616040e681fd0ee21d4c3b6807b0852000c771869f17ee002400581d106ea02d2093c0a9006e) (ReplayFast.packedGroup 6 0x457414b926f011209e4403838b07260a7418482f706c6065c1a8835d0c462512018c2491fc61f3c01880a305ce02a42bf83ff196a281440c881b010502a6087895c814709247f182e70f9e00c42bf83ff1396228c4508b4901070a5c1c5867b0d020b1c24584a7072609dc14e92390396407404180b4806309247f187cf07fe022405189cb148e2f6c1c98277053a0c2432f81f70061028e7f185cf196a02244ae8a41072609dc14e868103ee318204cccb51dfd0226502810f169100c601882a880870fdc68d800923da346c0049151031900ce8578dbf04e64012016c0151d25004619c828b2abd002e68d818c801321043e086ff0de61bf436386d10d660ffc1fa83f107ee002c0088af719ba21dc27081030a8a3504a96814f0296054401685e700120f2a016c1030d663ed48bb955305ce091c016804d0892113c6b487b71aae3b849b882a90e7e1ecc6dd85230a4a13bc2c18dda8023002c1fb87c10e021bfc37e86c70a32462c021801106c6022428a955922d2133427283910bc2177c019888d08320f6c173809924ea0cc204cc84d27820ec427a810d02ba05c40518fb88113010c00887c10dfa0fdc1f886f30d8e1acc28591e51a8254b404486ab1f561782044c7c10d8e0d8c37988410d661abc09e85bd10161c0437f86f30d66053c67083cb1c123d7c0a594cf1f6a01341738f6280871f0400583f10e021b1c4208f9301120bdc42280430a16050c0a2831b2a560d4c1e5818701323d7a021c7c10e02211417b86f30dfa1acc8b4804300363ca2044c7c10dfa002c1f8870110823e4c0448f5f0bbe1aac8b4942303fe04f404ccfb5010102263e0800b07e21c0436383db0086142c09f813d2a560f2c60a807b81860e1a021c7c10e021bf43638f930a2a55648b484e50bc200cc3e692eb010251ba008c00b07ee0fc43e087010de61bf436380111a8201ec20c83db011214548b484e50bc200cc9e0804281130fc4359850b101604f40159177001101ee37e88411ebe177c9e09169101604f40a88fb500870b9c6da40339a3212ea008cd410701002e1fb83f107ea21043e087010dfe1bcc37e86c71f261acc2878507001608d47bd83332a5a010c2be93bb0182079c0f09305002204340ab8051234655344c7811f0baa109c019807d1b6a392c0468ee103ee067c184844280cf29a42d88b38802307840ae8419008e0044ab740438d66141c36383f70f821bcc42083332a5a002c7bd82350a1e15941f883f51f26146437f83ff0a5215eca56804302ae05640338419083a542ca67956f200e0bfc0668293116605f41c082c3111a325c03d866b0112434c86c867721ad02267c680a9011200047448e871d1600fc7f44089807602640cb80888153232493788f281333f3c7eb86771fa902267728ead1dee3b3c77e805b03924e7203dc9611c962134046807b011202645818a52813313bc0cb858a8113000427786171d4901ee0468961011201ec30b8e9481130224783407b832e185c7ef40438f821bfc28394ad0af61acc36383f70de62104199952d00163dec28783f107ea1c0437e85191f26010c21383d50baa0f2c35781070892152a021d4ad0a521acc1ff913f07221aac021824709d20a4c079872f18b605749f7831316de0ebc652844f097a351403d878b013202a4055885d1b2a361c65d8ddc815735347378e8d04fa38ea054c0ab1cc5026604c8089015102ae42e8d891af232ec6d340a99b4a217472e409984e202246e68d591b1e32ec6be40898c2e258203dcd571b6a3b8442e808d032635ea021c051009a057462d8a891c0e22cc2404033a30a518c26340118182079c803802a801b346467b400b8a0e143c1fb83f50f821c0437f86f30dfa1b1c28c8f930bce00247f0841907b6002c7c988410d8e1acc199952d001a15ecab293ef02ba4f94449400d8afa4c14449400b87e20fd4834857d0182079c0f08ef3005500262de959e800f02f416b84248007000c054903e8007002c81b8007082a40ec00490390006114c72d804f089e01ec7db92fd1ef202646d180d90a5a0a3a001c0991b46001c1ff80031dc600c40059037082a40ec06c80610e721eb40049039090e105c820903d00f63edc25a8581207e0784021400ba07a001c1ff80031dc602646d1803100f63edc0049039198a331c2778ab92076125420d904104e63fcc005873328f2121472d9545036230bc17681bb2379002e0018ee3207a13bc04c8da3001240e41cb800700620ffc55c903b083641041398ff300f63edc34f872b23ce0efc22784551cb6520c0c781a5015a2fda003c0991b46001c81b824b000e40dc04c80092072000c771869f207a347427781610a26002c227800d08a211c481d400d9c4e0532005c003000e3b8c81b903d09de02640b0813d2bd6002481c80a9207e12341cb8da3006201ec7db83bf0f221e643cd8739086e382ca3c85291ef24e1c72d400780660044006903b001240e400583952086123c1cf80991b4640f420780a9207e16045aa8007233e0222054c099000602a2019c0991b46003481d80d9001240e400583952086123c0018ee30062113c81e840f00c21ce43d684b50b0202a481f401180660034005807b1f6e00240018ee3190a3c6c0558e5b22d600442eb818f032a37b40ed8f788157000c019857f001a40ec00490390016))) (q (ReplayFast.packedGroup 6 0x6061bd818084c7010c09d83f71e724f74518413b80860064012801f004e1acc20e83a88087009c00c801f004a1b3ca6882650086464c6f6813b04c6055c1e28e0084c7139417d8025195a10da09dc019003e00941f080391971010e272814305f6006400f80250d9e14541fa8415082e010c09d899909aa4f2464d81550bba175418892ed0b364eea09dc043083204ec35985d5178e0b941ce413b804a0064126804382861b3c20b8d41083213941fa8515003e009400c83f704ca009ca6880fd086a010c0fa8263089e010c1ff82fb004a13540f680312b3a0a4c00a8d9d0876217416a92f302750996012801f004e534407e84e500320ec4367843902ae0ccc70083c507ee105c02182651eb656747ae8cd104da300a21dc65305820b1404991f084cb08d400c802504c70c641329259017a0b4ca5a809d04c600c21e2c4e505f637b454983c524e110e611a8434886f03dc957443585f626640138019004a007ca6886cf1c021284a9492af07ee21c21f0c6b307c22b9a212c26d202d10867898080883b17440214277847609da0a2c5831d7504ee09d81451aa609c4727414584e60512019cca9279a00ca1edd567279a0ae21e5c0bd25f50f1e63286891d890f1667a8836877f550418043af847e08ec4d243a182960a0428a437386e64e4a1cdc4e10ec9027e26c8d1d0fae145204ec09d013e00541cd43998bb218ea082c4e50a2a041446793c4872f12cc4b84391804a00648cc8c42864b0c94ab943758ebe4aea055cceb0a0a157426e84d707ba193c0948d4901550d969a88dc4869749bc0d1433d9a362abc3c38aa90677043c0d94339a23606ca198cd1b031a0caeaec8f3c864b009400f89b51bd9061e69a853f1ee2061a188c5df0d662f1c17fc39f00550bb626d91b313a10ba631781fe85cb1bbc90e93c685bb159c38e42c78dfe344a098c6fd1c6a04c215acd2d01010aae38f8e4a85531bbc40942a786662dea095c55f0255031619980c484731a7411c428f8c2a3162145cac11db103fe07f93b8851316e47cd427d83ca0d2a13ac3a709364ccc44540058cd60012130c6ef1b25094e0258d2284971cf454d42398d2a248210ac843137507fe2dc86b30ca2522c0a683f91d1d07f61ae86f1125e112c0e841fb8dde1d7ca4641e38dfe1bcc71941dd9a261bfc3e041db86ba508caa341d386ba0d420c4c1d1031218240e9862f173229fa0e9c60923762a0a0c4c82903a6146c53b818911ba075e08a8f6528f608d41d895a68313074c327821d0ac2258c173823b24de29440eb85b91a3606245c1895083af0d7410e8a631052193c5bb814d0bc2550497585ae83a729d40e988dd1a362a0c0eb861714fe1b14aa48a7b096219f432d8a8083af075c5c984a70d01075e53a865f14f5074e0e9810d022a29dc0eb8d1b1505075e3ff8a63298e29ea0e9d2a306120c140ea8a51046a0bbc4b18d1b0ca20d6c54181d31501075611d830883a745b4ab48a7e83a32c4c0e88a7d22322df20e8c1d116e6074c17b94f5072607dc48d872329fa2dac0b3926b233e2d820e9d2d115ad074668d881516fd071e555836d167d06de12b866b20a906ce0db8a3b0dd6071c31181b2838f55d40e38a3d0c56188c506943b1475073688c86ea8397449437541c793fa071c9ae89dc838f27f40dd857303460d6c17b916d0dd506ee3758959224e28ec0dbcd1b148255d43158009141906ce50d85ad0cb606c695f867908a217220d7c241053a0c240cb83928357323434841a796ee3d420d1c1a70346346c0048b00834706ac0d781a316022b44ac389ec8347069c0d8862f2a06068a0d8c1b30c562b520d7cad50c5627b411a81a7035e2bf42dc823b12f23e6c68d8b00835f27b40d781a715aa08ec4bc821d15962b820d7c9ed046a23e40d78b01034e2b540d8956915fa18740d3956903672bf432c8afe836306ac04188f9022a069c56a86510c9e06c44bc8ae10c2656fc2608d6e836323e40d58083034e2b54328864f12f22b842608085076e12bc00092b11e0106be0d5808315a218a431889ec8357069c56a94e50ae22b820d3cafb021e27b20d1ca590d8a1b9437e89ed296634f427b8afa83332d6456789911f7e281a0c8d281155d002631a800883131bc41ae944f010105f62ac922c82ef0d6c57941758c8a1baa0b9d5590be24efa0b8c625140a52f44f9416985560c220afcb8516e24ae20a6d3d90bc105161378d5482773954731826d1ac504de45586631161049e09391c718e504be73c8b0a824f31cc89f811d8b761792056ca23015a28e208cc9a90cc6269a081c289298103de359946c81e71c3c34c835081af2d3c9728b4881ab13744df40b7864a48f205ac65b0c8d02b652b86ea8157518c04e94670bd502a612b800281471564a274083944e02a405183331652043c5d980a301521b2404189af10fa02ac5c3821d015a2ba417b835b07160d8c9ea932306560d44a1c831124b102b60878bb301462ca404189af0ca249bc1b48235280e55a45da40ab821e2ecc0518571100a2d7a054ca951a762ca2041cb2901062a54a7d8a268107020c5db4089847649ba041c0830112028e68d8bb881132ba414986c90666289c1c5836327aa471412887011a2e182413a40839f7e289a018c083237600c2041c629006300c472982e704923f8c7fc83350062) (q (ReplayFast.packedGroup 6 0x1240f5c39f1e3105c66fd8514815b34d468e8f1b003e461405681eb01af07844d640ad9e3634d4961404b82e2007c4ad919f02e2035c6d68c9702c604841ce8d9f017e012c0868075003e005426c86b509fa352438485131e8e00ac1fc8d1b031a0ff463d82ef0159035e006919f1b3e1e0405d8df7192e007c00a84d90296060439e8d491bf2461421995590d960d4c06b82f48303007c4ad417180ea007c68e83251802013c17f4137801a005426c86b50d9634241808225143104ce04d89ef1acd04be4b682b8822700541da801f240e25a2085c01509b200747b389030e12500206bc63d1b1502e678f89f281534bdc1604043ab3a5762011c36d2a85007e0118c3f001a005426c86b5233e4b2c00f873d18e234746a48709024202a478a83f112063d3c6718d1b01ae14ec05c86c70d96010a06bc0d72712252464b8fa9157d02a626c92cb187e467c5fe801f18e21c24006801503b2042c1fb83f11a3a35248c681210dfe008c35a8d1b01521b1c004926112920e8468c807b017102a619a818d12aa02a4548410b987e007c39e8e7681af0cd436380091291010e13c810b022647b4587401f80860f2426c92cb002a007c65b8c3f233e0bb4a758d1b00860f5c00683f701ae13641fb919f05da30fc00f813307ae0ec49658023002a1ad4117853b0dfa1c2421f959d0661035e35b86c7025d007e61f81331a36010c1e483d7001a005426c86b5134204dc78d8ac50242552c18083f701ae007a09bc133079204dc4189512826f04cc02183c907ae1364965919f187e003400a86b50e121bfc27d8d050a76098c09e83f702e20e4409b86c714b613b20b8c70918ee0a4405e883c826f04f400a8d0509b24b2c8cf8c3f0a760034aa69541050a398458382c1229e13b2099c04307920f5c26c92cb002a04cc7ec851c8267008c1eb84d925961ad460b86cb0d8e1adc61f919f05da53ac006804307ae3aac097c18d13c60cd40b890b11cae3544097410b956a2f6c5e7902d1609035e363813710f622944488907116101ee01595412b81010e1eb84d9259630fc00686d707ee105c20c8043040a077c0f681e902c6057428a86c72b3a035a021c04308320fd41eb8c3f09b24b2ca3983c90046003400a86b51f1201ec0128f7b26060c4a06bc10d02aa004419e9281036501ee26c92cb233e30fc57689a1106a5344015857d027a55640ae810b1f524f94059931c80870034021807b001a30fc8cf83f50086035c1fb8bf30792136496580152a8204cc41a94d100561c2409e810b016614ea099c3f7187e13649658015082e0f24aa0919f1a361064a3980230d6a0094143853b06ae1bf498187c12bf247b465440d7a3aa456465191f1056d010e68d83f507ee2fcc20c841709b200340f681e90a2a1b1c8f68032804730fc006801509b21bd434d86a30d4e1bbc37b89c318e253ac03f91d7233e010c6cf80230581010e37794eb04c2008e20c813280333cf4307815e801b00640fa800d002a1364ad484a10046010c1fc80d70dea1bcc37786f719ea4aec9dd933309fa3c5490781ed135632f423782b30d75035e1fc86cf09b21ad48bb925d2792463c4814043ab52128435a862707fa1bdc9924023ab5212848cf801903ea003436784d90d6a30fc1fb83f118fe1bcc35186ef0dee33d495d89c327763934907401983ea050c132804307ee56740a1919f0046346c132839f09b2010c1fb80190d6a1b3c00681f5003e3cfc0c68419082a105c1d88015089a37f497891af02aa060426a86fd06c655e406b95d9190e0e32132c023233e0034367801509b21ad468e84fd02521c2437b8d050a7631ec11794d08087008cad484a1028207d4006801509b23004ab9861b073e1fbca68802b24aa1c243e1804f00921354160923502b9008e0a0800d0d9e136461f8653269a309478283df079a010c0ab80630659007e010807500460c8c3574019987e07d400686cf002a136435a8d13003e34745428b410e121bdc1ec80191a0a259c0c04263802a344c68e870907b234140154043802a34140fa800d09b24b841cf8565094249541f480430de61bbc67a92bb0f8e0ae416d93bb03da32f2021c4d90d6a4bc45668a2d008502e605c8e80841708bc4db41f5801a07d49788ea7041600340fa92f10b7a13643678d2107ae44dca73814b0866030479f420b801a07d497885bd09b210da0fac6f70fce1a8c64a80390dde1bcc3788651001a005426c8a8509fa53ac03f81f504c60c6c18c83fb25c233d49dd81ed1e2a483c726820b0daa0a0c121953a84c70e74906806883eb1bdc3134143801a1b3c26c86b50286050480980c506660cb437991af0fdd06062e18c7f0173006c6c6400d8172003463881438dfe404a006c1810d5602e40a186510bbe325400a863f07f200320c0c14301721cf417c8d2103023cfa0a1d19f01720bec17c82f70d4e1b3c00a84d90d6a4d3468e84fd12921c2474040ad860a02b205cc2f9002a050c79a80b9018622a20a1c14305f20bec17f8181818220e4758414385ee0be400e8017002a13647b387091f2e240a09dcfc91c05007e1e48d1c80331b3c0a184190276139428a80431e72009c00c83f5082a098c38186b50e0a07d43be847f003e4c3c0ae401f8e0a1c0c79c80270efa11fc0f38143003e1b3c04980cd03021ae435e93cb02b9) (ReplayFast.packedGroup 6 0x986a4b94d10b7a177c16c85e0845b1d7495085e68417090c45c41e78916079a06dc0db03cd07e68e48d6a83eb4a4c04141eb8d663ada00cc0191819079e00c8bfa83c3006463a41d3803245ba0ddc5330345067e11d8a14833b142ca4f4191a7820f6a0c0c4df1ea613fa0b7c23b23a5057e5e594c71675054e21093b2826f18cc6a041058c762102066c35d132902ce43390a88163183485440a78152226a04bc8ed29f622fa042cbd704ae2aa2039c9f9021e2caa037c60903fd01b617781d280d7288c46b808512b9012e34d86a3089a4f8c314860723da1d2a00ccd1b00e6203400c8825009653ec3fc4019803201ac037806d033e04340ce809383e20a9a039c04b1a5e1fcc035804b1a5e01cc665880080e7006438f8d2f009620543fa8d2f0096006469e935d047e229c3f2880280e320540dd406b8126012c69787d08097029c066885b00de01c40c880a7019a025c058813701060064037806d1102067c08686b10126012c03580730a6a4f6c2b28c250a021b1c0ee801f020a14548c6839f287202cc3944137910201bc0398cc2819b006438f809700e601c4681806f00e62224661853511aa21fa058c0a701261f8c00c871f012e024c3f0804b00de01cc66187df0aae044a053c09301621fac0498097014e1f82059c04f00f502c6665809710ae218c053c073259d025e04b80a70162332c0c040a7a7ae029a058c09300de01c43ea83430fb1029e00c832f112d025e00c809300960d6c04b80a701624f5c44b854f08b6513a058cccd19961f72053c09710a20064666832f10b5025e0398071012e340c43140978032154c049804b06b6194ca2793d70fd6332c44b40938032024c04b8081012e01bc0388d2f0ff20d0c3fb409782a604dc066872900da01cc0388e69012e029c74391c9147d029e03980cd00da04dc05380b31d35029e0a981eb012e04dc066872900e601b43968e8700e601b439491e51c3e01c47348669014e02c4039806d0bd2180c1658e5e816702cc0fa415383d6025c09b80cd0e5201cc03680711cd2032c064842a819b025c0f581530196032424f8385019a057a0a9c09703d604dc0a9944902de463495b93052382009c07e914f22c2111a0b7c0c71dd9057e09b944900da01c4610809703d61ac40af862d070209f495b86c91e39057e09b80b30415054e04b81eb288a057c67480cd82a602cc09b806f00da03320afc09703d650fa066ce391c7a1c5471740b383d604dc05981e703c21ca430f918c816707ac9614097819a025c0bc82010c3d025e09b80cd06be158404b861f038201bc03681551c59025e0668137012e0d3495b822d23b1025e789817b026e07ac066835f0d6247fc3b080b31ace319c04b8053026102ce0598461074e05ba059c76100d601cc03680711d9a39a43948287050a05e40599285096e3a1c74d914503e9033609b806d00e60984394817903d607e42b2857d02be125c06684b11d2d07e6130807300da04dc74c80711cd20a1c39480b31d0e05e40f581f90e2a128c74d426183d64632116c06d00e20ccc732420b80da01c47388e6d0e2a399a0fcc06d00e601c4734821f0afa3a6c0fac7151d3107ae09b835f00d601bc03680710aaa07ac0bf88ef0e5206fc7158287050a07d440b898d024a11148bc41f58aaa0d7c0bf81bf088226320f5d3d700de01c442483450dd506461a181a2830301bc038883b068a20320afc06f10e6225c5a98880826f01cc03881371a06225a09bc09b199a0336039807110f1024e09b835f019a024a0a9d43f28b24702066c07300da01c437886ef18fa054c61080cd184d054e63e91ef0dde1bc404d926901660a4403f80cb0cc904de38f807300da01c409b8c7d2522308466d928d22e208b42d14137a7a2024c1ae91430aca20540378071068a20ec9958820819b5164154409388b62652025d3dd18f9006603980711a0622ba002c0050e7a0f44a728f1b003e003426c8d1b19e20064025859f02a6051c28a81712ab21b2c52a84a319ae47b40c689e302be374c872840f21d5012e00c800d000a539439e801f19e253ac08594351e3607e407d83d129ca19448cf800d002a136435a913f0a2603dc7a38d19077d00660028015001a539439e801f19e253ac08583d10ca250d478d919f09b21ad492a850d0b723d1c4c78d190055001600c8cfb2316003400f919f003233ec78d804b030215dc6fc8015286a137403a83131e0615d404980cd02160ed432985571a36278c00285bf0d963c6c00f86b5131e04dc8c480068303006439e846f09ba33ec78d801f001a13642cf81470a2a05c4aac86cb14aa335c714404b801a042c00c8653002a155c35a847f0b22346c025410b8de21442025c5570032194c23f919f19f650d478d873d003e003400a84d903f24f4c9e294390de6012c03c80c10186315c405404b80321374329801f001a136435a80d500f60e044f180050d9645dc10540198032060400f8019021a467c006873d1a92346c056804b15064a0450a40ad832206ca025c04b0ace2a9c9408a388097012c53988ed152207dc799404ba6564a045024019803e136468e8d35015a012c00c81708097007c68e8d35009600661d883fb1a36063400c832a8097003419a8d1d003e13648cf804b1e36300430d81f512ca1d9c08581ea83eb007c68e84d902ca))))) (q (q (q (ReplayFast.packedGroup 6 0x5f20c4ca3904fa26f2079c10f1471022605a8202807b03cc679803d03120224079815718750426200806e811303cc359810901121ac466081fd2b8e33e2084c0f30d661ac408486392b3a33e2084c10901e617dc67c41759a363f8a084c0f3021233bc33b860319f904260e8810902ea03cc1398ca683a303cc5fc417583a205d435986b1185905d66058d3f07ee1c1438386fb0e0601bc0ba81d300a600f433341d181e6315467c410983a204220fec0f304e22fe2084c1fd0d661ac4ace83f7021107f608480f3083633e2084cc1d00de07f46058175021107f635986b10771074e35986b5082a2bba0e8c05501e61acc38386b50e06092476c8c9b07da11bc054418981e633920bac413081234a2084cd27081634fa079c0f302ea062462987030e0e3464982808905aa58541b592f303b20422079c17518a6022435883351a021c1435986950e0e1a4c37d87031a36278c0799567043e57220c4d3050d620cd4359824919562624ad091d906da34020bac69902ea0b5416984d482eb453c18580890d661ac41b582eb107e033c08483f7183a0ee464f8d391a22180c18c831d1a8e347c634848b059e074a084c3f70d621acc0378641077234e46058207158d022635986b10c721ac4359959d1a361ac433591ed1a8d01f632d8be280df01bc044817480e3156c03e406f821201c40378189102a29fa0c4c10903f905d60ba89d51a7627d20bac06f102a01c60c48175102201c20bac18902120224436807180e201bc35881e3202502260c4806f053a0852038c07103a20cec0388915011201c410a4089811201c40e882410312282c4fa84cf02ea27a41ad82f70ace486c0b39187111e1baa0bac3690ace14c4a6f82dd0d0e05d419f408980e209040c482151412282c4fa856703a20c2c037921b066605041c594c7049208f479583690f3901c608482a716c62844038899b011208ec7b28ad901022472038c06f03120ccc1208109054e2db45b18b7500e20ad416c8ad906b6096c82942d98212209c48e821d16ae46fc5c042b5848608d40378189066604241538a11255e0bdc9378ad8854f01bc0c4829d8c5e3502120c06f03120ccc03782411f9609040c4810916ea284458a94c7123a0a7408682a7043a0ad44cd808915b10a9e084806f072e317c340429d80de042450881d5133608741cb88870d01090612081d1021e06cca6389f4848307440c4810f118e27d496889e929ea1c8a0c4c189202a06244fa8a63048201c403788332ad1062669d8189021e2752120c10914fe07f669d8b148333155c0c04093821a024a084c5e927624542066c6f1019a020203ec6f1054d01c6084824100fa27d40cc86fd00de1ac432981fd118e531c038410980fa281c08486510dd6074432d8623036104260cc824100fa204437e806f0dd6195432d915102122842120c07d0dd601f44ea911913e9066603e89f525a227a203ec10f03a201f458b884f0e161bf437a8709240e2604037865b033206247df8abd22a2042458a41998e121c2c37a810f03a201f437e920729f6260203ec7090e1601bc37a810f03a21bf4903864f1a7606249688393071607c41b1824122a601f45ab88690332042608486e6848301bc364870b0dfa1bd438492070ff626744b982f7238a45b4084899a80fb1c2c384823b2a362e840b7829d06120bbc13c807d021a0d440e188f0836316b40d8419faaaa06ca037cd1b142a085458c806f1f760e2a037c2d9048221bc5c2819f16e24ae40c6865b00de19ea0cfc19f123e0b644168721033e2f4448f42d9933e08ec0cf891f163249bc1c5829715ba0d8c13c806d060509060cf891f163221bc16c8add048208744cf838b07260d8c0f882db021a075216dc35d0ac2070c0de932900fa05ec14c829d04f208d4ada8fc684832c640cf891f05b22b741ae81d105b6267c120839306120a740f8810d00fa4e2a16dc1d1033e247c58c82d915ba0e2c4a0836315060bdc5c2888f05c10b669688b18833f2c646988add033e085608781d0833f2c640cf82db298e2de20cfc19f133e194416c8a8328ba2e141d8865b22a2063410a8ecb16cd0b6e0cf899f10de08d412282431eca3cec5b3419f96320a4ca6381af16f207440cf8f6523a62d9c5ad855707ba193c6698cb90a060c3c33d42d99a762c62159cbeb05650ae65f88ebc8507095414142b783be4762159c5bb291619447da802b1f2e179a154d32b13b10a3e0d988d7071e2812141c34b036504d61ad896514b604d41078f6f06fa0d4a0c4c18913a909fe13f930683eb0a0c039c1f500e62cb2084c5b9296e0bdc31786cd0212181c25192790a16572a084c5b9296e0bdc37886b30d9a0c64b1e8bbf02121c2c7de936083eb19841328d1b16620ccc2f48617051e2cac1328d1b1662197431a8b0d102a07d2153c35d289d0a3e330860b0cf509961328b0d054e2cb41548b310d620a3c59582b70e3e0acc33085b31636156491693cf13090ade1328b0d01060a3c59582a717562cb2147c2a7165a0994586828f164e2c6a147c28f130a299ca7d89f8851f193c1548b31054e2cb41328b0d00720acc1ad80a3165e0a3c04142b3854e4b02154c865054f01cc141cd1b166109f61208cb480e701cc1328b0d1f8a020c259862b2b1e2cba132cd1b16620024039426398da274a058c0b11b75) (q (ReplayFast.packedGroup 6 0x1c8c0338bdb062e486c5de434397b62d2452381670686019c0bf92c916090d0e2b38aa529bd05e61a18bd100ce467c5de865301362d240bc817b02ce2294523894107162ad41b18cc30da610a41428e50867f2e8c5a4833f1a762ad219fcbd100ce0bdca7e8363067d0d0e5d18bd117ce0d0c8cf8bbc8687059cac88066867f415c5f3433ba98e2d2218bc57f0aca337c18b43318a52063c19d8b050ca62f9c32d8d3b156a00145de81151eca408c11a8279066106ae1c58529031e0cec582835b06c60db455a82f726460d445f38e5702ce09e444e418d867a00c41c5836306da2ad417b8bd106b61bbc1a8932304f22f9c32d9151031a1b341c9867d03e2129c2cf86490b5206aa19ed41507150cee0338b4906d225140b6929d148d0cc61ad94c112a50cbe27c8d80865b123c18683c2825f35fc2968dd4807b00f4097432b807a3d1a194c03d20b506ae01e81aa83c700f40f14275807a09d205bc03d016d0c8e01e8f86864300f4284431d807a3dea18cc03d15b50c4601e8c7a861f00f470e430b807a17d2183c03d1c0907ce01e81f285ff00f48d142f5807a47fa176c03d24590ba601e8bae85cb00f461942db807a57e216cc03d06410b3e01e918e856b00f462142a7807a565a14ec03d2b790a6601e8ec684fb00f4a964241807a533a11ec03d131d08c601e94ee845f00f49d4421f807a44b210cc03d19b1085601e8d76840f00f49cd41fd807a46ba0e8c03d2625066601e822e82ef00f41d54173807a45da0afc03d22a9050e01e870e826f00f435740f386124a04ad040b39f663d842968fac812700f43548efa802f006c00b801d07c6240a039c55300cf024c079813700e629a403380b316661c7c8a187e50aca1b049968b36816702cc0e9413781264a2459a4073807a024c079881516660ccc09b8b370d9202cc037806709660744930919f02821bcc0398517234a1984862856502e6433209bc09301e604dc14e8b34826f024c94440b3812603cc0598143026e2cda0a1c0f30126066459a80b30c464f3c4c3814300e6057c4c98b1c82bf019c0498199166a4f3c4c385ab0c46172a059c0b300ce057c0498199166a188c05a8b3882bf024c0cc8b350c4603cc0498199166a2c74033919f00e60ef49728b388167024c4c38a6929f627ea049c1fd00de024c079815f146605dc4ed806706da467c51294070c5628d47e2862f036612cc28b80b3222107f6049815f033228ca0f7c3d107c633da0bbc0f306662104049817700de03cc40a9059036505de049815f14662984079415fa2522f74049c10f1a76057c049817683b715c4037409381e6019c049871f22861f942b2942b1545024e0798093153d062630a806e82ef2a840afc0f3102a057c0bb8189033201bc033821d03b615c45c641db8332019c10e823101e60ccc81381d1908203ca0c4c9b901e6019c199919f10820b9c4a6908082ef03cc1c592d106c6341c57a415f82ee0624033823b24de2bd41ae82f702bd066600480f2831306246a080f2831303cc30486350c5e01bc340867b096607ba0bbc81501e5057e11d8fc281e7346c51c80f3021e2f3a079cb3b17aa196c079944b154d03ce0c480f302be2f5432d865102ee0634a64934a831300f4079815f17aa196c59d86f11122090c122944b154e0bdc8a8818d0b72260a0afcaf925a22cea079c9bd02be03cc1c58b3a81e70d8c5ea865b00ce0d744de80f3172a535417b835104f2192c14c84530cf903ce0798bcf03320f54037862b0311057e5ea815f15f106665ea865b00ce03cc5e7957f043a26f40cc85a90d5616ec2de81db1a1a2be20ccc0f3179e193c2ef860903132f245ea415f9f7e28e2079c62300ce062405a8bd480cf346c10a8067040e2a9a033cd1b042a24e40fe80f3172a019c5d88ecb10ea3d947c183b1076e1a2c11a8bcf00de08645ea91ed085a19f2033c2151a362f5410a8d1b02be2f3c0e8893903fa03cc6988af9172a2244033819902de26f20ebc4af00dd06660cc820b02ee06320afc10f03f903ce68d8215127207f40af8bb101e604547658f65179e07541d8823503ae26f4304884723da19ea0afcd1b042a224403389b505f2087c57c80ab02be00c210fcd1b042a07f40e885731aa249bc0c68cb1179d08560338815040e1c7c0fe810f15421f948a98aa2840f34ec0e841fd83a2019c68d8a39102a34ec4ed41d193f6019c68d8b3b102a29a4178890903a201bc58f8b3710ea07d43c38711166907460fe81d1166907f601e80671a362cec40a8a6913f61c7c3f28b3729f6261c32882f112120dcc43a8ac303ea155c66c41d18c5627ec1838b38830f0eec037415f936a009400d84dd19ae0a1c03d8e5907a6061a033c06702be346c59d415f80ce057c4fd810f166a024e00481d280cf024c466806713d658040af409382be531c0e8806702be531c68d893911ee488404992a282bf06cc03381a3166634c4499406783fa081c0af82151a76043ca7d8b35130e087c0338b36843f21641744215839a27ea0fec1fd02be29a4a638a9e840f07f40af8d1b154e2ceca5c8bca83fb057c0e8c90911c6446449b415f9a36057c0e889390d920ccc17b832883a3057ca7a890882bf346c0af81b3298e27ea0afc15f021e35040e88b330b6e2cd20e9c80f00dd074630494c7173254745e2417d807a) (ReplayFast.packedGroup 6 0x4340b78141074a1b3c26c813705de0be414781e31e690a3e0b780c502820e9426c86cf026e0bbc0868331233e078c5ec8ddf046a0c2414741e3860a0f620b7c0c509b23cdc69087e70dee0d14ad4812109420fc41d180c10e99031606286ff2026003401840c582de31c406290131a82105c0f144158c82407a0b7cc71076201040bc841502f231c41fb800b0b560ec4006816e85e70bcc0d9420b84160ef2215d1c7067d0d4e0eb8680811f01d4047433b8676019c1a9807a882713040d4837d882643021bdc17f069a0e321b5c43100810686951837b06fa06841b5410382060c12214c1d707a50e8624e83a0883b37c46f28d86882b080c9724413a18e14b47c54411a8e6042a207c30900d505d60bc823f012605d2206c78114aa13221c9c6170c462ac21abc357072607c42cf840b894e2f7433e43ff865e0bea1abc1b3298e0d5a030c3ff00c10ece1ff8b4c80df0ecc0374409895201ba202c40500dd017e02f806e880f10440374403881201ba200c40d00dd0f7e201806e879f102c03743c5896601ba1dfc40700dd0eee207806e876f104c03743b58a2e01ba1d5c62b00dd0ea62948562874714a42be43a18a5219921cec52922910e4629491c0831714a40c540678a8e019a1c6c54900cd0dc62a5806686df153403343698ade019a0c1c18300cd05fe0bf806686a7139c033434d8aaa019a1a2c55100cd0d0e2a78066865f138403343238dde019a0bbc17706450bde2ed8f76828b07c40a24007818e001a05bc0b71405094e1d1832e80b341942be401980b20062003c0c3000d07ce1ad8f6e81ab094c73a40b98aba035205bc2df016d02d635381f281272f74049915d0cf5024e04983d3016a02e45ee83d907ee0d0c94a806e84170db41e140b9a2a6002a05ac3bf25a20f0a049c21d06ae01045ee80b507860d1404983bf01720da4a12871881270f0c049944b0779024e1ad804105ee024c8b6800a81270bdc01c83d90b72082c938940b01250d161e1911912520ef21a1c6090c2e07fc00540b5836602d403380390e42005467342f389620f4a05ac0b500810b761fb800a816b159c8df82f307a60eec26780b5043a0d5c1a19265077d02d617983bb0ace05e426791bf07a60b741df926506ae457405a434380820b7616e82f3801a11741de42dd8776159c32d921b0e2e0b740b386c106c64c8c1de429b8536459c89242038c4201ba0d7d0891f0a14b4847419ba5ca01020bdc25513125204336416f82ea17320b6c32907f904ae1949254824705540a7809e82070bcc17886da81b717dc51040ab895a01ba020c0db01560d143288041000a303a06dc0ab008200140558041076e0f7c995800d075502ae06d83c501560f3c1c8816f0dd5036e1db838b07220edc1b1836906da0e341d5835d05ee0d4413c80db02f22da437540db876e0db41d58369071a0bdc1b1835d06a605ec02083a102465312055c041076e0e8405583c50256066c1b1836906da0e341d5835d04060d0cada810302f21bf41ee94128157036c1d4804107220edc37581af015605e206dd4c7076d01061da80db078a010465f83aa80830104033892901b60f141db94c70751036e06d836f076d036e1db816d0082019c3918363033501061da8041076e0d3406d808106df4b441c6434d869a14a41ef83b72436059c0cd836306d24c8c1c6434d87520edca6983aa81b70edc02083a9298e0f12020c6eb00820e4432683b7076a01041c88d3b0756066c1b4838d05ee15fc1ce839301b610040ea40db86de0dc41b184cf031e53f40b3921b0a721c5406d419b87160eda020c3b7008205b669d83aa80830ed41db86eb02da0e341ad82930afe01041c5818f076e0bdc1ce836306e20dbca7e8167243615ac38a839301b7036c33e4041876a0edc17b84cf073a0f141a688751d961a1c020838b06c60dc41b7835302ce330c66a819b0a72034c807416d876e0da40b683c5002a156c91081f111321baa0b6c3b706d205b494e86ea82f3346c0bc428f9a360a3a035cd1b00d5025e68d8096815b346c05640b99a3602e213dcd1b04f5100668d877687eb346c8f643e19a36278a1efcd1b28310f6e68d887a87b3346c40e43d79a361fc21eacd1b0a410f4e68d8a22879f346c5d343cd9a36249a1e4cd1b127d0f1668d894a8787346c50243bf9a3627ca1decd1b13c90eee68d8a2e876f346c5a743b59a362f0a1d5cd1b15750ea668d8be08743346c458439d9a3622b21c8cd1b139d0e3e68d8808871b346c585437d9a362b921bdcd1b12fd0dce68d896e86d7346c48043579a36235a1a6cd1b17863d944a543459a361bac08781788687346c101950d02f10ae670c82b8867f193c1e7811c867b0d34a2b433b89a6019a03ec66100f90cc637882f7026d086e426821a814f333c3ae80a682d334f493781688427084c7854209804a08220fcc0bf0de207e218bd25d10610bee2a2806684cb4e84033421b87160992104c2fb255d06ae57b8066831b0edc03741799692291c0188179031a321c1c9418d831a019c0bc8945066206aa0bcc33d043600c40bc833f0412187a0c6c18d17b60c5c19d8944862f2d2419e8b4917a2086e1a28081071a2f6c52381f1062e0d1410d83430c3d086e5f38ba30e36086c342810d22560d2e9948066868b467c1b1941506da2ad417b94fd02ce))) (q (ReplayFast.packedGroup 6 0x1d403c800b0d963dfc6488e8280f3012400f8c0680eb01240068334809f001400680491e36007c69281a909820cd4025ce7f1f16065477840338abe1c3403b807507ae04ec1274031864245e41d14005800a0144027801f00921364a72812118e20ec41e8803104863ed49a9807707b601041b881d708b100c626c8049003e013c0028051233e539463885dd0bb608d4086800d29260444018852f1fba02f405f80f70ce6002c1fa8189081e3aa2018c005009e31c42ed85dd09b2012400f919f29ca0f4408892d5292608d4086804b01ee002c0c4840f1ac63a941dd8c731d41001600f80491e5a001417780490066043400695590aca0c141de932b0785001600f809f0e7a0f4404e8c73009200cc04f809d0016467c086801f0062048421482050092001439e801f001a136403c81710cae167c3ed930303e22dbc0d040798aca50aa018c049001a027c04e800b0d7e467c027803100f208140908049021a00340aa859f0b4e0da4380958b16de040a04fc049001a007c26081a9013a002c08683f50cd601e4056911302aa3fac2c1942a813b00342088cae80f30fd4a8f4033a33e04a408b80fb009e012402080330b7a338403b80788067013c0198c7107a204a426c809d00ee144c1c4409d8092010402780330252045c07d84d900f2144ca95407998e20f4402484d92a264d4c03c83db07ae0dc42188d2b071e194400a853a8067003400f804909b202741ee809f0292030407b863f07ea19ac01940c1870607ea04fc09d07c6003440580fb07a200ac0248149029608ac1f083811cf90276638804f809e157c0a580fb0aba0d142ab801f009204fcac58eb30a1e104a027c049003e0e9427d87090bbe17942ae83450aae1bdc26c863f0d960fe428a823d05fe3acc1fd828101820742021c02505fa46441118e472b1500c61e1820b13920d5a00fc0431812007c024803080870fdc024800b0086043400f8c3f001a013c184928104760dca027c2f30c2e189433c40439a3a01241d88d2107ee05e4021800a809302740ee8d1d082e02740ee809f009218ea011c1b3118a008c4604049813a3c6c9a084c1013e3474ab98c0103ba344c37b82f7068a0ec4304870d0e1213645a0800d073e0c2c78c83010092013c06189b705820d3c1b3827b018a4b944758d3b12210316492893b128602ac22c40c385ce02e4800816f1ffd02e64c4825529a6568204ec0c5013e003405c809d0e3e155c70d948f05da044c2ba838106e9027604f80b901860c5c090812909b2332436383f9028e145404e828104b208c4638409d89b21b1c0a38515013e02e4061831707f253441fd81210252005466480c5001a01ec1c092bb054e066404e83a303a20d14a398c710ca6292415f409d818e02ec982809d061d07461d1834500b1051e04f80b901860c5c1fc94d107f604840948b91002a136466480c50d8e00340a5813f028e052428792611082057c37e86f3248617dc11295411b4200f41c0826510ce18041be81d11b82225415541d187763282061c4d9018a027c36380c309ba52a40a5810481ab37842968de88187031404f86c70c761b9437f89688173027c124812109b23324363800d09d602e42bf871f2a924bfc39e8557175a0354735948f029605542b2857506d20b9cac595291b0a352c1ea87af0f6648a43b880c30247262499595a081873dd415d92f51c2d02e626c82e7001a027c66480b91312095433694b92b4102e604f82490172055c7fc40b9813e092409080c50d8e003426c871302463ffc0f181d103fa030c05c85fe83c7031436384d9112628840a586e30a2a12840bb81e318e253cc1a284d10745078e25084d91992031404f895b09f6118423685b5028601641a483608247027c12480c5024636140b7c3bb1b2d048e38984d90d8e003413e81d103fa030c1fc94d0818b007c04f86c7187e1364094810d001a03143c687c1029614542b283f1082e1cf4638824b0e1a0d14140954d01e60a0c00b91bf0dd5031637f8c710de6007c04f86c704920b9c26c800d018a480c420827d08462882062c6f3003e027c363824905ce136400686e302ae0fdc13e8892813f1b1c04f87e50c5e16e437e86f30e02077413085e11a3220ba04fc4d9199253943c386c7013e31c46898f6707a20484a54814b24c2210437e86f30e02176c0b7809f001a31c41e884d91a261b1c3c394a90296498442086f304fa176c0a482e71441027e26c8cc929ca1e1c363800d0e121bfc37b870d0aae0d143c687c104fa13040918609018a0f8c1e885db09f6027c09e813f02a2562c0b780a503c654ac13d81ef11d61baca7d88bc84f7208c6a783bb049d07be0f788c1116a3efc46c41ef8b621a041cb893c83c700ac3c487d30fda16c43f4416f9a0a0cac01540c58dfe1e1c363878d02460d14a72855709821bdc26c8cc9001a3474086814b0a2a0e942b28281094204ac1f78137066e0bbc1d180bb1b3e0314182819e818b0c143758017086223946fa8adf1f31005e4fb932b13ad0036062800d002e18bc80986ff24a101fe0dd92a3033d005e6a0800d818a005c006812100fd003636784d902de03140a083a50662467c0068f1b1a3a2a140f783d704f6380c721407f8d9e13640b780c502820e9419895a929ca078c37b832319ea0e8427e807f106e472494141e3818a) (q (ReplayFast.packedGroup 6 0x428a00bc00d0202000c19981e501fa041c0ab814b021a030c2bf802f2aee4ee451483b5084e0eb430486e1073614542b288b308f6005c2c683c72bc1041e006810100060ccc1c0833702aa052c08680c3020e3d5c7f281c902d63e740f291d9214105ae15d80f9271d041e70a89d900963ec2080c00d021a030c001833302ae052c0aa87490202041c025816b1eae38540b889d3061a4134ab3907302ea05e41ac82e101fa41744a78a2920360a5474e41798d5a1a8418390a082eb0d740bf835482e33f942bf836d03ee4284460835d02fe0d341aa81bf26e60a8c96d416b801a030c0018333020e012c1da81570202409c2bf842700a60e7c0b58c5102a505ae213839f00a64fbcaa687011ff9041e00681010006055c19980c30afe437c6e7814721c61b8c08383b5080600bc869812505ea3012083c00d020e18d402882491db2093492e8128829349ac0bf4101801a000c0aa80c30666013486f8fd30aca055c3a4814721c6040408383b5055207d2080c00d0dc2089c11e81010a0e04da0a3cdcf076e09c4083908b2272411a083c1071b9d04f6001811d20a209cc0ab8da8823b000c137826d02ae37aa083c00d202209b4139908b208e438c31993cc8187003400180c3036504167c9800c81870ccc00680c30d8a409caa440c3818604141c58a00820b030c9c9940713c1030e0068b93005e1c7c06181050bda454c4f04105801a1c7c375810513c21b143f2954913be18240c392e4820b06242f140c3801a2e4c017871f06da030c03286c50fca55244ff8609030e4b9437540c3801a000c38f85ed14023ff4304867e80cb454c500404d95d612e2025c1f506da2762017c1111195000e0068003006a18cca8f802f2016012c0068003006a18d4319804d00fa432a026c00d000600d4319866a806b2104006402f801a001400186c700ca432431a802f1a16105c20f90bb1b8a00d412681730a1605842b493ee806b00d400190c5009a014473f8ef101a213bc0308ea30765019662f800c805f0034420800d005e402c0018635240619ac865807d009708fc5ee404584b60642017c00d000618d492e8ed927920924022807b005608441119067005e107c001402f8526000c7c58dc520fe4c1415692011cfe42cc068802f1106478c0304045800643147c5806500aa01340288dc5217639fc0258ef101a23832001c00d008a1b147e586e90dfa1c040018ccf014e3e9c173907e814f029c1244003800a00340228783218a37142fb8003080642ec0b58364808b00348628d0b000a0fbc0228dc508060edc85d90c9227a05ac06484a10d8e498437f83ff06fa0414272813d020e030a082c00d24c21c0437f86fd25fe0e7cac58391253611fca668131010101160a38045001a498437e80bf07fa44f408e8104828f00341f78005218a4bfc93088410dfa1bfc4bb816b08f2333c1bc8955219618dc1da865b1735011600290c5250601a485d801d008a4c6477890cb09de18da09dc005183d04be0148129aa820a1c170412183ae287a089c9df10d62782088c00d0222044c0908a9702520d8c68395fa82530e2c0fa412183ea44645dd41138226048469d81f48243003400483ab03a6020c7e28b991531045e1e286808227003400483332026050437e8fcb152608e476041118222020c08988150019044e0fa81131a762762089c111010600347c9860922350446a6381f481f74bfc006401f8aca159c1a6801e81ef54e42604097812e03dc07d8103079e035606a8d82820743bc2968f9481f7101c1ef812e81ef03dc20383df1bb503de6f483cf21ed025e20e88f5080a025a06bc17f29f903161cd8b6e81870c4418594a880e30034038821f098102b61a98b96813f043c462409d8b8a06cc12a8cb481272ac469d8b4480f34a045544075836601ae087893a80930ed40c3804880cf07b41d14049840613c2021c3c504a9010668c82d9045209744a94033858a08845fa40318cae0bea00fc17f00cd0036020865b0cf6185c16e83aa80171a2c1778687053500160248005003e0ee4024800b046a00140bc8eb90081002e024800502f2066c1d8800b003e012439e934d0351002e0058049269a0ec4002819b02f1002e005801f09820124018800d07a500c639e83b1233e0124006809300d6117a006c0050e7a0ec478d810d009234cc0bc400b809200140ba8005003e012420a4005803e01240028f1b1a4a13040d480331a263474384834507c60f4400585e100ea01041ce8beb2212338421883da8017002c0028d1d07a20f8c68983450dee467c0198049003e3c6c69281a909820034021824300f204fc09e958b00624d4c04bcfa1222a14b48844079866a3a0a021c00b00f2001468e83e31a260d14386919f0066012400f8f1b1a4a06a4260800d25623a8465c824700d6010c0c58097032a3e82005c09d000a344c37b87090066007c024818900160444657409d8c22001468e83d11a260d1478d801f009213647da8189027a002c36583fb0a2a0e8c05d80d680f300140248033003e3c6c69281a909823c3c02780750eba3baa03ac0051a261c24019801f0bc22fac53c404f9ada3c2c1db8f0e806700146898049000a0d142af8f1b1a4a003468e83b1009e343c019404f879a0f241b587c4806701240028f1b003e349426081a90066157c68e85d1009e) (ReplayFast.packedGroup 6 0x400490271b5203f408e8d9b2792092406893b8807b000400181570079033608190f6807b000400480fd1b72000c066808b01c20b4cad9803d2ace046c37e8701085e0b9a066c13d27990036066800c83a3350400641cf8fca00320d5c2ab0019028e051800c83530a2400641a18c3200320cdcfcb00190656193800c8317138c00641898c0a00320c1c805001905fe809800c82f755a40064179aad600320bac995001905c69b0800c82d7513c006415ba28600320a4d2610019051e3c1800c827b0ccc0064139a2be003208dc6e50019044e371800c82231c7c00641078dc20032080c6df001903e6363800c81c31b1400640d38c5e0032045c6330019010631a800c80271ba40064009801a000402e90270026010404580d301c2002402893c9000a04b2070c00d00120342069c13d1fea09c480f40d1801a4c1493b8003084e014c1cf804f0e3e1b7c0028c1109320ccc0a58155023e476430f802b116604bc9a3851481170b9c020c013204e4294138902e80270034813800301160ccc006801300ba4f3495e86c5004a08ac37286fd0e020b9c02084268117429401e83f704a24f041398ff5279a3ffa030c2e704923ffa027c7c100190006775800f009e000420f8d6c8003034c04582ad0002003c6b080d100c20034007804f0c6a034c76c863325de3c4492b8ee701160a7c7748217055a000462982930e621ccc3bf924f11761f241588f0881a73b74775800d001e013c3198635000a005c977823f00fa3c42045c2e71dd5013e0068f0f1dd6314c982800f00060ccc07c804f1e1a184462386c71f260e8c19783071dce09c41378d6d1dba0a2c9e48240809f3c3c0078eeb01f2013c0458ed30b063c2a045ceeb0006453c0ac82d31ada09c4773404f8c4600347c9861712ad00ee2ed8c1e801f0034007839f007649547868003009e3c3c00e8d6d01c20e5478887151dee0ccc52a403b800a00340278f0f0bee3b9c317800f003a35b41cf94af267d0076006839f191202fc635862f000a0faa007ceeb1e02000c0278f0f1e16100c6b68ccf000200ec3618ee700b6039c0ac881f02a2056c769801d1d5e3c440e480d3059a022c17382eb05aa3bdc2f483fb001e1124165848f1e11022e00083ef07fa49545818905259a0a4c045404f8202182477592a1009d040678083bf1e1503e600680f90d8a16e407e81010c0e0b5c41f804e820303f43a3804e81fb002400640f9801a002407c822d0ca20b9a07ccf0f1ada0f3c7808c5322790386785840318d63c02061cb93001901de00b810f001a00f403b800907561a0203bc1f51a762a5a033c1111259012e08888e0807b00341998002802f00340018333002d008eac786ea802f003436380c30046005c025803d0b1215942b381aa807b00341da800907ee00f2032c39306da400c500403d82260db4500886b13fd005e061803d002e3bdc0118f4321be03d403283b5005e063c08d874f24524df4a91858c80cb00f400b8ef700463d0c86f800301ea0194871814702b23f3c9be875b23ce4da420c90d280cb003401e80171dee437c319868d09de105c86940238006053c011803d002e030c0328067009601940338077009a190c1a540778afe019c026835d03720d549b992f30a1e428a033c50f21c101962b2856706960134aa14023807a005c061802f0046019c03281f70b190196287910f076a0fdc0324067918a4cac46040238aca15fc001814f0046550c033807701c2084c1da932707ee0de203bc71500ee056c889407782b64c9a01ec0c3000600f418d81e923b2053c28790a300cf3f042c190a0807b0034061800301f200f4033833306c60e044ec8fb102fd019e006816700060ccc0a48380807b03e400b80c3005e00340f2800306664764850800d00060ccc2bf878111b60ed40ae800d03ca000c199838705c60e041a391d914aa1a0c9ee833d00ee0d8c363839b00120c4428a841f00ce1b940c186fd048200f45ee817b204103e600b80c301f200bc006857f00060ccc3c088db07020cdc939836301fa5204460810115be23ec9954101801a1b1c1b180031f3a49ac1da832f053a05c207ec00d00060ccc1b189d3118a093c0ae8ccf27260fdc50040f9801a063c00b80c30afe000c199838114aa0cdc07c856700ce03f207cc00d06660e041ae834d128e06f45b781f10d5a007c2c64017801a030c2bf800302020ccc1c0801701f2041c092835d18a20d3409c833b010104e652a81ed00b20e9c1894107801a03e400b81070202000c1998381066e49cc0aa814b018600bc1da817503da04e42c188fb02d63db20bac00d00060ccc1c0833706c60e1c16f817187ee05c4a0388d282e30034001833302ea05ac7b681711ef905d67918f3102e307dc131416b839e05aa07cc00d002e0404001833307020cdc52a927302aa052c061857f0ace03e40338139801a3d647f38f9f15be064c74f86c722d208f451440f9801a030c2b3810100060ccc52a8781031e03e40b891f081f30034080800306660e041ae818f0186159c00b833714aa49cc0aa814b0afe461c35686a1053a05c41c383a305860b8c7ac88df1f3e413c83a911701f2085c32d813882e3003400b810100060ccc1c08337029607b407ecf5915be3e7a00bc00d0202000c1998a550702030c2bf81e523b2005c0bf85670746)))) (q (q (ReplayFast.packedGroup 6 0x101408481a71ba1010e87e8043010657f443a806a811f00142fb80d30d5a142cae581dd010b023c0ae407180e21e02011c02300e3097c00d8029004233dc01b8025172204f4069819d02bd008e01b80d300a60094011850b000a49b4038808505ce03c404c91ab1452057204cc07100a600dc04282e701e2034c01185f70a0e167c3568021004a006c5c880bd014a3e449d14085805202fc00280530046141c038859f006e1e04069926d065e142c35280bb017a0094010801b025e00541c881dd010a4bcc7c081630226050c1d481b9011f043403f4085a5b23c841d480ff028501c607780e3010a00dc02980d30046142c2fb8163022600143568021004a006c5c880bd04920574119812d00e20a32042c0150151008e0028029003600840128b9101c202fc3c092bb026e55040b98199006e034c3048053017602f40118ed5030a04b44a9815d0a1e0124051859f277a02144c4866d1c7e5682042c09902d2021c4684049800a00940c280290c020dbc05c80b3013205a4af040238052006c01080251722038405f8781257604dcaa08199006e034c002926d05de05cc02980230a1e056c04782e7009215842608283010a03c2047c0bf017602f40478c6e809300143c080bf05ce0a0c04280f1009253e407b40858f02038c04881dd2a8602ac5294049809239cc04293f68093257c1a08975009225ea011c6090a2a03fc0ae810d020200540da82e701e2129c079802280630a0c018821a820302fc05d81751ff6050a07fc11302c500de01080250036038405f80bd02361bcc01b81fd012f19c45c74037817e02f401b86710a5500de0708021004a006c5c880370452150a01bc0050d5a03fc010802500362e4402980370466142c9dc815c806f02fc05d80e10236044419783a3000a1c0437e80ff02021bfc05e802900360a948e7926d12a600dc2f98096820302ec1cd40ff80a60384010802500362e4407f811b02221c0437e80bb065e0e4408080ef01c602a40404101817600941c880e10236044438086fd01c202fc05d80bd004a008400d867101022e3c295808f03b24b6207fc6ad02361c0437f86f3037a06fc07180910632141c1358097065d014e05f85a500a503ae6da80b101cb06ac042c3b51099014e1068053023a00a405f80df01d603b407283fd0bee034c002926d010a02f408080ff046a0894111817f1c92047e0ee8107833e49bc0dd40ff805202fc07580ed01ca0ff42fb80d3000a49b407f4101817e00a41fe805301a6001408e810701d603b407285f724da194c080411d805202fc07580ed01ca0ff42fb80d3000a49b400a8100820f014c05f802907fa037c07580ed01ca17dc069800524da02a4080c24901ff361407f8109077636da07fc00100ee13bc08e40858dfa1c0408980a900e709245104053805202fc002918107fa037c07681f901ca02ec01280210036013c5c7852b0dfa1c04ab382a503fa0b6c3c0851d24da0cbc1c8923f012d00f61e290a08013044463992550b39000600180010012055c0aa803d02221aec061859f009e55e433a861324aa034c07f8076807b0004001800902ae1d2401e804f020e04040d9811f00a601cc04285d704a60c9409283172a62081a092c25500c1047e03980010006055c01e804f010a17dc0928005023d049608e82af2129047e08080830012000c01e804f010a034c0d9813d030e01e2080c00500ee0024001800102ae00f4027813d09d60ed46f3811f21ea01cc04285f721420abc080411f8076406c13690a1209a4af49e680d324d900c61da858909e6159426684cf0061021600180010012055c3a4870b027a1bf40278107023e0e640928085020206cc6f38da9000a0ed4515825713b1049600181570dfa013c1cc89b30239021600480030002055c37e804f024a0e64083813d0e161d24002811f010a01da092c64f0c75047e92c826914064f0c1a880cb02d902160c681870202379c6d48d9b076a08ec0428651134503fe08887490d7605e42cf855b06860a0425086751d6646041fe804f0bde17dc0bb823d01fe28a408e8101113e357c0c38d911b06064c49240d1800a01da039c003027a001400480030002055c068803d00e6073c7fe81070e92052c0aa81eb023e04940c793ab025605b42f28c53046a42847e090a30b060c240d9418f831e000c0ab8749066e0d740a181ad03c607b456f8f9d0806360a0f6cd7308063d5a0f1c1e31e9507ae1d281ea83c70cdc0c7835d15be050c0d68f9480e7034400180010012055c03981dd8702077487a90d3109a0ed472541dd8702069c86f84031b9d069e426818729d10406201934480e70004001800902ae1d2401e8ffd020e034431d85ef047a17dc080867514524ee408e81a7090611ec1fd803700e5069e03b8187031a2a2c9408a1c8207040c0fa411d9bae10948244103830e06345904101800600040ab8749047a00f4092835d18a2050c0d6800d07f201ea068c003001200040ab803d1ffa041c3a480d11b020f949368ded05ca0c0410f867481a300f400080090006055c3a4804f020e176c2e881eb039e034419f8561089606d4a0440d180a6301201ec0090002000c08981010296001438086ff1fe20eac00181570e9237ac888840321f20e7c6c094cd074a08f40d382e72149002600280010006055c0048db9007a) (q (ReplayFast.packedGroup 6 0x461c006958a8027000c0a486f3006a031c09f80130bee1b0c01281948027031c00180350bee09a2001c0030026107c01a401380264c1401a80fb0046022c2da8018804b077c0f481628047004c06480c70ce64c1400190870306007632d86eb021e01f2001c013260a032405d81490dfa03ec2da9081000600746679283006214bc461401d80d2008a009c013006a107c009818300de009401a860902921c0437e801d1a3242045108ed9005200ec5cc8092807701bc01a860900760214a15911b00fe280201dc0350c1203ec19c402996ba05046098cf6803b004c0c1802500e5004e01281490dfe1bf407d801d007600a40018013008601ca009c0290006052437e80fb00ba1254264943101c6004c461824d00a2059202ec0fb0052000c0a486ff0dfa010e0cd80528077007401281490e021bfc37986fd006a03ec07c8005199e214c0018c4f0062346446180a9057a029c29780470592174c05e8291056a009c0c5834f037e215472280428063052437e80350dfe03ec429800500620924023801b048d00c607d81490dfa00d437f88530006075c07d81490dfa00d437f88530006333c627819f0062066c84083af02124022018c0fb02921bf401a86ff10a6000c6678c4f033e0174304866b006209dc08c401d806a007401a8005004a00ec5104025806a052407d800518a601c4433800300c600a4012803b033637b493683e505ce052438086ff010e324c4e28c66810f03ec00287cb2aee0592031cc5300c501c603880350c122e62042c5810836000a038c18300de02145a28071156201f4a25408580de043c500807100ff07344f040719622414c9004053a27e014a037c08b028d01a60a3819b005204ec06d406381ce1d746678fa280a712541f780f6807f04442d04037878a071a018d0cd021242fa016c3c5167d00a601481090776370a014d0bd080a371a012c0231b8e101489e90bc804704241dd913d1b8500861c0878114aa4b4c15b81f31e2e04d200dc029007e49540128e230036167c0a780fa803700a401f9255003600840129541044a388c356803707fa032c064838704d20fbc629800f00d2008c0169543029e0f14001402d834606cc94e8167035e0dba012c037005200fc1fe80cb24aa03241c380f907de042c007801b00d216f401281370a1600b40188421025a083c0ae4031819204443ed859d0ab60312016c029007e16f401b83ef021603e409b832f07fa0324065925504d2314c007801b00d200941c8803100a600b41468233046a176c2ec806300d6041c06181690dd60134922812080d7033406a84032141018e1f795e914b900b6014802500423d3c7da81a10ca600b400a84750285014e0188037007e00a41fe80cb04d2314c1f7800f003601a401280210222044c0298fb5034200b410e8a290571014e08980030dfe1bf42de801b051a08cc2ed8479014201aa018c037005200fc1fe80cb01920e1c1348c53001e006c03480eb006100fe01b800f003601a42de80250042038406981cf29161bf438082e7054a1784a208b8f044a00fc1a880ea807f1c041c08e4712f900de0e8801b0052003c03480d307fa314c09e801980324202018cffd0271006600183bb1b65003e009800f0036018c09e8029004233dc3618b5c801f004c03180e90062009405d8053001e00a400d80212a82006430480dd03f202fc05e83fd02ee0c2c00e80d3065e1e040948249006e02e471b901b1f5e051404e80ac806302f405d80530026037407481f9001e001401880250052006c01095410032018c05f83fd0616034c197801d0f0204a42108249006e0e6c05c8e37010e010a018c0250176014c00980e90052006c0109541003204b43c08420803305e438695af16dd003e03880bb017a0dfc0318005002603740748053019e0844014802500fe055c0a8803101a60fac3619395010a0234047800f1f9e3d0c744803f0f0a03d4571806f0031023e0848f451df23a2c7e8845715c5023686990d51dea41147428f411f9a436402d82cd032e07242c381e6810b21340d380851c960ed487a8fdb1e9a412c20481e0810b030c6ff8e31011901fe0a480718026018c089800501ce02ec05e837f2102039483d406b803600840128ce102221bf42f28c4f046a041a031c0bf00520ff4009801b004a02fc05e8029004203840318096809307d408a890e80870f1449140378052006c0109541017602f40128b6f1c923e44ac54031817e00a41fe4013817e00a400983fc8047392c42683b51b09004e03580230086194c038822505f21ab401b953301c21bf4009870b0e12034c02980bb000a01246d0809101e2070c25384bf021a052c0184049800a194c37e870b0e121824012801b0092143c0ae812d012256da024c013017e02ec28a8c19150e0122038c0230086194c01b80d30492008c0218653017a01ac14680370042009400d8b910bee08ca035c023008601c438586f50042009400d8b9101c2014c05d80292a82553409b807f097e01aa03fc0bb11fa01ae3b0839a808701c4011803701a600a4010801b008604a432a404380461c2437e86f5006e034c07080bd008603bc07184c11832141c18e830f0ca9010e0148005006e034c00d83e900e2008c38486f50042009402988fd011e08bc17481dd05de01fc0cf81bb010a0434937850f0086) (ReplayFast.packedGroup 6 0x12e001804b00b2007c029861716890166311800280af1bf4027404b80060eac1b68035003e03f41c9401f80060fdc1d54003820a000c02586c100ae20c400f82f100b206a4add805b06c60db400281f50d5616a41af868f099e035c07e82b280b71b049c98d3b224a2d2a02cc04b003e34ec5e4810f168d007e00f804b0d82072a00fc01f0096000c01a804d06da27fc375865b011206c44fb401f8366015c02586c1000600d4add8bdd0d521c6438b801f0099015e02586c1000600d402b80810dd60134892405785ce012c001803501020e04a7d895f2121012e01a804b006700cc33d4025804a06ca025c0350006012c10e80571792197c547404b806a02040258bc914e1012e01a838105ce2f248cb90908007000c01a8057009634ec485405797922ab2025c005010650840d94003aaea012c02b81152502013c37e8003006a531c0878a6c80af55d402580591a76013c37e80350006015a02cc04b009e1bf404f80031219012e002803503ea34ec0254057821e239a001c04f0de603e401a817b0bc203f435483a5076a09f4001902480a703f41d540518c4627fa022c00703e2280491089f08087501c5214041820a06ca01ec5650ace0dea019c65b1566196c08786ea806301547ec400382a2000a015c159000500660898002800f001400180190056001c045815901a617a41f285f10bee00c401e804100860b9c8a7927718a648d41688293058651cc0198dcd1b5e357413f830d029e35c2019c05b077643ec869906d21de085c322848f04fe017c01940439b6e0eec84a4041a0920eec6d3403d8062001c04580d300320f9484b8003000e022c0ac801901a60f942f88031220200ac2fb904b059a43d46ec80d900ae122c2f482e7229e49dc629923520de0a4c86a821728e643c4322827f00670ddc8a640318006001c0458159003217dc2f88031006610146dd8dab1bde0b9c8a782d1052636c4a3982171bc624d43d188ba8067000c0188007011600640ac802b0bee17c400090a11bce4134889914f24ee314c91a805f244a437ca39814f220a0cb40f64031800e022c0158109000213bc03b40198006001c045815900321a9435382751381006600180070086006401985590056044c2ce856502b200f4069808b006100f63298ed502d500ce0218019000a00ac00380d30f9600bc04580d300660ed401e40338366068ca2380748033000c00280070116034c0f8813d006600bc02280410366045400c8078808b01d4020c3c5008100ce0018007011600ac0ac80d3022615642ce817d0aca00c6019824905ce00c40304043800600ac00381130086030c17a40438006010c0038113053200ac061808b01a60f1414140438006001c0898299000600ac00380050116034c08981f101860bd403b828300830ed42c7403182de4002015c007094e409a003c0e1023604440208035000e296c4b286710062000c070811b022200d4020802b008a010c003896514b61f2c38086fd1a3205643798671016a181c09a85c101be03b4160823527920b3c213802f00a206cc7b2807480a30ed4058404381c2046c088800712ca296c01a80410ce2010c018c0e10061010e0018043000e00d41c080e1023604443e58159008200ac6da40458006055407082c70235010e070811b0222001c4b28a5b006a0104070867100a200c6a4585b91d69001e001804101c2046c38086fd1a3205540a78159006a1bfca9e804318a6004c8a782d1000e0b5c35585bf0b8216e41708045034a04c411a824d00aa00c4028d4e9021e0132018c2e100621bac1c58fa513fd00c6070811b02221c0437f86fd24de0fdc018813303760772022c1c1012a1b62021c0e102361bfc38080410dfa346401a8043012a026c022802b054a0604024c17107ee3012022c00302aa0104070811b0e021bf468c814f0086069404a86d90136080437f953d02b200d4088860728e6128c1e0805915120014070811b0de61c0437e8d190db2150c1aa832917ea08d4a39804502e20fdc1f3404581c2046c37f838d02220fcc1f6810700d5010e070811b0dfe1c0402086fd1a3200d415e95670a8616e42df83f70006038408d87010dfa010416080a9049a015401a82bd1a321bfc0a781552a7a08d40ac8111026627bc1fd898d050a047a020c3f701c2046c0888041092a50c2020c00305ce05640208043214a0edc6dc4043877610046de40419b76428420390a8807712c44fb4035827a000a017c02f021e019a019c003027a048a018c2a117521322015c7010dfa559c01982d32272254a014c00503e9009625889d68047278408a88e880374cac0244019830e51ea007c52f105e471c65c8047001e00aa009d30523b100362978047001e0932001c1490dfa1c040018013001a559c00c8191033600cc629933703b10066001800d02921bfc37e803501f6001400c85f70c76099c029801a80330524379800d000603e4037827d065e03ec0098267140608540c182830ace09a406583a305ce420a006c141006a000c2fb820924b21b0c00981490e021bcc37e800d032a032c1698c6b003200cc020805c8033000c01a86c300324b540b04019800600d436185f70412052437e86f30e02004c11c800d032a00640658c6b0bca18ec5a18314803303ec4b28162801b496416f80b7063e47341c2832f008a))) (q (ReplayFast.packedGroup 5 0x36003800301a618248a98d3b005a1a02002c0051a76001c00180d322a60032000c0070006034c8a98001000a34ec006c00d076a2aaa002c0070006034c8a98029076a2cfa000c0070006034c0059153000a00041e58867081a19bc84690ab038e1c542c44005800e000c0699153005a00dc1c540018006034c06890a100020b9c977801318a64c1408a86512226437c0088715221e0e8c1a6800511d1005e846886721bd001e00380351a76000c3048032800b001400d400f801e481a008c00f043100360028a98800f00348a98b45000e002c01a8a6d0d82005c001860901160074008803e803b045c59e4017806a29b4360800503ea2c8401a8a6d05e2000c045887502060f940eb890d002e2cf426083b521e9006601a80c0802f056c008c565046e2d1a007c01900050036087800b8dd64674001c00d006a000c005801122a2043c049400d8006002c00e4003803e000c0058249002208d401a800d002602bca9082e0801b002c00183f7000a307c1d59099215200342018dbc8017007c0828003001600841738023001e0d8c00b400f80ae0e2c002803503ea003c5354023802220cc0014021803e0d6c024400b8022000c11a8d3d001600d4010838b14dd0086a03800ba2a600140108363003e00440018235006a2a64005896b03aa0a5c181802304f201b2005c011006a007c001823506b62adc0058302804300141b1801f020a00440018235006a0db4a7d81f50042071c4c588610ca209147b2890f02a6087401385bb28862c8c25d803d076a1ff2010c03500064f0430b8661036d007e0088003046a00d400f926f1a7a0e2c527401f800a041400180351c96213400f82e7009e1bf4007401f806a0414008810f29d2392c0108003043a294c258801f29ee2582010c0050022000c11a803502d10046020801101fa074a00bc5b9039e1bf438094b1029a4bac1a84011806a0044028801706da188c4ef40118d0215fc0088035007634ec0124011800608d401a80110702013400b802121d2161c7ea8007008a451c0214021806a00440268681002f0e2c028401183a60014001824906b6194c76c93c924ba15fc01a80110062015428e824d00f655043c0801314aa079490a802101520b8c2378a0f1ab6161c00b401180060924008840b1acd0046002800304921bc49e4925d006a00bc9dc83f70096129c213802b008e093418e812f0cd6004476b80130389012e01a8bdd0cf20e4c03295808093194468c81fe801f52c44178cb9049200d407c804f01fa1bcc00783b501620b640b893c0803f001412286510091000e001804b0715000e00f804b000600d430b805b14dd) (q (ReplayFast.packedGroup 2 0xc069821d024e030a004c0070006034c8a98001000a00d4537802900160064591818d29f63b2c4c58189121d001669d8005006a001c00180d322a6076c5464005800e000400180d30ab200142158008800b00042ac8007007200540074001806a001c00180d322a600044b08381000a003455583c5002d) (ReplayFast.packedGroup 1 0x1c07e8035000e000c069800b22a600140148a6f05e200240008875121d000600080070c9e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40684 : (runProg 6 (evenMask 217) (s40684,get4 s40684 0) p40684).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z463 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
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
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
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
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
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
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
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
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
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
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3958 := (m.poolC true [52] [2, 4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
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
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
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
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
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
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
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
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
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
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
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
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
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
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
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
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h20 h24 h28 h30 h46 h54 h56 h58 h63 h64 h76 h84 h90 h96 h99 h107 h108 h117 h120 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3882 u208 208)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u142 := (R Z3456 u213 213)
  have u148 := (R Z3509 u208 208)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s40684 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4227,(R (R Z7518 u24 24) u108 108),(R u1 Z4 1)⟩,⟨(R u76 Z785 76),(R (R Z5347 u90 90) u96 96),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1829,Z5996,Z1829,Z1829⟩,⟨Z2657,(R Z6890 u24 24),Z2657,Z2657⟩⟩,⟨⟨Z263,Z4623,(R (R (R Z7693 u24 24) u28 28) u108 108),Z263⟩,⟨Z1049,(R Z5450 u117 117),Z1049,Z1049⟩,⟨Z1975,(R Z6280 u108 108),Z1975,Z1975⟩,⟨(R (R (R u56 (R (R Z2904 u24 24) u54 54) 56) u64 64) u184 184),(R (R Z6997 u28 28) u108 108),(R (R (R u56 (R (R Z2904 u24 24) u54 54) 56) u64 64) u184 184),(R (R (R u56 (R (R Z2904 u24 24) u54 54) 56) u64 64) u184 184)⟩⟩,⟨⟨(R u65 Z422 65),Z4977,(R Z7814 u108 108),(R u65 Z422 65)⟩,⟨(R Z1282 u90 90),Z5570,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R Z2186 u108 108),(R Z6534 u28 28),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u126 Z3203 126),Z7147,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z637,(R Z5235 u96 96),Z637,Z637⟩,⟨(R (R Z1601 u96 96) u127 127),(R Z5698 u117 117),(R (R Z1601 u96 96) u127 127),(R (R Z1601 u96 96) u127 127)⟩,⟨Z2459,Z6773,Z2459,Z2459⟩,⟨Z3519,(R Z7332 u24 24),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4315,Z7560,(R u65 Z29 65)⟩,⟨(R u65 Z840 65),(R (R Z5369 u90 90) u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1857,Z6056,Z1857,Z1857⟩,⟨(R u56 Z2678 56),Z6912,(R u56 Z2678 56),(R u56 Z2678 56)⟩⟩,⟨⟨Z296,Z4685,(R (R Z7723 u24 24) u108 108),Z296⟩,⟨Z1104,Z5482,Z1104,Z1104⟩,⟨(R u99 (R u71 Z2021 71) 99),Z6348,(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,⟨(R u121 Z2957 121),Z7029,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u76 Z470 76),Z5002,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1381,(R Z5602 u96 96),Z1381,Z1381⟩,⟨(R (R Z2265 u12 12) u43 43),Z6596,(R (R Z2265 u12 12) u43 43),(R (R Z2265 u12 12) u43 43)⟩,⟨(R (R (R Z3315 u96 96) u120 120) u127 127),Z7185,(R (R (R Z3315 u96 96) u120 120) u127 127),(R (R (R Z3315 u96 96) u120 120) u127 127)⟩⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),Z5258,(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨(R u65 Z1692 65),(R Z5739 u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2503 u108 108),(R Z6807 u24 24),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3666,Z7390,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4392,(R Z7595 u28 28),(R u1 Z45 1)⟩,⟨Z882,(R Z5401 u90 90),Z882,Z882⟩,⟨Z1899,Z6138,Z1899,Z1899⟩,⟨(R (R Z2718 u84 84) u120 120),Z6933,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4937 u90 90),(R Z7754 u28 28),(R u71 Z324 71)⟩,⟨Z1128,(R Z5511 u96 96),Z1128,Z1128⟩,⟨(R Z2077 u120 120),(R Z6406 u24 24),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u63 (R u57 Z3031 57) 63),Z7063,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u107 (R u76 Z529 76) 107),Z5042,(R u107 (R u76 Z529 76) 107),(R u107 (R u76 Z529 76) 107)⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R Z5634 u96 96) u117 117),(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨Z2336,(R Z6700 u108 108),Z2336,Z2336⟩,⟨Z3376,Z7257,Z3376,Z3376⟩⟩,⟨⟨Z703,Z5293,Z703,Z703⟩,⟨Z1735,Z5781,Z1735,Z1735⟩,⟨(R u121 Z2548 121),(R Z6839 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3754,(R Z7439 u24 24),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4452 u96 96),(R Z7641 u24 24),(R Z163 u12 12)⟩,⟨Z961,Z5429,Z961,Z961⟩,⟨Z1951,Z6200,Z1951,Z1951⟩,⟨(R u63 (R u56 Z2830 56) 63),(R Z6967 u108 108),(R u63 (R u56 Z2830 56) 63),(R u63 (R u56 Z2830 56) 63)⟩⟩,⟨⟨(R u71 Z363 71),Z4956,Z7788,(R u71 Z363 71)⟩,⟨(R u71 Z1174 71),Z5535,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6488,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨Z3106,(R Z7096 u24 24),Z3106,Z3106⟩⟩,⟨⟨(R (R u76 Z596 76) u108 108),(R Z5209 u96 96),(R (R u76 Z596 76) u108 108),(R (R u76 Z596 76) u108 108)⟩,⟨(R (R Z1547 u90 90) u96 96),Z5666,(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩,⟨(R u126 Z2394 126),(R Z6727 u108 108),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3428,Z7293,Z3428,Z3428⟩⟩,⟨⟨(R u71 Z740 71),(R Z5322 u90 90),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1757,(R Z5848 u117 117),Z1757,Z1757⟩,⟨Z2608,Z6869,Z2608,Z2608⟩,⟨Z4091,Z7474,Z4091,Z4091⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4248,(R Z7523 u28 28),(R u1 Z9 1)⟩,⟨(R u76 Z797 76),(R Z5353 u90 90),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1833,Z6020,Z1833,Z1833⟩,⟨Z2666,Z6895,Z2666,Z2666⟩⟩,⟨⟨Z269,(R Z4635 u117 117),(R Z7699 u24 24),Z269⟩,⟨Z1060,Z5457,Z1060,Z1060⟩,⟨(R u7 Z1986 7),Z6296,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z2945 57),Z7004,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4983 u96 96),Z7835,(R u65 Z431 65)⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z5579,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u107 Z2228 107),(R Z6550 u28 28),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u126 Z3207 126),Z7158,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z649,(R Z5241 u96 96),Z649,Z649⟩,⟨(R Z1605 u127 127),(R Z5713 u117 117),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R (R (R Z2475 u46 46) u64 64) u176 176),Z6780,(R (R (R Z2475 u46 46) u64 64) u176 176),(R (R (R Z2475 u46 46) u64 64) u176 176)⟩,⟨Z3609,(R Z7353 u28 28),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4324,(R Z7568 u28 28),(R u65 Z33 65)⟩,⟨(R u65 Z849 65),(R Z5376 u90 90),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1871,Z6084,Z1871,Z1871⟩,⟨(R u56 (R u20 Z2684 20) 56),Z6919,(R u56 (R u20 Z2684 20) 56),(R u56 (R u20 Z2684 20) 56)⟩⟩,⟨⟨(R u7 Z303 7),(R Z4696 u117 117),(R (R Z7728 u24 24) u108 108),(R u7 Z303 7)⟩,⟨Z1110,Z5488,Z1110,Z1110⟩,⟨Z2035,(R Z6360 u24 24),Z2035,Z2035⟩,⟨(R u121 Z2961 121),Z7036,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u76 Z481 76),Z5013,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1389,(R Z5610 u96 96),Z1389,Z1389⟩,⟨Z2295,Z6622,Z2295,Z2295⟩,⟨Z3322,(R Z7204 u24 24),Z3322,Z3322⟩⟩,⟨⟨Z683,(R Z5264 u117 117),Z683,Z683⟩,⟨(R u99 (R u65 Z1700 65) 99),Z5761,(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,⟨Z2507,Z6813,Z2507,Z2507⟩,⟨Z3691,(R Z7400 u24 24),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4407 u117 117),Z7607,(R u65 Z65 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R Z5408 u90 90) u117 117),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R Z1920 u117 117),Z6160,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),Z6938,(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4941 u90 90),(R Z7761 u28 28),(R u71 Z331 71)⟩,⟨(R u7 Z1145 7),(R Z5516 u96 96),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2081 u120 120),Z6416,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u121 Z3048 121),Z7069,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u76 Z574 76),Z5049,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1479,(R Z5641 u96 96),Z1479,Z1479⟩,⟨Z2345,Z6712,Z2345,Z2345⟩,⟨Z3385,Z7266,Z3385,Z3385⟩⟩,⟨⟨(R u7 Z710 7),(R Z5299 u117 117),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1740,(R Z5819 u117 117),Z1740,Z1740⟩,⟨(R (R (R Z2581 u54 54) u58 58) u178 178),(R Z6845 u28 28),(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R (R Z2581 u54 54) u58 58) u178 178)⟩,⟨Z3854,(R Z7444 u28 28),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),Z4472,(R (R Z7648 u28 28) u108 108),(R (R Z190 u67 67) u84 84)⟩,⟨(R (R Z968 u67 67) u84 84),(R Z5435 u96 96),(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨Z1960,Z6226,Z1960,Z1960⟩,⟨(R u63 Z2842 63),Z6976,(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨(R u71 Z367 71),Z4961,(R Z7792 u108 108),(R u71 Z367 71)⟩,⟨(R (R Z1231 u84 84) u120 120),Z5544,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u121 Z2128 121),(R Z6500 u24 24),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R Z3120 u108 108),Z7113,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨Z603,Z5216,Z603,Z603⟩,⟨(R u63 Z1557 63),Z5680,(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R u63 Z2411 63),(R Z6737 u24 24),(R u63 Z2411 63),(R u63 Z2411 63)⟩,⟨Z3445,Z7298,Z3445,Z3445⟩⟩,⟨⟨(R u71 Z748 71),(R Z5328 u90 90),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1761,(R Z5864 u117 117),Z1761,Z1761⟩,⟨Z2613,Z6875,Z2613,Z2613⟩,⟨Z4104,Z7481,Z4104,Z4104⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4268 u90 90),Z7534,(R u1 Z16 1)⟩,⟨Z811,(R Z5358 u90 90),Z811,Z811⟩,⟨Z1837,Z6030,Z1837,Z1837⟩,⟨(R u20 Z2670 20),Z6899,(R u20 Z2670 20),(R u20 Z2670 20)⟩⟩,⟨⟨Z288,Z4644,(R Z7703 u24 24),Z288⟩,⟨(R Z1075 u117 117),Z5462,(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R u7 Z1997 7),(R Z6312 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2949 121),(R Z7012 u108 108),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z450,(R (R Z4987 u96 96) u117 117),(R Z7844 u108 108),Z450⟩,⟨(R (R Z1364 u28 28) u155 155),(R Z5591 u96 96),(R (R Z1364 u28 28) u155 155),(R (R Z1364 u28 28) u155 155)⟩,⟨(R u107 Z2234 107),(R Z6562 u28 28),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u63 Z3228 63),Z7166,(R u63 Z3228 63),(R u63 Z3228 63)⟩⟩,⟨⟨Z653,Z5247,Z653,Z653⟩,⟨(R (R (R (R Z1631 u24 24) u28 28) u64 64) u160 160),Z5727,(R (R (R (R Z1631 u24 24) u28 28) u64 64) u160 160),(R (R (R (R Z1631 u24 24) u28 28) u64 64) u160 160)⟩,⟨Z2482,Z6788,Z2482,Z2482⟩,⟨Z3632,(R Z7366 u108 108),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4344,(R (R Z7584 u24 24) u108 108),(R u1 Z37 1)⟩,⟨(R u65 Z856 65),(R Z5390 u90 90),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1879,Z6108,Z1879,Z1879⟩,⟨Z2695,Z6924,Z2695,Z2695⟩⟩,⟨⟨(R u7 Z310 7),(R Z4716 u117 117),(R Z7735 u28 28),(R u7 Z310 7)⟩,⟨Z1116,Z5494,Z1116,Z1116⟩,⟨(R u56 Z2044 56),Z6370,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7049 u108 108),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R Z514 u12 12),Z5019,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1393,(R Z5615 u96 96),Z1393,Z1393⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),Z6664,(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,⟨Z3351,Z7222,Z3351,Z3351⟩⟩,⟨⟨Z692,Z5271,Z692,Z692⟩,⟨Z1712,Z5766,Z1712,Z1712⟩,⟨(R u57 Z2518 57),(R Z6825 u108 108),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3726,(R Z7407 u108 108),Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4427 u96 96),Z7625,(R u65 Z69 65)⟩,⟨Z917,Z5419,Z917,Z917⟩,⟨Z1925,Z6172,Z1925,Z1925⟩,⟨(R u126 Z2816 126),Z6950,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4946 u90 90),(R Z7768 u28 28),(R u7 Z335 7)⟩,⟨(R u71 Z1158 71),Z5522,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u57 Z2091 57),Z6442,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3071,Z7074,Z3071,Z3071⟩⟩,⟨⟨(R u76 Z580 76),(R Z5196 u90 90),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1495,Z5653,Z1495,Z1495⟩,⟨(R u126 Z2380 126),Z6716,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3413,Z7270,Z3413,Z3413⟩⟩,⟨⟨(R u7 Z719 7),(R Z5313 u90 90),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1746,(R Z5828 u117 117),Z1746,Z1746⟩,⟨Z2589,(R Z6852 u108 108),Z2589,Z2589⟩,⟨Z4055,(R Z7457 u108 108),Z4055,Z4055⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4524,(R Z7674 u108 108),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u20 Z980 20),(R (R Z5439 u96 96) u117 117),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z1965,Z6240,Z1965,Z1965⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),Z6981,(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩⟩,⟨⟨Z386,Z4967,(R Z7804 u108 108),Z386⟩,⟨(R u57 Z1239 57),Z5549,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),(R Z6516 u24 24),(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z7132 u28 28),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z620,(R Z5222 u96 96),Z620,Z620⟩,⟨(R u63 Z1563 63),Z5685,(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨Z2429,Z6756,Z2429,Z2429⟩,⟨Z3471,Z7304,Z3471,Z3471⟩⟩,⟨⟨Z758,(R Z5335 u90 90),Z758,Z758⟩,⟨(R u107 (R u99 Z1793 99) 107),Z5972,(R u107 (R u99 Z1793 99) 107),(R u107 (R u99 Z1793 99) 107)⟩,⟨(R u99 Z2645 99),Z6881,(R u99 Z2645 99),(R u99 Z2645 99)⟩,⟨Z4116,(R Z7490 u24 24),Z4116,Z4116⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4305 u90 90),(R Z7553 u108 108),(R u65 Z21 65)⟩,⟨(R u1 Z825 1),(R Z5365 u90 90),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u99 Z1848 99),Z6042,(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨Z2674,Z6904,Z2674,Z2674⟩⟩,⟨⟨Z292,Z4665,(R Z7710 u24 24),Z292⟩,⟨(R (R (R (R Z1100 u24 24) u30 30) u54 54) u150 150),Z5468,(R (R (R (R Z1100 u24 24) u30 30) u54 54) u150 150),(R (R (R (R Z1100 u24 24) u30 30) u54 54) u150 150)⟩,⟨(R u71 Z2013 71),Z6328,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z2953 121),Z7024,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R Z462 u12 12),Z4995,Z7848,(R Z462 u12 12)⟩,⟨Z1372,(R Z5596 u96 96),Z1372,Z1372⟩,⟨Z2254,Z6584,Z2254,Z2254⟩,⟨(R (R (R u63 (R Z3233 u61 61) 63) u64 64) u191 191),Z7172,(R (R (R u63 (R Z3233 u61 61) 63) u64 64) u191 191),(R (R (R u63 (R Z3233 u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨(R (R Z673 u30 30) u142 142),Z5252,(R (R Z673 u30 30) u142 142),(R (R Z673 u30 30) u142 142)⟩,⟨(R u1 Z1668 1),Z5733,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2495,(R Z6796 u28 28),Z2495,Z2495⟩,⟨Z3641,Z7383,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4364,(R Z7591 u28 28),(R u1 Z41 1)⟩,⟨Z873,(R Z5395 u90 90),Z873,Z873⟩,⟨Z1894,Z6122,Z1894,Z1894⟩,⟨(R (R Z2714 u84 84) u120 120),Z6929,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩⟩,⟨⟨(R u71 Z318 71),Z4930,(R Z7742 u28 28),(R u71 Z318 71)⟩,⟨Z1124,Z5501,Z1124,Z1124⟩,⟨Z2058,Z6392,Z2058,Z2058⟩,⟨(R u63 (R u57 Z3019 57) 63),Z7056,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R Z519 u43 43),Z5034,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1459,(R (R Z5628 u96 96) u117 117),Z1459,Z1459⟩,⟨(R (R Z2321 u61 61) u173 173),Z6682,(R (R Z2321 u61 61) u173 173),(R (R Z2321 u61 61) u173 173)⟩,⟨Z3359,(R (R Z7244 u24 24) u108 108),Z3359,Z3359⟩⟩,⟨⟨Z699,Z5285,Z699,Z699⟩,⟨Z1724,Z5772,Z1724,Z1724⟩,⟨(R u121 Z2535 121),(R Z6834 u24 24),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3732,Z7414,Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4440 u96 96),(R Z7634 u24 24),(R u7 (R u1 Z99 1) 7)⟩,⟨Z943,Z5424,Z943,Z943⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),Z6184,(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,⟨(R u56 Z2826 56),(R Z6960 u24 24),(R u56 Z2826 56),(R u56 Z2826 56)⟩⟩,⟨⟨(R u7 Z341 7),Z4952,Z7775,(R u7 Z341 7)⟩,⟨(R u71 Z1167 71),Z5527,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6460,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),Z7080,(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u76 Z589 76),(R Z5201 u90 90),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨Z1499,(R Z5659 u117 117),Z1499,Z1499⟩,⟨(R u126 Z2388 126),Z6722,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3422,Z7284,Z3422,Z3422⟩⟩,⟨⟨(R u7 Z725 7),(R Z5317 u90 90),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1753,(R Z5839 u117 117),Z1753,Z1753⟩,⟨Z2599,(R Z6859 u108 108),Z2599,Z2599⟩,⟨(R Z4071 u96 96),Z7463,(R Z4071 u96 96),(R Z4071 u96 96)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4539 u117 117),(R Z7683 u108 108),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1023,Z5446,Z1023,Z1023⟩,⟨Z1971,(R Z6256 u28 28),Z1971,Z1971⟩,⟨(R (R (R u56 (R Z2899 u54 54) 56) u64 64) u184 184),(R Z6992 u28 28),(R (R (R u56 (R Z2899 u54 54) 56) u64 64) u184 184),(R (R (R u56 (R Z2899 u54 54) 56) u64 64) u184 184)⟩⟩,⟨⟨(R u1 Z398 1),Z4972,Z7810,(R u1 Z398 1)⟩,⟨(R u121 Z1276 121),Z5564,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2171,(R Z6526 u24 24),Z2171,Z2171⟩,⟨(R u126 Z3199 126),(R Z7141 u108 108),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z628,Z5228,Z628,Z628⟩,⟨Z1574,Z5691,Z1574,Z1574⟩,⟨(R u107 Z2438 107),Z6766,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3501,(R Z7322 u28 28),Z3501,Z3501⟩⟩,⟨⟨Z778,(R (R Z5342 u90 90) u96 96),Z778,Z778⟩,⟨(R u107 (R u99 Z1805 99) 107),(R Z5986 u24 24),(R u107 (R u99 Z1805 99) 107),(R u107 (R u99 Z1805 99) 107)⟩,⟨(R u99 Z2651 99),Z6886,(R u99 Z2651 99),(R u99 Z2651 99)⟩,⟨(R Z4203 u96 96),(R (R Z7512 u24 24) u28 28),(R Z4203 u96 96),(R Z4203 u96 96)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4231,(R Z7520 u24 24),(R u1 Z5 1)⟩,⟨Z788,(R (R (R Z5348 u90 90) u96 96) u117 117),Z788,Z788⟩,⟨Z1830,Z5998,Z1830,Z1830⟩,⟨(R u99 Z2658 99),(R Z6891 u28 28),(R u99 Z2658 99),(R u99 Z2658 99)⟩⟩,⟨⟨Z264,Z4624,(R (R Z7694 u24 24) u28 28),Z264⟩,⟨Z1050,Z5452,Z1050,Z1050⟩,⟨Z1976,Z6284,Z1976,Z1976⟩,⟨(R u57 Z2939 57),(R Z6999 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4979 u96 96),Z7815,(R u65 Z424 65)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R Z5573 u117 117),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2187,(R Z6536 u28 28),Z2187,Z2187⟩,⟨(R u126 Z3204 126),(R Z7148 u108 108),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z644,(R Z5236 u96 96),Z644,Z644⟩,⟨(R (R Z1602 u96 96) u127 127),Z5700,(R (R Z1602 u96 96) u127 127),(R (R Z1602 u96 96) u127 127)⟩,⟨Z2461,Z6774,Z2461,Z2461⟩,⟨Z3521,(R Z7339 u108 108),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4316,(R Z7561 u108 108),(R u65 Z30 65)⟩,⟨(R u65 Z843 65),(R Z5371 u90 90),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1860,(R Z6060 u24 24),Z1860,Z1860⟩,⟨(R u56 (R u20 Z2679 20) 56),(R Z6913 u108 108),(R u56 (R u20 Z2679 20) 56),(R u56 (R u20 Z2679 20) 56)⟩⟩,⟨⟨Z297,Z4687,(R Z7724 u24 24),Z297⟩,⟨Z1105,Z5483,Z1105,Z1105⟩,⟨(R u99 (R u71 Z2022 71) 99),Z6352,(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,⟨(R u121 Z2958 121),Z7030,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z473,Z5005,Z473,Z473⟩,⟨Z1384,(R Z5603 u96 96),Z1384,Z1384⟩,⟨(R (R Z2266 u12 12) u43 43),Z6600,(R (R Z2266 u12 12) u43 43),(R (R Z2266 u12 12) u43 43)⟩,⟨Z3317,Z7197,Z3317,Z3317⟩⟩,⟨⟨Z679,Z5261,Z679,Z679⟩,⟨(R u65 Z1694 65),Z5741,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2504,(R Z6808 u28 28),Z2504,Z2504⟩,⟨Z3668,(R Z7392 u108 108),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4400,(R Z7596 u28 28),(R u65 Z62 65)⟩,⟨Z897,(R Z5403 u90 90),Z897,Z897⟩,⟨Z1902,Z6146,Z1902,Z1902⟩,⟨Z2731,Z6934,Z2731,Z2731⟩⟩,⟨⟨(R u71 Z325 71),(R Z4938 u90 90),(R Z7757 u28 28),(R u71 Z325 71)⟩,⟨Z1129,(R Z5513 u96 96),Z1129,Z1129⟩,⟨Z2078,(R Z6408 u24 24),Z2078,Z2078⟩,⟨(R u57 Z3033 57),(R Z7064 u108 108),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u107 Z535 107),(R Z5043 u117 117),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),(R Z5636 u96 96),(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,⟨Z2339,Z6704,Z2339,Z2339⟩,⟨Z3380,Z7260,Z3380,Z3380⟩⟩,⟨⟨Z704,(R Z5294 u117 117),Z704,Z704⟩,⟨Z1736,(R Z5784 u117 117),Z1736,Z1736⟩,⟨(R Z2556 u117 117),(R Z6840 u28 28),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3756,(R (R Z7440 u24 24) u108 108),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),(R (R Z4455 u96 96) u117 117),(R Z7642 u24 24),(R u76 Z178 76)⟩,⟨(R (R Z964 u67 67) u84 84),(R Z5431 u96 96),(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨Z1954,Z6212,Z1954,Z1954⟩,⟨(R u63 Z2836 63),Z6969,(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨(R u71 Z364 71),Z4958,Z7789,(R u71 Z364 71)⟩,⟨(R u71 Z1175 71),(R Z5538 u117 117),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6492,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3115,(R Z7097 u28 28),Z3115,Z3115⟩⟩,⟨⟨(R (R u76 Z597 76) u108 108),Z5210,(R (R u76 Z597 76) u108 108),(R (R u76 Z597 76) u108 108)⟩,⟨Z1553,Z5667,Z1553,Z1553⟩,⟨Z2396,Z6729,Z2396,Z2396⟩,⟨Z3430,Z7294,Z3430,Z3430⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z5323 u90 90) u117 117),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1758,(R Z5853 u117 117),Z1758,Z1758⟩,⟨Z2610,(R Z6870 u108 108),Z2610,Z2610⟩,⟨Z4095,(R Z7475 u108 108),Z4095,Z4095⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4260 u90 90),(R Z7526 u28 28),(R u1 Z12 1)⟩,⟨Z799,(R Z5355 u90 90),Z799,Z799⟩,⟨Z1834,Z6022,Z1834,Z1834⟩,⟨(R u56 Z2667 56),Z6896,(R u56 Z2667 56),(R u56 Z2667 56)⟩⟩,⟨⟨Z270,(R Z4636 u117 117),(R Z7700 u24 24),Z270⟩,⟨(R Z1072 u117 117),Z5458,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u7 Z1987 7),Z6300,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z2946 57),(R Z7005 u108 108),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z436,(R Z4984 u96 96),Z7836,Z436⟩,⟨Z1341,(R Z5582 u117 117),Z1341,Z1341⟩,⟨(R u107 (R u99 Z2230 99) 107),(R Z6552 u28 28),(R u107 (R u99 Z2230 99) 107),(R u107 (R u99 Z2230 99) 107)⟩,⟨(R u126 Z3208 126),(R Z7163 u108 108),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z650,(R Z5242 u96 96),Z650,Z650⟩,⟨(R (R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64) u160 160),Z5715,(R (R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64) u160 160),(R (R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64) u160 160)⟩,⟨(R (R (R Z2477 u46 46) u64 64) u176 176),(R Z6782 u24 24),(R (R (R Z2477 u46 46) u64 64) u176 176),(R (R (R Z2477 u46 46) u64 64) u176 176)⟩,⟨Z3610,(R Z7357 u28 28),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z4328,(R (R Z7578 u24 24) u28 28),(R (R u65 Z34 65) u67 67)⟩,⟨(R u65 Z851 65),(R Z5377 u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1873,Z6092,Z1873,Z1873⟩,⟨(R u56 (R u20 Z2685 20) 56),Z6920,(R u56 (R u20 Z2685 20) 56),(R u56 (R u20 Z2685 20) 56)⟩⟩,⟨⟨(R u7 Z304 7),Z4704,(R (R Z7729 u24 24) u108 108),(R u7 Z304 7)⟩,⟨Z1113,Z5489,Z1113,Z1113⟩,⟨(R u56 Z2038 56),(R Z6362 u28 28),(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨(R u121 Z2962 121),Z7037,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z484,Z5014,Z484,Z484⟩,⟨Z1390,(R Z5611 u96 96),Z1390,Z1390⟩,⟨Z2306,Z6628,Z2306,Z2306⟩,⟨Z3323,(R Z7205 u28 28),Z3323,Z3323⟩⟩,⟨⟨Z684,Z5266,Z684,Z684⟩,⟨(R u99 (R u65 Z1701 65) 99),Z5762,(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,⟨(R u57 Z2509 57),(R Z6814 u108 108),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3692,Z7402,Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4408 u117 117),(R Z7608 u108 108),(R u65 Z66 65)⟩,⟨(R Z913 u84 84),(R Z5410 u90 90),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R Z1921 u117 117),Z6162,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R (R (R Z2743 u54 54) u61 61) u181 181),Z6941,(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R (R Z2743 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4942 u90 90),(R Z7762 u28 28),(R u71 Z332 71)⟩,⟨(R u7 Z1146 7),(R (R Z5517 u96 96) u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2082 u120 120),Z6428,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u121 (R u107 Z3058 107) 121),Z7070,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u76 Z575 76),(R Z5052 u117 117),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1485,(R (R Z5643 u96 96) u117 117),Z1485,Z1485⟩,⟨Z2346,Z6713,Z2346,Z2346⟩,⟨Z3386,Z7267,Z3386,Z3386⟩⟩,⟨⟨(R u7 Z713 7),Z5301,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1741,Z5821,Z1741,Z1741⟩,⟨(R (R (R Z2582 u54 54) u58 58) u178 178),(R Z6846 u28 28),(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R (R Z2582 u54 54) u58 58) u178 178)⟩,⟨Z3866,(R (R Z7449 u28 28) u108 108),Z3866,Z3866⟩⟩⟩,⟨⟨⟨Z194,Z4487,(R Z7650 u28 28),Z194⟩,⟨(R Z969 u67 67),(R Z5436 u96 96),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨Z1961,Z6232,Z1961,Z1961⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),(R Z6978 u108 108),(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4962 u117 117),(R Z7793 u108 108),(R u71 Z368 71)⟩,⟨(R (R (R Z1233 u84 84) u96 96) u120 120),Z5545,(R (R (R Z1233 u84 84) u96 96) u120 120),(R (R (R Z1233 u84 84) u96 96) u120 120)⟩,⟨Z2136,(R Z6504 u24 24),Z2136,Z2136⟩,⟨(R Z3121 u108 108),(R Z7123 u24 24),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨Z606,Z5217,Z606,Z606⟩,⟨Z1558,Z5681,Z1558,Z1558⟩,⟨(R u63 Z2415 63),Z6739,(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3446,Z7299,Z3446,Z3446⟩⟩,⟨⟨(R u71 Z749 71),(R Z5332 u90 90),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1762,Z5956,Z1762,Z1762⟩,⟨Z2620,Z6876,Z2620,Z2620⟩,⟨(R Z4107 u117 117),Z7482,(R Z4107 u117 117),(R Z4107 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4288 u90 90),(R Z7535 u108 108),(R u1 Z17 1)⟩,⟨(R u1 Z814 1),(R (R Z5359 u90 90) u117 117),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1838,Z6032,Z1838,Z1838⟩,⟨(R u56 Z2671 56),Z6900,(R u56 Z2671 56),(R u56 Z2671 56)⟩⟩,⟨⟨Z289,Z4652,(R Z7704 u24 24),Z289⟩,⟨Z1076,Z5465,Z1076,Z1076⟩,⟨(R u71 Z2007 71),Z6316,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2950 121),Z7013,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z457,(R Z4989 u96 96),(R Z7845 u108 108),Z457⟩,⟨(R (R Z1365 u28 28) u155 155),(R Z5592 u96 96),(R (R Z1365 u28 28) u155 155),(R (R Z1365 u28 28) u155 155)⟩,⟨(R u107 (R u99 Z2235 99) 107),(R Z6568 u28 28),(R u107 (R u99 Z2235 99) 107),(R u107 (R u99 Z2235 99) 107)⟩,⟨(R u63 Z3229 63),(R Z7168 u108 108),(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩,⟨⟨Z654,Z5248,Z654,Z654⟩,⟨(R (R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64) u160 160),(R Z5728 u117 117),(R (R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64) u160 160),(R (R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2488,(R Z6789 u108 108),Z2488,Z2488⟩,⟨Z3633,Z7367,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4348,(R Z7586 u24 24),(R u1 Z38 1)⟩,⟨Z859,(R Z5391 u90 90),Z859,Z859⟩,⟨Z1885,Z6112,Z1885,Z1885⟩,⟨Z2700,Z6926,Z2700,Z2700⟩⟩,⟨⟨(R u7 Z315 7),(R Z4921 u90 90),(R Z7736 u28 28),(R u7 Z315 7)⟩,⟨Z1119,(R Z5495 u117 117),Z1119,Z1119⟩,⟨(R u56 Z2047 56),Z6380,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7051,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R (R Z515 u12 12) u43 43),Z5029,(R (R Z515 u12 12) u43 43),(R (R Z515 u12 12) u43 43)⟩,⟨(R u76 Z1430 76),(R Z5625 u96 96),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),Z6668,(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,⟨Z3352,(R Z7227 u24 24),Z3352,Z3352⟩⟩,⟨⟨Z693,Z5272,Z693,Z693⟩,⟨Z1713,Z5768,Z1713,Z1713⟩,⟨(R u57 Z2522 57),(R (R Z6829 u24 24) u28 28),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3727,Z7408,Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4428 u96 96),(R Z7628 u108 108),(R u65 Z70 65)⟩,⟨(R u20 Z922 20),Z5420,(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z1928,Z6176,Z1928,Z1928⟩,⟨(R u126 Z2818 126),(R Z6955 u108 108),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4947 u90 90),Z7771,(R u7 Z336 7)⟩,⟨(R u71 Z1161 71),Z5524,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u57 Z2093 57),Z6448,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3079,Z7077,Z3079,Z3079⟩⟩,⟨⟨(R u76 Z583 76),(R Z5197 u90 90),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1496,Z5655,Z1496,Z1496⟩,⟨(R u126 Z2382 126),Z6717,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3415,Z7278,Z3415,Z3415⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z5314 u90 90) u96 96),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1749,Z5830,Z1749,Z1749⟩,⟨Z2590,Z6855,Z2590,Z2590⟩,⟨Z4064,Z7458,Z4064,Z4064⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4527,(R Z7678 u108 108),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u20 Z986 20),(R Z5441 u96 96),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z1966,Z6244,Z1966,Z1966⟩,⟨(R (R Z2876 u120 120) u127 127),(R Z6983 u24 24),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨Z387,Z4968,Z7806,Z387⟩,⟨(R u57 Z1242 57),Z5559,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R Z6518 u24 24) u108 108),(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,⟨(R u126 Z3195 126),(R (R Z7133 u28 28) u108 108),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z621,Z5223,Z621,Z621⟩,⟨(R u63 Z1566 63),Z5687,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨Z2431,Z6759,Z2431,Z2431⟩,⟨Z3472,Z7306,Z3472,Z3472⟩⟩,⟨⟨Z768,(R Z5338 u90 90),Z768,Z768⟩,⟨(R u99 Z1794 99),Z5976,(R u99 Z1794 99),(R u99 Z1794 99)⟩,⟨Z2646,Z6883,Z2646,Z2646⟩,⟨(R Z4191 u90 90),(R Z7491 u28 28),(R Z4191 u90 90),(R Z4191 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4307 u90 90),(R Z7557 u108 108),(R u65 Z22 65)⟩,⟨(R u1 Z827 1),(R Z5366 u90 90),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u99 Z1850 99),Z6044,(R u99 Z1850 99),(R u99 Z1850 99)⟩,⟨(R u20 Z2675 20),(R Z6906 u24 24),(R u20 Z2675 20),(R u20 Z2675 20)⟩⟩,⟨⟨Z293,Z4667,(R (R Z7719 u24 24) u108 108),Z293⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),(R Z5469 u117 117),(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨(R u99 (R u71 Z2016 71) 99),Z6332,(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,⟨(R u121 Z2954 121),Z7026,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R Z463 u12 12),Z4996,(R Z7849 u108 108),(R Z463 u12 12)⟩,⟨Z1373,(R Z5598 u96 96),Z1373,Z1373⟩,⟨Z2256,(R Z6588 u108 108),Z2256,Z2256⟩,⟨(R (R (R u63 (R Z3234 u61 61) 63) u64 64) u191 191),Z7173,(R (R (R u63 (R Z3234 u61 61) 63) u64 64) u191 191),(R (R (R u63 (R Z3234 u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),Z5253,(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨(R u1 Z1677 1),(R Z5734 u117 117),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2500,Z6801,Z2500,Z2500⟩,⟨Z3661,(R Z7384 u108 108),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4371 u96 96),(R Z7592 u28 28),(R u1 Z42 1)⟩,⟨(R u20 Z875 20),(R Z5397 u90 90),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨Z1895,(R Z6126 u24 24),Z1895,Z1895⟩,⟨(R (R Z2715 u84 84) u120 120),Z6930,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩⟩,⟨⟨(R u71 Z320 71),Z4931,(R Z7743 u28 28),(R u71 Z320 71)⟩,⟨Z1125,(R Z5504 u117 117),Z1125,Z1125⟩,⟨Z2067,Z6394,Z2067,Z2067⟩,⟨(R u57 Z3020 57),(R Z7058 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u76 Z522 76),Z5036,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1461,(R Z5630 u96 96),Z1461,Z1461⟩,⟨Z2325,Z6688,Z2325,Z2325⟩,⟨Z3372,(R Z7246 u24 24),Z3372,Z3372⟩⟩,⟨⟨Z700,(R Z5288 u117 117),Z700,Z700⟩,⟨Z1726,(R Z5775 u117 117),Z1726,Z1726⟩,⟨(R u121 Z2541 121),(R (R Z6835 u24 24) u108 108),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3750,(R Z7419 u108 108),Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4443 u96 96),(R Z7635 u24 24),(R u7 (R u1 Z100 1) 7)⟩,⟨Z954,Z5425,Z954,Z954⟩,⟨(R (R (R Z1948 u46 46) u54 54) u166 166),Z6188,(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z1948 u46 46) u54 54) u166 166)⟩,⟨(R u63 (R u56 Z2827 56) 63),(R Z6961 u28 28),(R u63 (R u56 Z2827 56) 63),(R u63 (R u56 Z2827 56) 63)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4953 u96 96),Z7782,(R u7 Z343 7)⟩,⟨(R u71 Z1169 71),(R Z5528 u117 117),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2115 121),Z6472,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),Z7081,(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u76 Z593 76),(R Z5203 u90 90),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u126 Z1535 126),Z5661,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u126 Z2390 126),Z6723,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3424,(R Z7287 u108 108),Z3424,Z3424⟩⟩,⟨⟨(R u71 Z733 71),(R Z5319 u90 90),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1754,Z5841,Z1754,Z1754⟩,⟨Z2602,Z6860,Z2602,Z2602⟩,⟨(R Z4072 u96 96),(R Z7464 u108 108),(R Z4072 u96 96),(R Z4072 u96 96)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4548,(R (R Z7688 u24 24) u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1032,Z5447,Z1032,Z1032⟩,⟨Z1972,Z6260,Z1972,Z1972⟩,⟨(R (R (R u56 (R (R Z2900 u24 24) u54 54) 56) u64 64) u184 184),(R Z6993 u28 28),(R (R (R u56 (R (R Z2900 u24 24) u54 54) 56) u64 64) u184 184),(R (R (R u56 (R (R Z2900 u24 24) u54 54) 56) u64 64) u184 184)⟩⟩,⟨⟨(R u65 Z415 65),Z4973,Z7811,(R u65 Z415 65)⟩,⟨(R u121 Z1277 121),Z5566,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2180,(R Z6528 u24 24),Z2180,Z2180⟩,⟨(R u126 Z3200 126),Z7143,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z631,Z5229,Z631,Z631⟩,⟨Z1590,Z5693,Z1590,Z1590⟩,⟨(R u107 Z2440 107),(R Z6768 u24 24),(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3503,Z7323,Z3503,Z3503⟩⟩,⟨⟨(R Z779 u12 12),(R (R Z5344 u90 90) u96 96),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u107 (R u99 Z1808 99) 107),(R Z5988 u24 24),(R u107 (R u99 Z1808 99) 107),(R u107 (R u99 Z1808 99) 107)⟩,⟨Z2652,Z6887,Z2652,Z2652⟩,⟨Z4208,(R Z7513 u24 24),Z4208,Z4208⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4239 u117 117),(R Z7521 u24 24),(R u1 Z6 1)⟩,⟨(R u76 Z791 76),(R (R Z5350 u90 90) u96 96),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1831,Z6008,Z1831,Z1831⟩,⟨(R u99 Z2659 99),Z6892,(R u99 Z2659 99),(R u99 Z2659 99)⟩⟩,⟨⟨Z267,Z4628,(R (R Z7695 u24 24) u28 28),Z267⟩,⟨Z1051,Z5454,Z1051,Z1051⟩,⟨Z1977,Z6292,Z1977,Z1977⟩,⟨(R u57 Z2940 57),Z7001,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4980 u96 96),(R Z7833 u108 108),(R u65 Z427 65)⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z5575,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R Z2188 u108 108),(R Z6538 u28 28),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u126 Z3205 126),Z7149,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z646,(R Z5237 u96 96),Z646,Z646⟩,⟨(R (R Z1603 u96 96) u127 127),(R Z5703 u117 117),(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,⟨Z2463,(R Z6775 u108 108),Z2463,Z2463⟩,⟨Z3522,(R Z7344 u24 24),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4319 u96 96),(R Z7562 u108 108),(R u65 Z31 65)⟩,⟨(R u65 Z845 65),(R Z5374 u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1863,Z6068,Z1863,Z1863⟩,⟨(R u20 Z2681 20),Z6915,(R u20 Z2681 20),(R u20 Z2681 20)⟩⟩,⟨⟨Z298,Z4688,(R Z7725 u24 24),Z298⟩,⟨Z1106,(R Z5484 u117 117),Z1106,Z1106⟩,⟨(R u71 Z2023 71),Z6356,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2959 121),(R Z7032 u108 108),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u76 Z477 76),Z5006,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1385,(R (R Z5604 u96 96) u117 117),Z1385,Z1385⟩,⟨(R (R Z2267 u12 12) u43 43),Z6608,(R (R Z2267 u12 12) u43 43),(R (R Z2267 u12 12) u43 43)⟩,⟨Z3318,(R Z7198 u108 108),Z3318,Z3318⟩⟩,⟨⟨Z680,Z5262,Z680,Z680⟩,⟨(R u65 Z1695 65),Z5745,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2505 u108 108),Z6809,(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨Z3689,(R Z7393 u108 108),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4404,Z7597,(R u65 Z63 65)⟩,⟨Z909,(R (R Z5404 u90 90) u117 117),Z909,Z909⟩,⟨Z1908,Z6148,Z1908,Z1908⟩,⟨Z2735,(R Z6936 u28 28),Z2735,Z2735⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4939 u90 90) u96 96),(R (R Z7759 u28 28) u108 108),(R u71 Z326 71)⟩,⟨(R u7 Z1141 7),(R Z5514 u96 96),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2079 u120 120),(R Z6410 u28 28),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u121 Z3046 121),Z7067,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u107 Z538 107),Z5045,(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),(R Z5638 u96 96),(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨Z2342,Z6708,Z2342,Z2342⟩,⟨Z3382,(R Z7261 u108 108),Z3382,Z3382⟩⟩,⟨⟨Z705,Z5296,Z705,Z705⟩,⟨Z1737,Z5817,Z1737,Z1737⟩,⟨Z2560,(R Z6843 u28 28),Z2560,Z2560⟩,⟨Z3757,(R Z7442 u24 24),Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u76 Z182 76),(R (R Z4456 u96 96) u117 117),(R Z7643 u28 28),(R u76 Z182 76)⟩,⟨(R (R Z966 u67 67) u84 84),(R Z5432 u96 96),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨Z1957,Z6216,Z1957,Z1957⟩,⟨Z2837,(R Z6972 u28 28),Z2837,Z2837⟩⟩,⟨⟨(R u71 Z365 71),Z4959,Z7790,(R u71 Z365 71)⟩,⟨(R (R Z1229 u84 84) u96 96),Z5540,(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨(R u121 (R u107 Z2125 107) 121),(R (R Z6494 u24 24) u28 28),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R Z3118 u108 108),Z7098,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R (R u76 Z598 76) u108 108),Z5211,(R (R u76 Z598 76) u108 108),(R (R u76 Z598 76) u108 108)⟩,⟨Z1554,(R Z5668 u117 117),Z1554,Z1554⟩,⟨Z2401,Z6732,Z2401,Z2401⟩,⟨Z3441,Z7295,Z3441,Z3441⟩⟩,⟨⟨(R u71 Z745 71),(R Z5325 u90 90),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1759,Z5855,Z1759,Z1759⟩,⟨Z2611,Z6872,Z2611,Z2611⟩,⟨Z4096,(R Z7479 u108 108),Z4096,Z4096⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4263 u90 90) u96 96),(R (R Z7527 u28 28) u108 108),(R u1 Z13 1)⟩,⟨(R u76 Z802 76),(R Z5356 u90 90),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1835,Z6024,Z1835,Z1835⟩,⟨Z2668,(R Z6897 u108 108),Z2668,Z2668⟩⟩,⟨⟨Z272,Z4641,(R (R Z7701 u24 24) u108 108),Z272⟩,⟨(R Z1073 u117 117),Z5459,(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R u7 Z1992 7),Z6304,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2947 57),Z7007,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z440,(R Z4985 u96 96),(R Z7838 u108 108),Z440⟩,⟨Z1358,(R Z5588 u96 96),Z1358,Z1358⟩,⟨(R u107 (R u99 Z2232 99) 107),(R Z6558 u28 28),(R u107 (R u99 Z2232 99) 107),(R u107 (R u99 Z2232 99) 107)⟩,⟨(R u126 Z3209 126),Z7164,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z651,(R (R Z5243 u96 96) u117 117),Z651,Z651⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z5725,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R (R (R Z2478 u46 46) u64 64) u176 176),(R Z6783 u28 28),(R (R (R Z2478 u46 46) u64 64) u176 176),(R (R (R Z2478 u46 46) u64 64) u176 176)⟩,⟨Z3611,(R (R Z7358 u28 28) u108 108),Z3611,Z3611⟩⟩⟩,⟨⟨⟨Z35,Z4332,(R Z7579 u24 24),Z35⟩,⟨(R u65 Z853 65),(R (R Z5378 u90 90) u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1874,Z6094,Z1874,Z1874⟩,⟨(R u20 Z2686 20),(R Z6922 u28 28),(R u20 Z2686 20),(R u20 Z2686 20)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4713 u117 117),(R Z7730 u24 24),(R u7 Z305 7)⟩,⟨Z1114,(R Z5490 u117 117),Z1114,Z1114⟩,⟨Z2041,(R Z6364 u28 28),Z2041,Z2041⟩,⟨(R u121 Z2963 121),Z7044,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z491 u90 90),Z5015,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1391,(R Z5612 u96 96),Z1391,Z1391⟩,⟨Z2310,Z6656,Z2310,Z2310⟩,⟨Z3325,(R Z7211 u108 108),Z3325,Z3325⟩⟩,⟨⟨Z685,Z5269,Z685,Z685⟩,⟨(R u65 Z1703 65),Z5763,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u57 Z2512 57),Z6817,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3696,Z7405,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4416,(R Z7623 u108 108),(R u65 Z67 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z5413 u90 90) u117 117),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R Z1923 u117 117),Z6164,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),(R Z6942 u108 108),(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),(R Z4944 u90 90),(R (R Z7765 u28 28) u108 108),(R u71 (R Z333 u67 67) 71)⟩,⟨(R u7 Z1148 7),(R Z5519 u96 96),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2083,Z6432,Z2083,Z2083⟩,⟨(R u121 Z3059 121),(R Z7072 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u76 Z577 76),(R Z5193 u90 90),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1487,(R Z5645 u96 96),Z1487,Z1487⟩,⟨Z2347,Z6714,Z2347,Z2347⟩,⟨Z3388,(R Z7268 u108 108),Z3388,Z3388⟩⟩,⟨⟨(R u7 Z714 7),Z5305,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1743,(R Z5824 u117 117),Z1743,Z1743⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),Z6848,(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩,⟨Z3868,Z7453,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4496,Z7662,(R u7 (R u1 Z195 1) 7)⟩,⟨(R u20 Z973 20),(R Z5437 u96 96),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1962,Z6234,Z1962,Z1962⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),Z6979,(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z369 71),Z4964,Z7796,(R u71 Z369 71)⟩,⟨(R (R (R Z1234 u84 84) u96 96) u120 120),Z5546,(R (R (R Z1234 u84 84) u96 96) u120 120),(R (R (R Z1234 u84 84) u96 96) u120 120)⟩,⟨Z2140,(R Z6512 u24 24),Z2140,Z2140⟩,⟨(R Z3123 u108 108),(R (R Z7124 u24 24) u108 108),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨Z609,(R Z5218 u117 117),Z609,Z609⟩,⟨(R u63 Z1560 63),Z5682,(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R Z2423 u43 43),Z6743,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3469,Z7302,Z3469,Z3469⟩⟩,⟨⟨(R u71 Z751 71),(R Z5333 u90 90),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1763,Z5964,Z1763,Z1763⟩,⟨(R Z2635 u179 179),(R Z6879 u108 108),(R Z2635 u179 179),(R Z2635 u179 179)⟩,⟨(R Z4108 u117 117),(R Z7484 u108 108),(R Z4108 u117 117),(R Z4108 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4291 u90 90),Z7536,(R u1 Z18 1)⟩,⟨(R u1 Z817 1),(R Z5361 u90 90),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u99 Z1845 99),Z6038,(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨(R u56 Z2672 56),Z6901,(R u56 Z2672 56),(R u56 Z2672 56)⟩⟩,⟨⟨Z290,Z4656,(R Z7707 u24 24),Z290⟩,⟨Z1082,Z5466,Z1082,Z1082⟩,⟨(R u99 (R u71 Z2010 71) 99),Z6318,(R u99 (R u71 Z2010 71) 99),(R u99 (R u71 Z2010 71) 99)⟩,⟨(R u121 Z2951 121),Z7014,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z459,Z4991,Z7846,Z459⟩,⟨Z1368,(R Z5593 u96 96),Z1368,Z1368⟩,⟨(R (R u107 Z2238 107) u108 108),Z6572,(R (R u107 Z2238 107) u108 108),(R (R u107 Z2238 107) u108 108)⟩,⟨(R u63 Z3231 63),(R Z7169 u108 108),(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨Z657,Z5250,Z657,Z657⟩,⟨Z1659,Z5730,Z1659,Z1659⟩,⟨Z2489,Z6791,Z2489,Z2489⟩,⟨Z3635,Z7372,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4352,(R Z7588 u28 28),(R u1 Z39 1)⟩,⟨Z864,(R Z5392 u90 90),Z864,Z864⟩,⟨Z1888,Z6114,Z1888,Z1888⟩,⟨Z2706,Z6927,Z2706,Z2706⟩⟩,⟨⟨(R u7 Z316 7),Z4922,(R (R Z7737 u28 28) u108 108),(R u7 Z316 7)⟩,⟨Z1121,Z5497,Z1121,Z1121⟩,⟨Z2052,Z6382,Z2052,Z2052⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7054,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R (R Z517 u12 12) u43 43),Z5031,(R (R Z517 u12 12) u43 43),(R (R Z517 u12 12) u43 43)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u96 96),(R Z5626 u96 96),(R (R (R Z1442 u84 84) u90 90) u96 96),(R (R (R Z1442 u84 84) u90 90) u96 96)⟩,⟨(R (R (R Z2319 u46 46) u61 61) u173 173),Z6672,(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R (R Z2319 u46 46) u61 61) u173 173)⟩,⟨Z3353,(R Z7234 u108 108),Z3353,Z3353⟩⟩,⟨⟨Z695,(R Z5273 u117 117),Z695,Z695⟩,⟨Z1714,Z5769,Z1714,Z1714⟩,⟨(R u57 Z2524 57),(R Z6830 u24 24),(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3729,(R Z7412 u24 24),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4432 u96 96),Z7632,(R u65 Z71 65)⟩,⟨(R u20 Z924 20),Z5421,(R u20 Z924 20),(R u20 Z924 20)⟩,⟨Z1931,Z6178,Z1931,Z1931⟩,⟨(R (R Z2821 u117 117) u120 120),Z6957,(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4948 u90 90) u117 117),(R Z7772 u108 108),(R u7 Z338 7)⟩,⟨(R u71 Z1163 71),Z5525,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u57 Z2100 57),(R Z6452 u24 24),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R (R (R Z3092 u58 58) u64 64) u188 188),(R Z7078 u108 108),(R (R (R Z3092 u58 58) u64 64) u188 188),(R (R (R Z3092 u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u76 Z584 76),(R Z5198 u90 90),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1497,Z5656,Z1497,Z1497⟩,⟨(R u126 Z2384 126),Z6718,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3417,(R Z7279 u108 108),Z3417,Z3417⟩⟩,⟨⟨(R u7 Z722 7),(R Z5315 u90 90),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1750,(R Z5833 u117 117),Z1750,Z1750⟩,⟨Z2596,Z6857,Z2596,Z2596⟩,⟨Z4067,Z7459,Z4067,Z4067⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4532,Z7679,(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R (R (R u20 Z992 20) u24 24) u28 28) u148 148),Z5443,(R (R (R (R u20 Z992 20) u24 24) u28 28) u148 148),(R (R (R (R u20 Z992 20) u24 24) u28 28) u148 148)⟩,⟨Z1968,Z6248,Z1968,Z1968⟩,⟨(R (R Z2877 u117 117) u127 127),(R (R Z6988 u24 24) u108 108),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u1 Z389 1),Z4969,(R Z7808 u108 108),(R u1 Z389 1)⟩,⟨(R u57 Z1248 57),Z5560,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R Z6520 u24 24) u108 108),(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,⟨(R u126 Z3197 126),Z7137,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z623,Z5225,Z623,Z623⟩,⟨(R u63 Z1571 63),Z5688,(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨(R u107 Z2432 107),(R Z6760 u108 108),(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3475,(R Z7309 u24 24),Z3475,Z3475⟩⟩,⟨⟨Z772,(R (R Z5340 u90 90) u96 96),Z772,Z772⟩,⟨(R u107 (R u99 Z1796 99) 107),Z5980,(R u107 (R u99 Z1796 99) 107),(R u107 (R u99 Z1796 99) 107)⟩,⟨(R u99 Z2647 99),Z6884,(R u99 Z2647 99),(R u99 Z2647 99)⟩,⟨Z4195,Z7496,Z4195,Z4195⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4308 u90 90),Z7558,(R u65 Z23 65)⟩,⟨(R u1 Z828 1),(R Z5367 u90 90),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u99 Z1851 99),Z6046,(R u99 Z1851 99),(R u99 Z1851 99)⟩,⟨(R u20 Z2676 20),Z6909,(R u20 Z2676 20),(R u20 Z2676 20)⟩⟩,⟨⟨Z294,(R Z4679 u117 117),(R Z7721 u24 24),Z294⟩,⟨(R (R (R (R Z1102 u24 24) u30 30) u54 54) u150 150),Z5471,(R (R (R (R Z1102 u24 24) u30 30) u54 54) u150 150),(R (R (R (R Z1102 u24 24) u30 30) u54 54) u150 150)⟩,⟨(R u71 Z2018 71),Z6340,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2955 121),(R Z7027 u108 108),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R Z464 u12 12),Z4997,(R Z7851 u108 108),(R Z464 u12 12)⟩,⟨Z1375,(R Z5600 u96 96),Z1375,Z1375⟩,⟨Z2259,Z6592,Z2259,Z2259⟩,⟨(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191),Z7179,(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191),(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),(R Z5254 u117 117),(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨(R u1 Z1678 1),Z5736,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R Z2501 u108 108),Z6804,(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3663,(R Z7388 u108 108),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4372 u96 96),(R (R Z7593 u28 28) u108 108),(R u1 Z43 1)⟩,⟨(R u20 Z877 20),(R Z5398 u90 90),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1897,(R Z6128 u24 24),Z1897,Z1897⟩,⟨(R Z2716 u84 84),Z6931,(R Z2716 u84 84),(R Z2716 u84 84)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4933 u117 117),(R (R Z7744 u28 28) u108 108),(R u71 Z321 71)⟩,⟨Z1126,(R Z5509 u96 96),Z1126,Z1126⟩,⟨Z2069,Z6400,Z2069,Z2069⟩,⟨(R u57 Z3022 57),Z7059,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u107 (R u76 Z523 76) 107),Z5037,(R u107 (R u76 Z523 76) 107),(R u107 (R u76 Z523 76) 107)⟩,⟨Z1464,(R Z5632 u96 96),Z1464,Z1464⟩,⟨Z2330,(R Z6692 u108 108),Z2330,Z2330⟩,⟨Z3373,(R Z7247 u24 24),Z3373,Z3373⟩⟩,⟨⟨Z701,Z5290,Z701,Z701⟩,⟨Z1729,Z5777,Z1729,Z1729⟩,⟨(R u121 Z2542 121),(R Z6837 u24 24),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3752,(R Z7430 u108 108),Z3752,Z3752⟩⟩⟩,⟨⟨⟨Z141,(R Z4444 u96 96),(R Z7638 u24 24),Z141⟩,⟨Z956,Z5426,Z956,Z956⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),(R Z6192 u24 24),(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,⟨(R u56 Z2828 56),Z6962,(R u56 Z2828 56),(R u56 Z2828 56)⟩⟩,⟨⟨(R u71 Z361 71),Z4954,(R Z7783 u108 108),(R u71 Z361 71)⟩,⟨(R u71 Z1171 71),Z5530,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2117 121),Z6476,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3102,Z7090,Z3102,Z3102⟩⟩,⟨⟨(R (R u76 Z594 76) u108 108),(R Z5206 u90 90),(R (R u76 Z594 76) u108 108),(R (R u76 Z594 76) u108 108)⟩,⟨(R u126 Z1536 126),Z5664,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u126 Z2391 126),Z6725,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3425,(R Z7288 u108 108),Z3425,Z3425⟩⟩,⟨⟨(R u71 Z736 71),(R Z5320 u90 90),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1755,(R Z5843 u117 117),Z1755,Z1755⟩,⟨Z2605,Z6861,Z2605,Z2605⟩,⟨Z4079,Z7465,Z4079,Z4079⟩⟩⟩,⟨⟨⟨Z247,Z4564,(R (R Z7691 u24 24) u28 28),Z247⟩,⟨Z1044,Z5448,Z1044,Z1044⟩,⟨Z1973,Z6272,Z1973,Z1973⟩,⟨(R (R (R u56 (R (R Z2902 u24 24) u54 54) 56) u64 64) u184 184),(R Z6995 u28 28),(R (R (R u56 (R (R Z2902 u24 24) u54 54) 56) u64 64) u184 184),(R (R (R u56 (R (R Z2902 u24 24) u54 54) 56) u64 64) u184 184)⟩⟩,⟨⟨(R u65 Z418 65),Z4974,(R Z7812 u108 108),(R u65 Z418 65)⟩,⟨(R u121 Z1279 121),Z5567,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2183 u108 108),(R Z6530 u24 24),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u126 Z3201 126),Z7144,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z632,(R Z5231 u117 117),Z632,Z632⟩,⟨Z1591,(R Z5694 u117 117),Z1591,Z1591⟩,⟨(R Z2451 u127 127),Z6770,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3505,Z7327,Z3505,Z3505⟩⟩,⟨⟨(R Z780 u12 12),(R (R Z5345 u90 90) u96 96),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u99 (R Z1814 u67 67) 99),(R Z5990 u28 28),(R u99 (R Z1814 u67 67) 99),(R u99 (R Z1814 u67 67) 99)⟩,⟨(R u99 Z2655 99),Z6888,(R u99 Z2655 99),(R u99 Z2655 99)⟩,⟨Z4215,(R Z7514 u24 24),Z4215,Z4215⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4240 u117 117),(R Z7522 u28 28),(R u1 Z7 1)⟩,⟨(R u76 Z795 76),(R Z5352 u90 90),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1832,Z6012,Z1832,Z1832⟩,⟨Z2661,Z6893,Z2661,Z2661⟩⟩,⟨⟨Z268,Z4632,(R (R Z7696 u24 24) u28 28),Z268⟩,⟨Z1054,Z5456,Z1054,Z1054⟩,⟨(R u7 Z1981 7),Z6294,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2941 57),Z7003,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4981 u96 96),Z7834,(R u65 Z430 65)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R Z5577 u117 117),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨(R u107 (R u99 Z2226 99) 107),(R Z6548 u28 28),(R u107 (R u99 Z2226 99) 107),(R u107 (R u99 Z2226 99) 107)⟩,⟨(R u126 Z3206 126),Z7150,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z647,(R Z5239 u96 96),Z647,Z647⟩,⟨(R (R Z1604 u96 96) u127 127),Z5710,(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨Z2472,Z6777,Z2472,Z2472⟩,⟨Z3524,(R (R Z7349 u24 24) u108 108),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4320 u96 96),Z7566,(R u65 Z32 65)⟩,⟨(R u65 Z847 65),(R Z5375 u90 90),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1870 u108 108),Z6080,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u56 Z2683 56),Z6918,(R u56 Z2683 56),(R u56 Z2683 56)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4695 u117 117),(R (R Z7727 u24 24) u108 108),(R u7 Z302 7)⟩,⟨Z1108,Z5486,Z1108,Z1108⟩,⟨Z2030,(R Z6358 u24 24),Z2030,Z2030⟩,⟨(R u121 Z2960 121),Z7034,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u76 Z479 76),Z5010,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1388,(R Z5609 u96 96),Z1388,Z1388⟩,⟨(R Z2268 u12 12),(R Z6614 u108 108),(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨Z3319,Z7199,Z3319,Z3319⟩⟩,⟨⟨Z681,Z5263,Z681,Z681⟩,⟨(R u99 (R u65 Z1698 65) 99),(R Z5748 u117 117),(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,⟨(R Z2506 u108 108),Z6810,(R Z2506 u108 108),(R Z2506 u108 108)⟩,⟨Z3690,Z7397,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4405 u117 117),Z7600,(R u65 Z64 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z5406 u90 90),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1919,Z6152,Z1919,Z1919⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),Z6937,(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4940 u90 90),(R Z7760 u28 28),(R u71 Z330 71)⟩,⟨(R u7 Z1143 7),(R Z5515 u96 96),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2080 u120 120),(R Z6412 u28 28),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u121 (R u107 Z3047 107) 121),Z7068,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u76 Z573 76),(R Z5047 u117 117),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1476,(R (R Z5639 u96 96) u117 117),Z1476,Z1476⟩,⟨Z2344,Z6710,Z2344,Z2344⟩,⟨Z3384,Z7262,Z3384,Z3384⟩⟩,⟨⟨(R u7 Z707 7),Z5298,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1738,Z5818,Z1738,Z1738⟩,⟨Z2576,(R (R Z6844 u28 28) u108 108),Z2576,Z2576⟩,⟨Z3823,(R Z7443 u24 24),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u76 Z185 76),(R Z4464 u96 96),(R Z7647 u28 28),(R u76 Z185 76)⟩,⟨(R (R Z967 u67 67) u84 84),(R Z5433 u96 96),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨Z1959,Z6224,Z1959,Z1959⟩,⟨(R u63 Z2839 63),Z6973,(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨(R u71 Z366 71),Z4960,(R Z7791 u108 108),(R u71 Z366 71)⟩,⟨(R (R (R Z1230 u84 84) u96 96) u120 120),Z5543,(R (R (R Z1230 u84 84) u96 96) u120 120),(R (R (R Z1230 u84 84) u96 96) u120 120)⟩,⟨(R u121 Z2126 121),(R (R Z6496 u24 24) u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3119,Z7102,Z3119,Z3119⟩⟩,⟨⟨Z599,Z5215,Z599,Z599⟩,⟨Z1555,Z5670,Z1555,Z1555⟩,⟨(R u63 Z2404 63),Z6733,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3443,(R Z7297 u28 28),Z3443,Z3443⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z5327 u90 90) u96 96),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1760,(R Z5858 u117 117),Z1760,Z1760⟩,⟨Z2612,(R Z6874 u108 108),Z2612,Z2612⟩,⟨Z4100,Z7480,Z4100,Z4100⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4264 u90 90) u96 96),(R Z7529 u28 28),(R u1 Z15 1)⟩,⟨(R Z808 u96 96),(R Z5357 u90 90),(R Z808 u96 96),(R Z808 u96 96)⟩,⟨Z1836,Z6028,Z1836,Z1836⟩,⟨Z2669,Z6898,Z2669,Z2669⟩⟩,⟨⟨Z287,Z4643,(R Z7702 u24 24),Z287⟩,⟨(R Z1074 u117 117),(R Z5460 u117 117),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u7 Z1993 7),(R Z6308 u24 24),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),Z7011,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩⟩,⟨⟨Z446,(R Z4986 u96 96),(R Z7843 u108 108),Z446⟩,⟨(R (R Z1363 u28 28) u155 155),(R Z5590 u96 96),(R (R Z1363 u28 28) u155 155),(R (R Z1363 u28 28) u155 155)⟩,⟨(R u107 (R u99 Z2233 99) 107),(R Z6560 u28 28),(R u107 (R u99 Z2233 99) 107),(R u107 (R u99 Z2233 99) 107)⟩,⟨(R u126 Z3210 126),Z7165,(R u126 Z3210 126),(R u126 Z3210 126)⟩⟩,⟨⟨Z652,(R Z5245 u96 96),Z652,Z652⟩,⟨(R (R (R (R Z1630 u24 24) u30 30) u64 64) u160 160),Z5726,(R (R (R (R Z1630 u24 24) u30 30) u64 64) u160 160),(R (R (R (R Z1630 u24 24) u30 30) u64 64) u160 160)⟩,⟨(R (R (R Z2480 u46 46) u64 64) u176 176),Z6784,(R (R (R Z2480 u46 46) u64 64) u176 176),(R (R (R Z2480 u46 46) u64 64) u176 176)⟩,⟨Z3613,Z7365,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4340,(R Z7583 u24 24),(R u1 Z36 1)⟩,⟨(R u65 Z854 65),(R Z5380 u90 90),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1876,Z6100,Z1876,Z1876⟩,⟨Z2694,Z6923,Z2694,Z2694⟩⟩,⟨⟨(R u7 Z306 7),(R Z4715 u117 117),(R Z7732 u24 24),(R u7 Z306 7)⟩,⟨Z1115,Z5492,Z1115,Z1115⟩,⟨(R u56 Z2042 56),Z6368,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u121 Z2964 121),Z7048,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z493,Z5016,Z493,Z493⟩,⟨Z1392,(R (R Z5613 u96 96) u117 117),Z1392,Z1392⟩,⟨Z2313,(R Z6660 u108 108),Z2313,Z2313⟩,⟨Z3326,(R Z7217 u28 28),Z3326,Z3326⟩⟩,⟨⟨Z689,Z5270,Z689,Z689⟩,⟨(R u65 Z1704 65),(R Z5764 u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u57 Z2516 57),Z6821,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3725,Z7406,Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4424 u96 96),Z7624,(R u65 Z68 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z5418 u96 96),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1924,Z6168,Z1924,Z1924⟩,⟨(R u126 Z2815 126),Z6946,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z334,(R Z4945 u90 90),(R Z7766 u28 28),Z334⟩,⟨(R u7 Z1149 7),Z5521,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u57 Z2089 57),Z6440,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 (R u107 Z3060 107) 121),Z7073,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R u76 Z578 76),(R (R Z5195 u90 90) u96 96),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1490,(R (R Z5648 u96 96) u117 117),Z1490,Z1490⟩,⟨(R u126 Z2377 126),Z6715,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3412,Z7269,Z3412,Z3412⟩⟩,⟨⟨(R u7 Z716 7),(R Z5308 u117 117),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1744,Z5826,Z1744,Z1744⟩,⟨(R (R (R Z2586 u54 54) u58 58) u178 178),Z6851,(R (R (R Z2586 u54 54) u58 58) u178 178),(R (R (R Z2586 u54 54) u58 58) u178 178)⟩,⟨(R Z3958 u117 117),Z7456,(R Z3958 u117 117),(R Z3958 u117 117)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4508,(R Z7663 u108 108),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u20 Z974 20),(R Z5438 u96 96),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z1963,Z6236,Z1963,Z1963⟩,⟨(R (R Z2874 u117 117) u120 120),Z6980,(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4966 u96 96),Z7803,(R u71 Z370 71)⟩,⟨Z1235,(R Z5547 u117 117),Z1235,Z1235⟩,⟨Z2151,(R Z6514 u24 24),Z2151,Z2151⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z7126 u24 24),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z618,Z5220,Z618,Z618⟩,⟨(R u63 Z1562 63),(R Z5683 u117 117),(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨(R u107 Z2428 107),(R Z6744 u108 108),(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3470,(R Z7303 u108 108),Z3470,Z3470⟩⟩,⟨⟨Z754,(R Z5334 u90 90),Z754,Z754⟩,⟨Z1764,Z5968,Z1764,Z1764⟩,⟨(R u99 Z2642 99),(R Z6880 u108 108),(R u99 Z2642 99),(R u99 Z2642 99)⟩,⟨Z4113,Z7486,Z4113,Z4113⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4299 u90 90) u117 117),Z7541,(R u65 Z20 65)⟩,⟨(R u1 Z823 1),(R Z5363 u90 90),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u99 Z1847 99),Z6040,(R u99 Z1847 99),(R u99 Z1847 99)⟩,⟨(R u56 (R u20 Z2673 20) 56),Z6903,(R u56 (R u20 Z2673 20) 56),(R u56 (R u20 Z2673 20) 56)⟩⟩,⟨⟨Z291,(R Z4659 u117 117),(R (R Z7708 u24 24) u108 108),Z291⟩,⟨(R (R (R (R Z1098 u24 24) u30 30) u54 54) u150 150),Z5467,(R (R (R (R Z1098 u24 24) u30 30) u54 54) u150 150),(R (R (R (R Z1098 u24 24) u30 30) u54 54) u150 150)⟩,⟨(R u71 Z2012 71),Z6320,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z2952 121),Z7022,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z460,Z4992,Z7847,Z460⟩,⟨Z1369,(R (R Z5594 u96 96) u117 117),Z1369,Z1369⟩,⟨Z2253,Z6580,Z2253,Z2253⟩,⟨(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191),Z7170,(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191),(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨Z663,Z5251,Z663,Z663⟩,⟨(R u1 Z1666 1),Z5732,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2490,(R Z6795 u24 24),Z2490,Z2490⟩,⟨Z3637,Z7375,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4356 u117 117),(R Z7589 u28 28),(R u1 Z40 1)⟩,⟨Z869,(R (R Z5393 u90 90) u117 117),Z869,Z869⟩,⟨Z1893,Z6120,Z1893,Z1893⟩,⟨(R Z2713 u120 120),(R Z6928 u108 108),(R Z2713 u120 120),(R Z2713 u120 120)⟩⟩,⟨⟨(R u7 Z317 7),Z4929,(R Z7739 u28 28),(R u7 Z317 7)⟩,⟨Z1123,(R Z5499 u117 117),Z1123,Z1123⟩,⟨Z2057,(R Z6386 u108 108),Z2057,Z2057⟩,⟨Z3018,Z7055,Z3018,Z3018⟩⟩,⟨⟨(R (R Z518 u12 12) u43 43),(R Z5032 u117 117),(R (R Z518 u12 12) u43 43),(R (R Z518 u12 12) u43 43)⟩,⟨Z1447,(R Z5627 u96 96),Z1447,Z1447⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),Z6680,(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,⟨Z3355,(R Z7243 u24 24),Z3355,Z3355⟩⟩,⟨⟨Z696,Z5275,Z696,Z696⟩,⟨Z1723,(R Z5770 u117 117),Z1723,Z1723⟩,⟨(R u57 Z2525 57),(R Z6831 u24 24),(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3730,(R Z7413 u28 28),Z3730,Z3730⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4439 u96 96),(R (R Z7633 u24 24) u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u20 Z926 20),Z5423,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1937,Z6180,Z1937,Z1937⟩,⟨Z2825,Z6958,Z2825,Z2825⟩⟩,⟨⟨(R u7 Z339 7),(R Z4950 u90 90),Z7774,(R u7 Z339 7)⟩,⟨(R u71 Z1165 71),Z5526,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u57 Z2102 57),(R Z6456 u28 28),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),Z7079,(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u76 Z586 76),(R Z5200 u90 90),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1498,Z5658,Z1498,Z1498⟩,⟨(R u126 Z2386 126),(R Z6720 u24 24),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3420,(R Z7283 u108 108),Z3420,Z3420⟩⟩,⟨⟨(R u7 Z723 7),(R Z5316 u90 90),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1752,Z5838,Z1752,Z1752⟩,⟨Z2598,Z6858,Z2598,Z2598⟩,⟨Z4068,Z7460,Z4068,Z4068⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4536,(R Z7682 u108 108),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R (R (R u20 Z996 20) u24 24) u28 28) u148 148),Z5444,(R (R (R (R u20 Z996 20) u24 24) u28 28) u148 148),(R (R (R (R u20 Z996 20) u24 24) u28 28) u148 148)⟩,⟨Z1969,(R Z6252 u24 24),Z1969,Z1969⟩,⟨(R u56 Z2884 56),(R Z6990 u24 24),(R u56 Z2884 56),(R u56 Z2884 56)⟩⟩,⟨⟨(R u1 Z392 1),Z4971,Z7809,(R u1 Z392 1)⟩,⟨(R u121 Z1274 121),(R Z5562 u117 117),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),(R Z6524 u24 24),(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,⟨(R u126 Z3198 126),Z7140,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z625,Z5227,Z625,Z625⟩,⟨(R u63 Z1572 63),(R Z5689 u117 117),(R u63 Z1572 63),(R u63 Z1572 63)⟩,⟨(R u107 Z2434 107),Z6764,(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3500,(R Z7316 u108 108),Z3500,Z3500⟩⟩,⟨⟨Z774,(R (R Z5341 u90 90) u96 96),Z774,Z774⟩,⟨(R u107 (R u99 Z1799 99) 107),Z5984,(R u107 (R u99 Z1799 99) 107),(R u107 (R u99 Z1799 99) 107)⟩,⟨(R u99 Z2649 99),Z6885,(R u99 Z2649 99),(R u99 Z2649 99)⟩,⟨Z4199,Z7500,Z4199,Z4199⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4313,Z7559,(R u65 Z28 65)⟩,⟨(R u1 Z830 1),(R Z5368 u90 90),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R u99 Z1854 99),Z6052,(R u99 Z1854 99),(R u99 Z1854 99)⟩,⟨(R u56 Z2677 56),Z6911,(R u56 Z2677 56),(R u56 Z2677 56)⟩⟩,⟨⟨Z295,(R Z4680 u117 117),(R Z7722 u24 24),Z295⟩,⟨Z1103,Z5481,Z1103,Z1103⟩,⟨(R u71 Z2019 71),Z6342,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2956 121),Z7028,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u76 Z467 76),Z5000,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1378,(R Z5601 u96 96),Z1378,Z1378⟩,⟨(R (R Z2264 u12 12) u43 43),Z6594,(R (R Z2264 u12 12) u43 43),(R (R Z2264 u12 12) u43 43)⟩,⟨(R u126 Z3302 126),(R Z7184 u108 108),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),Z5256,(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨(R u99 (R u65 Z1689 65) 99),Z5738,(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,⟨(R Z2502 u108 108),Z6805,(R Z2502 u108 108),(R Z2502 u108 108)⟩,⟨Z3665,Z7389,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4380,(R Z7594 u28 28),(R u1 Z44 1)⟩,⟨(R u20 Z879 20),(R (R Z5399 u90 90) u117 117),(R u20 Z879 20),(R u20 Z879 20)⟩,⟨Z1898,Z6136,Z1898,Z1898⟩,⟨(R (R Z2717 u84 84) u120 120),Z6932,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨(R u71 Z322 71),Z4935,(R Z7747 u28 28),(R u71 Z322 71)⟩,⟨Z1127,(R Z5510 u96 96),Z1127,Z1127⟩,⟨Z2071,Z6404,Z2071,Z2071⟩,⟨(R u63 (R u57 Z3029 57) 63),Z7060,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u107 (R u76 Z526 76) 107),Z5040,(R u107 (R u76 Z526 76) 107),(R u107 (R u76 Z526 76) 107)⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),(R Z5633 u96 96),(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨Z2334,(R Z6694 u108 108),Z2334,Z2334⟩,⟨Z3375,(R (R Z7253 u28 28) u108 108),Z3375,Z3375⟩⟩,⟨⟨Z702,Z5292,Z702,Z702⟩,⟨Z1734,(R Z5779 u117 117),Z1734,Z1734⟩,⟨(R u121 Z2547 121),(R Z6838 u24 24),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3753,(R (R Z7434 u24 24) u28 28),Z3753,Z3753⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),(R Z4448 u96 96),(R (R Z7639 u24 24) u108 108),(R u20 Z160 20)⟩,⟨Z958,(R Z5427 u117 117),Z958,Z958⟩,⟨(R (R (R Z1950 u46 46) u54 54) u166 166),(R Z6196 u28 28),(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z1950 u46 46) u54 54) u166 166)⟩,⟨(R u56 Z2829 56),Z6965,(R u56 Z2829 56),(R u56 Z2829 56)⟩⟩,⟨⟨(R u71 Z362 71),Z4955,(R Z7787 u108 108),(R u71 Z362 71)⟩,⟨(R u71 Z1172 71),Z5534,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2119 121),Z6484,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3104,(R Z7091 u108 108),Z3104,Z3104⟩⟩,⟨⟨(R (R u76 Z595 76) u108 108),Z5208,(R (R u76 Z595 76) u108 108),(R (R u76 Z595 76) u108 108)⟩,⟨(R u126 Z1546 126),Z5665,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u126 Z2393 126),Z6726,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3427,Z7290,Z3427,Z3427⟩⟩,⟨⟨(R u71 Z739 71),(R Z5321 u90 90),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1756,Z5845,Z1756,Z1756⟩,⟨Z2607,Z6862,Z2607,Z2607⟩,⟨Z4083,Z7466,Z4083,Z4083⟩⟩⟩,⟨⟨⟨Z259,(R Z4575 u117 117),(R (R Z7692 u24 24) u28 28),Z259⟩,⟨Z1046,Z5449,Z1046,Z1046⟩,⟨Z1974,Z6276,Z1974,Z1974⟩,⟨(R (R (R u56 (R Z2903 u24 24) 56) u64 64) u184 184),(R Z6996 u28 28),(R (R (R u56 (R Z2903 u24 24) 56) u64 64) u184 184),(R (R (R u56 (R Z2903 u24 24) 56) u64 64) u184 184)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4975 u117 117),(R Z7813 u108 108),(R u65 Z421 65)⟩,⟨(R u121 Z1280 121),(R Z5568 u117 117),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2185 u108 108),(R Z6532 u24 24),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u126 Z3202 126),Z7146,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z635,Z5233,Z635,Z635⟩,⟨(R Z1600 u96 96),Z5696,(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨Z2454,Z6771,Z2454,Z2454⟩,⟨Z3517,(R Z7328 u108 108),Z3517,Z3517⟩⟩,⟨⟨(R Z783 u12 12),(R (R Z5346 u90 90) u96 96),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1818,(R Z5992 u28 28),Z1818,Z1818⟩,⟨(R u99 Z2656 99),Z6889,(R u99 Z2656 99),(R u99 Z2656 99)⟩,⟨Z4223,(R Z7517 u24 24),Z4223,Z4223⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40684 ok40684)
