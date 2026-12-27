import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s33208 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 11543863340) (lf 882780298453483528) (lf 155653)) (node (lf 95668988559498) (lf 1026904285038542872) (lf 95668988559498) (lf 95668988559498)) (node (lf 1745107) (lf 900819985864540214) (lf 1745107) (lf 1745107)) (node (lf 1693419988264583256) (lf 1103475376321282056) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 106507) (lf 136348502523956) (lf 104465953177622) (lf 106507)) (node (lf 3959873587) (lf 12885934144) (lf 3959873587) (lf 3959873587)) (node (lf 136904298930389) (lf 1035933474257109050) (lf 136904298930389) (lf 136904298930389)) (node (lf 3227913) (lf 134702925594646) (lf 3227913) (lf 3227913))) (node (node (lf 46732801155093) (lf 109958276907019) (lf 107763951239216) (lf 46732801155093)) (node (lf 864796144030826654) (lf 900814488306401324) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1585320401457348696) (lf 8265123235300205346880) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3440955) (lf 134702523793446) (lf 3440955) (lf 3440955))) (node (node (lf 4228112407) (lf 774702702281457688) (lf 4228112407) (lf 4228112407)) (node (lf 14564270277) (lf 1008906378532012084) (lf 14564270277) (lf 14564270277)) (node (lf 69826438324327) (lf 112158642618444) (lf 69826438324327) (lf 69826438324327)) (node (lf 3309935) (lf 134704670638150) (lf 3309935) (lf 3309935)))) (node (node (node (lf 1335431) (lf 15301927012) (lf 7010456379322219577356) (lf 1335431)) (node (lf 97318390243469) (lf 126455380754476) (lf 97318390243469) (lf 97318390243469)) (node (lf 48933972254741) (lf 864791191127326774) (lf 48933972254741) (lf 48933972254741)) (node (lf 1007725) (lf 16442785800) (lf 1007725) (lf 1007725))) (node (node (lf 112711552835717) (lf 1026920779659116598) (lf 11006148640) (lf 112711552835717)) (node (lf 11437512780695877238806) (lf 119860995244116) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 52232909840411) (lf 112157300195386) (lf 52232909840411) (lf 52232909840411)) (node (lf 3277077) (lf 1130496975293464602) (lf 3277077) (lf 3277077))) (node (node (lf 18143619768341) (lf 981901273039798283) (lf 15973417070) (lf 18143619768341)) (node (lf 1597507) (lf 8486367059599694495788) (lf 1597507) (lf 1597507)) (node (lf 15504023779) (lf 1116998269160849472) (lf 15504023779) (lf 15504023779)) (node (lf 3260743) (lf 134702523826218) (lf 3260743) (lf 3260743))) (node (node (lf 2886000675) (lf 1116976278525083672) (lf 2886000675) (lf 2886000675)) (node (lf 927853687049044106) (lf 954868679756480564) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 974947) (lf 1117009263874359380) (lf 974947) (lf 974947)) (node (lf 3375485) (lf 630578716099051528) (lf 3375485) (lf 3375485)))) (node (node (node (lf 2483200005) (lf 900814492534374444) (lf 7453340366678639755276) (lf 2483200005)) (node (lf 4228243495) (lf 1032244) (lf 4228243495) (lf 4228243495)) (node (lf 9003002017000365523092) (lf 9150503894947532996662) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 69826975227967) (lf 1103489670241091596) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 1433739) (lf 119855827861562) (lf 13556596768) (lf 1433739)) (node (lf 136352328261814) (lf 15033417824) (lf 136352328261814) (lf 136352328261814)) (node (lf 6510321755) (lf 123152416636986) (lf 6510321755) (lf 6510321755)) (node (lf 3293473) (lf 137999849668640) (lf 3293473) (lf 3293473))) (node (node (lf 118759605084308) (lf 123152416636939) (lf 130856380121176) (lf 118759605084308)) (node (lf 55531042086981) (lf 9150503889449974857772) (lf 55531042086981) (lf 55531042086981)) (node (lf 1099004218327990436) (lf 9150593976835685220424) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3424597) (lf 1103500667773452336) (lf 3424597) (lf 3424597))) (node (node (lf 55528357404677) (lf 1026904284635545624) (lf 55528357404677) (lf 55528357404677)) (node (lf 14832738445) (lf 954875276826345524) (lf 14832738445) (lf 14832738445)) (node (lf 2023651) (lf 9150612004428334268512) (lf 2023651) (lf 2023651)) (node (lf 116557292929035) (lf 765686706262425608) (lf 116557292929035) (lf 116557292929035)))) (node (node (node (lf 319495) (lf 105557411659787) (lf 855765297758978068) (lf 319495)) (node (lf 35737416605713) (lf 14630469690) (lf 35737416605713) (lf 35737416605713)) (node (lf 66526426865689) (lf 8486511180285328752694) (lf 66526426865689) (lf 66526426865689)) (node (lf 3219847) (lf 1103489670777962516) (lf 3219847) (lf 3219847))) (node (node (lf 11879456909) (lf 1008911876090232839) (lf 104464745218086) (lf 11879456909)) (node (lf 1564735) (lf 1008900880973856812) (lf 1564735) (lf 1564735)) (node (lf 1826911) (lf 900825485704495168) (lf 1826911) (lf 1826911)) (node (lf 3211569) (lf 138004682096672) (lf 3211569) (lf 3211569))) (node (node (lf 12684796045) (lf 136348771008632) (lf 12684796045) (lf 12684796045)) (node (lf 7822338331541218279556) (lf 1008900881645305900) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 59930564976683) (lf 954875279644983372) (lf 59930564976683) (lf 59930564976683)) (node (lf 3490145) (lf 138003608961118) (lf 3490145) (lf 3490145))) (node (node (lf 88859811120685952352403462) (lf 9150485864056349065240) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 15101190345) (lf 1035947767908483124) (lf 15101190345) (lf 15101190345)) (node (lf 2007269) (lf 138000118751274) (lf 2007269) (lf 2007269)) (node (lf 900803497418096664) (lf 6494001586253917896712) (lf 900803497418096664) (lf 900803497418096664))))) (node (node (node (node (lf 155659) (lf 12214919222) (lf 909801896486158344) (lf 155659)) (node (lf 59926672416811) (lf 83571340296216) (lf 59926672416811) (lf 59926672416811)) (node (lf 1794259) (lf 1008906378532044854) (lf 1794259) (lf 1794259)) (node (lf 136905775325369) (lf 138001058430984) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1155211) (lf 8456142859) (lf 122058139484182) (lf 1155211)) (node (lf 12282388643) (lf 123158724870216) (lf 12282388643) (lf 12282388643)) (node (lf 136904298930377) (lf 918844280247222330) (lf 136904298930377) (lf 136904298930377)) (node (lf 3195149) (lf 138002265882646) (lf 3195149) (lf 3195149))) (node (node (lf 14295408787) (lf 954875280517398604) (lf 909831590682116158) (lf 14295408787)) (node (lf 175926223028272) (lf 1008900880973905964) (lf 175926223028272) (lf 175926223028272)) (node (lf 15101321437) (lf 981890280339488832) (lf 15101321437) (lf 15101321437)) (node (lf 3244351) (lf 1103489671985922086) (lf 3244351) (lf 3244351))) (node (node (lf 14966841503) (lf 8486276976612030644248) (lf 14966841503) (lf 14966841503)) (node (lf 118760746287240) (lf 105557411708980) (lf 118760746287240) (lf 118760746287240)) (node (lf 13503516619794991923246) (lf 8486484175180238897236) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 3391859) (lf 2056262) (lf 3391859) (lf 3391859)))) (node (node (node (lf 1597579) (lf 1106026) (lf 792710503452639244) (lf 1597579)) (node (lf 792728653582860428) (lf 12214255668) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 102762974726246480931749908) (lf 7822320307239519846454) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 893021) (lf 134699569823756) (lf 893021) (lf 893021))) (node (node (lf 253969) (lf 1116992772206690358) (lf 11408850976) (lf 253969)) (node (lf 105015642841255) (lf 14227947604) (lf 105015642841255) (lf 105015642841255)) (node (lf 104576584825608357357895706) (lf 1008922871206674490) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3277079) (lf 1103486372645683226) (lf 3277079) (lf 3277079))) (node (node (lf 48930482233367) (lf 1117009264881107028) (lf 111063828348996) (lf 48930482233367)) (node (lf 5033746499) (lf 7822320301741961707564) (lf 5033746499) (lf 5033746499)) (node (lf 15504007331) (lf 918844282260521032) (lf 15504007331) (lf 15504007331)) (node (lf 3162443) (lf 138000118366250) (lf 3162443) (lf 3162443))) (node (node (lf 11476967587) (lf 7379517368183718068248) (lf 11476967587) (lf 11476967587)) (node (lf 1679437) (lf 1035933474257109044) (lf 1679437) (lf 1679437)) (node (lf 1007699) (lf 1008926170412744794) (lf 1007699) (lf 1007699)) (node (lf 3473789) (lf 7231754255613330292744) (lf 3473789) (lf 3473789)))) (node (node (node (lf 10000343173) (lf 981879286095626284) (lf 101165002047508) (lf 10000343173)) (node (lf 11879702695) (lf 112162400469046) (lf 11879702695) (lf 11879702695)) (node (lf 135254830153938) (lf 8412670160794827784246) (lf 135254830153938) (lf 135254830153938)) (node (lf 14093884496544902529086) (lf 1103500665357533196) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1695879) (lf 126453166161978) (lf 765702101304426532) (lf 1695879)) (node (lf 136352328261784) (lf 15301853284) (lf 136352328261784) (lf 136352328261784)) (node (lf 6510321741) (lf 125352782102586) (lf 6510321741) (lf 6510321741)) (node (lf 3227943) (lf 16443179040) (lf 3227943) (lf 3227943))) (node (node (lf 50031738740763) (lf 1035953267681312868) (lf 50031738740763) (lf 50031738740763)) (node (lf 117111747289283) (lf 8412670155297269645356) (lf 117111747289283) (lf 117111747289283)) (node (lf 13208400242012121219142) (lf 1026930674659786824) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3359067) (lf 1130534360165761072) (lf 3359067) (lf 3359067))) (node (node (lf 125905692565637) (lf 7822284261949826400280) (lf 125905692565637) (lf 125905692565637)) (node (lf 6375989323) (lf 1035940071326974004) (lf 6375989323) (lf 6375989323)) (node (lf 2056403) (lf 1117015860944126048) (lf 2056403) (lf 2056403)) (node (lf 10200743947) (lf 909801896485765128) (lf 10200743947) (lf 10200743947)))) (node (node (node (lf 1122313) (lf 112159514787892) (lf 111060607123476) (lf 1122313)) (node (lf 1369129474381430800) (lf 868410) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 66526426767385) (lf 1026920777712959542) (lf 66526426767385) (lf 66526426767385)) (node (lf 3285391) (lf 16845537300) (lf 3285391) (lf 3285391))) (node (node (lf 1450129) (lf 105560230330379) (lf 118758396592166) (lf 1450129)) (node (lf 69823350956087) (lf 1116987273641361452) (lf 69823350956087) (lf 69823350956087)) (node (lf 12913153249393756454942) (lf 8043699256020504772672) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3375413) (lf 1130500274499485732) (lf 3375413) (lf 3375413))) (node (node (lf 120958896783508) (lf 10201022488) (lf 120958896783508) (lf 120958896783508)) (node (lf 8412670172896167501956) (lf 1026915280154820652) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 109412288176133265261609034) (lf 9150566957436944203852) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3457381) (lf 138001460543550) (lf 3457381) (lf 3457381))) (node (node (lf 1035923583015338118) (lf 918817893981454360) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1679561) (lf 1026943867054456884) (lf 1679561) (lf 1679561)) (node (lf 8121147495) (lf 1130480481410842632) (lf 8121147495) (lf 8121147495)) (node (lf 1008889888475185176) (lf 91268592222216) (lf 1008889888475185176) (lf 1008889888475185176))))) (node (node (node (node (lf 77978150488493595035746308) (lf 12885426183) (lf 118756383326216) (lf 77978150488493595035746308)) (node (lf 59926672416805) (lf 11543199788) (lf 59926672416805) (lf 59926672416805)) (node (lf 14698569875) (lf 1116992771199549494) (lf 14698569875) (lf 14698569875)) (node (lf 9445854497302812229816) (lf 1130511267736879112) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 1155085) (lf 864791193073483830) (lf 13153894422) (lf 1155085)) (node (lf 11363716796102272647188) (lf 13422805064) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 9150593986187708924056) (lf 109958276907066) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 3162383) (lf 2007062) (lf 3162383) (lf 3162383))) (node (node (lf 14295408773) (lf 1035940073541779532) (lf 972885284000301124) (lf 14295408773)) (node (lf 106115691389105) (lf 1116987273641410604) (lf 106115691389105) (lf 106115691389105)) (node (lf 17248821465) (lf 9150593972437638709312) (lf 17248821465) (lf 17248821465)) (node (lf 3408193) (lf 1130514568285077542) (lf 3408193) (lf 3408193))) (node (node (lf 53328528744465) (lf 900803493190074392) (lf 53328528744465) (lf 53328528744465)) (node (lf 58829979639883) (lf 119852807700532) (lf 58829979639883) (lf 58829979639883)) (node (lf 131407076245678) (lf 8412724220483030745172) (lf 131407076245678) (lf 131407076245678)) (node (lf 3408249) (lf 16443326538) (lf 3408249) (lf 3408249)))) (node (node (node (lf 7158066364012550996100) (lf 16643981323) (lf 91268860657676) (lf 7158066364012550996100)) (node (lf 1433647) (lf 13690830900) (lf 1433647) (lf 1433647)) (node (lf 117112149942421) (lf 900819988146356278) (lf 117112149942421) (lf 117112149942421)) (node (lf 2056381) (lf 137998104789004) (lf 2056381) (lf 2056381))) (node (node (lf 385055) (lf 105557411708935) (lf 12348604448) (lf 385055)) (node (lf 1107986675685277862) (lf 125358956118106) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 122610245066907) (lf 116556688949306) (lf 122610245066907) (lf 122610245066907)) (node (lf 3162395) (lf 1130514567479771162) (lf 3162395) (lf 3162395))) (node (node (lf 48930482233353) (lf 1008926169741606923) (lf 130855037943876) (lf 48930482233353)) (node (lf 14161633475) (lf 9150485875051465343020) (lf 14161633475) (lf 14161633475)) (node (lf 13134604257418382426180) (lf 8412670170690432434248) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3375437) (lf 16845717546) (lf 3375437) (lf 3375437))) (node (node (lf 12013854883) (lf 8264961083723387158552) (lf 12013854883) (lf 12013854883)) (node (lf 100344827939107644646129676) (lf 918844280247222324) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 679987) (lf 1026940570264436826) (lf 679987) (lf 679987)) (node (lf 3383707) (lf 76974940848136) (lf 3383707) (lf 3383707)))) (node (node (node (lf 11074117765) (lf 94565113888779) (lf 972858889278324756) (lf 11074117765)) (node (lf 12819226795) (lf 125356540198966) (lf 12819226795) (lf 12819226795)) (node (lf 16510599384) (lf 954863185017077814) (lf 16510599384) (lf 16510599384)) (node (lf 17249018081) (lf 134700106776596) (lf 17249018081) (lf 17249018081))) (node (node (lf 7600842271574581133446) (lf 136347495383051) (lf 855785095276511268) (lf 7600842271574581133446)) (node (lf 32439015923739) (lf 1032298) (lf 32439015923739) (lf 32439015923739)) (node (lf 14832853197) (lf 136347495776314) (lf 14832853197) (lf 14832853197)) (node (lf 3162411) (lf 138001863180320) (lf 3162411) (lf 3162411))) (node (node (lf 10671579283) (lf 1117019160485757030) (lf 10671579283) (lf 10671579283)) (node (lf 125907840344261) (lf 8265123224305089069100) (lf 125907840344261) (lf 125907840344261)) (node (lf 130857387704486) (lf 109959619362888) (lf 130857387704486) (lf 130857387704486)) (node (lf 3490139) (lf 138001864130628) (lf 3490139) (lf 3490139))) (node (node (lf 1026915284114751620) (lf 864774698452910104) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 7449862223) (lf 981901273039798324) (lf 7449862223) (lf 7449862223)) (node (lf 1728691) (lf 1117018059967381604) (lf 1728691) (lf 1728691)) (node (lf 83571943833624) (lf 84671522357256) (lf 83571943833624) (lf 83571943833624)))) (node (node (node (lf 9740205143286557491204) (lf 119852807651335) (lf 12348293142) (lf 9740205143286557491204)) (node (lf 106114751766673) (lf 112163071557696) (lf 106114751766673) (lf 106114751766673)) (node (lf 14564368537) (lf 100064014712886) (lf 14564368537) (lf 14564368537)) (node (lf 3350935) (lf 16844587030) (lf 3350935) (lf 3350935))) (node (node (lf 5570207763) (lf 105562176995392) (lf 12349423658) (lf 5570207763)) (node (lf 96114251527134608856825886) (lf 7379517379178834346028) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 14967070927) (lf 918839884214009920) (lf 14967070927) (lf 14967070927)) (node (lf 3506485) (lf 134701180829732) (lf 3506485) (lf 3506485))) (node (node (lf 1302559) (lf 116558433779736) (lf 1302559) (lf 1302559)) (node (lf 98531217785703672605851654) (lf 9150620983040286703660) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 109412288176132714901618730) (lf 1008918473831350348) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (node (lf 3359083) (lf 16443228222) (lf 3359083) (lf 3359083))) (node (node (lf 58827831877675) (lf 8412670144302153367576) (lf 58827831877675) (lf 58827831877675)) (node (lf 15101141137) (lf 1117018059967332404) (lf 15101141137) (lf 15101141137)) (node (lf 7986798647) (lf 137997836271624) (lf 7986798647) (lf 7986798647)) (node (lf 1035911486239457304) (lf 7231916385199915925512) (lf 1035911486239457304) (lf 1035911486239457304))))) (node (node (node (node (lf 1335429) (lf 14228185172) (lf 101164465176588) (lf 1335429)) (node (lf 97318390292621) (lf 116559775957036) (lf 97318390292621) (lf 97318390292621)) (node (lf 51132995624981) (lf 7822284278442500816950) (lf 51132995624981) (lf 51132995624981)) (node (lf 1007723) (lf 1130514566271811592) (lf 1007723) (lf 1007723))) (node (node (lf 11611021453) (lf 954863185621057590) (lf 738675005982015514) (lf 11611021453)) (node (lf 34638307581975) (lf 125358016593996) (lf 34638307581975) (lf 34638307581975)) (node (lf 51133398278219) (lf 981896874993221690) (lf 51133398278219) (lf 51133398278219)) (node (lf 3293455) (lf 137999044313114) (lf 3293455) (lf 3293455))) (node (node (lf 10256524826167014998022) (lf 1117004866834595916) (lf 1507398) (lf 10256524826167014998022)) (node (lf 9445602264933595545776) (lf 7822284272944942678060) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 7181475939) (lf 9150620994035402981440) (lf 7181475939) (lf 7181475939)) (node (lf 3195205) (lf 16845684774) (lf 3195205) (lf 3195205))) (node (node (lf 10625756967207516225552) (lf 1008889885857579032) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 120410416455883) (lf 136347495383092) (lf 120410416455883) (lf 120410416455883)) (node (lf 2105521) (lf 1026937270387376212) (lf 2105521) (lf 2105521)) (node (lf 3506553) (lf 16443441240) (lf 3506553) (lf 3506553)))) (node (node (node (lf 4630585349) (lf 819749693805658123) (lf 855785093665898508) (lf 4630585349)) (node (lf 7449485359) (lf 15301640244) (lf 7449485359) (lf 7449485359)) (node (lf 121510330671253) (lf 8043699250522946633782) (lf 121510330671253) (lf 121510330671253)) (node (lf 2007261) (lf 1103478675124649996) (lf 2007261) (lf 2007261))) (node (node (lf 1302673) (lf 109955995090955) (lf 107756837699616) (lf 1302673)) (node (lf 136902151184567) (lf 125359358771296) (lf 136902151184567) (lf 136902151184567)) (node (lf 9224371956933029675162) (lf 1117012562409111610) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3178785) (lf 1130534358689366042) (lf 3178785) (lf 3178785))) (node (node (lf 119309428007061) (lf 1117012562409111563) (lf 14898937926) (lf 119309428007061)) (node (lf 55530236715075) (lf 8265060173910305767468) (lf 55530236715075) (lf 55530236715075)) (node (lf 13134604257418382180388) (lf 8412697192288196706376) (lf 13134604257418382180388) (lf 13134604257418382180388)) (node (lf 3277139) (lf 1130507971886301232) (lf 3277139) (lf 3277139))) (node (node (lf 1351717) (lf 864774695634288664) (lf 1351717) (lf 1351717)) (node (lf 13758980237) (lf 1026930672914726964) (lf 13758980237) (lf 13758980237)) (node (lf 2007267) (lf 119855224012890) (lf 2007267) (lf 2007267)) (node (lf 3539327) (lf 81372987424776) (lf 3539327) (lf 3539327)))) (node (node (node (lf 13221798021) (lf 94567329153068) (lf 93468420816916) (lf 13221798021)) (node (lf 16040583343) (lf 12885426234) (lf 16040583343) (lf 16040583343)) (node (lf 66526963769429) (lf 981884781439172662) (lf 66526963769429) (lf 66526963769429)) (node (lf 17248821441) (lf 134702523645972) (lf 17248821441) (lf 17248821441))) (node (node (lf 2214731785) (lf 900825487650652224) (lf 93469628776486) (lf 2214731785)) (node (lf 11585104749883086422042) (lf 900814488306352172) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1843421) (lf 7822320312737077985344) (lf 1843421) (lf 1843421)) (node (lf 3326251) (lf 138003205521440) (lf 3326251) (lf 3326251))) (node (node (lf 10403094669) (lf 136348770959466) (lf 10403094669) (lf 10403094669)) (node (lf 117111747289221) (lf 9150566939844758159404) (lf 117111747289221) (lf 117111747289221)) (node (lf 61030211084363) (lf 8412670172889455689804) (lf 61030211084363) (lf 61030211084363)) (node (lf 3342687) (lf 134704671424600) (lf 3342687) (lf 3342687))) (node (node (lf 10846928735012479320070) (lf 8043681219631762702360) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 14966972619) (lf 1117009263874179124) (lf 14966972619) (lf 14966972619)) (node (lf 958565) (lf 136347898544234) (lf 958565) (lf 958565)) (node (lf 83571943882776) (lf 972852292208558088) (lf 83571943882776) (lf 83571943882776)))) (node (node (node (lf 7379382255801213173892) (lf 125353386082356) (lf 11140382742) (lf 7379382255801213173892)) (node (lf 864788446912544912) (lf 125357211287616) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 16711885001) (lf 954868679756480570) (lf 16711885001) (lf 16711885001)) (node (lf 3547567) (lf 138000118136854) (lf 3547567) (lf 3547567))) (node (node (lf 14161240211) (lf 1008916276754251848) (lf 118758665027626) (lf 14161240211)) (node (lf 864796144030826654) (lf 8412535047308448284716) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 53332690051161) (lf 8412670166292385923136) (lf 53332690051161) (lf 53332690051161)) (node (lf 3424567) (lf 16443015204) (lf 3424567) (lf 3424567))) (node (node (lf 6375612447) (lf 126454038577176) (lf 6375612447) (lf 6375612447)) (node (lf 48933166964805) (lf 1116987274044571692) (lf 48933166964805) (lf 48933166964805)) (node (lf 7315693645) (lf 9150611993433217990732) (lf 7315693645) (lf 7315693645)) (node (lf 3506539) (lf 1103500669115629636) (lf 3506539) (lf 3506539))) (node (node (lf 90068884532267569981440010) (lf 8412724187497681911832) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1728595) (lf 136347495776308) (lf 1728595) (lf 1728595)) (node (lf 2023655) (lf 1103472077786349576) (lf 2023655) (lf 2023655)) (node (lf 83571339624459) (lf 101164197134344) (lf 83571339624459) (lf 83571339624459)))))) (node (node (node (node (node (lf 286725) (lf 1105972) (lf 7453367386077380771848) (lf 286725)) (node (lf 1417261) (lf 9150611964845915668504) (lf 1417261) (lf 1417261)) (node (lf 14698586323) (lf 918834384642457654) (lf 14698586323) (lf 14698586323)) (node (lf 206716307161204) (lf 1130496974085505032) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 221195) (lf 136347495333899) (lf 107764488110102) (lf 221195)) (node (lf 3691405347) (lf 112163608428616) (lf 3691405347) (lf 3691405347)) (node (lf 123709622493337) (lf 105560230330426) (lf 123709622493337) (lf 123709622493337)) (node (lf 3260681) (lf 138001460477974) (lf 3260681) (lf 3260681))) (node (node (lf 10182981044251920580612) (lf 1117002667811340360) (lf 909823886718713904) (lf 10182981044251920580612)) (node (lf 105015575691422) (lf 918828887084318764) (lf 105015575691422) (lf 105015575691422)) (node (lf 12986944728738600517664) (lf 8412697187890150195264) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3473723) (lf 138001058676774) (lf 3473723) (lf 3473723))) (node (node (lf 6375596055) (lf 7084324427007554584600) (lf 6375596055) (lf 6375596055)) (node (lf 13490495625) (lf 1026920777309929524) (lf 13490495625) (lf 13490495625)) (node (lf 69826438324303) (lf 1117004866230616140) (lf 69826438324303) (lf 69826438324303)) (node (lf 3342703) (lf 138003608223814) (lf 3342703) (lf 3342703)))) (node (node (node (lf 1597575) (lf 15301640203) (lf 7453178237092054122508) (lf 1597575)) (node (lf 103915728511117) (lf 11543593004) (lf 103915728511117) (lf 103915728511117)) (node (lf 102762974726248130400632900) (lf 9150449851752004452406) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1007709) (lf 16845438984) (lf 1007709) (lf 1007709))) (node (node (lf 13758734477) (lf 1026920777309929483) (lf 101166210138144) (lf 13758734477)) (node (lf 101717107957927) (lf 123159530176596) (lf 101717107957927) (lf 101717107957927)) (node (lf 50033349713947) (lf 1117004865827602490) (lf 50033349713947) (lf 50033349713947)) (node (lf 3162391) (lf 1130500273828397082) (lf 3162391) (lf 3162391))) (node (node (lf 13745439023113) (lf 1008922873824018516) (lf 12751257662) (lf 13745439023113)) (node (lf 4765294659) (lf 864785693569187884) (lf 4765294659) (lf 4765294659)) (node (lf 15369789635) (lf 7822338331533634011208) (lf 15369789635) (lf 15369789635)) (node (lf 3293511) (lf 138001058709546) (lf 3293511) (lf 3293511))) (node (node (lf 3422871587) (lf 83571339853848) (lf 3422871587) (lf 3422871587)) (node (lf 981897982156300426) (lf 981890277923356724) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 974931) (lf 116556689129556) (lf 974931) (lf 974931)) (node (lf 3391869) (lf 6124949611188743929864) (lf 3391869) (lf 3391869)))) (node (node (node (lf 4630683653) (lf 954857684640038923) (lf 107761535320076) (lf 4630683653)) (node (lf 7449468967) (lf 12214288438) (lf 7449468967) (lf 7449468967)) (node (lf 9003002018649834291348) (lf 918834387998048310) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 69826975096895) (lf 134699570216972) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 1695883) (lf 119852807700491) (lf 14496235552) (lf 1695883)) (node (lf 1116998273120780440) (lf 126459138850916) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 6241869909) (lf 1117015860944044090) (lf 6241869909) (lf 6241869909)) (node (lf 3260709) (lf 134701583253536) (lf 3260709) (lf 3260709))) (node (node (lf 972878684850651272) (lf 1117015860944044043) (lf 130856782774366) (lf 972878684850651272)) (node (lf 97926681079912863791333380) (lf 918828890439909420) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 134155788124324) (lf 1008916276150272072) (lf 134155788124324) (lf 134155788124324)) (node (lf 3473749) (lf 1130525564072607792) (lf 3473749) (lf 3473749))) (node (node (lf 55528894275589) (lf 83571339903000) (lf 55528894275589) (lf 55528894275589)) (node (lf 990904631520952460) (lf 981896874993221684) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 2023635) (lf 1026943868799320160) (lf 2023635) (lf 2023635)) (node (lf 123154362793995) (lf 101164196741128) (lf 123154362793995) (lf 123154362793995)))) (node (node (node (lf 581639) (lf 109960223064116) (lf 882786895523250196) (lf 581639)) (node (lf 11215908654132681342992) (lf 15033172026) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 66526963769417) (lf 1008906379203444790) (lf 66526963769417) (lf 66526963769417)) (node (lf 3227907) (lf 1130514567077117972) (lf 3227907) (lf 3227907))) (node (node (lf 1187981) (lf 1008911876090232843) (lf 107763280150566) (lf 1187981)) (node (lf 35738356244535) (lf 1026915279751774252) (lf 35738356244535) (lf 35738356244535)) (node (lf 69825498701915) (lf 9150485886046581620800) (lf 69825498701915) (lf 69825498701915)) (node (lf 3244337) (lf 1103473179177041956) (lf 3244337) (lf 3244337))) (node (node (lf 14832279693) (lf 94568200896536) (lf 14832279693) (lf 14832279693)) (node (lf 8412634141899923931268) (lf 9150593961442522431532) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 61030076801099) (lf 8265123241897275113548) (lf 61030076801099) (lf 61030076801099)) (node (lf 3514795) (lf 2007224) (lf 3514795) (lf 3514795))) (node (node (lf 127005875298467) (lf 900803496814116888) (lf 127005875298467) (lf 127005875298467)) (node (lf 1695945) (lf 119853881704500) (lf 1695945) (lf 1695945)) (node (lf 2007253) (lf 138000521404464) (lf 2007253) (lf 2007253)) (node (lf 954846692946640920) (lf 7231871349203642138632) (lf 954846692946640920) (lf 954846692946640920))))) (node (node (node (node (lf 286739) (lf 1105978) (lf 972852292208869384) (lf 286739)) (node (lf 24741897609229) (lf 1116976278928293912) (lf 24741897609229) (lf 24741897609229)) (node (lf 1728707) (lf 1026920777309962294) (lf 1728707) (lf 1728707)) (node (lf 141303956054201) (lf 1103486371437723656) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 1269899) (lf 9329164340) (lf 1507350) (lf 1269899)) (node (lf 12282388627) (lf 125357748158536) (lf 12282388627) (lf 12282388627)) (node (lf 123709622395033) (lf 954873077803057210) (lf 123709622395033) (lf 123709622395033)) (node (lf 3244301) (lf 134704670638102) (lf 3244301) (lf 3244301))) (node (node (lf 10268876933) (lf 981896874993221643) (lf 972881985465417790) (lf 10268876933)) (node (lf 175926223028256) (lf 1026915279751823404) (lf 175926223028256) (lf 175926223028256)) (node (lf 15101321433) (lf 8412724209487914467392) (lf 15101321433) (lf 15101321433)) (node (lf 3277119) (lf 134701315047462) (lf 3277119) (lf 3277119))) (node (node (lf 122058542669978) (lf 774702707247513624) (lf 122058542669978) (lf 122058542669978)) (node (lf 1663051) (lf 109955995090996) (lf 1663051) (lf 1663051)) (node (lf 13503584176538449985582) (lf 981901274113589332) (lf 13503584176538449985582) (lf 13503584176538449985582)) (node (lf 3424627) (lf 138004682096710) (lf 3424627) (lf 3424627)))) (node (node (node (lf 1335443) (lf 868363) (lf 9395503116) (lf 1335443)) (node (lf 846773498580123788) (lf 475188) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 102762974726248130400518164) (lf 8043681236124437119030) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1711434936395595868) (lf 137998104707084) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 385041) (lf 1116992772475125814) (lf 11811553312) (lf 385041)) (node (lf 855785096552530086) (lf 136353669906516) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 104576584816600607743361050) (lf 1026937269984591930) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3293463) (lf 1130507970409906202) (lf 3293463) (lf 3293463))) (node (node (lf 48929945346057) (lf 1117009265149542484) (lf 8191327254005001420868) (lf 48929945346057)) (node (lf 13624713411) (lf 8043681230626878980140) (lf 13624713411) (lf 13624713411)) (node (lf 1035953273856082082) (lf 9150503904843137646664) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3195211) (lf 1130514568553513002) (lf 3195211) (lf 3195211))) (node (node (lf 12013838499) (lf 7527091320773662916632) (lf 12013838499) (lf 12013838499)) (node (lf 51132458688581) (lf 105560230330420) (lf 51132458688581) (lf 51132458688581)) (node (lf 1007667) (lf 9150593986731289870426) (lf 1007667) (lf 1007667)) (node (lf 3506557) (lf 630578719320277000) (lf 3506557) (lf 3506557)))) (node (node (node (lf 11074084997) (lf 1008900883859898412) (lf 972858889278242836) (lf 11074084997)) (node (lf 12819243183) (lf 116560447045686) (lf 12819243183) (lf 12819243183)) (node (lf 14899937490) (lf 8486457137089800208438) (lf 14899937490) (lf 14899937490)) (node (lf 14093884496544902398014) (lf 16442818572) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1433759) (lf 7114014731) (lf 93469494558756) (lf 1433759)) (node (lf 34638576115755) (lf 136354877866086) (lf 34638576115755) (lf 34638576115755)) (node (lf 6241820749) (lf 126450951569466) (lf 6241820749) (lf 6241820749)) (node (lf 3260711) (lf 16845832224) (lf 3260711) (lf 3260711))) (node (node (lf 50031738707987) (lf 1117018060974129252) (lf 50031738707987) (lf 50031738707987)) (node (lf 125907840311491) (lf 954857686116761644) (lf 125907840311491) (lf 125907840311491)) (node (lf 13208400242012121219110) (lf 9150620998433449492552) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3391835) (lf 134702926594110) (lf 3391835) (lf 3391835))) (node (node (lf 94569074278532) (lf 8043645190834743672856) (lf 94569074278532) (lf 94569074278532)) (node (lf 7449731147) (lf 112157300195380) (lf 7449731147) (lf 7449731147)) (node (lf 2056371) (lf 123153758896224) (lf 2056371) (lf 2056371)) (node (lf 10201686040) (lf 972852292208476168) (lf 10201686040) (lf 10201686040)))) (node (node (node (lf 9739988966106397196292) (lf 116553870114823) (lf 118757188632596) (lf 9739988966106397196292)) (node (lf 106114751783085) (lf 16643981370) (lf 106114751783085) (lf 106114751783085)) (node (lf 15101272277) (lf 1026920779055136822) (lf 15101272277) (lf 15101272277)) (node (lf 3293443) (lf 134700509380630) (lf 3293443) (lf 3293443))) (node (node (lf 1204243) (lf 105562445267008) (lf 122056931524646) (lf 1204243)) (node (lf 69823216705591) (lf 94566456131628) (lf 69823216705591) (lf 69823216705591)) (node (lf 15101321435) (lf 8265060184905422045248) (lf 15101321435) (lf 15101321435)) (node (lf 3391797) (lf 134702523777060) (lf 3391797) (lf 3391797))) (node (node (lf 120958896783500) (lf 105563317338136) (lf 120958896783500) (lf 120958896783500)) (node (lf 56629748359235) (lf 9150611975841031946284) (lf 56629748359235) (lf 56629748359235)) (node (lf 109412288176133265261609002) (lf 981896877409255500) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3506533) (lf 909831586185822270) (lf 3506533) (lf 3506533))) (node (node (lf 1035927981061849222) (lf 9150503878454858579992) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1843405) (lf 1035951066443415604) (lf 1843405) (lf 1843405)) (node (lf 8121147447) (lf 1103463281693196296) (lf 8121147447) (lf 8121147447)) (node (lf 1008889885857349643) (lf 765686708141637640) (lf 1008889885857349643) (lf 1008889885857349643))))) (node (node (node (node (lf 1106053) (lf 12885426187) (lf 122054918258696) (lf 1106053)) (node (lf 11068532859376786292772) (lf 105564659515436) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 1744981) (lf 100064014319670) (lf 1744981) (lf 1744981)) (node (lf 1153058410180837560) (lf 134699301781512) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 9887652990688889487364) (lf 864791188308672523) (lf 573462) (lf 9887652990688889487364)) (node (lf 1387172460461588500) (lf 116561923440716) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 1794139) (lf 1117002666804314170) (lf 1794139) (lf 1794139)) (node (lf 3211535) (lf 2056214) (lf 3211535) (lf 3211535))) (node (node (lf 954846693886673028) (lf 1035940073810214988) (lf 999906881764573252) (lf 954846693886673028)) (node (lf 141300197744825) (lf 94566456180780) (lf 141300197744825) (lf 141300197744825)) (node (lf 1153045214564942040) (lf 1008911878103760960) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3440961) (lf 1103500667102363686) (lf 3440961) (lf 3440961))) (node (node (lf 53330676293657) (lf 918817891967991832) (lf 53330676293657) (lf 53330676293657)) (node (lf 99739700883462732043010058) (lf 123151745237044) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2105583) (lf 1008922871877861460) (lf 2105583) (lf 2105583)) (node (lf 3424633) (lf 16845979722) (lf 3424633) (lf 3424633)))) (node (node (node (lf 872488965) (lf 16644137080) (lf 7010528436916257636364) (lf 872488965)) (node (lf 3288719403) (lf 14227767348) (lf 3288719403) (lf 3288719403)) (node (lf 121510599237829) (lf 9150485880549023481910) (lf 121510599237829) (lf 121510599237829)) (node (lf 2105589) (lf 1103472078054785036) (lf 2105589) (lf 2105589))) (node (node (lf 81605370723245044590002182) (lf 105562176487482) (lf 118759604551712) (lf 81605370723245044590002182)) (node (lf 1107989974287311014) (lf 14630600794) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 122610245001371) (lf 1008926169741606970) (lf 122610245001371) (lf 122610245001371)) (node (lf 3195163) (lf 1103500666297057306) (lf 3195163) (lf 3195163))) (node (node (lf 10330573015638421438472) (lf 1008926172627337306) (lf 13556596806) (lf 10330573015638421438472)) (node (lf 15235375299) (lf 900814491930394668) (lf 15235375299) (lf 15235375299)) (node (lf 13134604257418382426148) (lf 954873079279550536) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3391821) (lf 1130534359763107882) (lf 3391821) (lf 3391821))) (node (node (lf 15235080355) (lf 8412535036313332006936) (lf 15235080355) (lf 15235080355)) (node (lf 12249124504285601103884) (lf 954873077803057204) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 111830139851395718072385586) (lf 1035947768177016922) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (node (lf 3408255) (lf 828743704423596040) (lf 3408255) (lf 3408255)))) (node (node (node (lf 13221601413) (lf 94567328989228) (lf 9932374036) (lf 13221601413)) (node (lf 16040452267) (lf 12214681654) (lf 16040452267) (lf 16040452267)) (node (lf 16510599378) (lf 8265123229802647207990) (lf 16510599378) (lf 16510599378)) (node (lf 17249018049) (lf 137998641659924) (lf 17249018049) (lf 17249018049))) (node (node (lf 1140957193) (lf 136348770959418) (lf 12349374500) (lf 1140957193)) (node (lf 11585104751532957909034) (lf 16644030584) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1810651) (lf 8456585274) (lf 1810651) (lf 1810651)) (node (lf 3195179) (lf 16844898336) (lf 3195179) (lf 3195179))) (node (node (lf 14698143899) (lf 126452897923174) (lf 14698143899) (lf 14698143899)) (node (lf 125908377215173) (lf 8412697176895033917484) (lf 125908377215173) (lf 125908377215173)) (node (lf 135255434215590) (lf 1117002667207360584) (lf 135255434215590) (lf 135255434215590)) (node (lf 3539291) (lf 16845832262) (lf 3539291) (lf 3539291))) (node (node (lf 125355869642884) (lf 864774699795087384) (lf 125355869642884) (lf 125355869642884)) (node (lf 1695947) (lf 1008922871206674484) (lf 1695947) (lf 1695947)) (node (lf 9224480056518695862450) (lf 125352782151780) (lf 9224480056518695862450) (lf 9224480056518695862450)) (node (lf 83572212269080) (lf 101164196823048) (lf 83572212269080) (lf 83572212269080)))) (node (node (node (lf 9740205143287027277830) (lf 119852807651339) (lf 118753161642006) (lf 9740205143287027277830)) (node (lf 12953460909) (lf 116561118134336) (lf 12953460909) (lf 12953460909)) (node (lf 15101272265) (lf 1116992771602710582) (lf 15101272265) (lf 15101272265)) (node (lf 3416479) (lf 137999715434518) (lf 3416479) (lf 3416479))) (node (node (lf 1812127763) (lf 105561572507659) (lf 104465013653546) (lf 1812127763)) (node (lf 96114251527134608588390430) (lf 7527091331768779194412) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 14967070879) (lf 9150503900445091135552) (lf 14967070879) (lf 14967070879)) (node (lf 3522869) (lf 137999715713060) (lf 3522869) (lf 3522869))) (node (node (lf 2214846491) (lf 119856968712216) (lf 2214846491) (lf 2214846491)) (node (lf 12027736546106405347334) (lf 1035922480751755308) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 7315742821) (lf 9150593979034708475980) (lf 7315742821) (lf 7315742821)) (node (lf 3391851) (lf 16845881406) (lf 3391851) (lf 3391851))) (node (node (lf 58827026554915) (lf 954846691000483864) (lf 58827026554915) (lf 58827026554915)) (node (lf 1646737) (lf 125352782102580) (lf 1646737) (lf 1646737)) (node (lf 16712130791) (lf 1130488177992351752) (lf 16712130791) (lf 16712130791)) (node (lf 83571944275992) (lf 7453277314084833198088) (lf 83571944275992) (lf 83571944275992))))) (node (node (node (node (lf 1597573) (lf 15033491552) (lf 76970511745036) (lf 1597573)) (node (lf 95119232770189) (lf 119858310889516) (lf 95119232770189) (lf 95119232770189)) (node (lf 46734814781461) (lf 8043645207327418089526) (lf 46734814781461) (lf 46734814781461)) (node (lf 1007707) (lf 1103500665089097736) (lf 1007707) (lf 1007707))) (node (node (lf 13758505101) (lf 954863185889493046) (lf 909828290133966874) (lf 13758505101)) (node (lf 65425170161687) (lf 13691076684) (lf 65425170161687) (lf 65425170161687)) (node (lf 51133398278171) (lf 1008918473160097850) (lf 51133398278171) (lf 51133398278171)) (node (lf 3326223) (lf 1130493676758532122) (lf 3326223) (lf 3326223))) (node (node (lf 10256632915856673923078) (lf 1117004867103031372) (lf 972888582535184458) (lf 10256632915856673923078)) (node (lf 1153027620231151800) (lf 8043645201829859950636) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7181492323) (lf 1035933475868033088) (lf 7181492323) (lf 7181492323)) (node (lf 3162439) (lf 1130534359494672422) (lf 3162439) (lf 3162439))) (node (node (lf 1335331) (lf 1026904284635496472) (lf 1335331) (lf 1335331)) (node (lf 120410282221763) (lf 8456192052) (lf 120410282221763) (lf 120410282221763)) (node (lf 17181819056) (lf 9150611997831264501844) (lf 17181819056) (lf 17181819056)) (node (lf 3539321) (lf 1130534363252768862) (lf 3539321) (lf 3539321)))) (node (node (node (lf 1409392645) (lf 819749699509993516) (lf 909828289194442764) (lf 1409392645)) (node (lf 3154468903) (lf 15435874356) (lf 3154468903) (lf 3154468903)) (node (lf 9003002018649834406084) (lf 8265060179407863906358) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2007229) (lf 1130500272888872972) (lf 2007229) (lf 2007229))) (node (node (lf 1433745) (lf 112155286781963) (lf 999906875724562464) (lf 1433745)) (node (lf 136901614297241) (lf 126458870415456) (lf 136901614297241) (lf 136901614297241)) (node (lf 9224371956933029609626) (lf 119855223881786) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3211553) (lf 134701180551200) (lf 3211553) (lf 3211553))) (node (node (lf 119309428007049) (lf 1117012563684425818) (lf 15972810822) (lf 119309428007049)) (node (lf 46734412161093) (lf 8412634126500250615852) (lf 46734412161093) (lf 46734412161093)) (node (lf 125909316706469) (lf 981894678385999944) (lf 125909316706469) (lf 125909316706469)) (node (lf 3342675) (lf 134701986136112) (lf 3342675) (lf 3342675))) (node (node (lf 55528357404707) (lf 900803493190123544) (lf 55528357404707) (lf 55528357404707)) (node (lf 112713566560397) (lf 109958276907060) (lf 112713566560397) (lf 112713566560397)) (node (lf 2007251) (lf 1117012562812010586) (lf 2007251) (lf 2007251)) (node (lf 83571943604235) (lf 693629111150755848) (lf 83571943604235) (lf 83571943604235)))) (node (node (node (lf 1105927) (lf 100064618266676) (lf 96766955749396) (lf 1105927)) (node (lf 8781505959783715651750) (lf 13422362682) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 53332287332377) (lf 9150566945342316298294) (lf 53332287332377) (lf 53332287332377)) (node (lf 3162371) (lf 138001058529300) (lf 3162371) (lf 3162371))) (node (node (lf 3288473609) (lf 954868683179196480) (lf 792724798580326438) (lf 3288473609)) (node (lf 12953559213) (lf 918828887084269612) (lf 12953559213) (lf 12953559213)) (node (lf 14832804045) (lf 8043681241621995257920) (lf 14832804045) (lf 14832804045)) (node (lf 3440941) (lf 138003608223776) (lf 3440941) (lf 3440941))) (node (node (lf 12684845205) (lf 8456585227) (lf 12684845205) (lf 12684845205)) (node (lf 125907840311429) (lf 981879285223211052) (lf 125907840311429) (lf 125907840311429)) (node (lf 61030211084331) (lf 8486457149184428113996) (lf 61030211084331) (lf 61030211084331)) (node (lf 3375457) (lf 118759604838488) (lf 3375457) (lf 3375457))) (node (node (lf 10847144907794593103878) (lf 8265042148516679974936) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 16040714443) (lf 116556688949300) (lf 16040714443) (lf 16040714443)) (node (lf 958549) (lf 137997837049864) (lf 958549) (lf 958549)) (node (lf 83566776221707) (lf 9127067656) (lf 83566776221707) (lf 83566776221707)))) (node (node (node (lf 900799099506311300) (lf 125351036878859) (lf 11408850966) (lf 900799099506311300)) (node (lf 3691421747) (lf 126456722931776) (lf 3691421747) (lf 3691421747)) (node (lf 14564270233) (lf 981890277923356730) (lf 14564270233) (lf 14564270233)) (node (lf 3383707) (lf 138000520839190) (lf 3383707) (lf 3383707))) (node (node (lf 945853788618653843) (lf 1026930675263766600) (lf 855785096081817648) (lf 945853788618653843)) (node (lf 105565935550638) (lf 819749697295401004) (lf 105565935550638) (lf 105565935550638)) (node (lf 53332690051105) (lf 954868681233039424) (lf 53332690051105) (lf 53332690051105)) (node (lf 3522871) (lf 1103512761596231716) (lf 3522871) (lf 3522871))) (node (node (lf 2080595991) (lf 10201415704) (lf 2080595991) (lf 2080595991)) (node (lf 40136939708425) (lf 900819985864507444) (lf 40136939708425) (lf 40136939708425)) (node (lf 7315693613) (lf 1026932873683042380) (lf 7315693613) (lf 7315693613)) (node (lf 3539307) (lf 13154295876) (lf 3539307) (lf 3539307))) (node (node (lf 783720904639398026) (lf 1008889886529028120) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 6107603027) (lf 8456585268) (lf 6107603027) (lf 6107603027)) (node (lf 16577781943) (lf 1130493675550572552) (lf 16577781943) (lf 16577781943)) (node (lf 11543085063) (lf 12349145096) (lf 11543085063) (lf 11543085063)))))) (node (node (node (node (node (lf 548869) (lf 425995) (lf 8191237149027105013768) (lf 548869)) (node (lf 26941055131685) (lf 1026904286380720152) (lf 26941055131685) (lf 26941055131685)) (node (lf 14295916739) (lf 954863182198292534) (lf 14295916739) (lf 14295916739)) (node (lf 1693419988264583256) (lf 1130500272620437512) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 352267) (lf 136348770959412) (lf 12348604438) (lf 352267)) (node (lf 3959840803) (lf 116561655005256) (lf 3959840803) (lf 3959840803)) (node (lf 136903762026697) (lf 1116998268757737530) (lf 136903762026697) (lf 136903762026697)) (node (lf 3293449) (lf 138001863180310) (lf 3293449) (lf 3293449))) (node (node (lf 10268876947) (lf 109960223506504) (lf 11811733552) (lf 10268876947)) (node (lf 1581121) (lf 954857684640153644) (lf 1581121) (lf 1581121)) (node (lf 1585320401457315872) (lf 981890278997311552) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3506491) (lf 1103486373450989606) (lf 3506491) (lf 3506491))) (node (node (lf 12819095707) (lf 7379472332187444281368) (lf 12819095707) (lf 12819095707)) (node (lf 119310502109321) (lf 1116992771199516724) (lf 119310502109321) (lf 119310502109321)) (node (lf 69826438291535) (lf 8265123246295321624660) (lf 69826438291535) (lf 69826438291535)) (node (lf 3482023) (lf 958534) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1204363) (lf 15435874315) (lf 8191048000041778364428) (lf 1204363)) (node (lf 103915460010125) (lf 136350985551916) (lf 103915460010125) (lf 103915460010125)) (node (lf 102762974726248130400632852) (lf 864791192469504054) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 958573) (lf 1103512759717183496) (lf 958573) (lf 958573))) (node (node (lf 7527046280383705464964) (lf 1035927978913873974) (lf 972868784883023904) (lf 7527046280383705464964)) (node (lf 105015777091751) (lf 125358553464916) (lf 105015777091751) (lf 105015777091751)) (node (lf 104576584825608357357961290) (lf 112158642372666) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3211543) (lf 134702523695130) (lf 3211543) (lf 3211543))) (node (node (lf 48929945346069) (lf 1035944471588290644) (lf 111063425695806) (lf 48929945346069)) (node (lf 5033730115) (lf 9150449846254446313516) (lf 5033730115) (lf 5033730115)) (node (lf 15369789603) (lf 8043699260418551283784) (lf 15369789603) (lf 15369789603)) (node (lf 3342663) (lf 1130507971483648042) (lf 3342663) (lf 3342663))) (node (node (lf 6644097059) (lf 819738698957897752) (lf 6644097059) (lf 6644097059)) (node (lf 981896882577490058) (lf 1008911876090232884) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 974899) (lf 1117009264277127252) (lf 974899) (lf 974899)) (node (lf 3416479) (lf 6272523563778688778248) (lf 3416479) (lf 3416479)))) (node (node (node (lf 4630814725) (lf 954857688331354156) (lf 9395814412) (lf 4630814725)) (node (lf 7449600047) (lf 105565330604086) (lf 7449600047) (lf 7449600047)) (node (lf 14967054547) (lf 8043735279319965663286) (lf 14967054547) (lf 14967054547)) (node (lf 69826438225983) (lf 137998105100300) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1302663) (lf 119856096297018) (lf 14898937888) (lf 1302663)) (node (lf 136351858475160) (lf 15301689444) (lf 136351858475160) (lf 136351858475160)) (node (lf 6241869901) (lf 123153758814266) (lf 6241869901) (lf 6241869901)) (node (lf 3309861) (lf 138000118136864) (lf 3309861) (lf 3309861))) (node (node (lf 118759605084296) (lf 1117015862219309152) (lf 118759605084296) (lf 118759605084296)) (node (lf 117111478853827) (lf 8043735273822407524396) (lf 117111478853827) (lf 117111478853827)) (node (lf 1892455) (lf 1026930673317609544) (lf 1892455) (lf 1892455)) (node (lf 3490133) (lf 16443113520) (lf 3490133) (lf 3490133))) (node (node (lf 10773348923200854310916) (lf 7379562404179991855128) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1695823) (lf 1008918473160097844) (lf 1695823) (lf 1695823)) (node (lf 2023603) (lf 9150621011627589025888) (lf 2023603) (lf 2023603)) (node (lf 126452897726475) (lf 882780298318888968) (lf 126452897726475) (lf 126452897726475)))) (node (node (node (lf 1122439) (lf 112155286732807) (lf 107762072190996) (lf 1122439)) (node (lf 1369121227842879504) (lf 15301640250) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 53332287234073) (lf 9150593966940080570422) (lf 53332287234073) (lf 53332287234073)) (node (lf 3252619) (lf 1130522263658627092) (lf 3252619) (lf 3252619))) (node (node (lf 11879456905) (lf 1026926274868150283) (lf 11140644902) (lf 11879456905)) (node (lf 35738356244527) (lf 1035922479140732972) (lf 35738356244527) (lf 35738356244527)) (node (lf 69825498701903) (lf 900825487046672448) (lf 69825498701903) (lf 69825498701903)) (node (lf 3260721) (lf 1103475378200330276) (lf 3260721) (lf 3260721))) (node (node (lf 103364428988556) (lf 10200973336) (lf 103364428988556) (lf 103364428988556)) (node (lf 8412670170696942895236) (lf 1008900882987483180) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 61030076604459) (lf 8412697194487219961932) (lf 61030076604459) (lf 61030076604459)) (node (lf 3391845) (lf 2056376) (lf 3391845) (lf 3391845))) (node (node (lf 127005875364007) (lf 7822338305145354944536) (lf 127005875364007) (lf 127005875364007)) (node (lf 1843407) (lf 1117012562409111604) (lf 1843407) (lf 1843407)) (node (lf 2023543) (lf 16443179131) (lf 2023543) (lf 2023543)) (node (lf 981868290710913048) (lf 747672309632122888) (lf 981868290710913048) (lf 981868290710913048))))) (node (node (node (node (lf 548883) (lf 475147) (lf 9127378952) (lf 548883)) (node (lf 59926403964965) (lf 11543150636) (lf 59926403964965) (lf 59926403964965)) (node (lf 1728659) (lf 1035927976698921014) (lf 1728659) (lf 1728659)) (node (lf 1153058410315284696) (lf 1130507969201946632) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 1400971) (lf 100064618299446) (lf 107756837699606) (lf 1400971)) (node (lf 1387172460461703204) (lf 13422641224) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 136904298930329) (lf 1008916274136809530) (lf 136904298930329) (lf 136904298930329)) (node (lf 3260685) (lf 138003205521430) (lf 3260685) (lf 3260685))) (node (node (lf 14295441557) (lf 981896878281670732) (lf 12752191550) (lf 14295441557)) (node (lf 1441187619047604256) (lf 1035922479140782124) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 17248821471) (lf 8486511185782886891584) (lf 17248821471) (lf 17248821471)) (node (lf 3350935) (lf 137999849930790) (lf 3350935) (lf 3350935))) (node (node (lf 35736342749209) (lf 819738698689445912) (lf 35736342749209) (lf 35736342749209)) (node (lf 50032947060803) (lf 112155286782004) (lf 50032947060803) (lf 50032947060803)) (node (lf 16040911055) (lf 9150566961834990714964) (lf 16040911055) (lf 16040911055)) (node (lf 3252619) (lf 1130522267282505802) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1597587) (lf 1138794) (lf 90169349013516) (lf 1597587)) (node (lf 846771849111306380) (lf 12885426228) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 119311307530437) (lf 8265042165009354391606) (lf 119311307530437) (lf 119311307530437)) (node (lf 2105595) (lf 1130488178260787212) (lf 2105595) (lf 2105595))) (node (node (lf 647185) (lf 100064618856502) (lf 104465953177632) (lf 647185)) (node (lf 9076653869361651925158) (lf 14228111444) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 104576584825607806998102042) (lf 116555346772026) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3326231) (lf 1130511268944838682) (lf 3326231) (lf 3326231))) (node (node (lf 18143619751945) (lf 116557293273172) (lf 118760409858116) (lf 18143619751945)) (node (lf 14161584323) (lf 8265042159511796252716) (lf 14161584323) (lf 14161584323)) (node (lf 1876069) (lf 918844283602698312) (lf 1876069) (lf 1876069)) (node (lf 3260747) (lf 1130525563669954602) (lf 3260747) (lf 3260747))) (node (node (lf 15235063971) (lf 7822239225953552613400) (lf 15235063971) (lf 15235063971)) (node (lf 42336231399437) (lf 1116998268757737524) (lf 42336231399437) (lf 42336231399437)) (node (lf 811091) (lf 1008926171754922074) (lf 811091) (lf 811091)) (node (lf 3539325) (lf 7453115184498247565320) (lf 3539325) (lf 3539325)))) (node (node (node (lf 13221568645) (lf 1035922481624170540) (lf 9932292116) (lf 13221568645)) (node (lf 16040468655) (lf 119858981978166) (lf 16040468655) (lf 16040468655)) (node (lf 135254830153938) (lf 954863183674900534) (lf 135254830153938) (lf 135254830153938)) (node (lf 14093884496544365527102) (lf 16845471756) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 1695903) (lf 9329000506) (lf 792723699068698660) (lf 1695903)) (node (lf 34638576115739) (lf 15436071014) (lf 34638576115739) (lf 34638576115739)) (node (lf 15101305051) (lf 1117019159478976570) (lf 15101305051) (lf 15101305051)) (node (lf 3309863) (lf 134702925594656) (lf 3309863) (lf 3309863))) (node (node (lf 10404224882845061103626) (lf 1117018059967332363) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 125908377182403) (lf 9150539918246993887276) (lf 125908377182403) (lf 125908377182403)) (node (lf 135255904018658) (lf 1035937873914544200) (lf 135255904018658) (lf 135255904018658)) (node (lf 3440987) (lf 138001461477438) (lf 3440987) (lf 3440987))) (node (node (lf 125355869642914) (lf 8265006119719660945432) (lf 125355869642914) (lf 125355869642914)) (node (lf 6375989319) (lf 1117004865827602484) (lf 6375989319) (lf 6375989319)) (node (lf 1859795) (lf 1117015861346893920) (lf 1859795) (lf 1859795)) (node (lf 774702701744422923) (lf 9126985736) (lf 774702701744422923) (lf 774702701744422923)))) (node (node (node (lf 79791760533807327459983364) (lf 116553870114827) (lf 122055723565076) (lf 79791760533807327459983364)) (node (lf 11879702701) (lf 1032250) (lf 11879702701) (lf 11879702701)) (node (lf 14564368585) (lf 1035927976967716918) (lf 14564368585) (lf 14564368585)) (node (lf 3318163) (lf 137999044263958) (lf 3318163) (lf 3318163))) (node (node (lf 1543675923) (lf 1116998269764829248) (lf 96768432144426) (lf 1543675923)) (node (lf 69823216672815) (lf 819749694074175532) (lf 69823216672815) (lf 69823216672815)) (node (lf 15101321423) (lf 8412634137495366893632) (lf 15101321423) (lf 15101321423)) (node (lf 3424565) (lf 1103486373316771876) (lf 3424565) (lf 3424565))) (node (node (lf 990895282450497676) (lf 109961363914776) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 56630151028807) (lf 1026915281496997932) (lf 56630151028807) (lf 56630151028807)) (node (lf 109412288176133265261412394) (lf 8412724216084984234060) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3539301) (lf 1130514569895690302) (lf 3539301) (lf 3539301))) (node (node (lf 1035927981531652230) (lf 8043735262827291246616) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1679505) (lf 1117015860944044084) (lf 1679505) (lf 1679505)) (node (lf 8523800679) (lf 1130484879457419272) (lf 8523800679) (lf 8523800679)) (node (lf 1026904286984699928) (lf 7453250292487068925960) (lf 1026904286984699928) (lf 1026904286984699928))))) (node (node (node (node (lf 1138821) (lf 13422878792) (lf 130851011411976) (lf 1138821)) (node (lf 11068532857727317475340) (lf 109962706092076) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 48933972369429) (lf 7379562420672666271798) (lf 48933972369429) (lf 48933972369429)) (node (lf 2056315) (lf 137997836664840) (lf 2056315) (lf 2056315))) (node (node (lf 9887797105876965343236) (lf 900819990092513334) (lf 14496235542) (lf 9887797105876965343236)) (node (lf 1499191) (lf 119860458373196) (lf 1499191) (lf 1499191)) (node (lf 52233044189259) (lf 109959619084346) (lf 52233044189259) (lf 52233044189259)) (node (lf 3244303) (lf 138004682096662) (lf 3244303) (lf 3244303))) (node (node (lf 30238247673875) (lf 112157300195339) (lf 13154844740) (lf 30238247673875)) (node (lf 106115557171377) (lf 7379562415175108132908) (lf 106115557171377) (lf 106115557171377)) (node (lf 1859683) (lf 1026926275271098432) (lf 1859683) (lf 1859683)) (node (lf 3522881) (lf 1130525563401519142) (lf 3522881) (lf 3522881))) (node (node (lf 10625612834976808763408) (lf 954846689523826712) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 99740291179273090748661770) (lf 125351036928052) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 17248936113) (lf 9150593983432754987092) (lf 17248936113) (lf 17248936113)) (node (lf 3449251) (lf 1130534361910591562) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1409359877) (lf 1032203) (lf 93467883945996) (lf 1409359877)) (node (lf 3288719399) (lf 14630469684) (lf 3288719399) (lf 3288719399)) (node (lf 121510599237781) (lf 900819989488533558) (lf 121510599237781) (lf 121510599237781)) (node (lf 2105565) (lf 1103475376589717516) (lf 2105565) (lf 2105565))) (node (node (lf 1187979) (lf 105557411708939) (lf 122058139484192) (lf 1187979)) (node (lf 1107989974220161190) (lf 136354072559706) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 120410684874907) (lf 1026940568519524410) (lf 120410684874907) (lf 120410684874907)) (node (lf 3244315) (lf 1130522264061280282) (lf 3244315) (lf 3244315))) (node (node (lf 101715094446217) (lf 1035947770391609434) (lf 999917870841004102) (lf 101715094446217)) (node (lf 1017928978064244931) (lf 7822338316140471222316) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 13134604253569890156580) (lf 9150539933640156676168) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3457357) (lf 138001058758704) (lf 3457357) (lf 3457357))) (node (node (lf 12013887651) (lf 819738702179123224) (lf 12013887651) (lf 12013887651)) (node (lf 13758980293) (lf 981894675969933364) (lf 13758980293) (lf 13758980293)) (node (lf 2023669) (lf 1035947769519194202) (lf 2023669) (lf 2023669)) (node (lf 3441023) (lf 666607516339306504) (lf 3441023) (lf 3441023)))) (node (node (node (lf 11074183301) (lf 1116987274916986924) (lf 7010510426915794632724) (lf 11074183301)) (node (lf 12819226791) (lf 136351656640566) (lf 12819226791) (lf 12819226791)) (node (lf 1777753) (lf 8412697182392592056374) (lf 1777753) (lf 1777753)) (node (lf 2105569) (lf 1103472078591655956) (lf 2105569) (lf 2105569))) (node (node (lf 2214731789) (lf 9060728890) (lf 118758262374436) (lf 2214731789)) (node (lf 11585104751532957909018) (lf 94561892728876) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 15101305045) (lf 136347898544186) (lf 15101305045) (lf 15101305045)) (node (lf 3244331) (lf 138002265882656) (lf 3244331) (lf 3244331))) (node (node (lf 14698111123) (lf 126453166358630) (lf 14698111123) (lf 14698111123)) (node (lf 125907571875973) (lf 8486484153190006341676) (lf 125907571875973) (lf 125907571875973)) (node (lf 135255904018598) (lf 8043735291414593568844) (lf 135255904018598) (lf 135255904018598)) (node (lf 3211615) (lf 134703731900490) (lf 3211615) (lf 3211615))) (node (node (lf 1368103) (lf 7527172385566955733016) (lf 1368103) (lf 1368103)) (node (lf 1827023) (lf 1026937269984591924) (lf 1827023) (lf 1827023)) (node (lf 2007157) (lf 1117019159479009382) (lf 2007157) (lf 2007157)) (node (lf 819738704125280280) (lf 74771488571400) (lf 819738704125280280) (lf 819738704125280280)))) (node (node (node (lf 110511187370117) (lf 119856096297012) (lf 262166) (lf 110511187370117)) (node (lf 11879686289) (lf 119859653066816) (lf 11879686289) (lf 11879686289)) (node (lf 16711950553) (lf 900825483422728250) (lf 16711950553) (lf 16711950553)) (node (lf 3449251) (lf 137999849668630) (lf 3449251) (lf 3449251))) (node (node (lf 10403094675) (lf 954873081225707592) (lf 107763548586026) (lf 10403094675)) (node (lf 106115691372719) (lf 7822239236948668891180) (lf 106115691372719) (lf 106115691372719)) (node (lf 1008928926708908190) (lf 8043735284817523802176) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3359031) (lf 1130514568150859812) (lf 3359031) (lf 3359031))) (node (node (lf 2214846487) (lf 123155503644696) (lf 2214846487) (lf 2214846487)) (node (lf 12027736546106338197510) (lf 1116987273641803820) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7315742797) (lf 1008918475173527628) (lf 7315742797) (lf 7315742797)) (node (lf 3441003) (lf 1130534361105285182) (lf 3441003) (lf 3441003))) (node (node (lf 90067113590792198824411146) (lf 9150539907251877609496) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1843345) (lf 1117019159478976564) (lf 1843345) (lf 1843345)) (node (lf 2040055) (lf 134699301470216) (lf 2040055) (lf 2040055)) (node (lf 1116976279532273688) (lf 96766150443016) (lf 1116976279532273688) (lf 1116976279532273688))))) (node (node (node (node (lf 1138823) (lf 15033171979) (lf 9395421196) (lf 1138823)) (node (lf 103915460059277) (lf 123156845821996) (lf 103915460059277) (lf 103915460059277)) (node (lf 51133264076869) (lf 8412580088802280210486) (lf 51133264076869) (lf 51133264076869)) (node (lf 1007675) (lf 1130522262853320712) (lf 1007675) (lf 1007675))) (node (node (lf 11610988677) (lf 981884783653765174) (lf 12349292570) (lf 11610988677)) (node (lf 11437512784544503578662) (lf 136353133035596) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 51133398212635) (lf 1026932871938015290) (lf 51133398212635) (lf 51133398212635)) (node (lf 3195157) (lf 1130494776270176282) (lf 3195157) (lf 3195157))) (node (node (lf 10256632915856606773254) (lf 112158642372619) (lf 13557497930) (lf 10256632915856606773254)) (node (lf 1153027620231151792) (lf 8265006130714777223212) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 6913024067) (lf 1116998268758081600) (lf 6913024067) (lf 6913024067)) (node (lf 3211591) (lf 1103478677137915946) (lf 3211591) (lf 3211591))) (node (node (lf 2617548835) (lf 1035911484024455192) (lf 2617548835) (lf 2617548835)) (node (lf 120410416439491) (lf 900825483422728244) (lf 120410416439491) (lf 120410416439491)) (node (lf 958547) (lf 1026937271729553492) (lf 958547) (lf 958547)) (node (lf 3187075) (lf 16443621486) (lf 3187075) (lf 3187075)))) (node (node (node (lf 2483134469) (lf 94561892663307) (lf 999900281742016524) (lf 2483134469)) (node (lf 4228243499) (lf 868404) (lf 4228243499) (lf 4228243499)) (node (lf 9003002018649834406036) (lf 8412634131997808754742) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1810621) (lf 134702523580428) (lf 1810621) (lf 1810621))) (node (node (lf 1695889) (lf 112159514787898) (lf 13153894432) (lf 1695889)) (node (lf 136902151184537) (lf 15033253984) (lf 136902151184537) (lf 136902151184537)) (node (lf 9224362949183415074970) (lf 1026943867054456890) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3244321) (lf 137999715434528) (lf 3244321) (lf 3244321))) (node (node (lf 101165338624136) (lf 119855223881739) (lf 118760812511306) (lf 101165338624136)) (node (lf 55530505183301) (lf 8486421102795223040044) (lf 55530505183301) (lf 55530505183301)) (node (lf 134155788370116) (lf 8412724213885960978504) (lf 134155788370116) (lf 134155788370116)) (node (lf 3375445) (lf 138000521019440) (lf 3375445) (lf 3375445))) (node (node (lf 55528894275619) (lf 918817891968040984) (lf 55528894275619) (lf 55528894275619)) (node (lf 14832738501) (lf 1117002666804314164) (lf 14832738501) (lf 14832738501)) (node (lf 2007219) (lf 8486529217773582450784) (lf 2007219) (lf 2007219)) (node (lf 1105931) (lf 74768938352648) (lf 1105931) (lf 1105931)))) (node (node (node (lf 73735) (lf 100059182432267) (lf 855785094202769428) (lf 73735)) (node (lf 1450033) (lf 13690830906) (lf 1450033) (lf 1450033)) (node (lf 66526426865737) (lf 981884782781349942) (lf 66526426865737) (lf 66526426865737)) (node (lf 3187075) (lf 1103486372243030036) (lf 3187075) (lf 3187075))) (node (node (lf 3288604689) (lf 954868679756480523) (lf 972878685722574886) (lf 3288604689)) (node (lf 1581245) (lf 954857684640104492) (lf 1581245) (lf 1581245)) (node (lf 1810645) (lf 8265042170506912530496) (lf 1810645) (lf 1810645)) (node (lf 3457325) (lf 2007072) (lf 3457325) (lf 3457325))) (node (node (lf 12684845197) (lf 136348502573176) (lf 12684845197) (lf 12684845197)) (node (lf 125908377182341) (lf 8412724198492798189612) (lf 125908377182341) (lf 125908377182341)) (node (lf 59930565173323) (lf 954875278302806092) (lf 59930565173323) (lf 59930565173323)) (node (lf 3408225) (lf 138003206307928) (lf 3408225) (lf 3408225))) (node (node (lf 10847144912192639614982) (lf 8412616101106624823320) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 16040845519) (lf 1008926169741606964) (lf 16040845519) (lf 16040845519)) (node (lf 958517) (lf 16845283360) (lf 958517) (lf 958517)) (node (lf 864774700399067160) (lf 7453223270889304653832) (lf 864774700399067160) (lf 864774700399067160)))) (node (node (node (lf 900803497552822404) (lf 126452897726516) (lf 96761721258006) (lf 900803497552822404)) (node (lf 3959857203) (lf 12885770304) (lf 3959857203) (lf 3959857203)) (node (lf 16711884953) (lf 1008911876090232890) (lf 16711884953) (lf 16711884953)) (node (lf 3178761) (lf 16443179030) (lf 3178761) (lf 3178761))) (node (node (lf 1220629) (lf 1035937874518523976) (lf 12349472816) (lf 1220629)) (node (lf 105565935550622) (lf 819749698637578284) (lf 105565935550622) (lf 105565935550622)) (node (lf 53332690018337) (lf 9150539929242110165056) (lf 53332690018337) (lf 53332690018337)) (node (lf 3359035) (lf 1130496976098770982) (lf 3359035) (lf 3359035))) (node (node (lf 4228112411) (lf 136349643374616) (lf 4228112411) (lf 4228112411)) (node (lf 48933166964745) (lf 954863182198259764) (lf 48933166964745) (lf 48933166964745)) (node (lf 7315497005) (lf 1035940072937799756) (lf 7315497005) (lf 7315497005)) (node (lf 3244399) (lf 16443277380) (lf 3244399) (lf 3244399))) (node (node (lf 95669055742090) (lf 9150593950447406153752) (lf 95669055742090) (lf 95669055742090)) (node (lf 6107586627) (lf 136347898544180) (lf 6107586627) (lf 6107586627)) (node (lf 2023607) (lf 1103473177297993736) (lf 2023607) (lf 2023607)) (node (lf 11543830572) (lf 855758700689211400) (lf 11543830572) (lf 11543830572)))))) (node (node (node (node (node (lf 548871) (lf 1138740) (lf 107761266884616) (lf 548871)) (node (lf 26941055131661) (lf 1035911485635477528) (lf 26941055131661) (lf 26941055131661)) (node (lf 14295916691) (lf 981884780365168694) (lf 14295916691) (lf 14295916691)) (node (lf 206716307144792) (lf 134702523547656) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 614411) (lf 9060728884) (lf 118759604551702) (lf 614411)) (node (lf 3959840787) (lf 119860189937736) (lf 3959840787) (lf 3959840787)) (node (lf 119311307448473) (lf 105561572507706) (lf 119311307448473) (lf 119311307448473)) (node (lf 3178765) (lf 16844898326) (lf 3178765) (lf 3178765))) (node (node (lf 117108257235091) (lf 109959619084299) (lf 118759067680816) (lf 117108257235091)) (node (lf 35738356162593) (lf 981879282807029804) (lf 35738356162593) (lf 35738356162593)) (node (lf 1585320401323098144) (lf 9150566950839874437184) (lf 1585320401323098144) (lf 1585320401323098144)) (node (lf 3522875) (lf 1130507971215212582) (lf 3522875) (lf 3522875))) (node (node (lf 14966579355) (lf 8412490000317058220056) (lf 14966579355) (lf 14966579355)) (node (lf 14564270217) (lf 100064014286900) (lf 14564270217) (lf 14564270217)) (node (lf 69826438291503) (lf 8412697198885266473044) (lf 69826438291503) (lf 69826438291503)) (node (lf 3359091) (lf 2007110) (lf 3359091) (lf 3359091)))) (node (node (node (lf 1335435) (lf 868359) (lf 8781343810401557757964) (lf 1335435)) (node (lf 846773498580123812) (lf 11543756844) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 102762974708232082422267924) (lf 7527172402059630149686) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 958557) (lf 1130534357481406472) (lf 958557) (lf 958557))) (node (node (lf 139271) (lf 100064887128118) (lf 11140382752) (lf 139271)) (node (lf 135802102669479) (lf 126458065109076) (lf 135802102669479) (lf 135802102669479)) (node (lf 104576584825608357357961242) (lf 981901273039798330) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3227927) (lf 138001058578458) (lf 3227927) (lf 3227927))) (node (node (lf 18143619768329) (lf 116555346771979) (lf 118760007204926) (lf 18143619768329)) (node (lf 5570601027) (lf 864785694911365164) (lf 5570601027) (lf 5570601027)) (node (lf 15504007363) (lf 8412634141893413404744) (lf 15504007363) (lf 15504007363)) (node (lf 3457353) (lf 1130511270018580522) (lf 3457353) (lf 3457353))) (node (node (lf 11208532131) (lf 7084369463003828371480) (lf 11208532131) (lf 11208532131)) (node (lf 981897982089117834) (lf 1026926274868150324) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1007715) (lf 8412724223781565628506) (lf 1007715) (lf 1007715)) (node (lf 3441021) (lf 6493884492663606050824) (lf 3441021) (lf 3441021)))) (node (node (node (lf 9463472261) (lf 981879282806915079) (lf 118756651761676) (lf 9463472261)) (node (lf 11879702699) (lf 109963377180726) (lf 11879702699) (lf 11879702699)) (node (lf 16577716441) (lf 8265096208204882935862) (lf 16577716441) (lf 16577716441)) (node (lf 14093884496544902529118) (lf 1130514566540247052) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1433735) (lf 125351036928011) (lf 747687702794911780) (lf 1433735)) (node (lf 1116998273120780440) (lf 136354743648356) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 6510321749) (lf 125351439925306) (lf 6510321749) (lf 6510321749)) (node (lf 3162407) (lf 138000520839200) (lf 3162407) (lf 3162407))) (node (node (lf 1269787) (lf 123154363039840) (lf 1269787) (lf 1269787)) (node (lf 125907571876035) (lf 8265096202707324796972) (lf 125907571876035) (lf 125907571876035)) (node (lf 61029808136231) (lf 9150611991234194735176) (lf 61029808136231) (lf 61029808136231)) (node (lf 3539285) (lf 16845766704) (lf 3539285) (lf 3539285))) (node (node (lf 125905692565667) (lf 7527136356769936703512) (lf 125905692565667) (lf 125905692565667)) (node (lf 5302214727) (lf 1026932871938015284) (lf 5302214727) (lf 5302214727)) (node (lf 2056419) (lf 1035951068054077536) (lf 2056419) (lf 2056419)) (node (lf 10201653272) (lf 74771488489480) (lf 10201653272) (lf 10201653272)))) (node (node (node (lf 1368199) (lf 112159246352436) (lf 9932685332) (lf 1368199)) (node (lf 11215908654132681342992) (lf 15435874362) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 66526963769369) (lf 1008906380545622070) (lf 66526963769369) (lf 66526963769369)) (node (lf 3260675) (lf 16442884116) (lf 3260675) (lf 3260675))) (node (node (lf 1187977) (lf 1035933476472012864) (lf 111061815083046) (lf 1187977)) (node (lf 69823350956091) (lf 94565113954348) (lf 69823350956091) (lf 69823350956091)) (node (lf 69825364451407) (lf 7822338327135587500096) (lf 69825364451407) (lf 69825364451407)) (node (lf 3309873) (lf 1103478676735262756) (lf 3309873) (lf 3309873))) (node (node (lf 120956615032972) (lf 100065759117336) (lf 120956615032972) (lf 120956615032972)) (node (lf 8412670172895966150788) (lf 8486529189186280128556) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 58830516477995) (lf 981896876067078220) (lf 58830516477995) (lf 58830516477995)) (node (lf 3424613) (lf 1130511271360757822) (lf 3424613) (lf 3424613))) (node (node (lf 819750800901554310) (lf 8412634115505134338072) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 15101173961) (lf 119855223881780) (lf 15101173961) (lf 15101173961)) (node (lf 8523817079) (lf 138001460928574) (lf 8523817079) (lf 8523817079)) (node (lf 981868287690473483) (lf 7453232278088559411208) (lf 981868287690473483) (lf 981868287690473483))))) (node (node (node (node (lf 548899) (lf 1138746) (lf 111059801817096) (lf 548899)) (node (lf 26941055082509) (lf 100067101294636) (lf 26941055082509) (lf 26941055082509)) (node (lf 14698569923) (lf 100062672142390) (lf 14698569923) (lf 14698569923)) (node (lf 1153058410315284664) (lf 1103489669972656136) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1663115) (lf 100059450884107) (lf 999906875724562454) (lf 1663115)) (node (lf 1387172460461703188) (lf 136352864600136) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 136903761928345) (lf 1026930672914726970) (lf 136903761928345) (lf 136903761928345)) (node (lf 3293453) (lf 138003608223766) (lf 3293453) (lf 3293453))) (node (node (lf 117108257235077) (lf 1008918476045942860) (lf 107764488126532) (lf 117108257235077)) (node (lf 106115691421881) (lf 94565114003500) (lf 106115691421881) (lf 106115691421881)) (node (lf 15101305049) (lf 1008911876761583680) (lf 15101305049) (lf 15101305049)) (node (lf 3375425) (lf 1103492970520854566) (lf 3375425) (lf 3375425))) (node (node (lf 35736342700049) (lf 83566776451096) (lf 35736342700049) (lf 35736342700049)) (node (lf 58829979623499) (lf 116553870164020) (lf 58829979623499) (lf 58829979623499)) (node (lf 16040911023) (lf 981901275455766612) (lf 16040911023) (lf 16040911023)) (node (lf 3375481) (lf 1130525565817438282) (lf 3375481) (lf 3375481)))) (node (node (node (lf 1597603) (lf 16644104312) (lf 7453232280287582666764) (lf 1597603)) (node (lf 846773498580074636) (lf 13422362676) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 119311307530389) (lf 8412616117599299239990) (lf 119311307530389) (lf 119311307530389)) (node (lf 2056413) (lf 134699569905676) (lf 2056413) (lf 2056413))) (node (node (lf 253959) (lf 100064014286859) (lf 107764488110112) (lf 253959)) (node (lf 1107989974287311026) (lf 123159932829786) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 122610245066955) (lf 1117009263874179130) (lf 122610245066955) (lf 122610245066955)) (node (lf 3424537) (lf 137999044624410) (lf 3424537) (lf 3424537))) (node (node (lf 48930482233365) (lf 116556688949259) (lf 122058944790596) (lf 48930482233365)) (node (lf 15235326147) (lf 8412616112101741101100) (lf 15235326147) (lf 15235326147)) (node (lf 55531981545509) (lf 8265096218100487585864) (lf 55531981545509) (lf 55531981545509)) (node (lf 3293515) (lf 16443064362) (lf 3293515) (lf 3293515))) (node (node (lf 11476983971) (lf 8043600154838469885976) (lf 11476983971) (lf 11476983971)) (node (lf 12249124504285601153092) (lf 105561572507700) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 811059) (lf 1026940568922259546) (lf 811059) (lf 811059)) (node (lf 3359103) (lf 8190984947447971807240) (lf 3359103) (lf 3359103)))) (node (node (node (lf 10000375941) (lf 94565113888775) (lf 101165002129428) (lf 10000375941)) (node (lf 11745452199) (lf 123157516910646) (lf 11745452199) (lf 11745452199)) (node (lf 16510550226) (lf 9150539923744552026166) (lf 16510550226) (lf 16510550226)) (node (lf 2105593) (lf 137998641578004) (lf 2105593) (lf 2105593))) (node (node (lf 1695919) (lf 136348502523962) (lf 96768029491236) (lf 1695919)) (node (lf 34638576050203) (lf 16643981418) (lf 34638576050203) (lf 34638576050203)) (node (lf 14832853205) (lf 126452293746746) (lf 14832853205) (lf 14832853205)) (node (lf 3326247) (lf 138001460477984) (lf 3326247) (lf 3326247))) (node (node (lf 10404368998033136959498) (lf 125352782102539) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 117111747322053) (lf 954857687458938924) (lf 117111747322053) (lf 117111747322053)) (node (lf 1108016365720846502) (lf 1117002666804592712) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3473755) (lf 134703329247300) (lf 3473755) (lf 3473755))) (node (node (lf 125355399856260) (lf 8412580072309605793816) (lf 125355399856260) (lf 125355399856260)) (node (lf 7449731143) (lf 112158642372660) (lf 7449731143) (lf 7449731143)) (node (lf 1859763) (lf 1035953267077333092) (lf 1859763) (lf 1859763)) (node (lf 774702708119928856) (lf 7453178234893030866952) (lf 774702708119928856) (lf 774702708119928856)))) (node (node (node (lf 9740205138888510980100) (lf 116557561364532) (lf 130851816718356) (lf 9740205138888510980100)) (node (lf 12953460911) (lf 109964048269376) (lf 12953460911) (lf 12953460911)) (node (lf 16711885013) (lf 1035927978309894198) (lf 16711885013) (lf 16711885013)) (node (lf 3326211) (lf 16441933846) (lf 3326211) (lf 3326211))) (node (node (lf 1812111379) (lf 1116998270033264704) (lf 909828291207708714) (lf 1812111379)) (node (lf 96111964126363120197550110) (lf 7084369473998944649260) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 15101321375) (lf 8486421113790339317824) (lf 15101321375) (lf 15101321375)) (node (lf 3473717) (lf 1130511269615927332) (lf 3473717) (lf 3473717))) (node (node (lf 120958896734348) (lf 112160387203096) (lf 120958896734348) (lf 120958896734348)) (node (lf 12027628456416746422278) (lf 1035922479409578028) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 109412288167125515646877738) (lf 8486511192379956658252) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3457383) (lf 1130525565012131902) (lf 3457383) (lf 3457383))) (node (node (lf 1400875) (lf 8265096191712208519192) (lf 1400875) (lf 1400875)) (node (lf 1843401) (lf 123153758814260) (lf 1843401) (lf 1843401)) (node (lf 8523800631) (lf 134699301388296) (lf 8523800631) (lf 8523800631)) (node (lf 1026904284635267083) (lf 93467615510536) (lf 1026904284635267083) (lf 1026904284635267083))))) (node (node (node (node (lf 1204357) (lf 14227767303) (lf 81373255860236) (lf 1204357)) (node (lf 97318390292645) (lf 112161729380396) (lf 97318390292645) (lf 97318390292645)) (node (lf 51132995625029) (lf 7527136373262611120182) (lf 51132995625029) (lf 51132995625029)) (node (lf 1040507) (lf 1103492968507588616) (lf 1040507) (lf 1040507))) (node (node (lf 81000834017446539126980612) (lf 918834388602028086) (lf 14898937878) (lf 81000834017446539126980612)) (node (lf 34638307680279) (lf 123158993305676) (lf 34638307680279) (lf 34638307680279)) (node (lf 52233044189211) (lf 954875276826345530) (lf 52233044189211) (lf 52233044189211)) (node (lf 3260687) (lf 134700509429786) (lf 3260687) (lf 3260687))) (node (node (lf 84022336846697872777953286) (lf 112159515033676) (lf 122058139484230) (lf 84022336846697872777953286)) (node (lf 141300197695665) (lf 7527136367765052981292) (lf 141300197695665) (lf 141300197695665)) (node (lf 6913040483) (lf 1026926276613275712) (lf 6913040483) (lf 6913040483)) (node (lf 3547567) (lf 16443031590) (lf 3547567) (lf 3547567))) (node (node (lf 10625756950164884619280) (lf 981868287690702872) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 99740291233317385788735498) (lf 126450682773556) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1958065) (lf 1008922873220038740) (lf 1958065) (lf 1958065)) (node (lf 3473785) (lf 1130525566756962392) (lf 3473785) (lf 3473785)))) (node (node (node (lf 2483101701) (lf 94567328546860) (lf 96766418878476) (lf 2483101701)) (node (lf 4228259887) (lf 15033172020) (lf 4228259887) (lf 4228259887)) (node (lf 119311307415701) (lf 7822338321638029361206) (lf 119311307415701) (lf 119311307415701)) (node (lf 2105533) (lf 1130496974353940492) (lf 2105533) (lf 2105533))) (node (node (lf 1187975) (lf 109960223064122) (lf 1507360) (lf 1187975)) (node (lf 106115288719513) (lf 14630764634) (lf 106115288719513) (lf 106115288719513)) (node (lf 9224371956933029675210) (lf 119853881704506) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3277083) (lf 1130525562596212762) (lf 3277083) (lf 3277083))) (node (node (lf 119307280490633) (lf 119853881704459) (lf 14496235590) (lf 119307280490633)) (node (lf 1613893) (lf 8043699245025388494892) (lf 1613893) (lf 1613893)) (node (lf 107598678076771388835266596) (lf 954873080621727816) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3490125) (lf 1103486374122078256) (lf 3490125) (lf 3490125))) (node (node (lf 15235113123) (lf 819738703521300504) (lf 15235113123) (lf 15235113123)) (node (lf 14832738507) (lf 1008916274136809524) (lf 14832738507) (lf 14832738507)) (node (lf 2056437) (lf 1117012562409242714) (lf 2056437) (lf 2056437)) (node (lf 3506559) (lf 7969660047360073564168) (lf 3506559) (lf 3506559)))) (node (node (node (lf 13221666949) (lf 94566456066059) (lf 91269397528596) (lf 13221666949)) (node (lf 16040452263) (lf 12214845494) (lf 16040452263) (lf 16040452263)) (node (lf 53332287332425) (lf 8486484158687564480566) (lf 53332287332425) (lf 53332287332425)) (node (lf 2105537) (lf 1130493676355878932) (lf 2105537) (lf 2105537))) (node (node (lf 3288473613) (lf 8456192011) (lf 765703200816054310) (lf 3288473613)) (node (lf 11585104751532957843482) (lf 864785690750517292) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 15101305037) (lf 7527172407557188288576) (lf 15101305037) (lf 15101305037)) (node (lf 3309867) (lf 134704670638112) (lf 3309867) (lf 3309867))) (node (node (lf 981871590588432522) (lf 136347495776267) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 125908377247941) (lf 981879283881033772) (lf 125908377247941) (lf 125908377247941)) (node (lf 1108016365720846502) (lf 8265096220299510841420) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3318163) (lf 138002266783818) (lf 3318163) (lf 3318163))) (node (node (lf 30239724199971) (lf 7822320290746845429784) (lf 30239724199971) (lf 30239724199971)) (node (lf 1958095) (lf 1035944469373550644) (lf 1958095) (lf 1958095)) (node (lf 991349) (lf 126452293779558) (lf 991349) (lf 991349)) (node (lf 819738704393715736) (lf 909801896485847048) (lf 819738704393715736) (lf 819738704393715736)))) (node (node (node (lf 684626317392527492) (lf 123154631229492) (lf 11006148630) (lf 684626317392527492)) (node (lf 12953460881) (lf 123158187999296) (lf 12953460881) (lf 12953460881)) (node (lf 15101272217) (lf 918839882200645690) (lf 15101272217) (lf 15101272217)) (node (lf 3514795) (lf 134701583253526) (lf 3514795) (lf 3514795))) (node (node (lf 12013707411) (lf 981894678989979720) (lf 111062083518506) (lf 12013707411)) (node (lf 106115691372703) (lf 8264961094718503436332) (lf 106115691372703) (lf 106115691372703)) (node (lf 1843297) (lf 8265096213702441074752) (lf 1843297) (lf 1843297)) (node (lf 3408183) (lf 1130525563267301412) (lf 3408183) (lf 3408183))) (node (node (lf 4228128799) (lf 125354526933016) (lf 4228128799) (lf 4228128799)) (node (lf 1646665) (lf 94566456573996) (lf 1646665) (lf 1646665)) (node (lf 7315742765) (lf 1026932872340865100) (lf 7315742765) (lf 7315742765)) (node (lf 3457387) (lf 1130514570298343492) (lf 3457387) (lf 3457387))) (node (node (lf 90068884478223274941366282) (lf 954846692342661144) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1008919579920498832) (lf 126452293746740) (lf 1008919579920498832) (lf 1008919579920498832)) (node (lf 16712130743) (lf 137997836353544) (lf 16712130743) (lf 16712130743)) (node (lf 83571944439832) (lf 855785093397463048) (lf 83571944439832) (lf 83571944439832))))) (node (node (node (node (lf 1204359) (lf 15301640199) (lf 6272586616372495335436) (lf 1204359)) (node (lf 103915728511141) (lf 125355869110316) (lf 103915728511141) (lf 103915728511141)) (node (lf 51133264076821) (lf 8486367065097252634678) (lf 51133264076821) (lf 51133264076821)) (node (lf 2056411) (lf 1130525561388253192) (lf 2056411) (lf 2056411))) (node (node (lf 13758472325) (lf 1008906381418037302) (lf 7453340374375221149722) (lf 13758472325)) (node (lf 11437512784544503578646) (lf 13691240524) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 52232909905995) (lf 1035940071326974010) (lf 52232909905995) (lf 52232909905995)) (node (lf 3227925) (lf 1103475377529241626) (lf 3227925) (lf 3227925))) (node (node (lf 1253401) (lf 981901276059746388) (lf 14497022040) (lf 1253401)) (node (lf 1153027620096901296) (lf 8412580083304722071596) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 6913024035) (lf 105561572851776) (lf 6913024035) (lf 6913024035)) (node (lf 3227975) (lf 1130500274902138922) (lf 3227975) (lf 3227975))) (node (node (lf 2885984291) (lf 83569997676568) (lf 2885984291) (lf 2885984291)) (node (lf 8043708269824413548682) (lf 918839882200645684) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1007735) (lf 1035944470984310868) (lf 1007735) (lf 1007735)) (node (lf 3219847) (lf 16846274670) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4630618117) (lf 864785690750451723) (lf 12349177868) (lf 4630618117)) (node (lf 7449468971) (lf 16643981364) (lf 7449468971) (lf 7449468971)) (node (lf 9002984002601856041108) (lf 918834386655871030) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1153058959936684220) (lf 1103486371706159116) (lf 1153058959936684220) (lf 1153058959936684220))) (node (node (lf 1302667) (lf 116553870163979) (lf 573472) (lf 1302667)) (node (lf 105565532897432) (lf 136354475212896) (lf 105565532897432) (lf 105565532897432)) (node (lf 1810525) (lf 1035951066443415610) (lf 1810525) (lf 1810525)) (node (lf 3277089) (lf 134701314785312) (lf 3277089) (lf 3277089))) (node (node (lf 118757524668552) (lf 1035951068658057312) (lf 122060286967896) (lf 118757524668552)) (node (lf 55531042054213) (lf 918828889097732140) (lf 55531042054213) (lf 55531042054213)) (node (lf 134155788370084) (lf 1008916274808094792) (lf 134155788370084) (lf 134155788370084)) (node (lf 3391829) (lf 1130514568956166192) (lf 3391829) (lf 3391829))) (node (node (lf 55528894341157) (lf 954846689523875864) (lf 55528894341157) (lf 55528894341157)) (node (lf 13758931085) (lf 109959619084340) (lf 13758931085) (lf 13758931085)) (node (lf 2056439) (lf 1026943867457142880) (lf 2056439) (lf 2056439)) (node (lf 112159246352395) (lf 747672307484508168) (lf 112159246352395) (lf 112159246352395)))) (node (node (node (lf 188423) (lf 3892740107) (lf 12349243412) (lf 188423)) (node (lf 35737416622125) (lf 14227767354) (lf 35737416622125) (lf 35737416622125)) (node (lf 48933972287513) (lf 8412724203990356328502) (lf 48933972287513) (lf 48933972287513)) (node (lf 3195139) (lf 1130507970007253012) (lf 3195139) (lf 3195139))) (node (node (lf 9731940489) (lf 981890277923356683) (lf 12349390886) (lf 9731940489)) (node (lf 1548461) (lf 981879282806980652) (lf 1548461) (lf 1548461)) (node (lf 1810637) (lf 8412616123096857378880) (lf 1810637) (lf 1810637)) (node (lf 3178801) (lf 2056224) (lf 3178801) (lf 3178801))) (node (node (lf 14832328845) (lf 136347898544139) (lf 14832328845) (lf 14832328845)) (node (lf 8412670172896167502018) (lf 8486511174787770613804) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 59930565173291) (lf 9150539935839179931724) (lf 59930565173291) (lf 59930565173291)) (node (lf 3440993) (lf 134705074077790) (lf 3440993) (lf 3440993))) (node (node (lf 10847144912193109417990) (lf 900803495471939608) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 1695949) (lf 1026940568519524404) (lf 1695949) (lf 1695949)) (node (lf 2040053) (lf 137999850315814) (lf 2040053) (lf 2040053)) (node (lf 864774695634010123) (lf 90169080578056) (lf 864774695634010123) (lf 864774695634010123)))) (node (node (node (lf 900803498022609030) (lf 126453166161972) (lf 11811553302) (lf 900803498022609030)) (node (lf 3557187603) (lf 136352327729216) (lf 3557187603) (lf 3557187603)) (node (lf 123709622493385) (lf 1026926274868150330) (lf 123709622493385) (lf 123709622493385)) (node (lf 3211529) (lf 16845832214) (lf 3211529) (lf 3211529))) (node (node (lf 46732801122323) (lf 109960223342664) (lf 882802288686039088) (lf 46732801122323)) (node (lf 105565935485086) (lf 864785690750566444) (lf 105565935485086) (lf 105565935485086)) (node (lf 53332555800609) (lf 954868682575216704) (lf 53332555800609) (lf 53332555800609)) (node (lf 3391803) (lf 1130500274633703462) (lf 3391803) (lf 3391803))) (node (node (lf 6375596059) (lf 10201579544) (lf 6375596059) (lf 6375596059)) (node (lf 1477229061188648968) (lf 981884780365135924) (lf 1477229061188648968) (lf 1477229061188648968)) (node (lf 1957999) (lf 1117004865827848268) (lf 1957999) (lf 1957999)) (node (lf 3285391) (lf 138002265882694) (lf 3285391) (lf 3285391))) (node (node (lf 94569476931722) (lf 1008889887871205400) (lf 94569476931722) (lf 94569476931722)) (node (lf 12470404363979179180050) (lf 864791188308705334) (lf 12470404363979179180050) (lf 12470404363979179180050)) (node (lf 2039929) (lf 1130494775062216712) (lf 2039929) (lf 2039929)) (node (lf 11543085067) (lf 7969849198544423469064) (lf 11543085067) (lf 11543085067)))))))
set_option maxRecDepth 524288 in
private def p33208 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x48e412a80670c6218b40428f35063e0bec17f8295017205c40c481851cfe3b2c7b09227023e048403b80491cb549660358001022d495e3cf86e09e6b001c91c8f34a4ab012403b523984aa18c431782a524720c0a928d2510165494e3c686a69ec308e473f8ecb1d4e017c07980dd022e3d84928c6a70f1a1a52913ce0900be08e406d8ecb1d4e3d8409380f30d2e460c08b400784aa001c0d380671def07a4777c5c70b7e1532739c0b30d2a1994353811c8dcf19b43734005800a0dc272bc083010a3a82572c0510395001e12a86310c5a001c17f8303054a0c7a423c58115c9029e3ce86a2800f001c12a8089249e3e7c05c8171031206144238085047e029c0338ee91ce63a6c75e8ef701ba0f44901811f0242049c72b8dfb009e01da053cf9f04aa02249278007108e08fc0428185031205c405c8631044e187c0538ec71d4639ec7a183d11dde381402380a507723cfc2b284a11565480e02f92269ddf017c01b80d9024e198603580b3240619f2053cf9f04aa02249278007108e067c0c2818902e20334318822700ce081477792510112187c05380dd0cc2484c76a5251847e021492886df0cba1a447b0ce7f1ec2017c1e880b2a4a308fc1324ef584aa019c777c2a503cd211e12a806703ce0a9479146b78efe1ada330c23f010a187c1e5856516ae07dc36986610d2602cc06e8e9909423b6a003c63104aa0224927822700ce3e7c00382a503c619cc77788471e453bce318862d017247aa777c673003202242e385b7147a038c05283e9077e01ec54685411dde06fc5624eef9dde37ec1bd8ef2908f07c4536858114cd19ce5118a270b022882003c02b244200bc00c863104aa0224927822703aa187c17082fb23ea0c0c18280a5019a05c40c483a9074e001c73d8e791ce23a3c7398e6d1d1208e404280dd07a212841028847240d001e318822700be001c77a85650ce6294a77ac23f010a3cfc77a8ed51f1e081406e83d1240d19ce30f86150aca288c5348ab315a20a042f7829d0dee19cc37f82d509423bdc1028f42800f3b1478f8ea11e5a3cac06e8239010603cc1e884a1000d493e0d78200a49b0c44925c2a505f549268c38262a48f0c441585245846a018405992070d2a0c1433282fb0d920a540ec5243860a0a5417d5217a42e1b1a920c17b022d48fe12a82b0a47b1e74363523b80ca01da91cc18502d548de3cf86b2a46b047c0ca52338c6248c6115822f011a0944396522f845e1cb60d482008e371e7438d46698d2a199438f836e800f053c35986b70cc219a4349872d0166001c1c9522d8cba48ae35c8196a45302e413c522781e648960598695244719943538118a44306148eb521f8d521dfc365521d8c6218bc0b4521b822e01ac90cc6a3242f1e7433e52158d761e7c34e41d3811a074a909c3b9074545ee047917aa4230624229520f808e01da906c7b30ee71e943b9520b8d9a02cc336869883a709440fe41cd839a00640e940af816202bc904c1a103b1481e131920581661b7c901c79d0d21480627a91ff89ee06628fec3cd1f1547ee06280c7060547e630f85c90b7e289c50d896309c6287423b844ca3ef04d40b451f5817202ec18151f380ce09548f8c1a703cd01f6032807ca3df10dc08951ed80ce09540d381e8a3d70c7c17f51e98bce19248f3d14d0c01479600d91e3805e072a8f0c04d22d9477e2f691dd8c92476e3d7867b23b31e8431551d78c3e47560458156a29f179c8a751d38b920bf62df844e85f70bf406582faa3a309642c886fb819a0bfa1a7c5e3069e136c21d46798cf21bea8d3d1a70df9473e2f1846f0c2106c60d881b30ba5026e16e84df0135473621287450c0a19de33b8798a37f18ac8df87a2a39717a430051c98bce46aa8e3c4c10a01466e8cd86fca38b1e44375c7a50dd519d63c986750e260c228e1c289006147062fb85df0ca60ae430851bf8ce646f63ae8500a377177c327860ca37306b401851b78cf61c3a8dac5ef0c9546ce0c9830aa3630c2c14f870f0deb1ec437a51af8a021cfc3d2875ca35b178c200847109ba043421e51ab8c2e192a376c6ed061619d438951a98f5e469e3d886e8a34b137431f51a3851e45f6315917d0dd9468632991988f171e2c2d947418f2a1d028cfc7510ec61c128cec73d0e931ec43a4519b8f621e3a8ccc5df0c191be633a86f9053d465e3ca86eca32b09dc13780d08137026c0b5515f8b8e16e48af519385ba18fa8c8c5010f261e543af453d8bc214f28c7c017005a0d828c6c25103f5462e03280e500ed462613291878d8e1e7436f518585b618fa8c1c77f0d51460606180c9006145fe315876722fb1e543d341ad835606b42e9517b87b20e9a8bcc5f50c1945de1c38078a2eb0f7406846138bbe184a8b9c06501ca01ea228c4510b86112a8b8c50d0a1218fa8b7ce190942387a8b3c08f0656459a8b6c06501ce0e0c03d516b87aa13d28b4c06501ce0e0c03c5167876a0f4c1cf51658c560c243d187a50e21458e2f584670c09458626f82df0c7d457e16e84df0c7d4576262861b071e15d48adc4a50c561d248acc7b10f41455e12981fca2ab175c301853322a71e443b2c7a50ec9454626084a6a29f180c324914d8f1e452e3d887aea293175c2f58604880f10142038030a28f175c30285a50519451630e828105c60b4a300c5d70c01) (ReplayFast.packedGroup 6 0xadc4bd8a3d104e47146f344e794d22b4425682eb14a618c431682e105ce29f418d8a3d04fa0ae456785e70bae0adc30f8ab30c5e3a6473884e71ca60a3c07a86f323ae1c5c0c3879b1db6181427184550f41139e4bd86310c5e16dc2e480fd0202048c5548df7088205bc026870e895b29a4318862f0c2a12b42738e990ff648847388e53002e05bc38786fd0ce51c3e414897b2522048c6fb46fd895a139c74c818524920964125927089cf12b4568862f0c5a139c4bd870f248a28f456785dd0bce493c37e87070f621c5c3c787b90c0a472422a84fd09c21e862898abc8e1f139c94e46738ce647aa273c11f09ce12b441486310c5e1c3c07e812d1cda37c491080170e7f4a440b7470f9cda1fec72744e7895a187c5598ad10f42139c4bd81930252048455e870f0e7d19ce3d987a50dfe19ca39fceb50ff63992387c47508d62b3c55485d70bce18141fd84c30f221094325c7a50e7d139e25687a1060a0bec14a8a6915a205d430f8ab31056172c2df86151cb60bfc118825505620aec9278acf147a1bf438385d70bce09f43d887170dd21c3c3dc828f0612192c07680dd09cd396e30f8ab315a218bc316818503124a6c75b47a1895a29f43d08e5b253b25ec8f587b30f4a1bfc9274e5b82423a9c3fd8e5aa3d7187c5598ad10c5e18b48f58acf2392138494dc4e3157a4a5e23b8512a3d716dc2df862d08fa18426f3c5dd02420a3a3d0ca69249e1bf43d087b1159e1ba4922897b147a0484416c5dd04fa0a3a3d0c5d723d628f2256ca690c6218543168de71d9e3a0c256825d0f4229f418d882d057a28f456791eb04fa0b528f5cad114d2185437e87b10f1e209c52985ef23d520b6414897b024e04847068e5f01ca4952413c2b9056e2b3c4bd85e7025218123d0ca690c2a46dc33944ad9d9e3aac6f3861f1566185479c84ad040647e47928209249e1bf43d887a10c5613042628abd07d62a6a256cf3901ba3aac74181750c3e2acc568882b0c62185451188271e4a08ac11981591cbe03b49278707095a1c5c3dc882ca49f29a430a8672905b192432685ef09cf139c739482794d22b4441685cb0b7e18540f782d70e0e1c5c3dc84ad1eea192412985ef249e0ad452944ad8e0e1c5c3dc87530c3e2acc5688615104e0f441e5864b0b4612b2413c2391056209c902527b860a4a0493d8cd2a5172c3c5bb82e716454a266419281a5020b8c1758d1ea50331c41738c20a36f0c248db86fca4f70ba4607521d84fa0a328fcc08b23f148460c28302a3f307fc0fe802b0196475a3d7c28105d60b52339c2d504fa28f2054c7b10f5e4722003c25d0b8e16fc0548f9f000e19ca8f5c5d704fa0b5437e87b10f1e180a8b7cea10aca3ac27cbd16f1be502a67cb8259015218b4318825d23d53e5e2df85c924211ffe1eb80d083ab08cc11a8efc82930f7427a40a983aa0974054928104b2258c0a4921d030a48841818017054a02bc73a8ec1024e37fa0a4c6310c5e1fec0a4804f02d51fee07a922082930974054928103aa02bc93a80fd0ff61ffc30f8a1b1422289c2bf82e10c2a28342ee827d051e1bcc37487170f621ee437e82d305aa08cc0a4920509ce19320eac25d01524a0412c86310c5e18b408f9245249206140c48169021a04e42898a19144a47e450e84591f2d02a6318862f252a096405481d5026a49240c28168a4cb177493d5245857a0aec17d41d5a51202a2057c065251502a60e992950152096405792452442047c72b81d524930c0c15b82fe83ab49d40c481d303aa47e4796524583a602bc9108e57252a49d405481d51c063b1473c812712c5075612c823500c2068492283c50b2215148c49212815f4a5412c92750152074c92480cd0b221514012802d0c3e03341d3823503aa01840a88e571436288c9028391015d49260168025252a096493a80a9046a075403081d30c3e0bfc1828a1b14461ffc90383c5072216441d38545015f499479540a9a52a096411a81d302e202a494b830305fe0a541829249015d4a6676a81751d1149ee13e927aa4e749cc73681731ce14a5e76281751cf14a5612e9270a523037c03b4e45879e0f1472286708ccb39147438033024e01aa32ec061047202cc34a86650d921a4432e86df25214a4e046825103fa0804101819b24894a46904829505f60c14134528f8342151c0f0528d8f1a1b22339c54f0ce54a2603292892517039c03b52898c6218bc00b8047250f48840b552858d7a4a0e3c68680a4df01849375281800e3c6293fc2951ce549f602f81189e1b0f3c7864e7380be39ca93dc28d234e0b5293cc7b10df949de06683029c8b187c04783a30772391293ac0dd01b637da939c17502f63a6292bc6d324ae0992938c62d0b3549be01a806aa4db3c442a38f7e8d131e7c3445205a40a09928acc5b30c5645643c3526ba3b6192a934c5d723b6472233dc67b0f5e46aa933c79f0da549967888e192426036c8c4526382e6498605980951ec31a443ce86868e4718c43178047009205b234dc3d31ec119c61e583cf1efd19b639280b30ce21a6a002c6c70d9a1974336867d0e46001292fc69501650016002806ea4bb1e3438f525b8d9a1d5c39152398dce0992913c19b0401484e0d081da9e7b151c79e4f618112187c9094f3d86520dd279ac3cf1e79001e003923303a648e47918f9f000e)) (q (ReplayFast.packedGroup 6 0x5c4065805d1cda39d4747808305e24b843328e790d963a54121865d1c56036c06992e31cf51b2e0ee92f91cda098c74780cd019639d497082f1010605c402e85910a8a1c2471582350d9538ae90581da8ccb07741318e8f25c239d417892f91cda020c0b880cd0196017411d86651d2a16442a281db0d9a1d5c34c80b30e13036c365c5971cf519960ee8e750476098c74792e125f239b4041817100ba199474484a10aca39c406c80b30d261e7c359872b072e00340a74665a5f239b40418171019a02fc02e861f074e3a1c190832b0a8e3a141bd83710e3e1e3434a80b301b239c2131c1dd1cea06247418e710b9616fc15a8263060e49ec9738e7b1c9e0bc497c8e6d0106090406c8171019a017436586cd0eae1a6434280b307220f3c3328e888d9709040ec82e30d1f0ba4536426383ba39d417881891d06090406680cb00ba098c0ed85450b223a5432ec5471d0d0bc606580bf033606841008e7884c701740ee81891d064be47368e751ce2036413182410d8e1e7436f82f104d24b7a178c1dd1ce2036497c8e6d010639d40c48e83048205c402e86cd0eae1a6405986c90f1a1c2436a868f0cba39e40d082cf05e207e42c18e4e8cbb4be473680831ce2036406580bf03fa4b4410192ff1c55098e041824102e2033406580bf0c3e489c36686c70d921d5c3ce878d0d321b7c38480b305de0b3c73c820103fa00bc10183a704c63a2473d83cb1c9d07760ee93070cba090414c86cb24b14a4e10181fca4b34be474c465d8cba07747675187846a033406585910a8a076c8c382688cbb07749868edb26164c1c97c8e9925d2197411a823b1d8e3b1413981d28cbb4be474c808302e2033406580bf00ba3b2c1888ec701b6197477085910a8a09a4371878d0d92076c90992588cbb3b1c1e892930cba3b12985c1dd25f24c2c74c530d83123b3a985d30b060a4ba47b947898f4a1e242d952e9a60e077417d82950d9608d412192e91d8d4c2e98385cb0b7e0b8414c82b52613295c975c2e714851b2e079817100ba0474354877f0d964baa983c1dd1d814b9e30f92e705c60ba465d53058c3e306c68482eb18f507760ee812701b2017498286bd0f1a1a04353806b024e05c402e800102314c1609380d902e20652981c05d006e01aa980c2730639488e16782ee9e0f4a0c3714ed981e6020c91141dd860a077478392f9052a0bec14c8eab01e6049c06c817100ba4c0476c8196a60318c431792f902d60a5417d82991d5603cc0938171019a02e402e84f702321a8c3ce867d26020ddc7b4837b07ee0efc7b35301824e0364039c05d00e53c1e18281dd052a0bec09392f902e2017474e8f07010603cc1719223829a1ad691186b4a5ff00cc04952fd824e036411a921a9dd315142c841dda5fa18c431792f902d60174093817125fe4aec351879d0cfa1aa43bf86cb024e03640b880cd0196017490d806b046a08ec1218003006e3ba40ee92d10a8a164479952ff824e036497c81710196486c11a823b1d464b4475052fd8c6218bc97c816b024e03640b8805d1d3a020c07992bb0d521a9c3bf878d0d2e1ad40a6814f25fa1a6c78852fd810605c42e585bf09423c540c482b51e0e49ec172839101654bee11e82331e714be60c392f78b7e172422952f5878e3e0a979c2451e654bc61838268a5df15140f452ed814608b2913c0cb017e48240ec92271cf14bae06580bf2412076492cd2271d89486e02e92590eae1b340ec800b0006486a92cc05d0d0a1aac92c51fd87a247f2974c5971dc14b9e30f8c5d05ce301a972c0b30d221e7436f8268a5c74b4471552e1879a3a1a96fcf39053239ea96ec24b24214b6e079817b010a0b3c14c814d25764b6692986b4a5af49ec64146d78eae1b5a774cee91e3e1cb6046872ca58b06a496252d5839a073c969c1a904551c963868724a5a3022410c81fc9ec33d8405952cf80a2086c0d481caa59b1a4c05952cb9e3e0b3c79c52c9811a4a6a963c0e104f14b16046821703fd4a169428194a5870a9418e4ef584e608aa75ac1a71de93a3675a8e8ca5830b3c0a652bf80ba034c049806d257b4a0c34552bb81e6045a95cc2cf03e94ade033882aa56b0614959c24b05fd4ac604281f4904f175c41352af8b1a3bba956c6310c5e092413c80b901c24aae8eb80f502dd4aa6318862f254f0154028816ea54b0b9c18452a38b8e16dc29f52a18f661bfe3d286fe8f2716fc2e48792a53f03841108278a53b19cc389529b835e093c10052718276113292ac6d70022493e3ab866aa48b09240f351f18c0647ae31587910f4a1e8a8e6c1951db3488c35e4eb7808e05ba75aceb51ce204c46f84eb5825604a46fb4e8d9d1a3b640938e1c9ccb16fc2e4844c9cb718c431681350635394e05c80c524a9393e2cb8e949bcf175c1fd84610986473233bc6770e8920ae12491f090530c4417d48278bce180a3d0c08b0c3e055c318862f0056005c07a81cb044205ba3a5c7a50e951e4e270844c8e1f097437ec57f0b3519ce3ca87928c0b1a6405944e788de0b22256ca6915a218c431684ad05c20b9c1758a7d14a60c7418d82b9056e2b3c51e897b0bae179c13e84e70ce61bf414786f30e2e1e6c302846708d22af41f78a8c8dfb25ec41486310c5e16dc2e480fd020204b4554844102de014c07080771be119ce15c8acf0bae) (ReplayFast.packedGroup 6 0x3932320cde1011a091c10080211cda4bda166c2cd0c824562736c0e907aa034204bcf61012d0a6e250829b05323c526f0c5bf015617246f08e0d00ca03947a6872300ee04ec2274de18b7e165c2e385571bc23c8c2e582b5059e39b47888e891f2a49b414c8c0c9cdb37842cb8f23059e172c2df82b525ee39b41ea80e500ca187c2df85c909ea113c23b847300fd1ace14c8e871d2a3cd43594e6d815637fc6f88e6d1c4d37862cb8f230b9616fc15a8f251e563bf473c82990c873ccc6f0861f0b8e16fc30a8f290aae3cc46068c5718de31b416684a3093a19042b1855922b10b2e32182cb1e8d1a863bf86a09f134ad492392dc9e6b3cd474a4f7f9e7e3c7c2b28f489eeb284c50882e7144d3d4e14c811c9e8f127c24a91588d974bec3658f1e9e6b159473c4f319e66151c77e471b8e3619f2793c6310b9616fc316831d1def0ad476fd2e726093b6618393049da73cd47a442f1878a0bc2739ce731f3d3b4611d92089d9709cc0fe472b8e3a1e7c3954ebd811a091c06843a3811e0e8a749c27501a13a3e0688e2b811205aa351d22d0d45052e2e385bf029502ae97b80ab1c56187c27a85bf0b92142c2274e858c3e0e9e04783a69ce708e41218efe993f160464f4e6d853239362b28c0e9c63019c12480d09997171c2df8cca8d6b05f404186b49c570f5497b4ccb849a052a572c29924351c2611b82411dfd1b4e1ee817d01060bc477e86b51cf10bc612982f08d6b03cc14c8e728d67151c66546a9848e4b42338c033012d0bc6046820100420bc21c6ce470456081c38442f18c6202340fe820101a206a41774007840a001a177c0e3045d098e0468253040200bc30f83db074d07e61eb85c70b7e023494d82530297154c2c840aba5f2052c06d80d301563a8c716869b0b2e3cc20eecf2d1c6e12840c5c69b1e5502ae0a580db01b2077476380ab249a3b2a055c14b01b2034c718869b1daa07749648ec503163b842b2861f1d9e02ac1678325196e3b441c683bf194102ae0a580d901a638c434d8ed503ba4b24762818b1dc2159406d8ec701564be472b8ecf059e39c407981f91d7a069c1108ae483f3017401b819f24aa07e20c5c14b01b2098a0a5d2f90296062c757429b9d1e1284744418b831606240a592f903ba4b2472b817100ba3b4c743829b01e6049c35a429b9d0e3ca47b480f32581062e14d81dd25f2062c9268f5302974be40ee92c91cae05c402e8e2b1c9a052c75c8ea10da608fc059414b85de38ac0ee92c90c3e052c1788cb725ee06247928f751cda15947b642f182960bbc0b8805d0ce2062498682f11d0519c67268e2b25f207749648e5702e201747cf8e85016608fc35480f31cf1052e1778e4d1c564be40ee92c91cae05c402e814b0ce202cc76c92f68ce30bbc14d92f903ba4b2472b81710d261e7c359814f01e619c4741414b85de393471592f903ba4b2472b817100ba052c74980b30d523b660c48f25047e3dd2354c1dd259205c406680bf00ba187c7cf823f1d8a39e479684a102323cac35483a70efe0c84195872106de0dec7934e9385de05c434a878d0d4e3a140c4930d02323a0a742c6950f1a1a9c348879d0d720a6c0ee92f902e201740c5924d1d963a14093819524864aea742ce4d03ba033406580c5017e187c74784a11d120e9c749832b1d0939b697c81dd2592395c726817100ba0bbc7158f751e4a08fc05980cd0196031405f861f074e3a4c1958f668da7393471581dd25f2033406580c5017e187c79883a71d260cac756411980ba049c08c42efa5f207749648e571c9a05c402e8e2b1dbe02cc34a878d0d4e1a443ce86b905de3b6476242ef9c5639b479892f903ba4b2472b8e4d02e2017476f80b30d261e7c36982cf1dee07d410182ee9def38ac0ee80cb018a066c77b42ef9c5639b479882cf25f207749648e571c9a05c402e8edf01661a5c3bf870b053602e406580c50b8e16fc2a681ed04f20a5418282ee9e63077496492f91e4712b48b78eb89db34be40ee92c91d4205c402e8e79024e4aec76c82e303293b7e11e92f29cdb1a6c7364ea789c24bda749c6950f1a1c7c190802f00ba0dec97783709cdb4be4727c6310c5e05aa726ce2b079e3e7a715c597053519c69268e7e85370a6c7a342f1824e3b6214dc2f11dbd0a5e14d829722b119963388f8b078e3e5232ec69101650bc632e8665040e077497c92c91cae05c402e8f8905e239341e3869b1f2519760ee865d25f24b2472b817100ba18c4715822b0d36393c7968f291e5606241e386cb2409393e0ee8631259238ac115869b0cba4be472b817100ba08cc73681891ee6393c1838eaf1d620f1c9034e6d83ba4be49648e5702e201747c18f8f078e4812727c2330c5a077431892c91c5608ac34d92f91cae05c402e861f063a3dcc18382cf240e31ec64183911f2538ae318862d000e0c747b9830714251c2618382cf15fd197697c86310c5e19741e483cd1efe1a6c0b5465d89c24be432e818a8d974bec11b8f248cbb077497c92c91cae05c402e865d24960c14332823325c919960ee92c91e6119760ee92c90c6218b418f82fb052a19741198f228cbb4be40ee92c91cae05c402e80b30d2a1e343538e93024e4aec75342f1a5923cc411980b30d221e7436f92f104d23dcc182924b1ec9098e06d85971d8d077613181dd25f2))) (q (q (ReplayFast.packedGroup 6 0x3ac07a8dfb065237b40cf804100211aa60558e088d2b02ac70c868f9c0615942cb8e26807b052c01e8f6d0156383435a80e500ca18c431780770d1e1aa40b781351e991a3e0a384ad1e4a15942cb8f9e83bb1a5476f403d8296172c2df82b5007a1ad40728065028e12b4318862f00f601dc0ee86a902de396c09a8edf07d21aca0eec14b0b9616fc15a85970c6218b4347831b007a039403286b500f6051c25683e903b91ad602486b483bb07747ab468f807a1a3c364c13b23a51ad6318862f1d6d077676f8f35071e077414c8efd0aca3c6a359cf570d2b0e3c73f81dd05323c0a0eec1dd182d183630682c08d1f039403286310c5e01dc907804902dd025e02f80611ce900f60a384ad011602ac30f8dff1c3237dc6f880610482021c0bb82990b2e389c1e585651c0647e496286a9048e08041018dfb1bd200ac06a803d012e475c1c7818718ba191470f4643805e0d9a0a5c14b0c821c8c07380670b7e172414b807a8c8302ac71144a38c6218bc1c6d1f7241d052e0a58eb10c823aac3848ea30c6218b418e8e991d563a7425685cb0b7e0e341c88c6e871b021c06e817700c20e3224ec08d22ad0e3605986910f3a1b7c97842cd809a45a20a5c14b1ee50a6e129859083eb01940fa4297870e113a0fac04b00f5077635982e71885052e0a586410e1205f404186310b9616fc316831d053602fc06581dd1e223cfc7ca8ed500c20c1c06e82b51d124a2414c8bff184a0b3c2c18f2b2526481a0eec29b019602fc31686310c820c740a585cb0b7e077427082b5071a07f40fa82971d8237747708e7105324c2416642978406172c2df82b51dbe1274251870902fa020c30a8643060e037494483910d2a158c2ac868f1bbe39d414b82cc8d2b3c6c347c061240d190e2e585bf056a3b7c2518eff1bc63d2496f82cd24f6457432180a31805190e17380a318850b3676f849d094618541669288871b172c2df82b50c5a18c418e8709071a190c7608ec51dc239c414c8de08c873b7c0be8083060e037494483911e6a017c05986970efe1c2c32185650d6a3bf2321c17d1e363ccc14c9222871b3dfc96592d683bb18b43188641063a0774716429b8c82052c384817d0106187c14d8f111e7e3e5476a8061060e03741c68f8f1c9e02441ea84f523fe1afc3bf86971c8a02ca1c6c0ab1c32019476a817d010618c431791fd01661a443ce86b90e4605ac0cc819501be13f408f91771f190a6e320814b0c3e0a6c0ee8e4f0c860f5427a80ab1bee037c023838c859b158c2ac8bff059a3092321c70902fa020c30f830701ba190c78d8f0d07aa13d48ff86bf0efe1a5c059805f1ce9190e06e830702fa020c30f80610c860f2c05986910f3a1ae41ea92008c87018406e830702fa187c1ea84f523fe1af43c686a71d2a03cc7a941dd8c5a18c4320831d02961a3c32181dd1e291a3e3168631063a172c2df8ccb1db5190e3168631063a190c0be808301ba018438483cb01661a543c6871f0c5a18c418e81dd0796018479e8f828c87172c2df8f9b094231ba14dc62d0c620c7438480ab0c3e381477f8ec71da607747a1829b008e037c1ea84f5071b0e348e9429b9c76035436941f5811a18c491781fc83bb172c2df8cca829719040ee825303ea03340a541f58c62023412981fd040206a4117802104060bc4384817d01060a6c0fa80ab1bfe37dc93a8061060e481a14dc0ab1c0a07d606f87fe83bb077406680cb0295077632081dd1e560b3c0558e1900ca3cfc318861f0c5a0c7476a830703ea037c023829b07ba13d41f7807a871b0194321429b8c3e31ec64380ab1c320194317862d1f1e138c63e86430a2507d67958f3f0c620e320eec3d70c821c240be80830c62187c316831d03ba3bf477f8ec1059e0c1c06e88b1190631ec1c884a101663c5434884f50f3a13dc35c819883bb18b43188641063a0f5c38480830c3e01840ee84f51c9e038c14d82cf034239ec75680471cf23b2c7438ed91d3609840fa86d50f1a1b2434781d89db31ad47384ecb80ca0c1c641838f18ee0f9c03d4ead8156187c6fb9275060e320c63d83910d6a37c273dc64100c20774384862d0c620c741eb861f09ea0a6c1678ec71cf23a1c3698e9b031e4b6c73d4e9b99060e3c1f58c769d0f172c2df839119060ad493d46d38d6a39ea14dc61f07ae13d427b862d0c620c743848f1f1d8a0c1c06e8e790536320c1c886d2853705f404185cb0b7e066435f877f0d2e02cc1c882b525010776030862d0c62190418e870902fa020c72781dd059e38b479384a11db60c1c06e8c83072202cc34b877f0e160a6c9114e798b9616fc77b4e2d8b9616fc7a18ccb89423bda0eec0910c5a18c418e85cb0b7e3c7c76281dd18df0ad476c464388ee11cc03c414d81de0532320c641017e032c0b886431d563ac474e808700c209042cb8f231d724b1435481fd04020f2c74d8e2d0406006401e8c6f012e035474c4c6f815637cc1d6916d1d591ace30f8c0f180e0e3c60146438c82190c0558e0d0c6218bc7a68169026a394a321c5bf0c82033466585c70aae032c05f85cb0c863c447ca926d18dd190e32080cd199616fc318862f0b960ad47cf8e4d0b7e171c2ab86430d663c62726c6a902d531be15a8e890532303463782cf05ce3cac7658c1e8d670a6435982cf1cf1190e3218de1859e) (ReplayFast.packedGroup 6 0x17c08d411780be045a1c9c08707250256040809485231774148428f8bba0a3a149c5dd0525109e2ed84268857176c21544298bb610a2212c5db08490a362ee828c872f021c1cb46038bae180a323c6170c8d0b4e30e82d28957186c25544a78c36129a3a8c61b22a10b6630e82d885af187416b42d58c3a0b52303c5d70c0d108e2ed84228c93185c324464d8c2e193229cc5d90a7114c62ec85308a67176429941dd8bbe07723a2c7950f151abe3ca86ae8e671e543b346d18f4a1b42394c7a50e65198e3c686628d3f1e3434f465d8f3a197232dc79d0cb51c5e3ce87288e2b1c5c38a47078e2e1c1a379c7170de51cfe3b187608e771d8c3a847398ec61d1239bc7630e6d1cd63c287768e4f1e143b747238f0a1cd238fc7850e4d1c663c287688b671ec42d9470d8f621dc21ffc70d07fd1c2e38687828e131c343ac46df8eae1e02362c7570d8919be3bf866e8d7f1dfc35f465f8f3e197a36ec79f0e3118ae3d6862a8da71eac31546d18f4618aa366c7a90c551b2e3d3862a8b671e1c2d943ff8e760ffa337c73907fd004633780108cd719ac00846678cce0042331c6630021197e32f80108cb7196c008438d81b201741c646c984a20802363c0611da11ad6079805f248105360b9814c8d67037c023923a8d63019c92246a78bba487234ec5f5239d1a66046918c873f023c1cf40a58112029229fc5e10a7d079e03381e68743023c1d043a5811e0e920f5c06703d507a603381e883db019c0f64201811a08020fdc08d03f507f604681fc83ff02340ff443d8bc610f225cc61f097112ee30f84ba897b187c25e44b78c3e12da03cc06500f101fe032807e8a8717842a145418bc21502221c5e3088510fe2f1843e8877178c21d44418bc6110203dc06500f5183e2ef860e8c23177c3084077871601da34bc5f323751a4602591728d1f02ac70f468181563872334c0ab1c3119960558e148c2b02ac708460d815638122c5c0ab1c05159e0558dfe8ac302ac6fd44a3815637da1fec0ab1be10e460558dec85a302ac6f9420981563832077c0dd02e60684041823500c203bc096803524de19f433f86810f3a1e7c3c6865b0d621b1c368869d0d7a00440a6814f242648240fb8103032e14741fe82d10be208242639158871b4a14035414d81060532183c7850db90bce06d926e82cf0b6c113416582ce18f40b241dd88f245e20abc17d00c20a6495d414b89ea102425e40778016172c2df8f8900ee393c005882904960c0c3548047031247ec8fa807b070e399203bc0770b7e172c15841418096462a03bc00b04960c4417f80b9018a18c43178077071a393a03bc0770016092c18882ff031202ac7cb861f156501de318862f1c9a01da059c79d0d6101de03b8e4f0016092c18882ff01720314251407781561a3a005c0b31eae02cc7a6814b001602cc35481410d6a01940a385cb0b7e0abc256862d0c620c64045862f03ba4b240ab91d7019602e40c381e700ee069c11380a502de04dc732415780ca171c2df802b03ce07ac12b854c8283052c35a80650166050405c807b00ee055c0ac858a82af18bc8b683c28283052c35a80650166022c318862f0c3e055c07a816f0d22050406f838700f50b2e008924f0d9902ce005814b01560bcc96486cb05963a0c7068f6d1d9e3ce402f81750722021c06e8e5f01da048405981870ace4892059c14b1d063b3c0058f3901ba3db404380ab1c1a1ad40ba805f25921b2c033808b0c6218bc0b780df00f645b41bb85611ece3da405983250cd10b2e005814b01560b2c70c8f3f1daa0e4406e83071d12398c07680ab1c321a4408f805f1daa4a648e642cb80160bcc964862d0c620c740a5860d0595159e1e492f48ac3019c1e280d104ae1992165c0ab1c0a49d46f88df703020c1c1658ded01da04840558df100be4732165c0ab1c0638146ed86310c3e18540ac80f51bd208ac8eb820725162c6c0c38b2715fe15842b382cb1c3d0bce0a580ab05e63834306c3910d921a42179c14b0b9616fc15a862d0c62002c18e80ab0c5e16dc2e482f31c323c4479f8ed51d121ad41c88299060e1a44731813b087a3e3460c842122da3dda179c14b0016172c2df82b50c5a18c418e82f307221a4409d85b70c191a5635c81948d231ad403286310c5e1cfa1c8c0f5026a394c8eb42f39dbe051c2568391010e1c2404b80ab1c0a49d46f88df703020c1c05986910f3a1ae491a82be807b03b40908116801700f40a5800b1e9a02ac70686b500ce039403b824902761a4c3c98f6e801700f496480670296051c31885cb0b7e18b4005831b055e4ab4256882b248a08b4179801902b20384948807b0b170e1c0a0400b807a019c0a581470b7e172400584ad248a006401591d70172061c179927100ed0bce01e92c90d29002e01e8249001603940a586b500ce01dc09d85bf0b921a4c226400b852a00f412492c900ce052c0558e191bee37c4701808702ee017c11e85971c4e0f2c2b286931c3e191417992ad1a3e080c2c5877d0f021e0c3c687570e1a1a9c34c86d9016607dc0c7800b022d0bce2b283cb047a02ac6f8805f1bee05dc04382b705e62824059812101aa37b40ac8de88d27022c0c38e6c85e71a5c3bf870b0d261e7c32f823d015637c402f8df702ee021c14a808b0c3e0c1417986451c3e061c0ab87a11c2a)) (q (ReplayFast.packedGroup 6 0x12fc2698869105a1bc4379873910de48e4484927b121921be30e85d7251121a630e85d710ee21a443788750afa489a947c2bd05ba3912945c38f0ad14a262be862aa50b0e3c252528188b649ee1fd8424a4e310941fd889c8adb07c42b65265811e022c2679264a4df1324365526d884a49ae14792698de61d1a722c089004a00540458e4502c9499620184bca4c70224046822ca4b300cc03552579cea08b292ac7350e05494636687190a61493e29085d2a49b005401381ce9deb02240468ef4a497187436852478c3a483a922c5eb24891be637c87b48cf319e414f521f8de6487a922c29f0c0219e633c879a914f15dc4535243811e022c20484bca48317ac140828f0f460a7a91cc90f08b2242291ac89b08b2227a917c089011613640b5522d8bd60a0417191b0a4570b6c139831ea44f11641fd8f0d9e1a1b2a912cf770845488e2fa847d0ca6184290fc79b0c05487612781af03d1486e90c8116a42f0924905521380a60292908caa515260cf454251df8c2e15dc2c091dea41f15dc0f891d924f20b4a0dac1b5036e174a905c1a703d1482616f8f88872f0f1c19483750e560e5a32dc061033a196a900c3cb0652151c1ba43738a8e0dca8ffc3a1074e134476a51fd810e0f2432e412b8256046a8fdc5ed0c9147de0258078815302a43c751f5a2a6180a8f4c5190a6d473e15f8610a39b015408951b5849609e28c6c3fb22b9461e3448094990f010c643517984aa079a3cac7950cfd45de02f9224a2eb149c2fd85d2a2070c94191910285f305d4928811a84a3061412882f88ebb131c280875d0ebe192c33984250b4618028b9c46b08e60d828b7c0e1014945b68cb8712a29b0bac8a4914d235545a626f80a302dd45661258302a2af37fc18f51518a061cfc3db514f891a3e7e26c85129f37194c31f4f9789aa18fa7cac4d508753e4e2fb864f0c1d3e3e201843a9f17177c7c54f8d814608ba1b4c2910b5e14da1afc35f00360da27c5c64f0c7d3e2607180a49f07014c1dd8f7f86560d827bbc7390da53dce267840308793ade2b98eb69edf192c3b285310b5a108a1d8c4cb06820ec27b6c40108d610f27b4c40308813d9e17382d69ec315dc8ec870d0ad93d4e2fe84529e930d4c21fc401087d3d1e1a984429e8709ec174829e9e7f1b3439a856e9e7b173429f853d00b20cb41b04f39880210f279ac3570a813cce380919710593cc632a863e9e5317f41574f2789c212e2398c70d0e613c9619b843a9e470d4c29e4f1f8a4a00c278dc4011e33137421d44a989c612a278ac7390f321802788c083010e3a541fd874d1e1b1d042124f038b620b6277fc5770add3bf62f386009def094417f4ef38f221802770c6570c7d3b7e08884409db7149429180309db3116421280fd02dd3b5620484b89d2709b47494e9589863a52769d29d06153b4623585129d9f043421e4ecb827205a2763c62b0b3e1802762c7230e9d3b0613e82d8890b12148dd4eb7810e021474c4eada3d61802755c74d1d4719cc3004e9b87aa0fd40684e998a3215ba74ac3fb09553a3e12892109d13021c1e5865c9d0f005c0e5409b89be026c16e8e8e9d07134425e4e7f80aa073a73dc3710e3601ba73cc03b00be0354049803d014e1a1a73ac5e1039d39c626c816e89e313c420484b69ccb174c0d680310a460742731c1810532045a72fc409099a13ac25b46aba4721aaa3d4c2050f51396e1c3807e9ca700dc0374e4f8a56174a0abc29902ae487c0ec4e4d865e0d82722c1131c7713740b54e2d880210ea713c2df04f1388e1fd84a49c3f0674981921703b138768be82909c330c5431f4e158b2a18fa62ec0e500923172708c4c10d95093612682789c1b09e4704c0cf07ed381626d863e9c07166431f4dff849606247364ded831237b21a7c46d08020d3a6fdc2df045937de0cb80950d121aea6f9c723075d37c6265862a9bdb09648ba469f8d3e1a2a6f4c27d05a5378e1c2807c9bc319f41794225844a18fa189c3130591377e03987af8f5e19f26eec02f06c5376e34186bf032d332e12c859a990f10840814c6f8cba48aa62ec1352475309693e92d9029d305e3508666980700840e54bffa42e1b1a504c5df058522c62d986e8905700ec04947a784661e9a414d17f0a6d1ffe1a887b1a2be14f23d7c0a702311eb607183bf01491eae345925324f91ea6119819f0f4f495c0fb432f865e0cb42e947a580d6486435a47a38dea1ba23d0c73f0a011e7e39b86d28f3b0fec19d84228f2b1a2404942b38bfa0ad2155c2ab0b8a0aca3c9d25b06e10476079811c82ff05fc901478d80c2461a3c5c61724d51e1e06a9262800b018c0024785810a4ae23c1c063251d1e0630b92688eff020495f477d8c2e453a3bbc5df22f100f60ba803c823305d408c477182ea4bf2338c0810ce11dbe30e92648ed318743d7476781563e5a3b1c05503951d8630b91e88eb3185c8da475781763bca037c05d00dd01ae02e806a80e30174038406d80ba01b22b8c6190ae115b630c856c8adf18642b7456b8c3215aa2b4c6190ad112a630d84a8894b186c25245358bb214d229bc5d90a6d076603081d883ef02140fb414f8106053a1b8c06306e1024e0408092872b021c1ca436f80c60dba1bac06306e90dce031837283c301840f041db80c2076a0efc06103bd047602f811c8237) (q (ReplayFast.packedGroup 6 0x16c89b8139217e036409387f10fea1eec8e585e90f1e452c3fb91c90c8e161417c53418ab2420c1bb930f00ce016c1bd837d0ac64d0489690e31ef604e485e80d9024e1d743fa87bb0a8e0db417c93458efa1fda9a0c37d0ab2420c1bb930f2666430c1be930f06ee420c2ac9333019202dc1fb83bf208e034c1da913d078e021c1de8f9900ce43a489f837b0ac64cac02d81270eba151c17c9141224e164c31f93110bfa4cb23aec9510fe21d7408689248ac7425499990908ab30ddc98780c9016e019c833837b06fa415c836906507ee0ed41df83a920d2405c04383c7065200cc0698555268241bc12185470e5e25442ac85630eba181c492879106ae1d942988948a6834134033905720b7165c82d823520a6016c98281750cc11cae37582928aab0ca41e380c9018a151427a84930e560dd22a8c5550b821542841d08320bd42be88f837d2231420e1bb930f2682047c23290b106f64d1424884372106049c8575345a10e049c8595341a61e01949a081450fea118c88f534186ee4c3c9a08491086e4d0e88a837b22314d0622a8471261e20bc3ae8818a67f00cc04a868b267b4a0c035533b8bc218fa99cd2e70c0d4cde2f386468fe718a425f84c70fc6100422083570fda14c428c87f2a66b088c13c42f98532090417c466d8cda0dd2999c139086e1242395c72b07254cc617391c8a65f031400f91d485cb0fec211873d0e9249e4253814d032a0b94169532d818e0314187c30f06014cae06480c500ca187c27a868ea6531e44993c6eb05194a3e9478606a64b195c8c9469f812a1a7c0814e7b898e140a001c00f000639ea991c64f10754c861a186dd0cfd413e032904ea63f13043c5531d8bee0ae4425531b820210aa404c29910114c662638422a34317d48d048b191620a32783d2b90519248e78382648fc31f8498a89228fc31fa43f0931508ae1f8a988c0c9018a4c4427a530fa61e4c5e2fa91baa62b100422749239246117c22d88f89247248c23288f4a627194c0ee53118812113a827d049209e3ecc0328fc382423f0a827d04900ca3f4a824d04f024e04b4824504fa09e048c838530fa61e11bc9889313025a048c83a5313a61e11bc08f914326224c148295311823e450c0328fb900ca3f6c03281211f99450e00f8013022543ae87591390a8e450a987c47d0f8d4c36174875926170c24984c7150f711e863db84c90f4145a616f9168a60f23e43f0819311b14c16093812d20994bfe3e886a70fb14bf6269863ea5f749a441650b180ca42147fc812721614be6033889aa4af18ec92b5219a432046a002c00503b546c60bd817d23614bde0ce824303b5037e02380df00f1378e0268de2a5eb02f405d8590896312c48ea472f872a162436f872e823b05ec08e52f388160ccc2e94c2589a20e64278470b82f603cc0908c248db3037c03d46cf8a8e15940d081db0e161b3a0fbc1f70db21c2e3858588a5e3064c977ced30c0d4ba60a382d4904320840df8802a5cf1e443b28530a5cb15f41d752e388024b862fe85d2a4e315e493851858cb2461296fc04900f90da619f8369084e16b42d8853725720a3a1b4c7430e8e1c643798368a5bb0cfc96dc5190a614b662fe929aa5af168c2d2926ca53710242295271867a14c291ac5ad083614da8bec5210a791cde39b876a9eff14fc29e80591efd43be3668723076538ee2fe8448928b130427184a492770b7c051822a92570d1c1aa8030922f0ba418548ab89063dca453c5dd22f9226e290855290ab3bd400e484b8ca6183a419d1970519007600e880e813743c481f820721f90076917801d1066245c047808d1136215404d92651276212c48d8e3b12b1212e26d884a8137007444d8945013624ac42a895912c2227e26385db113b0a041759246913720cc437c653107717d430747d7811e022c26984ba8137007441988ab245e026c44e84d32485026e329869d1076226c16e889f0ca6030c05a92230c261f5c23c809b0f9f137c1fb409b8bb61304453861d0112022c0b680fd1eee4a0200ec9170f9e026c917889f10de007271dc1f1071e43ba484c7390845026e3e78917013621be26e884b85ba4b5a04dc09b109521a639f8506813713dc00ec2810bae187406180c1017e0074044808b05ba05ac0b2809b097e134c07e8869051e1bcc315857d1211212e27b85d70c3a022404588a705ba212491a889b098e1b4c39c816b02ca134c07e927090930b7441bc089011638ea3e7c83b0f9e20da422c47b089920de42285eb05ba48bc424884a8f9f20ec044808b0f9e137443747cf89ba1f3c2eb808901160b74917816d109603f48b18837251f1e44375882c90df0b74086816c90674a3c419886f1dea4a6a96bc5e31dc14b4614792cb8de61e6c300529b907617ac16e922f2536212c4228849898e116430087910c960224045816b02ca134c07e927b10914b060448015011a009c0e7822ca57f11fc21d52bb8a664ae638c86ee9deb0b6c77a52ad84f60a3a437c86f101d4a6e044808b09ba05b408682c4a45f0b74917529981fa05b2949c5f9089d3db626a8f6ca523465c353486fa51e21bc41952898bae0bac3be517da2fa1a9a91cc7910dd61a9a913c5190a65245e06080bf011e0c0c00549098aee245a437c2dd0186030405f801d0112022c162922f02ca05ac04d80fd021a) (ReplayFast.packedGroup 6 0x31c062805b032e1af4929803d1cc60a541878ffc80131734220400180ca0034284800900020be480b871d007e3ed403286650272450c21a932509cd00fe032900706ee3a9c1e6871d019202dc1fb83a900ce019402d83231f723f3409c81831fb63fa40c885970b263fd48a18235086a18fc0b08fb102b6020401f87871fa1064603380650aa2405402d82430a8e24fc3f887c506ea49740c8925ea0af136c826c4010881405e000934685f3000403282f91ff53dee2fc855285f3000417c85088a23144431f471d80ca007c00985e320de37aa336c3eb24110be6032908f1f71000633680390002142400682f909ee42fc0bc8f7b210a036438e4f7b8a22143c0558f8720ce18fc09c8f7b2285386626f844085f30ddc00080090a1200349a190670156138409c82f908de450a17cc13926560be2572c2990ee11c760938dda8cdb0024000910f0a12418c09c908d2172049c3e343798f2e181a000c00106f6002485e81272121000600493430a1200241bd800102724192000c00d00120dec8488183079a1eec033805b21c6000488085970aa20de489842f9892210bc21a8453264a17f416140098a1200241bb80230026032405b917307ed00260048509003e004c889800d05f22b9218bc3171c310be633683a9079a019c82b904d076a0efc0c19069202e021c01980d30e3a480417c471d81a6021c0339057018e016c010871d24ba1a2492f86710476080c0fd9058a0bf06740ec501383e2451233bc6770c0d40362e685c108a53dee2408f7a95cb002457285089c4f138c3fb4ae5a3de419a004c00922311566379829280134d1c00683cd06ee008c009855906c20efc1da850900ce016c82f911d2116437c81f80870306034c00490fd0002047c9a2400980ce437c845802300260d841da911d00b6165c89091430486480408f80088ab3142421b905e8aab17442e284528a13003421cc4e108a10c563018145a38a0a3a000c0db046a19748bb867d000201aa099c37b06fa44b2006c3770aaa04cc809800d028a0dec1be84390ab20ddc1bd837d0872386c32a80ab0c7e019c010831521aa430c8749095006e0364093806b0cfa48f42cb91410a8e4bda21cc4390a1244aa2acc133202600340a2837d0ab2031c0628067215e430c8749095220e036409381750ee208d45728295061e449a6edcddb00d515661bb837b06fa386c32a85589c3740f47bc4559815618fa18ac21f0ec505168098065062a051485887c6862b003409991390a12195405590bf21263e1c06c812702ea0c5431f909300ce4394996855922450c56849806721ca0a543b891051f0e02ac06380b71c060c54713450d8152209a21cc023002610e426bc4d706c10de62a387f0801b04cc2aa901308a24d2c9a083770a1a14248e98065001a403470d93511f560de47d4500d80ca40f49a88fb0801b019c0328fe9268201949a9900d23a60ddc81e91710102019402d8fcd1fb604a40ba80d52406165c80a8243079e151c006520380ca3fd40328fdb01aa3f34094815b240613ac8b3535380ca40341bc9006801b45dc004800d06e94d4600992090c7d386e0328e1b1c260de4707534f88023e52901c06700ca3f347f48fdb201e3f4411a8175010e0f1c901534d80ca4b2c306534b87d604ca9a4d21f255940f601180130bc617841b250138266019481e850b2025001e003858aa657007c00985e302254b2e064806700ca008c742807780ee19a288bc4c324f5423e09c92caa07b04cc2aa903d08d60dec285908f222d40f609985550a1640f2965c46b228542ee965882ca07b40f485d932b268b10dc8a1532b827242d28f7c437211d444e21b906f8272044a81ed06f06ee11ac81e9113211f04e48a1503d81b2008c009836107520efc8a18139267e40f2837c01f0026047c8f7850b211e049c85d41338266206a836c4db1c5941ae2d2828ea0b71e44808c6eb25591f0e1bb875d819202dc1fb4555a0ce04cc1bb80c9016e019c336837b06fa41ac8329057209a41b428587c307ee0ea41da83bf20d2405c1e385550066034c49f854705f3416c83741a58bea11d43289198834706940d185b2826713dc17c81330cd90026390925d2306497c004927c8cdb01947dc41338cda13dc995930f05f20ddc03281331c263fe48058139092210d499282c88cdb4c3c3364133a61e04cc336c463105d04ce17c934526921d74336854702651d761bb930f00ca4d042488435202a4cac98785e30b263dec31f466d80ce01947f4413384860f3c2bf9349261e0be4099837700ce019402d8fcd202215440ba93330eba1f148038191064619b29a4c2f9268f01947fd534585f201947fd813905f24d0603290108ebf14642b985328d5f181c3fa413380ca14143af86af02661f1c7e981391fb144d6290853ea10717342e0844e9ef70b74164458585b63b822b1c5170a6115661208ae485f31564841930f05f2158c7bd858508c6115c4948f858bf24c527bdc377019202dc1bd837d225a44fc1fb83a9076a155489e456380ce15442bf8377261e115499981391f0a0dec2b190e31ef6165c880913521793e1698780670aa215fc7c290e52126165c88290bf226b036c11a812702ea2b949a287f48b0b44d42fc931085f315648419341261e0be4231845708ca24a408687f485f3424c03390e5261e))))) (q (q (q (ReplayFast.packedGroup 6 0x3e9a142c17501da019c03280dd1bee3e8c1428fae850705d403380651fc63fc4802823501ba0f348bb41fb8192008c1d04093801a04cc05581db0232047c00080ed018e019c032805b00420a0c7eb8fe720063fcc0ba8323008603740ca86890cbe0be40ce8fed1fba07ec101821b01263eb210ec21d03f50dd60e585408507003409980ab03b6046408f828300010b9626f83c2850703b4141428583061c72141c065016605d4142828301ba3fd2142c06700ca3fd411a8fe885070f1c8bb421f818e0314924800a83b703240328023010e076c742866883b7087c043806503b60ee480741db83b60ddc06480b700ca0fdc3df84830a121f0419d8e0e843f02040328fb083b7020404280c700ca00840ed8fa505be07ea0edc083010e0194009815d24120ee47e741958d4a49f208cc0ab02660c3c1bb80c9016e046428787ce8233019471092cb1c064b2c0328e2105be1082059c0651fb502ae006837701560dec0598119007e42f208cc0b300ce429c059800d06f6000401a8133061e03b408c90bd0156047c1bb903d04460ef481581db2142380c10f8420823302cc09980010232065406980db205106561bb82230752047c0ca90aa8447032405b802300260fdc2418360832b40ac179866d0cfd0466059800d06f642f2059c00d06f6047c0998377019202dc059850f07ee0ea41de83c1050902ce006837b000202ac08f8133061e0ddc06480c7016e0084059819505060fdc1d48119007e0ee417285970b323df489491310c7e0f1c194854704861cbc111856503f643d2172c377007e440208cc377019202dc1fb83a906f60464142c0d9267e410a08cc377019202dc1fb83a9032a036401a80ab207a046435291830d121a0c04a9303206e380c210821f20590a0e06c811f0046004c27b850b090607cc1f5836083e705d407686a30f5e44ba01fd03d007d02ce006837b0002047c099837708ee05d406c803508aa03b406480b700ce016c1fb83a9050a0dd41da84392062439c04a869f078e0ca434586870d1a494c33180b30e2e197435f87af007a0a0c1ca8393032e07cc26082e488730204043902e86eb019c8714285819202dc1fb8067077e438a0edc19d0102034c981867d014e48f432d927d06d602c40ed414d8c96108a099c13300021fcc091800d06f600d41be80ed01fa019c032805b027e1eec21c880b1eda13ac3f187f70fca176c1fd86170986108c39e8749094a129c1e3832902f649f435286ad246e197c39283750bda147c0d185b3214a0a140a6480b801a0df489f413386ee032405b83f7075200343f9837d06f6386c0008123015604cc01f904701a64cfa3fec451019203147b984f48fe700049a0812501fa0ddc032813f08a2474c3f984eb26a640f401f932f0f891fce3f4930f08c61fd23e2c0fd02c91c7611a80dd22ed0c3e00080fd209e01941878ffa83af00ec04080ed02ea025406a868b0d0e494c331865d03ae045a362c1750f56025201fc0c9016e004c1df83f72412195401f863e861f0c3c06c90b68a231b140e2430f861e000401a806a861f4d0c33e80a70cfe000401a800d06fa03f41bb806700ca016c09e87bb061e42cc84390dd0a2200f40ba80ed22360f1c194871c8f7b05d4076927c8e3b1c7432f430f80ca000407e813d06ee19fc344800d06f600d41be80c9016e1ef41fb87e907520efc3e2830f09c24c3c35787910f321d9439f87f30a011f16838809520311ef634186bf09ee142c1879071211205e40cb430f800219f405380ed061e42d43d7c18324f90c3e18780008e3b075c32e466d806a461a288c02300260ed48b38f7306c1139e26e904c89af087c26b400d801a42fa0cac0ed03290c3e07687ae832b1ebc17940ef85ce1432006c00d02ea424a006c00d00020ddc06480b7061e0fdc077819509ce144426f83a900ca1994701812d006a41148828095257a0bca288c0fd0c7205ba273c0c9016e0ddc1fb83b907823e1c03286650c7e380c2c9913b048604b406c805b226644147448de0832b019c87240ef81de0ddc06480b7061e0fdc1d4800d000204b406c803500d619f433f80a70d12025480d811981da0462077c0c9016e0ddc18783f7001a000409680d9006a01ac34186bf032a0c1401a80d9025a01ac33e83bf077203f406380670026008427387bd22d205743fe81cb03f6202c28880ef21ae081486340ef8c3a200c2ee866d213243240f880ee8cdb150c410451180ce436c83e90ff219a03b4881865a89cf031c05b9334861f139c18745098a1e1442273c00d000204b406c8035267a1af226bc0131805108606380b7062e09e2187c4f7001a000409680d9032d003603286650002004c7098ff91f8e03b4006900b1faa04840ba927d24a61af4187850f084203547d5866d0a21108627b80651f8e05d40908196861f01947e380011faa05d4076812124fa1a941bb80c9016e0fdc1d4868900ca3f1c7ea80ed00ce3f9407e80c700b600848b481911f560efc1dc90012012010c19282f903f63faa17cc0850342197a0c8c03b012b035404a400d86ee0644209802300260194210900106c2115c7e3812509be0be40328fab01fa3f540b780d500190be61bb802300260efc1b0419180ca3f1c092845501fa04fc3f184dd1e7100fe011801309aa135a006c0651f8e05d407680671fca) (ReplayFast.packedGroup 6 0x15cc74c4fdd85923baa7ebc5ef05d219227eac5eb0c053f4607e814702d93f3e19983a69db3137c3c8864b1db13f262fc84489f43186428d85e90f123e827e2c45d1a753f068d38de89017186428d85ed10153efe1738827233637a27ded19f1d293eee41691c5104d0f6e1ed82531f5d3ed61d38fb186660cac29e41b7836e06a429f4faf840200bc1d34eab8bce11647558944904320843da4fad881a00c269fc45908ba34fa7d5d1a90c913ea61a8917c8f7718043c886eb0c961eea212c5b108493e9e22a926c9f4b0cdc2a04fa3a652181a3f9c6170fe53e863c886029f37179c1e687749eb31e443034f3f8da21b2c3c8919720d6180a788c5211d613ae67bb84289d6317cc2a64eafa32e0a4a395c72b0f2125161fd89449d4310342e94e8987f63a2474a4e9d88aa1142744d19d0845398e2068f529caf103407d4e1b80b2073a6fbc01b039d378601080c70401376e138822e9a9f177c7cd4cc59d82469c353480b901615c2054c0a90c0115c628d85810ae132fe063803098073c5421149a18de60a3a49fd05b2291218e7699148904319cc413480b8e8a1dd23fec5d70bb62f623f9c6d10fdb1e4441347e98c323cfa3f1c2e70edd1f8600088628fb3115c22c8d4e8f8710ac93482928f83000447a47af8bb21eba3dfccbf0b0233123d7c6190ae61eba3ddc4250b620a3a3d7c5191e7d1eae30b87878bce3ab23c2d1eb0c0d1e0e1608f588eff115c22c8bbc8efb185c3abc61917f51cbe22c845b13411c7e28793248e3b0f2c39746cf84661b3a38bc46725e109062f7914c82af09040ab470988aa1f8217cc06105f11b6626192808d8b15cc96e46af8bc64b8a1b9c3cf06e512a626084a8847b08f43c246a3847e1e0a34fc0330efd1a362eb877c8d13135495f40b3830e02ca343cf6d0ff919c632b922a8cdb15cc8f4466385d21d6232dc4c31e2100f602f803c8b33034c33844a581c21d5a131c083010e3ac475780851d424b2474e82631d72171c2df84a48a1f00840638201003e03148eb8e5700ca0ff416880f30cca008c30f80c9074e19a41e3934d00ce159c11a817b001649d493f83028a13175c8b140f9830e03e2282c0470db1135e15e92228007151c00144b388da38b2258c083010a3b02252c5470aae209224fc6170d9910e630b861b127910b62ee861d0d9910860df8214879b19cc30143c1834e079a1cac47f08063e521c9c47b08a10dfe12481ec86fb00ac00b81ce83d7069c0f5436d8b9e154a002c28d0b62108a001c00300090c3e1ee82f3831213d2142d11d22421594878428389aa10f211dc5fb0a421532111c5fd056108761a0833f150501ae019806a81f303e425841fb833a09040ec41f3899a068e20184b88267174c19781198a5200c2056c5e7015901ae069879500d502de07c84b523a902ce1ec84b309e9024e26c82df1e61016e2fc854c807f09240f4403b8af214c2006c5e90a2e4b9c3014001801a024c000805b06fa4252000c03b0266024c006800101fa04643e1809506ee0dec03283fd007e424204ac4df02dd016e0328fcc8077024c006806500760dec7e6403b8266019404983fd001a00041bb80c9018e02dc033805b0042068c7df8fbd01663f141fb803f07520ed47d08fc900760f1c19480950d0e1c5c1c98493265e3eec3c3823b04023f020d1d09120ea0ddc03283fd007e032405b83f7075200d403380d9025a407483c80950d164a0c98182f320ee135c83f41338126000408c850b026641d40bc9096826741d409680d9006a13dc6ed411980ca024c7e640b3818e0194010808501023f0410e8fa08127024c0008119026603f41bb80c9016e02cc1fb9057044502ce00080b3024600341bd8119026613dc28590bd01b207ca059c0010346048405941a38232024c099800106ee068c0fd8223a61e12420fdc0fd09cd076e26e84408347024c09981a308ea1fd20d1c13308aa024c08c86070f2e1c7c3c886eb000203f47b687e306fe0cfc3f6850b201a076c2a0419189860fec2114119800207ec08c81230165046698780930f7607ec1bb83370266115400080ed001a008c00987f50bae04641b283610922064430087970f1e1c7c3fb861704464be43f8836b06da0dfc01a81a30306060428641a389ee019c02d927d0d4a1ab4384865f076a142c85390c52182068c24f84e88447024c3fa802300260ddc08c8365032204cc22a86010f221bac2e081db0a7d046604981fb0266115400080ed085a04643f486af0f221e6437f873f0a0a141c27081830f5e130422986a50bfa48dc3ea87f7029e087e3b487d883f70cdc049813308aa0004076812102ea4c3c357879724fa1c7c8c1868306fe00d406c806a83b706e497f41958f22053626183fb029906462f285e925f21fc208cc0ab000102b68f38646815703f47b6409380020c3c09980ab012602b408c8377023e088c1d480651fb600ec07686c48233087c1bb8065007e3ec2056c3770266024c1da8222812702ac099811f000203b40068377019202dc0328119012602cc0ba80ad07ee0ea41dc81951f521eac0c8419586ee032405b83f707720ea40ba80ed00ca010c0ca8689012a3ec20ebc5bb0b6a114a056c11f03b602cc07684f70a160a0c191804303f605d403283a90772075c05683cd1bee3eba0ebc06700ca016c1428fe103ae)) (q (ReplayFast.packedGroup 6 0x10aa9d0c53d00b2072a9cfc4651a694e7606683f6a737175c3d553998c9e07729cbc3d907454e5620585d2892b12547cd534788ae4d1a9c9c33b08ae46bc0c853918e9a1d040c8538f89a63e2a9c6c33b21194e2e495853ca3c701648f18360a713137c7c553878992131c5e053858c2e18646ec53838da21ecc32653818812174a9bfc3d907414df630c86d0a6f7138428053798a42016a9bbc1010db14dd602d937384ae079a9b8c27b23454dae97887aa9ac711848604d559ac635529a3c3fb06764dac0c8838f0c964d1c8de536f87f60e3c9b6c45726d70cec21183af0e461d0a78ac5eb1e292bce579857d0aea2bea579cc3f0aee2bca78acf1503214d0e19d8190a32346443004d779aee15f42ba8b4a9aef35742bb8b3495cf35dc9a18ae68ea30fec3a853698c3618646d44d55a6d213242608d54a6d3355c2628d84829b053497853678b464232847c5e1211d3aae1c78eaaa5bb186496e4ec79d8e1bcc14685ab0b4a3ab2978d2f10aea15dc59b4b6196c215d42bb8b3896c335c42be8b60a6cb138c58d535da6ba27829b1c45908ba11844ed4c038b62169460153618a4a072a9afc4df0036027c1ad900aa6bb116c22f8d40a6b7365c2318d3693ef365c23389f6a6b3319422b8c328cef19dc213535784f617ac14e5355898e130c6d5534da69a33da9a9c5e917ed4d466d583fb1b291dfe3bf8bbd17da115c5ec477fa6a21dfc2318bb2a6a32edc22e8bd2a69b118c66c534b988e117461649f5898e130c68049e193fa278422b89f49d13130c744534797f6138c5f153458c3618645f147858bae1e129a1c57d17954d0626484c11785468e2ee91a2a67f186c30c8c589d8f1e6c763500ba0160f0a99ec4c5167148560819215032d4cd61ab932f86560e82972c79f25c94cb699685750aee2d0a996cb770afa3602994c46708c64c2e8d689e2a5ff177426487aaa5f3119c23191ad13bd4bde97b85750aee2d0297bcb750afa35fa978cb570afa359a7f5c3f90b623faa8fac4dd080247d224ac8270fe61e3c8a5849521b54b9e7eb82e926153fae7f58440a5c7051c2554eaf9d5e1b6a96ec6170c3636e2965c5eb205d435e30d90d6a57f14842a04b6f801a2dba95dc32b07494a062f385eb18e149fe2f49172a4d7209c92fd1550f2216bc993525d8b4a3c1a395c72b0c0d493e26484c11acd492622a922b81fa3ce2912c57b0019488e26484c11ac948362378696a40706fc50e51f588de10ea8f7c2490b3547ae8f584c5098235ca8f5cdab099235a28f4c2c50635479e62d8d0705d236ea8e9c5fb0a52174a6d6c1bf14492f765e284c517b935ae6d684c1099235aa8e2cc5f098231526d6cd75098a36b28cfd19f19d61314680519f898213246744da79ada13146d3519d837e286a8c3c57716a545ce2eb8eaca2e30cdc8895163a2a618027cdcf9b20d1453607e92aca287179c2f48d7ca14b429433641338bf204ca85fc573217d44fe95d8292940711c450144ff85d244fc27f84f906164c243ac513f85d24524800878f09f644ee8a58758a273370c2648d7aa267016402a84409ab736242628d5aa2631604834920d23f544be6c784c51ac144b62ba85731ab144ae1e983a2968b2d142608b46a25317743685127837e2a9233ac6750c05446e8c88efca22715cc8fa92daa21f15ec368490992121daa882c1bf1425440e26184cb1ac944068bf92daa1ff130c2658bc2a18f1bcc86350f58af20d0484650e78986132c6b550e580b20d92871c5e9205d436e2c085ed0c8d435e1fd908ca19b09ec3c48ef2a1930d047b750c78b4a0a32862c4c3098e2f726b1c4c30996131c6b150c38986131c6d650c182021eea85fc577163d10ae935842aa17318642ed90b8a17b06e478f50b98ad21dd439a91970e8a1b3420c828ea15f15ec0df90ab8a2e17a48aa45f184f617c42d950a78ae615dc5714beb88b22faa78fc5430a7e0d6c78f50a5a5720a4a84cc6170bce40ba84bc5fb0561425628a81b90a7d1dde23e8776a127173c29e5091881238ea847c5fd249d42362ed9224a11306fc80dd01b2291416e5fe858117e92ebe82d8bae908f211c575508786664112842c489237541fe2f48602a0fb06fc83cc27b051915662ac862aa0df1b3439a9068a0d706e489a43758ae60dd2199c02f00360cca834c51b0b0215a26bbc5770aea2b6a5b4c0e904f12cee59d857b0af22cfa59dcb690afa35da1bac5770aea2cea199c33306560dd2148d2b90521419e12e8226a0cb11643dd50638aea15cc67647bba5ae1eea82dc581175141662ba85731ad941362ba85731af141161e983a0a0871bc437987390c5616a421450318af20032817c5dd1d593dde7bb842aa05728ec5208a3d0b0247ea814c5730da1407630c85190ae645fc299501b84f64ca280cc5210bf2174a80bc109006140568e28606a01f403c69e846913f1403e231846713b9402e1ef83a69dbf136c1ac8ede9d471c042f38ea2a0130b6c6a74f2588aa3c925f8c5d70bb22fc2803c2e310c54016000890492070004481500380022362800c2e910c523fe00088fe9ffb175c2ee88809ff300ac0168201019e0e9a7d7c0cb019a3eba7fac18505fd3fce073807a9fe3051c7604fed88b23b643034feb81fa0a3a7f4c27b05213f9e080828e9fcb11247f1c5cd00b53f860808de69d33) (q (ReplayFast.packedGroup 6 0x23fc263945b85ce477aa2cc5772119303e2eb8827104250cc3c8943d1756303c375828d041a1eac2648a70a8af181c3cc873f158250a428041b7836e1eb2a2ac445088e06b2a29c2e70ce951462fe8ea0a89f2cb422c8b2881df03bc0564ae585122b928e1ce6323861aba3d6c0530f594ece5988b6308ae2d32077d3b301de2dc293fc5fd089d2dc65868581161d1e8693f87a1276650cc5ba858116e14ece9d98b228f4302b45a0864d0f422d8a93fcb1316ca2de45b9932d0c3a50a493f4fa18bae3e82a26c409281d512e5b184e316b106de0db8f83266b0f4c99a51d187ae0fda572c28b00611b3e1ea83f6836f06dc11081c70132028c16f85e10d9e47448d682c90a0a0fdc06780cd03d20bfc572481580022052a24c25703d11b3e2f082df036e08848e8821b038e02640518f3d0d9d474632a8f310b3647440054d2fa892275c2338d2ea893118422c89da8d9f0fdc06783c507ae0f540f48f530582448488e911921e243f436790dea88f0f740a580cb0b211936323864d0bda33341738d18a88b168c21154378a4a14fa0dbc2df0a0a1784a1b81b71e6250c616486a8836f50c426e82df0bc206dc9518e02a883064c2648506836f028c04c82df044e06dca205443990a0bac611539f88ca282a9aec4e1281d27869ae89e1273e3652a20ce09040150fe0a88168a87b343c2c08d0ca3b7476ca1d8821175a09f4642543b975609f45d7543985ce46ac95082d6a86f46b4a1854358aea33aaa19c827015a14343cc82e70e7e327c3df84c90a0150c602980a3285f0d84291853ea85b02b42868c1f05d62eba60fcc210b02307a8edc617181e34745d68d111a3233cc2ee90db099215d48ed4c0f904e02b43c886ff05b22ebe641858119012eae5d78baa981b209c286878f05ce0ba48a58c0f21b630323dfc7bf1981327e64f8ca0a85733442c08ccca853131c2648d60a6df15d49b74ec1a28a3b045c35427836e0802a12c2c1223d251e496895d08b2251aa11c5fd081a0a2c2e954078c92501c3234ae5a16e3fec845910d21fa2b9486f542189ba101c018810908794d6e22b8c92a397117422c8c8c98b7355462d8d10a28f1d1c39c86f30f32451c5204d1ba396346c9ad5417861e0acaa00d401195d501e7eb82e71812138c603540199460cec6494751998632e42718750a6b32f646628cae9f4733546628bfc832b181ca0081951f454d369ac8c4e99c74d346718cfd08ae34429a6d34d08ba116466e51cb9aa6369422b8dcc9a37117422c8d42980b3bf4602876098b7316ca034c1ba82e3bf43c8864b0322306c9448c7a9a13348468d8cff1a1206548e5541f85ce0b4aa0ec2e31385506e02b8112983331e41758c18a8330ba41738c10a82f30649448c78a82b32bc65c8ca319864e4c6494c5b9a0e138c6884c4198b631046278c3327263192602d12f0f220b9c3258c050322301aa09c2e7116d50468ea8164a81f134c25b433588160cd2a06c6a705ce3f0263bcc7518f631dc9c98c78982741e4609540ba472209a9dad3b51fad50269c48f8b09a60e7aa03ccf31a0e33f49c98ce2a80b0b9c8fd5403974a2e745d18b9f1742138c9c94f3189b23cc29a9c41109714cde301882726a5208641093369f8b3f146c74fa39f462f6aa00cfa317cd4ffe04c822aa25f0ba43b050e7a1ce44ba89fc5e70bb2444c20e87f2977706fc89f499f977611a44cf53fd977e11a48d689a293bf4ff422e846113bd4ff6699846913e522c62f588b0a7eb0fe43c453458bf2153a5f1c51924e12f2e9a28be327ea2f2a935c1bf24d54fee0008840a7f307bc1c5856ea7ef14642b44c398986132c61c53f5898a3ab29f9c24b06014fc630b86191b454fbe1748308a7db0cdc0064d2b868234aa9f5c2bf0c1d4fa60df8a18a4d349a40c847b58f6a3f5a842c4d91f1536362fb90849ad335a426184c51abd35a66c684cb1ad134ae19f8d2aa7cf137421e450389c6140a9eec657063919b613d93dd25950a460df82910cd94f9627191e8a7c70d2419a5397a72e114a9f0c657232a0c7a9eec45527ba10f29efc4c51ae14f7607e91a2a4bb497429953db8bf2174c08cc52702314f662308974a7ab15ec9ea51e98cae1e3c8a591c905c247a2054c5e701514f5e1bc85329e4b131c55048b1837e15ec2ec88b107f206fc2f5827b051a1bbc37987190f3614dc79286009e0f3c1c33653d58bb206fc36593bb8e66465c149828d01fa16bc9dd8440a44f15cc91353d388aa3ce29e8c46d1e711d1613d85ef0e894f3e2bd857316e944ee271913b0e790de638c8378a2a7454c30350cd8bd643325a5c57b0ae62d2a913c60122a7454c9134429a4d210a29e6c64f277d22c613d88b0a187430c6cb409f952e13145574095813e02527f3c27b1fcd4f2e0df8a26a793131c2608d8ea78f051c0b453c588de3ce28a8d15123554f0e28b8788a7830aec30753bf8bea11bc8cc442588b6040436591a30e8210929dec4c7020215629ddc3370a6d4ee62638b44a76f198c9dad1a920f14ece2c08b209d5f14642b54215837e3abc10a51018c3244029d8c4c709822f429d7c1bf1e0e489a9d6d1b3272345b41474751a7221d429d5d2b90a6d267e8d6899ea7530e3c1d753a78326261a247c48f23752cee1ba8b3aa03b176480e404f82d205ac0278112a74b04043e153a38202) (ReplayFast.packedGroup 6 0x1fca0f0c0ad09c64bc43f941a189c21432052c7fd03422d843d58dc919862d8c0528bec83434b743fe81e125ee19940e981a103f102969a88d731b8a36ac0f8827d0149129622c8d770fe5058e6d281631b9907e65ec8bcd17ca4d1c5de41e18a1a138c9b541b7800e078489a92f509be134c32b853f0a864744291918f04de0d840db859083c3001c32b84df09a614fc2a1859b0a46463c07483f706c206de06680572821068665c945f1b6d04b609690511f6e049c825419984e608ba096c1991f9604b483941998242048c7ec41639bb2354c6c1936f1b7502961c7880a800f06dc32b82dd0a0a17840b184dd0c7e171c30f81990a823cd4029912b001602942b082dd06221834003822703f24a52052c671094a02920ccc1b70cae178416e816309ba18fc2828b590f3a1a6c28281b70cae178416e84dd0c7e128c27b92cf0b16021418283111d6a18342b381d524ea01840d08f6d02b204341629273052a0bd494a81990d7a1ae4946865d03c20f14774469b80a2195c338831f0396069c34d807696b306dc32b85e105ba058c26e863f0a0a1aa43ce83110c1a187c2df85c9252a0c3c229479d8cae178416e84dd0c7e1a6c00541d3a5ee199427194150f1616942f6920f1ba9058e0db816303a6137c2a18053285d1b0632b8273044e1aee364831c8ccb2d045ac8b4d28963f1217ccb71160e138c410426796c21eaa0e9d1350cae0b7418285050112178431f85c70a1e1aa42b085411f06002c188860d094649d417c816905a205cc1fe80f30cca13dc0cc86bb0d8248dc373814f0ece001c1018099044e099c6f6921d1ce5001e0e980068ccb16fc2e49333089d0be67c1800b244251948c780a303fe001a0b1c1b705ba14142f0816309b23cc417c945c82c701440db86570a0a058c17c84df06c200bc3ce81ca85f3195c33287ac82c706dc32b82dd0a0a178417c81630c7e17242df86a9194a12442274ca58b7e172409c844e85f306dc32b850505f2137ca30879d813209cc8e846e18dd6192c37086a718362f6c5df833b179d1b866588cbb192a1e7465243919b2a35cc5f68d411b56330c19d92690d4d0be696780510cae0b7418285e10c7e187c30a86a90b160e4402194670396080c051827322561834005866904663ad4192856702d249d4910826701d60be4370546785ba05a4a32c02f0056187c8ea9221019a518e742800a86630cc41cf546180a23e22a2fc27d241d4d2e5f28b59197236e46db51e7a696118c6194c4198b635548f382e918ca138c6204fc5a7262cc2376c6ed0519375e87392dd1f8a1b443c886030b46450c2f4915d1bad51565ab858116a91ff62ee87fca8870fac7c4543b84463ca4a06c25503d14fee12c85908e57209c395878f229640aa3d0d1db0f411f063e093faa3b7476c6078d1d03e23212607c0ad2876303a9b2c2b5058103ee08280fa82a3054407d41b7a8aa0144a2181b703964a26292853c9757209c5d5868ca3bf50345a64f438bde3d0a639ccd505c631ca5d7cd1b175d320667192dd1aaa316c2f391df0f4245cc610c57d14e1307e9b28b1c975f23fc96e932d0f0a2b4a577c2e7061515b63c886eb14821a9c536456989a6209c6c4879109c21bfca0784b90716051c2b48c1f0ed22eba2b4c8270f221dcc2b68aff1902320c28d85770ad115b641387910ee64a245798c210ada2bba7cdc5771f35510e0db85e105be510c798945d8b8e14f2a21c0a328860264a2cc5c10b9a1b3c2295455836e150a8c0c4d32301510e0db853ca30310440aa9181287f4dfc25e518189a6503c25c83a102aa4602a1ec5230a791e8e83c87a31e8550b60a984b8a833181c0568bab8f222eac37586a7175d416e353905b17f130ce6148c2d08b230ca8e8d1d10b354abe2f386791df9477e53b84e314e906de0298505011217840db913523be136432a87ad05be02640e38221044a19942cd850f255e0d342c7803101a20424a1f46659f0602242f082df0146026410d8221044a463c2cd850f0cd2002c2c592210c1a021c6f6804f05a249d4119866507fa1a3c08f83c702fd503667e8caf1b422f646dcc1f1281930662f38efd0f1e452c32482e1056a36e460c5147a28e108aa03c5fb15ca174a9e4d4192885477e3d681b70bf2148405180990a9a16341fb512585ce3002861cc19287a362432284e3224a43cc2b28d049833179c30080ad0f221e3c270864b229651343248c19032229d26dcc5e70c0202b43c784e122965134a034c058582301488648f9a8aa51322cecd1b11fe23e42ce85a31b7236941fd8dba9b734b743038ead0f2215dc3258da3032236e2611c2e303e231c260dcbdb03222f9a602cc052832430c6118d11190a227c68e4c05983636242708645289a30126c4cc0d2859306e67193c90efd30166028c1a9a97100ca0746778a1a19dc6808d8909c62a8a3ecc4570fb2477c6a5535b99c60b9c861935b19854f262f388270f221bac8e582e71f7e1a9c1028674a397472c551846319154c668468577159d430e67e82e7195d36266c585811b11340630387910c961a3405690c31546064468082e71965430e2719319194e0b9c67a48f9a5ba23fc47c8dd928b2369247cc5d70c0e23e43c848ffa792430a47cc64b08461b442bb8da291b302ec05c82fe8f831f048028ffd0002236445b88fd11f2)))) (q (q (ReplayFast.packedGroup 6 0x19366618bed1b7237221c8cd1d175a3464642857704fa17b428d85812171074e8ef935526320fec9a58d06814b026c569809b270a06dc97b87fd0cee1b2c8cb86d10f6639cc0528f3d0ec6150c0dc81d3281e1384326905b2855074e33b87fd18b638349a5839105ce074a3b1c1b71ce6375400391e30a7e148c1b080571b76320438ec63702dd19de33b8d950992357a33bc4c7099635ca32ec1470f891676263936d075e16a43cf4501998a28fa0cad4291b2e132c6ba414b811e197204dcdd5000e178404d9005029645f489a8e73066e0d6c0dc86bd03560654280867707f210242ce46778396009c35e81328b3b23fc8a38aac8a0318c4943800a832b44d4739917d06b6072c01381ab0d7a401433b414b813640140a58dd5000e178430385010f221e64375864b0e961cfc38e83c30b3a0d6c30f8b65180a065447c81ca8e3b3cf45d7940f09c2515a280c14b1b560e2c0db809b1baa001c30387910f321bac37f87730e7e2fec38e876309c214023b1c79115021bfc57e81b90ad902966d5833326fe029204dc1b7013645f489a85211ce60d6c0d581cb034e1d8c9a2857f066e17e460c4763a26a39cc8be835b0396009c01081ab0d7a19de2f08dab04b7187c3b1419587860d2c29f85cd097a490c0aa8f1e814b3cf4843940e8137029430f81b70f82052c6ea80070bc2026c27080ad01de36242bf8c050b36111c222863707aa490c279816b028e02cc0aa819507860d2c1ad8ae51cca3a0a0cad4330f41026e052944d1baa02947db87d7036e1f040a580070666065478f8b7104b610247a982c10135096e6ea80a51f6e06dc3e087d70666065478f8b7103720e6477e87910dd6052c1d083b50a7a17341f6825b1ea615fc5768760832b0f4c0ca40a5814a052c6d58dd5000e0f7c1e191e10c8219dc27a8187288e05ac65dc6370b3530168839047041e081c86a8b7121f119de0db8dd5000e052c6d580a507860cdc65d935f180a3d4c73185fd07f217342e88d010a7e15fc0e5859b034e18dc15a82e117ca4a6433b4c0585f6301265dcefd0f22192c0778e3119762c6a052c1b71aaa02925b2cb4f16ca131c9bd944c8a032b042808c23898e2ab25adc61f1f892bf62048ed51ea6051c17d82c114da3b046118e088e3b2c4c593882d04fa03f438e80b302c91c7676a92d9028e2bf417182d48b3b3754003871d07860cdc2ce8b5a8e3b3754003838b0666402c19b871d0b3a051c6db425b8fae102476a8f5302a60bec0f5825b01a12bb617482e715d938c6303878f22961e4432580ef19762c1c5aa9455280932ee0c884e3168d306e17382d485f30be45844c1394fa3e6c53d4c0394ba132c52f471d98361c743e2882c96b72d3c0c88b5a8e3b32ec0c88cb087432bfc3538ad6849b02d40608278832b0e842918f7e82973f64718814b036e3f646ea8007182603a413c8249046203046e2800b0bc20f0c1ad834b066e1f0412683a91f061aec6ec8e830372072c38e859d11fe06546018b4e829706dc7ec8dd5000e304c0748279049203046e283c306b60d2c3e0814b04ba3bf43cd871506124fbc1738ee914851c7647c913d226e43e48a090e9065215942a3871c9d0714fc78f85cd20e60554741507389ea4032609d0bd1826180477fc5e91599304e0db90bd07163f646e287910dd61dcc83981b9242e06ac5fd86a70566304a5fdcb9b17ee2fec575851b03e23bfa85ec1b702963f646e2825d1dfa1e6c38a9073242e06ac9f7830905ce0acc5215073876a150a828c2e3170d052e7ec814b1c6345f489a852106b6072c0d38bab8b2e4d123b1c4090265052e0db8a810ec606dc7ec86bb1bb237540038bab07860d2c07482790182187c801944d09c2052ca0c815521792eae04781b7049a3f6435d8dc51bb20ed407485430a7a38c40dc81ab0b8250645d593650c8a4482825c5e11c051d8e3b18fd9836e36ea7e5c4e128993f165728d089f6f05549a94f83848e07f2684c40925c11d8e0db90030d7637146ec8dd5000e4d7c3b183c3069603a42cb82791d7a03041248d090a424d12684c3371a12400c8618ee995ca0aca743c63f255605aa25dc14b09751aee06786ba894b07c416941f98bae346c25281f89bab18d426e84d909be37546408e73a2fa478c89a4c81a3a2078697a859a814b2ebc64087fd014a0b9c70694330c8a0782706d2f7195e500486b8cb89c1343ec81c820f21a1376606592289bab06dc26c84df1b75371646c91b49b7703a4706424da5ea09326dbcb4f1d2a2d6a6a0c5d70afa1eaa35dc0bd04f106de00385e105ba195c0db84d91e6205ac0b786bb0ff64c020dbc65705ba001c2f081b709ba18fc6a0865709ba1aea6d5c3d30ec70ccc1d346bb8bc20b7431f85c70cca1d8c2a041b78cae0b7400385e1036e1aec31f87631a8309cc919831c96e306a40ff476385ba05ac0b794650ec507860f081f88357173c0d593a08d7706dc32b82dd000e2dc413981c70d7608aa652c0bb1c112f960c291d496e3137c0db86bd16e2473408581cb005e14941b0853c977b07c46624b7189a6137c0db800702ca2d6635e880ba3aa1e7605c939c8d7b00ac74346b98bce3bf43c7914b0dfa192234dc0590a7906de32b82dd000e17840db863f0b8e1504332c50f02d605bc045946501ea1fec02b800b0cbb0cac01841f996c2) (ReplayFast.packedGroup 6 0x478c0778655013611546ea81b7000e0be41d28495059214fc29281ff21a640fc10590f0892b478409f8057285d0e9622a83a1892a0b9c0d0c1a10a250be63cf872a83f3130c2628ce681df026c22a8dd501de07e468d835705f2110c6e68d53021a4e7a0fcc0ef013611546ea83a1036e001c6ea809b01de07e45478abf08ae2aaa0fcc45503f20e861ab8e2c81df026c0778d1b15a60be69948ac081df06dc04d84551baa001c07782f91f1e338c0fc93b307422afa17cc1b705f20e921d0c77f0ffa19dc9ad83a10fb232ba17cc0ef036e026c22a800703f249947b9834d06ba043499a8d4b09c20be422a85c10a4a1c24a1042f988aa3dcc086861f0bc214fc0d58d09181a29dc2318467138907e6671877f104e1e4437f865d239503be0db809b08aa37540fc8e2d01dd07e60fc81b70fad07e60db809b1baa001c077835d069a11540b5808b03f217342e08525087a5084086870883f32d6429f40ef99c635540fc82f91449026e04d83eb01de44d48be80590bc2026c6ea800723c61af40e581ab0042009c3d587c58c6204ca3e0d0491fa63f0c7d94133880204ca3d5c6651e6103be04d83eb013603bc216932d210e2b4c72f8a9f14821eac2628ab68f57438c5664391a5ee0e4451240ef836e026c84380ef25ee289472f8391872229ac1738a9d15962b3c55a838f22610e4630b8d1d175a34646428cf31a0e07c42ee8581071e13147b040ef836e026c32a90870722001c0778e5f1dfa1e6c38a87c10f3f304c5388a75071e29f2077cefd0f221bfc2f385d701de13846a5872b0f8a12562eb8b0f160e2c0c24a8b0c8e57175c5908b1b16462c5c24ac57509290e4604d83910c9b421c72f43a184fa2aac54e84cb0f3d0e461d081b70136195400383910c9a1caa1c8c7fd0bce18043cd87150f560e443e0c8f905ce1d8438783088f57179c30087910dfe1ff43d587c10f8b0b9c3b0865d15ce211c5e547c196322c5419d8b168f572c14581833b16010e860db83a1144a19366b48a7f0f8a38321d0c09b036e001c8438e5f074115b613e8c1a8743179c2eb83a115ce1eac5e590ff1ab612545e843a18bce18043cd87150f221bac2eb864d07220e842b68c028c9b179c30087910c961bfc32687c10cbb3eec13e865d18351f065828191160d1efe08688aa8e572d345a0833b1661193658c8191163515b617386a71f7e15a6102830887431eac2be8a310afa3bf43c886eb14ba1a9c1068fbe87231f0453984cb14e10cce23b80a589d6144a04dc09b066645f40529005226a06e41ae83570bc21af40d581cb004e0e84569932d0bae35ac7638a4086670294802809b1baa001c2b683910786023c199900b0806110476f81090ad10e46569932d0722100c220853d0a8604449b0456d814a026c8028dd515a60d5c996835d069a17841c8861f24ca100c99a84bd02aa00c4292853f037206b42f2856d0c0110b630e861919a50e462eb92dd1ad63bfc75640a5813606dc2f080a522fa44d419b835706ba06e435e81ab0396008401383910743187c20181328723185c1c88a7f269647ac21687bf07421932216d2f715d22dd45a08b11085a0e3c6f943918c2e175c77e85e70f221bac1c8872b15fa1a9c5738a37146a13047564afd8bae1e847568aed8f0e32cc2628c9a8f4315f42bb8ca08f0f13042648c988e573bf43c7914b0f221bac39582e70d4e472457084e315bd1cae5878b0315aa2c242ba92fe87233bf43c885d70c2e467c1c88c210da1029604d8dd5000e02941ab83c3011e0ccc805840308823b7c08488150ad34a2401840a5836e02941d2ca2514fe2afc1d08a6a85f347ac3e28a6a84cf0ccc1d240a5814a026c0db8efd0f1e452c13382f90ad2421c6a584e1015a472417385d70c2e1e1a2b4c2f91baa029404d81b704ce100c22081110212499430f88150e560ccc9bf80310ad214948e1472b8806352c25e84e1028e476a17ccdd5014a026c0db826708061104088810901fa499440a85e101de13846a58333006214942a08b5b037215a4576872a84cf3bf43c7914b0f221bac13387a111f2150c17381b905f11e862eb919f0f81099e1338c1f01dd029630b809b036e0cdc3d08a2525ee29fc57e80a5157e0e863e284c9153902966618b9919460e842ee84c907161b440528d4a95fb185c8f587bf0f8b28fc2ee827d0f3d1efe6688cc3194632e41c783a08f43026c0db8dd50f421f142018d4b097a13840a3943315f91e1e64f87bf0afa13243c34afd981e284a3e2cefd0f361c543c7914b0f221bfc37587c504ce23e4173830920561a9c540c2051bd123e62eb8a6914ce29842bb84948faf18dc6dd8c8085f31a9c81542678bae03bc17c82e70ec25154271933d04cd1f162eb919f14261f0661087aa8f434cd404d43a19732328c2ee857d09924b921c8c7910dd60e8212dc1ef1bd1074e2fc8ea0814b13848de409b81362b4c052809b270a06dc48180070bc20e448be9135066e0d6c0dc86bd0356072c8ef80270f42096c0e947a196222d8c5928ae905ce1dbc263865d0f850e46052809b270a06dc6ea8007144a1e842a183c303720e2c1c847a1a70a1ff419b8abf14fe2aac26393190b621e7a1c8c7fd23be0e4432684c70f422e645fa945b17f11e86567857723b21b2c386919720d21a9c666479f94d62b3c3b1c2e7248d)) (q (ReplayFast.packedGroup 6 0x185c2164b31899e3e3a58ac5dd17e118462fb865105761842584c173236105fe041817e83bf151c900925b03bd2bf62ec910e959b176c7bb49a584e209ac068499f898a1b2a47cc04900f11846246861091573b4c3014847a7222bba3eccd3f1a66118c6c947d789c61d623e2c0991bb51eae0458e2a8787022404783c28f3f022c04784bc8ea32b94a28472b811602240b2470984fa0b9c37646e18b1a016a348d34117b91976291834d0a7907e60fc8ce9099633d211dc4d304751406a1785428893130c86b43e5818232fa1d2c5cf0b820aba1d0c4d30cb90d8616e8e70865b0b9c4d2414d8f2205346bb426783120bfa11dd40f097a13c40c380d0838f0f4c1fb406b8bf6154a010d1e72699001e40a8021000e0b7c11d832d038e01ac41b81c909ba101c2208109287a00c211dc02105be01ac41b88150042001c16f84dd069a06dc1ae8031021205ba0dbc525038e14fa099d2c9036e153a035c02105be001c03591350a42071c099822b036e4b249a241b78b1e0802099c06b22fa04cc01080070bc2137c16f86651c0504ce010806b226a07240db85e11e7a04cc16f807d05921aa47988491252504ce035917d004244d479e81c705be06dc00385e102661cac1d2822b0d22099c354904a826701ac2908021226a071c16f800709b20f947bd92b70b2e08ea035c02105be001c035813309be0d82099c06b00420b7c003813306c31b840b1c16f02d603d48e64133836e01ac164802105be001c25f84d309b2124409981b9038e0f9412e911f13c211242f3836128a6472a035c16307d6001c010806b1206058c09981c70392137c16f83a10456023410080cf0a020b9429e85231f9e00c40aa810502d91406010800705be0e84115806b1206058c09981c70402033c065808d03de07240dc84df066e0d2c018810502da051c0aa8fa326b213d474e85010ea10e86010816309be0b7c2f087c502c6001c0db80210266485c34885e10f3d058e2f0800700420b7c1d0872b02c608bc11581a907490e860b184d9072318d4640416380d6008416f8203036e001c2f0826d0e120e842a181c9038e1a4490b872b0a7a173c2918903023e0e4411181630cbb490c8c0803082c719dc32e816287431c24035811f0042080c0db8007097e134c26c87ab0d22058c29e865d0b9e071c1d0943a8f57150c384c06b1206008416f85e1231e1c240e481c70d22485c0a580771c0601ac01082df0bc21c2490b86911206071c8c781c9029601dc7988677036e3cf413a811f0406001c26981630d9e3d4c32ec2c105f6310432e41f598e63482099c2df0dc101ae099802105be001c38481c9038e1eac115808d1bc20804067806b05ca14f42e685cf0a463f3c018815501f501ae09987090042071c00382df0f5608ac10080bb03ea378404683eb0392137c08f8203036e0d2c018840d04ce40fc0358ffa8f5704cc26f802105be17843d587c58a7a171c70147ab800e06dc01081330e1217841f592170d221e7e13684df05be1e7c3548e028f3f0e442e882668e5719547988e7102d63a1c30f810517ca14ee06683a3001504ce099802105be001c2f0853b0caa11dc28984ef1d0d14ee00381b7004204cc16f86e1038e07240dc811f040614ec29e85cf0b82148c3cf822b04da1a4490b839105620bec32e872b24864604018900520060004a09472b9aaa1124395836087230b041c8816a8f3f080405d94588a77001c010813305be1b840e385e10a763dfc1d2822b0d22485c03b8e0284cf0b042fe844f266605ba099c133036e136426984bf00420b7c10180070e1206e40e3844906c20f9413a8691023e3cf413382fb0cba1cae17492ea8e13008416f80070dc350dc077465da07201ac7fb44499a361b847ac43e584560e966528200826706dc003802105be04cc19682c10a7a0e8626c86350b9a173c93f8c81027209b490b816507233fd4159436199c6500c77e87910dd61a9c63e8c7b09c631da196c22d045e1504136852504010be62fe9394826706dc16084d90c6a0084099832d190209d4133c6cf1ea504ce01082df000e0d8400c81c901df08b4117826d0401026e08684830a26059407c843c804303bc8be809b226a01646ea80070bc21af40e581ab0042009c3e286650265026e077917d226a148404d81b700b206e48f181cb034e0fac68d826723be2a3c22b8abe84cf1dfc6718d1b268a179c8e5857f03e70b9c7d586a681df03bc1f581f315a603bc32a809b08aa375405281b7072207ce07783eb01de026c22a8dd5000e17841338449210e07cc2018f7302b612f20f9c09b03e6099c22a80ef269e10b499693fd08aa478417c83a104fa3db407e882d23461bcc3cd8603228617a42628db48743325423489c285f3043409f426783e603bc32a809b1baa421c72f932d08aa19342eb8dd683e703bc1f580ef013611546ea80070bc20e94224826708063dcc7c7815b069a50fc0f94267836e375404d845501de0e9432a826705f20e8447c83e50a260b9c32a84e123921ecc3dc86eb0e2a0c2412e859b27f63db48d680fd059220b4884899f146a0e3c518421383e2084a326c4e10a25112679886650b923e521d2c0ef0caa026c22a8dd5014a0e94077809b08aa001c29e8f3d0a86170429286bd0396015422484ef28210e96077864d074912562758ed4874b) (q (ReplayFast.packedGroup 6 0x1cde2f5921f20f114e69018ab8876715e41d987370a71245e2d7828c91cf239c2f18a1891cf17842f191268e3718e431d850502dd0dbe38d836e87ff15ec4734011864e0ffc008491187760d9a482c6390c6613bc28949038ae64402455c5eb115523f622a88fb8b6a16ec22748f784fa07c416c4299a1be422c14c910c91eb0b8c8a2830903de419a478c5e305be4692476c0fd105a115480a48e7837e1fc246dcf6f1de5235600c8ddc912f225c79c48cf837245523a8c4db06ae10ea305c7510061018e02e80628627182c189406380be018c7e348c1834e39fa45bc5e70af649aa459c40124fd22b62f1861f099e18fa454c0ed02ea4852452d4630656002a450c4591e292266362845d22c5225e02b843a912b0bac14082d280070f3c001432580720c941d693211123034c037488d84a60802443d14505c646da440d309122d21f63288481233121e65638dad147d1b9601b806c8d7f1afc37242a783da07a415381b090d30b740b5437186520f1c1b8485b87a64cba420c38b096d0b5614082d490130214041901e81cf039c72d47f7809614f40e7424f835e093c0f347f58092044a150c05f00c20a823f8c7f10b4249723f8d25f0c051f9606d892300dd1f862ee90cc83a301640e847dd8a4e154a323c5e90b02191a3aac61f271d13a6274814f246e1d523eac5190e321cd45f885328fa30b6c13993dc8f4717bc3d1475d8a8e446237cc5ef0df21d622c2d04d1ba2143e2bc8d7e888f0c94022866684530234044822910010dbe1e3832906dd068e26781a28603036c037421f899215e48b940c5828e0512056c4c720c9008e80887b2800317d440d8001015a119c22c8023018a236c8d687dc818b206c00080ad08ce116422a85fd08a21384062821f113246b43ea421f85d21432062c947235a1fda056c00108aa008c40d8065015a220406284fd03261fd409f895d01fa17f445488cf0cc6031e8d4882c818b008c056895d043e13842fe88a9119e198c9848aee8003008c00080ad261e031c062821f088e17f4454895d06020ba4160910a843f17f42fc84511206254423688c0815b17d447640018046007c00985ff015a1384000821f0fba400c2fe845108da0b0c089904e843f008c00080ad09c20e4c8014001815a206c000821f0b0a1d7427087d10726143a3aece270fc916162fe85e5103618043cd87150bfe008c033811f032646cc16190a3101241c210fc4d30bca206c2c286010f221bfc00080ad09c2170c25c81470eba064c3f0821f0fe20e4c45b47f185c6051210fc21f0fed1f8627080010bfa22541c987d48ebb206c000875d098e13243f085fd112e22641a788948fc302b440d875d098e0004270900108a22414236892c8fa30e4c482475d8bca206c30088690f31161605685ff004617f43f08585110d1a1e14092e88b0b216c270881b018e0314174830107261f44161819321590c3626486d0815b008c2fe80ad112223c405482eb116502b62fe80c7018a008c05683010bca18043c7914b061a161445682e71119161633182e311a90c36300879b0e2a1e3c37a8001023e01940548905115a221c23d827b053e3ffc96880ed06160c346ef40ad8bfa206c2c280230d0e00042ff8067003e004c16190b1209e044c2fc875d03264c1c473846d015a43723aed0b5088e42ca343c58500461f7405482e90bfa1f522c2c5ff004617f41618585209e1fda2c2c0fd0bca18043c886eb110e20b446a450989ba3b3a0a2c27d05a902b62a380ac819313748c940238bea1fc401188810bea17f4454827b1036257430b80c9018a240c236834f08a21a1c48c84f501fa13245988353129615e48d140238fe217d42fc85fd0b86206c06480c50a1200040118953114a23f430b846d069e114448884f509922cc42678353129215e433640238b8617f42fc85f50fe2142400085e5028a225413d80230b0a415c26d80fd0876115496845858fe217d42fe85f90a1205143ae450f89c623da011c1450bea16d428780230026001c1b1450f866e0004287835709b623ec006857b0b0a21020a2c5fd01920314236834f08a21a1c27a80fd16620cdc1a9887904f6051483f4879912e40c44504867a2fe00ea284c81b01920314443887d0a1211c422884f516620cdc3f0834f06a6219c81888788a13216c3e885090fc211b422884e105ba47a23f8c0c9018a1fc4228892509e91fc62fc85fd0bea1fc44a888c1910224a400f8013120611ec3fa8113020222a44ae80c7018a019c4678303105a0bac374905520c2452c2a391fa8fe3200c40d84550bfa00043f88895113211ec26390c10fa91fc62f28455103618043c880010bea3ff42fc85fd04f61fc416e89251182186c48f847b11ea001c1fd93c311f5247e3c8864b27ca24b49bb87f69183179422a86010f221bac000891f11ee11ec3f28101105a2302492c2dd0b6a143c2698ee08fe3115430087910dd6000449288fd08f63f9c3f84bfb824604847ed4bf98b9e17041584bf58dd6187413e85b30da212fc7f5430d81b603641864bf196b606e40f7822697bb195c139859a9797195c13986fc975f173c15a4b7586a645f2165c1b5040107ee0ce82cb03f51ef609087bc85cb028c1724b658ae64fda5adc5731d5d2d662b992da905719448a740d581aa20aa24ac4cd09292d362698fb6885b) (ReplayFast.packedGroup 6 0xcac1d343b987a60ee41d1432d865a40dc816820520691a2e0c391d48d07196416e831a8c87100c2f38f730882115419b892c8c6b051c16784bd071644c22ccc4010ea112e62388f38894307c444a44478ed20bac0a38f2701510dce1a481da84f34c9413c40d580ca0e14a1040a7814e035417482eb13710dbe16e831c865b0cb4876820b219d0cb6107820721950ca631a871c86470ee47c4801b2089066e34c91d509a6066a037c36f00dd08f60d881e880b7149c02d422d8516395a0d7c1af0401086603280e501a107de11f81f6842f0ed442d41f59e6605120cdc2df013205ba09bc9e11a5e4d8c234846313dd04ae2bd85791685046e55682e714bd045e6358d1705c63322082c0eb183a0bac63f40eb85d20b9c60540d5814e50744e940a7865a26da038d3c903e901b68a48c6a80c713cc031406995ca3ca2031c4d3285900f606e87a88007000c01e8df5007a09cc03180a711fa3b5a031c03d1d9101264f3804782022f1a01ec00301d6178c139803d052a32fc02387f5026e23ea023c2730bbe00f414a82c11cb2080c0238e3d1cfa035434592530f79011e139803d052a000c65f8275008e23f43c18cd10e3500f62cb88fb0092019c00185b90b6a16f431d85bb04ea09b4139854d242e32e490e81e903da022400c819b0e3600f41578dff08a500f609d81391bde384c0318df91c0237ac020808501da00f4352865f06460ca470781051c2d01260018273009237f403488fd1e2501a60538f00809303ac2f18273040601a402488fb00da029c73e8e7900e204dc3fa40a78bbe04ec164407199a604ec72c406d842e04ec71e4049800609cc6408def1c26047c0ba811b0d5a1c942cb804906e63892034c0031c420a5c282400380da3d8c13985df058201a415282950592047c0538219000600dc7618ebf0d8e48f433e807080d309cc2ef8f6305820a54164811f000600dc034813900da3b347288e6f030203b408b91830d0601c2036ce9101b2000c13985df1ec60b041648295023e05d402492190dc901a613985df1ec60b0414a82c9023e029c10c8003006e01a409f8159045a029c03485df04e63d8c1648003058204fc0ac8295023e080c0cf812b01b201b2095cecd1cde04ac74b406d814e01a42ef82731ec60b2400182c1027e056414a811f006e01b474087a51d5101b6001819f014e01a42ef82731ec60b2409f815905820a5408f820300da3a2c759812b888e1ad2036c003033e029c03485df04e63d8c164813f02b2047c01b8203025639ac11e86d5250601b2095c177000609cc2ef8f6305820a54164811f006e04ac8c1868300db012403644478d4a499c11e43cf8d421b0a038c04900e108b674f8e771d8603643d240a78092000c01b82730406029c08f821701a61e5444840a7809209cc10180a70d3e085a053c049000609b4139820318ee00dc31c863b0bbe05ac34f8e2f01b201b433e80a71fea38fc0bb8e3d058204e414a8e49025638a20f3c5df03cd085e2ef82c91c79079e1648f4e82f7177c7ee410580a617842f18104800709b4139800301b2034c75d929f1c5d041619589108007165c2dc85b50a9a000c90b8ef88007000c024859704e63be410b8f7d18f63e7478b8f2f1f0e0a5419183cf0d46151c3c940038092165c2f085b90b6a09b4082854d02a207a470d8efb1de23b8c121800282a317842f180190c850416024820307520fa41df822d042e38cc01985990d164a0c03740eb8bbe09cc0a880eb020a0b220abca85029f116454440eb81d6054473e80f51d4a33342f0837d1dd600ac13682731d92049c17f815681d7333473e80eb024e3b22075c0cd02a239f407a8ea502f617841be8eeb199a0174075802d002e00ac31c85bb04da055c0c48f5f09723a9404186390bc218ec2f1816b0432028c7908367073e067c7a78f55088e12840a741579cfa16d42de82af1e96079c780819d02ad054668085bd0b760542680c26d003e00942da85bb1cda114a3c1c5df0f05334e2ef82c91cb1333613a8ccd1c41334623d807a999b005c03d82978b6a16ec14b4cbf8bbe0b04703471ba4763202024c0491efa16e42da85970a9a09cc63d83770bc218ec2f1903d06be0efc65c822d011a16d42de85bb056a37fc7a9422d8bc218ec2f1822d0e36439265cd21d242e08b2024c049193f0dec7c3404980923882640c5df0592381a63dc5df05823d8a38dc02f0036495a024c37704ea01ec024871a98ef18e431d816e865b0cb44d34c738afa1b4257bcb8115ee06fc62f4c5b89ea12ec0684c4183d20ad2610c2e92249307e516910514f130665db882d1919304e2fb93c0981f064c35b4c0d81ca04ec03f4c0581ca01fa0e8c365005e0742601c5730af6214a5f8d14923364512499c4db06ae0f0a466c4d508fe3d1a45ec8c5117a0e3c466490f8c361874462490d9266243c260890c926713142648932934302240468dfa92bb11fc14149538bfe25461f7800691032204331484786a612ca25dc61f018602fc047808b0975048e091905c8d6f09f4423414f8d6e053a1b6c5c506d9252e06080c30b21002626d835700123cd24a4cb5922261db42d289a0928f08b41178de11d7924b68b18b589253493c9ef8da8924b0d045ac4923a57a1662013c027011a005404492570039247e3b293270b5e14d248cc5790fe1)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x168c8b94dff8716397a580cafd160100ee265834111b616842d189090075351e6908ef2905f11844174d3585ba4e22649d1cb192534ae16f80a305ca05b41c592e2992315cc6484cd388b21e12481c3410996240a417cd211eb1206e69a8d2b1a8d206630e86191921205630d915a8163034c70f93030162486a401c34919a5000698780008f8f09ec009c0fd062900066ff8815105e200c3e3800108da20640808473015a206a000c7c707de206c23380010025381e2bc899e8ba31744703412d8cb20b7418f40658cae23c200fc1012175004e08f8065003e004c089812c9d4713846f94ea18aea4a2a253c4c709c6129a74fc4cf1ed115a6171856922893a760b4920902c93a6e2ba8c809bff20541f78dfe933f186c4cf4e3d84f638f246dc57911b5219e2bc851710cd37fe23d8dff07250ece19e83b29d2f0a0413e8b808487090c14785ab0b623ae2745c6290f85121e2438f489d0714940d3853e9d0309f437586a7212a1e2273ecdbf03e232f229cc539146d1fde16f8226870f012c1c38ff28c1702040439022882317f422790830b92174417c4407880e110217cc2f90c150e1e1c391e1034e420c3fb440f8c3e174c208840e9cf737d42058fac9cf3136434f440f881e00c273bc051039d048e0918ff69ce748e43004e058bc63812596c45d08b22cb2737d3cb148139ae204844c8ebb44843ae90de9ccb369422d8dcc9cc705940b784d317c938b65278a5508b2292a6e8ce2d036e24aa1ecc18707b2475c0168e8496d74f3c5b585771ba1396e2bc8a169cb306e43534e578a2e49c23a8c7510b9a3cd26edc4e31bb539462f684e3235539268cc84551c4d0b5e0f782d69c7f17644814e3d8bd60c52717c5d71e7d38266108c949613175c48147bd8a2a3e9237bc2e71c5d045e2718116826f115479c8136853b0b8c14085eb0dee1c4414e829f06160c243de80dd1c111aae2f582e30502490414786e90dd61bd493c871126ae0b541858309046a2c24079812901ba1aac93e4e3188ba2a42717c30b253a209a716c53d1db607242a14e2b836e4e2a198c331089d01a60608ae50bfa48fc0344e2981a64962713d2fb222d029623580a4973741445cd4e25a6624a842b64e1b85c60b5270bc77727d5384e8298bfb20e908f62e7823c9c1f325c22c8c9a9c1b3a8c2b64d179a2e3bf238fc2e305021c7c3314e09846a1aaa000c0012629381e2e2844e818f031c99847e383721f8a700c3812105045e17380a8820b041408b4dff80024c426fec5c50b7a172c2e882ca9bf3173c2e285cb0ba206d4099410f85d61d62083c107021e00c2690c5791a4136de0c98db69beb17e438e42138aee084a6efc02b1bbd1f1616e87c48c6f136431b47458c2e1d126a9c4d51aa537ce32c8f9e8e4b195c392490588ee24120b3c27302cd2246019889088e311c445947dd8bf21f726f7c46d1e91202604088089bd715cc89f459d8bb6167211dc4090475378632791ce8487176c82141df8486077a6efc0172301199631886648137136404d46378c6e02926eec577275d1d162ee8744884315ec21042158af608526edc4c72725342630f8d0883330b6c0cc4dd789ee4ee26eac28923a536ee02a91b8877704d496f432b80a60cac1dd836284ab0444084811883db09540f648db89920d0422c88da9b6f2bbc94e89ee9b6b1d942eb84c924e215e42d386d09b57064427191ae9b530d5c32e853d0b9a14940ed8edf202d36562ff80069b1306a44464d7f84e64b540cc4d7589ba12ca1e0c5f31e22226c89a8257078122b616e8657115935ae16f8f8a9ad30b7c7c64d5b8326116c73d4d53890210f2341c65905ba455c3414d4b89061422253c3fb24f6129c69fc0fd278d34be2fc8fe49a43132c8644d1d89964e323f9c5d70fe5346622e93428dab178c36a4d17a53a2bba0e8c05903a1341e006833720fe1e445fa878e9a0315cc2bd8b2282ef05e40bb80a899a7136c21d4cd18c3e4bf2666c64f0eed08f615782b104aa08f2664c46f238132fe2ed8f0c997317ac640c5d723e131fe30e82810f1131de28684f909f64bba299c57b037e1d9437589170a651fee173939b1dfa02a43cd84fb0ff527be2338efc8ff71c54577471f8df21ecc3dc86eb0dfe1c544168aef0e16306a212c5dd27790f7691c8efc861f131c2ee842485ff465432b836e84cf0b043bb82be80cf09640c4830f05fe022c0338e9b07ba0964187818905fe099c16e816f00ce27bc38f83ed01164f842f085df0bc603d418182b728360fcc2488137043a3de238fc25903120c3c17f826705ba05bc3fd8ee080cf09640c4830f04ce0b740b783030e3e019c2de932b056e088a133c25904cd30761ee93fa85ff21a417f430f89a6136418749ef831209646f6808b05fe21a491784d3029127862e7828b05124e2a272c46309ca446a488c3510a850f4e1ec83d2843b08744888a98936f2ee45d8834117652446908821d06762a2a10ec21d2421216e646819318e91ea617182eb19c901be1bd806e8f4b1b2c2d385308f2b15ac92a82d28d3b193c34e47938af215d46e9472585b622b238ec47b089d1c6e22c91728dcb012c03e46d58caa3e5a363c5790ae6359a361c5dd22c91ad61a0803a8d5b0d6470c46a38b4e4552350c1ef05a51a7e16f8168859f443487882cf21391a662f38ab687a7) (ReplayFast.packedGroup 6 0x132457e4183985a179c6158ec702ff138c8c8415789ba175c40c8c951a9230d46a18d510bd615cc28c86010f2231fc1fc8bbf211219b459984c10e4a34ea054c01f02ae007c0548a911dfa1e3c8a58a5b05d62a243eb8a8709a63bf43c7914b05d62a243eb8a870f221bfc2048446822b090427082eb1dfa1e3c8a587910dfe34f43eb8d3909a63b540a381451771031e2b987d48153007c0568819186a30bc6008c29186630b477e84c70f2202a41708afd0fa22bc2054cc3518663bf43c886ff185a02a427084e31856134c76a8147028a2dea00fc0ad0cae007c04d8a47022a053c0638455058a1a0a0a7c2eb14b5045632b809b192a35241408d5113c6195c5df8f6d08d64d3c07e8337059a0a4474688f11665031e05484e108d637ca00fc0ad10aa291c5488a5b05d6031c00f814f08aa37cc27083eb150a2a0c2bc84cb0f01007e32b801f08aa37cc27684ef07ea0bfc7528ded0b35007e06382eb050213dc2eb82411dfa1d8495787910ce60f440c183eb0dfe007c4eb8d23176604542bc8145133e13a200fcefd0f22192c39486ff05d617ac0bf801f07ba42246f481b9130a06860f7816682ff26dc5d881910af2132c5da8dff075d031e2eb8d31018e11546f984e109d60fac69c8d27231a3512063c0c7029f090427084771be5031e2f589dd003e2ee2056c7a9182a02b40a783330342031c66e91ad138a119c4f782410f1e138c0d18cda818f05fc8d6845509ba3ce407e868713b6264406384fd0d6d1a1e6db8bb7248204a435b417f8502452468b817f248a1e440908db70dd6306233dd1ad13b9068660a833305021ea4056814f0bd6195404d81a108023db42358b9d01fa19ec22541a1850213740d0845508023db407e844b09c21be444080c7025226420d0c65503420902199c7a9182a02b40a78c75066632348d689bb10b6119c43143338bd60ccc22a84011eda2e2c07e844b04f619ee14784e10cf61ba2199c65509ba02a40d0c4e11da1053e64a8d4919ca053c6a181a1053b119c98541a189ba4524803879103261bfc4f182d5021a051c34f8b3321122efa0a7cc950502195404d89e3029e3db45df80fd24821aac09481bf0dd9053e14085eb248a401c09092d1177d02b660a85eb0f520ccc05681a1029e338c66e82410c021384271879119b61bfc26986871da9053e542814f050217ac8a48241225e345c922817f0f220f440bc81211b6e045437f8de709d2306a0d0c0ad05f61ea460a83330bd6175c32a84d9053a068466c8b9d003e271438f84550a2613ac1f584e103f2335c2bc878a8e3f195412084e1252d068626c865509ee0a040d08bb30e3e047c0bf84550a26138437c930d1102031c9db80dd038622a238fcbb30586275c7a58f4d01262ca40df90890f4604a437641a189b2195438f811f02fe11540d0417f85024524120912f1a2e49143c8879b07a21bfc38a889518364a94119817e8e3f1c7c6f589de8e3f0a042f5881922921e4437f83eb183634a40a384951a4a45ca14ec4d90caa34c466f8bb9053a1c7c22a851309c2031c71293b7261a03f40a382111cf22cba38fc5eb2292383480d90bb0f221e6c0a380fd0dfe1c5473c8569165d0a7632a8819053a2c0422a851309c21c7a580c5eb103245cc26583eb1a4d0a7614085d7098618ac45386d123461c543838569053902b63d48c150666323c6458c89192632348a484c70f222c045c59099015a15e407e8ed6960320645804c899922136432a8c8908aa144c27084eb07d634943c04c898bd620648b984cb07d63222199c5eb103232546a48d370666346c6a19149098e1e448b986ff15fa15e416a8b331a5a051c770c2df1843028c26f816a866719545df83330ae63542199c5eb003e278c26c881918420ccc69d4c21898632e200fc461003d305661a8c2f180230546108ee1185a36dc771d1ad13513b8661a8c01184230545bd84011eda11ac07e844b09c2031a610cc151dc613645bd8ee10bce3ba432a833318413ba66148ea3003e26a2610cc210fe53b8e6198c2d0ff63b862b98c3083470bac8a592790eb213840d182d49db7138c98f41a3828e068a0bfc0dd02fd3b5e8b48c889da719641b74ecf8cb20c7a751cc2908c226a2341d22f0d0637ca704cea30a1934ae26f8d2a984330a42618c2a8f53308460a8c210f5231d2610ce0905c6308461a4ecd836a07fa764c5d924a103262f180c89a0f145c2f485d71a0d3b1e61684c118553b0e0c990069d8307c474c4ebf89ba10f4221840506c6014c0b74ebd97ca0dba21fc337087d3aee9568eb981fa45a274ec3371a973fac3f04407a2a628f207cc2df25d9026e26e809b1a960434241843f0a26014c1df80f91d390006000840688230004208440f8002103a17cc00105f139ee0008e7a9b7700046dd41078002041a6e8c0011ba101a600080689c570004715425580020952341c0010d0536a60008da893c300044f0411980020462759c00127b50bfe00082fe9d5f0004a034ead80023b6a62dc00118b5269600089a4874300041d0423b800208ea0a5c00102953aa6000942095cb0004572492b800224aa749c0011d2537b60008dec8d2700043494e6d800239b2752c0012329034600080d08063000401849d586822752692c4c309963492694c5790ae634a272fc30903de097449d4e1fa11a)) (q (ReplayFast.packedGroup 6 0x199c4968a3117c628ba24cc5eb0c021e443b2875f16b21dcc2b9878f0dea1bfc3758619205e41f45cd849894e329e42f586010f221d9477987730ae614643af8b5903720cdc1728a708f071e0c7ae809294e32d6419b85eb1df635d45398d4714e13bee5388be314dd3bce53c8c1f0ebd3ba636a85c90d52110434492de96b707c42c08b5a889713ac2254af7898e2bda74ec6d508d63d7274cccc71a8e3282746c5770aea2c5a6f3c28117112d9e5b38de716d92e6e2b991490f1e18642f5827b0b6640ba4e8c6ff13a11b5e30c8cb90bd618043c786f50f221dcc37f86eb0eca2d643af86d715ba404c5c746d7a0fa1262333c5eb0c021e6c38a87910dfe1bac33386d715c72b8c8098b948daf4ab407e8f6d0dae1c5e4c3901313811b5e3378cbd020a46ca337cc2f05c646cc5ae466789ba17ac30087910dfe1d9430c857316b23a3465c83371302055c3338ae120262e4a333c71709fe2e6a24dce9d15b512660228eb70a3218642f5827b255a06f43f082a1064e03c433586670dae19bc24c849b16ca3a6470d823f25613b8e96f837b1ff524b62b9892c9db315f4265833b18e92bd65be8c4907fe2bd2496d2270a3224b476bc1b91da30cdc1724ec7899232e275fc51b0be114be65c84bf0a5d352e3d08b0e8a5f406c19b852f1a9500ee22c803a9bf316f46fc46a38b3e1a8a6efc02d1bbd199631786649503148c540460b8106182a1b9c40506e52fd62ee8bf49d67131c7f647a5898e3b62330c5d90f49017602e866083f701840fd471b898e1c6a0cdc1850335035602680d48b3b0cec2ce46c185b61b02037c03900dd1a8e31086a28be317742f848a78c3a229a596cb2d276536a67429408931f24cc6d449819302404c4c74afb98d20ffc57d4e9da0262e32172c0f927f20b92746c6070f221bac3b286190a323a745ac4b2da89e2cb42318b469b4f488c6d34e77a5ba35543c24057865e015c1b349e5867e0cf44f24e6b867e0cf464b45b38bae146488984170b6538966ce84c71b850f4e00583d308a5387e62484c718bd383665384c1195134ae19b8d2a9c03043426e869e9bff11fc9a74c479a5226c45c090c1188d37ce6d18cb119fe404c5a74de78b0244ba6ebc4eb2535372e110916e93a3274467f4d99946e11645194d299a52116423389ac9aff2e0422c8b7c9ac706dc6acc52126ea32426a2c3530a85350e9fd800a9a7b08d43f24d3ba20635642628d869837306c6244d399956132c64e4d319a16131c67c4d29936211846234d2787f64a12692c2170711348e6ce84611409345e30c93f108b2372a5f5cd9f08b2371a5ebcbeb17ad312e63084591895344e2f0932499cb4e1c5e984cb178926e662184cb18a1269e4dc89a699b7336c61d84cb188d337e63184c71899336e26484c7186d336668984c719fd308e6118ac098cf319c22c8c50996702ec05c80bd06060bfa58cccd7273527466598b18937327444c184a11371335e66b8af90ae62bea66bc5770af631a2659cc79094233ea64acd01217e3452649c5771ba52d2e30b861918e12d265a58b490aee3662648c5f91135323e9ff91d0803f17fc00f4c8b815624fa644c2df0da9001630087910c961bac290853d226a0cdc0dc800498eb30cc70f4c45988a131461b4c338b52108a617c1f117e130ae2f5827b020211849684c29927e31aa613c46908ba27c260dc4c318a9306632b831a982b04e418d4bb58c3a18645874b459bae2d142618b509577487455d4387870e226a5d8c4dd108d2e7612b82b4966724ac8be4841a0d213844204abb83d2092411348979576131c553485b912e216c5514b2f83d251248f74b2b96562a8c2338970965711649ec454f8a86380429f41e58bf6163c0f2854e96532d8422c8d76960315d451e4af195ca1aba35cc65705c20c4435c49e38b9e278a0d5c5cf0355278e2e089e295030d2c29e41ab835614fa4f1c2b113c60aba083c525020d0a9e12482a693c73a0ca0649db9dfa1e6c38a87910dfe0b9c1ee8a812549276632a809a937715d41c7906e870f0e1c1c449b7933636dc5ca421f8bce185c10f49858af20c32266c4cd0c7d22c654c857d143d22a62008452912f13242638a9280c71024031488181a20bdc3e8486387f2503a42dc4c709962a5a42ad19d14691f5e16d8d7e8fab225c01847a3880211b4949478187c60fcc068476189ba173412a843c8e3f089c73b822a8df3138422946ed8986131c65946ab80063762343d0a7147905fe2f384c102fd19ee30e8afc8cdb13ac84845098d4e45b4952448b856e122c341406b83c601aa277c10900610006084800089db131c6b144e98992131c6ac44479eb640ba214c61723b90fd630b86191ba50cce17b80d0859b102c759429d813a0d8a148c1211151068e00f8a8e8343130c1fd84291059029626a80a483070cdc0abc46b269d04562758e6a815b4ab45ce40a987a2481200fc0ad05ba195c00f80a9022a11540ab81831512119c0d0867b034604342848ebf0b9238120d1c4dd25f214642b982eb08ce179c2eb8819132222c476d89850e4a27620d0d1ad1375060e61684671dc5055e14e8d42822b0b740ab8efd0f1e452c0c18a5b05d6045454487d703460bac77e87910dfe2ed41ee90891bd206e40d08b2a83073bf43c88657103230bc61681830c3e1c947028af1184e) (q (ReplayFast.packedGroup 6 0x29c4f989df08b20fbc4fd412fa29a28f2056c1e708ce11842348001014e34cc1f78d92814f079c00085eb08aa100426e843d0f8e28f2000c1e70002029c05689ad08ba26a41f78d28815b0004053861903ce11540568599135615d422a85991356100426e8f39108e263407e89a91c5e118c26289b1089626ba056c001014e079c22a89b30802137479c843b015a2632053c1e708d200040538d2907de3a8a053c1e708aa000423484dd014e211c79c8b7b186a03f47dd8c00814f079c22a84dd000211a423380a71e7203f40ab8337024a2e0c6358fbb1815049688989490bce2e1a056c0fd066e2522053cc5f185a15cc3d184b327da3182000c0ad000217ac09286030f221e3c37f914b014e04bc8098968825f262c7eb857f0b024de44c440a783ce000405681250bd6180c3c886ff0eca1864053812f0aee32e420e8b590e2d04be4c38deb1315029e0f380a7015a27c40098994824b02b44e98001104e1e4437f89a6815b029c05681e7025e17ac301878f0dea1e443758461024902b60f3846114e6029e05680a7000217ac0f384550bfe175c26e81a30c061e4433986eb000e23341a983e701fa2cc4956899715ce267c4c940ad814e00040f380ad0bd6180c3c886eb08aa137479c80fd043e4ab44cd421f8bd6180c3c886ff00262602056c96b014f00040f385ff08d2119c05380ad025e254430c84550b322d846468847097e32e2056c0a703ce119c23480010bd6087c26a8f6d108e03f430187910dd602b210fc619163a087c2bb84bf1901004e2f586030f221bac95687370f1e1bd413d82a1050500062f581e708aa004c301878f22960b0c00089a30cc63f5c270857f0b0234bc4ce400183ce004c16180010bd6180c3cd87150f221bfc37582df20f24ab475d81b911ea26fc4de89c3083e15d43f942838082180c3c887730c32175c28c8eb7222606f43c480f1064e305c6434183932a11644cc40018bd6180c3c886eb08aa17fc26e81a305061f4c0c1800113350a0e2f192ad01fa0a0c2e48092834717ac30187910eca11540d1899908c610044c8843b06a60cdc5ac899a834717ac30187910dd611540d142c38bd6004c301878f0dea1e4437581e708c20b0c0978125824a2e3a097c5eb0c061e3c37a828105c60a7c09488aa824b11849568125025e3d0c9168cb08587079c23485eb0026180c3c786f50f221bac0538bb10f5222ac0978129255a0a7c1408b8a834748ac95640a789ba079c23485ff014e0fbc0d140a788ce17ac30187910dd61d9422a84011e7210ec07e8337255a2d645f440138bfe0b0c0f38013062a272422c89cd05f6029c7a58f4d01250c562ff82c30bd60c542f1809305f6029c7a6431589ba273423189c5108e35d48b889ce802717ac0f384610a0e004c5d08c7919fe0c5430182eb024a19e2009c1e708ce11a42ff84dd0026254410f401383ce11a42ff81a307de004a283c27b1bcd004e0f384dd08ce17ac22a8ba518fa3a5c0098f38843f211c66e41838306444a0f3c1e714a6079c10f897a89db0fec45087bd0fc1087e10f85070bd618043cd87150f221bfc37581e7147a0dd683c8a230ad229a210fc1e7147a141c2f586010f321cfc3c886eb03ce17fc75d90791fce06e410f82c713420dd40008d932882357210fc5eb0c021e443758fe703ce17fc1638aa90bd618043c886eb1d760b7c2768ad1157a2b1410f8a9a8a0f079c53e447f8e3616a475941e783ce259c23f81e7148a283c5148a4313b6295a23fc47f0a5e181c3cc873f05be079c2ff82c706ea39140008783188e064c283478399b619be1f4800688ff079c2ff82c70c0e1e443b987650c32175c52885730a324f5c5ac81b9066e1b441728a4917c613246908a47149e292c23f87828a5f079c522429981be4b7c0b741e783ce254c14c43758bc23d940494299853219bc0f385ff058e27e429785ff058e0dd2538c11102123ab214cc2990bd618043c886eb0bfe0b1c53881b916e241e45c48ad703e243c2538c29903ce17fc4fc80070a7e150c48885250a460d5474683a11ced27e60f389b78bfe1b5e6a280068cdf06e439b8a2b12ca3b0c51b42998bfe079c163866f058e0bec6b181eb053119be2978006800313740038d451ba20d4c0db81c9000114be88f83810a8513b626a86d51dd21b5c7ae43758922447a148c0bb04ea37f411341e78a5e29c42f586010f221bfc148837515c6266c2ff82c709da2fa43c1847307d62ee45ea8bc706be0cec7a881e7012513b60c9900717290dd6148852f14e217ac300879b0e2a1e4437f86eb20f226dc27683eb0bd618641ba902f1a7634e46eb8c2f0bf22d9a276c5390e2e13b43378caa936f41e40dc861905be3aec47a8d39259615d48968fe713cd199e2748d90852314bc53885eb0c021e4437f85ff058e0a4457182df1d3a2fcc4db8be88523104c2978a710bd618043cd87150f1e1bd43c886eb0c3241e495680fd00823db43338ebb05224b2c2ba905913ce35ec17491b28daf378c3544291a2723d0c27f90010522063c4fc452f8bd618043c887650ebe15cc53886ff0c3214bc24c8b9b0f0a1b5c6a384c709360fac29c4b9b94e214bc24c85eb0c021e443b9892d0f361c543b2875f03721bfc16f88f5171e351c5c6452f8bd618043c8876516b20cdc2b98a710ee61bac30c852f1aea) (ReplayFast.packedGroup 6 0x43d480050002079c14fd1ad19b5087e61b84591875079e002812f0c32157c3c281c58fe6319a097c5730aea30f2081c10318fd0016002812f147a17ac30187910dd61e6c38a86ff06ea29f20dec6030f2219cc3b28660825f00142f586030f221bac0978ebb147904be002821f0bd6180c3c886eb025e1bfc0de8e79028e386c650821f0bd6180c3c886ff037a0014375812f1cf2051c70d85ff038a25442bc8cc6838b087c2f586030f221bfc00081bd000a1bac0978e79028e386c8d68cad099610b465c41bd800200142ff91ad089607146b88d5d08b2131c51e8737053e06e431081e7037a359a0e2c005043e17ac30187910f361c5437f82df147a071439b81b911ea33020e2c2ef0c42112c0008005043e17ac30187910f361c5437f82df0bfe28f439b81b911ea0c540f38cb709a6071218ad1ad19590bbe0028001235a0c546c984cb0896111c65c87d905de4da218ac001235a00142f584c9062a1164223c5eb0c061e443258005000217fc51e92cb18ea0cec40c847b0582111a225c005043e112c51e85eb0c061e6c38a87910dfe0b7c39b81b911ea3282225c001235a00142f586030f221d94339844b1b7e364c2bc834109961982225c21f000a112c51e85790bd6180c3cd87150f221bfc16f8737037223d4663444b899200048d680050bd6112c22c8315862a3202225c4c9000200142f5844b11b60fd48178a3c889746b451e92cb062b1874656429fa5961874650421f800a17ac00085ff235a33ec10f83eb12a20fbc6788d1519c211746a3421f800a00048d68cfb11d60b7c2f58d0f08b218043c886ff043e33c405187a51a3e16c41fd8d0500c630947498c8312760bac350421f8bd600142ff8001235a33ec68784591a8e15a468a41e788b213b2081c5150a81004688b819101fa34aa002c0050026000400283eb235a004408185eb0c061e3c37a87910dfe1bac0f385730aee1a1c5a48b5d161609ec956845905c6386c803844b0e160a7a0f3c001000a004408183eb235a17ac30187910dfe186465c83150e36079c65e901316b9079e2f5821f0932079a18ac001000a0fac8d68011020617ac30187910dfe14bc27f8df282070014008800105be17ac30187910dd6028c8d683eb1d76040c2f586030f1e452c5ea8be9172a2fcc22c847f17e2156c7eb41038ae6180c3c887730eca029e28c91131dae1d7a008c0050022004e2ff866e8023004464a80050c3217ac00091ad07d6180c2838c810f221e3c69885b313a100462ff80110cde0012008c005000217ac8d683eb0022180c3c880131a16340c67c83fb014d004e3b985ff125a0fa4671401185be4b042f58063184a3a4c6b481b90c061e443b286eb0ebe41e45d340058026004400280010abe19542f586030f1e452c3c887650ce611dc26c83ef0a261384275866302060c546bd86c51a59040e2eb8d8f225a267c6b040118022004e2ff800707de0012008c0050abe0004831861909b211dc32a851309d607e465c4005802600142f58001235a004430187910dfe040c297831509d22ce2297cb47202632a2081c5eb0c061e4437f845902062cd4274d0131c1d004e00091ad000a18642f5811f0c061e443c786eb002613a42978315178a358c9568d6f082a3afa297c5eb0c0619cc2ff85d71aae15d44cf81bd1b0913a60008005235a00442f586030f361c543c886ff05be11640818bc10e6e06e447a8e0e820718642ba8ec6802717ac30187910dd6186408190591972339400992ad0937107c6c841038c3211648968cb919ca004c2744011800a00048d685eb0c32180c008879108b250d438b4005800246b4297800522921e4437f86eb0c32047c2ff86670a5a040c24d827b0e6e4ab40dc879f197239dc25f81c5a86e0714003479fa2921e4437f85771aee2c0c1718e1b200e112c922870b87f61c2a081c6190aea0c5465c8ce50992040c654466796761e7c333452f800214bc3d4c5ff0ad315a4003452f800246b416f800522921e6c38a87910dfe199c18a879f0ae62f1c39b81b911ea14ba3cfc3150c3217ac65c871b19ca12646b643158c320c52333c619225a32e467284990ccd001600091ad000a3a342f586190c0200443c887178bae1b4438d84cb19d519e600085ff0ad311eca1242ef89a6490c6ef8dd08023186467b8ce70aea132464040058bd600048d680110c3217fc0de919f22e615d46738b9f19d20fec00242a193423a4c17780d0837b377c269924301e3374400340118abe18642f580111a623a6c67640118bd618043c887650ebe14642b98531008a1dcc75b878f0dea18648b9919f19ca124c13d893f037a1f8415085b301e200422afd1ad0001087e30c8573043e444a297c5730aea3272225c5eb0bae2fc42af8c7e879f15d45814327a4ca243218ac575099632e2161c4cb167107166ef81c48507132464b41c58a7e150c2e6879f1255040e39b85eb0c061e4437592ad008209ec3c786f50dfe30bc1718e1b17e20a7c079819f038a0f3c081421f883a32020f3c5eb0c061e443b9878f0c32339449681a3050230bc2d98adc83472e3c2638b92815b18642eb9028814f0b7c05340058bd609ec0028fa119dd029e0518eb28003079c00080a7136a11a4230846718623134631834f09aa055c3d18c3f108e0cdc636903118d1029e00081e7015a)))) (q (q (ReplayFast.packedGroup 6 0x40e06386fd01f635ec3c983f51b3a132c24c8cb9020631ac2458d488f2f2a7c556803b1581111e26584468dfb0c3432b82730dfa1f42223c5792251031e0638a40817702ec223444b957a2a6c01d8aa8888f111c18e40c7861a112c413879705b6195c13980c714791efe5f1892517651bf617086fd0d19031e37e80c68f0744ac3c0c38f0cd1112e07d8a38861b112c186878107fe289a3c0c30d1481103e2658341288a351a186c44b061a22dc50b80fb0f0222dc2078a1c8f0322dc50b88b7104e1e443b283ef142a2f8c511430d88961e043c1857b104e1e4430b85d70619180641386010f211e0e2258a310efb209c3c8876507de1df45174781904e19cc30b85d715b615e43c0926f15c11e0656d88270f221d941f78ad90efb2f8c51e46018c2e2bf2225c0fb08962b2224ccd9d140a348c860444b81f62cec22580fb0932209c339865901f6175c54c899f014a2ac224cca9909322a922e0c341067a34da24cc4cb0f050c361868a3688ef289c56483ff1481112e55c8a99081f13243c1423d8bfe1dfc45b8b2c8453112c23b41e7837e28820a6c2dd19a1049616f81e68207132c22e833b093103ee89a8d95024a26846e894370a7e08a408185e10bfe17042e785cd05be2aec0a680fb056a4ad4300414d8b8208f2092cd951762150c4a98d9506aa0cdc29f94370b9e17042078d55024a0532207c5e11bbe134c25d840e829b181c0a68e768df71df43c246018d92089a11ec2c9047912662eb84990f2218042cf93668933192c3df4125824a2ca424c8c808daf033c37d4229a26a08a22b4c2dd056e0c7a1aec5cd14e2076a114c10306ba08a418885688453040c114835d820617f432b853f286e2cbc5d7423d8b9a171c11e42299b2a0bd417b82290f0104be1ae834d025d198626e811102dd15a64f1853e88370adc767430d861a28c21e7c2c50d51040e2ff86d70205059e71792490f09040e000816702061784000865705ba334499f91351036336c5798568820700040818167a26a20a40b34103936e44d4433888d1036355496e85eb0bae180c2b493490f2235dc1e78b290c96198419b841b0205219e40d85eb15ce219a446c4d30002187c68948678efa3394640481b90360b740004847933e2ce2414cbdd07ae0a6a40dc5e125463cc23ecc0e5045d1f4e4918e288f8f061c06847bf98661b4224ac45909291ef65268ab3156e286c2508a608f53292c5568a1914be128455446558caa1332330c6611aee064459b857516ad1e9608d8a728f431964266479f88ba06423c1c5e70c2e209c640879111622bf472d43cf9a961e841e74737a3aa05a238bca1d098e2862114c08d0451103e756840e8453022419682288e1706b472746f58992131c59a437f86fe0dba33cc0511b95027e33c809e8ad31e142b48c808d6b3a6465646b18682219a350d0a120ee049c7ef46798982132454a466781d20fda330cd770afa15dc0c88d668c434464771911489d313a440d45418bb220a2197c8d5065e14aa095c12b0a8115a62f485eb1895157e2638cbc8ab7132c654450fa09a143a2a0cd7b0afa2db2297c5790af62c5a1dbc4cb21e90b3616683b71f71144e7c18cba8a0f275c4ea89dc89ff50ac66a44ed8d9a2b348468719246913a62748d9b06760cfc6bc44e9867a0cfc6af44cd8c3e133224cc6171a2d04c609890b6892b11844ff447f853e0bcc229439d9cca282a11dc063073a08ea091c123210111de6c8833b1ad9119619e833f1669112e19e833f1aad111e05c830282eb05d41fe42ef85de2b3a166d3051c25074e0e982cd00610ef61de897d08c625d21dec46908ca2afa1dbcbfb1f990e761ce80d086eb22345ee43578d6245e418e4315877a39320e3c3b7038d0bbe54e838f15690a7e0679276822b17f423b811483cf187c269933a825f3ab457841258bd2179c5f540219ad203e412382ca800b18a483490db07164d72000c00107d60492000c125004200140008c3f025e13142658c590f7e3132097c021000a04942ff812f12a231a2097c021000a30fc2bc8021000a4a045a58c80824b00140108c63000217fc8d68cdf025e30fc0928007000a008400091ad189a28f457d8eb920c904be002802118c600048d68c4d0bfe00ec6348007024b00048d680050042318c62684590cf1031627584091f9100860108953025e00840028001024a2e0c63588270f221bfc8d68c1b092a302c08280c4824b00841f58001000a0084097812508ee079c61c8c4483cf12fc27586550a2504967b6815701fa0cdc092412f800a00840f383eb025e18642eb87f319021b342d0871918a2310c35a8c6a83cf001401083eb025e18642eb937d0f22209c5c381c5815638ba010c1c5000a00042ff81e7235a0fa401041e783ce00140e2829f05de17fc3c142ef800a181c3c886eb00020d5c08680091d3e06e417784c117021a9c60442ef96fe1a9c603429f83ce18a40028001053e0bbc8d68e1f1afe2bd457b87f085df0a7c0f38629000a00048d68e1f15ea146457b93d6853f079c0e28005000217fc14f91ad1c590a7e8d686070f221dcc3b286291c3e14649eb821f9dae2d620f3c1e7002607120f3c55f000a17fc716855f038a001430c85d70c0e1e44368857319ae2e0c6248eb90f7507160028001053e00142af81e7043e15d400281c483cf) (ReplayFast.packedGroup 6 0xb2404f82df0bc6024c2e486a9013a257403e409f80b6040c08683370042027c30f802101aa043419b805b0206027c24986070f221d945ac85ff05920b7c26e85e30a5a18fc9e8854522320e5c88e832b0651027e30387910eca2d643cc873f013e06f42bc86c719e235c44f48d810326140a086c05b09cd040e26e93d281ab14b40108b3b00b6035408687970c3204642628855020639ba08cc1bd02ce1e12086ca3107fe285a06ac5ff004214b40e6809b0592434a02dc10d00b60b7c16e80d5023104c63f88406823317fc164852d039a434c85b85470d6a064c0ab853881ab04342ff805b05ba0b2429682df039a18c423b85e3086210dc6ea80d521a6447c7fd81310d69016e08681090222008423b85e30a5a17fc02d843102320b240aa8eef1baa073c0a584770a8a434c0fb8df9094d07de890911d079643c4142819f147a0ffc0fb4155821a17fc29684770042016c21881190592178c0888437066e03f426e858f1eca375470a82cb039e035486990f121fa447c7fd82050466067c06d80370fca1e9c234894912c903560868111247601f405a80d48233042408885e3045a163c2c6811880b73c6c086802108ee14b42ff8217045a0b2402d802902a9016e2178477042e044477781090bc6375402d8030845b044404d924d039e09540f18556842f178c23b8111021210bc010852d0bfe163c2c68119021a0b242c6858f09ba178c2968155005e112c10082170172236415082af0b96385487890d321fa44342a38e6f040a0b9c50842178b1a163c0888527005e0e841d1833482ab13743d5810902222b9401881e3212d046604d924d039a08f422587d728c6026419940218bc6008430f8403115a499476f800102323abc1cd93e28233008493288ad0002100c76f811904aa055411640218042173428a82170ec2095470c833722d2115413c857b267109e622a837916b2288a10bc4dd07d60f0c41b833705be300c96e86fd1d91008626e852d08020fac47a802127c6085c04683c3066e493407c8800842f3b7c2f18eaf08ed00862f184010a5a23d42e983ed07be1374047821707720e9c23b81db005a08f40108ecd03ca15341b6859305460aa4064910d04f20cb47ba48f587d23b7c1f6807b0c8123ae2c685569003300c0de86fd8dfa0ffc40048db8bce320246acc4f098e3192366c5730bb238fc80e86cd066e06e439a82e486a30d4400341c5898a0712466c2fb001522c60dc88a68ab317742ac439fa5e60e7a455c6b30fb201fa450cb1f274e2d72446cef7256608aa034c355068e01a4495419b833605921aec35306ba14f2034c78300d207a243bc4e3235e445a3c1c5fd0f05218e1c584e110c5121e1a98688820f3c8c243865d020d0be629e853f00b20be2027d465009d21d62ee8a3886970d2c1ad8ae490cf17644c248499b42131c6e44425837e1092414c81b1546130c557481b89823c92401c2df0ea91efe53984c714ed13b62ec84ec8f5314b429c84c70f521c5a3dec2e714b51e7e2ec879e8f5306fc519479f867e13b23cbca3d037e288a3c9c96f068225c235ac6b512c51e0e14582b08d6337342638da485ef0b7417b831a8887176426586b086b30c3475483590222110a37acbed098e2f622d3ccfd098e3442085c2dd021513b627685a70b52242429b42c38dea0b0c5a346fd90ee130443a46b5837e2592330c5ff0efe37d45eb430393ea0c0a321cbef098e2f6a2d0ccfb098e343a2a3c52d183d0e8611d83a0813b027433044a78d924b241564015802a00a41b283c2892b032c066859088ef007400043cf8dd61bfc1d9430399ea130467b42ff827245a204ad0c527622f4a00fc49513ed007600e801f0bfe0d3c8d682dd012a212432b8cb31c0a01e41e740958222025211ec44b1b75007600f801d0146137c43482730fa23a3c49d40638cae457a00ec2dd003e151c00e806309be0fa411e8476803b007c32b801d05fe4564665830288ef14b423b84a70fd90bfe1ef82fe894f1d2c32586ff085a14b423b87bd0f52130c2538afd1439042e08580948307060c230846717a5151e1f5801e889700bc6fb43b3905a34fc0a2423d8bfe08f468d4225844a058a00fc6570bfe14b400f809b0a1e0df4139872506de2f943388e010589007e04d81b9003e1e5c41387910eca1d7c225401f8b4209cc32b836f05c2026c0dc852d05ba136495387d707de024400f85470c861e447ea8c4313720eca321c7650dd61d7c63890791479151e2f388271c121e4422a87650dd6151c3538a3d0f7e22645e045a18a5a143a2cfc3ff1609151e2f3852d0d6a39ac889450f839a026a283d1230a8e4382267c33f0f3d12662bc8341037b175c0de85a10b3e4942245c9e713e20cec4ee443f93ca141a207c57b0af22b6a202c52d0a1d08ee014823a861b101440141c58c3226ea081c4cf0c8503561a280d4818f05bc07a8be4814b09ec13e8a428137031c07d86fd013602940818a9f0f2610b45608ad1099238bc3c28e3f01fa059e22a843e820713746bd83f522721e4c0b340a581361bf43cb86fd0136065407d8d7b07ea370c6ce879319a5026e37e830d0cb2029404d8ad1153e0b6c0cc86d50e4a1acc3c18ab6814b029437e8a9f155a2b44492876b0e720fbc718840e814b196437e80c701f635ec1fa87930206071426280a51b61)) (q (ReplayFast.packedGroup 6 0x47cc113430d88063cf2181c69b0a7d0b5e2bb87f28587165c87e42b1947a16045fe429b926a21fc48988c9098a229a141c3ef034a001a140c57d0d9509e659f8581167909c62f0901884d728a450781bf14a108f67378ac883ef1ad44bb41ef90f2434a0f5c30d0fa9027606f809c83b3444c51e401187f600420d4c3dd1dfa06e43c886ff012b137c16f80a3012a03e20d1c6e511550356173868c80d328945678a6b10f22ef451f40518aee07c414081f6801f01440d190df052a012c1bb8ffb001e07ac81f40518346153c0f787830bfa01447568e2b23ca2b94158400f80963fec0d18c910a9e07bc86f82950a5a0ddc0d492cf00d240fc88a803311224b14192867d0cfe43f488e923d0dba08d40ec800f06860ea406a41ef8346437c14a804b06ee0234044903f1ff607ae8788bff1121068e2a78377034e068c2a28d59052a07ac045808f223a446484e83710e42460c08e908a83d717840d185210a9e069c6ac804b0d52508c59941a38a9e07ac90580c1034e01a429e854f03d647b41d241958b2a0a6c113404b8096150c29f83852105060e000816d858201c488640af804a00ac208404b8706012c23d90830a79012e02580ae82c7493411e41539d064dca0a2ce691cce18fa006c195028a060c00681532026058c0f8888702da1c1c3dc825d0c9e166c2bf8fd70c85060e0f7816384d605140ca8163001a060c66c81a31a6212848d3907c8307054c1358145032a00348098701232e060c353426b82c61efc00681451052054c61186271b7241ac44b4195832a156a0d1c1630b4106560a98829001a080c0b685f70c9e304c6118755032a4664073860f02c605140f88fef0f7e0b9c8798dc5054a43b4854907b0ee243620cac49d0a2505b642d866f04d605b400681950cea1bd413e8ddd1091065642d800d0bce209c1ff878f034607bc8a586f7266213ec5e98a3d07d222645db416d82c6003469881950dda05b41738fbb18ee126c4ed426b801a1ac471283ff0c8507be291816390520b74006820302c6195c66881cd1df2060e00682030f5214e42638aa482c720a430f84bf1a25054e55e84c71551051653184c714bd046610992910db500364148145001a046438b84bf0976060c2dd863303de0adc0a9830317b9054e05182dd04e209ac610816302a6129c1cc894683df028c16e82f703de30944d241efa4620c620c1c1670019051600681190e2e101c0a281831c4a007435841838e2e05140068183003a23542f7867505d607bc0a387690e0e1ee45e5864883df046438b800d05ba30820c1c00d02321c5c20381831c3d06562af8caa8307051400681190e2e101c376916901fa38f40b6cbe9098e2f520a2c145001a194c2ef82dd0cc9051608c800d097e4024051814500160fa41ef82791d09051613992328233003416184bf1aaa187c6b5867702321e44375828319ca085c353400d801a216a08cc677104e065204ac16d03de3fc2006c095001a1c5c34985a6801b003438b814505be12fc0c18119037235a400188290c3e380a0c1c81b05be12fc30f8183037235a40018e02830718a43f890ab0cc2060a006c095157e1c5c0a28629001a33642f388270f221d943b980a71a1d00365318095001a1c5a08cc6290261003616b814511fe365c32387910dd6003437e8bee801b23fc3148119083e1074416800d0cc3102433046478c0e41fc22a8beb08124a4a16bc2df104e0b9c3c8879b0dfe1c5461082d7061105162738d310c8e32f40a28be885af09740a382d71275051627382df097e051471246fd9d724a3a323c4c70c8d1bb66cd84c71b811a4e16f84bf0dea19d40a286b08ceb32bc2638cc28c6b3ea4003462784fa0b9c25f86230c52189c2f685810a3647ec3ca87b30dfe1e242b683f90c69191e27382df097e34c47128cab028a2f522adca4b098e293a141c2830ab6326a141c4c705050c0e6b48d89127502562ef84bf0c9e191c3328d6b0c3e02543768e0c812b12fc6b5861f012a12fc6b5861f11fe0c0c17383a11aa919966688b448c8f0b7c38b4593897e18a442086468a8f17dc2ef861f22fa14841a593808a472e842638ba48a0705d425144e78bc2028c27391610b8e199429e44e78c5a10c2253c4df0d2612da218c4df05be3e2c337442f9f5e475a203c40704e624ea203d42704a62f721d3c5dd0c3a18ac38388a703721b0c6f4825d03de1fda1d0d16901fa20b437486eb24f21c4472f8de8828b0b9c05183a10e221bac37f882d1fa205121d0d2a504ba30846b481470fc50e762d18eda8487176c12143978a0a1e021aec35d000d0de62ee86ca86db136416e8199254e1f5a112c5dd2495013e1be92a7044a013c0e7436982023a2c1b44225844a0732082c07108ee0412196cded0112019a194c1cd055f21e477c42a9a54e072a142cc9316d909e600d8ff30c81095631590c7190108fe7e0882c845b09ec17493ac842f06e404d41f785d61e52054c2e70dee3efc1ff868d0a1a19d406e8179047e02a20b3c6570299055615f85f70591046600f839c821b25f44b48e7312c9040e7d8904481eb29fc53582e715a5035629e85232089027e11a905e813b05bc0b580f50fe901f623b85fb235a008202dc05900a603ba010c0210a5a035416f810d00b6026c32b827300b24b5447886b30c81016e06a805b0bfe) (q (ReplayFast.packedGroup 6 0x46b40ed8163013e026c16484110045027e200808f03b60a2c2f185cb0bfa058c16f84dd235a0a242e780a1052204cc5658abb013e1d72050c2890d820b2202ac08f05160a242e7840109b60f0c02a8031066a3b841cd8326813f10041aa82aa811f0a2c14485cb0142023c0448031025e027c144844b0d81027e167809f01420a24145808f011200c42e5812f089611c41a4814b0b9e17f416f85e305921374478813315762b2c88e875d05de13c40ca413382660d1c2a6409f81420a24145808f011200c42e5812f03d60d1423882df0bfe0b2404c809f201e13741a28349223e32943ce843704761cda04fc08f01420a2414580890062172c097844b068a11c406f814b052a0b7c101807d1576437c8698ffb2232447404f81df058644820f5c5cb1911023e144828b080e07ac2e58433262e04bc9328ef508e2023a219c28905be03bc05081ce83d70b7c20084db03d624cc92680ee880f0b7c219843702dd023e14585cb05be04bc05f82c9111a023a050c28905be016a02ac2df08020284356805501dd0d562fe832d08a50d1e70a8226864f0a2c3458f52859f17f4203407981be1f6403c409f81b608d48c4809e85370c9c48780fb037232042f4829a811f023c046808b059e22f488e4255a34609f453541d386aa0d1c57285e10a4201ac0e940af8bfa178412a8c910a424de4057806b001e24ac15180bf1a1205242284529a5860c7a1bfd2b90ac507b60f6837e8a470df48e6443b897e10ec00645138bb221d21b4c33f06d113ee31585410de6245a121c1010485129e3538a62890b121432785bf11e112863af8a3c893746640aa8612879b17ac1e6425b8bba1b0c453862b04ba06e4383825b044d108e26084e3270505f60db828302f910562b988da877b1d4407d438392fe0b949e6810d92f625940928971099625bc08682e50bbe0034328896904fa130c4b9861f22c207dc14686e924f2258c6dc84a112d64c744b342e592fa04943148965021a25dc4bd85190fe206e40fb897f0bce209c88987910f1e0cdc3b9838305ca1e4a1c1c1250c5225945fa8968804317ec0104125821a25dc092896f0af20ef4092810d12ee108c3c9897112de15e44b28243021a25dc092896f0af20e0c22a897f0c2e17648ec842312e2259420a864f0d2e46644bc85f70a2e17c44b34423821a25dc092896f0af24f341dec97d0fe625fa1c1c3830c9e06949cc93bf12ea008c4b8897f0c2e04944b7810d12ee15e42ec8ddb0b3a34748df886312e50e0e4be8125021a25dc4b78579273625fa1a1c2e7074104964b2810d12ee25ec2b9812503ee229c4b44125821a25dc4bd85190c321b32086c28312fe25ec092849b021a193c1a1917d077a077429e897912f616042f685430372008c1c1883b08aa00344b88423067625bc253915f04cd129e15c896512d607cc4b4449b821a0d0c8be853d0b9a25ec4bc85f5094d0d0e08683bd0bea0e0c22a800d12e20cdc1a185cd0a4225e44bd849b0846129e39e914b0df2436a24dc97b024b0e0c4b883fb12e616c4086864f0bb600342f0814d024a25a44b5876312c50d0e08683bd0bea193c22a8383001a25c42f0853f06060d0c211819107f225cc30f81ad024a072a1a1c53f03721d1c379834312d10ef698b810c87074f34086c4a7021a0ef45d88022821b129c4be89650c0e1e44375838312ca25f44b4810d217606e407e800901f50e0e2f489790a42126c1c144a792fa19bc595800d12e225d44bf897d12de1f2c2538963000e37444bd8ddf1d5625ca253cd4112f912761f48490893739644b4445b898a349a057c017015d10be30f842e86b313741ac4387898a0e1a21ec4c31c4501ae294806a864f0c9c00642a98b6e18c4317862d28ca0aa41108e87030a187c95481cf09ce14ea20fc6190b65107630e8e8088230ddc310405d806e0172205c45d1db10f2e2ec8902875b102c22742a185be0a821c3c575275109561c392be83eb02d4659414f857a12343414023829e29bc01187bd1521053e0a7931d04a9053e5238a91029e008e12a8023199a25b2011c3ad15120954517802303ea2a1426e846f080210f466480fd14de4eb413e8a5a83eb008c51783ad1512095408084c708b60f2c54384d303ea1384548931d14de064c96b9150879728bc12a93770e8e4c7438a91b314dd07d60fa8a2e804728bc1d68a89148e008c5488411150a04041e58a8709a607d676a81f514b5104612a85f508de10042264023945e291c2088a85020213845178a9100461d62208d3cd04a9101e2379314879744ec9bb43ad834a0956517840703720eb45418a8d0aea2a3c40c83cb04a9101e1d68a83151a15d454780fb15162a4428c85e7104e444c3c8878f066e08745178bf514b50f2e48c8a8b09920a0c54442558bae09521d6ca91075a001c54543ad951e28bc41387910ee61d942f383ff142a2a34053c573014d0e96051836c86eb16040f9417d89ce05f2122cd6317ba0f5c109d3fb0fa105f632b83750731035e28d8ea08023192c3a58010808706fc28c857704fa07c43538cc51e0e1bbc3748043060e1cd493c8421042615ac2b78de901ae0eb412283cb02fa49820fac14703e90e6616d8273191d0dee7c3837b1ef90e169b88c6487073cd407d437190ce1e421a1c6a712c90c969e680068633159451e424f849e) (ReplayFast.packedGroup 6 0x223c6ed8d5b0bee22e424787da8297020c043808511c624c45318aa31f7a3d9a098c18918b504be041808524f204bc46f893d1ece230a097d2790e92020c0438085095212ac78188d68253177c2fa855508a60e7c06680b6813f057c04f40f389b203cc04fc09f1ad504767d78ff923a9027e0438081010a187c131811d1c6e027c723411d84c6519430f80a301f21b24100800b019e0e8a07cc263010e02147958ea707b23cb2079c08701020214079826323f2062c71b40f38122201423a908501e620ac27086110106021407c883f107a215c088c839021317bca1c40f981060214088880c81e7042408e810101e620f414180f8823b020c042811d1086044445f411d8c6e13649e2815702c2056c8b3860a822333140df82831045042604080850f9a1f6c2588703060e108414187ee81f302040428101042a03cc463409f9ff210ba048c091013e028623a91a0813f255c441809f129a3adc07c877a813f0a0c048c091013e02844af8091013e028444189390106021c254875301f31c1c25888d08143135c07c81090142021c041811109524684237892e822346843a98707096211bc45f4109a34211540418087010a3a54744874f066e1cd40848a3d1d6e222443d857122fa2092084c08701063a543a987070e9a1d049bb84b10fb503e626b91a110e61f9c23789210202230c079cf330961027e04889431262468422a846f09ae28dc55187eb0202196a048c09f0121037e26b896481434684237886c813f0b7432985df19a1024630f84d31106255c46884b10e061cd475b8d13129901e623791a080cb0d74006400580f20244002857b04060ffc51b809f066e01942608be7166211547378130813f11dc1ff888b0bc615ec91281bd17ee13045f3861f080637541ac84550c0e1e443b28b591479024600280790122027c0508d7d0992037c3c8867b199d037e8d68a07017b119c30340a180fa01e204fc09100f2001403e8dc6812342bc0028079179e489419e83371aea2efa002c5e70c2e15ec6408005116e01e451b88270f221dcc2608b91147a13045ad807d17c1001600288ad00f1001603c8005116e209c3c8878f0ee6452c3008a3709822e8c2018a3d0b2601f45d440058bce180c3c7914b0f221dcc2bd8617190222dc03c8a37098201f40478b91172e100c0028a3c811f1fec27c933080f300342bd83ff146e1fcc5ed84590df501963f9806517ce186c3c2845520d9019659884550df5017e17a833280a70e1451b402d805a0114029806505f5014e0168065009a46b40188045058e001c082910c805b00b4022840105fa11ac30f85bf08fe002c77093968063023c31693be805b00b408491ad009a011416f8079006209d447c82bf0d3a1aa436a800101fa0b9453f8ad3157e28fc1168a54806300b40ac82df045e0444084808b00aa00c41158079008a0944029864f009a001c225405391e210bc005402d80a6017c01680798e4a195c1398ebc80a7011402682df00a6017e03c916900bd01e626e93c5009a001a02fc4dd0802013416f805f02dd014e26e93c500024e148d682c71eda10040ed833727ce0dcc1a6858502de024406f87c113d6280c4fe84c90bb243ba026c053009a019202ad2d3045d014e242846d00a646b402282c705f601c48569081221604a41c14053808a0002026c46d008a0d3c30f862f09664aec00582fb053e100494993fb17b90116200804508da49fa022d1ad0bc610042fe805501420114026805300ef1b94320405388961c2a026c4dd009a178c2fe8045080206b40509133039d01368d68045014217f420085c70c5e0134475807711821102026c045235a100431780a10dca1aa402688c1054a2294220404d808a46b402a80a1009a00bc30f85c70bfa155c73f8f6d282e22a2026c40100a601dc026846b24fd01de30f85c70bfa02f48fb86a911d60a941e940538c5e171c2fe840102ae110402688c111d5013630f85fd28c60bcc4544045a35a011423688b2808b100402281db00ee013402981e30d81014e02680770142011420087dd00a61ab41df87d680a70d8c029819880ef011420081db09ba0b7c02680550142027c20085e300ee08bc06f805300f218b48ba8d6906c501e6a18863e80ef0b7c05085e300f2037c19580f30c7e1aa403b82a5001503ce02680a100a6015420085e30c5a45d4051836280f3100402685fd0bc637ec12382cb1bf6171c9648baa80bf0a740ed404d808a028402a85fd0802178c02f8373009a1abc07c852a809b0114026405f808a10040ed80450142015402685fd0bc60cbc357404d85be100431786410882013403c404582220b7c93185fd0802178c022805f01e606c427740f38bfa015415a80450d5e2fe416f84010bc6113c21a83130c7d017e02a80450d5e0b7c2fe85e3005e149c1d684350c7e017c5fc85fd00aa0b7c097405f85be011402a86af0a4e00bc55d404585be01e40998157052a158430a83fd008a017c0a5802f064203bc0ac826305a2047407986a50cbe06740cf85672592162a0a5c61f029645ec00583d505e5052e2fe88a8826717f42008437089d03e60da80f8825f2aec18982b481432ec4003809f88de17f4047862d2331023e16f84dd1f15015602a808f21250156047809f1aea015204fc08f23e9015602a808f0516172c2fe84010bc6))))) (q (q (q (ReplayFast.packedGroup 6 0x234c4b08959110a061c477418b894e28da0c3c5ed06e905f61228ef517ba0f5c0be83f300be1f420b1c2350251024630f84310121052630d8e10827f193c3bb864f057e20ea083c2df0345040e8d185b1197d03865b4859a817302e46ec91d0818b19e407092130a8502be00f87910bae1b443f9861b156d01d62318aa280af074c8be401f803e0fac03a80af104e015c00f860708aa031403e90e7020634b46a883cb1a6d040e22e8d611b46170458440af803e0a0c3038827151611742348d9d08e2281203ac3ef003d015e30185e9104e007c1418dcf07de180c2f48607104e353499b845d07fe367c0228b72803f17fc02b810300ae007c30185e90c0e209c0578dc708ce01d2057c60708aa015c2ff80af000d01d65038d4d12aa041a02bc01f008a181c22a86030bd2209c7c28b73000a373a00fc60708aa180c2f485e5104e17fc68d801f17d602bc949806b072617442dd85c908123f8c0a480bf1cf601d409f838907d2015a054c59f171d008601080a880bb008402e4161804231ba0afc02103f50576010917682b7008432f414b80424b3209ec0210c0904be010866a8253008490340b78f8202da08ec3e503d104562048270822346846f0410f88be4e8a086c45f06d104260df84ec82070ddc00340f981f2082c1078f1c81f33b941038ee681e717744198280816f04f41c1409f87aa1f1a043c2830b09021600688a681070a0c0e640438042010a040c0fd012900ee07e85588063176c6f84011802246f2010c103016e03cc48a80310f221ca40108081124d00c607980f90061008608180b701e624542bc8083010a1d9437f8021066e14c42d782d9119500863a580870eca00ec08180b701e62454018809f060a00047ca86890906240472b80211049021e05b80f3122a020c04383f9080624dc26284aa8077040c05b80f3122a00c404f8305000200144a0885100760422079c10300623adc3ba86730e66181c5ac8455066e03cc78d810c81e700c40818eb70eea1ccc5ac8337013e0c1400086730c0e115441387790e76020c04381570cda03ca05bc1030062027c18280010106021c05b8eb70eea1de433987330e76209c301860716b2115419b906d021a24bc74a84610d3204543fc410d810e021400687ae816f00c405b879101f102de37f80b68213011449341038062027c0818083010a256c41387910dfe3d9c4654103806204243ba8673104e180c303894f0bd22094081845500623ea42cc890708ba24ba084c031013e04244128083010a0434081894f104e043c3c841038062027c18280010a4244d40f28087010a1cb408190f6821b00c40848825021a253c3f6809f01060214087c6ff1ece231a086c0310bfe18d2084c087010a146c2b8856f129e15dc2ba885709ce247207cc82712b5027e018809f104e20d2079c93d1d2a24ba05ec5e10299027e04f80bd01e5020604380810af20ec2079c7910ee61bfc0798eb7016d03ce43d84b1118d02f62f087910e96020c04380bd0bc20a0c3c886ff096228dc32b874b0106021c44484a9029a21ca05ec8d70cae0a0c53184a9029a230a05bca3d0962232a04fc09f0506239401888e91d6e1dd4339882711e5027e471809f0f221bfc0b0409f8062027c30387df08b246b446e409f817a00c601888308123377c0784031812203cc4098031013e020c042880d016e0aec41a8f6705ce1bfc388881d23661f2205bc083010e02047ab903b01f2426a018c09f0062020c0438081119a0bec05b810914c6235c44782e9213e41047b5815d02be021c042864f26764e244638b3b1176232c28c84c90fd1042604f80b705f6233404180870102042445782e305aa427c820870302ba057c39a864f2676253c75b895a8213027c05b82fb119a020c043808105ce427c82080f982ba057c7c540b78106021c45a88f311c6224c17587690e0a1c1c39d87b909521d647e588de813f020c05b84e1106a027c07c88b511261da4950810e81f3027c41a80b709c2020c04280f910be042442e40f9806202dc2708835013e03e44068083010a50e466285ed0bde06e40df8825226a228a07cc083010a044441e409f9026207441a8031013e02dc059826301f21c442708083010a193c406943915de17b40c98825241a304c08640f98bee177c0418087010a1bfc3a58f670952230c2578ecc813f02dc059809e816f04a405b815f023a03e40ae8f8a816f04a408e883501020214097903305f6061405b8f52825f204c173880c823b04a401885df23f2047425a85f51d9904a6018809f03fa07fc067802f23fd027e0188323101100c60948803013e00c4305812f0bea11442298479081a202a094c0870062020404f8e47029500c6018812882970b7c9c441298102027c042812f101238dc40182df271204a2018c80307b6056c77b811d025e200c04f8083010e0204812902720421914018814a82b7200c7d7412f9006027c16f85f5025e02e406681870c163b840b5833108f2071a097c80322d5027e16f8755013e098c32788f10106021c097814b91ae24f44978e950ea61c1c2588888825f0b7c3aa8439013e098c32788f1001a028c0a5812f0eb6056c48589210bb647642ba893682b7020c04384a90ea61c1c0ad8161916a12c4430415b8106021c254873b0f6e1d4c38384e3010a3d9c33188bb117e) (ReplayFast.packedGroup 6 0xac38f80330f5a019c3f28a1d1432289422c8f40806700d401980371c66056472a403983ae16f400a85b90b6a00bc2a9808d183a00e4045800307e6027c11882b51e8a00541c4802f01b6014c7858f0900de3c3a01cc035007200cc73081591c81014e06d801507de075c23d845507d20ddc27085e11a7a0c04101868516761b9c134830514120004029408d800618cc2cd40598bc2177c082402f800618cc2cd8257035e075c2bf84e1000618ec01782271df217842ef805910f1022612c813080bb0b047a54059904208f200ac8fd1c42005401185e10bc60d7c1bd401580460dec1d481d7000617842ef85e3002a3e0479d850b077e1244721811f0fa6080c10781d11de100561f585df0bc6178431c80151f32124408f81d7000618cc1f683b5077e01642cd8f451d223e446f683c71ee208dc0c0805d00563be203dc3ef004500be00185e10c76069c0174067800603e471c8e33040a38d2029c5e3001a177c2ea8de5016e46fc07e805280b3000c06d80d31c7100be38f81cc8057016400185e10c76178c0e6844b1cea0d9c1df8054804f000c31d8633063d000e00180671ec60adc76e8e91070618e431d8633024e04847108c5d0289000e7b1800300ce09dc013826f0b7200ac37080d102e217840e686390c7618cc2ef85e30b760c44162811f120a37d40068023005e01d477c8e911f323b747b8826b047a14e460a8c0d05da13940a28e2101da03640ae402f800600ba033c06700061aac2ef82c10bc207347758c1f04d64fcc11e82e91e95019e2de806704960924159406780062da2017c5e10bbe0ca2015c5e1000600ac0468089249a3be47978e4b0416252c4298859109a16047ce402b805e00ac2da85bd0bbe019c03d82191d4a092c15a818280f70f540eb406780063764033863b183206240eb4067805e03940018dd9019600ac31c85b50b7a18ec2ef85bb18ba0c4415a82c50276113404f8168805f00ac01780670bbe000c2f081cd02f60b2443c80e90b6a16f48da82ad0001019e2ef802f0bc2000c0e6802b0b6a16f4033807b10f23bac18882b480f7000c2f081cd1df2000c2f1807b11ce28ca03dc02f000617840fb84610a1e177c2f18f9907d61272033c5df0bc207342f182c51dd621e413581f7003a2a946158a38805f000c2f085df0bc6047c0178067060a073403d80231c423be401b8879047a0074552845d1dba05dc1c6407b80ce178400181cd0bbe0fa428782ae80cf31ec017c0030b7a00ac159824b04460adc96385e1039a0a5431985bb01c200bc0338e3a805f047c09c8f171c42399c77c8e4b1d2203b4058402b80f623ec90b82490bc607a400c802b005e04bc23d811308f6000c2f08ef9059a07da097c5e10bc6008c1b28f7d193e388203dc5b50b7600fc072801900f61c748c541238a121c3c0f9401189c6004208ec2e709c618ac40a8edb08461c1c2d2831905a504562bd842481ef0b743e78d4e81930b7406484dd05321582067c4cb0485033613e841e818f138c8e340218bce0082060c2e7076502fe51b8de914c501d622e8074817b2c3c3cb86a681732ed400283f4816b147c28e8511025d02460e681ee80f3302c5ca8cb5195627042f58fe080d7088404d405b85ba031c434404b8a72062a014cc271eda403a00dc0290c9e006c98e804b00b6032c070806b0929016e02580bf00364c7401481ab0506178407b84d10976151c68485250169012e00d931d0c9e17dc8cc9399005206ac14180b900b603dc35d861f061a423c060401b8c9e07742fa804b017e00a400d81ab0c9e17848d093230c120f0403c80bd01ee03340c4849528c603042cd80cf062e0d6c04840f7817e0a0c8b540cf8c9e1ec205ec64f01790306327828307ee199c0f040bfa732030405f864f019e0c4441d40cf8c9e20ec06783df0182033c014801b28c634d2067c0c1234218242378f3d08a5030e0068558818302fc01486bb0c9e04fc2fb919908f2006c1268f93035603046e282b48183178474182a5201a518c17c40bf8c9e333405f91a1093502fe32781dd005206ac327859b2646182405f805b00d60f5c9fd8b9d0b2101ae014917d226a0d6c03581ca80b700a402d917d226a11bc8f140bf817e0f0402d40bfa646193c2cd81530c12226c3278ccd26460afc2cd802900360f5c69a82dd1b52350a048c62f0629016e327859b07ae0a0c65285908037006c8f2865d15021402025c64f1c2d00a69e684e70c9e07742fa8f3d08a600960db817d0096009405f80cb019a06242798fb5001600a40c185e105f20acc29081e88053193c2fa9317107611141338271188100960258283004a148437084f50c3e0452012c04b036e05f405a817d004a000417d816c804b011416f81b7004a150c02d80ef0a9e0efc280402585be012c0db817d0372072405a8091004a00a40448195023a2234159800081230a0c0be804b036e02d4060809109e9030606786d724160acc0c140b58c9e17d43078b2f04ce0ad49598c1d0b35012e16f8283009602d405f80c1018613d42698c5a809705f40918ccd00960b044f080068097048c666800708f6374402580f70285048e0be81990592001c6e8800f009603dc00082fb00e2048c1c141998b9e0c0c29e85c50b9605f4141864f1f16077430782bf15ca0d2c15187dd072209d436741959596)) (q (ReplayFast.packedGroup 6 0x1660018166805300d4017801d004601642348029136603f471e405980b200740178065015630a2032c059005600bc64584d5003a2be416e8c6900a6302a02cc01d115a00d4015900f00b231ac8e28b1880b30074017802b006a22b4013900f007e1e4433985d700b205240bf828480b31bac83c86ff1b862d7453188950ed209041068497044900fe77e806c806b46b4001803509be042c16e802b005e007401181cd0cae18fc66883f51fe6158401386a9154a09ac11e83fb0986117441387e127361a043c88ecb0e96051c255855d095900d6287802b803a2b2401a801d0bfe00fc02c82c5201e00b42ff802306be1244888802b045101660118035235a01d40018023006a3bf43c8864b007e007432b802b029a35b45518d19004d00fe051803f02161f5a01fc5ff058a19c201ac035074a0b6c01f80fd1ce201ac0968ed305c2382422a86b8807f00d441387910dd60e94017801d1f76302c10b8fe8806b00740018dd309b20b6c32a80930fa2009c02d829f07d60e8c1cb8d7a805f007451c402b80060b7432b817f19a2009e0158a7500b200bc0118065004e4684237800d00ce00fc00d806f1b0e00d45ef833b04f6043a037c027234211bc02c806700de15e455b861700e62a8451a8425143501ce0178059004e0ea40328653007e09cc0fa91d080df019401391a108de0034033805908aa00bc01f802318a628dc551827b02020cec2154067804e135c0338027234211bc4f6406780b2132c09284d7004d0196050802680b3009c26b8a95005e009c16e84df1a6a0a64320403f804e4c7453a802b946a00ac013847d262e009a015c02b070600fc0c98059156e06fc3848a60807f00ac557838300b206fc01f8aa1021a01ea01fc0270ca2136402c81bf0af62adc240803f00ca17dc43e4065804e120434b811118ae170c28b8d531e3203f419b93ab052500fe01f907c80bb104c08080c280b301645578a1b005a0e0c0c98ab71542040435b8a6080b30694013403385ce096a017d399004d00ae013801b1561009e55b805d156a000455a8027005622dc5c88ab5004e00ac0028ab3003e1e443b28b590ee60b5c76083ab07d62a52015cab3004e15dc55a82d700560a0c003800d06ba2dd44c7829a8057009c559802b03e22ad402e8d031f7e2f7a015cab3004e15dc55a80af006623140328cb4804f2acc55a802b005e01640198cb514c6139c3c3802680b300bc01582df156a007c3c886ff0dd6017403386a7105a06e407e916901f6340c02c84d90181019e017802b15662ad400f878f229601745ef8ba309ce0a0c37b9331178628dc27e85750ff500be01582df15662ad400f87910ee61d942f3805d014e2d6419b802f023e01bc0338bc317462f8c4928db700462f446ff8a3680cf2acc55a801f0f221d945ac83370ae6146437f86eb0f1e179c1128bf5097e0304033406f95662ad400f87910eca2d6419b85730bce1dcc01580a70c2e01bc64c8be3004602bc6ff8aec805f2acc55a85e7003e1e443b987650056029c30b802f005a01ba017cab30ae60e0c55a85e7003e1e443b987650056029c02e80af005e07e44ec919e805f2ad405784bf00560b7c559801f0f361c543c7914b0f221bfc37586f7254a0354998808f018205e411c80dd0b0621c40b0402b960e017458d8ab3156a007c3c7914b0dee0354998857f0b022d5401784fd0ff64de4015402f956a2d44141802f16a501be5c88c99088e329a033c05d156a272c539882f19d101760018ab500ba007403382730cae15a403791611ad20fa403b406f80ba01bc28b8ab5156e179c04d86c7119d01be0398ab500ba007400f87910eca2adc30b806f013606e43af8db31ace01f42238d8a80df01bc55a805d003a007c3c887730eca2adc2f380a7156501ce0378ab500ba007400f87910ee61d9455b85e717c201f4139865717a215a44b2882f1786029c51e406f956a0174033c01d156e00be00f87910eca14b442a875f005e128202ecab1156a2adc02e8067281606e404d8911000d019e55a8ab7104e1e440be86170bae0a0c00386570ffe019c5ab892918e6359a033c17d156a001c32b87ff05062adc56f869105ad017655a8ab7156205f42f386170506231465b8a63160e0d742bb871b194d016655a8daf104e3eeca05879101fa06e437f80951aca369c2ba822480a7209c3c886ff1f7634fc47b403f8dd2452c3268662807b1e7c0114039867e008a01bc79b0e2a1e4437f8aef254a00f4a0f403580363152004c3bd11da0022019c283196900be5ab88b71b5d00ae3148617082a461a013c7f30aea326200ccdbd000a2d7a00ac03f0032462a001c015052e000a00ac8fd1ec6000c00a813b1f31005600186390c76178c04e4003804e00540eb80030c7218cc2cd83d507de0fcc0444027804e00bc2de85df00560acc02e402b8006009c79b802f1e0a08d470580db002a0ddc2f085e3060a09a437192830602394c03980351dda047c2918e5c804f16f401580150b6a00bc31c85df0b7600cc25e8d2508f60ad402c82c5004d00ce001801507de18cc2cd85bd0c7600bc0eb9417063a0162015c5b50b76113c0eb802b002a11cc059402b8056022c00a81d7000618cc2cd83f304a6027a015ce210072022c0eb801507e6027c11883e902a20e041f783770006178431d85df0bc6) (q (ReplayFast.packedGroup 6 0xbac1e68701094a2af200ec283003900d60008005006a091455c40358506029a00ec02907ce143a002c01d005a001200ec477006a007c3c8864b003a013c0118059004e133c539806b00ea2a8c0368d61022e325a036c01f1b6a1e42035c035003e1e44325804f0046016401384cf14e6001400e82df0dfe1bac33985d709b2381c5e08d610182325a02cc04f003a14b410e801d00b2013c00f87910eca2d6400282df01122a8c011801f0f2236d46ae4059800a007416f8089009e008c03a801f0f221d943628d211535013e1f7800d003a013c3f98aad09322a7a027c5730af2007454d4035803a026c32b800505b6007c3c88765003a06e43af8035009e15e402c807900d5016600f879103721d943af8035009e1a8c4338aa2809f00746ae40358372007400f8791006a0d043b2875f0dd612843538ca0806b1d943af891f147900760278477003e1e443b980350c521464002801d0fe206e43b28ed116b1013e00e8477003e1e4437f86eb009e001201ac01d08ee007c3c886ff0dd6001401a804f809e29a201ac477003e02b43c8401d88ee007c3c887730eca001451e84a10ae6146410f4005806a001400e801f0f2201642998a3c80b300d4002801d003e1e4437580bd147900d602c8027000a007400f87910ae61bac339852d0bae00d4002801d003e1e443b2875f03720fac04d405980b20012010c38b003312dc01340058a5a02a43758477003e1e3c00c8005004201b42b9868716ee2c3c13e80370d4d01b60028019085a02a42eb86d1001a01b456a8b05088e0fac581406d803202a42eb842d0da200340548477003e1e3c00c8005004210b43b283ef07d6008c049846516b201b2010c42d0bae34045938aff15ae2c8c53986d10bce0332002c005015214cc1f580928033025400c83eb0009006604a83eb00fa11dc00f878f229619cc054852d00322b5456b8aeb0d0e02740478a36803314b42eb8021012e009c0a48a631a0e0062010c52d0ae632545bb884f00422c3a04bc403085a1dcc3b285d701621b4419b8b311d3e115407e928f16262c3c2c98b0c812b01f42168477003e1e3c8a580a90dd61d942968b3b016602c404a8337004e3a7c07e8097013202bc41680aa812f02a43b2847700fa14b459d80b30162025401385d7085a1b4400f8673013e025c0498b4316062cfc3138b3c816702a40028533012502562968b3b08ee007c33985d7012a381c04f8b43160609e406a40b196b22dba057c52d000a02e45318867160502ae00285d715d6103c51b808f0da101b6375852d0bae09f43538037025601b4683807d16e501b6095806d0da1027e054809f162d02a63c8801f08ed027e049852f013d029e1f78028813f0ffc5da8aff088e29cc03e8d071641026623b8005163a007c5da8371162d024e04c85d7012646b403e89650152027c56b8b9f014e2ea2054c5d7179e2bac5fb80a7a0fe48943398096813f1df456d8865171a2f24173907f2156489437b850d0d1a07040dd818d031e0fbc1e885810b0e008c01b814b06720a1c0ad4093813228c405385e7012629cc1a081d88127185c04f87130e2a19cc018801f01262df2053cbdb0682132c0de409f88ee027c3f984cb15b9027e00f87f30f221e3c2658765229602a44359331254a035437b83d104c2097c0bc83ef027a008c36f8e5717c6162204ec5d70da21fcc3ab40998af215ec1f58ada812f0cdc19e899f00460e5401340958292211a049c295060a0002036cb4309962d3a035c027003e19cc2eb899f015e130c54940618676008a02dc05f05ba18b430f862f004e016c1398d69044e01842b4831d063e0a7c74782f3074605a409a876680c3016c16e8273045e1acc02d82dd04e6089c9648203060a18342b0856700c208d40ce850324ea4a54094878d05e1019e31780ef28ca05aa02dc62f05ba01ac3168067023e18bc30f805f05ba0c142b4831d053e47cc02d82f30146086c1d1806d0946140c30685670d1e19a493a81d500c247f434a406d80ce18bc30f82dd0c5a0c7402f8569053e0bcc95385bf0b9221147f9406780ce0504317861f0c5a0b7418e86b300b5019e354861f02fa019c00583b900da0b7431780551cfe05ba036c62f05ba01ae11082a902d5019e317861f04060c1402d83111d6a140c04c80a30436183404b81d5252a49d4196868f225604a41e4866880bf05f4033827300da01ac769812d245e0fc41f0805f058901b624491a080cf028426c806b05ba0a641b6806d013248bc32c8203060a0b141398ed30a52017c1e28067094605d43068567012e03740b1406d89b21aa4033406b8cb2136416e814f13b20fbc0be83a5012613a401482b708360bdc035806c812705f41f789d9074a0d7c03b836d0a0a1852046c2dd0117195c02540818bba4762027c6a7105a06e404040038006013a044c0030ca901ee00187a080f3000c26640778006024a039c003054d01be001916080db000c743406780064612032c0031c05012e001863e807f000c2e940358292012a017d3e9154900ae6ca80298002008c017802b006a00a400e803f18d628146158d9c807f0074613803f0f22192c16e806513e2261c20589e709be280402989c080cb179c00e8c2700b2009c7f08c49127e03f4032817f1545019600e8c4905ba00fc3c886ff09b205a40a3876900f1) (ReplayFast.packedGroup 6 0xcdc07e8013214a0116009809d006a014c04f80e900a10086010801b004201141a98006808b00846ba810e80431374167802101fa0114009805702ae0cdc03e40578002008407e80130a3201140658057235a0e0c0148bbb012a024c03a8c0f011d01f600080e100d74294014405780ae35d401082dd008a01f41dd806a80fb015c6ba82dd235a01f416e829880fb1aa4045406b81c207342b0808a80af04cc010c057278a100422083371eda00840008a3714c600fe0df806a80434f14060800100ae15ec2008441066e4f447b684b9026e0e0c2fe804500423b7c1b9807d01121cac0df93d515ca4eec2608713022200fc28a85370eda1bcc35380b30326036c1854089866e2c5400085fd016e014c04f8ae5014a064c0828aef02221c4401f87650a2a14c203ec65701c207340644021818200042bd8b1500fa014c05584c9093e46fc39184e109c600841d7407d818200040df93d5099201e4035c27d1e0e004a02bd3c5008a00d403a827d0802110419b800100260364783403780d6033426f806b0152023407d803709be01e4173811709ba02bc1fd84d9014e02e4312862f000e03bc0728057017901ae05f81170c3612fc26e87fd23b21d24058806b08b6004a035c0bf09ba1ff4058811700d629cc03e82e7011102fe25f81170c3613743fe862b0e2a476493c84df015601e4054808d097e229c13e863d283e4a9401982050159022625f878b0b460222058c4d9022e186c26e809709c62a8c2ed84bf09be029c53180cd23b249e405882e70c7a28dc05f86c304b6229c1028094819b15d40094089a2ba004a01bc4df0002033426f8117006e02241c780128113136406080010bb212fc8ec874909ba0224094809b00a6251451b40898112298c4a2806a825312fc45380e101b60e9c00f411d8a9e001a085ca370e5e026a008c4c1023e0042034c061087a3b141c3405f8bba016c70e40198072000200bc10b0915002e07e84d905ba05a40a3805f0506002c28591a100d1002e26c80fd05ba05a402f836128860c8c00b801900ca4884005401989b203f41b0805f2886005c19182dd02d23b4c0c2811d0031049e3918386824b176427d4113805a038200cc1130031008e1b580228243117c011411f88ae008a08ec49323a9009e2758026822f134c01341138812009a088c61f004d019e16f8066821f006c003407b882601ea086c4c310ed042e296843e820b0b9c30b80fb09820e7408e405780ae358a07dc0130aee15d42b980350156139c00040f98aee004a03dc00d09860b7403d802681eb0cf4011406d946e298c29c88a680b709f413d806c80ab017c07a82db04e605f432b805b00de0dbc1cc91d101c61f1402a837d1cfe066a07acbdd01ea0f8c10940f585b609cc32b80f517ba0fcc1b7832d0bf2114c2e6824f0aa503d61f98bdd0b1e3bd41f1888081df17b4728841d0f6500060008ac68123000404840878002021a076c00104a903a600082b080d3000403440e580022b2a070c00110f1036e00080f481b300046d640d580021612069c00109d103360008404819700045b540c3800213fa038c00100e103060009384817b000497b40b98002246a05bc001110902ce0008c848163000468840af8002357a056c001168102ae0008bcc8153000467940a7800235ca052c0011759027e0008b98813b00045c2409b80022f6204cc001157d025e0008ad2812b00045b1409380022c92047c00116f102360008d828113000466a407d8002369203cc001194501d60008b1080db0004608406b800232ba02cc00111a5014e0008bfc809f0004535403780022a7201ac00115d100ae0008a248053000451f401f800229fa00ec0011555004e0008ace80132d340134005998e15dc5854001800213dc00280090026299400e800d154a2b2422c87bb1dfa03f43cc873f003e137c0d480c7143e009c4ed861f011a29e200fc013000a0074564800914ca0004552845907ba06e427b800d27363bf413e8a99013615d401b8a78803b00140098ac9000a004c53280010bfe00748d6804505ca287c6db8a79003e13044568026803f001400982d71589007600480050026299400e87910dd620b407e84dd27a200a200ec001000a27bc8d689768027004c07d81b900020074004801f08b2297ca058aac803f03ec0dc801d085a000427b800d0012181c3c886eb0d4e297453685e7190215d4534401d9762007407d81b9001217fc015801f0f221bac353880f06b900762ff893306b900262ff8009003a201c1ae401d800a28e2004c00514720024520800109ee366477e8673085a00342eb86cb160228c2004ca41000213dc00684e7141a0b5c51e400180020014004801d147200d453c8005003e1e4437f8ac5009e0b7c5328a1f04fa07c4a0f8ac8809f00145628619003e19cc2eb83eb153215d4365899f0996009c552861f0da900d6002801d1472002426c82dd00be2b2450f8ac500a6299200ec2830013000400f87910dd6001451b8ab9003a29dc0278a1d006a298c0c5827d037200240068ac105ae00da01ac0051572000400f87910dd600d2027c0051572000400f87910dd6139c01ac0fb0372062a00ec005157205f455e8ac1000a2ae40008a37003e1e443758a1d14c61a9c16b81b9001a002407d4001800200d400e8a37143a293c5318ac1014a)))) (q (q (ReplayFast.packedGroup 6 0xb7c1d0859b153609742bc830900661c4425f83ce802b15fc2c0809900fa005453482e70a0d005651e801f00f2144c032806d0b36151400f8ac50a2e0054534825d0bda151430b82e704fa4a94104871127ea01ca04cc5810079025e3148419082e0dfc1474095804200a400640938042002401c805681230a5403ec06500f9004e032859a800f001c009408185fe004a03ec081002501ce039801280f301e4009406d854a004a02ec00f0c2e144c006806d0da21c4402e830b02362bbc1878a2a805700ac03d405d8096015c03e805c808f038c0b2401b803601ea00bc017007201840234001822e0002047c57b02110236010835e800f001c0aa408b800e2282044c0070f4900066b58000810f363400040859c920002041cccd00010206003826680ff1ddc000407d800e307a03dc697000101e615d800080eb12340004071a3320002035c5f7000101a62f9800080cb193c0004063800e343202fc00711c1016e0038a7880b3001c4084057800e29ca02ac00719d5014e0038cf0809f001c4e3404b800e28b201fc0071a1d00f60038a7c8077001c53d4035800e284a018c007130500be0038b1c805b001c68f4027800e2962012c4552376000200ec007057e004a00dc47d0001004e9918000801f004c000801d001e2b04263801b27322b2408f8039004a112427681111ad608f200ec001001e2b0426f8117153e186c1fd8009023e0edc00d8ac8801f0fbc00f8ac907d629040078aad235a00741c1400f80020fac54f8ad1001e0e0c41584e1005a009a007c01f15920fac0078a9e805711d4000400f801e2902014c1a5000100962b98ad0803b2a7c007801380422ab2007c0f50af2033a005c00100362a92003c0010026001c15e800b00420e0c00d801d1a6a2a645498101004a003c54b811500aa285a00ec055000200a40058013057a0e0c080802509960ea400d91a108aa0072014c0210052003c006402980020084009801b155a185c00582b9149609ec014800100422aa400d8aa50752001c3298bdd0afe012c989821d00ad00a601480f3143100a60058021005d009600086230b5616a40058fa72341007e00d8000803b2cec081401390de0002007c0a10001002e0058001263a07d2005c001263a001c16e9313234211d4329800b06ae07b40d98eb107ae03da005c00b0002001c98991a108ea194c69a91d0801700048d084752626165c007800705ba28dc06f8551003609cc69a8065039a1b3c08b86a1001608f2007c00109ae039c8d0400b89c643ac51d4009a7320002003c001262600042df884b057a18c498e86410002194c60280bb00fd0006010801d001e002c0808383001e00040038009056e016c060800d0ffa015401286cb232e00c4146400f80020304004800d000e1ff40128053146e1b4c39f8013013a0adc08580c700120b7400740138002027c51b809b0012015401a801300a5002e0008007001201540058053006a026c51b809f003e0adc04e8013913e004a00fc7fd004a000400680c100161b4c39c8a370136002416e83830db2003e08881170115002e0608001001a0094076400187d6004c1f782830012015407080010016034c0354007801e001c01481b90012195c02a802505ba073435e806301820c6c18f80c50076398a007c02900120154041800c800f002404d807b0052002402a80830052003c0dc801f000d003e04f800900aa00d401487fd00260734029800f113a0272014c11d001201540278029004a0384042800900aa03840148055005604b412e804f0232004a01bc27f02bd007e04d80250efe00f2004c0290012013c00f800d004a229c018c1b9023a038200fc04f004a007c004800d01820b7c06d825a8013007401480090ffa009401b86f3009e0a0c000861d006218ac261811100ee00fc0384037812e007c02787fd004a0a0c000861d09ee20b43538101037e016431584c3022201dc01b405984fa1c543838aef254a15b4a0f80dd02e608cc13286bf032d00de01880708013002400f401987d60032004c01d001200a2003c007000100260608025006e0b7c02f800d01021c3400c8069066e0d04000917d0a86039445880130186016406b80088033139c1f4801880d30304046803300f1017e141800107de00e201bc025006e017c000803907de01a2038c3eb015901a6012800d00d9017e1418098806f131c19b8037114e013a01bc1b90a860382012c05f017a017c01b801301aa15d405c8009804a0024078403780aa017c01b80cd00f100de02f8037019a023201bc03700be0334057403780be00dc0668087014d00de07d80d5006e0b9c06680a8806f0fec31280ef01ca44d48be81b9066e00dc3b781a1028e03f434f405f80be00042b9801280bf017c031c35100c614f202fc0fb00e201a402f84e701f2023a038c4e701f2024a034c4e701f201d202fc3510c6a004c2a180e50372061a02bc38f070e1cc45b2405180420032025c2dd022e012a026c1270e850116030811f032100b61c78068804300b402281cd235a4f3401082c5009a01149e680550121013601093cd058e011403882fb02264342022c325279a0084200834f009a11b4028848706a637bc7918d4516ea10ec07e85150372039405e80c100be0112028c7a3279a039402680e1279a0134000851708da00842008d7527ce) (ReplayFast.packedGroup 5 0x12c0088039000e01ec22a8015000206443a083fb098610b4014800f012e0edc2b9800f157a002c54d4015802200e4003807b08aa012c00a8095011d005604a800700f6115400880390096006c03c8a1104fa10ac08083828023003c00c800d009600cc008806d002a00041a184c5004500560188db9002900462b98011012e465c036802d105a010c1d38014800f001c00e80830706008401c804b000e04840808035000200dc13e882d08561bbc37886290e321ce421385ad03ce14da01bc00714cd00d602581010242001c7138a668043001c56140178042005a018c02127d100be0108522800701940108002805b0084044402780ca0212012c06500dd008e0108a92803b0084553401980422a9200ac021143100460108816801b0194008805b00960054034807108aa00f402c802704fa003407e804322d200d2006c02100ae024c014800d08550056003803a80230024014802100b6015c01c80070022018c02a807b08aa00fc00a8001009a064200ac021007e017c0068057009600bc0df87c30086298a008c02100b6015c01c80110042019400680570096014c2b9807f0486013a008c05b0022008402b80390002008402b811f001a01143a18723070e36ac01640118042016c2bc8057001a00e421680830042015c02582430061002e0088000800f0064003804b0016003c00f801514a201ac03c8383004a040400f80011c4e299200ac01f103e016c00a82031fae4ed43d986eb255a010407f8001016a0fec04c4019801e0084003804b0bba17b400a800b003e016c50f801914a201f497393b5042210a400684cb07d62a6200cc01f00f20e0c08080190c921ecc375882d14c9006600f805b05ce2992005c0210016001e0108019000e003c02585dd152600749f48001038a2aa200ec02100ae00542f681f314bd0066010800f002a17b400380570096297c1a193e903e5001e010804b00320e0c003801d020200940118629001a021c01c85630ed61ce402e85b1084d008e02580190706003c0488009020200542f685170072048498d87430e7a1c64393914b0a6a15242a581c3004610ac01b86488033003c30b809100f2002401c84431492006471f8a528033008400c4099802a1d143da40978c2e0de202ec039084e025c215404b80520084025801f147228dc041838303260264506857b00b902660108a33001228dc08f800d001e007c51c80391b560006088800080fb03ac02d4031806206fc0924073820616a42d5926c8037006c00e406d8042297a019c021155100562c085ed0afe026400a8a69147a007c562806500661e5c091403385c2007c56280650c2e)) (q (ReplayFast.packedGroup 2 0x41c30a8061002e009c64e400385be137c01280a30102000c033400f81060b7c9608007002616342c7800f0f3a0a82009c01304da199c3ce8e6d201a1b82007c79d000e163c2c6802f0372004400084c305be4b04005807b08aa012c0688047028e003c03093a51d120e3c500400f9af635b4024810c8017) (q (ReplayFast.packedGroup 1 0x4001808300a20e0c0808073050a001413e82e70d6e08fc9d68e7d0115000e01580068003002c003807b002201a4025800100060234007807500ee) (ReplayFast.packedGroup 0 0x12007c025800d000e004403d84550016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33208 : (runProg 6 (evenMask 217) (s33208,get4 s33208 0) p33208).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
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
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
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
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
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
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4137 := (m.poolC true [19, 31] [2] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4149 := (m.poolC true [19, 41] [2] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4165 := (m.poolC true [19, 49] [2] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4173 := (m.poolC true [19, 52] [2] 0 0 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4273 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4281 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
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
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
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
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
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
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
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
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5915 := (m.poolC false [27] [57, 60] 1 0 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [57] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6621 := (m.poolC false [33, 51] [57] 0 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6645 := (m.poolC false [34, 51] [57] 0 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h30 h52 h64 h75 h78 h80 h84 h90 h93 h99 h104 h107 h116 h117 h118 h120 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u40 := (R u104 Z2030 104)
  have u43 := (R u107 Z2189 107)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have good : Claims4 f s33208 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4124 u20 20) u84 84),(R Z6856 u99 99),(R u1 Z5 1)⟩,⟨(R (R Z1075 u93 93) u117 117),(R Z4890 u117 117),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z5419 u93 93),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R (R Z3092 u52 52) u64 64),Z5982,(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4306 u90 90),(R (R Z7248 u28 28) u75 75),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u57 Z1248 57),(R (R (R Z5126 u20 20) u84 84) u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2280,(R Z5516 u93 93),Z2280,Z2280⟩,⟨Z3353,(R Z6198 u75 75),Z3353,Z3353⟩⟩,⟨⟨Z456,(R Z4499 u117 117),(R (R Z7710 u52 52) u116 116),Z456⟩,⟨(R Z1604 u127 127),(R Z5223 u93 93),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R (R Z2475 u40 40) u64 64),Z5625,(R (R Z2475 u40 40) u64 64),(R (R Z2475 u40 40) u64 64)⟩,⟨Z3593,(R Z6410 u28 28),Z3593,Z3593⟩⟩,⟨⟨(R u7 Z722 7),(R Z4768 u90 90),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u104 Z1855 104),(R Z5320 u90 90),(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨Z2836,(R (R Z5749 u117 117) u127 127),Z2836,Z2836⟩,⟨Z3824,(R Z6638 u99 99),Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4166 u20 20) u84 84),Z6923,(R u65 Z26 65)⟩,⟨Z1114,(R (R Z5068 u20 20) u84 84),Z1114,Z1114⟩,⟨Z2151,(R Z5439 u117 117),Z2151,Z2151⟩,⟨(R u62 Z3181 62),(R (R Z6022 u52 52) u116 116),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z292,Z4346,(R (R (R Z7409 u52 52) u80 80) u116 116),Z292⟩,⟨(R Z1365 u28 28),(R (R Z5149 u20 20) u84 84),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2310,(R (R Z5538 u93 93) u117 117),Z2310,Z2310⟩,⟨Z3417,Z6248,Z3417,Z3417⟩⟩,⟨⟨Z547,Z4559,(R (R (R Z7768 u28 28) u52 52) u116 116),Z547⟩,⟨Z1659,Z5242,Z1659,Z1659⟩,⟨(R u121 Z2535 121),(R Z5652 u127 127),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3647,(R Z6454 u28 28),Z3647,Z3647⟩⟩,⟨⟨(R u1 Z823 1),(R Z4797 u90 90),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1920 u117 117),(R Z5342 u90 90),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u57 Z2939 57),(R Z5784 u117 117),(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨Z3873,(R Z6714 u75 75),Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4206,Z7003,(R u1 Z43 1)⟩,⟨(R u7 Z1146 7),(R (R (R (R Z5087 u20 20) u84 84) u90 90) u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2187,Z5462,Z2187,Z2187⟩,⟨Z3229,Z6070,Z3229,Z3229⟩⟩,⟨⟨(R u71 Z325 71),(R Z4390 u93 93),(R (R (R Z7477 u52 52) u80 80) u116 116),(R u71 Z325 71)⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R (R Z5177 u20 20) u84 84) u127 127),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u62 Z2351 62),(R (R Z5568 u93 93) u117 117),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3473,(R Z6300 u80 80),Z3473,Z3473⟩⟩,⟨⟨(R (R Z595 u75 75) u80 80),(R Z4659 u117 117),(R (R Z7851 u52 52) u116 116),(R (R Z595 u75 75) u80 80)⟩,⟨Z1729,Z5266,Z1729,Z1729⟩,⟨(R Z2611 u118 118),Z5691,(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3710,Z6518,Z3710,Z3710⟩⟩,⟨⟨Z883,(R Z4820 u93 93),Z883,Z883⟩,⟨(R u104 Z1965 104),(R Z5363 u90 90),(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R u121 Z2955 121),Z5841,(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨Z3935,(R Z6752 u75 75),Z3935,Z3935⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4263 u90 90),(R Z7138 u99 99),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1196,(R (R (R Z5107 u20 20) u84 84) u93 93),Z1196,Z1196⟩,⟨Z2258,Z5489,Z2258,Z2258⟩,⟨Z3320,Z6138,Z3320,Z3320⟩⟩,⟨⟨(R u71 Z363 71),Z4441,(R (R Z7603 u52 52) u116 116),(R u71 Z363 71)⟩,⟨Z1553,(R Z5201 u90 90),Z1553,Z1553⟩,⟨Z2401,(R Z5594 u117 117),Z2401,Z2401⟩,⟨Z3546,(R Z6348 u80 80),Z3546,Z3546⟩⟩,⟨⟨(R u78 Z695 78),(R Z4732 u127 127),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1760,(R Z5294 u117 117),Z1760,Z1760⟩,⟨Z2729,(R Z5716 u127 127),Z2729,Z2729⟩,⟨Z3762,(R Z6560 u28 28),Z3762,Z3762⟩⟩,⟨⟨Z943,Z4847,Z943,Z943⟩,⟨(R u104 Z2061 104),(R Z5392 u90 90),(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z5906,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,⟨Z4002,Z6807,Z4002,Z4002⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4130 u20 20) u84 84),(R Z6863 u99 99),(R u1 Z12 1)⟩,⟨Z1080,(R (R Z4900 u117 117) u127 127),Z1080,Z1080⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z5424 u93 93),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨Z3107,(R Z5992 u28 28),Z3107,Z3107⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4311 u90 90) u127 127),(R (R Z7254 u28 28) u75 75),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u121 Z1276 121),(R (R Z5131 u20 20) u84 84),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2285,(R Z5521 u93 93),Z2285,Z2285⟩,⟨Z3373,(R Z6212 u75 75),Z3373,Z3373⟩⟩,⟨⟨(R u78 Z473 78),Z4516,(R Z7735 u28 28),(R u78 Z473 78)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5228 u93 93),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u104 Z2482 104),(R Z5631 u127 127),(R u104 Z2482 104),(R u104 Z2482 104)⟩,⟨Z3609,Z6418,Z3609,Z3609⟩⟩,⟨⟨(R u71 Z751 71),Z4779,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R Z1868 u99 99) u116 116),(R (R Z5327 u90 90) u93 93),(R (R Z1868 u99 99) u116 116),(R (R Z1868 u99 99) u116 116)⟩,⟨(R Z2848 u56 56),Z5763,(R Z2848 u56 56),(R Z2848 u56 56)⟩,⟨Z3835,(R (R (R Z6648 u52 52) u99 99) u116 116),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R Z4174 u20 20) u84 84) u117 117),(R Z6935 u80 80),(R u65 Z30 65)⟩,⟨(R Z1125 u118 118),(R (R (R Z5073 u20 20) u84 84) u90 90),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z2161,Z5444,Z2161,Z2161⟩,⟨(R u62 Z3191 62),(R Z6034 u75 75),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u7 Z304 7),Z4362,(R (R (R Z7432 u52 52) u80 80) u116 116),(R u7 Z304 7)⟩,⟨Z1378,(R (R (R Z5153 u20 20) u84 84) u117 117),Z1378,Z1378⟩,⟨Z2319,(R Z5544 u93 93),Z2319,Z2319⟩,⟨Z3427,Z6258,Z3427,Z3427⟩⟩,⟨⟨Z553,Z4582,(R (R Z7806 u52 52) u116 116),Z553⟩,⟨(R u1 Z1672 1),Z5248,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2548 121),(R Z5659 u117 117),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3661,(R Z6468 u99 99),Z3661,Z3661⟩⟩,⟨⟨(R u65 Z843 65),Z4801,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1924,(R Z5347 u90 90),Z1924,Z1924⟩,⟨(R u57 Z2943 57),(R Z5819 u117 117),(R u57 Z2943 57),(R u57 Z2943 57)⟩,⟨Z3877,Z6723,Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4224,(R (R Z7043 u28 28) u75 75),(R u65 Z63 65)⟩,⟨(R u71 Z1161 71),(R (R Z5091 u20 20) u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u107 (R Z2236 u99 99) 107),Z5467,(R u107 (R Z2236 u99 99) 107),(R u107 (R Z2236 u99 99) 107)⟩,⟨(R Z3233 u64 64),Z6086,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4404 u93 93),(R Z7505 u99 99),(R u71 Z329 71)⟩,⟨(R (R Z1446 u84 84) u90 90),(R (R (R Z5182 u20 20) u84 84) u127 127),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨(R u62 Z2362 62),(R (R Z5576 u93 93) u127 127),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3501,(R (R Z6310 u28 28) u80 80),Z3501,Z3501⟩⟩,⟨⟨Z615,Z4674,Z615,Z615⟩,⟨Z1743,Z5271,Z1743,Z1743⟩,⟨(R Z2634 u52 52),(R Z5697 u127 127),(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3733,Z6532,Z3733,Z3733⟩⟩,⟨⟨Z909,Z4828,Z909,Z909⟩,⟨(R u7 Z1992 7),(R Z5368 u90 90),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2959 121),(R Z5848 u117 117),(R u121 Z2959 121),(R u121 Z2959 121)⟩,⟨(R (R Z3979 u20 20) u84 84),(R Z6758 u75 75),(R (R Z3979 u20 20) u84 84),(R (R Z3979 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨Z141,(R Z4272 u90 90),(R (R Z7161 u52 52) u116 116),Z141⟩,⟨(R (R Z1207 u20 20) u56 56),(R (R (R (R Z5111 u20 20) u84 84) u93 93) u117 117),(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨Z2262,(R Z5495 u117 117),Z2262,Z2262⟩,⟨Z3324,(R (R Z6164 u52 52) u116 116),Z3324,Z3324⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R Z4455 u117 117),(R (R Z7628 u52 52) u116 116),(R u104 (R u71 Z370 71) 104)⟩,⟨Z1560,(R Z5206 u90 90),Z1560,Z1560⟩,⟨(R Z2423 u43 43),Z5600,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3563,Z6360,Z3563,Z3563⟩⟩,⟨⟨(R (R u78 Z701 78) u80 80),(R (R (R Z4754 u20 20) u84 84) u93 93),(R (R u78 Z701 78) u80 80),(R (R u78 Z701 78) u80 80)⟩,⟨Z1764,(R Z5299 u117 117),Z1764,Z1764⟩,⟨Z2740,Z5730,Z2740,Z2740⟩,⟨Z3780,(R Z6576 u99 99),Z3780,Z3780⟩⟩,⟨⟨(R Z966 u84 84),(R Z4855 u117 117),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u120 (R u104 Z2068 104) 120),(R Z5397 u90 90),(R u120 (R u104 Z2068 104) 120),(R u120 (R u104 Z2068 104) 120)⟩,⟨(R u57 Z3020 57),Z5956,(R u57 Z3020 57),(R u57 Z3020 57)⟩,⟨Z4022,(R (R Z6816 u52 52) u116 116),Z4022,Z4022⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4137 u20 20) u84 84),(R (R Z6879 u52 52) u116 116),(R u1 Z18 1)⟩,⟨Z1089,(R (R (R Z5059 u20 20) u84 84) u93 93),Z1089,Z1089⟩,⟨(R u121 Z2128 121),(R Z5429 u93 93),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3120,Z6000,Z3120,Z3120⟩⟩,⟨⟨Z247,Z4318,(R (R (R Z7270 u52 52) u75 75) u116 116),Z247⟩,⟨(R Z1312 u28 28),(R (R (R Z5137 u20 20) u84 84) u127 127),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2294,(R (R Z5528 u93 93) u117 117),Z2294,Z2294⟩,⟨Z3382,(R (R (R Z6226 u52 52) u75 75) u116 116),Z3382,Z3382⟩⟩,⟨⟨(R u78 Z484 78),Z4534,(R Z7744 u28 28),(R u78 Z484 78)⟩,⟨Z1637,(R Z5233 u93 93),Z1637,Z1637⟩,⟨(R u104 Z2497 104),Z5636,(R u104 Z2497 104),(R u104 Z2497 104)⟩,⟨Z3615,Z6428,Z3615,Z3615⟩⟩,⟨⟨Z776,(R Z4787 u90 90),Z776,Z776⟩,⟨Z1885,(R (R Z5332 u90 90) u93 93),Z1885,Z1885⟩,⟨(R (R Z2877 u117 117) u127 127),Z5768,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,⟨Z3859,(R (R Z6666 u52 52) u116 116),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4183 u20 20) u84 84),(R (R Z6969 u52 52) u116 116),(R u65 Z34 65)⟩,⟨Z1129,(R (R (R Z5077 u20 20) u84 84) u90 90),Z1129,Z1129⟩,⟨Z2171,(R Z5450 u117 117),Z2171,Z2171⟩,⟨(R u126 Z3199 126),(R Z6044 u80 80),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4369 u93 93),(R (R (R Z7446 u28 28) u80 80) u99 99),(R u7 Z314 7)⟩,⟨(R Z1391 u75 75),(R (R Z5166 u20 20) u84 84),(R Z1391 u75 75),(R Z1391 u75 75)⟩,⟨Z2334,(R (R Z5550 u93 93) u127 127),Z2334,Z2334⟩,⟨Z3441,Z6272,Z3441,Z3441⟩⟩,⟨⟨Z564,Z4623,(R (R Z7817 u52 52) u116 116),Z564⟩,⟨(R u65 Z1703 65),Z5256,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2581 u52 52),Z5666,(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3671,(R (R Z6488 u52 52) u116 116),Z3671,Z3671⟩⟩,⟨⟨(R u65 Z851 65),Z4806,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1949,(R Z5352 u90 90),Z1949,Z1949⟩,⟨(R u57 Z2947 57),(R Z5827 u127 127),(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨Z3881,(R (R Z6729 u52 52) u116 116),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4239 u117 117),(R Z7078 u80 80),(R u65 Z67 65)⟩,⟨(R u71 Z1169 71),(R (R Z5096 u20 20) u84 84),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u107 (R (R Z2240 u75 75) u99 99) 107),(R Z5472 u127 127),(R u107 (R (R Z2240 u75 75) u99 99) 107),(R u107 (R (R Z2240 u75 75) u99 99) 107)⟩,⟨(R u126 Z3302 126),(R Z6110 u80 80),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4415 u93 93),(R Z7522 u28 28),(R u71 Z333 71)⟩,⟨Z1464,(R (R (R (R Z5189 u20 20) u84 84) u117 117) u127 127),Z1464,Z1464⟩,⟨(R u126 Z2382 126),(R (R Z5582 u93 93) u117 117),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3517,(R Z6320 u80 80),Z3517,Z3517⟩⟩,⟨⟨(R u78 Z626 78),Z4702,(R u78 Z626 78),(R u78 Z626 78)⟩,⟨Z1750,Z5285,Z1750,Z1750⟩,⟨(R (R Z2662 u99 99) u116 116),(R (R Z5704 u117 117) u127 127),(R (R Z2662 u99 99) u116 116),(R (R Z2662 u99 99) u116 116)⟩,⟨Z3739,(R Z6540 u28 28),Z3739,Z3739⟩⟩,⟨⟨(R Z915 u90 90),(R Z4834 u117 117),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u7 Z1997 7),(R Z5374 u90 90),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2963 121),(R Z5858 u117 117),(R u121 Z2963 121),(R u121 Z2963 121)⟩,⟨(R Z3986 u90 90),(R (R Z6777 u52 52) u116 116),(R Z3986 u90 90),(R Z3986 u90 90)⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z4281 u90 90),(R (R (R Z7192 u28 28) u75 75) u80 80),(R Z165 u20 20)⟩,⟨Z1222,(R (R Z5116 u20 20) u84 84),Z1222,Z1222⟩,⟨(R u107 Z2272 107),(R (R Z5505 u117 117) u127 127),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3328,(R (R Z6176 u75 75) u80 80),Z3328,Z3328⟩⟩,⟨⟨(R u1 Z396 1),(R Z4466 u127 127),(R (R (R Z7650 u28 28) u52 52) u116 116),(R u1 Z396 1)⟩,⟨Z1577,Z5210,Z1577,Z1577⟩,⟨(R u107 Z2438 107),(R Z5604 u117 117),(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3569,(R Z6374 u99 99),Z3569,Z3569⟩⟩,⟨⟨Z705,(R (R Z4758 u20 20) u84 84),Z705,Z705⟩,⟨Z1788,Z5305,Z1788,Z1788⟩,⟨Z2745,(R Z5734 u117 117),Z2745,Z2745⟩,⟨Z3801,(R (R Z6594 u52 52) u116 116),Z3801,Z3801⟩⟩,⟨⟨Z1032,Z4862,Z1032,Z1032⟩,⟨(R u104 Z2074 104),(R Z5406 u90 90),(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R u57 Z3033 57),(R Z5964 u75 75),(R u57 Z3033 57),(R u57 Z3033 57)⟩,⟨Z4030,Z6831,Z4030,Z4030⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4150 u20 20) u84 84),(R (R Z6907 u28 28) u75 75),(R u65 Z22 65)⟩,⟨Z1105,(R (R Z5063 u20 20) u84 84),Z1105,Z1105⟩,⟨Z2143,Z5433,Z2143,Z2143⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6008,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u78 Z287 78),Z4330,(R Z7313 u99 99),(R u78 Z287 78)⟩,⟨Z1358,(R (R Z5142 u20 20) u84 84),Z1358,Z1358⟩,⟨Z2300,(R Z5534 u93 93),Z2300,Z2300⟩,⟨Z3388,(R Z6236 u80 80),Z3388,Z3388⟩⟩,⟨⟨(R Z515 u43 43),Z4546,(R (R (R (R Z7752 u28 28) u52 52) u99 99) u116 116),(R Z515 u43 43)⟩,⟨Z1654,Z5237,Z1654,Z1654⟩,⟨(R u57 Z2512 57),Z5645,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3633,(R (R Z6444 u52 52) u116 116),Z3633,Z3633⟩⟩,⟨⟨(R Z782 u14 14),(R Z4792 u90 90),(R Z782 u14 14),(R Z782 u14 14)⟩,⟨Z1899,(R (R Z5338 u90 90) u93 93),Z1899,Z1899⟩,⟨(R u120 (R u104 Z2924 104) 120),(R Z5775 u117 117),(R u120 (R u104 Z2924 104) 120),(R u120 (R u104 Z2924 104) 120)⟩,⟨Z3863,(R (R Z6694 u52 52) u116 116),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4195,(R Z6992 u28 28),(R u1 Z39 1)⟩,⟨(R u7 Z1139 7),(R (R (R Z5082 u20 20) u84 84) u90 90),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2180,Z5456,Z2180,Z2180⟩,⟨(R u126 Z3205 126),Z6058,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4375 u93 93),(R (R Z7461 u80 80) u99 99),(R u71 Z320 71)⟩,⟨Z1427,(R (R Z5172 u20 20) u84 84),Z1427,Z1427⟩,⟨Z2344,(R Z5564 u93 93),Z2344,Z2344⟩,⟨Z3469,Z6292,Z3469,Z3469⟩⟩,⟨⟨Z588,Z4643,(R (R (R Z7830 u52 52) u99 99) u116 116),Z588⟩,⟨Z1715,Z5261,Z1715,Z1715⟩,⟨(R Z2586 u52 52),Z5681,(R Z2586 u52 52),(R Z2586 u52 52)⟩,⟨Z3703,Z6500,Z3703,Z3703⟩⟩,⟨⟨Z864,(R Z4813 u93 93),Z864,Z864⟩,⟨(R u104 Z1954 104),(R Z5357 u90 90),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u121 Z2951 121),(R (R Z5834 u117 117) u127 127),(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨Z3886,(R (R Z6746 u52 52) u116 116),Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4252 u127 127),(R (R Z7116 u52 52) u116 116),(R u65 Z71 65)⟩,⟨(R u71 Z1175 71),(R (R (R Z5102 u20 20) u84 84) u93 93),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2254,(R Z5484 u117 117),Z2254,Z2254⟩,⟨(R u126 Z3306 126),(R Z6130 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u7 Z339 7),Z4422,(R (R Z7576 u52 52) u116 116),(R u7 Z339 7)⟩,⟨(R Z1472 u30 30),(R Z5196 u90 90),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u126 (R u78 Z2390 78) 126),Z5588,(R u126 (R u78 Z2390 78) 126),(R u126 (R u78 Z2390 78) 126)⟩,⟨Z3525,(R Z6336 u80 80),Z3525,Z3525⟩⟩,⟨⟨(R u78 Z683 78),(R Z4716 u117 117),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1756,Z5290,Z1756,Z1756⟩,⟨Z2722,Z5711,Z2722,Z2722⟩,⟨Z3757,(R Z6554 u28 28),Z3757,Z3757⟩⟩,⟨⟨(R Z938 u20 20),Z4841,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u71 Z2018 71),(R Z5380 u90 90),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R (R Z5871 u117 117) u127 127),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,⟨(R Z3994 u93 93),(R Z6789 u80 80),(R Z3994 u93 93),(R Z3994 u93 93)⟩⟩⟩,⟨⟨⟨Z189,(R Z4290 u90 90),(R (R (R Z7225 u52 52) u75 75) u116 116),Z189⟩,⟨(R Z1229 u84 84),(R (R Z5121 u20 20) u84 84),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u107 Z2276 107),(R Z5511 u93 93),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3339,(R Z6188 u75 75),Z3339,Z3339⟩⟩,⟨⟨(R u65 Z431 65),Z4486,(R (R Z7683 u52 52) u116 116),(R u65 Z431 65)⟩,⟨(R Z1600 u93 93),Z5216,(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨Z2455,Z5611,Z2455,Z2455⟩,⟨Z3575,(R (R Z6394 u52 52) u116 116),Z3575,Z3575⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4763 u20 20) u84 84),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1820,(R Z5312 u127 127),Z1820,Z1820⟩,⟨(R u62 Z2789 62),Z5741,(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3808,Z6614,Z3808,Z3808⟩⟩,⟨⟨Z1049,Z4883,Z1049,Z1049⟩,⟨Z2083,(R (R Z5413 u90 90) u117 117),Z2083,Z2083⟩,⟨(R u121 (R u107 Z3058 107) 121),Z5974,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩,⟨(R Z4047 u127 127),(R (R Z6841 u28 28) u99 99),(R Z4047 u127 127),(R Z4047 u127 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z4126 u20 20) u84 84) u90 90),Z6857,(R u1 Z6 1)⟩,⟨Z1076,Z4892,Z1076,Z1076⟩,⟨(R u121 Z2115 121),(R Z5420 u93 93),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),Z5984,(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4307 u90 90),(R (R Z7249 u28 28) u75 75),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u57 Z1250 57),(R (R Z5127 u20 20) u84 84),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2281,(R (R Z5517 u93 93) u117 117),Z2281,Z2281⟩,⟨Z3355,(R Z6200 u75 75),Z3355,Z3355⟩⟩,⟨⟨(R Z462 u14 14),Z4506,(R Z7712 u99 99),(R Z462 u14 14)⟩,⟨(R (R Z1605 u93 93) u127 127),(R Z5224 u93 93),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R Z2477 u64 64),Z5626,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3594,(R Z6412 u28 28),Z3594,Z3594⟩⟩,⟨⟨(R u7 Z723 7),Z4771,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u104 Z1857 104),(R Z5321 u90 90),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨Z2839,(R Z5752 u127 127),Z2839,Z2839⟩,⟨Z3825,(R Z6644 u99 99),Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4167 u20 20) u84 84),Z6926,(R u65 Z27 65)⟩,⟨Z1116,(R (R (R Z5069 u20 20) u84 84) u117 117),Z1116,Z1116⟩,⟨Z2157,Z5441,Z2157,Z2157⟩,⟨(R u62 Z3182 62),(R (R Z6024 u52 52) u116 116),(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R u78 Z293 78),Z4347,(R (R Z7413 u28 28) u80 80),(R u78 Z293 78)⟩,⟨Z1369,(R (R Z5150 u20 20) u84 84),Z1369,Z1369⟩,⟨Z2313,(R Z5540 u93 93),Z2313,Z2313⟩,⟨Z3422,Z6252,Z3422,Z3422⟩⟩,⟨⟨Z548,Z4562,(R (R (R Z7780 u52 52) u99 99) u116 116),Z548⟩,⟨(R u1 Z1663 1),(R Z5243 u117 117),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2541 121),Z5653,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3649,(R Z6456 u28 28),Z3649,Z3649⟩⟩,⟨⟨(R u1 Z825 1),(R (R Z4798 u90 90) u127 127),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R Z1921 u117 117),(R Z5344 u90 90),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u57 Z2940 57),(R (R Z5785 u117 117) u127 127),(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨Z3874,Z6718,Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4215,(R (R Z7014 u52 52) u116 116),(R u1 Z44 1)⟩,⟨(R u7 Z1148 7),(R (R (R Z5088 u20 20) u84 84) u93 93),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2188,(R Z5463 u127 127),Z2188,Z2188⟩,⟨Z3230,(R Z6074 u99 99),Z3230,Z3230⟩⟩,⟨⟨(R u71 Z326 71),(R Z4391 u93 93),(R (R (R Z7484 u52 52) u80 80) u116 116),(R u71 Z326 71)⟩,⟨(R Z1443 u90 90),(R (R Z5178 u20 20) u84 84),(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨(R u62 Z2354 62),(R Z5570 u93 93),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3493,(R Z6302 u80 80),Z3493,Z3493⟩⟩,⟨⟨(R Z596 u75 75),Z4667,(R (R Z7852 u52 52) u116 116),(R Z596 u75 75)⟩,⟨Z1735,(R Z5267 u127 127),Z1735,Z1735⟩,⟨(R (R Z2612 u116 116) u118 118),(R Z5692 u127 127),(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩,⟨Z3712,Z6524,Z3712,Z3712⟩⟩,⟨⟨Z884,(R (R Z4825 u93 93) u127 127),Z884,Z884⟩,⟨(R Z1975 u118 118),(R Z5365 u90 90),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u121 Z2956 121),(R Z5842 u127 127),(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨Z3947,(R (R Z6754 u28 28) u75 75),Z3947,Z3947⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4266 u90 90),(R Z7145 u99 99),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1203 u20 20),(R (R (R Z5108 u20 20) u84 84) u93 93),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2259,(R Z5490 u117 117),Z2259,Z2259⟩,⟨Z3321,Z6148,Z3321,Z3321⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),Z4443,(R (R Z7610 u52 52) u116 116),(R u104 (R u71 Z364 71) 104)⟩,⟨Z1554,(R Z5202 u90 90),Z1554,Z1554⟩,⟨Z2404,Z5596,Z2404,Z2404⟩,⟨Z3547,Z6350,Z3547,Z3547⟩⟩,⟨⟨(R u78 Z696 78),(R (R Z4751 u20 20) u84 84),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1761,Z5296,Z1761,Z1761⟩,⟨Z2731,Z5725,Z2731,Z2731⟩,⟨Z3763,(R (R (R Z6562 u28 28) u52 52) u116 116),Z3763,Z3763⟩⟩,⟨⟨Z958,(R Z4848 u127 127),Z958,Z958⟩,⟨(R u120 (R u104 Z2062 104) 120),(R (R Z5393 u90 90) u117 117),(R u120 (R u104 Z2062 104) 120),(R u120 (R u104 Z2062 104) 120)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z5910,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,⟨Z4010,Z6810,Z4010,Z4010⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z4134 u20 20) u84 84) u93 93),(R Z6865 u99 99),(R u1 Z15 1)⟩,⟨Z1082,(R Z4903 u127 127),Z1082,Z1082⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z5425 u93 93),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3116,Z5994,Z3116,Z3116⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4312 u90 90) u127 127),(R (R (R (R Z7255 u28 28) u52 52) u75 75) u116 116),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u121 Z1277 121),(R (R Z5132 u20 20) u84 84),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2286,(R Z5522 u93 93),Z2286,Z2286⟩,⟨Z3375,(R Z6218 u75 75),Z3375,Z3375⟩⟩,⟨⟨(R u78 Z477 78),Z4523,(R Z7737 u28 28),(R u78 Z477 78)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5229 u93 93),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u104 Z2485 104),Z5632,(R u104 Z2485 104),(R u104 Z2485 104)⟩,⟨Z3610,(R Z6422 u99 99),Z3610,Z3610⟩⟩,⟨⟨(R (R Z754 u75 75) u80 80),(R Z4783 u127 127),(R (R Z754 u75 75) u80 80),(R (R Z754 u75 75) u80 80)⟩,⟨Z1871,(R (R Z5328 u90 90) u93 93),Z1871,Z1871⟩,⟨(R Z2849 u56 56),(R Z5764 u117 117),(R Z2849 u56 56),(R Z2849 u56 56)⟩,⟨Z3837,(R Z6652 u99 99),Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z4175 u20 20) u84 84) u117 117),(R (R (R Z6944 u52 52) u80 80) u116 116),(R u65 Z31 65)⟩,⟨(R Z1126 u118 118),(R (R (R (R Z5074 u20 20) u84 84) u90 90) u93 93),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z2162,Z5446,Z2162,Z2162⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),(R Z6036 u75 75),(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨(R u7 Z305 7),Z4364,(R (R (R Z7442 u52 52) u80 80) u116 116),(R u7 Z305 7)⟩,⟨(R Z1388 u75 75),(R (R Z5155 u20 20) u84 84),(R Z1388 u75 75),(R Z1388 u75 75)⟩,⟨Z2320,(R Z5545 u93 93),Z2320,Z2320⟩,⟨Z3428,Z6260,Z3428,Z3428⟩⟩,⟨⟨Z555,Z4584,Z7812,Z555⟩,⟨(R u65 Z1692 65),Z5250,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2556 u117 117),Z5661,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3663,Z6472,Z3663,Z3663⟩⟩,⟨⟨(R u65 Z845 65),Z4802,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1929,(R (R Z5348 u90 90) u117 117),Z1929,Z1929⟩,⟨(R u57 Z2944 57),Z5821,(R u57 Z2944 57),(R u57 Z2944 57)⟩,⟨Z3878,(R Z6724 u99 99),Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4228,(R Z7049 u75 75),(R u65 Z64 65)⟩,⟨(R u71 Z1163 71),(R (R Z5092 u20 20) u84 84),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u107 (R (R Z2237 u75 75) u99 99) 107),Z5468,(R u107 (R (R Z2237 u75 75) u99 99) 107),(R u107 (R (R Z2237 u75 75) u99 99) 107)⟩,⟨(R Z3234 u64 64),(R (R Z6094 u52 52) u116 116),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4407 u93 93) u117 117),(R (R Z7510 u52 52) u116 116),(R u71 Z330 71)⟩,⟨Z1458,(R (R Z5185 u20 20) u84 84),Z1458,Z1458⟩,⟨(R u62 Z2365 62),(R (R Z5577 u93 93) u117 117),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3503,(R (R Z6312 u28 28) u80 80),Z3503,Z3503⟩⟩,⟨⟨Z618,Z4686,Z618,Z618⟩,⟨Z1744,(R Z5273 u117 117),Z1744,Z1744⟩,⟨(R Z2635 u52 52),Z5700,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3735,(R Z6534 u28 28),Z3735,Z3735⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z4830,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u7 Z1993 7),(R (R Z5369 u90 90) u117 117),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2960 121),(R (R Z5849 u117 117) u127 127),(R u121 Z2960 121),(R u121 Z2960 121)⟩,⟨(R (R Z3980 u20 20) u84 84),(R Z6760 u75 75),(R (R Z3980 u20 20) u84 84),(R (R Z3980 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4273 u90 90),(R (R Z7168 u52 52) u116 116),(R Z162 u20 20)⟩,⟨Z1210,(R (R (R Z5113 u20 20) u84 84) u93 93),Z1210,Z1210⟩,⟨(R u107 Z2269 107),(R Z5498 u127 127),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3325,(R Z6170 u75 75),Z3325,Z3325⟩⟩,⟨⟨Z387,(R Z4456 u117 117),(R (R Z7630 u52 52) u116 116),Z387⟩,⟨Z1566,(R (R Z5207 u90 90) u127 127),Z1566,Z1566⟩,⟨(R u107 Z2428 107),Z5601,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3564,(R Z6362 u28 28),Z3564,Z3564⟩⟩,⟨⟨(R (R u78 Z702 78) u80 80),(R (R Z4755 u20 20) u84 84),(R (R u78 Z702 78) u80 80),(R (R u78 Z702 78) u80 80)⟩,⟨Z1768,Z5301,Z1768,Z1768⟩,⟨Z2741,(R Z5731 u127 127),Z2741,Z2741⟩,⟨Z3782,Z6577,Z3782,Z3782⟩⟩,⟨⟨(R Z967 u84 84),Z4857,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u120 (R u104 Z2070 104) 120),(R Z5398 u90 90),(R u120 (R u104 Z2070 104) 120),(R u120 (R u104 Z2070 104) 120)⟩,⟨(R u57 Z3022 57),Z5958,(R u57 Z3022 57),(R u57 Z3022 57)⟩,⟨Z4023,(R Z6822 u99 99),Z4023,Z4023⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4139 u20 20) u84 84),(R (R Z6881 u52 52) u116 116),(R u65 Z19 65)⟩,⟨(R Z1098 u30 30),(R (R Z5060 u20 20) u84 84),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2136,(R (R Z5430 u93 93) u127 127),Z2136,Z2136⟩,⟨(R Z3123 u116 116),(R Z6002 u99 99),(R Z3123 u116 116),(R Z3123 u116 116)⟩⟩,⟨⟨(R Z268 u14 14),Z4319,(R (R (R (R Z7276 u52 52) u75 75) u99 99) u116 116),(R Z268 u14 14)⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R Z5138 u20 20) u84 84),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2295,(R Z5530 u93 93),Z2295,Z2295⟩,⟨Z3384,(R (R (R Z6228 u52 52) u75 75) u116 116),Z3384,Z3384⟩⟩,⟨⟨(R Z490 u90 90),Z4536,(R Z7745 u28 28),(R Z490 u90 90)⟩,⟨Z1639,(R (R Z5234 u93 93) u127 127),Z1639,Z1639⟩,⟨(R Z2503 u80 80),(R Z5637 u127 127),(R Z2503 u80 80),(R Z2503 u80 80)⟩,⟨Z3616,Z6434,Z3616,Z3616⟩⟩,⟨⟨Z777,(R Z4788 u90 90),Z777,Z777⟩,⟨Z1893,(R (R Z5333 u90 90) u93 93),Z1893,Z1893⟩,⟨(R u120 (R u104 Z2912 104) 120),(R Z5770 u117 117),(R u120 (R u104 Z2912 104) 120),(R u120 (R u104 Z2912 104) 120)⟩,⟨Z3860,(R (R Z6668 u52 52) u116 116),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4184 u20 20) u84 84),Z6973,(R u1 Z36 1)⟩,⟨(R u7 Z1132 7),(R (R (R Z5078 u20 20) u84 84) u90 90),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2173,Z5452,Z2173,Z2173⟩,⟨(R u126 Z3200 126),Z6046,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4370 u93 93),(R (R Z7449 u28 28) u80 80),(R u7 Z317 7)⟩,⟨(R Z1392 u75 75),(R (R (R Z5168 u20 20) u84 84) u117 117),(R Z1392 u75 75),(R Z1392 u75 75)⟩,⟨Z2336,(R Z5559 u93 93),Z2336,Z2336⟩,⟨Z3443,Z6278,Z3443,Z3443⟩⟩,⟨⟨(R Z572 u28 28),Z4624,(R (R (R Z7821 u52 52) u99 99) u116 116),(R Z572 u28 28)⟩,⟨(R u65 Z1704 65),(R Z5257 u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2582 u52 52),(R Z5668 u117 117),(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3672,Z6492,Z3672,Z3672⟩⟩,⟨⟨(R u65 Z853 65),Z4807,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1950 u40 40),(R Z5353 u90 90),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u57 Z2948 57),(R Z5828 u117 117),(R u57 Z2948 57),(R u57 Z2948 57)⟩,⟨Z3882,(R Z6738 u28 28),Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4240 u117 117),(R (R (R Z7080 u52 52) u80 80) u116 116),(R u65 Z68 65)⟩,⟨(R u71 Z1171 71),(R (R (R Z5098 u20 20) u84 84) u117 117),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u107 (R (R Z2241 u75 75) u99 99) 107),Z5481,(R u107 (R (R Z2241 u75 75) u99 99) 107),(R u107 (R (R Z2241 u75 75) u99 99) 107)⟩,⟨(R u126 Z3303 126),(R Z6112 u80 80),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4416 u93 93),(R (R (R Z7529 u28 28) u52 52) u116 116),(R u7 Z335 7)⟩,⟨(R Z1469 u30 30),(R (R (R Z5192 u20 20) u84 84) u127 127),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u126 (R u78 Z2384 78) 126),(R (R (R Z5583 u93 93) u117 117) u127 127),(R u126 (R u78 Z2384 78) 126),(R u126 (R u78 Z2384 78) 126)⟩,⟨Z3519,(R (R Z6324 u80 80) u99 99),Z3519,Z3519⟩⟩,⟨⟨(R u78 Z629 78),(R Z4706 u127 127),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1752,Z5286,Z1752,Z1752⟩,⟨(R (R Z2663 u99 99) u116 116),(R Z5707 u127 127),(R (R Z2663 u99 99) u116 116),(R (R Z2663 u99 99) u116 116)⟩,⟨Z3741,(R (R Z6544 u28 28) u99 99),Z3741,Z3741⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z4837 u127 127),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u104 (R u71 Z2007 71) 104),(R Z5375 u90 90),(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨(R u121 Z2964 121),(R (R Z5859 u117 117) u127 127),(R u121 Z2964 121),(R u121 Z2964 121)⟩,⟨(R Z3988 u90 90),(R (R Z6783 u28 28) u80 80),(R Z3988 u90 90),(R Z3988 u90 90)⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z4283 u90 90),(R (R Z7198 u75 75) u80 80),(R Z166 u20 20)⟩,⟨(R u120 Z1223 120),(R (R Z5117 u20 20) u84 84),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u107 Z2273 107),(R Z5508 u127 127),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3331,(R Z6180 u75 75),Z3331,Z3331⟩⟩,⟨⟨(R u1 Z398 1),(R Z4467 u127 127),(R (R Z7658 u52 52) u116 116),(R u1 Z398 1)⟩,⟨Z1578,Z5211,Z1578,Z1578⟩,⟨(R u107 Z2440 107),Z5606,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3570,(R Z6376 u99 99),Z3570,Z3570⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4760 u20 20) u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1790 u43 43),(R Z5306 u127 127),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R u62 Z2777 62),Z5736,(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3803,(R (R Z6596 u52 52) u116 116),Z3803,Z3803⟩⟩,⟨⟨Z1036,(R Z4864 u117 117),Z1036,Z1036⟩,⟨(R u120 (R u104 Z2075 104) 120),(R (R Z5407 u90 90) u127 127),(R u120 (R u104 Z2075 104) 120),(R u120 (R u104 Z2075 104) 120)⟩,⟨(R u121 Z3046 121),Z5968,(R u121 Z3046 121),(R u121 Z3046 121)⟩,⟨(R Z4034 u117 117),Z6833,(R Z4034 u117 117),(R Z4034 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4162 u20 20) u84 84),(R (R Z6910 u75 75) u99 99),(R u65 Z23 65)⟩,⟨Z1108,(R (R Z5065 u20 20) u84 84),Z1108,Z1108⟩,⟨Z2145,Z5435,Z2145,Z2145⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6014,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u78 Z288 78),Z4332,(R Z7356 u28 28),(R u78 Z288 78)⟩,⟨Z1360,(R (R (R Z5144 u20 20) u84 84) u117 117),Z1360,Z1360⟩,⟨Z2302,(R Z5535 u93 93),Z2302,Z2302⟩,⟨Z3390,Z6240,Z3390,Z3390⟩⟩,⟨⟨(R Z518 u43 43),Z4548,(R Z7755 u28 28),(R Z518 u43 43)⟩,⟨(R Z1655 u80 80),Z5239,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u57 Z2518 57),(R Z5646 u127 127),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3642,Z6448,Z3642,Z3642⟩⟩,⟨⟨Z811,(R Z4793 u90 90),Z811,Z811⟩,⟨Z1902,(R (R (R Z5339 u90 90) u93 93) u127 127),Z1902,Z1902⟩,⟨(R u120 (R (R Z2926 u116 116) u118 118) 120),Z5777,(R u120 (R (R Z2926 u116 116) u118 118) 120),(R u120 (R (R Z2926 u116 116) u118 118) 120)⟩,⟨Z3864,Z6708,Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4196,(R Z6995 u28 28),(R u1 Z40 1)⟩,⟨(R u7 Z1141 7),(R (R (R Z5083 u20 20) u84 84) u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2183,Z5457,Z2183,Z2183⟩,⟨(R u126 Z3206 126),Z6060,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4379 u93 93),(R Z7465 u80 80),(R u71 Z321 71)⟩,⟨Z1430,(R (R Z5173 u20 20) u84 84),Z1430,Z1430⟩,⟨Z2345,(R (R Z5565 u93 93) u127 127),Z2345,Z2345⟩,⟨Z3470,(R Z6294 u80 80),Z3470,Z3470⟩⟩,⟨⟨Z592,Z4644,(R (R (R Z7832 u52 52) u99 99) u116 116),Z592⟩,⟨Z1723,Z5262,Z1723,Z1723⟩,⟨Z2596,(R Z5686 u127 127),Z2596,Z2596⟩,⟨Z3706,(R Z6506 u99 99),Z3706,Z3706⟩⟩,⟨⟨Z871,(R Z4814 u93 93),Z871,Z871⟩,⟨Z1957,(R (R Z5359 u90 90) u117 117),Z1957,Z1957⟩,⟨(R u121 Z2952 121),(R Z5837 u127 127),(R u121 Z2952 121),(R u121 Z2952 121)⟩,⟨Z3895,(R Z6748 u75 75),Z3895,Z3895⟩⟩⟩,⟨⟨⟨Z88,(R Z4254 u90 90),(R (R Z7126 u52 52) u116 116),Z88⟩,⟨Z1177,(R (R (R Z5103 u20 20) u84 84) u93 93),Z1177,Z1177⟩,⟨Z2255,Z5486,Z2255,Z2255⟩,⟨Z3317,(R Z6132 u28 28),Z3317,Z3317⟩⟩,⟨⟨(R u7 Z340 7),Z4430,(R Z7581 u99 99),(R u7 Z340 7)⟩,⟨(R u126 Z1541 126),(R Z5197 u90 90),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u126 Z2391 126),Z5590,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3530,(R Z6340 u80 80),Z3530,Z3530⟩⟩,⟨⟨(R u78 Z684 78),(R (R Z4719 u117 117) u127 127),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1757,(R Z5291 u127 127),Z1757,Z1757⟩,⟨Z2723,Z5712,Z2723,Z2723⟩,⟨Z3758,(R Z6555 u28 28),Z3758,Z3758⟩⟩,⟨⟨(R Z940 u20 20),Z4842,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u71 Z2019 71),(R (R Z5381 u90 90) u127 127),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z5874,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,⟨(R Z3995 u93 93),(R (R (R Z6791 u52 52) u80 80) u116 116),(R Z3995 u93 93),(R Z3995 u93 93)⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z4291 u90 90),(R (R (R Z7236 u52 52) u75 75) u116 116),(R Z190 u84 84)⟩,⟨(R u57 Z1239 57),(R (R Z5122 u20 20) u84 84),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u107 Z2277 107),(R Z5513 u93 93),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3341,(R Z6192 u75 75),Z3341,Z3341⟩⟩,⟨⟨(R Z436 u75 75),Z4490,(R Z7688 u28 28),(R Z436 u75 75)⟩,⟨(R (R Z1601 u93 93) u127 127),(R Z5218 u117 117),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨Z2458,(R Z5613 u117 117),Z2458,Z2458⟩,⟨Z3579,Z6398,Z3579,Z3579⟩⟩,⟨⟨(R u7 Z716 7),(R (R (R Z4764 u20 20) u84 84) u117 117),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1822,(R Z5315 u90 90),Z1822,Z1822⟩,⟨(R u62 Z2790 62),(R Z5742 u127 127),(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3809,(R (R Z6621 u52 52) u116 116),Z3809,Z3809⟩⟩,⟨⟨(R Z1072 u117 117),(R Z4885 u117 117),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u57 Z2089 57),(R (R (R Z5414 u90 90) u117 117) u127 127),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z3059 121),Z5976,(R u121 Z3059 121),(R u121 Z3059 121)⟩,⟨(R (R Z4121 u20 20) u84 84),(R (R (R Z6846 u28 28) u52 52) u116 116),(R (R Z4121 u20 20) u84 84),(R (R Z4121 u20 20) u84 84)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R (R Z4127 u20 20) u84 84) u90 90),Z6860,(R u1 Z7 1)⟩,⟨Z1077,(R Z4893 u127 127),Z1077,Z1077⟩,⟨(R u121 Z2117 121),(R Z5421 u93 93),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R Z3094 u28 28) u64 64),Z5988,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4308 u90 90),(R (R (R Z7250 u28 28) u75 75) u99 99),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u57 Z1253 57),(R (R Z5128 u20 20) u84 84),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2282,(R Z5519 u93 93),Z2282,Z2282⟩,⟨Z3357,(R Z6204 u75 75),Z3357,Z3357⟩⟩,⟨⟨(R u78 Z467 78),(R Z4510 u127 127),(R (R (R Z7716 u52 52) u99 99) u116 116),(R u78 Z467 78)⟩,⟨Z1606,(R Z5225 u93 93),Z1606,Z1606⟩,⟨(R (R Z2479 u40 40) u64 64),(R Z5628 u117 117),(R (R Z2479 u40 40) u64 64),(R (R Z2479 u40 40) u64 64)⟩,⟨Z3595,Z6414,Z3595,Z3595⟩⟩,⟨⟨(R u71 Z745 71),Z4772,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1859,(R Z5325 u90 90),Z1859,Z1859⟩,⟨Z2842,Z5761,Z2842,Z2842⟩,⟨Z3830,(R (R (R Z6645 u52 52) u99 99) u116 116),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4171 u20 20) u84 84),Z6929,(R u65 Z28 65)⟩,⟨Z1119,(R (R Z5071 u20 20) u84 84),Z1119,Z1119⟩,⟨Z2159,(R Z5442 u127 127),Z2159,Z2159⟩,⟨(R u62 Z3188 62),Z6026,(R u62 Z3188 62),(R u62 Z3188 62)⟩⟩,⟨⟨Z296,Z4350,(R Z7419 u80 80),Z296⟩,⟨Z1372,(R (R Z5151 u20 20) u84 84),Z1372,Z1372⟩,⟨Z2316,(R (R Z5541 u93 93) u127 127),Z2316,Z2316⟩,⟨Z3424,(R Z6254 u28 28),Z3424,Z3424⟩⟩,⟨⟨Z550,Z4570,(R (R Z7785 u52 52) u116 116),Z550⟩,⟨(R u1 Z1666 1),Z5245,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2542 121),Z5655,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3651,Z6460,Z3651,Z3651⟩⟩,⟨⟨(R u1 Z827 1),(R Z4799 u93 93),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R Z1922 u117 117),(R Z5345 u90 90),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u57 Z2941 57),(R Z5788 u127 127),(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨Z3875,Z6719,Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4216,(R (R (R Z7020 u52 52) u99 99) u116 116),(R u1 Z45 1)⟩,⟨(R u7 Z1149 7),(R (R Z5089 u20 20) u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u107 Z2216 107),Z5465,(R u107 Z2216 107),(R u107 Z2216 107)⟩,⟨Z3231,(R Z6076 u99 99),Z3231,Z3231⟩⟩,⟨⟨(R u71 Z327 71),(R Z4392 u93 93),(R (R (R Z7486 u52 52) u80 80) u116 116),(R u71 Z327 71)⟩,⟨(R (R Z1444 u84 84) u90 90),(R (R (R Z5179 u20 20) u84 84) u117 117),(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨(R u62 Z2356 62),(R (R Z5571 u93 93) u127 127),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3495,(R Z6304 u80 80),Z3495,Z3495⟩⟩,⟨⟨(R (R Z597 u75 75) u80 80),Z4668,(R (R Z597 u75 75) u80 80),(R (R Z597 u75 75) u80 80)⟩,⟨Z1740,Z5269,Z1740,Z1740⟩,⟨Z2613,(R Z5694 u117 117),Z2613,Z2613⟩,⟨Z3713,(R (R Z6526 u52 52) u116 116),Z3713,Z3713⟩⟩,⟨⟨(R Z887 u20 20),Z4826,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1977,(R Z5366 u90 90),Z1977,Z1977⟩,⟨(R u121 Z2957 121),Z5845,(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨Z3955,(R Z6756 u75 75),Z3955,Z3955⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4269 u90 90),(R (R Z7150 u52 52) u116 116),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z1205 u20 20) u56 56),(R (R (R Z5109 u20 20) u84 84) u93 93),(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨Z2260,Z5492,Z2260,Z2260⟩,⟨Z3322,Z6156,Z3322,Z3322⟩⟩,⟨⟨(R u71 Z366 71),Z4447,(R (R (R Z7616 u52 52) u99 99) u116 116),(R u71 Z366 71)⟩,⟨Z1555,(R Z5203 u90 90),Z1555,Z1555⟩,⟨Z2409,(R Z5597 u127 127),Z2409,Z2409⟩,⟨Z3548,Z6354,Z3548,Z3548⟩⟩,⟨⟨(R (R u78 Z699 78) u80 80),(R (R (R Z4752 u20 20) u84 84) u90 90),(R (R u78 Z699 78) u80 80),(R (R u78 Z699 78) u80 80)⟩,⟨Z1762,(R Z5297 u127 127),Z1762,Z1762⟩,⟨Z2735,Z5726,Z2735,Z2735⟩,⟨Z3776,(R (R (R Z6564 u28 28) u52 52) u116 116),Z3776,Z3776⟩⟩,⟨⟨Z961,Z4849,Z961,Z961⟩,⟨(R u120 (R u104 Z2064 104) 120),(R Z5395 u90 90),(R u120 (R u104 Z2064 104) 120),(R u120 (R u104 Z2064 104) 120)⟩,⟨Z3018,(R Z5915 u28 28),Z3018,Z3018⟩,⟨Z4018,(R Z6811 u99 99),Z4018,Z4018⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z4135 u20 20) u84 84) u93 93),(R (R (R Z6867 u52 52) u99 99) u116 116),(R u1 Z16 1)⟩,⟨Z1083,(R (R (R Z5057 u20 20) u84 84) u90 90),Z1083,Z1083⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z5426 u93 93),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R Z3118 u116 116),Z5996,(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4314 u93 93),(R (R Z7265 u75 75) u99 99),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R (R Z5134 u20 20) u84 84) u117 117),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2287,(R Z5525 u93 93),Z2287,Z2287⟩,⟨Z3376,(R Z6220 u75 75),Z3376,Z3376⟩⟩,⟨⟨(R u78 Z479 78),Z4524,(R (R (R Z7739 u28 28) u52 52) u116 116),(R u78 Z479 78)⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5230 u93 93),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R u104 Z2488 104),Z5633,(R u104 Z2488 104),(R u104 Z2488 104)⟩,⟨Z3613,(R Z6424 u99 99),Z3613,Z3613⟩⟩,⟨⟨Z764,(R Z4784 u90 90),Z764,Z764⟩,⟨Z1876,(R (R Z5329 u90 90) u93 93),Z1876,Z1876⟩,⟨(R u120 Z2857 120),Z5766,(R u120 Z2857 120),(R u120 Z2857 120)⟩,⟨Z3854,Z6660,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z4176 u20 20) u84 84) u117 117),(R (R Z6957 u52 52) u116 116),(R u65 Z32 65)⟩,⟨(R Z1127 u118 118),(R (R (R Z5075 u20 20) u84 84) u90 90),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z2164,Z5447,Z2164,Z2164⟩,⟨(R u126 Z3195 126),Z6040,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4366 u127 127),(R (R Z7444 u28 28) u80 80),(R u7 Z306 7)⟩,⟨Z1389,(R (R (R Z5156 u20 20) u84 84) u127 127),Z1389,Z1389⟩,⟨Z2321,(R (R Z5547 u93 93) u117 117),Z2321,Z2321⟩,⟨Z3430,Z6264,Z3430,Z3430⟩⟩,⟨⟨Z557,(R Z4586 u127 127),(R (R Z7813 u52 52) u116 116),Z557⟩,⟨(R u65 Z1694 65),Z5251,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2560,(R Z5662 u127 127),Z2560,Z2560⟩,⟨Z3666,Z6484,Z3666,Z3666⟩⟩,⟨⟨(R u65 Z847 65),Z4803,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1931,(R Z5350 u90 90),Z1931,Z1931⟩,⟨(R u57 Z2945 57),(R Z5822 u127 127),(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨Z3879,Z6725,Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4236,(R (R (R Z7051 u52 52) u75 75) u116 116),(R u65 Z65 65)⟩,⟨(R u71 Z1165 71),(R (R Z5094 u20 20) u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u107 (R Z2238 u75 75) 107),(R Z5469 u117 117),(R u107 (R Z2238 u75 75) 107),(R u107 (R Z2238 u75 75) 107)⟩,⟨(R Z3235 u64 64),(R (R Z6096 u52 52) u116 116),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4408 u93 93) u117 117),(R Z7515 u99 99),(R u71 Z331 71)⟩,⟨Z1459,(R (R (R Z5186 u20 20) u84 84) u127 127),Z1459,Z1459⟩,⟨(R u126 Z2377 126),(R Z5579 u93 93),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3505,(R Z6314 u80 80),Z3505,Z3505⟩⟩,⟨⟨(R Z620 u14 14),Z4687,(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1746,Z5275,Z1746,Z1746⟩,⟨(R (R Z2660 u99 99) u116 116),(R Z5701 u127 127),(R (R Z2660 u99 99) u116 116),(R (R Z2660 u99 99) u116 116)⟩,⟨Z3737,(R Z6536 u28 28),Z3737,Z3737⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z4831,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u7 Z1995 7),(R Z5371 u90 90),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2961 121),(R Z5852 u127 127),(R u121 Z2961 121),(R u121 Z2961 121)⟩,⟨Z3983,(R (R (R Z6762 u52 52) u75 75) u116 116),Z3983,Z3983⟩⟩⟩,⟨⟨⟨Z163,(R Z4275 u90 90),(R (R Z7170 u52 52) u116 116),Z163⟩,⟨(R u120 Z1212 120),(R (R (R (R Z5114 u20 20) u84 84) u93 93) u127 127),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u107 Z2270 107),(R Z5499 u117 117),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3326,(R Z6172 u75 75),Z3326,Z3326⟩⟩,⟨⟨(R u1 Z389 1),Z4462,(R (R Z7641 u52 52) u116 116),(R u1 Z389 1)⟩,⟨Z1571,(R Z5208 u93 93),Z1571,Z1571⟩,⟨(R u107 Z2432 107),Z5602,(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3566,Z6366,Z3566,Z3566⟩⟩,⟨⟨(R u78 Z703 78),(R (R Z4756 u20 20) u84 84),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1771,(R Z5302 u127 127),Z1771,Z1771⟩,⟨Z2743,Z5732,Z2743,Z2743⟩,⟨Z3783,Z6580,Z3783,Z3783⟩⟩,⟨⟨(R Z968 u84 84),Z4860,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u120 (R u104 Z2072 104) 120),(R Z5401 u90 90),(R u120 (R u104 Z2072 104) 120),(R u120 (R u104 Z2072 104) 120)⟩,⟨(R u57 Z3029 57),Z5960,(R u57 Z3029 57),(R u57 Z3029 57)⟩,⟨Z4026,Z6823,Z4026,Z4026⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4142 u20 20) u84 84),(R (R Z6883 u52 52) u116 116),(R u65 Z20 65)⟩,⟨(R Z1101 u30 30),(R (R Z5061 u20 20) u84 84),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2140,Z5431,Z2140,Z2140⟩,⟨Z3124,(R Z6004 u99 99),Z3124,Z3124⟩⟩,⟨⟨(R Z269 u14 14),Z4322,(R (R (R Z7288 u52 52) u75 75) u116 116),(R Z269 u14 14)⟩,⟨Z1341,(R (R Z5140 u20 20) u84 84),Z1341,Z1341⟩,⟨Z2297,(R (R Z5531 u93 93) u127 127),Z2297,Z2297⟩,⟨Z3385,(R Z6232 u75 75),Z3385,Z3385⟩⟩,⟨⟨Z496,(R Z4539 u117 117),(R (R (R Z7746 u28 28) u52 52) u116 116),Z496⟩,⟨Z1643,Z5235,Z1643,Z1643⟩,⟨Z2507,(R Z5639 u117 117),Z2507,Z2507⟩,⟨Z3619,Z6440,Z3619,Z3619⟩⟩,⟨⟨(R Z779 u14 14),(R Z4789 u90 90),(R Z779 u14 14),(R Z779 u14 14)⟩,⟨Z1894,(R (R Z5334 u90 90) u93 93),Z1894,Z1894⟩,⟨(R u120 Z2913 120),Z5772,(R u120 Z2913 120),(R u120 Z2913 120)⟩,⟨Z3861,Z6672,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z4187 u20 20) u84 84) u127 127),(R (R Z6980 u52 52) u116 116),(R u1 Z37 1)⟩,⟨(R u7 Z1135 7),(R (R (R Z5080 u20 20) u84 84) u90 90),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2175,(R Z5453 u127 127),Z2175,Z2175⟩,⟨(R u126 Z3202 126),Z6054,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4371 u93 93),(R (R Z7450 u28 28) u80 80),(R u71 Z318 71)⟩,⟨(R Z1393 u75 75),(R (R Z5170 u20 20) u84 84),(R Z1393 u75 75),(R Z1393 u75 75)⟩,⟨Z2339,(R Z5560 u93 93),Z2339,Z2339⟩,⟨Z3445,Z6280,Z3445,Z3445⟩⟩,⟨⟨Z586,Z4632,(R Z7827 u99 99),Z586⟩,⟨(R Z1706 u99 99),Z5258,(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨(R Z2584 u52 52),Z5670,(R Z2584 u52 52),(R Z2584 u52 52)⟩,⟨Z3675,(R Z6496 u28 28),Z3675,Z3675⟩⟩,⟨⟨(R u65 Z854 65),(R Z4809 u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u104 Z1951 104),(R Z5355 u90 90),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u121 Z2949 121),(R Z5831 u127 127),(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨Z3883,(R Z6741 u99 99),Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4248,Z7098,(R u65 Z69 65)⟩,⟨(R u71 Z1172 71),(R (R Z5100 u20 20) u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2242,Z5482,Z2242,Z2242⟩,⟨(R u126 (R u120 Z3304 120) 126),Z6114,(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4418 u93 93) u127 127),(R (R Z7562 u52 52) u116 116),(R u7 Z336 7)⟩,⟨(R Z1470 u30 30),(R (R Z5194 u90 90) u93 93),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u126 Z2386 126),(R (R Z5586 u93 93) u127 127),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3521,(R Z6328 u80 80),Z3521,Z3521⟩⟩,⟨⟨(R u78 Z632 78),(R Z4708 u127 127),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1754,Z5287,Z1754,Z1754⟩,⟨(R (R Z2664 u99 99) u116 116),Z5709,(R (R Z2664 u99 99) u116 116),(R (R Z2664 u99 99) u116 116)⟩,⟨Z3752,(R Z6546 u28 28),Z3752,Z3752⟩⟩,⟨⟨Z917,Z4838,Z917,Z917⟩,⟨(R u104 (R u71 Z2012 71) 104),(R Z5376 u90 90),(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨Z2965,(R Z5864 u117 117),Z2965,Z2965⟩,⟨Z3990,(R (R Z6786 u80 80) u99 99),Z3990,Z3990⟩⟩⟩,⟨⟨⟨Z182,(R Z4284 u90 90),(R (R (R (R Z7200 u52 52) u75 75) u80 80) u116 116),Z182⟩,⟨(R u120 Z1224 120),(R (R Z5119 u20 20) u84 84),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u107 Z2274 107),(R Z5509 u93 93),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3333,(R Z6184 u75 75),Z3333,Z3333⟩⟩,⟨⟨(R u65 Z418 65),Z4474,(R (R Z7665 u52 52) u116 116),(R u65 Z418 65)⟩,⟨Z1584,Z5212,Z1584,Z1584⟩,⟨(R Z2451 u127 127),Z5609,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3572,Z6380,Z3572,Z3572⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4761 u20 20) u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1791 u43 43),(R Z5308 u117 117),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u62 Z2780 62),(R Z5737 u127 127),(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3805,Z6600,Z3805,Z3805⟩⟩,⟨⟨Z1044,Z4866,Z1044,Z1044⟩,⟨(R u120 (R u104 Z2076 104) 120),(R Z5410 u90 90),(R u120 (R u104 Z2076 104) 120),(R u120 (R u104 Z2076 104) 120)⟩,⟨(R u121 (R u107 Z3047 107) 121),(R Z5970 u80 80),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩,⟨Z4042,(R (R Z6837 u52 52) u116 116),Z4042,Z4042⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4163 u20 20) u84 84),(R (R (R Z6915 u52 52) u75 75) u116 116),(R u65 Z24 65)⟩,⟨Z1110,(R (R Z5066 u20 20) u84 84),Z1110,Z1110⟩,⟨Z2147,Z5437,Z2147,Z2147⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6016,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u78 Z290 78),Z4340,(R (R (R Z7360 u28 28) u52 52) u116 116),(R u78 Z290 78)⟩,⟨(R Z1363 u28 28),(R (R Z5146 u20 20) u84 84),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2304,(R Z5536 u93 93),Z2304,Z2304⟩,⟨Z3413,Z6244,Z3413,Z3413⟩⟩,⟨⟨(R Z519 u43 43),(R Z4551 u127 127),(R (R (R Z7757 u28 28) u52 52) u116 116),(R Z519 u43 43)⟩,⟨(R Z1656 u80 80),Z5240,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u57 Z2521 57),(R Z5648 u117 117),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3644,Z6450,Z3644,Z3644⟩⟩,⟨⟨(R u1 Z814 1),(R Z4794 u90 90),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1908,(R Z5340 u90 90),Z1908,Z1908⟩,⟨(R u57 Z2936 57),(R Z5778 u127 127),(R u57 Z2936 57),(R u57 Z2936 57)⟩,⟨Z3866,(R (R Z6710 u52 52) u116 116),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4199 u93 93),(R Z6998 u28 28),(R u1 Z41 1)⟩,⟨(R u7 Z1143 7),(R (R (R (R Z5084 u20 20) u84 84) u90 90) u117 117),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2185,Z5458,Z2185,Z2185⟩,⟨(R u126 Z3209 126),(R Z6062 u28 28),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4380 u93 93),(R (R (R Z7466 u52 52) u80 80) u116 116),(R u71 Z322 71)⟩,⟨Z1439,(R (R (R Z5174 u20 20) u84 84) u117 117),Z1439,Z1439⟩,⟨Z2346,(R Z5566 u93 93),Z2346,Z2346⟩,⟨Z3471,(R Z6296 u80 80),Z3471,Z3471⟩⟩,⟨⟨(R (R Z593 u75 75) u80 80),(R Z4647 u127 127),(R (R Z7838 u52 52) u116 116),(R (R Z593 u75 75) u80 80)⟩,⟨Z1724,Z5263,Z1724,Z1724⟩,⟨(R (R Z2607 u116 116) u118 118),Z5687,(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩,⟨Z3707,(R Z6508 u99 99),Z3707,Z3707⟩⟩,⟨⟨Z873,(R Z4815 u93 93),Z873,Z873⟩,⟨(R u104 Z1961 104),(R Z5361 u90 90),(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R u121 Z2953 121),Z5838,(R u121 Z2953 121),(R u121 Z2953 121)⟩,⟨(R (R Z3903 u20 20) u84 84),(R (R Z6749 u75 75) u80 80),(R (R Z3903 u20 20) u84 84),(R (R Z3903 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4255 u90 90),(R Z7128 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1182,(R (R (R Z5104 u20 20) u84 84) u93 93),Z1182,Z1182⟩,⟨Z2256,(R Z5487 u127 127),Z2256,Z2256⟩,⟨Z3318,Z6134,Z3318,Z3318⟩⟩,⟨⟨(R u7 Z342 7),Z4431,(R Z7593 u28 28),(R u7 Z342 7)⟩,⟨(R u126 (R u78 Z1542 78) 126),(R Z5198 u90 90),(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,⟨(R u126 (R u78 Z2393 78) 126),Z5591,(R u126 (R u78 Z2393 78) 126),(R u126 (R u78 Z2393 78) 126)⟩,⟨Z3531,(R (R (R Z6342 u52 52) u80 80) u116 116),Z3531,Z3531⟩⟩,⟨⟨(R u78 Z686 78),(R Z4730 u127 127),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1758,Z5292,Z1758,Z1758⟩,⟨Z2725,(R Z5713 u117 117),Z2725,Z2725⟩,⟨Z3759,(R Z6556 u28 28),Z3759,Z3759⟩⟩,⟨⟨(R Z941 u20 20),Z4843,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u71 Z2023 71),(R Z5390 u90 90),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z5894 u80 80),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,⟨Z3998,Z6800,Z3998,Z3998⟩⟩⟩,⟨⟨⟨(R Z191 u84 84),(R Z4294 u90 90),(R (R Z7241 u75 75) u99 99),(R Z191 u84 84)⟩,⟨(R u57 Z1242 57),(R (R (R Z5123 u20 20) u84 84) u117 117),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u107 Z2278 107),(R Z5514 u93 93),(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨Z3351,(R (R Z6194 u28 28) u75 75),Z3351,Z3351⟩⟩,⟨⟨Z440,Z4494,(R (R (R Z7695 u28 28) u52 52) u116 116),Z440⟩,⟨(R (R Z1602 u93 93) u127 127),(R Z5221 u127 127),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨Z2461,Z5615,Z2461,Z2461⟩,⟨Z3589,Z6404,Z3589,Z3589⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4766 u20 20) u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1827,(R Z5317 u90 90),Z1827,Z1827⟩,⟨(R u62 Z2792 62),(R Z5746 u127 127),(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3821,(R (R Z6622 u52 52) u116 116),Z3821,Z3821⟩⟩,⟨⟨(R (R Z1073 u93 93) u117 117),Z4887,(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u57 Z2100 57),(R (R Z5417 u90 90) u127 127),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 (R u107 Z3060 107) 121),Z5978,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩,⟨(R (R Z4122 u20 20) u84 84),(R Z6849 u99 99),(R (R Z4122 u20 20) u84 84),(R (R Z4122 u20 20) u84 84)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R (R Z4128 u20 20) u84 84) u90 90),(R (R Z6861 u52 52) u116 116),(R u1 Z11 1)⟩,⟨Z1079,(R Z4897 u127 127),Z1079,Z1079⟩,⟨(R u121 Z2119 121),(R Z5423 u93 93),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),(R Z5990 u28 28),(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4310 u90 90) u127 127),(R (R Z7253 u28 28) u75 75),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u57 Z1254 57),(R (R Z5130 u20 20) u84 84),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2283,(R (R Z5520 u93 93) u127 127),Z2283,Z2283⟩,⟨Z3372,(R (R Z6208 u75 75) u99 99),Z3372,Z3372⟩⟩,⟨⟨Z470,(R Z4511 u127 127),(R (R Z7728 u52 52) u116 116),Z470⟩,⟨Z1614,(R Z5227 u93 93),Z1614,Z1614⟩,⟨(R (R Z2480 u40 40) u64 64),Z5630,(R (R Z2480 u40 40) u64 64),(R (R Z2480 u40 40) u64 64)⟩,⟨Z3596,Z6416,Z3596,Z3596⟩⟩,⟨⟨(R u71 Z746 71),Z4778,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u104 Z1862 104),(R (R Z5326 u90 90) u127 127),(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨Z2843,Z5762,Z2843,Z2843⟩,⟨Z3833,(R (R (R Z6646 u52 52) u99 99) u116 116),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R (R Z4173 u20 20) u84 84) u117 117),Z6931,(R u65 Z29 65)⟩,⟨(R Z1124 u118 118),(R (R (R Z5072 u20 20) u84 84) u127 127),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z2160,Z5443,Z2160,Z2160⟩,⟨(R u62 Z3189 62),Z6028,(R u62 Z3189 62),(R u62 Z3189 62)⟩⟩,⟨⟨(R u7 Z303 7),(R Z4356 u117 117),(R (R (R Z7421 u52 52) u80 80) u116 116),(R u7 Z303 7)⟩,⟨Z1376,(R (R Z5152 u20 20) u84 84),Z1376,Z1376⟩,⟨Z2318,(R Z5543 u93 93),Z2318,Z2318⟩,⟨Z3425,(R Z6256 u28 28),Z3425,Z3425⟩⟩,⟨⟨Z551,(R Z4575 u117 117),(R (R Z7792 u52 52) u116 116),Z551⟩,⟨(R u1 Z1668 1),(R Z5246 u127 127),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u121 Z2547 121),Z5657,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3656,Z6464,Z3656,Z3656⟩⟩,⟨⟨(R u65 Z840 65),Z4800,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1923 u117 117),(R Z5346 u90 90),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u57 Z2942 57),Z5817,(R u57 Z2942 57),(R u57 Z2942 57)⟩,⟨Z3876,Z6720,Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4221,(R (R Z7032 u52 52) u116 116),(R u65 Z62 65)⟩,⟨(R u71 Z1158 71),(R (R Z5090 u20 20) u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u107 Z2221 107),Z5466,(R u107 Z2221 107),(R u107 Z2221 107)⟩,⟨(R Z3232 u64 64),Z6080,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4399 u93 93),(R Z7494 u99 99),(R u71 Z328 71)⟩,⟨(R Z1445 u84 84),(R (R Z5181 u20 20) u84 84),(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨(R u62 Z2360 62),(R (R Z5573 u93 93) u117 117),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3498,(R Z6308 u80 80),Z3498,Z3498⟩⟩,⟨⟨Z599,(R Z4670 u127 127),Z599,Z599⟩,⟨Z1741,Z5270,Z1741,Z1741⟩,⟨Z2632,Z5696,Z2632,Z2632⟩,⟨Z3715,(R (R Z6528 u52 52) u116 116),Z3715,Z3715⟩⟩,⟨⟨Z897,Z4827,Z897,Z897⟩,⟨(R u7 Z1990 7),(R Z5367 u90 90),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2958 121),(R Z5846 u127 127),(R u121 Z2958 121),(R u121 Z2958 121)⟩,⟨(R (R Z3978 u20 20) u84 84),(R (R Z6757 u75 75) u99 99),(R (R Z3978 u20 20) u84 84),(R (R Z3978 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4270 u90 90),(R (R (R Z7156 u52 52) u99 99) u116 116),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1206 u56 56),(R (R (R Z5110 u20 20) u84 84) u93 93),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2261,(R Z5493 u127 127),Z2261,Z2261⟩,⟨Z3323,(R (R Z6162 u52 52) u116 116),Z3323,Z3323⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),Z4450,(R (R Z7621 u52 52) u116 116),(R u104 (R u71 Z367 71) 104)⟩,⟨Z1557,(R (R Z5204 u90 90) u117 117),Z1557,Z1557⟩,⟨Z2415,Z5598,Z2415,Z2415⟩,⟨Z3550,Z6358,Z3550,Z3550⟩⟩,⟨⟨(R (R u78 Z700 78) u80 80),(R (R Z4753 u20 20) u84 84),(R (R u78 Z700 78) u80 80),(R (R u78 Z700 78) u80 80)⟩,⟨Z1763,Z5298,Z1763,Z1763⟩,⟨Z2738,(R Z5728 u117 117),Z2738,Z2738⟩,⟨Z3778,Z6572,Z3778,Z3778⟩⟩,⟨⟨(R Z964 u84 84),Z4853,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u104 Z2067 104),(R (R Z5396 u90 90) u127 127),(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨(R u57 Z3019 57),Z5918,(R u57 Z3019 57),(R u57 Z3019 57)⟩,⟨Z4019,Z6812,Z4019,Z4019⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z4136 u20 20) u84 84) u93 93),(R (R Z6872 u52 52) u116 116),(R u1 Z17 1)⟩,⟨Z1088,(R (R Z5058 u20 20) u84 84),Z1088,Z1088⟩,⟨(R u121 Z2126 121),(R (R Z5427 u93 93) u117 117),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R Z3119 u116 116),Z5998,(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4315 u93 93),(R Z7269 u75 75),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R Z5136 u20 20) u84 84),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2288,(R Z5526 u93 93),Z2288,Z2288⟩,⟨Z3378,(R Z6224 u75 75),Z3378,Z3378⟩⟩,⟨⟨Z481,Z4528,(R (R Z7741 u28 28) u99 99),Z481⟩,⟨Z1633,(R (R Z5231 u93 93) u117 117),Z1633,Z1633⟩,⟨(R u104 Z2491 104),(R Z5634 u117 117),(R u104 Z2491 104),(R u104 Z2491 104)⟩,⟨Z3614,Z6426,Z3614,Z3614⟩⟩,⟨⟨Z775,(R (R Z4785 u90 90) u93 93),Z775,Z775⟩,⟨Z1879,(R (R Z5330 u90 90) u93 93),Z1879,Z1879⟩,⟨(R u120 Z2858 120),(R Z5767 u127 127),(R u120 Z2858 120),(R u120 Z2858 120)⟩,⟨Z3858,Z6664,Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4182 u20 20) u84 84),Z6965,(R u65 Z33 65)⟩,⟨(R Z1128 u118 118),(R (R (R Z5076 u20 20) u84 84) u90 90),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z2166,Z5448,Z2166,Z2166⟩,⟨(R u126 Z3198 126),(R Z6042 u80 80),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u7 Z311 7),(R Z4367 u127 127),(R (R Z7445 u28 28) u80 80),(R u7 Z311 7)⟩,⟨(R Z1390 u75 75),(R (R Z5165 u20 20) u84 84),(R Z1390 u75 75),(R Z1390 u75 75)⟩,⟨Z2332,(R Z5549 u93 93),Z2332,Z2332⟩,⟨Z3434,(R Z6268 u99 99),Z3434,Z3434⟩⟩,⟨⟨Z559,(R Z4587 u127 127),(R (R Z7815 u52 52) u116 116),Z559⟩,⟨(R u65 Z1695 65),Z5252,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2570,Z5665,Z2570,Z2570⟩,⟨Z3668,(R (R Z6486 u52 52) u116 116),Z3668,Z3668⟩⟩,⟨⟨(R u65 Z849 65),Z4805,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1945 u40 40),(R (R Z5351 u90 90) u127 127),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u57 Z2946 57),(R Z5824 u117 117),(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨Z3880,Z6728,Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4237 u117 117),(R (R Z7072 u28 28) u80 80),(R u65 Z66 65)⟩,⟨(R u71 Z1167 71),(R (R Z5095 u20 20) u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u107 (R (R Z2239 u75 75) u99 99) 107),Z5471,(R u107 (R (R Z2239 u75 75) u99 99) 107),(R u107 (R (R Z2239 u75 75) u99 99) 107)⟩,⟨(R u126 (R u120 Z3301 120) 126),(R Z6104 u75 75),(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4414 u93 93),(R (R Z7520 u52 52) u116 116),(R u71 Z332 71)⟩,⟨Z1461,(R (R (R Z5188 u20 20) u84 84) u117 117),Z1461,Z1461⟩,⟨(R u126 Z2380 126),(R (R Z5580 u93 93) u127 127),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3506,(R Z6316 u80 80),Z3506,Z3506⟩⟩,⟨⟨(R Z621 u14 14),(R Z4691 u127 127),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1749,(R Z5276 u127 127),Z1749,Z1749⟩,⟨(R Z2661 u116 116),(R Z5703 u117 117),(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3738,(R Z6538 u28 28),Z3738,Z3738⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z4832,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u7 Z1996 7),(R (R Z5372 u90 90) u127 127),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2962 121),(R Z5856 u127 127),(R u121 Z2962 121),(R u121 Z2962 121)⟩,⟨Z3984,Z6773,Z3984,Z3984⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4276 u90 90),(R (R Z7172 u52 52) u116 116),(R Z164 u20 20)⟩,⟨(R u120 Z1217 120),(R (R Z5115 u20 20) u84 84),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u107 Z2271 107),(R Z5502 u127 127),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3327,(R (R Z6174 u75 75) u80 80),Z3327,Z3327⟩⟩,⟨⟨(R u1 Z392 1),Z4464,(R Z7646 u28 28),(R u1 Z392 1)⟩,⟨Z1574,Z5209,Z1574,Z1574⟩,⟨(R u107 Z2434 107),Z5603,(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3568,Z6372,Z3568,Z3568⟩⟩,⟨⟨(R (R u78 Z704 78) u80 80),(R (R Z4757 u20 20) u84 84),(R (R u78 Z704 78) u80 80),(R (R u78 Z704 78) u80 80)⟩,⟨(R Z1787 u43 43),(R Z5303 u117 117),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2744,Z5733,Z2744,Z2744⟩,⟨Z3789,Z6592,Z3789,Z3789⟩⟩,⟨⟨Z1023,Z4861,Z1023,Z1023⟩,⟨(R u120 (R u104 Z2073 104) 120),(R (R Z5402 u90 90) u127 127),(R u120 (R u104 Z2073 104) 120),(R u120 (R u104 Z2073 104) 120)⟩,⟨(R u57 Z3031 57),(R Z5962 u75 75),(R u57 Z3031 57),(R u57 Z3031 57)⟩,⟨Z4027,(R (R Z6827 u52 52) u116 116),Z4027,Z4027⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4149 u20 20) u84 84),(R (R Z6899 u52 52) u116 116),(R u65 Z21 65)⟩,⟨Z1103,(R (R Z5062 u20 20) u84 84),Z1103,Z1103⟩,⟨Z2141,Z5432,Z2141,Z2141⟩,⟨(R u62 (R u57 Z3125 57) 62),Z6006,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨Z270,Z4326,(R (R (R Z7290 u52 52) u75 75) u116 116),Z270⟩,⟨Z1353,(R (R Z5141 u20 20) u84 84),Z1353,Z1353⟩,⟨Z2299,(R Z5532 u93 93),Z2299,Z2299⟩,⟨Z3386,(R Z6234 u80 80),Z3386,Z3386⟩⟩,⟨⟨Z514,(R Z4540 u117 117),(R (R Z7751 u28 28) u99 99),Z514⟩,⟨Z1650,Z5236,Z1650,Z1650⟩,⟨(R u57 Z2509 57),(R Z5642 u127 127),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3620,(R (R Z6442 u52 52) u116 116),Z3620,Z3620⟩⟩,⟨⟨(R Z780 u14 14),(R Z4791 u90 90),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨Z1897,(R (R Z5335 u90 90) u93 93),Z1897,Z1897⟩,⟨(R u120 (R u104 Z2914 104) 120),(R Z5773 u127 127),(R u120 (R u104 Z2914 104) 120),(R u120 (R u104 Z2914 104) 120)⟩,⟨Z3862,Z6692,Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4192 u90 90),(R (R Z6990 u52 52) u116 116),(R u1 Z38 1)⟩,⟨(R u7 Z1137 7),(R (R (R Z5081 u20 20) u84 84) u90 90),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2177,Z5454,Z2177,Z2177⟩,⟨(R u126 Z3203 126),Z6056,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4374 u93 93),(R (R (R (R Z7451 u28 28) u52 52) u80 80) u116 116),(R u71 Z319 71)⟩,⟨Z1426,(R (R (R Z5171 u20 20) u84 84) u127 127),Z1426,Z1426⟩,⟨Z2342,(R (R Z5562 u93 93) u117 117),Z2342,Z2342⟩,⟨Z3446,Z6284,Z3446,Z3446⟩⟩,⟨⟨Z587,(R Z4635 u117 117),(R (R (R Z7828 u52 52) u99 99) u116 116),Z587⟩,⟨Z1712,Z5260,Z1712,Z1712⟩,⟨Z2585,(R Z5671 u127 127),Z2585,Z2585⟩,⟨Z3677,Z6498,Z3677,Z3677⟩⟩,⟨⟨(R u65 Z856 65),(R Z4812 u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u104 Z1952 104),(R Z5356 u90 90),(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨(R u121 Z2950 121),(R Z5833 u117 117),(R u121 Z2950 121),(R u121 Z2950 121)⟩,⟨Z3885,Z6744,Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4251 u127 127),(R (R Z7105 u52 52) u116 116),(R u65 Z70 65)⟩,⟨(R u71 Z1174 71),(R (R (R Z5101 u20 20) u84 84) u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2253,Z5483,Z2253,Z2253⟩,⟨(R u126 (R u120 Z3305 120) 126),Z6116,(R u126 (R u120 Z3305 120) 126),(R u126 (R u120 Z3305 120) 126)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4419 u93 93) u127 127),(R Z7571 u99 99),(R u7 Z337 7)⟩,⟨(R Z1471 u30 30),(R Z5195 u90 90),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u126 Z2388 126),Z5587,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3524,(R Z6334 u80 80),Z3524,Z3524⟩⟩,⟨⟨(R Z651 u93 93),(R Z4715 u117 117),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1755,(R Z5288 u117 117),Z1755,Z1755⟩,⟨(R Z2665 u99 99),Z5710,(R Z2665 u99 99),(R Z2665 u99 99)⟩,⟨Z3756,(R Z6548 u28 28),Z3756,Z3756⟩⟩,⟨⟨Z928,Z4839,Z928,Z928⟩,⟨(R u104 (R u71 Z2013 71) 104),(R Z5377 u90 90),(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R (R Z5865 u117 117) u127 127),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,⟨Z3992,(R Z6787 u80 80),Z3992,Z3992⟩⟩⟩,⟨⟨⟨(R Z188 u84 84),(R Z4288 u90 90),(R (R (R Z7213 u52 52) u75 75) u116 116),(R Z188 u84 84)⟩,⟨(R u120 Z1228 120),(R (R Z5120 u20 20) u84 84),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R u107 Z2275 107),(R Z5510 u93 93),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3337,(R Z6186 u75 75),Z3337,Z3337⟩⟩,⟨⟨(R u65 Z421 65),Z4482,(R (R Z7676 u52 52) u116 116),(R u65 Z421 65)⟩,⟨Z1585,Z5215,Z1585,Z1585⟩,⟨Z2454,Z5610,Z2454,Z2454⟩,⟨Z3574,Z6392,Z3574,Z3574⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4762 u20 20) u84 84),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1818,(R (R Z5309 u117 117) u127 127),Z1818,Z1818⟩,⟨(R u62 Z2781 62),(R Z5739 u117 117),(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3806,Z6608,Z3806,Z3806⟩⟩,⟨⟨Z1046,(R Z4867 u127 127),Z1046,Z1046⟩,⟨(R u104 Z2078 104),(R (R Z5411 u90 90) u127 127),(R u104 Z2078 104),(R u104 Z2078 104)⟩,⟨(R u121 Z3048 121),(R Z5972 u80 80),(R u121 Z3048 121),(R u121 Z3048 121)⟩,⟨(R Z4046 u127 127),(R Z6839 u28 28),(R Z4046 u127 127),(R Z4046 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4165 u20 20) u84 84),Z6920,(R u65 Z25 65)⟩,⟨Z1113,(R (R Z5067 u20 20) u84 84),Z1113,Z1113⟩,⟨Z2149,Z5438,Z2149,Z2149⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6020,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u78 Z291 78),Z4344,Z7364,(R u78 Z291 78)⟩,⟨(R Z1364 u28 28),(R (R (R Z5147 u20 20) u84 84) u127 127),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2306,(R Z5537 u93 93),Z2306,Z2306⟩,⟨Z3415,Z6246,Z3415,Z3415⟩⟩,⟨⟨Z546,Z4558,(R (R (R Z7764 u28 28) u52 52) u116 116),Z546⟩,⟨(R Z1658 u80 80),Z5241,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u57 Z2522 57),(R (R Z5649 u117 117) u127 127),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3645,Z6452,Z3645,Z3645⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4795 u90 90) u117 117),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1919,(R Z5341 u90 90),Z1919,Z1919⟩,⟨(R u57 Z2938 57),(R Z5782 u127 127),(R u57 Z2938 57),(R u57 Z2938 57)⟩,⟨Z3868,(R (R Z6712 u52 52) u116 116),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4203,(R (R (R Z6999 u28 28) u52 52) u116 116),(R u1 Z42 1)⟩,⟨(R u7 Z1145 7),(R (R (R Z5086 u20 20) u84 84) u90 90),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2186,(R Z5460 u117 117),Z2186,Z2186⟩,⟨(R u126 (R Z3210 u118 118) 126),Z6066,(R u126 (R Z3210 u118 118) 126),(R u126 (R Z3210 u118 118) 126)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4383 u93 93),(R (R (R (R Z7472 u52 52) u80 80) u99 99) u116 116),(R u71 Z324 71)⟩,⟨(R (R Z1441 u84 84) u90 90),(R (R Z5176 u20 20) u84 84),(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,⟨Z2348,(R Z5567 u93 93),Z2348,Z2348⟩,⟨Z3472,(R Z6298 u80 80),Z3472,Z3472⟩⟩,⟨⟨(R (R Z594 u75 75) u80 80),Z4654,(R (R Z7849 u52 52) u116 116),(R (R Z594 u75 75) u80 80)⟩,⟨Z1726,(R Z5264 u117 117),Z1726,Z1726⟩,⟨(R (R Z2608 u116 116) u118 118),(R Z5689 u117 117),(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩,⟨Z3708,Z6512,Z3708,Z3708⟩⟩,⟨⟨Z882,(R Z4816 u93 93),Z882,Z882⟩,⟨(R u104 Z1963 104),(R (R Z5362 u90 90) u127 127),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u121 Z2954 121),(R Z5839 u117 117),(R u121 Z2954 121),(R u121 Z2954 121)⟩,⟨Z3931,(R Z6751 u75 75),Z3931,Z3931⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4259 u90 90) u93 93),(R (R (R Z7135 u28 28) u52 52) u116 116),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1184,(R (R (R Z5105 u20 20) u84 84) u93 93),Z1184,Z1184⟩,⟨Z2257,Z5488,Z2257,Z2257⟩,⟨Z3319,Z6136,Z3319,Z3319⟩⟩,⟨⟨(R u71 Z361 71),Z4439,(R (R (R Z7595 u28 28) u52 52) u116 116),(R u71 Z361 71)⟩,⟨(R u126 (R u78 Z1546 78) 126),(R Z5200 u90 90),(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,⟨(R u126 (R u78 Z2394 78) 126),Z5592,(R u126 (R u78 Z2394 78) 126),(R u126 (R u78 Z2394 78) 126)⟩,⟨Z3545,(R (R (R Z6344 u52 52) u80 80) u116 116),Z3545,Z3545⟩⟩,⟨⟨(R u78 Z687 78),(R Z4731 u127 127),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨Z1759,Z5293,Z1759,Z1759⟩,⟨Z2726,Z5715,Z2726,Z2726⟩,⟨Z3760,(R Z6558 u28 28),Z3760,Z3760⟩⟩,⟨⟨(R Z942 u20 20),(R Z4845 u117 117),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u120 (R u104 Z2059 104) 120),(R Z5391 u90 90),(R u120 (R u104 Z2059 104) 120),(R u120 (R u104 Z2059 104) 120)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z5902,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,⟨Z3999,(R (R Z6804 u52 52) u116 116),Z3999,Z3999⟩⟩⟩,⟨⟨⟨(R Z192 u84 84),(R Z4296 u90 90),(R (R (R Z7246 u52 52) u75 75) u116 116),(R Z192 u84 84)⟩,⟨(R u57 Z1245 57),(R (R Z5125 u20 20) u84 84),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2279,(R Z5515 u93 93),Z2279,Z2279⟩,⟨Z3352,(R (R Z6196 u28 28) u75 75),Z3352,Z3352⟩⟩,⟨⟨Z450,(R Z4498 u117 117),(R Z7705 u99 99),Z450⟩,⟨(R (R Z1603 u93 93) u127 127),(R Z5222 u93 93),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨Z2467,(R Z5616 u127 127),Z2467,Z2467⟩,⟨Z3591,Z6408,Z3591,Z3591⟩⟩,⟨⟨(R u7 Z720 7),(R (R (R Z4767 u20 20) u84 84) u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R Z1844 u40 40) u52 52),(R Z5319 u90 90),(R (R Z1844 u40 40) u52 52),(R (R Z1844 u40 40) u52 52)⟩,⟨Z2825,(R Z5748 u117 117),Z2825,Z2825⟩,⟨Z3823,(R Z6632 u99 99),Z3823,Z3823⟩⟩,⟨⟨(R (R Z1074 u93 93) u117 117),(R Z4888 u127 127),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R Z2105 u43 43),(R Z5418 u93 93),(R Z2105 u43 43),(R Z2105 u43 43)⟩,⟨Z3071,Z5980,Z3071,Z3071⟩,⟨(R (R Z4123 u20 20) u84 84),Z6852,(R (R Z4123 u20 20) u84 84),(R (R Z4123 u20 20) u84 84)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33208 ok33208)
