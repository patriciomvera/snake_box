import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s34887 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 12886007872) (lf 90117) (lf 90117)) (node (lf 1400875) (lf 128656551526476) (lf 1400875) (lf 1400875)) (node (lf 990904631520952460) (lf 138001460477974) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 206716307144792) (lf 693631313797922828) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 79791760605864921497911300) (lf 1117004867103031372) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 12953460881) (lf 7822320312737077985344) (lf 12953460881) (lf 12953460881)) (node (lf 66526426767385) (lf 1130512369127571492) (lf 66526426767385) (lf 66526426767385)) (node (lf 3162383) (lf 90165322481686) (lf 3162383) (lf 3162383))) (node (node (lf 1204243) (lf 1053936877918584872) (lf 1204243) (lf 1204243)) (node (lf 140200551833759) (lf 9150566957436944203852) (lf 140200551833759) (lf 140200551833759)) (node (lf 7181475939) (lf 1130511271360757822) (lf 7181475939) (lf 7181475939)) (node (lf 3227975) (lf 6272640672762163413028) (lf 3227975) (lf 3227975))) (node (node (lf 2214846487) (lf 8633941012189639344172) (lf 2214846487) (lf 2214846487)) (node (lf 12027628456416746422278) (lf 137997836812296) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 7315742797) (lf 6125057697579801018376) (lf 7315742797) (lf 7315742797)) (node (lf 3187075) (lf 855785096081817648) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1597573) (lf 15435874315) (lf 1597573) (lf 1597573)) (node (lf 26941055131661) (lf 136354743648356) (lf 26941055131661) (lf 26941055131661)) (node (lf 122059683872966) (lf 1130496975293464602) (lf 122059683872966) (lf 122059683872966)) (node (lf 2007229) (lf 909828289194442764) (lf 2007229) (lf 2007229))) (node (node (lf 9887652990688889487364) (lf 1117021359777448042) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 101717107957927) (lf 8634031095177303195712) (lf 101717107957927) (lf 101717107957927)) (node (lf 9224371956933029675210) (lf 1103489671985922086) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3195163) (lf 7382695958) (lf 3195163) (lf 3195163))) (node (node (lf 14295441557) (lf 981884780365135912) (lf 14295441557) (lf 14295441557)) (node (lf 141300197695665) (lf 9371981933915436531796) (lf 141300197695665) (lf 141300197695665)) (node (lf 13134604253569890156580) (lf 134703328641092) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3391829) (lf 855774095059959844) (lf 3391829) (lf 3391829))) (node (node (lf 10625612834976808763408) (lf 8634031084182186917932) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 48933166964745) (lf 1130496974353940492) (lf 48933166964745) (lf 48933166964745)) (node (lf 974931) (lf 7231889363602151653384) (lf 974931) (lf 974931)) (node (lf 9060024331) (lf 909831590682116158) (lf 9060024331) (lf 9060024331)))) (node (node (node (lf 4630585349) (lf 954863185621057590) (lf 4630585349) (lf 4630585349)) (node (lf 846771849111306380) (lf 7527172402059630149686) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1744981) (lf 137999715434528) (lf 1744981) (lf 1744981)) (node (lf 1148555360443547838) (lf 81369766215700) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 647199) (lf 119856968712216) (lf 647199) (lf 647199)) (node (lf 1116998273120780440) (lf 8043699260418551283784) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 1810645) (lf 1130511270018580522) (lf 1810645) (lf 1810645)) (node (lf 3457321) (lf 891797393983979546) (lf 3457321) (lf 3457321))) (node (node (lf 48930482233365) (lf 1035944469373550632) (lf 48930482233365) (lf 48930482233365)) (node (lf 15235342531) (lf 138003608412254) (lf 15235342531) (lf 15235342531)) (node (lf 16577781959) (lf 16845226064) (lf 16577781959) (lf 16577781959)) (node (lf 3539297) (lf 855785095410728998) (lf 3539297) (lf 3539297))) (node (node (lf 55528357437477) (lf 9372062976718496792620) (lf 55528357437477) (lf 55528357437477)) (node (lf 99740291233317385788735498) (lf 134700106694676) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2056371) (lf 7305766411889671651336) (lf 2056371) (lf 2056371)) (node (lf 94560953106439) (lf 111063023157322) (lf 94560953106439) (lf 94560953106439)))) (node (node (node (lf 13221798021) (lf 918844284475113544) (lf 13221798021) (lf 13221798021)) (node (lf 11745452199) (lf 8486457137089800208438) (lf 11745452199) (lf 11745452199)) (node (lf 16577716423) (lf 16442392608) (lf 16577716423) (lf 16577716423)) (node (lf 3416479) (lf 7453367392674450538516) (lf 3416479) (lf 3416479))) (node (node (lf 7600842271574581133446) (lf 8412634115505134338072) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 4362592311) (lf 8634103157169387765832) (lf 4362592311) (lf 4362592311)) (node (lf 6376104025) (lf 1130525564072607792) (lf 6376104025) (lf 6376104025)) (node (lf 3359035) (lf 104465953177632) (lf 3359035) (lf 3359035))) (node (node (lf 14698111123) (lf 126455380754476) (lf 14698111123) (lf 14698111123)) (node (lf 125907840344261) (lf 1103475376321282056) (lf 125907840344261) (lf 125907840344261)) (node (lf 61030211084331) (lf 747672307484508168) (lf 61030211084331) (lf 61030211084331)) (node (lf 3285391) (lf 828759099868315690) (lf 3285391) (lf 3285391))) (node (node (lf 88859811084653856798556166) (lf 126456722931776) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 51132727140427) (lf 137998642053140) (lf 51132727140427) (lf 51132727140427)) (node (lf 8523800679) (lf 74774173384712) (lf 8523800679) (lf 8523800679)) (node (lf 11543863340) (lf 891820483728162884) (lf 11543863340) (lf 11543863340))))) (node (node (node (node (lf 548871) (lf 13691314252) (lf 548871) (lf 548871)) (node (lf 90068884478223274941366282) (lf 125358553464916) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5436465223) (lf 138002265882646) (lf 5436465223) (lf 5436465223)) (node (lf 2089211) (lf 891789696731185164) (lf 2089211) (lf 2089211))) (node (node (lf 900803497552822404) (lf 1035944471588290644) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 417827) (lf 9150485886046581620800) (lf 417827) (lf 417827)) (node (lf 52232909905995) (lf 137999715794980) (lf 52232909905995) (lf 52232909905995)) (node (lf 3293455) (lf 93464394285078) (lf 3293455) (lf 3293455))) (node (node (lf 10403094675) (lf 12885426216) (lf 10403094675) (lf 10403094675)) (node (lf 1144019871287591070) (lf 9371972922318135263308) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 15369789635) (lf 138001460625470) (lf 15369789635) (lf 15369789635)) (node (lf 3457353) (lf 747687704002871332) (lf 3457353) (lf 3457353))) (node (node (lf 4228112411) (lf 7822320301741961707564) (lf 4228112411) (lf 4228112411)) (node (lf 13490512067) (lf 137997836992520) (lf 13490512067) (lf 13490512067)) (node (lf 7315497005) (lf 738665111048454152) (lf 7315497005) (lf 7315497005)) (node (lf 3416479) (lf 855780691592855600) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1597575) (lf 15704342539) (lf 1597575) (lf 1597575)) (node (lf 59926403915789) (lf 139653412798566) (lf 59926403915789) (lf 59926403915789)) (node (lf 12396576851988690042896) (lf 1130507970409906202) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 69826975227999) (lf 7453376395475658784780) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 13758505101) (lf 94568200896536) (lf 13758505101) (lf 13758505101)) (node (lf 855785096552530086) (lf 8486484164185122619456) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 9224371956382669815962) (lf 134701315129382) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3211553) (lf 765696604417376282) (lf 3211553) (lf 3211553))) (node (node (lf 10256524826167014998022) (lf 954868679756480552) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 1597507) (lf 8634112174264247173210) (lf 1597507) (lf 1597507)) (node (lf 15369789605) (lf 138001997496390) (lf 15369789605) (lf 15369789605)) (node (lf 3539285) (lf 891802891542118436) (lf 3539285) (lf 3539285))) (node (node (lf 2886000675) (lf 8486484153190006341676) (lf 2886000675) (lf 2886000675)) (node (lf 48933703852041) (lf 1103490769752735756) (lf 48933703852041) (lf 48933703852041)) (node (lf 679987) (lf 7231916385199915925512) (lf 679987) (lf 679987)) (node (lf 774702701744422923) (lf 104465953570878) (lf 774702701744422923) (lf 774702701744422923)))) (node (node (node (lf 2483200005) (lf 1116992772475125814) (lf 2483200005) (lf 2483200005)) (node (lf 3288719399) (lf 8486403093894271664182) (lf 3288719399) (lf 3288719399)) (node (lf 102762974726248130400632900) (lf 138000118136864) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2105593) (lf 81369229426708) (lf 2105593) (lf 2105593))) (node (node (lf 1302673) (lf 136349643374616) (lf 1302673) (lf 1302673)) (node (lf 4228276267) (lf 9371864833728054919240) (lf 4228276267) (lf 4228276267)) (node (lf 8523604047) (lf 138000118448170) (lf 8523604047) (lf 8523604047)) (node (lf 3244331) (lf 792723697592205344) (lf 3244331) (lf 3244331))) (node (node (lf 101715094446217) (lf 1053962166686400552) (lf 101715094446217) (lf 101715094446217)) (node (lf 1613893) (lf 1103463281693196296) (lf 1613893) (lf 1613893)) (node (lf 16711999717) (lf 16845226072) (lf 16711999717) (lf 16711999717)) (node (lf 3457381) (lf 101166210727974) (lf 3457381) (lf 3457381))) (node (node (lf 125905692565667) (lf 116560447045686) (lf 125905692565667) (lf 125905692565667)) (node (lf 129206375243971) (lf 1103472078591655956) (lf 129206375243971) (lf 129206375243971)) (node (lf 9224480056518695862450) (lf 7305793433487435923464) (lf 9224480056518695862450) (lf 9224480056518695862450)) (node (lf 327691) (lf 12348932176) (lf 327691) (lf 327691)))) (node (node (node (lf 319495) (lf 954873081494143048) (lf 319495) (lf 319495)) (node (lf 1450033) (lf 8486484158687564480566) (lf 1450033) (lf 1450033)) (node (lf 16510501062) (lf 1103473179177041956) (lf 16510501062) (lf 16510501062)) (node (lf 3383707) (lf 81369766690836) (lf 3383707) (lf 3383707))) (node (node (lf 3288473613) (lf 9150539907251877609496) (lf 3288473613) (lf 3288473613)) (node (lf 69823350956087) (lf 9150620998433449492552) (lf 69823350956087) (lf 69823350956087)) (node (lf 6376071201) (lf 134703329247300) (lf 6376071201) (lf 6376071201)) (node (lf 3506491) (lf 122058139484192) (lf 3506491) (lf 3506491))) (node (node (lf 12684845197) (lf 7084369473998944649260) (lf 12684845197) (lf 12684845197)) (node (lf 125908377247941) (lf 138001058430984) (lf 125908377247941) (lf 125908377247941)) (node (lf 61030076604459) (lf 74772696449032) (lf 61030076604459) (lf 61030076604459)) (node (lf 3359091) (lf 999900283755282474) (lf 3359091) (lf 3359091))) (node (node (lf 1035923583015338118) (lf 112163608428616) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 59928551710789) (lf 134700107415572) (lf 59928551710789) (lf 59928551710789)) (node (lf 2040055) (lf 7453151215494289850380) (lf 2040055) (lf 2040055)) (node (lf 918828891312324652) (lf 108857557385286) (lf 918828891312324652) (lf 918828891312324652))))) (node (node (node (node (lf 286739) (lf 14227767307) (lf 286739) (lf 286739)) (node (lf 129204361715875) (lf 139652204838996) (lf 129204361715875) (lf 129204361715875)) (node (lf 6375989323) (lf 16845045782) (lf 6375989323) (lf 6375989323)) (node (lf 208914994790492) (lf 7010528436916257636364) (lf 208914994790492) (lf 208914994790492))) (node (node (lf 221195) (lf 1026940570868416602) (lf 221195) (lf 221195)) (node (lf 1499191) (lf 8412634137495366893632) (lf 1499191) (lf 1499191)) (node (lf 12765570287955625000986) (lf 137999716040740) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3227925) (lf 122058139484182) (lf 3227925) (lf 3227925))) (node (node (lf 14161240211) (lf 14630469672) (lf 14161240211) (lf 14161240211)) (node (lf 35738356162593) (lf 9371999943915899535436) (lf 35738356162593) (lf 35738356162593)) (node (lf 15504007331) (lf 138001460871230) (lf 15504007331) (lf 15504007331)) (node (lf 3342667) (lf 792723699739787300) (lf 3342667) (lf 3342667))) (node (node (lf 6375858207) (lf 9371846803936382615596) (lf 6375858207) (lf 6375858207)) (node (lf 15503843527) (lf 1130488178260787212) (lf 15503843527) (lf 15503843527)) (node (lf 69826438291503) (lf 7010510420318724866056) (lf 69826438291503) (lf 69826438291503)) (node (lf 3539325) (lf 882802289893998640) (lf 3539325) (lf 3539325)))) (node (node (node (lf 1335443) (lf 16644137080) (lf 1335443) (lf 1335443)) (node (lf 97318390292645) (lf 7379562420672666271798) (lf 97318390292645) (lf 97318390292645)) (node (lf 14698586323) (lf 1130514567479771162) (lf 14698586323) (lf 14698586323)) (node (lf 1720444884563640414) (lf 909804097925365772) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 112711552835717) (lf 7822194189957278826520) (lf 112711552835717) (lf 112711552835717)) (node (lf 1107989974287311014) (lf 9371972915721065496640) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 6241869901) (lf 1130525563401519142) (lf 6241869901) (lf 6241869901)) (node (lf 3227941) (lf 855785094605422618) (lf 3227941) (lf 3227941))) (node (node (lf 1253401) (lf 954873077803057192) (lf 1253401) (lf 1253401)) (node (lf 5570650179) (lf 9372063002007264231514) (lf 5570650179) (lf 5570650179)) (node (lf 61029808365607) (lf 134703731048522) (lf 61029808365607) (lf 61029808365607)) (node (lf 3490139) (lf 90167336173604) (lf 3490139) (lf 3490139))) (node (node (lf 15235063971) (lf 8634103141776224976940) (lf 15235063971) (lf 15235063971)) (node (lf 13490495625) (lf 1130514566540247052) (lf 13490495625) (lf 13490495625)) (node (lf 2007251) (lf 855785093397463048) (lf 2007251) (lf 2007251)) (node (lf 864774700399067160) (lf 107764488273988) (lf 864774700399067160) (lf 864774700399067160)))) (node (node (node (lf 10000343173) (lf 900825487919087680) (lf 10000343173) (lf 10000343173)) (node (lf 4228243499) (lf 7822338321638029361206) (lf 4228243499) (lf 4228243499)) (node (lf 117112149942421) (lf 134702925594656) (lf 117112149942421) (lf 117112149942421)) (node (lf 3195139) (lf 738671708118220820) (lf 3195139) (lf 3195139))) (node (node (lf 1433739) (lf 8412580072309605793816) (lf 1433739) (lf 1433739)) (node (lf 172627486720042) (lf 8634031099575349706824) (lf 172627486720042) (lf 172627486720042)) (node (lf 14967070927) (lf 134701583810602) (lf 14967070927) (lf 14967070927)) (node (lf 3178801) (lf 90165859352608) (lf 3178801) (lf 3178801))) (node (node (lf 101165338624136) (lf 1144050653250650152) (lf 101165338624136) (lf 101165338624136)) (node (lf 55531042054213) (lf 1103466580228128776) (lf 55531042054213) (lf 55531042054213)) (node (lf 16711999689) (lf 666607513789169672) (lf 16711999689) (lf 16711999689)) (node (lf 3408231) (lf 7305793449980110340134) (lf 3408231) (lf 3408231))) (node (node (lf 125355399856260) (lf 128655075131446) (lf 125355399856260) (lf 125355399856260)) (node (lf 129207314768067) (lf 1130496974890811412) (lf 129207314768067) (lf 129207314768067)) (node (lf 958549) (lf 891787498916200456) (lf 958549) (lf 958549)) (node (lf 125353386082344) (lf 7305793463174249873470) (lf 125353386082344) (lf 125353386082344)))) (node (node (node (lf 1630343) (lf 1117002667811340360) (lf 1630343) (lf 1630343)) (node (lf 11215908654132681342992) (lf 8634103147273783115830) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 8120901717) (lf 1130500274499485732) (lf 8120901717) (lf 8120901717)) (node (lf 3260681) (lf 90162369658902) (lf 3260681) (lf 3260681))) (node (node (lf 5435957257) (lf 9371999915328597213208) (lf 5435957257) (lf 5435957257)) (node (lf 69823216672799) (lf 8043735291414593568844) (lf 69823216672799) (lf 69823216672799)) (node (lf 5973352481) (lf 138002266783818) (lf 5973352481) (lf 5973352481)) (node (lf 3375425) (lf 999903577189629984) (lf 3375425) (lf 3375425))) (node (node (lf 103364428988556) (lf 9150404810258172526636) (lf 103364428988556) (lf 103364428988556)) (node (lf 8412670172896167502018) (lf 1130511267736879112) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 13355938164705535279146) (lf 738665108095631368) (lf 13355938164705535279146) (lf 13355938164705535279146)) (node (lf 3252619) (lf 7305793452179133595690) (lf 3252619) (lf 3252619))) (node (node (lf 26940786663461) (lf 126457259802696) (lf 26940786663461) (lf 26940786663461)) (node (lf 100344827939107644646129676) (lf 134701180551190) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 17114783927) (lf 909804095509020684) (lf 17114783927) (lf 17114783927)) (node (lf 981879286095626284) (lf 999910174259609674) (lf 981879286095626284) (lf 981879286095626284))))) (node (node (node (node (lf 1106053) (lf 14630871130) (lf 1106053) (lf 1106053)) (node (lf 1053936882281627786) (lf 136354072559706) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 7449862223) (lf 137999044313114) (lf 7449862223) (lf 7449862223)) (node (lf 2105589) (lf 765688909849247756) (lf 2105589) (lf 2105589))) (node (node (lf 1269899) (lf 1144034160575987723) (lf 1269899) (lf 1269899)) (node (lf 11437512784544503578662) (lf 9371864829330008408128) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 122610245066955) (lf 134702523793446) (lf 122610245066955) (lf 122610245066955)) (node (lf 3293463) (lf 999903577189629974) (lf 3293463) (lf 3293463))) (node (node (lf 1243039678253408274) (lf 16643981352) (lf 1243039678253408274) (lf 1243039678253408274)) (node (lf 106115691421881) (lf 9371927890719907987540) (lf 106115691421881) (lf 106115691421881)) (node (lf 1876069) (lf 1130514570298343492) (lf 1876069) (lf 1876069)) (node (lf 3211601) (lf 101166076330020) (lf 3211601) (lf 3211601))) (node (node (lf 122058542669978) (lf 8633995055385167888428) (lf 122058542669978) (lf 122058542669978)) (node (lf 48933166964805) (lf 1130493675819008012) (lf 48933166964805) (lf 48933166964805)) (node (lf 2105521) (lf 747672310303211528) (lf 2105521) (lf 2105521)) (node (lf 3441023) (lf 999895880608448560) (lf 3441023) (lf 3441023)))) (node (node (node (lf 1089541) (lf 864791188308672523) (lf 1089541) (lf 1089541)) (node (lf 103915728511117) (lf 8412580088802280210486) (lf 103915728511117) (lf 103915728511117)) (node (lf 1728707) (lf 137999044771866) (lf 1728707) (lf 1728707)) (node (lf 1153061709118619870) (lf 81366008119316) (lf 1153061709118619870) (lf 1153061709118619870))) (node (node (lf 253963) (lf 105563317338136) (lf 253963) (lf 253963)) (node (lf 136901614297241) (lf 9150639008433912496192) (lf 136901614297241) (lf 136901614297241)) (node (lf 14832853205) (lf 134702523826218) (lf 14832853205) (lf 14832853205)) (node (lf 3260711) (lf 101165405421594) (lf 3260711) (lf 3260711))) (node (node (lf 18143619768329) (lf 954875276826345512) (lf 18143619768329) (lf 18143619768329)) (node (lf 14161584323) (lf 9372063010803357253738) (lf 14161584323) (lf 14161584323)) (node (lf 13208400242012121219110) (lf 138002266177610) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3408225) (lf 765703202024013862) (lf 3408225) (lf 3408225))) (node (node (lf 12013887651) (lf 9150620983040286703660) (lf 12013887651) (lf 12013887651)) (node (lf 58829979639883) (lf 1103503963892465676) (lf 58829979639883) (lf 58829979639883)) (node (lf 2023635) (lf 101164197281800) (lf 2023635) (lf 2023635)) (node (lf 981868290710913048) (lf 108863999901766) (lf 981868290710913048) (lf 981868290710913048)))) (node (node (node (lf 11074117765) (lf 1053947873035026439) (lf 11074117765) (lf 11074117765)) (node (lf 7449600047) (lf 8633995060882726027318) (lf 7449600047) (lf 7449600047)) (node (lf 1098995421161226388) (lf 138001997414432) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3260675) (lf 855785094202769428) (lf 3260675) (lf 3260675))) (node (node (lf 1695879) (lf 8633977029991542095896) (lf 1695879) (lf 1695879)) (node (lf 12953559213) (lf 8634058121173113978952) (lf 12953559213) (lf 12953559213)) (node (lf 140202699612319) (lf 1130512369932877872) (lf 140202699612319) (lf 140202699612319)) (node (lf 3408183) (lf 91265370996768) (lf 3408183) (lf 3408183))) (node (node (lf 6107160603) (lf 112161729380396) (lf 6107160603) (lf 6107160603)) (node (lf 117111747289283) (lf 1103472077786349576) (lf 117111747289283) (lf 117111747289283)) (node (lf 2040009) (lf 666607517547266056) (lf 2040009) (lf 2040009)) (node (lf 3359083) (lf 891803991590617126) (lf 3359083) (lf 3359083))) (node (node (lf 30239321546787) (lf 112163071557696) (lf 30239321546787) (lf 30239321546787)) (node (lf 8634058123378647646346) (lf 1103489670777962516) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 2023543) (lf 8191264170624869285896) (lf 2023543) (lf 2023543)) (node (lf 136348770959400) (lf 891817185730150462) (lf 136348770959400) (lf 136348770959400)))) (node (node (node (lf 40134926016521) (lf 981896874993221639) (lf 40134926016521) (lf 40134926016521)) (node (lf 12953460911) (lf 9371981917422762115126) (lf 12953460911) (lf 12953460911)) (node (lf 66526426865689) (lf 1130507971080994852) (lf 66526426865689) (lf 66526426865689)) (node (lf 3195149) (lf 5905842198) (lf 3195149) (lf 3195149))) (node (node (lf 9731940489) (lf 954857684640038952) (lf 9731940489) (lf 9731940489)) (node (lf 140200686117047) (lf 9371900864724097204300) (lf 140200686117047) (lf 140200686117047)) (node (lf 1585318751787155488) (lf 134705074077790) (lf 1585318751787155488) (lf 1585318751787155488)) (node (lf 3522881) (lf 108857020432416) (lf 3522881) (lf 3522881))) (node (node (lf 990895282450497676) (lf 7822284272944942678060) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 8412670172895966150788) (lf 1130514566271811592) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 137454725906602) (lf 891787497707929608) (lf 137454725906602) (lf 137454725906602)) (node (lf 3449251) (lf 909820589123387434) (lf 3449251) (lf 3449251))) (node (node (lf 1333091880732508196) (lf 116561923440716) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 121509793800333) (lf 138000118136854) (lf 121509793800333) (lf 121509793800333)) (node (lf 2039929) (lf 828747003226963980) (lf 2039929) (lf 2039929)) (lf 1053936880133685292))))) (node (node (node (node (node (lf 155653) (lf 12885426187) (lf 155653) (lf 155653)) (node (lf 7181017131) (lf 136353133035596) (lf 7181017131) (lf 7181017131)) (node (lf 120960037978252) (lf 134703328296982) (lf 120960037978252) (lf 120960037978252)) (node (lf 16712130745) (lf 8191048000041778364428) (lf 16712130745) (lf 16712130745))) (node (node (lf 684626317392527492) (lf 1144026463994478603) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 864788446912544912) (lf 8043681241621995257920) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1794139) (lf 1103492970386636836) (lf 1794139) (lf 1794139)) (node (lf 3211535) (lf 90165859352598) (lf 3211535) (lf 3211535))) (node (node (lf 1543675923) (lf 1116987273641295912) (lf 1543675923) (lf 1543675923)) (node (lf 864796144030826654) (lf 9371927886321861476428) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 7181492323) (lf 1130512370872401982) (lf 7181492323) (lf 7181492323)) (node (lf 3260743) (lf 828753601907441700) (lf 3260743) (lf 3260743))) (node (node (lf 4228128799) (lf 9150449846254446313516) (lf 4228128799) (lf 4228128799)) (node (lf 98531217785703672605851654) (lf 1103503963624030216) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7315742765) (lf 828752500516749320) (lf 7315742765) (lf 7315742765)) (node (lf 3219847) (lf 101166881636400) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1138823) (lf 15436177510) (lf 1138823) (lf 1138823)) (node (lf 24741897609229) (lf 139653278580836) (lf 24741897609229) (lf 24741897609229)) (node (lf 5436465225) (lf 1130500273828397082) (lf 5436465225) (lf 5436465225)) (node (lf 1810621) (lf 101164465651724) (lf 1810621) (lf 1810621))) (node (node (lf 9887797105876965343236) (lf 1144042956669141003) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 105015777091751) (lf 9150539929242110165056) (lf 105015777091751) (lf 105015777091751)) (node (lf 9224371956933029675162) (lf 1130511269750145062) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3244315) (lf 765696601867157530) (lf 3244315) (lf 3244315))) (node (node (lf 14295408773) (lf 1053942375476805672) (lf 14295408773) (lf 14295408773)) (node (lf 1153027620231151800) (lf 9150639019429028773972) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 107598678076771388835266596) (lf 138001863524420) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3424597) (lf 7305793448880598712356) (lf 3424597) (lf 3424597))) (node (node (lf 1335331) (lf 9150539918246993887276) (lf 1335331) (lf 1335331)) (node (lf 48933703852101) (lf 134702523580428) (lf 48933703852101) (lf 48933703852101)) (node (lf 974899) (lf 7305676339897124077576) (lf 974899) (lf 974899)) (node (lf 126452897726475) (lf 104465953325118) (lf 126452897726475) (lf 126452897726475)))) (node (node (node (lf 1409392645) (lf 1026920777309929483) (lf 1409392645) (lf 1409392645)) (node (lf 846773498580074636) (lf 7822320307239519846454) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 51132995625029) (lf 134701314785312) (lf 51132995625029) (lf 51132995625029)) (node (lf 17249067257) (lf 999880487445118996) (lf 17249067257) (lf 17249067257))) (node (node (lf 81605370723245044590002182) (lf 125354526933016) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 136351858475160) (lf 8412634141893413404744) (lf 136351858475160) (lf 136351858475160)) (node (lf 1810637) (lf 1130512369530224682) (lf 1810637) (lf 1810637)) (node (lf 3522857) (lf 84668301574170) (lf 3522857) (lf 3522857))) (node (node (lf 48929945329673) (lf 1053958868151468072) (lf 48929945329673) (lf 48929945329673)) (node (lf 14161633475) (lf 16845283438) (lf 14161633475) (lf 14161633475)) (node (lf 15503777959) (lf 134705073340504) (lf 15503777959) (lf 15503777959)) (node (lf 3375461) (lf 101166210482214) (lf 3375461) (lf 3375461))) (node (node (lf 10773096719422698307588) (lf 105565330604086) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 120410416455883) (lf 137998641578004) (lf 120410416455883) (lf 120410416455883)) (node (lf 1859795) (lf 855758701360300040) (lf 1859795) (lf 1859795)) (node (lf 94560953106443) (lf 999910180299456586) (lf 94560953106443) (lf 94560953106443)))) (node (node (node (lf 1105927) (lf 954873077803057159) (lf 1105927) (lf 1105927)) (node (lf 12819226795) (lf 8634031089679745056822) (lf 12819226795) (lf 12819226795)) (node (lf 135254830104774) (lf 16845045792) (lf 135254830104774) (lf 135254830104774)) (node (lf 3449251) (lf 882786896194338836) (lf 3449251) (lf 3449251))) (node (node (lf 1187857) (lf 9371864807339775852568) (lf 1187857) (lf 1187857)) (node (lf 4362592303) (lf 9150611991234194735176) (lf 4362592303) (lf 4362592303)) (node (lf 6376104017) (lf 138000521347120) (lf 6376104017) (lf 6376104017)) (node (lf 3391803) (lf 108863999754272) (lf 3391803) (lf 3391803))) (node (node (lf 981871590588432522) (lf 128654404042796) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 112713432342661) (lf 1130496974085505032) (lf 112713432342661) (lf 112713432342661)) (node (lf 59930565173291) (lf 101164196741128) (lf 59930565173291) (lf 59930565173291)) (node (lf 3309935) (lf 792726998811541546) (lf 3309935) (lf 3309935))) (node (node (lf 88859811120685952352403462) (lf 128655746220096) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 59928820162635) (lf 134700107235348) (lf 59928820162635) (lf 59928820162635)) (node (lf 8523800631) (lf 999873891449683976) (lf 8523800631) (lf 8523800631)) (node (lf 819749699509993516) (lf 891820484265033796) (lf 819749699509993516) (lf 819749699509993516))))) (node (node (node (node (lf 155659) (lf 13690830859) (lf 155659) (lf 155659)) (node (lf 96218878664867) (lf 126458065109076) (lf 96218878664867) (lf 96218878664867)) (node (lf 6376005711) (lf 16442327062) (lf 6376005711) (lf 6376005711)) (node (lf 2056427) (lf 7305649320498383061004) (lf 2056427) (lf 2056427))) (node (node (lf 900803498022609030) (lf 1117009264881107028) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 12282388643) (lf 9371846814931498893376) (lf 12282388643) (lf 12282388643)) (node (lf 52232909840411) (lf 134701180977188) (lf 52232909840411) (lf 52232909840411)) (node (lf 3326223) (lf 96762929217558) (lf 3326223) (lf 3326223))) (node (node (lf 12013707411) (lf 13422362664) (lf 12013707411) (lf 12013707411)) (node (lf 9371810785588483047582) (lf 9150621000632472748108) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 15369789603) (lf 134702925807678) (lf 15369789603) (lf 15369789603)) (node (lf 3195211) (lf 765702102512386084) (lf 3195211) (lf 3195211))) (node (node (lf 6375596059) (lf 8043681230626878980140) (lf 6375596059) (lf 6375596059)) (node (lf 13893181639) (lf 1103463281961631756) (lf 13893181639) (lf 13893181639)) (node (lf 69826438324327) (lf 738665111585325064) (lf 69826438324327) (lf 69826438324327)) (node (lf 3441021) (lf 855780692129726512) (lf 3441021) (lf 3441021)))) (node (node (node (lf 1204363) (lf 15704612970) (lf 1204363) (lf 1204363)) (node (lf 11068532859376786292772) (lf 136355146301546) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 1728595) (lf 1103489671180615706) (lf 1728595) (lf 1728595)) (node (lf 69826975227967) (lf 891789697402585100) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 112711552868493) (lf 7084324427007554584600) (lf 112711552868493) (lf 112711552868493)) (node (lf 9076653869361651925158) (lf 9150566950839874437184) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1810525) (lf 137999850012710) (lf 1810525) (lf 1810525)) (node (lf 3244321) (lf 765696604954247194) (lf 3244321) (lf 3244321))) (node (node (lf 10256632912558071889926) (lf 981890277923356712) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 4765294659) (lf 9150621008329054142554) (lf 4765294659) (lf 4765294659)) (node (lf 15369543845) (lf 134703462678598) (lf 15369543845) (lf 15369543845)) (node (lf 3359067) (lf 891802892078989348) (lf 3359067) (lf 3359067))) (node (node (lf 11208532131) (lf 8634058105779951190060) (lf 11208532131) (lf 11208532131)) (node (lf 12101460473106039078920) (lf 1130512367516958732) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 13651122103079349665842) (lf 7305703361494888349704) (lf 13651122103079349665842) (lf 13651122103079349665842)) (node (lf 10201653272) (lf 891820490707484740) (lf 10201653272) (lf 10201653272)))) (node (node (node (lf 4630683653) (lf 1144014369970962486) (lf 4630683653) (lf 4630683653)) (node (lf 4228259887) (lf 8633977046484216512566) (lf 4228259887) (lf 4228259887)) (node (lf 102762974726248130400632852) (lf 138000520839200) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 17249018049) (lf 81369766297620) (lf 17249018049) (lf 17249018049))) (node (node (lf 1433745) (lf 139648178307096) (lf 1433745) (lf 1433745)) (node (lf 4228276251) (lf 8043735289215570313288) (lf 4228276251) (lf 4228276251)) (node (lf 8523603999) (lf 134701583630378) (lf 8523603999) (lf 8523603999)) (node (lf 3309867) (lf 101166075904032) (lf 3309867) (lf 3309867))) (node (node (lf 101165338624136) (lf 1117012562409111592) (lf 101165338624136) (lf 101165338624136)) (node (lf 42336097181763) (lf 1130484879457419272) (lf 42336097181763) (lf 42336097181763)) (node (lf 15504023753) (lf 138003608354910) (lf 15504023753) (lf 15504023753)) (node (lf 3506533) (lf 7231979452087373643814) (lf 3506533) (lf 3506533))) (node (node (lf 125905692565637) (lf 119858981978166) (lf 125905692565637) (lf 125905692565637)) (node (lf 129207314784459) (lf 1130493676355878932) (lf 129207314784459) (lf 129207314784459)) (node (lf 2007157) (lf 882780299124572168) (lf 2007157) (lf 2007157)) (node (lf 109960223064104) (lf 122058139484248) (lf 109960223064104) (lf 109960223064104)))) (node (node (node (lf 581639) (lf 981894678989979720) (lf 581639) (lf 581639)) (node (lf 35737416605737) (lf 9150566945342316298294) (lf 35737416605737) (lf 35737416605737)) (node (lf 16510599366) (lf 1130494776941264932) (lf 16510599366) (lf 16510599366)) (node (lf 3178761) (lf 81371243085844) (lf 3178761) (lf 3178761))) (node (node (lf 5435957261) (lf 9371900836136794882072) (lf 5435957261) (lf 5435957261)) (node (lf 4228309039) (lf 9371981927318366765128) (lf 4228309039) (lf 4228309039)) (node (lf 6376005665) (lf 134703463465030) (lf 6376005665) (lf 6376005665)) (node (lf 3522875) (lf 12348932128) (lf 3522875) (lf 3522875))) (node (node (lf 14832328845) (lf 7379517379178834346028) (lf 14832328845) (lf 14832328845)) (node (lf 117111747289221) (lf 1103486371437723656) (lf 117111747289221) (lf 117111747289221)) (node (lf 58830516477995) (lf 999873890375352328) (lf 58830516477995) (lf 58830516477995)) (node (lf 3391859) (lf 101166479163434) (lf 3391859) (lf 3391859))) (node (node (lf 1035927981061849222) (lf 116561655005256) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 42336231399437) (lf 137998642298900) (lf 42336231399437) (lf 42336231399437)) (node (lf 16712130743) (lf 666609716033650700) (lf 16712130743) (lf 16712130743)) (node (lf 954857684640038923) (lf 108859033780294) (lf 954857684640038923) (lf 954857684640038923))))) (node (node (node (node (lf 548883) (lf 14228217940) (lf 548883) (lf 548883)) (node (lf 783720904639398026) (lf 125358956118106) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 7449731147) (lf 138003608223766) (lf 7449731147) (lf 7449731147)) (node (lf 2105595) (lf 7453250294686092181516) (lf 2105595) (lf 2105595))) (node (node (lf 352267) (lf 1026940568519524363) (lf 352267) (lf 352267)) (node (lf 34638307680295) (lf 8486421113790339317824) (lf 34638307680295) (lf 34638307680295)) (node (lf 12765570287955624935450) (lf 1103475378334548006) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3162391) (lf 12348932118) (lf 3162391) (lf 3162391))) (node (node (lf 945853788618653843) (lf 15301640232) (lf 945853788618653843) (lf 945853788618653843)) (node (lf 175926223028272) (lf 9372062994310682837068) (lf 175926223028272) (lf 175926223028272)) (node (lf 15772442819) (lf 1103490773510832196) (lf 15772442819) (lf 15772442819)) (node (lf 3391821) (lf 792723700276658212) (lf 3391821) (lf 3391821))) (node (node (lf 12819095707) (lf 7822338316140471222316) (lf 12819095707) (lf 12819095707)) (node (lf 8486430125394151096454) (lf 134699569905676) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 13503516619794991923246) (lf 7231871349203642138632) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 3359103) (lf 891809488611885104) (lf 3359103) (lf 3359103)))) (node (node (node (lf 1597587) (lf 17046757502) (lf 1597587) (lf 1597587)) (node (lf 97318390292621) (lf 7527136373262611120182) (lf 97318390292621) (lf 97318390292621)) (node (lf 14295916739) (lf 134700509823002) (lf 14295916739) (lf 14295916739)) (node (lf 1720444884563640382) (lf 76971720179724) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 13758734477) (lf 8412490000317058220056) (lf 13758734477) (lf 13758734477)) (node (lf 1107989974220161190) (lf 8634112159970596012096) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 761941) (lf 134701315375142) (lf 761941) (lf 761941)) (node (lf 3162407) (lf 909828290133966874) (lf 3162407) (lf 3162407))) (node (node (lf 18143619768341) (lf 1026930672914726952) (lf 18143619768341) (lf 18143619768341)) (node (lf 6644392003) (lf 9371981942711529554020) (lf 6644392003) (lf 6644392003)) (node (lf 65428391780391) (lf 138002265931850) (lf 65428391780391) (lf 65428391780391)) (node (lf 3539291) (lf 7231889380094826070054) (lf 3539291) (lf 3539291))) (node (node (lf 11476983971) (lf 9150611975841031946284) (lf 11476983971) (lf 11476983971)) (node (lf 110514207752328) (lf 134699570298892) (lf 110514207752328) (lf 110514207752328)) (node (lf 2007219) (lf 882806691161735176) (lf 2007219) (lf 2007219)) (node (lf 900803497418096664) (lf 999906881764573252) (lf 900803497418096664) (lf 900803497418096664)))) (node (node (node (lf 11074084997) (lf 918839886428602432) (lf 11074084997) (lf 11074084997)) (node (lf 7449468971) (lf 8043699250522946633782) (lf 7449468971) (lf 7449468971)) (node (lf 121510330671253) (lf 138001460477984) (lf 121510330671253) (lf 121510330671253)) (node (lf 3219847) (lf 747678907372978196) (lf 3219847) (lf 3219847))) (node (node (lf 1695883) (lf 7527172385566955733016) (lf 1695883) (lf 1695883)) (node (lf 172627486720026) (lf 9150539933640156676168) (lf 172627486720026) (lf 172627486720026)) (node (lf 17114587355) (lf 138000118693930) (lf 17114587355) (lf 17114587355)) (node (lf 3211569) (lf 792724797103849504) (lf 3211569) (lf 3211569))) (node (node (lf 12349284488) (lf 100067101294636) (lf 12349284488) (lf 12349284488)) (node (lf 55531042086981) (lf 1130488177992351752) (lf 55531042086981) (lf 55531042086981)) (node (lf 2040037) (lf 6124985639985762959368) (lf 2040037) (lf 2040037)) (node (lf 3424615) (lf 882796791798988838) (lf 3424615) (lf 3424615))) (node (node (lf 1026915284114751620) (lf 136351656640566) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 8043708269824413548682) (lf 134702523645972) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2040053) (lf 8191246156226359771144) (lf 2040053) (lf 2040053)) (node (lf 126452897726504) (lf 882809985938522174) (lf 126452897726504) (lf 126452897726504)))) (node (node (node (lf 1122313) (lf 1117002668079775816) (lf 1122313) (lf 1122313)) (node (lf 11215908654132681310224) (lf 9371972910223507357750) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 5973385241) (lf 134702523777060) (lf 5973385241) (lf 5973385241)) (node (lf 3293449) (lf 12348293142) (lf 3293449) (lf 3293449))) (node (node (lf 3288604689) (lf 9372062965723380514840) (lf 3288604689) (lf 3288604689)) (node (lf 96114251527134608588390430) (lf 8412670172889455689804) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 1585318752055656528) (lf 16443179088) (lf 1585318752055656528) (lf 1585318752055656528)) (node (lf 3408193) (lf 891820483057057824) (lf 3408193) (lf 3408193))) (node (node (lf 120956615032972) (lf 9371765739143089799212) (lf 120956615032972) (lf 120956615032972)) (node (lf 7822338331541218279556) (lf 1103490769484300296) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 13355929156955920744490) (lf 747672307484590088) (lf 13355929156955920744490) (lf 13355929156955920744490)) (node (lf 3375481) (lf 882798991359115306) (lf 3375481) (lf 3375481))) (node (node (lf 22542605918217) (lf 128656283091016) (lf 22542605918217) (lf 22542605918217)) (node (lf 100344827939109294114897932) (lf 137999715434518) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 2023655) (lf 693631310576697356) (lf 2023655) (lf 2023655)) (node (lf 1026915282100977708) (lf 122052099637328) (lf 1026915282100977708) (lf 1026915282100977708))))) (node (node (node (node (lf 1138821) (lf 15301640203) (lf 1138821) (lf 1138821)) (node (lf 1053937981793255562) (lf 139652607492186) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 13893198023) (lf 1130493676758532122) (lf 13893198023) (lf 13893198023)) (node (lf 2105565) (lf 792710506137124876) (lf 2105565) (lf 2105565))) (node (node (lf 1400971) (lf 1144039658134208523) (lf 1400971) (lf 1400971)) (node (lf 11437512784544503578646) (lf 8043735284817523802176) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 122610245066907) (lf 138001058676774) (lf 122610245066907) (lf 122610245066907)) (node (lf 3326231) (lf 108857020432406) (lf 3326231) (lf 3326231))) (node (node (lf 10268876947) (lf 17046683688) (lf 10268876947) (lf 10268876947)) (node (lf 106115691421873) (lf 8634103163766457532500) (lf 106115691421873) (lf 106115691421873)) (node (lf 59930162520133) (lf 134703328395332) (lf 59930162520133) (lf 59930162520133)) (node (lf 3244369) (lf 999900283352629284) (lf 3244369) (lf 3244369))) (node (node (lf 4362346527) (lf 9150503889449974857772) (lf 4362346527) (lf 4362346527)) (node (lf 40136939708425) (lf 1103473177566429196) (lf 40136939708425) (lf 40136939708425)) (node (lf 2097328) (lf 747672310840082440) (lf 2097328) (lf 2097328)) (node (lf 3473791) (lf 96764405940272) (lf 3473791) (lf 3473791)))) (node (node (node (lf 872488965) (lf 900819990092513334) (lf 872488965) (lf 872488965)) (node (lf 103915460010125) (lf 8486367065097252634678) (lf 103915460010125) (lf 103915460010125)) (node (lf 1728659) (lf 1130525562596212762) (lf 1728659) (lf 1728659)) (node (lf 1153061709118619838) (lf 747678904554274836) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 385035) (lf 109961363914776) (lf 385035) (lf 385035)) (node (lf 136902151184537) (lf 9371999937318829768768) (lf 136902151184537) (lf 136902151184537)) (node (lf 14832853197) (lf 138001058709546) (lf 14832853197) (lf 14832853197)) (node (lf 3309863) (lf 7453340374375221149722) (lf 3309863) (lf 3309863))) (node (node (lf 48930482233367) (lf 1026932871938015272) (lf 48930482233367) (lf 48930482233367)) (node (lf 15235326147) (lf 137997837049864) (lf 15235326147) (lf 15235326147)) (node (lf 13208400238163494748198) (lf 16442392656) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3440993) (lf 828759099599880230) (lf 3440993) (lf 3440993))) (node (node (lf 15235113123) (lf 9371981911925203976236) (lf 15235113123) (lf 15235113123)) (node (lf 99739700883462732043010058) (lf 1130525561656688652) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2023603) (lf 999900281473581064) (lf 2023603) (lf 2023603)) (node (lf 1035911486239457304) (lf 999907981276201030) (lf 1035911486239457304) (lf 1035911486239457304)))) (node (node (node (lf 13221601413) (lf 1116998269764829248) (lf 13221601413) (lf 13221601413)) (node (lf 11879702699) (lf 9150503894947532996662) (lf 11879702699) (lf 11879702699)) (node (lf 9003002017000365523092) (lf 138002265882656) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3285391) (lf 101165002588180) (lf 3285391) (lf 3285391))) (node (node (lf 1433759) (lf 9150485864056349065240) (lf 1433759) (lf 1433759)) (node (lf 1581245) (lf 9150566955237920948296) (lf 1581245) (lf 1581245)) (node (lf 17114587343) (lf 1130514568956166192) (lf 17114587343) (lf 17114587343)) (node (lf 3424567) (lf 891806189405683744) (lf 3424567) (lf 3424567))) (node (node (lf 6107127827) (lf 116559775957036) (lf 6107127827) (lf 6107127827)) (node (lf 125907840311491) (lf 1130493675550572552) (lf 125907840311491) (lf 125907840311491)) (node (lf 136354878750920) (lf 8191020976244990836744) (lf 136354878750920) (lf 136354878750920)) (node (lf 3391851) (lf 91265371340838) (lf 3391851) (lf 3391851))) (node (node (lf 30239724216359) (lf 116561118134336) (lf 30239724216359) (lf 30239724216359)) (node (lf 8634058124478159274122) (lf 1130512368053829652) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 8523817079) (lf 74772696924168) (lf 8523817079) (lf 8523817079)) (node (lf 139646432772107) (lf 104459510874174) (lf 139646432772107) (lf 139646432772107)))) (node (node (node (lf 40134926082057) (lf 981896874993221643) (lf 40134926082057) (lf 40134926082057)) (node (lf 106114751766673) (lf 9371999931821271629878) (lf 106114751766673) (lf 106114751766673)) (node (lf 8120901705) (lf 1103489671851704356) (lf 8120901705) (lf 8120901705)) (node (lf 3244301) (lf 122052099178518) (lf 3244301) (lf 3244301))) (node (node (lf 11879456909) (lf 981879282806915112) (lf 11879456909) (lf 11879456909)) (node (lf 140200686117039) (lf 8412697194487219961932) (lf 140200686117039) (lf 140200686117039)) (node (lf 1585317652275527712) (lf 138003608961118) (lf 1585317652275527712) (lf 1585317652275527712)) (node (lf 3547567) (lf 108857557303328) (lf 3547567) (lf 3547567))) (node (node (lf 120958896734348) (lf 8043645201829859950636) (lf 120958896734348) (lf 120958896734348)) (node (lf 8412670172896167501956) (lf 134699301863432) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 137454725709994) (lf 74772159660040) (lf 137454725709994) (lf 137454725709994)) (node (lf 3473785) (lf 93464394596394) (lf 3473785) (lf 3473785))) (node (node (lf 1333088032240467976) (lf 119860458373196) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 120960038027460) (lf 138000520839190) (lf 120960038027460) (lf 120960038027460)) (node (lf 1693419988264583256) (lf 7010456379322219577356) (lf 1693419988264583256) (lf 1693419988264583256)) (lf 1116987274916986924))))) (node (node (node (node (node (lf 286725) (lf 12886040640) (lf 286725) (lf 286725)) (node (lf 7181033515) (lf 139651667968076) (lf 7181033515) (lf 7181033515)) (node (lf 1695823) (lf 138001863180310) (lf 1695823) (lf 1695823)) (node (lf 17249018041) (lf 693631315811188748) (lf 17249018041) (lf 17249018041))) (node (node (lf 7379382255801213173892) (lf 981901273039798283) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 450611) (lf 8412616123096857378880) (lf 450611) (lf 450611)) (node (lf 52233044189259) (lf 1130514568150859812) (lf 52233044189259) (lf 52233044189259)) (node (lf 3244303) (lf 91265370996758) (lf 3244303) (lf 3244303))) (node (node (lf 1812127763) (lf 1144008871808172072) (lf 1812127763) (lf 1812127763)) (node (lf 1144019871287656622) (lf 8634103159368411021388) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 15504023779) (lf 1130514569895690302) (lf 15504023779) (lf 15504023779)) (node (lf 3293511) (lf 7305658340891777351716) (lf 3293511) (lf 3293511))) (node (node (lf 6375612447) (lf 9371810775139363586092) (lf 6375612447) (lf 6375612447)) (node (lf 12027736546106405347334) (lf 1130525561388253192) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 7315693645) (lf 7231862342004387381256) (lf 7315693645) (lf 7315693645)) (node (lf 3375485) (lf 999900284157935664) (lf 3375485) (lf 3375485)))) (node (node (node (lf 1204359) (lf 15704342535) (lf 1204359) (lf 1204359)) (node (lf 26941055082509) (lf 128658296356966) (lf 26941055082509) (lf 26941055082509)) (node (lf 5436448841) (lf 134702523695130) (lf 5436448841) (lf 5436448841)) (node (lf 1153058959936684220) (lf 101164465717260) (lf 1153058959936684220) (lf 1153058959936684220))) (node (node (lf 81000834017446539126980612) (lf 1144050653854679160) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 135802505339063) (lf 9371900858127027437632) (lf 135802505339063) (lf 135802505339063)) (node (lf 9224371956933029609626) (lf 1130512369261789222) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3277083) (lf 738675007189975066) (lf 3277083) (lf 3277083))) (node (node (lf 954846693886673028) (lf 1144014369366392872) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1153027620231151792) (lf 9371999948313946046548) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 13134604257418382180388) (lf 1130514570432561222) (lf 13134604257418382180388) (lf 13134604257418382180388)) (node (lf 3473749) (lf 882795692287361060) (lf 3473749) (lf 3473749))) (node (node (lf 2617548835) (lf 9371900847131911159852) (lf 2617548835) (lf 2617548835)) (node (lf 44535120437257) (lf 1130507969470382092) (lf 44535120437257) (lf 44535120437257)) (node (lf 811091) (lf 765686709349597192) (lf 811091) (lf 811091)) (node (lf 83571943735320) (lf 104465953390654) (lf 83571943735320) (lf 83571943735320)))) (node (node (node (lf 2483134469) (lf 1035927978913873974) (lf 2483134469) (lf 2483134469)) (node (lf 1433647) (lf 8043681236124437119030) (lf 1433647) (lf 1433647)) (node (lf 46734814781461) (lf 137999849668640) (lf 46734814781461) (lf 46734814781461)) (node (lf 2105599) (lf 101165002129428) (lf 2105599) (lf 2105599))) (node (node (lf 1187979) (lf 126454038577176) (lf 1187979) (lf 1187979)) (node (lf 1116998273120780440) (lf 8633995070778330677320) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 1826911) (lf 1130514568553513002) (lf 1826911) (lf 1826911)) (node (lf 3162411) (lf 84669778034714) (lf 3162411) (lf 3162411))) (node (node (lf 48930482233353) (lf 1117009263874179112) (lf 48930482233353) (lf 48930482233353)) (node (lf 15235375299) (lf 1103458883646619656) (lf 15235375299) (lf 15235375299)) (node (lf 1108012517094375590) (lf 138003608223832) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3391845) (lf 101166210547750) (lf 3391845) (lf 3391845))) (node (node (lf 88255274378863047984037892) (lf 109963377180726) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 129206509478091) (lf 134700106776596) (lf 129206509478091) (lf 129206509478091)) (node (lf 1859763) (lf 855758701897170952) (lf 1859763) (lf 1859763)) (node (lf 94567328481320) (lf 12348751952) (lf 94567328481320) (lf 94567328481320)))) (node (node (node (lf 73735) (lf 954873081225707592) (lf 73735) (lf 73735)) (node (lf 12819226791) (lf 9150539923744552026166) (lf 12819226791) (lf 12819226791)) (node (lf 14899888326) (lf 138003608223776) (lf 14899888326) (lf 14899888326)) (node (lf 3514795) (lf 891794095449096212) (lf 3514795) (lf 3514795))) (node (node (lf 1140957193) (lf 8412670144302153367576) (lf 1140957193) (lf 1140957193)) (node (lf 8523358271) (lf 9371972920119112007752) (lf 8523358271) (lf 8523358271)) (node (lf 6376103969) (lf 134702926594110) (lf 6376103969) (lf 6376103969)) (node (lf 3440955) (lf 12348686368) (lf 3440955) (lf 3440955))) (node (node (lf 10403094669) (lf 136350985551916) (lf 10403094669) (lf 10403094669)) (node (lf 125908377215173) (lf 1130500272620437512) (lf 125908377215173) (lf 125908377215173)) (node (lf 59930564976683) (lf 891787497707847688) (lf 59930564976683) (lf 59930564976683)) (node (lf 3342703) (lf 855785095679164458) (lf 3342703) (lf 3342703))) (node (node (lf 127005875298467) (lf 136352327729216) (lf 127005875298467) (lf 127005875298467)) (node (lf 44535388921869) (lf 137998642118676) (lf 44535388921869) (lf 44535388921869)) (node (lf 7986798647) (lf 666609712812425228) (lf 7986798647) (lf 7986798647)) (node (lf 900814492534374444) (lf 909834882237677636) (lf 900814492534374444) (lf 900814492534374444))))) (node (node (node (node (lf 286731) (lf 13691347020) (lf 286731) (lf 286731)) (node (lf 129204361732267) (lf 128657088397396) (lf 129204361732267) (lf 129204361732267)) (node (lf 7449747535) (lf 16844980246) (lf 7449747535) (lf 7449747535)) (node (lf 2056411) (lf 738667310608580620) (lf 2056411) (lf 2056411))) (node (node (lf 1138699) (lf 1144030862645379156) (lf 1138699) (lf 1138699)) (node (lf 12282388627) (lf 7822338327135587500096) (lf 12282388627) (lf 12282388627)) (node (lf 50033349713947) (lf 1130525563267301412) (lf 50033349713947) (lf 50033349713947)) (node (lf 3178773) (lf 104465953177622) (lf 3178773) (lf 3178773))) (node (node (lf 14161191059) (lf 13690830888) (lf 14161191059) (lf 14161191059)) (node (lf 1144019320927797406) (lf 9371981929517390020684) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 15772475619) (lf 138001460691006) (lf 15772475619) (lf 15772475619)) (node (lf 3260747) (lf 828759099465662500) (lf 3260747) (lf 3260747))) (node (node (lf 4228112407) (lf 8633977040986658373676) (lf 4228112407) (lf 4228112407)) (node (lf 15503794375) (lf 134699569823756) (lf 15503794375) (lf 15503794375)) (node (lf 61030076833871) (lf 6494001586253917896712) (lf 61030076833871) (lf 61030076833871)) (node (lf 3473789) (lf 7305793455477668479024) (lf 3473789) (lf 3473789)))) (node (node (node (lf 1335435) (lf 16644104312) (lf 1335435) (lf 1335435)) (node (lf 11068532857727317475340) (lf 139653681234026) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 6107603027) (lf 1130511268944838682) (lf 6107603027) (lf 6107603027)) (node (lf 69826975096895) (lf 891789697939456012) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 11610988677) (lf 7379472332187444281368) (lf 11610988677) (lf 11610988677)) (node (lf 1107989974287311026) (lf 9371927879724791709760) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 761947) (lf 134701315194918) (lf 761947) (lf 761947)) (node (lf 3277089) (lf 8191120065332397817882) (lf 3277089) (lf 3277089))) (node (node (lf 10256632915856673923078) (lf 1026926274868150312) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 5033730115) (lf 9371981937213971415130) (lf 5033730115) (lf 5033730115)) (node (lf 1099004218327990436) (lf 1130525565549002822) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3391835) (lf 90165859713060) (lf 3391835) (lf 3391835))) (node (node (lf 11476967587) (lf 9150566939844758159404) (lf 11476967587) (lf 11476967587)) (node (lf 13490512069) (lf 909804098395127820) (lf 13490512069) (lf 13490512069)) (node (lf 2023669) (lf 792708306576998408) (lf 2023669) (lf 2023669)) (node (lf 10201686040) (lf 909834889216999492) (lf 10201686040) (lf 10201686040)))) (node (node (node (lf 4630814725) (lf 1144014369366392843) (lf 4630814725) (lf 4630814725)) (node (lf 7449485359) (lf 9150485880549023481910) (lf 7449485359) (lf 7449485359)) (node (lf 102762974726246480931749908) (lf 16443179040) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 2105537) (lf 999880487445200916) (lf 2105537) (lf 2105537))) (node (node (lf 1695889) (lf 7379562404179991855128) (lf 1695889) (lf 1695889)) (node (lf 4228210715) (lf 8412670170690432434248) (lf 4228210715) (lf 4228210715)) (node (lf 69825364451359) (lf 138000118513706) (lf 69825364451359) (lf 69825364451359)) (node (lf 3391789) (lf 891802890870751264) (lf 3391789) (lf 3391789))) (node (node (lf 10268868744) (lf 1144034160575987752) (lf 10268868744) (lf 10268868744)) (node (lf 46734412161093) (lf 134699301388296) (lf 46734412161093) (lf 46734412161093)) (node (lf 2040039) (lf 630578720528236552) (lf 2040039) (lf 2040039)) (node (lf 3539301) (lf 855775194034716710) (lf 3539301) (lf 3539301))) (node (node (lf 94569074278532) (lf 125356540198966) (lf 94569074278532) (lf 94569074278532)) (node (lf 120410416439491) (lf 1103473178103300116) (lf 120410416439491) (lf 120410416439491)) (node (lf 991349) (lf 882780299661443080) (lf 991349) (lf 991349)) (node (lf 112159246352424) (lf 12348932184) (lf 112159246352424) (lf 112159246352424)))) (node (node (node (lf 1122439) (lf 1035937874518523976) (lf 1122439) (lf 1122439)) (node (lf 91880723694654925561987088) (lf 9371927874227233570870) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 135254830104774) (lf 1103475378200330276) (lf 135254830104774) (lf 135254830104774)) (node (lf 3211529) (lf 855768595756695574) (lf 3211529) (lf 3211529))) (node (node (lf 2214731785) (lf 9371927857734559154200) (lf 2214731785) (lf 2214731785)) (node (lf 8523341879) (lf 9150639012831959007304) (lf 8523341879) (lf 8523341879)) (node (lf 6241853473) (lf 138001998348358) (lf 6241853473) (lf 6241853473)) (node (lf 3277119) (lf 104458973855776) (lf 3277119) (lf 3277119))) (node (node (lf 12684796045) (lf 7527091331768779194412) (lf 12684796045) (lf 12684796045)) (node (lf 125907840311429) (lf 1130507969201946632) (lf 125907840311429) (lf 125907840311429)) (node (lf 13355938164705535475786) (lf 693629115311538184) (lf 13355938164705535475786) (lf 13355938164705535475786)) (node (lf 3424627) (lf 7453340383171314171946) (lf 3424627) (lf 3424627))) (node (node (lf 1035927981531652230) (lf 119860189937736) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 44535388872717) (lf 137999044263958) (lf 44535388872717) (lf 44535388872717)) (node (lf 17114783975) (lf 666609716570521612) (lf 17114783975) (lf 17114783975)) (node (lf 954857688331354156) (lf 999907975236354118) (lf 954857688331354156) (lf 954857688331354156))))) (node (node (node (node (lf 548899) (lf 14630838362) (lf 548899) (lf 548899)) (node (lf 8633859947400709554314) (lf 126458467762266) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 6375989319) (lf 16845226006) (lf 6375989319) (lf 6375989319)) (node (lf 2056413) (lf 765688908372852748) (lf 2056413) (lf 2056413))) (node (node (lf 614411) (lf 1026940571136852058) (lf 614411) (lf 614411)) (node (lf 34638307581975) (lf 8633995066380284166208) (lf 34638307581975) (lf 34638307581975)) (node (lf 12765561280206010400794) (lf 1130496976098770982) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3227927) (lf 104458973855766) (lf 3227927) (lf 3227927))) (node (node (lf 1220629) (lf 15435874344) (lf 1220629) (lf 1220629)) (node (lf 175926223028256) (lf 8412697198885266473044) (lf 175926223028256) (lf 175926223028256)) (node (lf 15772442787) (lf 1130512371275055172) (lf 15772442787) (lf 15772442787)) (node (lf 3457357) (lf 855785095276511268) (lf 3457357) (lf 3457357))) (node (node (lf 14966579355) (lf 8043699245025388494892) (lf 14966579355) (lf 14966579355)) (node (lf 1646665) (lf 137998104789004) (lf 1646665) (lf 1646665)) (node (lf 13503584176538449985582) (lf 7305658325498614562824) (lf 13503584176538449985582) (lf 13503584176538449985582)) (node (lf 3383707) (lf 891809489148756016) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1597603) (lf 17046683659) (lf 1597603) (lf 1597603)) (node (lf 95119232770189) (lf 7822284278442500816950) (lf 95119232770189) (lf 95119232770189)) (node (lf 14295916691) (lf 137999044706330) (lf 14295916691) (lf 14295916691)) (node (lf 1720444884563509310) (lf 999876089399148556) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 7527046280383705464964) (lf 9371720692151699734552) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 106115288719513) (lf 9150620994035402981440) (lf 106115288719513) (lf 106115288719513)) (node (lf 761933) (lf 137999850258470) (lf 761933) (lf 761933)) (node (lf 3211559) (lf 101165405241370) (lf 3211559) (lf 3211559))) (node (node (lf 13745439023113) (lf 1053952271081603112) (lf 13745439023113) (lf 13745439023113)) (node (lf 13356277955) (lf 9150639028225121796196) (lf 13356277955) (lf 13356277955)) (node (lf 61029808136231) (lf 138002265997386) (lf 61029808136231) (lf 61029808136231)) (node (lf 3277151) (lf 7453250308979743342630) (lf 3277151) (lf 3277151))) (node (node (lf 12013854883) (lf 9371972904725949218860) (lf 12013854883) (lf 12013854883)) (node (lf 1663051) (lf 137998105182220) (lf 1663051) (lf 1663051)) (node (lf 2056439) (lf 891813890416492552) (lf 2056439) (lf 2056439)) (node (lf 918817895927611416) (lf 107764488454212) (lf 918817895927611416) (lf 918817895927611416)))) (node (node (node (lf 13221568645) (lf 954868683179196480) (lf 13221568645) (lf 13221568645)) (node (lf 4228243495) (lf 8412634131997808754742) (lf 4228243495) (lf 4228243495)) (node (lf 1098999269653364932) (lf 134703328296992) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 3227907) (lf 765693306419363860) (lf 3227907) (lf 3227907))) (node (node (lf 1302663) (lf 7822320290746845429784) (lf 1302663) (lf 1302663)) (node (lf 172627486654490) (lf 9371900862525073948744) (lf 172627486654490) (lf 172627486654490)) (node (lf 14967070879) (lf 138001058758704) (lf 14967070879) (lf 14967070879)) (node (lf 3260721) (lf 101166210138144) (lf 3260721) (lf 3260721))) (node (node (lf 101165338624136) (lf 105564659515436) (lf 101165338624136) (lf 101165338624136)) (node (lf 112713432342723) (lf 134699301470216) (lf 112713432342723) (lf 112713432342723)) (node (lf 1876169) (lf 828743704423596040) (lf 1876169) (lf 1876169)) (node (lf 3457383) (lf 882796792335859750) (lf 3457383) (lf 3457383))) (node (node (lf 125355869642884) (lf 139650191573046) (lf 125355869642884) (lf 125355869642884)) (node (lf 8634004080183119200394) (lf 138001058529300) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 2007269) (lf 891787500392595464) (lf 2007269) (lf 2007269)) (node (lf 126450682626059) (lf 882809986475393086) (lf 126450682626059) (lf 126450682626059)))) (node (node (node (lf 22541666230281) (lf 1144024265575612488) (lf 22541666230281) (lf 22541666230281)) (node (lf 106114751783085) (lf 8634112154473037873206) (lf 106114751783085) (lf 106114751783085)) (node (lf 66526426865737) (lf 138001058660388) (lf 66526426865737) (lf 66526426865737)) (node (lf 3326217) (lf 108856349032470) (lf 3326217) (lf 3326217))) (node (node (lf 5436088337) (lf 11543085096) (lf 5436088337) (lf 5436088337)) (node (lf 106115691372719) (lf 8486457149184428113996) (lf 106115691372719) (lf 106115691372719)) (node (lf 1585318752055656480) (lf 16845832272) (lf 1585318752055656480) (lf 1585318752055656480)) (node (lf 3440961) (lf 107757508788256) (lf 3440961) (lf 3440961))) (node (node (lf 120958896783508) (lf 7379562415175108132908) (lf 120958896783508) (lf 120958896783508)) (node (lf 8412634141899923931268) (lf 1130512367248523272) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 129207851638955) (lf 792708304429383688) (lf 129207851638955) (lf 129207851638955)) (node (lf 3408249) (lf 891806190077001770) (lf 3408249) (lf 3408249))) (node (node (lf 26940786663433) (lf 136352864600136) (lf 26940786663433) (lf 26940786663433)) (node (lf 121509793849541) (lf 134701314785302) (lf 121509793849541) (lf 121509793849541)) (node (lf 16577781943) (lf 6125012663782550487052) (lf 16577781943) (lf 16577781943)) (node (lf 1026915282369413164) (lf 7382696016) (lf 1026915282369413164) (lf 1026915282369413164))))) (node (node (node (node (lf 1204357) (lf 15435874311) (lf 1204357) (lf 1204357)) (node (lf 1417261) (lf 126459138850916) (lf 1417261) (lf 1417261)) (node (lf 14966972619) (lf 1103473178505953306) (lf 14966972619) (lf 14966972619)) (node (lf 2105533) (lf 855785093665898508) (lf 2105533) (lf 2105533))) (node (node (lf 1663115) (lf 1117019160485757030) (lf 1663115) (lf 1663115)) (node (lf 11437512784544503480342) (lf 8412670166292385923136) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 122610245001371) (lf 1103486373450989606) (lf 122610245001371) (lf 122610245001371)) (node (lf 3424537) (lf 108857557303318) (lf 3424537) (lf 3424537))) (node (node (lf 14295408787) (lf 864791188308672552) (lf 14295408787) (lf 14295408787)) (node (lf 106115691389105) (lf 9150611997831264501844) (lf 106115691389105) (lf 106115691389105)) (node (lf 13134604257418382426180) (lf 138001863278660) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3342673) (lf 101166076510244) (lf 3342673) (lf 3342673))) (node (node (lf 4362346521) (lf 9371864818334892130348) (lf 4362346521) (lf 4362346521)) (node (lf 48933703852103) (lf 1130494775330652172) (lf 48933703852103) (lf 48933703852103)) (node (lf 974965) (lf 8191102041038283653128) (lf 974965) (lf 974965)) (node (lf 3506559) (lf 882809992917844030) (lf 3506559) (lf 3506559)))) (node (node (node (lf 1409359877) (lf 918834384642424839) (lf 1409359877) (lf 1409359877)) (node (lf 846773498580123812) (lf 8633941017687197483062) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 14698569923) (lf 137999044952090) (lf 14698569923) (lf 14698569923)) (node (lf 9445881521099733975230) (lf 101165002047508) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 647179) (lf 112160387203096) (lf 647179) (lf 647179)) (node (lf 105565532897432) (lf 9372062987713613070400) (lf 105565532897432) (lf 105565532897432)) (node (lf 1810651) (lf 1130507971483648042) (lf 1810651) (lf 1810651)) (node (lf 3408169) (lf 855768597501820954) (lf 3408169) (lf 3408169))) (node (node (lf 48929945346057) (lf 981901273039798312) (lf 48929945346057) (lf 48929945346057)) (node (lf 13624729795) (lf 138000118751274) (lf 13624729795) (lf 13624729795)) (node (lf 15504007367) (lf 138003608223824) (lf 15504007367) (lf 15504007367)) (node (lf 3490145) (lf 7305703377987562766374) (lf 3490145) (lf 3490145))) (node (node (lf 8338730055520019054755) (lf 9150638997438796218412) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 99740291179273090748661770) (lf 134699570544652) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2056419) (lf 101164197462024) (lf 2056419) (lf 2056419)) (node (lf 1116976279532273688) (lf 108864000081990) (lf 1116976279532273688) (lf 1116976279532273688)))) (node (node (node (lf 11074183301) (lf 1144019867529101376) (lf 11074183301) (lf 11074183301)) (node (lf 11879702695) (lf 9371864823832450269238) (lf 11879702695) (lf 11879702695)) (node (lf 1098999269653250196) (lf 16442327072) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 3318163) (lf 855765298430066708) (lf 3318163) (lf 3318163))) (node (node (lf 1695903) (lf 9371846792941266337816) (lf 1695903) (lf 1695903)) (node (lf 1548461) (lf 9371927884122838220872) (lf 1548461) (lf 1548461)) (node (lf 17114587295) (lf 138000521101360) (lf 17114587295) (lf 17114587295)) (node (lf 3473719) (lf 93464394285088) (lf 3473719) (lf 3473719))) (node (node (lf 10404368998033136959498) (lf 119858310889516) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 125908377182403) (lf 1103473177297993736) (lf 125908377182403) (lf 125908377182403)) (node (lf 1925227) (lf 74768938352648) (lf 1925227) (lf 1925227)) (node (lf 3441003) (lf 999890383050309670) (lf 3441003) (lf 3441003))) (node (node (lf 56628540153895) (lf 119859653066816) (lf 56628540153895) (lf 56628540153895)) (node (lf 1679437) (lf 1130514567077117972) (lf 1679437) (lf 1679437)) (node (lf 8121147495) (lf 74774173319176) (lf 8121147495) (lf 8121147495)) (node (lf 11543830572) (lf 999903577189777470) (lf 11543830572) (lf 11543830572)))) (node (node (node (lf 79790579942186610048679940) (lf 1026932874555457612) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 12953460909) (lf 9372062982216054931510) (lf 12953460909) (lf 12953460909)) (node (lf 5973286937) (lf 1130511269615927332) (lf 5973286937) (lf 5973286937)) (node (lf 3260685) (lf 101166075904022) (lf 3260685) (lf 3260685))) (node (node (lf 11879456905) (lf 1026915279751708712) (lf 11879456905) (lf 11879456905)) (node (lf 140200686117023) (lf 8486484170782192386124) (lf 140200686117023) (lf 140200686117023)) (node (lf 1859683) (lf 16443179118) (lf 1859683) (lf 1859683)) (node (lf 3162439) (lf 5906235424) (lf 3162439) (lf 3162439))) (node (node (lf 1302559) (lf 8412580083304722071596) (lf 1302559) (lf 1302559)) (node (lf 1630279) (lf 137997836746760) (lf 1630279) (lf 1630279)) (node (lf 1126029114627145898) (lf 74772696530952) (lf 1126029114627145898) (lf 1126029114627145898)) (node (lf 3506553) (lf 999892582073565226) (lf 3506553) (lf 3506553))) (node (node (lf 1333091880732508168) (lf 125358016593996) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 112713499443340) (lf 16443179030) (lf 112713499443340) (lf 112713499443340)) (node (lf 206716307161204) (lf 7305604284502109274124) (lf 206716307161204) (lf 206716307161204)) (lf 12214919222))))) (node (node (node (node (node (lf 548869) (lf 13422878792) (lf 548869) (lf 548869)) (node (lf 7181000739) (lf 119860995244116) (lf 7181000739) (lf 7181000739)) (node (lf 5436465227) (lf 138001997414422) (lf 5436465227) (lf 5436465227)) (node (lf 1153058410315284664) (lf 765688905285763084) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 900799099506311300) (lf 1026937272333533268) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 3691405331) (lf 8486403099391829803072) (lf 3691405331) (lf 3691405331)) (node (lf 51133398212635) (lf 134701180911652) (lf 51133398212635) (lf 51133398212635)) (node (lf 3260687) (lf 909820588183601174) (lf 3260687) (lf 3260687))) (node (node (lf 5570256915) (lf 12214255656) (lf 5570256915) (lf 5570256915)) (node (lf 1144019871287656606) (lf 9150611993433217990732) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 15772459235) (lf 134702925742142) (lf 15772459235) (lf 15772459235)) (node (lf 3342663) (lf 747687703466000420) (lf 3342663) (lf 3342663))) (node (node (lf 2080595991) (lf 7527172396562072010796) (lf 2080595991) (lf 2080595991)) (node (lf 12027736546106338197510) (lf 134699302109192) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7315693613) (lf 7305649318299359805448) (lf 7315693613) (lf 7315693613)) (node (lf 3391869) (lf 101166881816624) (lf 3391869) (lf 3391869)))) (node (node (node (lf 1335431) (lf 15704580202) (lf 1335431) (lf 1335431)) (node (lf 59926672416805) (lf 136354877866086) (lf 59926672416805) (lf 59926672416805)) (node (lf 5436416017) (lf 138001058578458) (lf 5436416017) (lf 5436416017)) (node (lf 2089087) (lf 7453340366678639755276) (lf 2089087) (lf 2089087))) (node (node (lf 11611021453) (lf 10200875032) (lf 11611021453) (lf 11611021453)) (node (lf 105015642841255) (lf 8412697187890150195264) (lf 105015642841255) (lf 105015642841255)) (node (lf 9224362949183415074970) (lf 1130514568285077542) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3178785) (lf 7453250302382673575962) (lf 3178785) (lf 3178785))) (node (node (lf 84022336846697872777953286) (lf 918839882200645672) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1153027620096901296) (lf 9372062998708729348180) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 15369789637) (lf 134703462613062) (lf 15369789637) (lf 15369789637)) (node (lf 3490133) (lf 882795692824231972) (lf 3490133) (lf 3490133))) (node (node (lf 2885984291) (lf 8412697176895033917484) (lf 2885984291) (lf 2885984291)) (node (lf 48933166948361) (lf 1103489670241091596) (lf 48933166948361) (lf 48933166948361)) (node (lf 811059) (lf 828759097586614280) (lf 811059) (lf 811059)) (node (lf 83565568262155) (lf 999903583229689918) (lf 83565568262155) (lf 83565568262155)))) (node (node (node (lf 4630618117) (lf 1116992772206690358) (lf 4630618117) (lf 4630618117)) (node (lf 3288719403) (lf 8412616117599299239990) (lf 3288719403) (lf 3288719403)) (node (lf 48933972254741) (lf 134701583253536) (lf 48933972254741) (lf 48933972254741)) (node (lf 17249067201) (lf 891794094777696276) (lf 17249067201) (lf 17249067201))) (node (node (lf 1187975) (lf 128653061865496) (lf 1187975) (lf 1187975)) (node (lf 136352328261784) (lf 9150503904843137646664) (lf 136352328261784) (lf 136352328261784)) (node (lf 8523604059) (lf 134701583564842) (lf 8523604059) (lf 8523604059)) (node (lf 3195179) (lf 747687700647411744) (lf 3195179) (lf 3195179))) (node (node (lf 10330573015638421438472) (lf 1144030862041055272) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 8338874188302428700867) (lf 1130480481410842632) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1892581) (lf 16442572888) (lf 1892581) (lf 1892581)) (node (lf 3424613) (lf 999900283486847014) (lf 3424613) (lf 3424613))) (node (node (lf 10773348921001831055364) (lf 112162400469046) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 120410282221763) (lf 137998641659924) (lf 120410282221763) (lf 120410282221763)) (node (lf 1728691) (lf 8191210127429340741640) (lf 1728691) (lf 1728691)) (node (lf 1105960) (lf 122058139484240) (lf 1105960) (lf 1105960)))) (node (node (node (lf 188423) (lf 954873077803057163) (lf 188423) (lf 188423)) (node (lf 855780697969082534) (lf 9371900852629469298742) (lf 855780697969082534) (lf 855780697969082534)) (node (lf 16510599378) (lf 16845226016) (lf 16510599378) (lf 16510599378)) (node (lf 3547567) (lf 909808493958610964) (lf 3547567) (lf 3547567))) (node (node (lf 2214731789) (lf 8634031073187070640152) (lf 2214731789) (lf 2214731789)) (node (lf 35738356211759) (lf 8634112164368642523208) (lf 35738356211759) (lf 35738356211759)) (node (lf 6376071249) (lf 138001461477438) (lf 6376071249) (lf 6376071249)) (node (lf 3473723) (lf 12348751904) (lf 3473723) (lf 3473723))) (node (node (lf 12684845205) (lf 139649520484396) (lf 12684845205) (lf 12684845205)) (node (lf 117111478853765) (lf 134702523547656) (lf 117111478853765) (lf 117111478853765)) (node (lf 61030076801099) (lf 74772159578120) (lf 61030076801099) (lf 61030076801099)) (node (lf 3482023) (lf 101166478983210) (lf 3482023) (lf 3482023))) (node (node (lf 819750800901554310) (lf 139650862661696) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 51132458688581) (lf 1130525562193559572) (lf 51132458688581) (lf 51132458688581)) (node (lf 17114800375) (lf 7231790286609372577804) (lf 17114800375) (lf 17114800375)) (node (lf 900814488306286603) (lf 107758045757508) (lf 900814488306286603) (lf 900814488306286603))))) (node (node (node (node (lf 548875) (lf 14228185172) (lf 548875) (lf 548875)) (node (lf 129204227498147) (lf 136353669906516) (lf 129204227498147) (lf 129204227498147)) (node (lf 5302214727) (lf 16442392598) (lf 5302214727) (lf 5302214727)) (node (lf 893021) (lf 7453232280287582666764) (lf 893021) (lf 893021))) (node (node (lf 106507) (lf 1144030862041055243) (lf 106507) (lf 106507)) (node (lf 100067571941522) (lf 8043699256020504772672) (lf 100067571941522) (lf 100067571941522)) (node (lf 12765570287955625001034) (lf 134701181157412) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3195157) (lf 12348751894) (lf 3195157) (lf 3195157))) (node (node (lf 12013756563) (lf 14227767336) (lf 12013756563) (lf 12013756563)) (node (lf 1581121) (lf 9150639015030982262860) (lf 1581121) (lf 1581121)) (node (lf 15504007363) (lf 1130525565012131902) (lf 15504007363) (lf 15504007363)) (node (lf 3293515) (lf 7305703376888051138596) (lf 3293515) (lf 3293515))) (node (node (lf 6375596055) (lf 9150485875051465343020) (lf 6375596055) (lf 6375596055)) (node (lf 15503777987) (lf 137998104707084) (lf 15503777987) (lf 15503777987)) (node (lf 69826438291535) (lf 828753600028393480) (lf 69826438291535) (lf 69826438291535)) (node (lf 3506557) (lf 882802289357127728) (lf 3506557) (lf 3506557)))) (node (node (node (lf 1597579) (lf 16643981323) (lf 1597579) (lf 1597579)) (node (lf 11068532859376786243596) (lf 139654620758136) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 1745107) (lf 1130512368456482842) (lf 1745107) (lf 1745107)) (node (lf 69826438225983) (lf 8191264172823892541452) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 13758472325) (lf 7527046284777389129752) (lf 13758472325) (lf 13758472325)) (node (lf 1107986675685277862) (lf 8634103152771341254720) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 6241869909) (lf 137999850078246) (lf 6241869909) (lf 6241869909)) (node (lf 3195173) (lf 828759098794573850) (lf 3195173) (lf 3195173))) (node (node (lf 10256632915856606773254) (lf 918844280247222312) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 5033746499) (lf 9371999951612480929882) (lf 5033746499) (lf 5033746499)) (node (lf 1892455) (lf 138001997742150) (lf 1892455) (lf 1892455)) (node (lf 3440987) (lf 999889283538681892) (lf 3440987) (lf 3440987))) (node (node (lf 12013838499) (lf 9371927868729675431980) (lf 12013838499) (lf 12013838499)) (node (lf 13490512009) (lf 1103492968776024076) (lf 13490512009) (lf 13490512009)) (node (lf 2007267) (lf 792708307113869320) (lf 2007267) (lf 2007267)) (node (lf 819738704125280280) (lf 107764488208452) (lf 819738704125280280) (lf 819738704125280280)))) (node (node (node (lf 9463472261) (lf 900825487650652224) (lf 9463472261) (lf 9463472261)) (node (lf 3154468903) (lf 9371846809433940754486) (lf 3154468903) (lf 3154468903)) (node (lf 102762974726248130400518164) (lf 16845832224) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 3187075) (lf 7305649324896429572116) (lf 3187075) (lf 3187075))) (node (node (lf 1302667) (lf 7822284261949826400280) (lf 1302667) (lf 1302667)) (node (lf 3422904347) (lf 8486457146985404858440) (lf 3422904347) (lf 3422904347)) (node (lf 12913288357382577569822) (lf 1130525563669954602) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3522861) (lf 90165322481696) (lf 3522861) (lf 3522861))) (node (node (lf 12349284500) (lf 1144042956669141032) (lf 12349284500) (lf 12349284500)) (node (lf 55530505183301) (lf 137997836271624) (lf 55530505183301) (lf 55530505183301)) (node (lf 1892553) (lf 666607513118081032) (lf 1892553) (lf 1892553)) (node (lf 3359079) (lf 855775194571587622) (lf 3359079) (lf 3359079))) (node (node (lf 125355869642914) (lf 126456051843126) (lf 125355869642914) (lf 125355869642914)) (node (lf 129207314800843) (lf 1130494775867523092) (lf 129207314800843) (lf 129207314800843)) (node (lf 958565) (lf 891787498379329544) (lf 958565) (lf 958565)) (node (lf 116557292929064) (lf 122058139615326) (lf 116557292929064) (lf 116557292929064)))) (node (node (node (lf 1368199) (lf 1053952273028038728) (lf 1368199) (lf 1368199)) (node (lf 11215841098488869093392) (lf 8486529194683838267446) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 5973385289) (lf 1130496975964553252) (lf 5973385289) (lf 5973385289)) (node (lf 3227913) (lf 999883785980035094) (lf 3227913) (lf 3227913))) (node (node (lf 3288473609) (lf 9371981900930087698456) (lf 3288473609) (lf 3288473609)) (node (lf 8523341855) (lf 9372062992111659581512) (lf 8523341855) (lf 8523341855)) (node (lf 6241787937) (lf 134703731900490) (lf 6241787937) (lf 6241787937)) (node (lf 3350935) (lf 104459510726688) (lf 3350935) (lf 3350935))) (node (node (lf 14832279693) (lf 8633895976193365557292) (lf 14832279693) (lf 14832279693)) (node (lf 125908377182341) (lf 1103489669972656136) (lf 125908377182341) (lf 125908377182341)) (node (lf 13355938164705535475754) (lf 8191047997842755108872) (lf 13355938164705535475754) (lf 13355938164705535475754)) (node (lf 3473779) (lf 855777393594843178) (lf 3473779) (lf 3473779))) (node (node (lf 8486322024707295297670) (lf 125357748158536) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 100344827939109294114947140) (lf 16844587030) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 2089207) (lf 765688905285681164) (lf 2089207) (lf 2089207)) (node (lf 981879282806915079) (lf 999910174259544138) (lf 981879282806915079) (lf 981879282806915079))))) (node (node (node (node (lf 77978150488493595035746308) (lf 14630469643) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1053937981860438154) (lf 128657491050586) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 7449731143) (lf 134700509429786) (lf 7449731143) (lf 7449731143)) (node (lf 2056381) (lf 8191120057635816423436) (lf 2056381) (lf 2056381))) (node (node (lf 1155211) (lf 1144034161180262490) (lf 1155211) (lf 1155211)) (node (lf 11437260579116744491030) (lf 9150503900445091135552) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 122610379350219) (lf 1130500274633703462) (lf 122610379350219) (lf 122610379350219)) (node (lf 3277079) (lf 104459510726678) (lf 3277079) (lf 3277079))) (node (node (lf 10182981044251920580612) (lf 15704342568) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 175926222913568) (lf 9150566961834990714964) (lf 175926222913568) (lf 175926222913568)) (node (lf 8634112179769926238370) (lf 1103492972534120516) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3178833) (lf 101166076264484) (lf 3178833) (lf 3178833))) (node (node (lf 14966841503) (lf 8412634126500250615852) (lf 14966841503) (lf 14966841503)) (node (lf 44535120453701) (lf 1103472078054785036) (lf 44535120453701) (lf 44535120453701)) (node (lf 13503584176538181550126) (lf 7453232278088559411208) (lf 13503584176538181550126) (lf 13503584176538181550126)) (node (lf 3408255) (lf 96762929479728) (lf 3408255) (lf 3408255)))) (node (node (node (lf 7158066364012550996100) (lf 864791193073483830) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 97318390243469) (lf 8043645207327418089526) (lf 97318390243469) (lf 97318390243469)) (node (lf 1794259) (lf 134700509888538) (lf 1794259) (lf 1794259)) (node (lf 1720444884026638398) (lf 76973196640268) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 253969) (lf 100065759117336) (lf 253969) (lf 253969)) (node (lf 136902151184567) (lf 9371981922920320254016) (lf 136902151184567) (lf 136902151184567)) (node (lf 6241820749) (lf 1130500274902138922) (lf 6241820749) (lf 6241820749)) (node (lf 3227943) (lf 999900282681540634) (lf 3227943) (lf 3227943))) (node (node (lf 48929945346069) (lf 1144024264971190312) (lf 48929945346069) (lf 48929945346069)) (node (lf 13624713411) (lf 9150639029324633423974) (lf 13624713411) (lf 13624713411)) (node (lf 13208400242012121219142) (lf 1130525565817438282) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3318163) (lf 765703201487142950) (lf 3318163) (lf 3318163))) (node (node (lf 15235080355) (lf 8634112148975479734316) (lf 15235080355) (lf 15235080355)) (node (lf 58829979623499) (lf 134699570364428) (lf 58829979623499) (lf 58829979623499)) (node (lf 2023651) (lf 101164197216264) (lf 2023651) (lf 2023651)) (node (lf 954846692946640920) (lf 108863999836230) (lf 954846692946640920) (lf 954846692946640920)))) (node (node (node (lf 10000375941) (lf 981890277923356683) (lf 10000375941) (lf 10000375941)) (node (lf 7449468967) (lf 8486421108292781178934) (lf 7449468967) (lf 7449468967)) (node (lf 1098999269653364884) (lf 134703462531104) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 3252619) (lf 792714903646765076) (lf 3252619) (lf 3252619))) (node (node (lf 1433735) (lf 8412616101106624823320) (lf 1433735) (lf 1433735)) (node (lf 172626681348122) (lf 8412697192288196706376) (lf 172626681348122) (lf 172626681348122)) (node (lf 140202699612367) (lf 1130507971886301232) (lf 140202699612367) (lf 140202699612367)) (node (lf 3359031) (lf 891803990382395424) (lf 3359031) (lf 3359031))) (node (node (lf 1269787) (lf 109962706092076) (lf 1269787) (lf 1269787)) (node (lf 117111478853827) (lf 137997836353544) (lf 117111478853827) (lf 117111478853827)) (node (lf 16711983305) (lf 666607517010395144) (lf 16711983305) (lf 16711983305)) (node (lf 3539303) (lf 891803991053746214) (lf 3539303) (lf 3539303))) (node (node (lf 1368103) (lf 109964048269376) (lf 1368103) (lf 1368103)) (node (lf 8634058124478226456714) (lf 1130507970007253012) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 2007253) (lf 909801897425715208) (lf 2007253) (lf 2007253)) (node (lf 136348502523944) (lf 891817185193279550) (lf 136348502523944) (lf 136348502523944)))) (node (node (node (lf 40133852274697) (lf 1144024264971190283) (lf 40133852274697) (lf 40133852274697)) (node (lf 11879702701) (lf 9150620988537844842550) (lf 11879702701) (lf 11879702701)) (node (lf 48933972287513) (lf 1103486373316771876) (lf 48933972287513) (lf 48933972287513)) (node (lf 3178765) (lf 5368971286) (lf 3178765) (lf 3178765))) (node (node (lf 5436219409) (lf 864785690750451752) (lf 5436219409) (lf 5436219409)) (node (lf 106115691372703) (lf 8634031101774372962380) (lf 106115691372703) (lf 106115691372703)) (node (lf 1585318752055590944) (lf 16443179096) (lf 1585318752055590944) (lf 1585318752055590944)) (node (lf 3506497) (lf 107758045659168) (lf 3506497) (lf 3506497))) (node (node (lf 120958896783500) (lf 7527136367765052981292) (lf 120958896783500) (lf 120958896783500)) (node (lf 8412670170696942895236) (lf 1103492968507588616) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 137454725906634) (lf 101164196823048) (lf 137454725906634) (lf 137454725906634)) (node (lf 3424633) (lf 891806190613872682) (lf 3424633) (lf 3424633))) (node (node (lf 26940786647049) (lf 139651399532616) (lf 26940786647049) (lf 26940786647049)) (node (lf 112713566560397) (lf 137999849668630) (lf 112713566560397) (lf 112713566560397)) (node (lf 2023607) (lf 6272586616372495335436) (lf 2023607) (lf 2023607)) (node (lf 1035922481624170540) (lf 122053173428312) (lf 1035922481624170540) (lf 1035922481624170540))))) (node (node (node (node (lf 1335429) (lf 15436144742) (lf 1335429) (lf 1335429)) (node (lf 26941055131685) (lf 128658162139236) (lf 26941055131685) (lf 26941055131685)) (node (lf 14966972615) (lf 1130494776270176282) (lf 14966972615) (lf 14966972615)) (node (lf 2007261) (lf 882806691430170636) (lf 2007261) (lf 2007261))) (node (node (lf 1155085) (lf 1144040757645852683) (lf 1155085) (lf 1155085)) (node (lf 105015777091763) (lf 8486457142587358347328) (lf 105015777091763) (lf 105015777091763)) (node (lf 120410684874907) (lf 1130507971215212582) (lf 120410684874907) (lf 120410684874907)) (node (lf 3522841) (lf 5906235414) (lf 3522841) (lf 3522841))) (node (node (lf 10268876933) (lf 954863182198259752) (lf 10268876933) (lf 10268876933)) (node (lf 106115557171377) (lf 9371972926716181774420) (lf 106115557171377) (lf 106115557171377)) (node (lf 13134604257418382426148) (lf 134703328460868) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3375445) (lf 855774094523088932) (lf 3375445) (lf 3375445))) (node (node (lf 4362346513) (lf 8043735273822407524396) (lf 4362346513) (lf 4362346513)) (node (lf 44535120453641) (lf 1103475376589717516) (lf 44535120453641) (lf 44535120453641)) (node (lf 974947) (lf 747672312316477448) (lf 974947) (lf 974947)) (node (lf 3539327) (lf 891817192172601406) (lf 3539327) (lf 3539327)))) (node (node (node (lf 2483101701) (lf 918834384642424843) (lf 2483101701) (lf 2483101701)) (node (lf 846773498580123788) (lf 9150449851752004452406) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 14698569875) (lf 134701180551200) (lf 14698569875) (lf 14698569875)) (node (lf 1153061709118423230) (lf 81369229344788) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 385055) (lf 116558433779736) (lf 385055) (lf 385055)) (node (lf 136352328261814) (lf 7822338331533634011208) (lf 136352328261814) (lf 136352328261814)) (node (lf 14832804045) (lf 1103489672254357546) (lf 14832804045) (lf 14832804045)) (node (lf 3424553) (lf 8191210137324945391642) (lf 3424553) (lf 3424553))) (node (node (lf 18143619751945) (lf 1026937269984591912) (lf 18143619751945) (lf 18143619751945)) (node (lf 14161600707) (lf 138001460928574) (lf 14161600707) (lf 14161600707)) (node (lf 15504007335) (lf 16442572880) (lf 15504007335) (lf 15504007335)) (node (lf 3514795) (lf 792724799788285990) (lf 3514795) (lf 3514795))) (node (node (lf 1351717) (lf 9371999926323713490988) (lf 1351717) (lf 1351717)) (node (lf 99740291233317385855918090) (lf 137998105427980) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 2056403) (lf 7231979435594699227144) (lf 2056403) (lf 2056403)) (node (lf 1143997877296545816) (lf 111063023091786) (lf 1143997877296545816) (lf 1143997877296545816)))) (node (node (node (lf 13221666949) (lf 1144019866924613643) (lf 13221666949) (lf 13221666949)) (node (lf 12819243183) (lf 8412670160794827784246) (lf 12819243183) (lf 12819243183)) (node (lf 14967005383) (lf 16844980256) (lf 14967005383) (lf 14967005383)) (node (lf 3350935) (lf 855765298966937620) (lf 3350935) (lf 3350935))) (node (node (lf 1695919) (lf 7822338305145354944536) (lf 1695919) (lf 1695919)) (node (lf 1564735) (lf 8486529204579442917448) (lf 1564735) (lf 1564735)) (node (lf 1144036915530023070) (lf 138000521166896) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3522871) (lf 891809487940616224) (lf 3522871) (lf 3522871))) (node (node (lf 14698143899) (lf 125355869110316) (lf 14698143899) (lf 14698143899)) (node (lf 117111747322053) (lf 1130494775062216712) (lf 117111747322053) (lf 117111747322053)) (node (lf 61030211084363) (lf 738665108095549448) (lf 61030211084363) (lf 61030211084363)) (node (lf 3457387) (lf 91266847801382) (lf 3457387) (lf 3457387))) (node (node (lf 88858040197222780681601030) (lf 125357211287616) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 44535388921925) (lf 134700107169812) (lf 44535388921925) (lf 44535388921925)) (node (lf 8121147447) (lf 999873890375893000) (lf 8121147447) (lf 8121147447)) (node (lf 11543085067) (lf 999903577189843006) (lf 11543085067) (lf 11543085067)))) (node (node (node (lf 79791760533807327459983364) (lf 1053954472319729740) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 11879686289) (lf 7527172407557188288576) (lf 11879686289) (lf 11879686289)) (node (lf 8120901657) (lf 1103490771363348516) (lf 8120901657) (lf 8120901657)) (node (lf 3293453) (lf 891802890870751254) (lf 3293453) (lf 3293453))) (node (node (lf 96766755176584) (lf 1035922479140667432) (lf 96766755176584) (lf 96766755176584)) (node (lf 140200551833775) (lf 8634058123372137234508) (lf 140200551833775) (lf 140200551833775)) (node (lf 6913040483) (lf 16845832302) (lf 6913040483) (lf 6913040483)) (node (lf 3211591) (lf 122052099637280) (lf 3211591) (lf 3211591))) (node (node (lf 2214846491) (lf 8486367059599694495788) (lf 2214846491) (lf 2214846491)) (node (lf 56630151028807) (lf 134699301928968) (lf 56630151028807) (lf 56630151028807)) (node (lf 7315742821) (lf 999873890375434248) (lf 7315742821) (lf 7315742821)) (node (lf 3539321) (lf 93465871056938) (lf 3539321) (lf 3539321))) (node (node (lf 1333091880732491784) (lf 126457528238156) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 120960038027404) (lf 16845832214) (lf 120960038027404) (lf 120960038027404)) (node (lf 1693419988264583256) (lf 7453178237092054122508) (lf 1693419988264583256) (lf 1693419988264583256)) (lf 12214255627))))))
set_option maxRecDepth 524288 in
private def p34887 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x43b4877c19302ed43b610390e904be18248668308a1d704c40d050e98c2e182c11f82430136098c85e50b3840e185c3058609018a0324065830904f642cc11f8243217b06b410d50b3840e032430480cb061209ec671830f213e0334062821d0c2e184c306860b015603e41eb8d4118ce0c9c5c48d39217a0a8c0328095196a09240fa90b2a1cf1e0437e470d8f061a0a004c15d0d421a94329865b0d061c3406180090775081e1038cfea1cb1a943b0870ca1bb041403390dca183430434450e38c120c24070830f080a42b60d080c3216a1a9a853c5c10b6a01bc15790a6840f431c6698609040e01b406a80d717120c2418e8c6721a6338a103c609215a081c671831d061243660648282840f431c6698207043e32441108bbf215a319c86c8b8921a7019407990bd048e024c86981970326352c60a8c3d215604e4870c10521bf030c86ec68521b7195c34a8128a1a7091c304830d06120a8c1878c15196a04e486950d980b2185c30a80f9039a020c018814902ea435e0c9908ca15b081c8638cd30c2e185430480cb01b60914132825f196a338c10f822119222efc02c90ad060a0c3c63390d71712020c0e68149006242340ba50d7a1a604e460a50d383ea03cc85e81a10d5a196c36a8272a15b032c8638cd3040e097c671821f192208845df8265196a06a412280db0522305402c81cd0062423461e8187020a42b463390d3171243560a48082a1a701a409c81f5024e077c868c6970ec21ae2856c6170c2a05d23e2c12700fa1f0e349868f8f0219aa331c7830d1d081e3e28cff063a338c3e182070cc618240e78c9103e232d485682a306191f163e18609215a0c223e1c7c50f8542b6103866304ca097c65a8ce303e2073c64847c38c1a1fbc0ea90c719a6182c2df85b5032e064c6a58c15187a041485687c2a19f1e543b450cd863a33fa863c60b217f026c85f5027813a409a860c1df2163197435d47c58c1a182c2df85b50f89081e306860b0b7e16d447d82070f8b065c0c98d4b187a122c3e1cd390f8340e423642078c1624043e290c119a60814103866312be15fc28087c10f86183447d8609120a075416f90b1060a0c24148826504be32d467181df0d6e195c34290c70186432e0798c66a193013c04150c7a1560ee431b856d218b1e5c3adc7890eb542c667f830f0c1624043e290c119a608143e087c303aa0c746338ce301e642e420290b0a1871aec061865d0d11430630590bf84c6085a0ead0bd18cd073e0e7801f03a942f60c08c14a17706a40ef50b984da42de06186d1216b1e0434050b38c1a182c07b826d0da2193c34080c3080e102485450b18c1a1824079826d0da2193c34080c3215642be26f8d4aa15b30f463390ab01221834305848b135608140ae86a10ca61a0c06180f51a8142ae306860b082a1044854cd2f207234e2853c60901aa035c18650a58c120c340cb90a38b7e16d423350a1829205d284fc609213b0324065830ca13706ac0f3408980da022284cc32706112d0e2ed90730c65198e5a1860b0aa6198c4de509780e20cd48445095806a0732331cb430aaa3524304898f1382151c4dc85e10a0642543cc86630ea614dc1ce8d40a12b18244e082df0c65424e2f090918c66423e3c986690f0b1e14308508d8c1a422e04c816296870b7c5a1860b0c1216fc2da8fff137e422c4c8854b1376140c2ee85fd0ee619a43a7853706fa11a2845c6091a92120423a88b520ba26927ffc5db1ffd42262df85b50726107c2335087854633fa183c5bf0b6a11a2182c30701b60c12842c0dd0611420e322863aa10317dc15a828b05591b7e2eb835f097e1152333c6670dbd41fe2eb8606836f06d40db85c8a09b0b6c261904c8ccb19943be507da0ce41ce3c9866920e541ee0548402a0f317742fd50778bb618d2828d0510dc141d63bb86630dea0c4a839c7730bf541c61348312a0df0a2c01b506d8bd6174c32582b70c0d1bde27a873d0cca1bdc18a506ba05200da834c6690de1419e2f18634a0cb067418a50638cd21bc418a50618de21b5e3ca86d6a0bf13cc39087890e7141762eb842f0982048422b505b8cc61bd282cc4c10c49415e1c783468edb1db42d547238ef21c8a82ac6090bce18ea829c7310e7e1ba2395c7950e5541463ca8772a09f0a0413c80e0a09b02a40bb50138b7a16bc809504b85b61892824c2630425411e1308214a08b12ec1e583faa08713cc820c7770ef21cea81fc5e305d20a6281ec01d00660dca81dc06d01fa020a80ec33d203940e604e841b067a0f6a81bc26f206b1acc3c086d0a0671d8434b503180e2106c2a0c3930a7b14f42a085c8a05f034c06c8036a05b173c292902b8c221d1c3bc878aa05306bc0d885c888cb17cc232807108360e4a813c41d07b540962db85c308cd408e2e985e70c0d408603680fd010d407e03683b1010d407604e841b07a511ae23585b908c9406e30883130f0e1e2437950198b7e16c480bc4c305ba189280ac5bf0b62404e16d901189861892807c4b1076e1604806c48f0c221cac805c7950f0940260d98212a00f17342fe851f200b1dd43a2c7890e89400e25883b70929400625684909fff17f431987731ffb1e543c94ffb8b9a11ec30045ff8b9a177c2ff4435886610d401b4ff9850a0b8416841ef836609840f741f983ba07e22fdc5cd0bf5) (ReplayFast.packedGroup 6 0x329c81c8ca4a213019c884513d8202041489e51418f2a1b8289fc337080544f686b8c1ea277037418651398c1a182c89bd0391a5144d60c08187183144ce01e807ca263329c29a8d24a25f1e0c33c50b7a16e09ba896c60d0c16307c6188535207230ba805c5ab0c22402c3b4508fa11e18d2334c6690f2618d2867c5ab219e1d0a895c6b522531e0c3635127994e2de488b80ef206d44960bf80c30146448e34087810ced440e30b8615009e01440bc46fd8076197404081e10cd6005432786fd07051c1620984171a49197e38380c30cbe1a2a32ec6b30d76193c32e866b0e0a440a890c6850185447e06186810d0a193c32b866b0e02440e8818080a23b1dc4380511b80d201ac65251198346086a88bc1a903c1443e1978386a1df423413190d58062086a5eac26304351fbe81c8d2c8ca7194c87490c70fde2f5465d4cd58d2a049a5eac2070ca61fbc132806f0c2e184c304809319aa0c9c1828309052203240be819703262ffc62790d5221e04c4099808300a22f5284cc07d0006049a66ac6530fde335267fc05101051fbe13286170c2a182415190ef0619194e132806f0ca606ac3f7865304ca081c30b86130c1231f484c817d032e064c1938305052233fa88ad1130185443688680c2a2231dc434a4cff812e33fc8768cd5222201640378083026243561268bff189e309c033810501e6049c86a91138d2a1dc43425111a1da2ffc887cb6900ce09340778c4f184e435409c8105221b1a1c885d033024d426613286170c26182484c510981861a1432b8695025d440e0038382a1db02440498c20a13f03dc0778b7c8ca7099430b86130c12194c8814bcb8b162582330c7810d25194e3298265012e33fc0378207019205f40cb81930cc2024c1298bcb213e079c0f482a321da013c883c54f010d2f2e0378c7117e6306c6208c8d01e610648708131026604e45e58b5b00ae020a84fc20704ca025c67f86530cc2094c0498193032e05f4064909f1896308c5fd8ce1083244145b2804f220e438407a8cdca1c3019c870510780de04c4041510580ce00fc076813921cb01f406190b5a16a19aa84fc20704ca025c67f86530cc2065c0be806f043e1fbc84f80f301ee317a84fc2530126427c368864f0d0243565ff8cfb00ce1064061509f84a609ba843c26500de1fbe15181e68cc3099403781e7054632ea329c61704ca025c67f823d040e1854306860b003e00c401a90d70cc2441406480dd02fa065c05a83db02ea0f743f7803121ae068c00f861704ca33fc11e806f0126094c84f8067210e194c6118ce119b6041420c848b0ad20efc872815c8d4b1d84352465383ee087c3298cf121aa2de2329c2530126183430584130ad226ac10486c70ca61a0c06180f31832122c632508798e2306c6208c8d190a04140799086a20b185c13286130c12440e184830d05460c9a876ccd503ee2da284fc61704ca33fc11e8609213e0c341518bfea13f00c486b80350c1a182c06e819707b62fec5f98bed1812304c10f8569091626aa3f7d0ed17f1198630b8265012e33fc11e82070cc20a8c0f287ef1246080c65d4c7d8c2e184c30480c92131248e305891691ff31f45ad839b19011fbe3058609120224142c588fe8cc300c486b8035003e185c132809719fe08f40eb860d0c16182416f8305213e0c3418780b501ba05f40cb83dd07b619845fd8bf917de304c5f98bed1812093404980f30832122c10f87ef2171198630b823d0c16019c87691030ad21984491510384a6024c66d8c8518b634dc10f80f3083242e2330c60d0c1618242b489011292253c14285e305321b6433086e305a6122c646821f19c143b66248cb71842333c66280f3049a024408290878832122c0044cff8c16440a103c6170c16081c8768097210e07541328cff047a440e0d9821a99ff07548598cfea2030c3c0d050b38c120c74151830483ab421c64890ed216616fc2da8cb503aa07cc5c4806d219b013c865c0870cb70ebc23441d583aa196a853c291061e43d281ad03504d9196e8438c91196a069403490ed012e42cc10386092196338c12f823319a6024c127865b219a0c341848291063a077c35b8771214e1a1407084050185433610390ed0466334c127809300d218240cb8d4b2156030c34286570d6e42ec14890cc8cb732d410390ed2196338c1198cd3049e421c6338c91034a42cc30480ed1712013c87f8193182a30f4082865b219b4334182465b80da01a414881df0d72020c32d81310d2e049a87fc25f0c1217042da90fd861a0c2487cc31d055d432e8438c91196a06948768097040e087430b860b04d208f4131821b0062435c61e809121f2432c85750f984c6182c87680970436009c8598405215603840cb8d4aa15f09240348609018642e4342830f0cae0c1435b829103bd421e87690b3040e08743048235046e01646698ce30126091c85780d502fa065c0c98d4b182a30f463390ab00ce03cc06186850cae1adc8438cb521f242e485d90fb861e0a4418250f983ea2e24041813121b91a3e34786b2a10f01bc13281ab210e079a869c187024d42be633860d0c12434c06f8d4909d242ba87bc64f0d2604a287ac26d206a077a879c7810d65434e8768207046e338c11a8cd300b242cc30b86130c120c341848327056a434c5c490f180da020a876c6170c2a)) (q (ReplayFast.packedGroup 6 0x1d8490d8569227e485c8d58c8ca437483c63352198c1a18241728a6ca27f01940f9921102ae1ddc06e817d032a47fc64491f70ec206a404980cf0c2a18343058569242e44fc69b521784aa47fc0be80650c1a182c20c80c30d0a1dc435b81e30a6a483c62d903918b1483e34b817d00ca04e40964c89a426485c64684eb1911482e0f99211061e482c9079213243231bc13e9176a433065490bd1d5242b333c2758cc8a42731248ea8c40a42303b40788c5ea41f09548ff81570eee06540be806523ee1d8435686ed05e6451c632920d8c5e319a8a3c17d228d482e8ff81570eee06540c9817d00ca314c63c80ed0272475465e9209a3ee1d8435681a0a3ff06540c991ff052a481e6298d0f09d63422902d1d5197a037406d80cf0c2a183430591ab1a2215a4682913f87ae44fc1ed51ff8326019430b86090c262fbc60080ed04aa47fc192919103ea0c4490182ed10bd480e5f7819318020c440ca8c1323f205f4900c0c30d021e043688272a3ff065460991f90326300412a8bef01da055c3bb817d01ba036c06780650c1a182c8fd80c30d021e0433b8bc3171e00ec05180a107ba08741eb917723fb3024880cbf90ad230525e1c195182647e40c98c0104aa2fbc076817d00ca036c8fd80c30d021e04353866b02ca2f0c01e813f00fa07cc88051fb8126023c5fc91e9171d47e6306860b082210546049039180d464666b829517f544060be8bf317de44048c851f7849e06a404986870d72030c0f1858d2156352a8fac60904be45e28f9d1110d4547c609c8c4e98e3182c6388cb7217b026c85e51d5835a47528f7c3db19b547b60e781d123d706b411f47078dde1c1a8f4c0970c1608cc10b51e7a246030a8f2c059046a478e0d681cca3c303b462251df82062fda8eeccb7059a335a8edc09b234d47668d48316a3af03ec14151d58c16026c1188218a36304d48d8514ba29606828e9c27d047d421e0d59086a3a304148e5c139236546e603280e52371472611b8176a373028403f91afa26619ea8cac105024d4596304819304be0c223bbcc390eee47048c691c903a217042da916501aa036c0c982b30a8e07a28b2cc390eee464c8ac49238b9a46523bbcc390eee02648c680730c2e17042da91af2372248c15991a7237a0902491c61703264594131825f04791dde3bb8c39231a248c03991cb235e46e415a91d10546064c8b28c6b04be07d463851d18b8216d430582b318f2460c8e78c7104d6278a8e7c6170c2a097414180c901f64736846810902f5472e61c918d238207348e4c5c10b6a00c40d590d70565471e1358316a383185c30a918f80ba01640bd505ba0b61afa3bbd18f2382173449181f718724634039860b232a1ddc3bc86f5235e46e415a91bf13c5471630b860b048609048e1c25b0435470661c918d00e6182c8d791b9057228aa8dfc2e50625469e30591a6a37b05940a651bb822a05328dcc5c10b6a052c8b582aca36f1cdc34480c30816104420a913918b546d63cb86e38f121b8a8d9c06501da06040d0812722221aaa8b8d08d021245c45e191b1827e2fba8d7c60b118e01cc60851998cd61e04349812c9873466461c46cb8d961cdc33f5199a33230d28d6cc1b235703ec11b8282a353462437a51a78366098410d51a589be107c23451a384ba079a8d0c5fd233f18443ba87890f0d436e0d090db0d551b063b386c0a33b150c23650b5818642d403f4c63809e05ea608cc1118c62fbc0a28b4e98c704f409d8b569823304463181391701463630589d1231a182430582ed1459466e30b861302920c8a67fc0c901aa33fa8ccc4f1183119963328726a083410427a51918c2e185406d80c923220a0a8cbc609063a0c128c6c60b231a27428cac5db0bf9464e04c860d02c6185c30a8031003a04240e69191846e05ea046c08d192d1cb63c4872ca31b463c8c690670f2e1e243719172a31f182c3048a2ca31b16d42df918b898a119a831d1110d911b8683186e0a3131de43bb51878d12030a8add15b02f51c863c48720a30b0c3c8bf51838c12182c4df82e51301460618e8c26a2ff1824305917f05c20bb455d517f8c12182c53d82e5147945f61899069a0d21b828bdcd05082634428bbc0990c1645da8bcc193061945de10c82170062036c8465175807600f45d2816517ad45ce14282ed05a545c609c8135178d1e4e3ca879320ed45be6108569186113360ac84cd187545b612382491929450e20a8411228545ae08490d6a2d3064c0ba51658c1245928b3c2b90609459618682b50611458e62d8181181144d689a8bed02fe2fba8afcc4903022fe2885d10b22bd45861349158a2bf01a434386b90186163c0f1515d81e6317a386c20901861c3436346c58f021b128adc0f901054566309859a8caf18343058cc52072330a327c069049a030c34286570d6e1a0432786d122b142be04d82630c16085c10d821d034642ba8acc60921760a44182830f04e5455e0d4853503c545563b886b6a2a72fe45e88b6322a304d4093514f83e207d45ad514b8d5644ce3b8866ea1df01a40fa9132811b194c046914d17ee452c0c08c44811b182c04680910126307c64a819321dd45360798c44a297194c5fb8067040e451412680c30d0a195c34a8c45229604ec657514ba27a45260338128a28f04e40d051458c1a182c20984172287) (q (ReplayFast.packedGroup 6 0x65c09c80ed05ce05f403286a923a21ddc47f8c23183647549048c2085d701940f9803f00f909b6171813905ce09b436a82eb18511b5613686d505c604e40768255179e0bac173860b01b6033c10b90ed02fa01943bb8c21035230d461e840d0ad2030c896868522aa078a5e7c6d502fa04e413680ed04aa19cc0f986a905c60b9c30b861523a2308c8e48c1a8dab09b417382e30272307c175c105236509b61718bcf193e32245ce82e7183e0b8c09c80ed02fa036c067860b03421ab417582cd0ec2325436a821b042e47a40d6821d192e31ac0fb826c99130b9c60f809105c604e4076817d01b6033c30581a10d5a0b343b08c950cfa085c637c21d12492f3e173813901da05f403282951852041486d42e3861e0b8c6378bce98e343dc3354c6f8c120a441828295188334342788d08979f0c3c30482e305220c141708c9e924b00ec05048ff827203b4173817d03e619cc12b8c3c8d5304e407681f5049219ca351ccd323aa3242171c30f05ce185c30a817705c623fc04886170c2a0b9c0bb8065027205f447f91950d261e04335892503e607d434a87710d46041406d86a902ba122c5e78c7119c208040cb91dc979f036c8f491ab191a31bc0cb82cd18f1249609c80ed02fa036c032867300fa09241278257007e31c48f48cd291ff04e407682e702fa036c47f86730492093c61191e9184123fe17380db03ea07cc49246a9827205f403286a90ec21a5c09646a9827203b433888ff0d5124968d68c2291ff1a1c30b861505ce05dc076817d01ba036c06780650c1a182c02088ff20720f5c1fb80b31a2a347410b84091982093c06148ff807e036c642892503ea23fa492c13901da05f4339825504ae075468246a98c2e1854173817702ea036c032807300fa01fc0fa81f30d52321447fd1ab19b51aa602b80dd019e1834305903907ae0f6c1fb88ff01664252171c6170c2a0b9c0bb813901da05f406e80cf00ca18343058c1f012204148ca86930d2e1a543c087610ee219ac34386a302ba0b8c653903907ae0fdc6528cab19460e7c020807e85c702440be85c10b6a122c65881970566327c8c282e30772030a173c17d01ba036c067860d0c16064c0ca892519120b9c35491e1193e32c462291b7233a32548bb821b043a00d41ed8ca7012a2f3c1888c97241e47a43b08b9d0cfa02825e7c139236e47840d091b30d5a477c3b08bcf0cfa05945e3c0a117391aa60ca91db0d521f048558bc68f8318342da860b0b7e024c04a87c119892f1e8ed819302fa01945e38cbd189203b485c8c41018542e68ed9198988332248ed8c49027242e25e3cc89032605f40329211238246c409c8c53178e094401d80c30d021e0433b80a1043a088c89f8c4099af09441238cd6a383064c0be8065242242e4061914784a2450e1298d10a1730b9c644817d00ca42e43424bc7972a05945e3513f835647040e650b98ee21a5409646a9a3b60b9c6448195032605f406480db00ca343c6328ccf01da04e404982510d52030c34086850f021dc433b86a70d2a451c093830f0622000c0818ce117ce0a0c0b2821d01422eea354c1950c1a182c33c8d37207234b420b8d4a8cf3104c6a542e785ce065414889251962476c66781570eee037406d80d5019e183430581e7006a0f6c6a585691a6d0b9e6448925032605f406e80db019e0194306860b227e478464f8c450272450c8db919d192a45dc10d821d006a06b41ed8c6b194e025417387830cf202845ce91e9192e0c4412581f721710b9e34186a901860b9c0d0519d924a450c0c98c9f23c2055c3bb817d00ca024c12880c30d0a1dc4380919d23f3329c8fbc569196946de01d803d173a05945e7519d924a450c06e80cf00ca1834305903907b63294194833707020e6c65151438c1a182c8a1519984b2334a89fc291032a036c06a85b50b7e46740f6509b81b6035484d4c89832a304c8fc8193180224945fb91db17f209445f780ed02fa019404980c30d121cdc3b181570eee037406d80d5019e18343058c150ad230241ed80351912446629781e8991318bc2cb4bc381660902492c1570eee06540c9817d01b601948ff892517de300460980ed04aa47e464491fb1786030c5c786810d0a00ec3c087710cee1adc84c81f317e647545fc82030141426606d80cf0c1642ec0ef911917f132260c98925180209545f780ed23fe17042da81d70566019430b8613064a2fec0fa83111072480a492c073124a3224076909f1895322649291ff02ae1ddc0ca817d01b6019464481f503e6312c63891f70ec2483a644d1ff032a05f4032913f04aa19cc8d88139178e31940b28b95011e1f148db86ba8f8b036c067860b2176077c88c8c488ce7019433987370d76077c00880050f8924968ff819502fa036c06780650c16322489f82552332249463281390ce61cdc35d90bb03be4464667467380ca19cc34c9098a333322489f825523fe05f406d806501da03945ca816523d22f1c6248135020642ec8688126924b322489f825523fe05f403289250ec21a1c35c81df001a030c855c41921552496644913f23fe064c2e085b503ae0acc304920f241a249289fd1ff032605f4032917518a603b409c919900f932260ab8777032607cc9058c89240a31e2644c0db241607cc90891ff02ae1ddc0ca817d00ca322404981a923ee) (ReplayFast.packedGroup 6 0x18343058bcf033230bc81c919683330664173808d23b643b40be80650c1a182c33c8197227e42a481c909921ba1a843c18683228e030a86ec15d020a0b346005099811a2f3c0cb913f05ce476c876817d00ca426486e80c28cf302348ed8679227e081c1299159228742cc65d4679811a45645e7867903320b9c8ed90ed02fa019406191432166081c173808d23b643b40be806501861a0c3c1870b03321834305919d236240e48d68013020a0f0460451ad989e0b9c04691db21da05f403280c30d0a1dc434a91aca3632f3c676519d811a476c65d51438d061e0c38586a121da05f4306860b02ba004c8a182cd1a06344481c83c11a09450e90a8c488d171a2c06150fb9826122c6044199979e0234306860b0332065c89f90fb228642a481c9147859a45ea854c197179e02348ed90a8a287476c84c513fa28e476c89e8cbca1f70b9c04691db21da05f403280c30332437434287710d2a065c0be815b059a43ec62950dd8d0a1dc434a86810f021a9c0cb808d23b644fc65e50a999860b3468146558ee2195284cc6570826334a62cd13d228506665e782e7011a476c876817d00ca182460286790332081c12980c30d021a143c087710d4e1a5462c8c1321ba319262cc08d23b62f3c60282e70332081c129867921da05f4306860b0916316481c8c5b2132302262ccbcf05ce02348ed90ed02fa316460390998272438233cc60d0c1642ac696867919353476306860b215130b6306860b1a06343c81c848b1a09301632b848b199d2f3e173808d23b643b40be806521322f3c61e8c21185a094c0614bcfa33a4264173808d23b643b40be8065179e301406191b1223130168ce915905ce02348ed90ed02fa1a0c3c186a102ba041468e8c00979f467484c82e7011a476c876817d00ca056c5e780c3180a46c60cb9143a28632f2602c08d23b60b9c0be80dd019e0194306860b0332081c1298c4917f2333c2459199198a1a5c1ed876106520cdc3818381073633025e7d19d02fa1a143b88695180a065c5e790fba3323002602c6850ee21a5434087810d4e456404682e702fa019430481992166313c60290dd8272068487d9194980b426404680dd01b60354067860d0c16304c2458c0907b6437419b8c049a030f6c86e83371a0146b68cc8bfe899f18bc267519d811a0b9c8ed90ed213205f4032913d01864674616d099011a0b9c06e80db01aa033c306860b232e0f6c86e833718594676173808d23b643b484c817d00ca44f406186850ee21a5434087810d4e0b3489fd13f1891466603281390251465e04691db05ce45fe3bb916f18790f062b483c0a27f0b9c04691db184205f40328bf90272465417081a0a27b09448cc511f898a44661be90f78b6a16fc23650dd8d0a1dc43808329006a01941cd91190705430e30b861502ed42e614881e6a13302348ed82e7082e30f46698207059a344284ad0b319f534768598bfe9a2b019488f4cd58cbe0e1264dd0391a6d32463b88cd4991304e48ca47058e0a34bc2078d3898eb1a040614c7199ae092c65e48ffa1da30840d482e28fdf1fbc12b8259193d1fbe65a82551a211f163f78d368dab087413746b38cd61f1233fc2cd18a5023604690a285c7430c0f0427380260572046c08d05ce065c6008bed17ee09cc0fa81f317f62fcc8ea8c1084e702345fb819718022fbc2e085b5056609cc8c281db182a0b8c1738bed01220954076817d00ca19fc35d87370d12030c1dc840d082e44e4604467f84aa0b840ef4273811a2fdc17182e717da02440cb8c0104aa2fbc07685c10b6a0acc0be80650c1a182c13981e10cfe2fec60a8535180e40e4604841301861a043c086770da919fe1738bed012230040be86170c2609a4192917f182a163447f42e381b6033c30581a30352086c5fc427380ca02340cb8c0105ce2fb45fb8bef01da0b8c12a86b30f021b4433f8273232119fe04682e717da065c60086bb0e6e19fc36ac6d518230b345fc46d585ce2fb40488bef01da036c067860b042e47a410e8925171d0b8e048825502fa037406d80cf0c1a182c84c86bb0e6e1a2406182cd17f2086c01a83db04db30242098c14811b023413682e3011a1b5462948ff84ae019407792008dab02345e78c6504da0b9c60c88ff0daa0b9c60c809102fa313c18e8c4b01de319c6258419215e193c62448ff85ce3064082809102fa07d40f98c4f1896484c47f9196979f065c62948ff852248441278c67083244223e2c393072a02023b5c7890ed616aa36ac26d011a182418282910daa095c63346d580ca04140be87c50d761cdc34c812e85c70b9c1718c188d5706b4121466f859a333a171c29504aa05f403280731822465434b87610d721f140fa81f318960b34909426d811a31120edc2e1243107663068609146e0bb4556408d85c609b40ec808d03b60a448cb8c9a83b70b8c13681d9227a472a046c26d05c602340ecc197027203b4173817d01ba033c032860d0c161b5447f8bcf0d561ab43b887610caa19bc34a868718e201f40fa81db03b2308c6708091020a030c00b8411065247ba638c13902fa01940018128979f04e4076817d034123fe36a8291032e04e407682e702fa01948cb8c2719f6041447f8c7518e20baa47fc2e7184e024409c80ed02fa01948ea8cbb21ba093c061840b0822105489c8cf08dab)))) (q (q (ReplayFast.packedGroup 6 0x1c0403f800707012efe1be83068da3055c89a42938c1a182c137c09d07b50566309859b011a182406f826f044e107c67686130b36023430480df04de05646848309063a33d20adc39f00ca1b420acc227083a037c137808d0c12056c0ac8d05061a0c24148830f18b6472c6044159880a02441378d110526094c032815901861a143b88701073e1b4619783808527184c149859a8d77093412b8c96852709bc14991db228632f2149c26f080a037c048808d0c12056436882930d76133465e8309063a32ea35dc26f1a2210145d086bb17391b4613782271a2210742028cc5194e1aee12b86ba852700ec19783e5014619ec3b88701052509be13780ed01de039462582cd0da12e6620f8d28929f01bc12e80e08da331242668b948d6f2ed42668cc88d67334c2668bbe84df0b341374531831202442984329883e34ba149c0650d6d09be0c4822701220a4c1da826f0652347420691388653105c2048d4084df183420e809d0c160f6c19b8329006a40e416f80650d66469c10d87ef04b6030c34086850f021dc43358701232e1b441378ca48da301941c08387073614d465146b38c1a107404e860b07b60ca41da80650cae1b4438087710d0a44f40614293844e02341498b410e090a4e35982590312024403280c30d0a1dc434a829323b624965fc8105025204f466646d5a3b60cbc368c06507020e8466646b7873e0e02149c6b304b2062429986bb0526089c0c482590122019406186850ee21a5435b806517ee0414094813d195d1ade04d825900ca030c34287710d2a1a043c086d105be182c49280d704de253c0fa86b70daa086235bc6850ee21adc34087810cd6019401a81a3035a07840ef852f052a42245f983952339253e032919119be2fec09e812c84df026c34287710d6e1a043c086d104b201943058cd903ea09bc10e82190346077c14a8c0684df096413749258136023430686090c16085c10e894f0d021e04368825919b207d4137429384b202440c4806501861a143b886b70e020df41498ca72262336c0fa81e1002a0e1a149c09100ca030c34287710e020cbc1498381074232ba149c32f00ca030c34287710e020a4a35dc09b012201940618227011a182c12d91d5099a085c10d821d03461aec4928b418c1a18244a7c41f09bd249634087810cee02446408bab007e028235dc09100ca030c34087810cee1aec01f8bc700ca14d40f982e28d771a043c08677012224945cc453384b202440c4853319291ace16f85c10b6a334c69c809b234e32d435983b9056630548c28105052a472c63346b399a6026c8d38cb505be1fbc0c480910a623052344c6850ee21adc669809b234e32d416f87ef00ca1a8c0f981a503be0a5460a4673852a19ca327c24b04aa325a299cbf90a63041414a9108844f183430586b3044e40e469685310d120b3468790a91a96193c1298417012201940d485330a6a2d0417145318d66352c305860d044e40e46968417013a024466791a71962095c29a894f0a62343c0c486ba929f1acc66780ef228e096c67046bb813a469c65886bb0c16183481c8d2d129e34545a0c1f519c11aee305860d20721aec696494f8c16183481c8d2d013a096c0cc86bb873e34f2113c6b3044e1a260788d3c899b096c8f442278d66352c69b8413044e343c2988ccf0ad21334327ccb1212a194a266c6b31a9614c4667809102ae1824305853319c207d44a784cd0c9d14ce046860904be2f3c18445318122023403286090c16026c8d382631962086c1868257034606b41488c8d03e6077c35d87370d1242a406142278d66089c8ed866e844f1acc33786b31962352c20980910312019412c80c3090e12346378ce103ea089a149c535070d089e04d825901861a143b886b71682182c85b821d0432068c0d682e303be323429985310526089c8054c6f81361a043c086770d660244305825b23d2085c6378bbaa35b030c34087810e2e1a143b88701013a1834305839f08520f741c0832907b1467601f808099db340c184831d19d943de19b80fb08051ace305860d0d6640e487b4d11840e34428cbc065196a34bc6718d2303ea01041cd8080a28f03bc07280f1199233748f48bb4a1f700ec05250dd859a33122cbc0c30d121cdc3b18596985b03b462d46b3891634e4855818b012234cc07886b3185a33141668d0504ca097c6538cdb218307d43274c2d8c26096c2cd46b3891634cc0788d392156062c048808d00ca182461686b3198a094c06186850ee21a541668d05061a0a4487d8c8918b51ace032860b0136469c10d8ca7004e00d40d181ad04ae321406181f3007e1a0417187810a5e1acc8984c2d891634cc0788d392156062c048808d00ca1824210837d2182331412980c30d0a1dc435b82cd185a0c34184829121ba329c1518cf0a1bb019485d81f519e20c7466d50c181a6122c69c90ab0316024404680650c12182c8d3821b194e068c0d68257190a030c0f986850ee21adc0ef8291061a43ec14a8d04a15305fc6325099880e0194197839f070533ee0538242979f0c7467d419980ca182c8d3821b196206b412a8199191919fe3c08717085119e6032839f07090b9e86080c28333030c0f9803f0d0a44cc040408d85ce06640788c35033203bc076808d189619e48598c4e8cf30664076808d23b619fc624419985ce) (ReplayFast.packedGroup 6 0x2340b180310436042408080070eee17042da82b32232107435b86d1831a47f235bd13d01e21014003877700ca1adc350809301861a143b8869523f2019429a8c1517d61aee14a91508d6f0df42da85bd0a8a03c420280df01a6019430483311a72329c2678c0917ba06a40498295026a442c53c46a199a614d464a467981e21014003877700ca30f412c867923b643b48b7841d078246b233cc007187a09641cf80f1080a1ddc60f85350d4245bc20e86788d43001c03291d5099a306c5c881f30df919e60038c3d183e14d41be85b50b7a151412c80f1080a019430483c1187618bc44f80c30d0a1dc438086788cff02640b18025021219be07080fb02f5197e873866a87c3001c046860d0c1630a465e809907c118a6003808d0c1a182c61783e11985133e003808d0c1a182c6188cc507c343540b143c1831a064460943bf818619fc340433180ca025432f9098800f001c07680ef18960cc400380ed0d410cc600380ef01ca03c466e8d09059a1ada0edc0ef01da312a0ecc1db03b1066603281f50331001e003915883ab1fbc35d81d48333037c069860b0436085c0d1821d21e905668b6824f192d001e0468007080a0664855860d0c12137c69e40078da20564003825d23b6024404680650c120cc4184830d061e0a4410383bf189247445fc43bf84a6030c34287710d2a019462f8c8918190cc60ac80070122019489f80c30d0a1dc434a83311a110cce66482cd1a1105663688159000e0234304825d061a0a4485982df23b60f046884159800e02440468065066644fc06186850ee21a540ac83311a1e2d046814331a3b60b34032892482b302440328007066644fc06186830f061c2c8ed81590c1a182430583e1167e32f46888d0320720cc46824333866602343068609077e133c26f8d0e899f001c8ed808d0c1a182426f866e877f0ccc003825d23b601bc0ac809100ca18343058c5901861a0c3c1870b07c232f468883bf1a0a027468043e1800e476c16684eb18910cce003825d23b602343048333061a42cc3688291040e0f0604880651976094c06186850ee21a545ff91f123290efe19783c086671b541998189112e107c68143338daa001c8ed8c5902b20244032860d0c12182c06186830f061c2c2678b3f197a340c6889039083e341468783318ad2320459783bf06620ccc167862907c20f8c80544cf800e476c62c809100ca030c34387610e6a1b540ac8c8d099e0b34667841f19851b5636a8189030e300236ac00723b631640ac809100ca030c88f86830f061c2c36a8d0f1a221074682832f19011b5600391db18b2024403280c3223e0b348ed8ccf083a1a143b8870123b61b5466248978312062c6874007811a17042da8609000e097c87e46a1811a182412f8309063a313a299c24f2175001e0038d0902b2023430686090a66101426f84050c1a182c8558d4b082e104c64d88968a671a840038533011a2fca299c1590c1a16f42da86090c16034c06f841f083a35045cc8cab1a66151429a8b29165a15a4172853315521f1613e82168d4306240488065000e1fbc06186870ec21cd43508d3d0312056426746a1831202440328c8d0185001e0cc8007012201943f78bce8d131bfc139c7830e15001e0038199881210342038d1c800f0664046860d0c12001c26f42278136096c070415b813a0f5a003c18903320244032841f083a1fbc06186850ee21c040038ca502b6329a003c0910312019406186830f061c2c34087810cee107420f80df01a605643058227073e0ca46928caf077e0eec2b480071961089e048818900ca030c34187830e161a043c0866b083e10740ac82271a4a32bc65183ba844f0b34048818900ca030c34287710e021a24299853523aa345484c81f3190906660ac809100ca183430582270f8a06646878d03031640e468287ef1a22030c34187830d421c2c1398c808f8b1834305840b080e1f120ccc199044e056404687ef112e02440c4806501863354166860b0c1a40e403886830f061c2c0ac8091011a2eec2738cd91999225e30686091a5a34bc3178897059a330c66cc25b0c16026c10b8ba584fe03820ccc22702b20244032860d0c12182c06980df080a06646878b3f1a06062c81c8d050fde344406186810d061e043c186770d8e1c2c6408007002a0cc41998ba5197a0b3c2b48b2f04120efc314858907c2402a5d2c60b099a085c5d2821d07ca0292640c3c1077632f41f284cd17492eee69b8ccf077613341f28bba8333089c0328159080a02440c487ef0186323464086870ec21cd40cc83a9031210142678d4483333354305860d20721a1c3b087350d061e0c3858c8d0312101406f80d302b2024426781991a6e0f046674cd58d061e0c350818904e7056404882729903056430686091a5a3294697862f059a330c8ea8c8103e62532658ccc3099a085c5d5821d014932be1f28bab099a0b346614ca380ca001c1668081198607cc8ea8c80973b32542668b9c991b0b343444227873e10240488065044e343c64f818b1a221fbc29a8cd498df2e942668cbc844f1024048806503121fbc06186850ee21c0434187830d4206241cf840902b202440328273070105669088227011a05645f94c6781c2025c0bb4bf38c1a182426f4bcf980234340828187027a437a5e3c0c30d021a143c087710cd6)) (q (ReplayFast.packedGroup 6 0x17042da82b3197a331464a8bf919a60a540ac837d168218343048ccf180a18bc536415999a62cf430685bd0b6a18243058cc30a8a1a845348a7914ea0b2c24684870c56159c2af900a825718b416483e0818303041668d0e81830ccc16684eb18a502360038b5701ea2df2003c609011a04ac0ac800704ca0c24186830f052203040cc913503b610742104199800e194c09540c18256001c8ed8204800f04ac046860d0c12182c0ea809d000e058c01983db01be1074184830d061e0a440ed400783aa027433f8159016e02fc0958007011a1834304860b183e308c0608c2104c60c24186821b061e0a4401a819907b5030633f80071846307c0fa860b0c1a075481c8c2f076a056406080b7017e04ac0328207225a445c32e839f18690756095808d0c1a182c0ea809902c600c45ea812b040b081c0ac80070eee457c2b4916283b7183404c808d02c604040ac81db2396063c63241db97de061460941d58cfe056405b80bf0256001c04680650c12182c60f8c2303ea0f0404d90c704c6086c10e8309061a068c8534159825648440ea86530256056490881d5011a1824132830d05220c2418791db013a18340ed8163099e040433c8253040d076e046812b2422076c0eac159013a0234306860b0cfe08140b1803307b6037c20281d50d6d08160ac867f0c16183481c812b000e01942de85b5183e30bc61181f50492081c2a284170a6a23fc3ea90ae82b304ac0038777011a1834304815923b60994184830d061e0a441028c2d065202640b181010cf215a410342058256056413291db0b1a183432b8099011a058c080812b0c120c341488309061e001c3bb82050cf1195e0038777040a30822c6c12b02b202343048265061a0a8c18486170c26163419384cf8c1a02640468163020200c4095860904ca0c341488309061e476c0378065084245c433c80cd080a024c87180c3099e2fba2c6c12b02b202340edc60904ca0c341518007184d056609585c10b6a056419481db088f459487c91f4865303b40038c1882b304ac046860d0b8216d4304860b06520914184830d061e0a44223809902c60abc0188101063a086c0ac8678888f04ac0468609048a0c240038c1f04924604611432982560234306860b0d2602640b1803117aa0ca433f812b000e1ddc0328073040e111c20b8413228a163432b81f50406449a194c69302561adc1318329012602546624329800e1ddc33f812b0d261adc1318447040e019406186810f0219ac19485692182329a35bc60d013202340b18101006204ac03286090c160c24186821b061e0a448b886790126030c34086850f021dc435386950342049c5f746938cfe04ac16f8007184630c460f869308263442349c1f5000e30c404a812b215e0f0233fc12b011a43fa314ccbd0ad23442267c0650d0a1dc434a90b9024d04ae095915889131074236448586220682223ccdb196e15a467143e18912121480543298c1a02640468163021232dc5e88bf9065232521ebccd718e232da194c13521dd04ae0038777011a0194306860b025630a46008d110132058c8ba803302122f5c09a83290126094c2b48d0520720f6c6818405083a48446848d0f073e063c85a432982560f8412d8cbc8257023430a860d0c160ca409591db04ba10841e0809d07ae0f6c87b894e82570ca4003808d0c1a182c5df812b013a40e41ed8c2f0066058a095cbbf0fde0ca40038777011a019430684cf0132058c210802500660404084825b0d6e18a42b48ca71a4a30245ee81a9052a00f409a8d3502561a4c34b87810ec21a3435c811703c6111c297867f1a3118a66628bf9031a18a235bc065182a2fac6698cb51a5e063414a803d026a06a43688d490d261a5c3c087610d1a1ae408b81e3088e14bc691867f875a0e4a314c60d013202340b181090202001c3bb8065012a104c2b48c9517a22fe409a8295024e1a5c3b08687018603b462444cf800e023461783c100e23362210c6170c2a183433f43c1800e45fa194c32908420f0426791db227a03648ed86290c1a034c04681630062040420291a3052248446068cc90126442233ccbf923963122314c0071869133e003832908420f0406f80d3011a183430587ef223230d40b180310202042410d91372422133a210c0df01a6001c3bb808d0c1a182c6a0841d186a34cc0b185690062086c6644329880a037c06c80d3011a0194306860b01e219e419483c10c52476c89e86b702c600c4080810903d210841da90390cae301c5ed8093026a030c8d1868505223242210c543084118a633c832907821fbc35d432981be034c0038777011a0ca45a0841d0c5215a469246bb81e2101406f80d3011a0194306860b0d6e058c01881010212086c26783b52072195c6528c0717b6024c14a81352219133e20280070eee0194267809301861a143b886950da215a46538c090d762f72368c065182a2fac35d8cb4899f101406f80d300ca01cc2678c9517f2025414a80c32226454a35bc0f1080a037c06980070eee0194306860b185e30f481c916f186247542668217012a306c5c8821d018600fc1f29123014919e606f80d901a6001c3bb808d0c1a182c33c81630062042410d913d0d6e07a42979119083a1b441cf80f1080a037c06980650662133c6048bdd012600f409a90b48d6f037c30580d30c1a) (q (ReplayFast.packedGroup 6 0x430a046c08d0006097c304831d0612065c06491350abe02540038b5f170a2d8c208824f03520a0c10e820907b61b1a046c6170c2a075404690c30006097c304831d0612032406a8332811b001c04640038182000c04180c302524232061c109029e1232001c1a30006030400380c316f2336c62d83c101e60c446048bdd0206001c5bc848d0262019c62d916321b5030e001815923b6184c30b8325018204ac1e080c30253065485140c38182000c3098617064a476c1eb812b091a04c40ec818d00ce0264306816302020b2409486970ec21a1c06141d9812a000c8ed83d70c26185c1928bef17f60c440ec826d099907668ed860b22022162095c00716ca427c5a78b57031a0c440958b4b020604cc0038b4f00ce436a095c00716c62d9459d86170c1a18240b28109168e08fc8468221230625ec0ca89850aca15ac0958b8482b3068c0ac8c5b1a6a13c469941598182000c2e085b50566184c30b832503b2055c8c683b905e60f0424681310abe193c04a84cd031a030c0ac81950b1a040c5f08be509ce2f9a0acc55f013218340b181010b19030e04a81590186457466e458d831a1a0434287810ee21a9c34a8127052a325c622914d090913365f78bfb030603cc18890ac891b133c03686170c2a456a1e0c109029233fc84642f383b2055c8c683b9012a193c2af800716ca427c5a78b57031a0c4406186810f021a9c87582bc8093040c09981268007068c001806f018216d42df8049234600c4846819508cd02365b1856917110126001804901fa133c03785b50b7e432a024c0030182001c5bc8b89000e476c5b18569082609445a7806716ae060c04a825d16fa023406186830f061b1c3858049239e08741048015034e0ef45ad83e523562d1a024c6870ec21bb434187830ca209440038b4f00ce2d5c0c1809505220264306830f05e618bc5c281951682058c8c98b75020204245ad832f1696069c0248016840b182c8e14083800e2da2001c0c1000634140038b6d099e03f403686170c2a020c10284cd02f60524673420582ae17042da82b30c524632001c0c10b8216d4159848d099e1fbc07e806d02ae463430b8615010e020c1ca8131040a45dc266821d02f6466c0a4800319e1081606085c10b6a0acc24686170c260f0419182050b7a17040de806d01fa133c0418087013216f42df82070762053c1a38109006d133e02884ce840b123407e8157231a1854029901f07f6081467844cf8c2e1854631420583b244041db84cf04090f0624683c1029203f403685b50b7e433430b861502f5133e14a91f71929000e04a8002840b081451943c181fa01b430b861501064324028817a80070f040ec855f07720edc5ff818d0186133c34080030f02066438b84291769159e2ac82be8abf019c0348bf6899f030c34086850f021dc438b86950852049c14a8caa891b055c8c68099000e1834304860b16be2de45ab8b4f00d2095404a8183052a2e24209856916c645dc8ea84cd04b6086c10e8b5b168e00c40738045033242341db819514da18bc5c240c1818230e2210c1ab03a10b2620384131a8103068ac80c10347310462940c1834603048ed90dc834703040d182cd23b6312407a8cc8834703048ed90ed0346062416682c887c30e3423442c9a3b6316412e806f19a6332420983e119860b242a181e887c303f4035832f01861a143b887010702476c0378395072e021c02a8cc08347476c0d143db8f061a0c04680c287830f0462f80eb17290f0607a80e717690cce30b86150653428486442cb80da014c04342058c120b9452e40c18c2603042cd41db8d0e030a0acc407018603dc07a8c4a818330e4060820502b2001c0ed8b6c840b185c30a81d5018205640d181db81920354861804f040d05660608159000e2db430b861519ce05d40a48cfe83ab13340bb41598b6a03042de854501b6033c2e086090c1605646538d3922620acc604829514f20b341728cc50f8a28ea0acc5b50b820acc861809f099a05640ea82cd1739075614a8c1082b30b340ac41a3800e0b345b140c1800e182c060809b04b6086c0d18b53059203040d18c3d183e30c461484cd0c2a17042de85b50a8a30bc29a82b317da0a541ff820483470304305809b04b6086c00381d516da0b24060820103aa31bc8ea8c79008a327c034917b1a223414048860b0136096c10d81a31a060cbc29a8c01020a005c32887830dfe443a0eac0910182182c04d825b042e087426691d50312076c0ea42c981fa009c00f8207875e021a0eac00703aa2de20edc0c10136182c12d821b004e076c00f80fd01c20e2c04341d5800e2e242098b5f00d207520edc7ef018213342e085b50e0a0acc0ed8ca7181234cc5d880eb0a61076e30a84cd07fe026c8ea825b0c16085c10e821b012216d42de85450e0a446c0d1820103b6081c1648b9d195631ac1f280eb008a449462242c98c2a0ffc3048295181a2e3c60383e50a6a0bb45864207899a0804304860b040a0b245ce820719550816306860b040a29a2164c6090c1614d46948bab040f0f9452c858b14b9081653a83b714ad076e0488c151a821acc3518d2f020a0cbc02283e501d6029400b86550cf507560038b5f16fa2d6c5a38255008a0f940758199a3ce0292060c60d0c1230e40cc8307059a030426f92068183107c06041999872) (ReplayFast.packedGroup 6 0xb52604c5f708d9301e2fb82ac980b10bc22c4c018caa1a9c2b94bff885e115a5fdc3690a592fe639791890bf92fde26284a297e7141c2b24bef89760f2c2504bed8e7213ca5f5c5f708cd2f9e2178be589821152249c4c709252e065c0873a97c31c8c2254bdd8b520b5a5edc5830ae52f5e2ed85fa97ab098c1844bd18eea17ea5e7c64d0c492efe39c873b0e42462422585a10bf52eee091845a976b142c2848036975711c4225811502f52e9621b84a2973b09dc5d24b79895e2de25ccd1a906292e568c485fe9723048422b4b8f812a024c5be4b89a33e17ea5c2c72f170346242fd4b7d8a0215ca5bcc42d09292dd6131917896e300740e64b6d8986413416d8c66801305fc082848b00112da625d84a696cb01740e841918322061c5b24191832239b40c78ebe832306340c481911cdd2d960c581891d310e0e1c1865f8cbe02025b1c04300ce039c050804916bf198433b4b5b8baa07425abc50d0ac92d4e020839b07062d3e32f807e96972d2c7ca83a71f192d2e1cd83a11f212d1e71885351c512d062688b3f886e128259ec5ef0b192cee07e8b2f80aa407a052c0eb008e0fb405242e7812201a412a818905cd068e28a81a2847308e43124b2d898602d2594c5f10af92aa61a0833f0b9104ae14a812b21a2077a53ac33b06e529a60928925898205da47fc42f08a91bb6376872f091d227e216848e912f0694175868f03bd21661d68392863f0c7c31247ef80760e941f6807f235e028a3eac5990c491f1683083128f8303f43b7c0510edd1e5625686528f2310341df478f8c8e16323c6c19706051e2e25f86248d63069c10486b103891e26286856a8dbf10bc36f478785ba09023c1c33b06ed1e06283856a8d9700ec07286ca8ef300d40e8423b847618923bbc553039d1cfe39f866a8ee300d41ba476f829243c23b6d14923e605723b4c6810b291d9e01381cc8ecb189c1824763859e402a3b0d02903a51d7e2f7857c8eb3061c08291488eab010c0504753866a0eb41bb474fa056148a3a4c52b06ed19f6395848e834304140bf867b0cfa444433f812703420a4418783028e8f05fc01e81d48e7f198437e473d866a0dda365c0a10d96082239bc6110d8e0c5219dc33b0672172239ac07d0f861902364c64320451ac635886c88e63196435984f28e4f1ad438ed12f01411ae635c9033025d1c5e09c8640856317dc15942a9855216ec158471583164382004c09500110666047819885c701a4171454181ce4492207c0710a810cc620783308cbb01ac32e471383024412232c46508cd1c4619e90308e1713143e0453184aa14c2384c06b22ad1c1604791b88e0301c484440498302012237fc06d220d081e03882068dfb06048cc46a983021aa237dc08f21f51be602e81cc8ddf032c63e408180ca020203ec06500f901fe032807e8a43173c29045238b9e148a0efc06903bd029604780a48413024c104415d812205721c1c06b0705028604780a0877b02541de438180d60e021c3c06b070d0e16035838483c701a40f141e180d20782097c067025d04b6033812c824f019c09343bb812a0eea051c08f0145113e2e8844e889b1744226444b8ba2112a2fec5cd0bf918062e686008893174422445258b9e149228ec5cf0a39147e2e7851e8187182406146ed8ef21db2375c7790ea51b6e3bc86da8d7f1de435f469d8ef21a7236ac7790e8d195e3c486568da31e2438946cd8f121b32358c7710d611a463b886908d9f1e0463a46c78df61be2361c6fb0dd51aee37d86ce8d6f1bec361469f8df61a7a359c73f0e791abe39f87308d5b1cfc39346a78ece1d7a351c7670ea91a863b387148d2f1d9c38446958ece1d22328c7950ca11a4e3ca87588d0f1e543a746858dde1d92341c6ef0e391a0639b87628cff1d84356464f8f06193a33cc7830d5d18463c886108cb31e3c30846578f0e184232ac78d0c21194e3c586108b571dbc2d546518ed216aa00bc659002d193e328801683ab03b403281d48a6701a42994641820a019c869463f81f2013c878463d80de468a31dc5e920fd18e630490828c5b026c823462b813641221e9c09d07a502d604b80b483cf01bc0f343d5813a0f521ecc09d07b115e6305857883d701bc0f541e980de07a20f6c06f03d9086e04d821a8427026c10942158136085210bc09b042d18a604d90088433026c10c46078c1219022c6c6090c7515f630486388af7182431e44578bae115a251c60d0945129630684a4894f183425344a18c1a12821c9c071072502160368084811701b4045452d8baa14b222ec5d708b911662eb845888ab175c22a445b8bae116a2bbc60b0af515ae305857c8acb182c2bb408780da021a2afc5d30c0d12a630684a8811b0ed4046420581360812266c053204107be03781ee800f001c5c4448d800e2e12242c0071701111e0038b7c87b7001c5bc43d7800e2dd21e0c00716e10ee60038b648667001c5b14329800e2d7a179c00716b50b260038b4a84db001c5a941d9800e2db20ead14b00f9068e289803682e703bc877417185b208f20b1c1730c4605c20acc0f3090904ae0c48069052a4652094c4df086e129a061c6450c7d023600185c10b6a111c046800304be4292046c08d0b6a170415740c18dde1c42046c6170c2a0754001825f0c120c7418480c901aa185c30a808d0652))))) (q (q (q (ReplayFast.packedGroup 6 0x17a48368d531db21eea41dc83b0bd62d4c2ac90c896a717ac06b80d500de0ae42af82a90c860c2241dc55921da1f4c06b80d500e201b441d839d075236d46e986030c0a39141819054907720ec0ee854d10d90cae1958b52a1db1f4c8768f3d8ab2201a782cf0503ee3cf2876c07100de01b41ce83a91b291f4e3e990ed0bd2433440750ef80e211a2876c55908de201a873c5e921ce43ae2ac87caa1cf11bc86687cea15b15242ab90aca1c71ff40ee881ea1bf07c40f98dae8fa701bc7ad8019004e154c0e8854d00da1f4c79681f31bb51f4e86a87d2a1bb01c40368de10a6a374286dd0cd06ed43560388fe90a6a3fd2864d0d5219a432286ac7b3219a11bc3db4e4581b203540388e4509bd434e03690d19d06362c09c8ed09db317a48664e8580de01b46cd8e3b9d0a04e476c4d53804a006486681251aa61edc23785590f65354e037806d1aa635840a18e3a9aa701bc036813d026e354a866c071219710bc23447bb8f76154486487b708de1eca864c47308fa21923ddc7bb219211cc44481dd1081432623987ce8f771e943dd87aea187036406a807119ae190c26f85e91c8b10dc2344d639b7204ec6b14e3d8266358a6bfcd7f027204fc71e4d7f9c8a04d473946b98d72078a6adc06d1ad635fc0998d5a9b8f01b46b582951b8d4306174906721770c4c85cc6c70f3d312616e8c48a16b1ecc0ce884e8f7707743dd50b3897a1892857c1f503e63c32856c83b03ba21b2855c019004e07425adc62116b50b8e12482e28cbb19740f050a9821e042c0ba50a7834a095c0f050a5809e03e404250a3a05e0e4a850c6450af9426619b83d2a12b17c42c6449b8936422a387c3bd0b261a04387509380ce063c8c3508988720d142e4508389760f0c5a0507f81f2021a83ec6850b25414e0ce904997321802823c50d0b4616845ab8579076a0804247905305a140c632a86a70ad9408e0ab82d2a0431dd43a2851ca03f17b42be500b8b120fba804c42f1fcb17dc2e44e998b0a3a627d8c05101113e361a88f6d8a021472687c5f105f2343a79ac43709423afe614846c9d330d3c28e4e878ada4314318452386a2304a222c5a5088a148a737c17702ea015c05a4e6d879610021f9c6550d420fca714c4ad098e123a3f1c2dd016608fa3c4c09d01361e22011c0230fc620c26f3c5ed0c71352e25985d1050a0bb465d47e38fc633226a4c1c10a4934f604e80991a5f12f425247e198f213d2011cd2f0fc21fc40114d2d8d5a11225f0c6470c491fc626082db0fe1204e26183fe8047034c06880cf0046025c04c82db02ee058c5b684ab097a0454409487d8b1221f2492c2db0feb025c04c89248fc734b44188be110fe1f8a3f8c5d7179d1fb604e809b0fe91f8e3f185df05b634f43f684b308e217ec3ba8721012e02640bb8163097a045469487f08feb16142c087f50f021fe26a2c0970036026c01681d10481350604b809b047d21fe16c887e9a7b025c04c84c102f204841614d398bbe17f21f0c5f307c12f866968be1106134de2e682ed1ffd34d604e809707fd34ce280851e9a5f0344067809d0c120c34001487d813a026c2c1858710f92f8616d80d301a2033c011809701320b0c0b1817716da045409084ab097a204e2e6880d102620642c48be09a5b0aec16d8a689a5310b42254571840615c268cc09d013212e468c4d25896a194a68ec203076e34747b64d23822a058a68ece87052a3cd2534c0970056006c04c8a6902c5346621884a69a2b025c04d82409a1f191c2bd4d0d8c92335a5adcb5b0481342635386e69a0b0aec66b4d038caa1a5428e4d01848233d600d802d03a121fe04b809b23a521f643f878110f912a604e8099086e134c2544ced8fc2160c4154ce7813a026c2bb4ce38bbe0a6c2fd8ce18cce1dfa66fc4c70921337621b84a699b700ec03f91af0df5336675a8f67059a3e9266bc5e90abd335616c827d064d2f86238842d17c2194a669cc1b089133362e68b88999317a4325855e998709840d981e899830974658493980b602d2498c93f12720d3c4984cbd8b06162c8494cbb8b06080c3c2914105a132de30c8613196b06e40dd85c8996306ac0f44859866a21621c3c413065e14d41c34caf87aa09bc25d8ba4995717843194ca79f620e947e24ca384b6328a652cf7b04b63e5a651c231193f06b41094c9b80a602123c9c7930ee5325e80285fc868310e423083410b913256280852299230f941ef8de6991b0d3c1db8fe4969f2d3c1c04c89857a157a32fc07108d50a76204839f0cbe0e1214bc2970b460a72642c05d0249320612f828298fb088438e817298f31acc32c4c7581e2101c63245958ad21652638c09b04c60382637c26503cd31ae12f830298cf043c845471d8e3a19b2632c06721bd318e030852b03a1317e28785f50b91316e06f80cd03d2007c0434c29883630a262cc181222a04b2629c193189f098c1814bbf89662efc2794c4b85da41f2624c4c3016605ea622c25f0619310627f851e98771a1c3a14c398d661e7261ac64b0c4930b62188454984f174c6134c29867a0e4a3aec6d50eb90dee059824286e30dc4010837a984f19243124c2380b60fdc19b837298371ab432c4c19898e12b427a4c15897210c422b4b8f8afe2e3a609c7210e8a14742d2844887e312dc1a983f0982310c422d4c0d85ca) (ReplayFast.packedGroup 6 0x39d4081806f1dae0454213803d072a44cc34882eb022e3b3422086fd1de60e9477c4173865e06846b280711cea040c08a842700de3b5c0b9866d0cf2198c01e811708823be403780711dae07d41ca80d70052006401383a51ad61bf41bb8ecd0a3206940e2821d043e084c76d41a183423594197813f00e201bc00a8f571d363e4c08190d28343005411d8d65065e01c40378fb71eae3a6c08181a1061e0c745df91ca834301c40d08ec100e2349c03683d701aa00943ea84bd211506860388e9b027e00f439f80711d3601bc7ab80ed01ae035406382eb1e520a0c11b8ca3043a38ac7ba80a1059a06847eb473f82061cfa869c73f02e5430e25d83fe98fb0b946cf423b98fa0cbc08a816318fa188c310861d1aca01c403683d7065e08ec00a813f01da00f406b80d500e201bc7ab8e9b1d823ca40c081f303aa1cd41878291052a0c0c7eb4c7d80e205a463e80151c5531f61978d65002a01bc0388f5701ae031c01382dd05b6084c7ba8c7d05063e4a63ec13f01da00f463e50ad83e63c3a3b3c0190ecd3596038806d065e35946e8401589d60052855c0930352193a021c04301ce028a6b2c46f00da01c46b28137022a05343db907789822ffa7d5c47b111508ee00c80270476073277ac2950d510c863bd8600863f1b1c189423981ae031c18f82830b3208e218fc321063d3b9616e86889d3b06940ef4e4784063fe2332c6650c01390603885c30b6e11b26f1c5c71bb316ec236432f865e375e262865e912f07cc44b4dc784023fe26cfc7931245367611290b69b2f0e646d542e383e20b8a183c071060d363601280190bae0492046c08d07b535be2578d289adb3b941cf8ee29ad73bcc1cf8ef49ac307cc78b4d53897e23fa5dfc2951fad211632887728e071c0c88e90332242002c8a4432f8aae0cbc23d882c865f0054197806d1bb51f3e280857f0a3d1e8e2e185b708d11c4e24e908a8a8302442a0432f865e0054013871307421e8c5df86010efa1dfc35986c709f213cc25584ad0f9e211440a8c2d101d1f3e03787cf11392d4e27f851c913b03b40378e9f1eb63cb409c8181007e069403e81d50cd643cc44e83130ce70954339489d80de3d6c12490d503c121162958b648f9f3cb40f98f5a8f47155c4164713865e155c389801500e23fa2389c47b08de11f444581210f790cbe00a832f0e251e8625f8bfe8e2701c4732432f802a0e6c1d08e63065e1e8c38990ab1ca11c4e0378e531c7e155c0f987a10fae18043be8e6b0d66105c12b871309f11e8e0378e530aae0da42958e5103e61f5c3e68601096a410a197c3a1072a0e6c731806f1ca6155c37e8e5103e60cba3a4c39b1f5d1bf601480190e910cbe3eb8bbf0f9d005619783a916a60052344c5d50c49123609c8e40884f01c473a81351c8d0eee2ed8630870f0f2c2b24015865e0e941d480150846109c1ca855700e200a400c8fe31df60eec1bb838706e90eee0388e9d030201bc7ac80270a3214ac79581f3007e0bac0d2866b0cda198433c86fd025a07140058295043a1c4c7ec824f0c563dda1c3d0cd06d217cc2ad432f802a01c4036832f09e235e2197c01500da01c46e840c18166100a00ac427084a108c1ce839f002a19342cc8645091a1e8c1c3848300de01b40318d9d1ac2367c6c6849d049a365c04a832f0776030434581811ae50e1e21b848300da1a2424e8de1070e375a344c0d701aa01c40368de308da14d42fb85f30616371c4224387865e0e1c34483ba911318043b98ffd0f4b0b9483b47a3884e108c1ce839f002a186c3268645091a2e9406a80d700de01b46b48d9b1c8a35b42fb853106163712246c0d901aa01bc03680630052137c6ce8d6b1bc6095c29a848d1ade02440c3868b0e0e1a142c9855d04de0e1c6ec4015802a01b41cb839f073a37322cbc18721c1123606a802521150c6615985c708d90b0625d8b6902d20ffa00ac02900320e5416083770a8e17541b9839f073a108c213848d0aae036406a806f00da354c6b48d9b1b72005472284df0bee12ec31287a501ae035418c401580da01bc6cd8d690c4e437444487a3113a165c30081810efa1acc00a42c1873e0e740368d531b72374c160459780de01b46cd80631bc2437412b85968f4b43743d28dc49ba717bc86642c18bae12342ab80d901aa391426f85f7182a12e4160862486330c6418542c185b60484160448d81b2035403686090c1a137c2464db58c9a412a1c1c7bb1b69005625984f4800b005400283829a930ba47d34d0587ba0de23e9c5871a911f46256908e8f770e7c1d28faa8f4b0a5442245578f4a1f442ab87b30aa61eea2abc7d10aae1eac3ddcd050fa61eec00c802703a23a140f990d29a0b1e9487547d38f4a1f443dd806d1bbe430c3e98d7d0ab242d23e9c7c720da01bc0368d9b1ad2006401390ad03a2362c0f88daf063a371414a87fc8f4b1f443dd87d30bd201c40378019004e374c1cf8b531eb234143d24dd3872a01c40368029003237441cb8dcd0aa6436a6a9c07100da377c1cf8fec96a701c41cf8e9d02723bea3e8c7bb0fa6197c2f490cd21860ae45a987cf0aa61f44875807100da00a400c839506a20ddc6e6839f1fc52d4e038806f0032009c79e8b53073e3d64682c55303e607447954b5380de01b46cd854d21c520ee25984488f77439c41d864b1a0a)) (q (ReplayFast.packedGroup 6 0x470a696cd2d0e9541ee261907aa3f340ac7b651f783ce151287dc50b21f547d62378351089147ce36a86f4a3e310b466951ef86a6304a8f4c1c1200d470e8e18725089125f62c1897ca3cf007c31e51e18d0e1dca8efc4ff0bba401a8eec57f0b06257a838c2df20e147660e0890e8d23067434851d58d8e471a669c5d119a5474e081834aa3a328bc2c58a26a39f11d42ff51c98be60e342315199a332279a5e5cbcb12cd470e34a8f6ca38317742fe51b98b9a46828dbc0fd050546ce32a86a7235d46c62a6855915bd265e2bf8996a34700d401091a2a35b037c06691aca35f140c2c5856c960b160c2c089589363194c36a8bbe933326c42c38585133126c64d885891609265e2c18581132d46b6141859aa34f441c2a251a3868a0cdc327519f8a5a15541b9519d84d208f28cdc4251f5d46662c589e0a32f16145964c018b02300260dcc1b089d44de89b8a2ca32b0cf420d83d4a327245448d89170b1632aa8c8c57f0cad463653685ff166121162168844a30b14042bf9183a056147a818c5010afe40c28c0c5f30b9145e63049178a2ff027421a845508ae0cdc08e8036a2f711ec23f88d697032e0427a51798bde17228bac03304dd2eee25f836b177545c62e685cf144145be17090f490eb005443a4871802a21c28b6c015109d459617490f490df005443751638b9a20b28afc0310066086c06f826ea273036c06e9138a2bb064c184515b8066008409251578baa02cc16e84c30182189486ec59921b9454e018908aa2a3055c0bb436186c203025bec57f16f945368ec85fa975711c45d58600a2970b1c63951478bc60ba431951458b3e17ea5d5c4c30eea1c845d551438c8e15f289fc5f30a89211628185dd108944f6356874aa273086c01a826ea1e743cc3cc513785d2274289ac7750bf944c63ba8600a25b17a42314c018a063002893c42d1c5144964ee89db13ca279c5fcc42d1c52176c5fc51238876172288fc5e72141446e16f8d9ea23310ec604511798261dd288ac43b0225444e2638d9ea21f01840e84ca7994e36e2885c02103a1441e2d68624a20b0e3476f510188e2113a87fc02701ae086a87ec27b048530d62e98c348f271e4c2fd50fb835a14b2171c53501ee0b8a87cc061080543de1b18402a1eb2e642ff50f3a312248a876c5cd0ba2283a875c27d1c55439e1b68402a1c7195c3ba892298b3019c62c4807802a201a870c46f08e22b8a86ec52b0485219600a8864a1b706b40e850d5a36a18ca869c5db171142b68cf8600a1570afc67b507f88de11c44fa505388e211cc46450098be632d27ffc3070fa91c3e209870e9f1b11fc8294c4b8bc6312a7bac43717d50a76078829c82570954095433181e20cc2779c069215539b62bf8f8c9ad712ec73647ef8bae4022249c4ad092503ae07587ee8e8f04fc3a3470984a61c22382c03b0e0933562e68ffe992b06d47794c3d832a35aa060c4c3018130c63268cd4985f15fc64a4c2185d2419a024c0670091081e07e82068df7039437d46ef81f61bba60fc0910c16183404a8c31207230bc0498c2123b6307c61e85bd0b6a3dd2839c53510413d5e3238f56822306540884c578a7e315a3f6c5890fd94156322901ea043013c83f4fc3857633227d5c64320a918a613086289eeb14d42a288208f9307043e44f5785f24252782c1c10b0e31025e3c25d03d907ee0e0858703f6310435ec7450d792d3e018801d03a100065e38001001e2d3a3c7c5ef0f1d3bce15081ea8f8706ac0f5465d8f8601fa002c0050cb93b7e2f78edb886e134c2314ed789a62e92225c721089524be6bf8db88e3b0d4c1a8892e893700ec38e41118222126a4a8c8f300f62542760c43109453a6e075840d033139d628880368e7f176c39f4e2b8c9a166a316c1b30c591c76072871d00f93826088849f2115374e78281f521592ca61848b29060535ae20e849d09bd359e28983c90ac9359616d8c798c8e0c8a62bc5b70b5e16f42e181b703bf09740f441c7834a077c0e386b58cf21ad25dfc5850a392cb62ee84ff204217f2422c8450bf9227603884710f7a11ac262855680c7031c00c8b2c802b0054031889d07420e7c74f489d80da35a41ce8d668f9b130c0bd4767895e10b4224432f8eea12bc216832e8e7f41cc31842e3834a0b8a37ed0750c011a4663c84fa8cc70a9414f85c8869706041a5464f839a14b2213c4c308010cbe3908448802b375c2138015065e04d408a806d0aae193a213c32f002a018c1cf839b074204541ca80711fce11ac26286630dfa18043be877f0d661b1c213466380e211ac06c80d50cc5109e0378f5b1e5a07cc44e84f8802b018c197811500da00541ce83991b960e5406c80d500e200a400c846b084e0dcc331cc151ba6137a327c14d0f79109e038846b0f4213142ab846f1f5500560368d7d002a376a1a5c0f318c908ee3228624847316e42e382b283433f3c7e185691ed105ce0c0811782064522031cd65065e01c403781a11dc63b5c0b98edf00c608e408b82371d9a07cc03887cd084a3be208bc07118ae01b41eb8116847301c462b806d07ae031c00c80b5022f130c11c406380e239d4081806f1dae0454213803d072a018c01480191c12023c072823b0cf60284051821d07ba1d9c76682eb034a19b432786630696045c779844106e508ee0388e0901ca) (q (ReplayFast.packedGroup 6 0x11ac21c8392a5fb053416352df9432131c96f52fb95de0d3459352f98bee0aba581ca0514220d344fb432f8c02286c1978a1095bb2b743008aef16622c9c9418b1295bb1dd43be87210d662b743b38ad5242e2be256ecb0315ba13ca92ac2e51f49493e05988129f8f29dc7e350d585ca435416a4a65a4aa2992544d24f151211bc551524f88e2493a97bcaef08de2c9a53bd2e114ee1e5c37192f71ff2299253bd14725e6178453b52f78dc61c843b38ff914d54bce1728632a5c30b945a14a6d8dc61c8453687671ff2299a536cff914d92aae55592e09f8f4bcc5558a37a5ee2f5c3ba87210ece34dc51b4aad957a2adc5528aad065e41e279dcfa51f060c447734f1b85ca0b426d3cf3b215e369a6a4c28f0675071e7128fa51e8a36e478c8e8f008a09540f98295038d0b9e6a482e69d6f017c09242e79b763e9c7a38eb71f0a3c6c07790af034a0b9a7ddc2ed14690a7678d8dbb1e8e3eec7e3803f215e0a7297bcd3714692aae2638aaaa5e72fb497952f594d6296c532928314994bce87992e0a5e31b6c3cc410d821604342e452efa116058a976c4bd09414bae21c8346a5d313147ba52e7850a4b960ee903ea5c717dc23452e1952e2aac551928315114b7e96f90f313ea283c501928314314b7e4fb8a1b140a4a0c5084f699f4e3adc1668f68a5ab109496a52dd93ae27744ec89db098e4a0a96dc5dd156d4b6606a830905514b5e21f84a29ec30bb44e14eaf9ec23e041668eaea5ab0d342378fe6a1e743cc1dd52d3814e08fa968c2e91685239e16e80a704f608fa240d2b30902255a45ac991090222c682e88b4915b22c423a8479115922c64c4848111612366473847508f22362473cad10902239a967c35123f11f9600a87e49e1b08047864005873e0012966c39f00013c361da85728adb14042b64e7d9b0639f47818f0d1e2a3bd476552cb94f217ea18fc26b063d4b261748312a58f3e6c71b82251e610d061a08346a53f47644ad422fa53e08ba962d0b90c654b0e1a887d2a5830d4c1a88ac08cd3131433452bf8b9a438a95ec64d06494aee2c190e2a0af0d6482b52b98c9a413c1935241881a094c0ed4e7589624902287c50f1ce94ac62e792b0a56f231c95ad05d141947a6280857f23d14ace4ad905d11511e4e2ed879286430c8428f52b18b0e434a49ec4b312794abe36686f2a55b161c2bf89bca55711fc30043218d2a0c82954c4db0af94a9e32290949a6734cc30049a18b0e15fc4d04d33a00a34ca33ec67d0e854a9605787cc963312cc2568b188e771b5439d4add884a2b72902c4b324094a8e2c5897ea54314042b7529f8d761d3294ec4b3095a2c5294dc4b3095a281a94cc1c1114d1a7e34f8740a52f077429c529586be489a949c01f006204928e1d05d118d266623791c2932f265c4cc51858b9e46128d2d1a508cd4a1600f803125094a460ba817711c7015c09248dd91c6499c46e528f88fa2b4a946c43922f14a2e2e690d2a3ab06748ea8610a51310740ad5287876a0d241fd47e1833a1f82350c46f0d414a160928174a5070d34212846f2503417c3b347238e5e1c8c3b3527f80b605e2348c4250d2149f6262911ea4f712f46135279869a334a93bc26b218149d62618c26a4e712d425989f8a4e3195c3cb8636a4df10741ea526d896a438a935c15702e949a657f90d2a4c31cb466f4bed89664982350c42d069a10943508767076e1c849228beca4cf10b41db926588de1a861a6842508920fbc350872494b3131482a496f94b216242c0896e94b329642c1896ca0870d343b34fdda08617ea57bcaf70b1216044d04af795ee160c4c94b05960a3f744b15003885a400a931c01f006a0dca930c4b5095a2bc292fc5a119a52bfe57f85810b06265266fc42d19bd4976263897aa4b711cc47452598bbe177453050e7898602bc873525788f62b5292ac46f1499494e2ee8a28a4a309ac189507fa0fe27d42378a0ea0ff41fc23d89eaa49f11ec54048e991b611bc474524d802a1eca925c4b3220149267478f451b723e0c7738ef51f4929e62ed85df0bba29e2327c03500421424327524788f622ea922ca2d098e285a921c41d223d3f762c48a009de310bc8bc4eed9dda3f742788ef09ddb13a42738eec9fbf3bbc7ed84eb1fbd49063c2872b200548fe2ea823aa47b0da491dc33707a92c4658885810b062672588c9bf0b122c4291cc425201548de23f847b20ba2372348c47d0d2148d623f847b20ba2362587cb0f0b02160c4cd4b0f937a162458752278982489a57fc9ab0b122bfa85dd0bb0c6548ce81481cca463055c24a49b7965a26da917c33707b148b62ee8ccca457161432c5229822a2ffa913c12108b948962c38b2c95f712d42568afaa44712b425a8b00a44329ac55582e91661487e2fa85110b91487603d8146a43712b450a436b897e02bc1b58402a43317348565217884a13ca90ac4ad096a2a3a4d3c583134d484e80285faa423017c1ba497d8afe25f2276c2e9242213b427083152172419a908c2e90bfe45943b984e51ffa419a907c4b51611483625c84312417018402e845aa4130ba46cf50fb85d2406a862c58b235e43146554af38b0215fc5794215a1f60852903c3d921d6468a902c4ad133d41d683a85fca40717748d05201a0862f5a8ffc34923fb15fc64b8f6ca3f7161c32b51c386a2) (ReplayFast.packedGroup 6 0x7b41849021249239f445a8d8f11ee0b947e44f319272031c02d80971d8b26f43f74eb985ca3f7a749cff30e7d0b8e63e82e2979729e45c449bd85163a4a39ac06f01ae4b620c8c59b0c3a0642358d11920de1fba316cbcb12c50646000862d17e614ac29390210baa14640c884c317f60d6c2cd86130d6226f481091bd0e6a0c1415f8eb91512495c7f88f5d18f93ae61828cb712cd1cd6098829125fe037c06e8967061241fc39a4ea185ca33524ded021237a26f2358c2c7115a3d9c6dc8f831e323f047e68253007e07dc2b486b0996f3f347d282e5196d1cd67508cb705ca3c847ed8dc51f163af474b80f7007e1cd2750cf311f3637847628ea1007e03bc39ac1f70e6926f602d8349204226f41638175115a049466c810d0bee0c124deccdd098a3ae4743842b12ce26f45448c7d1fe3263c23789a2937b26f47f84ff398fa32da75cc2bf02a53a1e2fb91a508d203741c94dd99f0236c47cf80f700ca4b320dac11b08763764089419180021f943168bf30a56149c02d80971272032c06480cd0b362164309861b1d0e0d740c8930309be00c4845817508a23ae40f681b50fdd22d645a89c09d0f24e406580c90612033402d902106e640f401a833903d23a1c976908b20fe0cc460482be9d0f40842628129156a46f44564ab59fe62ad44deccb718fa26f42c589b8996f4a8c4c04ab58e7e26f44cd89b9156a2c3c28185e1196e3a1a7f9c9c113762c4457c922c9fe325942ed873f0bf61dd43909205098e11244cf4eb99bb206f2316cbf30a56149c000805b042e032c05a8bfb042e037c42c85d5042e032c13180df01b60864316805b016a130c75c846a9ed710dc9764eb98006408426f8129086e059465a85f7029a0afc92488ad915a23a26d3c4c71359363e6c78da6800314ac0004e93851a00da3e5c0150f953a46238847f11a936f675c8f6b059a3ea255ac6310c6e17841728ab4996f1e743598ffd096a13cc21283e315a617443c24a3b94764b6c55e4add940a2be41f98a11260225442d0844887e72ce457783f3164d25462fd877d13ee1acc90b400181663a440008c23066e130491e83d9083a10c4251816508ad23ce16380828323130421884a702ca3052000c19115ba000416e902109821754163867381061f52105c19d096a3d220c8ce9105ba08f487f8add06ba000402d80970a4e0644105930283230b7411e859b11e6184c10d81b91986130481087ef085e0c141628cb717fe05947f892491b76064453b89510c5e19cc6de813d1d253fc6262846106623f3e7e482e51f9e3fb61768a3e9f9f43cc91a847b0b162a1a7e4cfa312a313c477048f38436184c0dc8cc3098202cc81087ef085e0c141628cb70bb2115c0b288f31f9236ec91b84e915de25446bb4fc99e7628ea479c461066248dc577847d11e53d2621284fa95bb0004748805b01660b7481085d506e600d47a48add1f8f09dc2cc81e9011a189256ecf4900b602cc1b9803505ba08f42cd821b0c26036c06f826300b602cc1b98339066a40f41a48adc9e3b0b1c9244add85ba2b7478e81651f7b04a42354f1d82ea422c16392ed098a41fc79d8dde95bb02cc16e8f1d02ca129c5f68adc9e3b05d478e908a9e93016c0598373006a408430d84ab097a05ac2cd826904ee07a47a44f879e8a3c640f98db89e930ce419a834915ba3d242628c09060a0b141988f5d89ce29da7a4c339066a4b8c7a448e9a4b64a3c47443319f8a3f047a28fa51f7236e47e68eb504ae14d40c4833095bb495c56e84c518120b147e284eb1dcd000682e8000800b0584253400185ba000411e827700b602cc81085d506e600d40f48599011a18940b780049e933bd454482e315553bd663e90c125e90006748805b0166000406f821b006a41741b94ddf831643cc4f24a3b957a2a6455d85cd096a16045c442e785ca18d48da82d480034174661823304023a4402d80b3069240841b9903d006a0cd419c821b01b60914131859b0c363bd400084a702ca0012171c73f1b3e0bb414eca3d0b1628ea0c5d19913c50016810814c8003422c26f80011512062c60482bf000a3f1a0c5ca891bbd0006098829d05ce4bfc15f80011d6218bc75c400194ee102c048818b05c63d247de8dbd1f0e01a41ce80ef000129de7e4862f1f450b9e6048a77057e001631784191e2a3e7c7d18f811e8200146d8429da5fe0afc14e8fcf0b1e0b9a6efcff71e5e3e647f88fed1eba377c7f98413000b14d40f880049deb02cc1008ef51e3b4bb42628f1c87e716042e8842507e53e163ba877d0dc61acc2798f85084a3fe452e4f859ff2293a78ed2571e392be625984b515f13d1e3008a2e9e3b28bc300877d0d66281425a84f3084a27da77ad25709be2ab46048ef4800b03bc0024ef597da495c53687752596463459c8aef164e2c4c774c58124cd3a462838bf30af2083c9844dbb9d223d1c7c28dbb1f4e3bd477446739e923c746de8e931f0e3ea40f880ef0ce50b8e3178f151f3e3e8c7c082e31e81363e0fb81f11b1d4c367fc89d4a613308c02d917f10ea4c243d9c01510e2213c3d9930b85ca3e32984d05d184545fe260917ea60f057c0ba488d911a11c445253058bee10ec14685c8a607130421a8037023a115a555cbed15554c06356877d1ff627da97bca0513ee4b545085257a5ee11c492b52ff97d6)))) (q (q (ReplayFast.packedGroup 6 0x259a2b8c0290002193a14ec4bd12460b8c3ba84c50dc64bb425183b502ae15c48b9829c8ae3248c3ba875b1a6e25bc51e857112d11aa61e383fa8b773d3c7c58dc51dde1aa474b44d187a22fca1a3cabb130a2af455b858324590cfe95d88d8862313ac19f83111fa6370c1cd8fd6867f36b47c7839b1f2509166b68d7680530914283850b005202b4059809709a20d1c19f44d1848a14a40598029048a141c1ec850b0b6e170c05682dd0a8e40842ea84d1047a3f1c0b7816b0b8a170c04b8b311bb221c42dd4dd997da4b742e285c318fa131472085ba9663025c43a85bb822600da268c21b07e7036c06f84df0726118a1a3c4bd07e5091683f8244865f131463e4245800214b411a8579046e072401480ad014e02cc2a380970baa09141a3832f0726428c06f80dd083e166c1848613135e0afc97b84619f4a3f2c3178fcc87e710fc0b0846124de129a1e6cc7d1d890d1e25e860d086e172423085f709a2201c774432f846e08d405680b317da0f6404b832f25ba0d1c21d833e868f025c1a38871006e0f348ac89ae868f408463e84c5068e16d423143478b9217dc18282bf0f864b8453b862f1b623d947c08fa11e821eec2b481f512690cbe5f6809f065d0916000852d046a15e411b81c9005202b40598547013e09148ca8393083e3dac1f94245868e0912230c4bd25da128c1ea8161205d0d1e25e85c1012e378c26884d507aa04a40b0833f900e00da122c09f17da0cbc96e9021012e09144388037137a0c1415f82e51d1a36c47b28f811f46042c0878eb11cb2061c09a92df048e10346ec42458b76171c63e84c508c500a683f82450a12000429682350af208dc05985d500520cf419f859b0c2617241a3846125d90d1e5f6834716624b742fb83cd860a0afc92a434797da18043b98ffd25ee4b7463e85d90bee0c1415f92f30c5e3e92014c5d50002151c284852d046a08dc2bc82451d1200a405380971e06183421e85c9068e0f342fb8ee9860a1f0c13380e109aa2ce60af84a296632fb4593c9f7166228145938ee916710cae29a832a9e07027c05983f2848b1424000852d046a15e411b85470b8e16ec1228c2908d13b160c5873e95bb31f45818adc9d1730a40ad841d18113a2630d859a848b171c01480a70166408404b809f068e166c30d8e89094e4bb40b2815f083e053407082c7048a41fc7e68e5b1f823e0c7738e8f125e025420991d29d1341fc1f9cbed065e4b741f98d8f1a9631f26c7d1d11455352e92284c70b1628521f9cea125bd0cbe5028b03065e0fca66ace8f1b723e0c7a286a91dcd31d6521847114992ae6263894a8003151c0004a7b94fa2ce45898d1d16611c3e2fa89bd0b910fde1728fec86733fec3be86b31e922812198c5690e1d0006000821d00b640842ea833901f6166405a828309860fdc1b4835b01be097412f808d0c4a05a40b68393204241fc97e8330947f0b841018a7a946f28443b38a1a867314ac2938001043a408419c8c23066e0fdc49c80cb019a1cd41498a37057e07b4436891b147e246c1008ab912311a4625a86909573248c3ba86e312123fe44834a37843a3cc24dfc2e524a241a416a43398a56000410e902106720c1415f89bf06d224e406581ed10da246c51b8a3f99aa247617682e5123928de00089bf06d2087449c80cb17e6085a4dfc339057e0c142958001069228dc3c08c7519aa26fc1728ff7147e352c55c49bfa0fe0b8c262862f1ed626fa66acf651e2a087c7c04c75857e14ac92b8ff2946f0ce415f902119860c1483f9248937f4b8451b486d9b1e360c8578f0286730ce404b805b000208741b48939018e149c1ae873500063b1241dc43125d90ce6000821d067221b441d8265061203740cb839308d520ee02d8001043a0ce4436809700de26f4295852706924084001821d0c521e042ea85f70b9210ac21b907f043a18a47f989bf058e04c47448c75107640047fb483b8c0233543ba87210e5a20ea63acf8b1e42087c7b7483b84b220ec0c68091020a0b347bc8f7b18ea3692744ce831d12087c74550018966334c2c18a2a9fef0b94551483b8c5e400441d4cd58c021dd43908cd50e7e131c41dc83b05ca2a6a4dfcb19137e2ce47fb8b26937f173430087750e42112432b8583164921b601a835b03d2032c49c43398672025c02d80010a4e14ac10e8735016a0d6c8ac85d517e621b2437c19708d521b610e884f217e26fa39ac0cb01920c2219cc05b0672130c1ad8734909f219443a9163002a213c436886f096632f61728cbc8e6b025c2fb906f058e1cd44de82aaa0df408415891bd0b8e33747434ff78b06334a19cc5d500b60dcc00183390bee0cea19cc05b06e60ce419a8ff09fe73e0c78c821f1ecd3fc62dd84689f93080c5154f5da1e631f40c54e7d84062ce265bc5cd0c021dd40dacaf90cad0646172907480034084000805b032203ec05a83f705060974046825b0f02097c06f80db01ae0d6c1b484c30baa149c29585990c4a05a40b681b4937f26f40de8037135f17dc89141b587260fdc2618129094a016c8108097036a00dc0de828b057e26bc0aa89be8343131c0d041b5a2320afc4d781b5137f22b465b49af938226fc4d289af137625cc14288458b9a211245ac4711311064600085270a560644611833707ee24e406682931272032c0648f31057e) (ReplayFast.packedGroup 6 0x8544d68b26865700ec58184c3097a12ac32682db0002058c84580c9032606541658325194600a451b80b511920cac58888f111d62374476432b994600a4876832b0a8128de25e84c300760b6c326800102c62c0c8458193064a328c0149207064643b425582b52136151c53d8547097a130c01d82db0c9a2c0c8458193064a328c0148157095628da581c03116e100ee32682db0002175401d86250b7a14b457fc30702ee05ec04c8b31021245ac02f800315ef0cdc01b46ef866e14b201dc4c3097a12ac00082db0666193401d832305be1bbc5f98ab7a0fe43b4350c6a10a8343b459b8540807741fc01d4ab588e22bdc871403b800200ec16d8333097a130c37790ed09562fcc350cb11215a2c9a01dcab500020b6c19984bd09861bbc2558bf321da00ec2a0cb0f141e280c50c86a113e900ee15a864d166e0b7c55b8325050209e457f808b042e3dec5818da51efe3b7470a8f79080e3aac032803b04b20f942a04b379b3e131c9344aff84f20c7410b8afe960704440ca85f723492bfe7ef832b956e0caa56ec01f006a467a55ac00105b60ccc25e84c30dde151c5f98215895612f4261821521da2c148694a37a1da085449190d30eea2bdc9308afe842b43b451b8215143128de51b84c705da4bd251bc2ed14d51bbe90391a30a0e00a48cf83d3003e123606f8212816b02d4725848d1ab114c60f981d4867f468c1e9433384fa090a0aad2fb162502d60258d69027e39e2025c133026a35f2000c0010c9a0b6c81085d502aa1304312860b0b7a1834025852d17f6016c9038003066630c437780b486670c741644215961e14c4263908f0b46178465d8b3682ab000416d804b066612f4261816f02d6055402d8c2306e600d410a8bf31159085655a893882ab12ac876864d061e4084296850b0a0e22b410a832718ae055419f8e5b1d6a3d146dc8ee70da63c62456c64d04fa08f4192874784c6086a10ac4ab2042086410a83db863a38aa10ad0ed0c9a0c3c1928c57029a085419fd257115a0cfc474421587b61d1c51b90ed15ba2c44856821495bb43b455b8fc90a612ade49187750e5a176c5c48af715fe0b3466f4a7b935a29ec4e049ad96222f2a298c99b135a268c6d38530946f3af46e28f4f1dde1b4c72f47479d56369479c8edd1caa1b4e0f987468cc73f244b243db9e163a941668f208667151c32682db0baa18942de852d0b6a16fc84b8468859345841dc426d8ad20822025c52b23ca000432682db20421754025816f02ca1894136833284e31c04234426d8c1a16d42df826d059a4694233819703b1012e000864d05b640842ea8add009618542618ab704fa30c41928529029a198c16140598e422c0c51b404ba3ca016432682db061e1754312860b0c1a0f0404183330592012c60381cd043a02cc13e92070772000c1ed8247210e0cb41948175213e435c13881011de61b4a603c2db02ea2cc601a80310c1a422c86b80dd16330a4c0014add8002193480a90eb156d0d0e1a183d2956f016405a8ab581f638aa0d0ca19034228aa4d5cd4b1d41254625a925312a100a62838578800300045f3802890eb130461647e588f631d22b8caab17da488417484c725e914c6941898e89131f943e5925122d90d1e1728a3c84cf26ac2c589a881df391432f4057a5f2301c13281e8805341fc55b8057097a18342b880290002151c2ea834700b207348f28489015221d41e180ef0b320a0c312825f02d210dc81485f7057e3362077c059039a4794427902101de10dc13342a592461dcc3bf8ffd0d8e193a133c1ab097a183481080972052128c0af80e104ce3ba4152829119a903be614860d0932127481481ab0bee0c1415f8e8f1f8a3e947dc8eb51b723e0c7a2840901de14c2244c059039a408405a80cd01f61cd41ea8437035612f425391bd1e390d1e000854700522adc02b85710a5a142c1a3848910e9213e42787e490eb12f41fd4347868e16dc2e18875137f3afc9764875897a131493784a7156a055c43a8dde91b3107c1c9487598fa3f244df8918868f16dc2e1809710ea0d1c057803702c22da4244cc290f450d1e1a38c2909120f521a3c4bd094213145178a3b013e2b72195cf7f0c5e3df210ace7d1381015e10a8057156e15c401480010a8e0d1c02c81cd035606bc01891e501524084195464fa4a2464a195c4c307f630a4137902701be037414183092116166c30e832b25210d1e02c81cd035606bc01891e501522c6492b834711b20b7c26183fb04de037c06e828321160ac416f82bf0c9d29f61708a7c8c9f193c757421580ae016455b8571005200042a39021016a032c06480cd01f61cd410a839309be166c30d861d1962073401881af21164a14205832b82620ac415f8f691b7a0cac53b440ba4ae2cc21f9cbed25b9015e000852d0ae200a42a3840b00ae000455b852d0ae2151c2db85c31a6d015e0008547005215c429685b70b860fcc0008547005215c4296840b0b36187402b4d6d832e137c06f830880af015c1c987a280af033406e80b5003a015c8458174881716dc2e1861b0b360fce07d83f305050cae205862f1dc23e747a08f9f1b6203d41954d3787f630a4813846296632c645889219145d2ade0008507156e14b255dc2e506292ade8f28578947b2594928891891b3495c7a3877f0d8e0c4c327c91b04d6)) (q (ReplayFast.packedGroup 6 0x26b2455c507021622ac58bcbfb0af20dac8f148ab8a0e042c10a88ab15ef14b46168ab997e600a419f81ad091923c6296810b042a23c2455c03b0002085408588ab15722f5c3bf86c705ca494448685cd0b1249b24d6c9ad10d925c64b8802895730d24000803b042a042c4558bd70eea28fc1da8bf2947f1b444ec89d7096a48e24b8c33f01be03741098031211605da455c507115614b44b8861d005226e6651859a92e315e48f188f7824605ea478c57923c6048c22e48ab97ae1dec34b834910ca0b942208f8d256521b6478859a90cb25dc4ba88f7084a0eac03d905d1155096e4dc897125ce1b643718ff9040215e2085c10b145e042c12d803b0a8e25948768a0f13ca12cc5138cbd1455213e2598a0e8ddf18740bd45bb85ca494212dc10b145e0854000884f17e6096c227c52b0805096e42785070a5a0db410a810b0a8e00ec00085d5076a0f2c1e285bb0c3a096c2cd834914f62cdc26f8163022a3f7c7fb84b3089e1c7c39591271431096e1e585070af228fc12d8a7b22a6084a2ddc3cb0c1618942cc8579198605dc61e87cd02121a8484580c9010e219415f829115ee1bbc2dd486590da2ae46dd484f90ca213c02e89ac909f141c4278bf295ef3ae44c14a6d9f3a3ecc3178fb490cb085446e8001147e05ea427c52d00be0912075ce1d01d636c2244d16d05ca1222377d2c70c5e301a1f9c09d15ed0916377919e8217085400083f307fe21942a386010eea042c3ad83b504890cbe25989468447183469b422184423d8c70d82231e25042e536832f162e3dac1f982150002042c20142218442087c1128e14844338341108f0a82170fcc58b85471852468c69e860d14da00ec432884f021600042ea836d0a4e14ac5e58d3717b5301e7978e35044a3e625edc305057e0b945354bcb8c1a0f7469b8e93060a0afc5e58a7705ca3a4c300877f0d8e0c545a183131c3a3e7c0c2824d008a01ac74d4bcb860a0afc1728f14962f0fcc10a8001162e0ffa5c4c2e505a52c5e1f988650216085400091a304de03742cd861d02ee2ab684581090f9918b6172862d168529b61f9803b0a8e219410a800114da2ab47b584c51d892ab601d88650a8e3b1426285471852000401d821507e629b43008775086e2e940ab8c09162d29b630087750e4244941da84010692276c3b389dc87e721941f98b11196d0fce536803b10ca0fcc6b4803b0a8e29b443283f31ab2377a536c03b10ca0fcc30087750eb6151c1da91a3048a49bc5e589af85ca2d0c152862c90cb21945f9486b896613ea432c865021628fa432c547185226bc1e583c9013a00ec30087750e42141c10a80010af2100c873820119860d244328b89155a29b44de8177187a21aa5c4c3cb02ee08041da86010eea1b8c0ab8c0d224921ae88c86a10561219643280150ece21aa4d7c9af23462fca4d7c10b147e26ba58bc6e322e6270a51fc61d0b3526be2838215000215e44d791e300ba05ea4d7c215000214b48cf805f02f523ae06280d10505031e06380d7050506d62ea85990c4a1834149815b06b6100a085c547036a0854000810b07fd09165148a2d12ce140c1018bda821700ec19591a305262c5c137809d109e09140da8cd5166e09a410a80010baa180420190e70eea1dfc59d85270a561b8c36383131712042c69b8bc682170a4c137809d11d630f40b1810b006e06f414581c785c22752085c5d50a32042c08d89af058a071a475ccd9006e06f414582e1261a28fc4b9424591d6183412281b491d723ac0dacc0700762c5c1958c230b9a0fcc30087751ad22c440da4d6998fa35662628f6a848b23ac58b803b042a00042ea854707fe100c87391a30a4e2cec4f38c29013a45b459b82451a6f26f41714cd982c24b5a66ac25b042d0b8e21b8fe4848b0b8c15f8bc714ee13ac1228ee31dd63b5429a8a8691d700ec1958b17042a000447583fe98eb18948e68176825304a42524c07962e00ec2a38a3b180e0fca611d1a307a90cae06f832a980f377c2628bcb979610dc976919518112f2e21b829c87e72fb41f94b17842a2374000803b0a0e100c1a483ff07962c5c5e58b3716e218042bc87750402084c3148a6d03720ac25e5cb1704d22e265eb877f0d8e46fa5b8c25b0af12c5e46e8b1707962fca58bc03b17e60ed489248dd8a0e23745f991a3233e15e400f8ab584b6084a2a0c20305a1102e2e68ab524ad0fce205854107e5085610a8e888a830b942a04a6b9f0238741128f1492972b6c595894b162e2c04535834d03ba3d2a55bc26b03fd29ee06d90d8842b2adc53d88dd0076151c26084bd0986102c6608b37055241fc10a4ab780762adc59bc73519012ade01d82c7057e29ec25e80010a8e330459b828301922ada59bc4bd01b62ade51b81cd035e0ac253dc4c10076130c25e84ab11e2102c1f982e5156d28de00e811f25dd26b68f1802891e3141c2968bf30af20cdc12d83d306570334141403b8c9a0b6c00085d50076130431288f10c9a130419548eba34609ba195c5d505b618942de8aff11d614b201dc64d05b600042ea803b0656189447588f184fa23b6874832491d70b6c0bb817b16621be2195d0eb20fe0caa46ecca300511a860c9908a8657130c25e84ab0076193416d90ed16060cac642811f23c600a42a388dd06460b7c35048dda1da130c25e84ab056a) (q (ReplayFast.packedGroup 6 0x5da0dac0eb1d11068615f85711296131c7d340eb82160b74000824501d606d424440eb80b200ec1a3810b046200a466084cd0392072c1228277000209a425584bd164e2aac19f84c502620aa421c83cd01d63a2c0d043cd88722fac15f433f85ca0c4c3788ffd067e283a154c4bd095621c409883cd01d64be415489bd019e0c22075cb2715560c142b880eb1f510f3625e82bf1d0e171c21d82b11ada16721a3c24502160b740008488848b14ac08582dd0002120425e810b00020b742938add08ca2fcc1228337068d0d0653e8abc867f18d42f08b2b15d24a0c585431189860b742ea82430912166457f862480b301642618001080601642958310836b042c00081b48623130c08582dd007600042ea824104861224661827f04ee0db4043833908ca06e418886728673175430587d486230afc391817680b3042c00082dd067e126c0e481cb00761754294852b036a08fc41d821b01960b2c16e823f0436098c06d90ff1986026c100859b0c260f341548059086e0c4466e92ed02c20a3c1a08036862341fc18884c510c90c46614907f0c02118457c8a3b13ee3e14188833880b341fc30087750dc62fb402c81770f664b721e6d07f057e05dc158828d21163dd426283cd12a22812432c3cd25ed20ee085800105ba00ec19f849b036a08fc04d82010392072c5f9880709a241fc41d44d189a210dc01b8161023642a4089483b876a4494300877500b21b8c0bb87b382ae303218cc2bf02ee17dc8ae8c3d063106d60e482dd0baa08c4266859900523f1c0da80dd18e9126e24484818482026c12185d50a4e166456e91c50c49102e7cd8de11ebe38dc0fa849a867f102c01d84bd0956186c098833f09024b742cd84cd198214ac3d992f90552171c6b68bea8f6700ec00083051d4203ae1348ef5098a29dc31780eb14d91236283848c867f042c16e8001067e193e5f9846506e7142c56e433f8216000416e8489097a0cdc1e9833f06e5102e01d84ab097a000408582dd08161224240864f25ba142425e848d135631f2240d2570901193e01d84ab097a000408582dd0816122496e82bf0a52193a391d15d0561193e16e84890392072c30a85d518fa1314982859da14611aa246c61b137215e2244c241048614b413b850b0a0e086a240c0592261102e08582dd0002102c01a833717e614ac232440b897a042c16e800108151196120824304ee086a205c373003e072c120824304ee086c5f9834787a60cfe06e8a3684cf1c8c893410b8a8e042a111cb710b350856101822a8217088c085821520fe0da447f42238216088c92b9237145d088e085821504ce088c616907e8447099c01d810b042a000419f822313ca2594432907e84470cfc133803b0216085483f8d19182a0d741b78121068e20ec26282230b6e142c86493028447305409082c70baa30540908d190f66367c11182df1f9d0d1e1ae843124de0d1c251433f84ce00ec08582150baa141c19f84411a3210c460a835d06de048416380890816059c25384a3076a30a4262846510e22794111830505ca3e7c6d88ee1028a0e8446d44658692367c17289230eea28fc240440b84ce0cfc10a8bf306ba10c40008177068f30f4232433fa0fe042a133c03b02160854133833f11fe102a19fc507157214b2133c03b02160cfc1a382670816185c30e821509120d7401d8215235a0e4c2cd8a7b1f790d1e30e83468913059c5ff433f8076042c10a8001067e102c327817706de0d7404c89230efe1b1c24493030062422c06e819510b211aa205ca8917da102c2ce433f8a0e00a455c8bf312e20cfc56e848c8d6335fc6bb8e3d1aa9193e58789e505ca28645138a0314560edc862462d824230521a3cab910d90a9646e859a8443087c189410b8442085400082a50216100c5178b110b9a0d1c50242a58a0e23c4085c22102160d241b48a2f054a28142e68589068f12d485642a59382267448289910c0210943bd8697075601ec458429d86ba10cc22d42218a8e042c10a80010442096e1b484028443096c01d822113ca0b941a386f11ffa289c51591d11955099e8d183d88443096c316822105ca0a92110c2150442042c01d825b04ce10c422d8123023a34643068bd70efe1b1c244864f234646549378037053a142c358464f907613146ef462d842a0884085803b04b6099c218845b0246047468c8bd70efe1b1c24485d51d26131441d91a3006e142c11189af0539099e133864f0b9a4854316426784ce4974749422184b6042c01d8215000208844b289e50b3a2196172843110ca20ec25384c502ae0d1c37986f10dc63ff416988ab8b4618d2432c5270a5634641b7835d0baa48f419589028b3b2c3c91182e5068e1bcc37886571ffa16743198d4b0c690886085834904b600ec1108865107613147ae486590ca099c327cbd70efe1b1c3b98ffd05ca193a133ce9305ca2d0c263826690cb2f5c3bd86970b9a4854432862da1a616242c18a94844300ec12d8bd702160d2400083b5247a037c19582170a5622ac110862c91571dec34b8775147e219212dc10b0a0e2c5c283810b042a2bdc455810b007608540008bf310e227941b7835d0692141c2ea83b5013a25c412d82e513ea280c51e8425096a1bcc368900a920721c4172905d04460b1c1828a6a84b7182c4818d3704b525c61b789710c3a) (ReplayFast.packedGroup 6 0xb845524ddf9e0a242a482c0fd00aa021a24bc0fd01150fd61fa84971209376600f803506ed375e2c08e749b7b10bc8c047f7813615fc2c387f9147e1fda6ddc5ff20a23fe26d3c4ad103122566c784ad1129363e25f83690395203640c84b1101904a604b809b0f0d034e1b288fe819f183406980cf013a0264094425184a21042352c5cf20610576352815c81a303440678023060535fe16e84649adb027404d856a9ad330a41ff48ed806a00cc14746ab89820b6c2b8427585ba02cc13e864d11da405a0afc2dd016605840af803704ea1aac3f1427584ea0f0c1ff4781813602743c04d6389a61d7a6afc2e5258a2aea62bccc318ae15e26adc5dd1189352e6a58a0e98ff0e7c63f4d55878a15926a5c3531405328e016809b0036025c5ad802287170e2c2344c3b98760454651814c9a93288448c81c112c91de6030877906ed1d5e29d8757052d34f6142829a8eaf199c3ab4ca38b5a16c423483af194534de2d685b108d133862348cd98c420ebc1039021047d328e08a861f0c4240840bd4c3b994630ea65ec1c112b5328e0a18141022a187c3108ca302f532de1638c4c994718fc5aa4c3b8ba6175c82988be986b0df42314c2da19e14720f0c24903c1306e27f8d02982b15fc8fc43478bbe0d1a609c4db2141301e8708b1c97b743845664bcf8baa175c39e4a3b81c2065451d4bcb8b5a16c4877466f8c3e18843374b998bea0aca5c8c5e5252d2dc61708ff9062608048ce4b2b8bae0b7482c4b2783821f3a58bcc1317a10a9e2e48545036e0a9a589cd8907423ca23b8c01f0ee10a9e13282a703cd29ae5358bfe962312fc1b48454961717bc26e857a95f30bb42ef87d519c2248a57bc41d16ad2bbe21b83428fab07743ea4add83562d9255ec42f25c52aae2eb860d097218921ddc4c707752a56311823e94fb2c6419b800294ef10bc5f5467d895e10b42808353177e0edc33e4a6d9cda11d49094a6b80be1152532c2ed050a0b4251fc50d0af128f611280e9206d28ee310861f02e928de0c180f50d1526e62f281dd0ce526be7fc82e122f926b64e681c112a526ae01f807e92e3358c0a281391d1d19764b881450cb925c66c5813b1abd254616d8176929732d41094905883a4262481ccb50c5512861da84a091b7007446d48f1850a0b4a0e9c061006e0d740e948dd812602446fb48db80660dd2458c03500663522130c1b304c2079a452c0510249223620c840d09e521b61e58b6890cb101c21441d380c2074a42ec5cf199a167c8c146318bba162c318485b8c1a49ea42ac5ef0afa134c423c41d07a521063058c348f6312fc201479b8d461e6a1e8c3d109411ebe16c827d257901362698f6a802f0cb40268016822f063c08b41bb842e084c0dd85648087010c5af80488e0712e4760465d82723a0a01ec0ed009200f432e465f9ab6197c72681391c85197e09a813f1cf50c2e2f4830b105a11fc23887030f5e17bc32f47af90aa41743d8465f861620b423f84710bee197c26288472412210482e87ae908f223482e87be906f308485c8aba8aaf10340cf83be86171c0c41b885b1bae155c06b80d50bee17bc42388a506160ba415f8fa490b717a442d48379bae20da425c285204513e625a8656862f1dfc363877d0d66067c27c80f781ee0c5a41bc7030bee17bc425883718962172425c5f70bde219417082e5109521963c9883290770ed42b247e5840615ca3eac28505311ece0ab91728eab13048254723897e115238ac47b208241e2381c0d90bde035432f84df05b616b418384bd179d1bc62f780711db51b2e61d853a8ce70a14170829882e704cc0b944278166109a2b6c57f0ad9193e2608b908b3b15fc95045718c1248fa268c57f1ed9129e0738754893712f466c441180ce4432004c4110011123604887148913019c3814481874a010403f44618b9e47ea227c4f3187218d221dc5d1183509ee2e7865684eb09ec13a80e0881712c4329440180a202121e6c5ed0b190d1e5cc85fc867f0f0c250433985fa0bec0704319898e419a188c0a721f90aa602a808884b7016c02f8162848b15e431485448397025c04e8400836b026404e84a6834311a446c8466821702a41ff4057897a015a075c4af23e1015e97684a716820654070403b8fca2992000c0010076130412d8547100e042c00082dd00ae12240e4803b0fea072c02cc4c1086a115202bc10b05ba00ec00084c106ba175429590dd0482090c3128cc306722cec30683d9011900ee2a3810b05ba00ec0008057058e03ac26180590baa090c13f808b0ce503ae02b810b05ba0004075849b032305ec0bb8109190903ae01d8057058e042c10e80010c3612f40da81cb011209142cd82311982068413480eb1512495c47485db032106861ec815b006632140d04245897a12340dac2dd091240f475b81a12132193a0d0c0dd25dd03ae7b38fc11e8a38946dc8fcd049e06a42b486ca80af000402b84c30806042c00080570a560c4202cc4c3089d015e000810b05ba03ac121823f035a330c02c821d00ae086c06582cb026241fc6c7840a82ab0a3484540578002042c16e81b501d6090c0e5823f035a026c02c887109a206d408582dd000203ac11f820d048606b4661805900762fcc61483190a56091402b81a116262bbc0aa919a80af30242e3805683430c140d04245987a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1245bb4043808608cc09680410ba609f4163807d0093012469b407d82622d345b08b7b012603d4027c40d18b101260278cd8808708cc02085ad0b622e1c0278ce08083174c13e8041008608cc03e82c7057e04c414880b7054603940768049112e04b6127825719a10126076806519262fd40248ca91966024c0c09033248101265fa80490e2e2f340b28c1c81cb01f413e85d3057e02dc1518291058e04c402182330082311c621824f112e03c462e40b7808608cc05b8ccb188e13c466340b7808601cc2e9827d00fa0b1c0a68165016e31441668c16816f02dc68584f11a0d02de02180730ba609f403e82c7029a059405b82cd186d02de02180730ba609f403e82c7029a059427882cd18650286049825081032ff46128cb90b5a16cc181830905220abc3138641129e1a6420290a10d0233f420e859519dd01f602180170bae09f403e88e300ff2dcc61d8cf680fb31340768041008608cc65c81a700ca04c403e81f3193201bc6798cfd081a020433589ab09020e541cf807f19d102061298093043a1b14367820902fa06142b480b719f21074677407d826231340768041008608cc65c81a7007e087403e866d0cf2070a03fcbcf19d5010e020803f04fa010c07280f1010201fc3358661025a2e8c2e982bf05222e340508b92825b010c04081aa81430604096408181ca03c40218621008200fc2e9827d043a04c4163815d014219ec88e9133010207cc64c8e350a8633f42978ceb081a0e12072c5d304fa039409882c719e50396021821d0e0a2eca021c621008206fc12080170c3e17542e985d7043a0e542ad852f046e2ecc69f80e5195201bc2a181b304c2349c148839b1a360dc41ee83ff07e6017c5ef8c0b00863172072c0e5007e07cc39390a6846f174c2ea83950ab6010413e80f107520e7c11b826d04e604c41638cf684e7174c2ea855b05d632b42a18d2a84db0ea41d283950baa175c10e866d225e1bec1ee83711a3d08de297815d177a2ea40988543173607cc175868f214d05462e9815083570874382415d8ba60b1c5d14151858e33a2095c5d3229502fe1ef83310ad21c6413983bc808309dc13e804101da039461f91ab172501062ea85d3008202fc1ca855b025608dc63d8c87179e31fa095c12b027f321c1d48c8a82570e5430f85af043a08c471285791a36100c65f8d21073e094c6898e1d0a86465433b8ca11a2e1b140d4826c817f010400b85d50bae09dc13e821d017e321c68d8c5d235608c4030813f17662d6c6828cda817f010400b827d043a054405f812b18aa05745d3412b84622d6c2ea85d30bae09f410e806106f20f740d58b930256336a0d5c5d500c207440d580270462005c13e813f0baa175c5ad837907ba187c31085d304fa08740bb8705173e2e6c214871b22aa2e8c3a982bf177a2ea41488708885313ac2148bb9044f10140ca80b6817f2e5c05f870482a308dc052c0a5187d010613b827d043a05440208237014a321a05fc5d3044d02962788c8a8083087413e827702a201041a480170c3e100c0528bb3172e0e94118813f16b601fc33a868309d602fc5dc433187be219205fc5af177a15e4206926f08520f7c5d740a5802e17542e9827d043a02941ca83a50736156c6438d3f1a4e14bc1188cc7147e094c8ca80bf1a61029602085d302ba321c052867b226601fc113c13122950576382813f8bae04c409f8c8516e5054602085d3187e31748d583a51726029433d913300fe04ae0988cb6817f0cb41f58330816f1754310827f173a089c04b8d00802f174c13e80b7002e046c1634017894e005c0768c4c802f00940158017173a101405b8bfd021230940c38091094e17545a78c73020200c430f862104ee09f46268139017e05dc1198cb906060a4467e82530821005e2538bfd002e04e4626401781ba02dc5fe8109184a061c2ea8b4f18e6129c032810100660074018861f0b6209dc05f819719f2128c61280910c3e175431085d702ee08cc0598cb906f20f4c0d38ce919de005c245815c817f2ff42d685b3055a33940f38c9903e6069409540b784fa174c05b82c7170633da05bc1311706129c03985d5169e040413e8c8b007e2f4c1488151181e02dc09390330ce202fc03f80f11a7502fe2538033003a17542eb839506ee347c1d28d3a816f0a4405f80b7031a225c68582a319592f4e2e990aa9707129c039827d187605345b9c5d3058e2f4a5b7cc3b17a5129e00e84a7040e34da5a4cc3b1799129e2538b7a94772dfc61d8b48894f09f413f801d1c6e2ddc5a682910baa2d3c5ac8131020200cc2e985d716aa129c1ca83770ab606040938b6f0a5e2e1c34c839721622dcc2a18b5d04ae06940f144a784fa09fc51d84a696ef174c15f8b669477007408d8e36894f2d5407a85d5169e2d6413f801d0066009401585d704ee2e0c5c3840d094e1c6421483dd06f22dbc1ef8b77083a28ea253cb87169200cc2d785b30b620874894912f094e2d14119857916c2094c0d382090ad22ddc813849d02252e0e5aa84eb170538de8788e2a9c6b330c66082409c57174c1638b6696b700d40108b5a96bf2d7c0964bcf80b62f3a712c61f0baa175c1b8806107fe0cdc1bb4e1d88062e9c68991950df60f9468b459584a61652009cc650912004c1c04e1b978e098451f4e1589be033c0704df794ce) (ReplayFast.packedGroup 6 0x173451b8bb9143e161c8698ccd145a177c7ab89d0977317e40008bbd0a8e2ede9168a24946f1c1c13a89630846239e2a78555144a287c2ee8bb88e0f28dc4f985590e0e28aa13ac82b104e0c4421188e71456174c2ac89f304ea2e5c50048e7976e0b7c3d7431185b617bc60987af05f60ce418890bd11cd2ef64b18b050b0e130c2b88a1e9773161c6664bb78f2628b25b2c4d72141148e2919130946f11ec23e8bb71455225e2628a2d0bb60eaa43ac2db0c9a2aaa414c2dd184d1cfe23892b48d2f12cc95a44f593c6222451644238c9a0b6c25984ad141a2aac50b43ab945a0eac2118a2b09ea1a5c83682e513c51a5e51682ed13a113d651683ab144a108c5158553143e13fc48b855913e619242e986350f2e1e643a286db1e0a3a644b18a0109ea1a5c4638fc311c6278c97389d08d2f04c480b800303b230f4881808889eb19242e9819705ba02cc2618c74884728b488d842313e6155450f84f5122e289434b870788e211fc95b4697a0f21dd43a28f050f5e258a27aca2d18fa278a211c3950bf200042ad43ab904a20a4297854f0a9a151c4f98a2b122e287c23d8bd70eea1dec3be87450d2e1acc44b8a010846183c25984ad141a285c82e88c700f621d41a487070fa60eac0df896309de2d941bd442388f62f5c3be86b30f261cfc12c9201084613d483e8a3686f70b741bd4bb79f86231a5d9c1e503792ebe2168d29092204549354ba9896e47ba5d3c4b724f1118e1c685f3085e118a5d1c47520852e7e27f8b90973741244f14b978aa6153450f8b8d14492e4e2a98a1e971b173c27f858520563a625c5c4ff1d312e0e42d8a1696ef0b948244b739e0a245a5b2c26904fa2d925b7c555143d2d968a689e28cdb19b47f44761a41a1d820d8c1b10a522d9251ec1f114792d8e2f98468930315fc2c3898096c306140c1879296b7015c1e7808101c12d462e785d115992bbe2e985e915de17225a4c50d0a22086a59cc55500011c36049870c962323b455443858c1a42ca156c2ad055e09941c24ab189fe19ea545c42f17fe115402f8375066a11a2539c34917cd28e683082989383177c8dc46798f1e15e416f867893570a143b5498389a63dd24b9c4d312e310dc5f749698dd62e424a7c4fd0af124ee24485c310d924ce172928b17ae1e4c3bf84e511d124c623f8bd691d31b1c55d48e38572335a459d04f0c9a1202457c1a30ad5225e25a92168f8315fc967442388f6108c26492008ceb107433a471d8e3a1f0449d486580be456c1bb47c192621c741a689328e3b1c74498472785c20bb4545471b87be0fa439847198ade3424168463b8c9218ea38bc2d915551c262f786388e0f484c2924705806a359c10c46fb879615da377c47119991b3e36786ef1aea07cc76946ef83ee07c46b946cf9d9235c40fa8ec68d8b014c044422f845e147a35cc1971bcd1a6e25f8c268d1f284c488895d1e0a2852341c60b0c4919ee1a98bbe8cf30804168467788060ffc33ac33704dd19c60ca908a8cdb09cc1d28dd0829f25c40a7466b800219063228d628b2f10bc58845958406299226ad17305da055c5fb8792894f0ba4928448b86920302244c3cb0ad503be18580ee89030b6c19244298c361bba210c19302c5105602d83f2880b0f145ab43d5829a0af20f3c0cb03cd0e160db81e8816f021c62d80b68703141c296429584de0f5425d84a283c712241c0400d84aa00320c6c54303d1004634d8707070900360c68067052a0034890910922aa00440f1400d8016003435c43f7875e150c62d8392877b01b407e80e08683479c04343319bd637b42788de485d70b74053817a84ef19142cd427384e637341cf8fe684e70e5c1cd8dda84db23a423d8e9084a322cc11bc58911c108ce2c385851339089e2c288ae838747048f0812c836729cc1708ab083570b941768a3882bb05744b482ed1309057617282e112e5053e7738d77027a39ca0a1c3f7068104b627f853a81cb270423889a4814304f40a181451c71020626a807c80ff25e4238898280fb12f459c40518c8a2c2a024c4c307f5010e6488e628083010473383eb1bd501061f683df1bd100e6020801716aa00e400b8bc51876318201cc01704fe1dbc62640178ba609f400b8291057e01245e94017802e09f403e807f0072175c4528042809f2dbc67b403980fa01fc01c827f04ee09f40a78051009e04a4050823302ca020465c8c25059a3392040c14f02ca01440438131075e03940cb808081cb2ff46798ceb1972309467c8cfd01ea105404982530b2d0286310827f0dfe38d203fc04104fa054c715407d807201042d686210ba616c413e82c7057e0a8c03e814d16d601fc71a854308d101fe1198b6102ca0b345a8407d8f8201f45f184f117bd01f63e085d304fa0b1c0988039057e0a8c037821d1876303c0728d0b0302040c1198ccb059a30dc69d80f509d602841138d42809f17542104039808200e45ae8cad19321f045a440438ba60b1c03f40399a6e010c02085d304fa01f4163813100722d345a2808f01ce2dec5c38257009d00e6021807d0f8200e205bc021072500e610e80e5016e00e461d8bc0807301a410e818118762e2c59d820717d22f6401c825707da3a6a072cbb7181e2d8c5f140b797662f7c5b18c0a80fb33dc024c4f119e5010e0218233008216b42d9827d055e)) (q (ReplayFast.packedGroup 6 0xb1c0a740d781ae11ac3eb456780da02846ae81371aa111ae2ac87ca84430b841108ff881af053c2fc82c7004f1f1c2b3814f057220b440f80270032159c40381d11002035c038806f238217743ba877f0e5a1b1c3ee846b157a17dc3d584370f461314443842b0b8e224415984af091e0b7c1da925120ea1fcc13482dd047a159410d47dd903e47043ba87451e0a13fc390856700e211ac55e87ab086e1f744078815022219ec5008d230166202240fcb73103d201e2aa8806970316048dc4b738a9e201a2b3c567100d094e2c282528acf159c0a749b18b0a13fc4d847ab80e24b8a0a7c14f0f5601b40a9414f80da053a5b7cda91b2e36ba5a1c1f71b351c4e02f927e8d770c04028451586721c22209c47112b5085635d821483c7103420c84131fdd004e16e8242801f004c00781e289330424389443d811e02546ff4209893210741a14127887e10f401b40118022049a0d4c1a9049e08221fbc515075f083c2bc40b7875e0fdc2a18035016e032c0f4478b8bae1e2a4b1c9632049079e0f38086966b246c583c1c112cd15ee0b1817b097a1a821aac3550af508be2c3826b038208ba4d9c195083a423401982929337266c58385891365266e2c3858513352c5e95689b30b062cd257fc3cb16ad2a562f084c70c6928e651c8314946f28ac45d846f117d28b610082d48f8b0b843e289b8945711f423989ea944b173c60a46778c4619da50fc3b516ad1b8617086e111b9285e23e921c941b17bc19a92a9072528062388d6e93a326f401b85150fdd066e2c2819a904b0b944e846658cca20924f9c4c71111278e09d8d4e93a30c548d48922933308342bb496391b21e8a48bd01d068611a2473c0610a561d4a0d3c1a7034a3ce2455c2e511562e220e1c5dd0385237617088f0918f3ff465542ad8b8a0ab20d9c5750b9106ae0d581b2912f0bb4833482b8b0a2ea2412c4b323e91e3e2eb8dbc842b160c10a47178c9a1c5a1a0c0fd068105c613e8170822f04dc08b473f8bde304a38dc08f11b9015e21b80568e2b1924644470d89662662354c61715fd1a5e17d878e8cdb12cc932404b826e012a2bdc4bb0d510b8e30682e286670b641994523897a4c1a27ac4af19bd138e145921e8993073c0e881ad1529108e02e906a81d303a46ce43ab832631c2139c3ab04e60e841ce83991b950eae1d58423074e0e8c6e744239fc20ea46e443ab8cda3f8a1c1c3831f6d0a26091811d0a1d09d613281ec84a712d41a98471162d057e2e6847102bd066e2e68653199a1b542cf8e9882bf10b432c80eb0d5e1c6c247401784ea28ac1298a0d08e2066c16f801702be2e6a129c19b05be09d4515815f13c641747c688c68337066c51685ef0c8a005c13a8a2b0b9a379c2bd8a25098a134c2ee8a17095a1c544f98b8108e2283436f91a1140216145b7419b82be278c172815f13c609d451586270336005c824419b84ea28ac44b801702be278c2388a0d14ee274489b8346802f09d4515815f09c6005c27a8017145a09d451584e317ae1dd437188970d2e28342598423143e057c4f1819b033e209426484c7142e10dc25e84a308c2055c1728b89181a2d0c14482530e19005e00b852313e61a5c50684b30846287c271827514560eac1a48353140203044738962802f19143048423143e057c4f1819d118e16142c38a0112c63124059901705ba047c00b91ed04850eae25983aa8a471a5c50684b30846287c2718275145620ac39f8a010b0a148a415c423143e1a5c506835104ea28ac27189630b0e1bda39fc3510c8a182425982dd189202cc80b8115002e440412187250d5a06fc34a877d228a148237bc4b324be1bba34bc15f13c606748e1466b896a161432b44238dee1cb439084e302be278c0ce88c704ea1a5c82e8a0d0a8e2894211877f0d8e1cfc32285ef0aaa27cc3358a17085a1d9c6948349069a04545008c4912c6209c262857b05be494448b4827891e0ed4024473f84ea2ce237bc4e30eea108c2a38a2489c7057c4f1819d118e09d439f8a2a884709d483c8a2a8757445c30042758c9209d42ac89f284eb09d450084b5172d09d64138a0d04ea12b450b83ab02be278c218864f118e06742118efc8757057c4f184ad142e10c432788c7033a108c271854d1ac6289477f8a2d0bc20eaa13ac6f70aa6287c2e786550d2a195c4138a0d105628b4304854d165609d4512482b8de6057c4f182e520ba419446346f7904e28342a98a1f0846057c4f1860f0b0e258c16e90191656216c3278609142e231c516819d05ca131c37b48278ab227cc2a98a1f0986108c2e98351104e161c4b182dd0166405c42d8609142e28b413383b507fd209e2a98a1f0ab227cc1a884b30b9e108c32a8cd30d2a169428e47d58bd2134c79a47078db60a62211c55913e611f423792b6862317943ea427596e6258a0afc275098a0b6c3268423104e20ac3838a3714560c4451684c7142e183421b8f6b097a128c3448a1f1706258c5c98585140202cc1e3815f066601746244b9388464a2a5c1c689143e4ac45164311946e28ac3838275098a0b6c211882710560c445de9055176d28de13a82db0846209c4158917146e0c445c98962946f28b42638b8284eb108c383827512c628dc515891717272e4c2ac89f30b0e0704816834906a22f9c5064a378e0e09d44b182db0846) (q (ReplayFast.packedGroup 6 0x197690c89f486070c0c07744db8e861a4c2ce43eda2f62b8a1f5c20316f90f9626d80e0827b19741ef8ed1027a39c21efc65d1ae10ce619c83eb07ca0f7c70f43eb9f5a0fb471043399c463efc1f58fae81a30be4068833888bb130422b845d08660dd402d817a90031a84585908a8ffb1a8424047f3895a27b23eecd33002d1f5e82e80108f970b745e147c7a052443a3dfc2810a2b1cfc28a412783823c14135874d0d6e07e200ac015024d1ef600a89d0884700542114289802a0a223dcc01516b50eae00a83aa8f6f0054457450f802a143a3dac0151165145600a8514882b005420a470f802a1c3a3b1c01517691d2e00a8e148cdf005433741d3802a074a02cc01500b10ce600a833880af005402b43f3802a0fca37dc01526051bde00a89bc8de3005495c46ed802a45fa367c01518e11b2600a8b9c8cfb00545b64679802a413a070c01501c100de00a8036886b005421a465f85be1c2232cc513251917661a988d280230044269804d20aa30a476f45ab87961bec1c381bb0b6e15ce13186388acf005416d84bd0c8a339c34185ad16ca18e419c82810b35146e25b835304a6167c2d08d2d177d11ae16d9274802327ac23585d3002219145a88609202e27bc4f684af12ae15342c389f10ca61b546ef446b93d627b4008846b16a241fc4f7851b0b0e255a28dc9f5095e10b407587850ca60d24395918920f227c452c882688d70fa400844178436098c2c643e98c8a18241f1d0170072166a1e8c2dd0166109c0bc83b524610b3e5ab855a854f161c2bf898c848b1434122421585b6130c4204151842a1f3a082c9ab0a361d9a008c9e913d6004408283d116a20b3c4f683530b0a11ac0a8906d149505462168151054d0b3e25b8ad715c210b41db91b1059e3d5c52342cf8a060b3a1e8c5e70ba6191431c911f01de43ac1814105820a27a210ac2150e990c0e131860903760f444814105820a27aa167c2850bca49f4376410580222d444f78105059e0f8c56c42cf86a6161425b846b18360a9e2a68ae682a313fc14285e5185904161a985e7004a18e488f819701de098c1818151020a27b20a8c3530b0a2d4c4f841058e961ab43b386c9057228da077c57701de15e2008cb5100222afc00a8ac1095e2b0c4308ac70ab641546f382df032e0094562857f0f0a450437785a30bbe0b4465d8a410402261c17f873f05ba2e7496980e0804b005482a8de7032e17b4322850d16ae28fc57b901d18e2091413f859a80232d4400881050ab617b482a8de71eae0bec0a8802515962b6c1538a44804b379c16f8f57096200945688a43050a32ec8758988830f42f411f4025830e3d5c2f6802514960a9e2ef825282a314345ab8af7203a05441e9418795da1404216835309a200943a185d90be219441428a4c820b2d4456b8acd15c612c4216810515c20edc0c38adf20aa3d5c87084c5148e123c5ca872e830f10b457185030bba3d5c8708a4713562f42082cad71eae04142f6850d20aa2d5c6f38847203a0bec0a8c03523ed041656f8ae31eae291c2ef8285159a43842168b5120f21dd4371876b09fa19e2008c01115ae2b2c56d8585258211c437b401196a212c41f48585002204145688ad3076e19643579203159e4154262848f0b4246e2082c10520aa13142c2867d20aa1314258815f15d904165a88645085a0d4c2c284b1020a0edc280867d09a213143a186950afa1cac34985d9200615cc16785aa820b306c573401187d216142588b5100222b4c30886c324062b3c82a8b571bce28fc26283b505be080480685a905a100461f4864506e218241a985670a5e17b4286905516ae379c51f8847203a0f440cb826300660a9c84583031a4205446018d1318560a4420b8131020a061c008456787d22d441a985850962194c36a867b16a6167c1298ae887d312c45a88acd15c62a1421683e915c216041db8dd7201e131482a8adf0bba140c3b18c0087d32b8c21684b121c20fa456f905516ae379c26283b505be123c8238b8487d312c42ee86ef085a12c432290790eea1b8c390872d0ece0fa424784c50afa16dc2f885791b8e291a235d27d0cf9114e238921887c70d4c25b8c14804b009433e43d18b7208242be430b802a049c1e88036860f17240d1c0150345053e1a98a8081df144c42340d9840200a206ac2f91ac900661ac8722802b006400a8f3c80e3364c29a8dc880db161420540638b8e3fc2013c64d165500962629142803303bc3788019029e009c15a830b219a20b440787fd102a11c42ff87750e42280403691ba803300640a7830b00e212ac16187bd219a0c1c3db87b9113a130c3da80250f7e131c2ed8bf925160f8c7ee40259eae009a00cc14f061601c401380d5004a006409882c3219a0494183908b01b20be4311861b004e058c192827d00c5036640a80d901aa20cc26f84c70cbd0c1e25e807081af36646c481f11b59031e25984c7175d01c601382db060e2f2c5f080ee80df12e460840278f9611ac06b8027100201c4037806d033a1f5c23f84730ace36343e386cf018e156416e83b31116114c7ff47d7900211ac0ce80d700da1f5a3e5c46b01ae009c00a806d216a1f2c3ebcd7d016a3a143e381f31da11f2e2358027219211fc2f488708f8f009c0a78025190a3b64163446b88d6009c2ac924c8f57055c46e446b804e) (ReplayFast.packedGroup 6 0x6fc1a4882b159d1b4e04f86d30fae4c2c4ea46d3813e270a213c4bd088509968528fb102f5027e2ef85fb0eea1b8c21385f9058a1b4c04f826516061f2c4048c850aaa1b1449748098baa17e42aa80010c12130421785ef2052482c0e64265813e109c2fc82c50a8e155478c880915da3d145e381ed04ca3cea57bc123023a1d8a543cbc70b35197e134865f0625027e36984270bbe17ec3ba86cd150e06fc4aa82030b0608b490c852b013e12ac201888a950f109c2fc82c50a8e15540008f1912122bb47a281ed04ca1c22369c5df0bf61dfc36387750dc6109c2fc82c50da62b9440485550d8a2bda404c809114d1b4e2fc842715c60b143698b250d8a151c3e1852b150e2422592c555084d1b4e16e85470aaa000446983e91e320dcc23281eb0c7e05bc0b58f451b72396c77386d31d692bde2a387c30a563d140ee8ca713e12bb60f981f11b72125c7c14a879e8a07746538a8695d307744f04ae785ba110a571c2dd15b31304221c55511a5109e22184271012230a221c5df0bf61dd43a284d10a0215fc21385cd15c62b9c90c8ad9088626aa573c4270bbe17ec3ba877f0d8e1d143e781bf0dc62b9616e8b7095c7177c2fd87750e8a29cc268442793be177c2fd87750e8a2b8c3ad857f0a021f3c26881bf0692109c26883490bbe2f9c4ec825313b52b8e4ef87cf15c324240e089548b3b080c2c5859c95bf160c2c0897692d71d6c371897912d6080c2308b7d0956121c1da84d295b3177c2fd87750dc6391c4ad4ad79c8e256226ec3b500990f9626e83e495ab004456a4ad3837e0d242134ad1896a2702567c427138d141628288068a3711c428d46a98bde4aa221ec6150d510906048843c840b185c12182050481209e2568826959b12cc5d54a3d849228f20afc4ad02bd101e03290e4817f101c05f49038bd22a2a377c4b30ddd22b616c88ac8f7310dc3dc48959a32225245ad0c712051c362bf870c8f97391c45441218bf20482213c7cb1e1a109a1bcc47b11690cee19d805f06f1237e1a8834f11bd2b2e4069218959306ac2c3815c81d3023c07446518b9a14048fe84430ca12b1e2598b24958b12cc58f4675800640e433a846c958712cc52f4487850a391c10182d7090e2a6a1e8c34907a12b062598a0a95672c945528e4713492abe30e823c92d725ac5524a8588e2243a541c471139129be2e185c502251d7e26e875e94c311c45044a598bbe17745374a4785861bc616d873f0a2a03243784a4589662a72521c471164129062388a0a946311c4530438d8be60e348654a018baa36d24e8cb09096e2c7a4dec4b5096629424c7c4b31549263621c8468930311c4533497d81960324066830d0f6925ae4bc8595154125064c0897d155d24c6238928a91a715c400048b39566160c4bf48af915e261c2c0898c915f160c2c48ac4913b12fc1ff4891802e160c4ad488b896a27620aac155056521c66618870910f130406942ff85fe4a9a269c4d3167d12868d784c5094121c60f4825d0479212e25989409083065c26f4833998615e2416c581002d06862fb81a0903f1bdc3f748158bf20002403c50912c50ede2c083b723651fce1ab86fa810310dc04047d5837615da3e8c5d70c1a10c42e447bd94d600da3d5c63f0f0d115e26085c30512115a3d1c03914f51d868ee80168eb3176c25684c71fb91b8621886e081ab0ad406a47278c161ef2370c5d70c1a1d822dfc2f701c113561c68abc891b02b41ba445d897a1eac5d242a7824227d2082c42d0209091e83187588243091c16d864d09aa0a9c24681210c9e11742df878a891b11fc45d42a785b60a9c5eb87731ffa1b841768319091a27b2370cbd70eea193452386e10c1a1c5c3c5896b148212d423046e197ae1dd4403846121d625aa26ad07f138a0a9c5eb87731ffa0bb418c89ed097a2f5c3b98ffd05da0c644f687750dc610dc26a43ed840205c2123c9c5048e0a9c1f6905d119a11fc4988c4b0ee6131c2468a8287db417498588ba854f00444fb4247938a177c00882a70e4e091c5448c4b0bf61314263877515061b8c25e884b1749091e1f6930b048e367c26284e9098e1b845658157097a2e921f6c4712616091e14285ff18964b445bb8ce30eea1dfc20c86e30d8e29945c491bf048e0fb2393c5df00222b9456a92570bfe12cc3ba8ccd0dc611842c288f113222b240ab870385ba197605984c302ed12361768ffd2282419c262848d11e118ee26387d0891b055c38143ed81e612321e8c4c307a10a9e153872714610a9e17082e5149d004600884c1054e18241f6846b0bce2a2a25cccb50431103e2e78d02854f0fb400882a7097215343ea42a787da0044322881511c627bc32e85e70bae18ec217840f1216275c15385cf12ae1fcc8ea88ba881f1cfc3048639053e45e432c840f0f45205600883ed0c7610bc32782bc86071914181863881df098c077480f8c8a1d562eb875487db0fb432280110bae18243aa47d78c12191459543ed8fae0fb232ec6450022182459543ed917619741f64807895a291232ec6451ac61fca243c48716f90fb6098864500221824595865d100e203c1f6858708fe263a407c80f0b0e25d4404898e901f2a145718809833a45ba403c65d138227d232ec60900221914595865d0c8a27bc2c3897512d6263c84a82df1f19197632e847f13e9)))) (q (q (ReplayFast.packedGroup 6 0x36e478c81f303ee3d1462b8f828ed311d43b346998ed21a6256fc02917e6084c06f909895af40745ab43078c160c1a569c2df254d2b46016802f0a2d2b3e299912b035126e66e98d9503e236aa11dc609047505361de814c845708ac957925089b7136c3e7499fa09a0382496c6570db226e2077c6450bde03bc3844927925a249c28d892891ab267c90c40ef91aa03bc2be46cb838246122f2c5e503ba1b2c78243cd8c8e0bec1e6499f933e46e2566c1c1125d26c61a989b0854b19141524abf8d2e327a2b9c57311a91d3e2e7874e91ab191446a8638956742fc2c64aa989b201f246ac78d0af908ce11988d48e0b068c382803694bf191442383d3018603745944a5584c615e2243c4a9090d28c62cf892e938313fc29c493b91ba24ec7fc499f8bba177c51843038c8a17bc320830292d71914181c3030af91ee614282e119c5042e26183cb02161ee249dc20102ae24ea46acb090b1226d23d8c5cf18350d7e1af87b0919f13144b847cb8f963532383cc290e0e233a2ecc8d50bb2235a222c2ed05ca28ca1e8c9c107a110ee32a843b19a61a5422248cd8a261c1638288cc8e0f144c2b246338bc618cc383879892832f6c23d8c0690fb21f41ce83a91ba921f66ee83a11fd51fb66fb82e51f751fa643e87ed0fd11fee10187fa846f161c11b492f8b9e460a467c3931852037c3ea48cd879215aa1e7c3cf1681218655484688673027404b833910c11a7e30a860d0c16000c53e869e91670e6c79447cb8f9638ca006c0f50019207e86881f31c75010e021881f07360e947eb40439fa636fc1cf8fd0808301040218e608af7182c286878e885310a42bd8324912313042618370908b142c296481f9b820e5c6e147cb87520e7c71647c19b2a0e646c947bb8c7a31bc192476d8eda437c6c581f51e251db679f8b431e111d8e6c58f2d073e3caa02fc05f06ed1d261b882728ddf14ac13946518ca2366a34fc40302b519467aa839b1eb1181e6c38d89072e36121ebc3a707422d2c0fb8f228783111c1e0839707ad0e0e1c186070e9236da303c7bb072e36ca2ffc0df227515b62e787c0828f1a7c0a3451d8ba2195434a83510a3a169466945638c1a12f434445618ec6207a276c8bd09622302269c7450eb61344943856c890f134c76b83c702c200da0a8c5f10c0d00ee01d801681a7070404fc26b02a100ee01d80d3013e4174221c4b3139105fe56984d08077233424380d30bf205fc2219219237200ec238854b24b1110e06987ca82ff0b74243817f0bf2110a243c8cd01a62a0c06985cd0c021dd432b857f139905fe069809f09da05fc06988cd0ac2121c2c080d3237217742a38a308ac3034c90c8581138d05fe069809f02fe13b682e89bc890f11c452843d188e2297a0bfc0d302fe17e42e688cd0ca646242fe92190bba00ec2a78a3082ff15fc2c08a54820b1c8408240d381a6005a083cd6f0ece04541e840d389da027c2ff84870b2e177c06985fd0ee61b5c3ba86e3026217e422185550ac618740008d630ac246e42c183790dc60b8446e916f02fe041a2b1c4ed0bfe121c2cb85df01a617f43ba86e30bf2110c2aa861d0002358c2b0889123711586723920489db17fc2768486820f1b8c2ef828511ba158c14d8107085a1db2276c5f906c1121e2b087610bbe2704377809f20ba034c2b085df0bfa1dd43ad86e309da12b455986451ac6267c2438b148ac317fc069809f0bbe417432883e90bbe17f43b98ffd1412288c23886ef1b7615848a346518afe17f43ba875b0e8a122e28091fd15a61f3a069c5ff0916165c06985f90aaa110c000861d0a8e358c14285df0ca21bbc2c188b3108a25ea328c9791536160c25689c08917034c4a085df013e41742fe828523721dd43b98a450ca225aa069c5f901a60d842ff44438986110a069c5ff013e177c82e88cf0bfa1dd42458aa7153a10b4069448b8e8a122c26848cf85ba35142ef808121061b241bd81bf0bfa1dd43a287cf13bd20ae281858b1721053e1a7814e8bff027c2ff905d105611ec23888cf0aaa2afa467c58115a120ae2388acc8bff027c82e882b119e17fc3ba86e315ae1604497482b919e20ac16e85ff0ee61b5c2ef85f90aaa234c2558547199a160448689b913fd20ae04f905d159a20ac497857f13f92b36579892fa4e62702467c09f20ba233c56f85df0dde24ba467c09f20ba0b7446785df0bf20a1449785550dde160446984bd0a8e2a3c4228a92925f2a342c084b52371234609486c919f60382213c2dd084d233e46685df119e29145c08a90919f177c2bf92731999233682e809e8ac7177c2e68dbb0ac626aa406cd19101920ae2c084b713811b4e259895a838707740e143478b9a4642069c2dd01662b3204fc017013e1b4c45b409f813e034c1a3880988e222fa1a3c4c10bbe17f43ba874508f610bc45d845506ca0d2426888c281a7034c04f85df0bfa1dcc36b828505c20a6c09d834681a7027c36980d308e2233a069c5df098211ec46680d317ce47fc46846d388fe027e04f801686430804532409f813e22dc190809f0da51f2e2c189528da7270c300877f0d8e241c4a9819d238d0c86190809f0bf21b4c2c089c706c30b7426183608da717e404f832115c6486416e84ab137a0d861b088d28643027c36989cd0c021dd43ad87450afe140419084d11392) (ReplayFast.packedGroup 6 0x108a004c949001202cc261895104fa1ebc5ba87e280132524004807d8c9a404a004c0ed1292193480a826f032e01f416d84c301ba17e41ee81c3020a002418685190a9e06f41278c6e837b0b6c261864d03aa0c340de426f85b62524261864d038603b406e85f907ba40540828009061a120404084c303aa14642a781bd0c7a093e01a826f06ee0fea0dec1bd0a8907562da910681db25242fc83dd0986070c3269015020a002428c802312fa03b4622859a81db0b6c186864d098612043da854f0dfe048484181bd01da18f401a837704e503b607691a6837b40e43a9804881db16d4001841b0a89002616d82c306460c9c85f85ff188a45a40cb819322b633fc14a9291010600c431287bb189a32e467c8c2517fa2d9c6778c99049e03b40044105929219340e184c305b617e428c81cf03aa0d5408281c519ee19340e282db061a04c40e7802312fa0c3c1ed8481178e06f40be85230ede14c21aac2a508e226820dec1cf0c9a008c24087b519aa2f1c0de410594f217ec3ba8745130204141aa41bd837a156a082c519135a041494d88d486ab1cb439086e3123623ec063891e837b193480a83c316d207141aa81610b6606f401b41d58c9a0b6c18782c306460c9c13a8c4502fa45a467f80830c4a31346398c9917fa2d9c0f98139007e0752152ca79192e0a92186c11f254909b623f8808838725242fc864d202628c418684811c3635b44be8519039e130c16d83390b5a4054187832314aa0b0c0be8195026205d43b7853108d209b41be854f150a2a0c0e18a4094ab19348098d6d1aaa1ed2518c9490c9a405426182db067216b42334531991632b46308b7f007e14c2186c19714aa0c324ccc03522152526875894893031f3c00b49498a3224860e7815e8ae715cc2bc41058bbe173c2c385fb12b62574082877491cb260423d86df149d23862c38acc919f233c3c948df92461dfc3638d9f09d60c523a5c3cb097610dc8418cdd17de06541ff80ab13321d2a3b4c95b0ed22572407c587101d20ee41d8e288ed30d443b448c79882231c3a1415185be054246bc1dd14392176286870e905b080478d40ef8c8203ba0cdc47b0335203e9458b3510b91bc641689fc8d972384472834d11ad176646f85d88bcb13fc2f246658c12203a219c511124100662198018865b1834305903900061824185c41f108102fe19680be846f08dc1854499832a1262129c4710cc9057e1298f5704a6057c1fac27d04ed057e0898253129228c456f80230bf217bc37891430586131482e8997002e0fd45f686cb122224340af890e95bf044c2fc8253129228c401189970de20b0c82e8bed07a30f4490c4a3184a625363238d629293094c67387bf8f7e09da4a3c5d71de1136e10184da8d6b190401243f592b2146c4ad4253a1d6044c1fa82530466246c5028b07096a13e651891b884a7094c1fa86b50b0e248c3ba85cd09f2130416d85d712461dd43a28b27094921c6491881588c21dd235ac923231217344ac85851a49094e1fa825312461dd4939846084a7176c4ac825312b50fd60898a230226257c08983f502261ad2403c5f90ab50fd64fe84b50bae13041fa92be8fe3284428d8a0487eb0b6c1fa46b593fa162495f89fd096e28222b1c3530a4914ce30587f0894b0ce400b43f5932e0ce63268682854b0ce41528a848673310452042a58382104a136c5f920fd09462c3858512b108de04c809d0949089e1288237044d071616d8384834f0b742b141a187060ce2089c5470aaa0fd415288150c1225242fc864503422cac7728373034e14b42e185c50a1204a416e8465015a05ac0b78113006d069e30486451656201c13686090c8a2cac1b982dd043a17c4148851910e2201c15482c71b723e1c78c8f45007e105c0d38f67038a1ad429948078c12191459583731dca0b742f885d508ca02b4810816f14ea052c14f92a68343201c0d0852d12de20343f4894d128d068615281a1100d251e3f48946900f2b7c403852c95bf2b7c40a82a50c8a1754506903d0c8a17c430492e31002171c12d8a7495bf20541fa82a50be22d94611804c87eb0a9440a83810a0e17c430485d50c8a0bfc01485650afa0fd41048ee5129525368dc85dd12992b6606f90849597374c4dc8d86937b0b6c15a832692df170c57b8458855b170c2de82ac929315544a441a1885e0d740d0436f86de0d742b04949854a3d5c40a48f7898223da4a3cd19159524861458bb2915b0be463c44f989f2243234bd05d248d109e1618082854b2b7c2fc82a500760b6c56c42a5854a00ec2fc8373084e05c434b8b38884f0a942138547137a25bc46a42a5915a17e449082a4915b17e425e8ae7054b17e415244278bf2251c16e8ad9084e00ec4a383731159109e2fc8947084e24862838579041a0e0449089491671109e2fc8427128f251c01d8b2505b617e456c4b25928e177c58292732371251e58a8921128e0e0258ac5f916712c2614282d68d2f1a5c10d42a5854a2ce256fc5f90a0e0e0459c864515bd2486305864d0eaa0b6c2ea864d0aaa0e14875892095bf159419b885494bf03f4121494d88f627c2311c623048525264a4833717e5252652f8bf2928f19146b18b0892430e049318ade91f724844a4894d0b2a23ea48fc91f128e23e42ca894296132fcc2cd832b21312bb629387ee95c7)) (q (ReplayFast.packedGroup 6 0x159203ec7f525360b6c255864d03aa40540da807d0a82093c17c86d28a8312ac94d81b50fc60a940048ac314b22b1414285fd0ace1b4c3ba87b505be1b8c2a0407d8c9a405494d807d0fc60e1c49187750ee61d6c7fe801709422b023fad29b0c1a12ac50047e3909e49cc94d860d08d51f76259893e8f6b12cc58d46d396ca2aa43da457b8966250a1ffc3cb249d0dee2598a08854b49cc3fa884f0da61fdc059836105ba12ac6a282a50af606fc1bd83ff253515ee2bd929a854b4a6c16e83611a8a02cc25582a5037e0dec1ffc3ff07870f0c04086c8854b183c8ef82a48af71804802860f0a4a15ec3ee42a5886e0a9232ec2dd12460b943ba877f0dc61b1c32e831304d2055c51687e28fef12cc3fb401589662c72002c015000a00da3fdc2ff01c110fe2a5800082c3058421f886c8fef0d84504420f85ba090c11e80ad041d1fd62e986490fea1fdc25588290c1a4a6a3fbc38524091fd616e86d28c63183461344a18956183c25086308fe712cc4ed42fd85fa2c2a1b0c55306c11dde89c908c8ee310b438642eb8c360baa24cc49902ed1d26172822a8c271a0c00b43c18e920042164c553002107d67ad8f9703ea376a046c08d059235ec1ce8d7c85930e7c1d08efc811b3be46bc83a91df5001e01080350d3e001c30983c1011a0b221e0c60d0c160084019803520720fcc1e046138c2618f42cd400780421a7c304860b0ee20a9c2a687771496293c524858b000d1dde010869f006a07ac19489f10c12182c0ee8935126e162c1768d108d3f18248108087019a427434f47718c2e18542a988d2859f17e4167476385b61754304864720210b3e167907e8e33130448142998bc60a6497890668e1f162c2bf88c68df70bb438c46ed8b9e27ba2f9c76316260ea41ce8d868a1f154c59c44b185ca275a22bc64d0389114615e85eb058d078612481f11d3906960d28a3d03e207821e3c17b02ee042445243b195c2277a130c64b090107961d882a8837b09840e585f50379016e030805b08c906f683b84c111fe11440de85190246153c1ba833516c5072e004803a837b09842eb81bd0c1a10c443a8d19177600ec0e5870f078e415a0e5c1bd1a32098443a803b08622eec287828902c21bea0dec52f037a13f422b84c103961fd41a482dd0fee369c20741bd885e2eec13084c10a3234d403f81bd0bae138c0f284b120721512258c003249e431c0e7843284c309845ab84b1006a008437644b18a1a35b426085d7085e29ac11b410f85ba043a130ca3f0c16175c21784b12012048c08e8a3f04c214346b68b57006e0cf489f44b18a9e146403f85d70c16143421784c108b6236c3b885f3051e17220d6c1cf0aaa06b43158777039e1c2400043b78b4e20b44a7414189620eda05ac305000502863ba872d1075012e05a80a10fe6012c0a08d5c8fe702844f18d508f9b36947bb839b1ee508ae135822a8f770f5c3dd83991b510f4e84483d2811718fc52f808a8f7726e4787476f84ea3eaa3b4c7fb1141142e396848e8393142c0e4852c8ea7131c82f8d6e8dff174c3048643202d1bee14691148d530d244134697886218342eb920d246519f62e889ea86db277c0ce88c286b70d6c1b686f68cd7173c335457b869235aa2b9c4b3164514c6259894484cf03049278349076a099a291c4ad1279144e16e885a89af334c2d2840e89370b64456443b896624a221ac4b323b21b4a213c911038225721edc5cf06a210ea1e4d299115101661b38058875f1304091871308b10d9e091836708b10d8e1b180af1ad50dae2e784b713610d562598aa2864f144c4b142fb9e463c941cf8606859f11fc34b42a58bf241fc1f08a40852b12cc14a424f8966284211bc60b10b9083e10781c282bb489c32783670b860ebc21a410f815a23da082c351069e2a3202cc7f300b101fe004803b0c1601fc28c810501660b741bd832723d9041601c8599202d03962dc85c30ae501fe2fc800900fe0b1401d824f020a1dd4261860b0a320394152815d0f12143451f82370bae0dac217857b0be606e44a5870504460474087861d02e908de28c812108f60024182823715923e920aec5f90a32156a072c5f9001201fc162803b049e153c0ae86df04d901fe28c807f0242002401d85f9054a11ec07242a587960b3a072c009049e146403f8121020a1dd4390905d2536203c3b4407fa52a002412783050bf2146415f854f05f60a942c38ac901ca01fc46f8fa285f717e400482bf0076093c0aec305020a0bec0ae8fa485f7411428c81cf060a0ec47d28ae3123a246a127c6450b3629ec635870882bb002428c8ac902ba0bec1279218867f01541bb4327898602bc87c4323898602bc87b430d879200da17dd21923be486a14ac4ad153509ee2188bbb10da05840d18386849f1dfc36387750dc612b44e5822113b908de94d827a838712f424d8236837b006437d411b8862135c19f40d1a2ea422a004c0d1001225242fc86df20ba0b6c08d89250c9a25f43c58085084d046e09192a481a300242eb894905b6130c11d4009a1d60024323894905b617e41278327058606f417e82fb052a1aa406880a90f9a046c0e142958c8e1aa433e426f89ae407a127c009037a0a0439f80d0837b0024323894909860b6c0de41c38c82422a0dec1d50b19041649186010bfa177c47240ed9332) (q (ReplayFast.packedGroup 6 0x151c46284b50aa6155446488bb0226177423d84251fba13140618d0f0f86027a061c4b50aa623242a388c50bba155445d842508f63f7426285291ff646242e680c3002e160432940c38032151c4628645005220cc06181ad041a2ca4180809f914e121c45b40198032027c0b082a5051e0094464821104290be689e8b8a8033006404fc8bd02c2027a00cc597118600641088016854b232400080251185027e1ee88bb013e143c46142158ab2005c2a988c3054a085200cc1611176006401283e711920a9421787230d360aa424242a5804a232445d83e7117e1dc41e68631118108564618161013e22ea108c025119214c400c81611176130c27f8025119219242e9868305ba22a42c38211081e14741a4831e842312b400288c1085e15043d0401982c222ec3d6847b1192154c2f4854d1186231451b809f085e00643d084bf079629ac10a811d0e4e1c520b0c559119200942aa88c2813f22f425a851902c2230c012854d119100962fc809f0bf2009415288cb1152161c28c836304220f2427c4025804a0be432088ca804b0be44658363117a13b42c280251ab646e217cd0eb11720b946cf82f9098e230217cd0eb11720b944918d9f0eea13144b8866b117909b62c28b8b0daa173c2058641118105865c688c4813f0be44658161118a072c2fa80170b9a027c3ba85fd0c02168423d826d1176118c36f9105098a22f480788c0813f027c1a3801685f323240b088c50bb610d42a788bb06a20fea0b0c01711920be445c81611196162c75041618bba10d40b08363117a0d4c3eb88be85f323240e582f91eae232a17cc8c923821dd43ad80170a0215fc2ee9007037e0a942c583ed0add0a9646485db11520be446484e51172248c3ba8745115212dc15288c48a83059c43644b79152146400489230eea118428685f50a8222f427684b7117e1b840af4541870e12b446044e5861e2324491877f0d8e1dcc7fe85db1152161c45c91b90f4a139455d45318a9a2312291c569002d140e2c5882b0f36451a266c4cd0ddd136e00b858b145d1366101874889a714242964433940628bc2198a18896726b44834489966a288a1e4c3c91185067e00c87bc81ef067c07b886a890f0b0c1bd444385ca233a21dc42d014110d68fe80168867050400b43e786c6232c1f3858b118a153446485db14da0fee0de88be87cf188430b861d202e0f9a1e5c8c3002e140c1b188cb0b160e542f083cb0ea21dd429b892306fa2324324859b092e21f46f0839f1fe90d8e1b1827687cf22a41e484da879b12fc25d88bf0ee223021e5c74509a639b425f88be86c70d8c45b83cb0a9a3eac46288a70ede077406c831d05790f2e1b188b7119201fc4618547114e2f1c16188c506f7077406c436384d219141b18f57212a232445c82df0dfa11ec13686df11750d8e13485f10f5a154c7ab8fab013e230c45c82df06020c4c379846111521cfc364432f85b61a0a18fc8ff117d0be600b91e9114d027e00287d7095a230400282110f5a09ec17c8017119221d445c828f1152229c1e4809e85f312b446087ad0422001413d82f90ec63d5c0e588c285f312b446080050bae182421887ad04f612e45dd84ab00760be446186e102c217744628433090d0be625688c10f5a00141b4896f0d2e2fea108c4b5117905862fe87750eb6005c280857f11521f9400b91fd0bfa1dd4454846109560d241da83e707f622f2085c1610796430c927810b015e068c382821109110a9678288a6852b153421b85e90ab226fa147c5531185041e216810681171b1404541ef83de2f1c11e426f84d60ba485d424f87523c420eac58304060a1437d41af835e0a3a0dac86908e221ca076ccf501d903667a18f4509e23b5203ec6430bce447c3c6858c802b10dc8e44005800a075415280d9040626bc13580150aa606d200ac005052201f400a803b0a6106d600282a501b2391c37286d50c1e0dec28081b50a3d036600b8015a4e64a6c4b9801481a7182c93a8b38802b49cc002801501b2034c2878ac481b30054002807d054a0a5494e852304d603644d74015a5360014939807d054a0f2c5ab80d3131e005449d86e50daa3c1419740d387960bb44b88577098a080483391b514c900160028442802b12cc590400584de4a6c1278b3905f2001400a807d054a2b1c2b9892309661dfc1aa8aa0800b093c59c84ab019e49cc152821d119a0f2c0b08b570ab60d8c86187b7000a02a41088056802b01f41528015131e034c562401580fa0a9400a831f0bb6248c8f4877f148a0d5636385ba863f01f41728354802b0a9418f820300290c7e03e82a50bb6248c8f4877f063e291200ac07d054a183c1aa8015038208aa17cc07d065e14c421d82e5104a13946cf424f8a9a154c0da824f0fba212c19785e124e601f421d82e50c1e310438784370e8615ec3348bee849f01f43f9824f054a16ec560837b05af47cc782426f93064a6a0eac7f300fb49cc3f1929b05b60a9410e807d0fea19341c281cf036a31cc15a826d191506d6152821d086a0dea03ec64d0fc600240da807d25360a942fc860d05b607545618ac515fe1ed42ca91410a9e1dcc4a08bd683ab175480841b580fa4a6c152821d0fc61d8c0da8f570046002456187b50bbe0a1410191350c8e09bc1e686e3203e0b5c26c8157133d06d632383cb2026) (ReplayFast.packedGroup 6 0x8e43628083036e2b741518a7d08b506de0b885bd0bee15120bcc60d0b7a17dc0668c9b01061514151867482e30e3c1c88b190c1a18244208a7680af417411c8057009a17dc21785d703c205c4016809715a208142e4417183c205e45f38357085e0d9c83b811d02e208d42fb85d7006e098466181b7058e1eac041426182e208d402b828e82e3175c02682610bee05e402b842f03c208e43f78ad100b232d40b8426182f21b7c02685f7085e1824306861508aa48bc00182f7234907861c6817984c208d414882dd085e05e430a845b03c20a541218b3b11e50a5614881e1214a23ca0f0c21d061e09f411e824323b6429419482f307720784124914f213e40d20bcc29500ae10bc2eb8c5f05ba098411c81790f0e08f4155848d08b10aae16e85990f1505e614a80570fde14fc21785d709c608d402687470bee05e4155429d815a090a14ac239051308d42ad42618512015c13087ef0472013421785d7157a0a5429e8516852b015c13087ef051214444b1428980ae09842fb85d707950986130842f0c2a1152130c2dd1a2a015c2fb842f08d22fac19a841f11b20984304860d10822c62130c2890fdd096e17d8607074a22ca11cc88709820b744698235885e2f9c11a835d06ca08e42a4870125c508e611a8be700ae2bb211ac4c117ce08a411a80b3087908d62fb842f15160eb4971422985ba130461341a18056143a02bc05717cd05e63d782c680b710cc513405780ae0a2c146805b012e00dc19a8abc821f06f42ad405b809a0a2c16e84650a560a2c02682dd08ca074402bc28b009a0b7402d404d80ae0134146828b021e027401b833d1579043e02685c50ac903ae04e830c80af048c087805681571b241214057809a0a3414585c50c160b7421780ab1a2a00dc60283f3066a15ac10684c116560bac02b8175051a19c460440ab809a0a3414585c501560b7421784c108b205e41f982350ad502ae026828b051a026401b84c1053a0742026d0770bee182c3f7811d0a0e0b7421785d701da34540918306805702ac39f81cd045248ec02681cd0d760bfc39f852b068e0734055852b022602ac0e682290aa600ac30485d50a4e4c141b790ed161e488c1a481a10c8a15542f8880113ea096c53a85c718121314507846f01d61cc42128b0084531cfc320909917e507362a981a10be23b6c39f80ab00560bfc2a381cd04520c7c0ad8295086a1aec2aa86090baa098458182bb000a43b413b82690cf203ec977842304720b7c26688af2036275a130c73f0c8a0b7436481c9014e098218fc5070af209dc1188ab8857710bc22c81230ac10a5628492ea84531554282852c842b07cc79241cd83d232c442241b5809a1a820d0c6450056151c2aa873f072600d40108a0d0a1214b40e680c58d760852055c02b086a151c39f86450aaa03145068393185200d4010850907fa14b405581cc818b00ac21a80a90aa600ac17f86bb086a1cfc32285550be218242ea876307d241ec409834906d214ac293835b076a001498282e322f2422c215870904ee0b7c13483bd0afa058c2628115018a06842268a0e83431c7c395848f1431031600280c5089a1ca435686c70efa18041898a88818b00144f585f308f6486437e87cb045225e2015c02b018a154c2aa8d8f000a1e04304907f2432455c67640c58aa620c2015c02b0aa6151c14a8830805719143f482dd0056238c534402b8fd20b746a08269018a006c2aa8087012e1e04016846510fe00bc01586450be214a42a3852b2146163416f81a1053e133443988510dfa251c0da429587da46e42ee882284e313fc4704261882e08fa00ec63f078d001e003801d121a154c2ac87191216243c1b892d4803b15342ac8260800f153400e8cc90576192c2a9855904c21c641b88271063e001c13989f0800f09c42ac906d0a9a001c61490eb0726236438380df052a085c0f6854d20da273c4ff8a15002e34744b0427199920c74325859a800f17a483685d3000e2c444c642618c9611ac80a906d000e16d4138401d8a5e0b6c66482bb20da00941308559003a11ac27284f903ba11f44e2401d99920aec01285590aa614bc130906d0e3228dc00e84210f5e073c1e683df1b3607744d6442199920aec18e876d169e3214025401d8ab2192c16d8cc9057618fc18f8fb104ca022421084bd003a4bba27cc61504ca1212276c24300a61322130d06d04ea2f1c13044e58652133c34f44d9969e321225dcfe91fea14d47ad44b78ca21f041d383a11ea1126e070858d04be166a245cd611b6d121e0f88d8480fb3eac12f807c89032d2c5b7446384d601ec0ce81ff20b6471a21cc2dd0d0510d639f86bb0ff50b5e16b92508853182c93a441b8b061362207c4ad098e49c2137c57f257d04d62f1826e807b04d401e415983060562205c60d0eed0c9e2868326855b16dc156420b88fa082a1fdc4af113d046e25d811a87db20340024293867a106c149871087cf173c4d843cd80e6207a1e5c43910c10d8e16d8428855b16bc156434785ba234218fc49709010c062bf848a85530adc24d42a58e421cb4083428f858e4be2136c3491aa50856364859a842318e48388276835b001495f4059885e01620b0c8ed0cb1030e85282a90805027e3358774804b00641b188bd013e230c00c8025119215342ac88c504da22ea04fc8bd0032))))) (q (q (q (ReplayFast.packedGroup 6 0xcc88f80030122023c7018e051bf618bc41a41618a2644e40b0818985ba10a20b0c5130686407489680338a26000c2f4803301ba06541208703122d00ce28985e90006174c048808f0336062420e9289108e137c3058033211205843388df9053e3eaa0c4c5e90ba6025404780931762384c120908b18ce044401885c90312137c3eb86430352105c283881a8313023c04a80931c26037c20f8b49031220820cdc6ff09be10744094189968e07a470740038006307c0c484bd105106260c486430006307c059819b165606a60028811102e024404a8b790b9e1abc915880a8337154c40d4189906a0b7442d8003183e19245958005016606240cd887b110a17443c285850aa6224a0cdc8030122025424987330d86024c60640038c92000a0c4c091012645040c48857181a22620c4d1410e56024404a809317ba12520add01d0ba617a46f1846d07a60374704400382d6174c21c80031051053e89c915f2115000e04a808f0126183460f80031742053c5d84003983e2cc430680b302ee1d1c10d800301be056a0bbcc1f012a024c662870b1366333a0a7d15f08150486003882e81df067460c400f81de003c28c8121096a066a077c1650012072c007855d00fe03bc4c3896d0bbe17f43ba87730dc61b5c23d85df12ee36ec33988dd05c21ee40d48f8d048d03be0138015829e146c00785190242053c1a882530b4a11c430087750e8a14840df80150efe1b1c371842d00fe072c004816502ee0b745b88a5301de070c52e4177932a1904102414f80fe27e40a7800f0a3204820a7c00503350056002800f00fe072c00481650bf22a2400a8a8d146a2a042c2814f0bbe109459685fb153e1dd43688a1f07dd005603f81cb0012146c4bb8853146629fc16e85df04a604142fd85a5085a1dd454781770e8a1b8c25e8081079e2a6429086c9037e0c8411e400f82ee003c00a8189035a153c10141ad8b0a05948e0919723be1dd43bf8353037e1b8c36381ad134a2b9453342038312003c28d8a0a8313003c2c28165004e2f9c1c68349165a258200ac00f0b0a00240b28015004e2f9c1c68349165a25fa00ac00f02ee002400a851b1549005600a800913b50056002800f0b0a24c2007c00902ee01fc0b28519001e2a644bb8a3300ae2a342388bd70ee63ff4222889706321314547801515262be4493400f80fe0594007802712b1003e0bb839500fe0594002854f140a01fc102800f15ea29448e082e90eea367c37184c5098e080c578400f80fe072c004847117ae1dd43b9877d0e5a3ff4359800f14ae20f441f81c314a60eec27a875918322a542c881890aad070e5eb877f0d8e11143c991bf01ef131413483f70385003e53c81cb08e24b441fb8bd70ee63ff461084cb098a1df4359888d05d20c643bf86c70dae1dec351807f21ea03dc964819d04d209340e18afd10f621e485b81dd025a003c14b41c385ba12f4107918f038508164ce896d1326248c17484710eea1e4c37184c5098e2654101c4bd0f662e920bbc009039601fc0774165840605940f08177037a28a41369224840707840bb81650406081458684b5102a417495588ee840b06f40bb420382ee29cc91241e183c2080c0af821d0a32073a101c5db0b0e46e410181e102ee0b6c25f89230eea1d6c2eb84a5095a16740de8a148407078443a817683c305dc0f089230eea1dcc3ad8ffd040621c440284ad13ba09ec2188017094206f44f0420383c2176c2c3888b237107862ed85fd0ee63ff42c391b9034724cc27087a482ef00140b28587257e114c50841658b0e05dc30087750efe1d14371875b0d8e068c00284b502ca06f40f089ff1882088482e89c7004a2b4c7c641e180fe17c41084165895a00140b288051116277413d8017040613745be40af8986012420180af01d5068e0bb88150c0105de0bb877508fe009482e800508c105de23f80250a3211ec00891c120ba05d62a78a4082cb00240b286010eea1184332800482cb11fc06a802481f30bd42df409984161cec5c5408587ee074202dc3352421009e02d84c105ba05d42178be505ba015c260905d00b60ebc0428099023a020c3eb804d11a6009c16280f9007627d418281431f4a36c41d48fa281f30b746a281a301f21c0c90840f9866e1592055cb110725021604280f902ed026621785b508d20cb423340838fae015c026842f0bae17a400384690452170418282930005016e83b811d20ba015c02680ab00b609fc20082bd01061664595405ba0ee059416e82430246047404c805b006e08fc055804d18a6078432480570982234c4cc41e18982175c3418b2b0816000a055c7170c9a09f43fe405985ba1cfc0554057871a016402b802680b747ac121405997ce0d9416e8d450ab245c436f81e1040a01643eb83f700b5081616e8aab0c8a078482e804d058a0c140a18ee11d1a3e9409d802483c32f9c1b282dd1a8a013401d81b787ee01620b8c7d906f6212202bc04d0c12182c36f860d0c2a23fc91780030bfe16d421783e110b2432a026c42f009a05c436f8be706ae015c30683d90006183430485f708ce0c2c234405780ae175c11c8be70bee10bc3e3417184720a2426081710bae17dc02b842f205208e40bcd20b03a105c682e8057047201342fb842f0b7a18540b881b70a8a05e456e845a836f015c82e842f0c2a) (ReplayFast.packedGroup 6 0x8142a385530226289c0e481eb040614b428482bf02e20b7446980ad02d605bc5378036840b07241c08d7e84070fd428741f98fae074a0f7c20f097a02041e786c883b70b74045415995d2270a0a7c1830496056433f814e83a7070c355802b0076154c41881d303b60d7426941db8bde10bc2a385550e7e0e4c23441d3885e17bc30485d520522c0c0ed81d308b1076e02e86092465070e0e180290c8a1c24015875f189d070e3c087be836b00cc3ba81758b9a195a049c6df124100ce2fc8175036a024c0ba81b50bfa177449181c302ea00cc0da41c38aaa2baa0dac1b5009a18042fe85dd124611ec0e1854f1376059459941c393de05944c841b58c0217f42ee89230bf2495c2a78a4282eb06d401586010bfa1774491847108f605d456a41b58c0211fc82e8024836711bc28e400380061e420d6c003080d06a6001834a8337000c8494193800610420bbc00318b105a60018c6482c3000c1df415b80061a2a0a7c00303b5052e0019120825f000c8c34121800642da084c6b10296009207fc04d12ad03463e181ee815702ac2a6842701a209a40558627012a190c50a895d0b0e31043a686b7122207e44e580d583fe01ec069c8e30049034600380ab0c4e025428c854d13ba25740e784270d1e24443a6826b0d6e07fc1278f12817b1ae482a40bba04213b2055c627012a0e5432185e70c1214642e9873f05ba3514613854d0176238c028849b0d92029c27680fe80a31cfc3048051015621ba05dc62705ba1cfc05e86bb017502f628c8d450d9209da05dca1b0bce02e60038714812b286c04a80b90022156450c40b98aaa0b2456d409593da02542aa80b88047008c28a40b98176206405c40bb81aa002450940b99eae17e45234095812a00444ee854f142a47043bf86c7016b197c13b40958aaa27b2049c3950001024619e83450a89023e2168ba68107130c2b880d280172c1490c40038006020c3ba85fd0bba20842a380910006020c3ba800b0bfa167c491808f012a226c11787da8123000c0418775012217f42ee88210c02024c05a847108f61fac26a87e6816b02d404ac00301061dd42fe85dd104202542a78010816b000c0418775012217f42ee88210c02248c026888f08ea153c43b40938126000c04187750bfa1774410854b0006020c3ba8091012a180411c847110cd025600180830eea3fea049c00301061dd42fe85dd1042152c7fd87e68123020c3ba80031a721ffa041c6e3001602440498c0d11ba0b5441a8ad30ffd00ce2fc843e801700cc00188030106002c401800312463d5c41a4033801600cc00140838012002c42185df0bfa000a019c54723822082005c8030eea00cc00580830e2e206c366808f01261f7c2c387c90459020e40d88110eb62e3c00b864d0da207142d78083070e202a041c095011e16141f8400b8eea1d6c005881b171e14cc00b400b8e5a002a019c775006617547ab87750c9a1cb40488095106a124c0e2881680671b8c048809316121ffa005c091012a20445bc8816800720bc0908803010600cc00580030122024c05a82b9106a303417286e30de60c4c55d80b904d606743d440b9a0ca1e9a05ac091012a023c6788e2101723aca041c00b0066020c18280b50ba6024404a808f0176213417088f11d76389c373816902d61a9c32486890d06226c5c788a28177002c0198083060a02d40488095011e0b9475d8e27017305a40b58c268107024404a885f10720bb48b986e90d861abc3cf849320ce356442b4033900602f401984c50122024c05c82e68067024c05d80830066023c70b816b199e0422041c083006603440b580bb02ee04260b48c2681a300cc05d80bd0bc217a4047809301a238440c98e0908cd034631780910126435440140bd801620d205dc0330006174c8bb80bb029e127c2f484b8817715d4019800322ee1924111859b042600c40dc91ad14f6422c4b88aee8067000c01980bb042e086406f8035195d02ee01980030122023c2ba80bb017a380a05dc0330aea000c048808f0176380405ec6490b36088c8eb40bb806615d400186490122023c275859b0446475c6f940338122024c7568ea90122024c01940b98bc2020e2a68820806713ac751400ba23e002c0018033010602440498ea31d5213c47554083a486190c2f385d30122023c3148ab30aea3eac0cb88b50d9e08240548df51c0a117c89f90731bf900ce2f380030ba600cc88f8fab022222d2019c00b0106490c31380bd0176023c049911f093a065433880d11bde04242ae83311c32381c34c81728017190c30480030ba6002c0198fab0006190c2f38091012a024c7538ab304c61f52041c6430c12174c019c16902d61892005cfab011e02540498e13048218ac01881b4800700cc88f81610006056c120808f012a024c709800b1c4e1cd41d5400b812a056c04780031c62066c2898df1006638bc5d6800b017a02e405d80910c5e020c42f88991106223c170842d025e375c34c419b812a056c0478003176206b20b0c5130006056c019808f012a024c70980df048203748458031043640942b2415b8066144c0b080df01ba490c18481a90336053c30583c502b505860b081a8835b0b7493a41a9811e000c04980330e362e8428982dd24ea056a0b0c5e90066144c88f85d302c22f540cd8c671c12053c30581b28337)) (q (ReplayFast.packedGroup 6 0x96c02184b305da1222018c0030a9e004401685d50072073c2e985d718e635240048a0908ea33da016c03d0f4616cc016825f04ba0ac2016c291000617542d880390656475c0e7828311d60ef4071802d02620f840088031168a2d645aa8b4d16f601140c0842516be028a018c03911d60cac1de802d0b62000c1f080110baa073c09f85b100060f8400888eb065617542d685d30bae352423d866f023e34ec23483a50e7a347a016c5d5039e174c0164003800617542d685d30b62196c2ad40038062000c01f404b8466195a01fc5d3007217540e7802d825638ac16383c9189a051467b4003807217542d785d30502073c001800b0a2a352404d8d6d0ed231b2001c5d30062175401c81cf000600946a48b59187e05146454003807200b42e985d5039e24841ee800316b231a46438c7300ca156c078831d191e0e5461f8c7704ae013a001c039005a00c401f85d50bae1224025929f009600e42ea8031079200b423c8003014a01d406c40a5805a16b42d9831d056501d601c81f303c223d2001c5d5007224841ee85d30005012e01c85d500620f2449083dd0ba600b42eb8a0908f2012c001cb5d16ce01a418e855b16aa2dac5bd8b87072a03d45b082550005012e01c85d500620f242eb8a0908f224841ee802d00ca33dc18e804b00f601d40f98c9d188632cc6548259009f060c001404b8baa244a01fc5d30baa073c1618b6718e603646a481f30012244a018c5d50072012c0e7803119460a0428a802d0ba600fc6a480a5190d00fe01c8131001200fc2ea85d714c100fe2ea81cf1a7633dc6458cad16fe351c078840d063a12cc0f98489007e095c0d682f11a15012e018803d807209a42ea85d30bae073c15f8cf318e6352425983b117a6025427390c1091100c601680390c3e17542d986190ba6175c2d892f90562073c15a825f1902475c19580e30ab60e5497188590712100c59b809510aa35240dd8c83190e31ec64780bf18d900b601c803104ba16b42d881df01fa007c0168087207607b41419081071603e2018ccc104ba00e42ea85ad0bae16c40f681e919860a4400f8031006a119c23488d9072a013c092804b14760f2461f8bf1007a2f22027c5d7000a097402785d50b5e174c2e582b523ae0344409856b132e195c3ba80331a92198c636404f8bae013c0a9812481a309748eb861f0c4216c45f5849902990046068801113e1041e17284c70c22403431d840f0d860ed42d182d116ae148a008c54d00210346083816f01a203fe2c5801681a305a40b780d1020e178407f80110aa61bb44f780170afe05c4618814082e300442a986ed056e0506258909081a327140b7801701a2041c485850313ad0346297816905ba0344485810702de00442e9864b038a005c4e289ed03ba13943aa90170cfa05044f4416f8022154c4f786490c1605a40b789e916560dac4f5416f831200420b4c0110aa603fc4f7890b04e2255a097d0b1025d058616d87550982099417940ff81fe041e00882c913ed03fe008800701fe255c48584ab0022174c4eb85530c9227bc25881070bc2183c65588c721761e640f886eb1381041e2c582dd0c2503fe48580110aa627bc07f830f09620b5a07fc0110aa627bc4858f050e861a4c008855313de192425585d313ae16741978016802303fc4f7816913ea00444f78023000103fe00889f50b9a072c019918901fe194c2bf801681ff27d40b28957000a27d4008804d039500460b782a713ea05bc0b88011030e03fc0c7819102c2041c1ff89ec82c32a2432e9256820f00144fa80330eea1cb4390810715aa00141ee89f500661df435987731ffa1dd43968721020e276c43184c7077630643ac8d9f062e0964446818302c106464fa80330eea1cb43908011132226241bc89750322262c0cbc42d098e1aa43b34191888627d20c7c4c313ea00cc326901305b6063c059827d066626f40c8418f932226241c3843b1315061e4fa816f02e200cc3ba89ef030e01343358986830f27d40b78033231227bc2e680050ca616144f4417182ca27ba0b7c1c3000105ae3eb809482d300ac000414d94f60cac475814c802b005400283d0812b0254053c00b0bde191431c857d032e31ac13b4095814e0254673873f006d025600580a70bde19142be82ff00661dfc36387750e5a1d1404a821113b502563ea83b5038613141fd86410016189c04a82770cbe24ac4bd92c3154d029e015816905ba351417f82dd014d05a62e6800500661dd432b802b0ec1029e21a873f0d7609fc0538187068d044e4c089de804700ec005c00b0406008a005c0230ec6008c015800a8053040c0d4400b8046044c55f80290c8e18243aa85470aaa00140b4847b001505a600288af11a9008e32382fd21d624844a690eb02d23d5c011416985b641340548aac82b32d3c0af4109a1822722047c18f02d1004e28781090406004c295808f039a00ea047c50f0c8a04241b085530aaa07e40d389f5002e280c83f8a0f1432160404741098026143c014823104ed03160ac890880b3274c0ee891880270d8400940378c8a0312009c1a10aa6080c15f85470aaa042401b8059120a4084009410999862f1c557859a80b3044c2aa85530a8e04240b587d9000219143af805882d7036451381dd149a296c212848a821315542a982dd11a605bc08440378aaa) (q (ReplayFast.packedGroup 6 0x24c01d40b58b9a00cc8c480b510ea00f43b08794816b00cc3ba87731ffa008c05a86df002211ec3b080090046277c0048933144502d600485cd132e195c054c4b5241e068c5484023812a1f5c05a8761012a034401182ff00661dd48c485f1001217343ca8657007a22542188aa9023601bc5dd80e106b21bdc054889d0fa20ed427e895f004600cc3ba875b0fca005a068c02300661dd400485cd132e195c25a89fc816b074c04a407f80fe17e4068409f8bf2027c05a80d183f22ce205ac0091225027e004891300ff025458a406d92e200f2007c17902bd002600780270011003e00780330eea1d1403681bf013e01fc05a81b713b201fc03681bf00661dd43a280b5036e0254502806d016a00cc3ba8745037e1f3c004847100661dfc363801713e622248df80f7007902d601980b50ee901b6002807f00da4afc04a87f080db01b4004807f0252027c04a85850afe034400b89f913b211c444484c503dd03462c28a0480db025403f80332312173401e806d140a1734019918900da027c03f89f913b211c44f940b58cd601fc4fc409fa1d6002203fc009013e042c03f80330eea043c31380d102b602d43a5803c82b719744ed40d1801214642fc80d0821f002404f807f00661dd428c85f907fe00f405a810f142203460de80d0821f0fa4004410b813e002416c84c3030502d625684710549027e03f80330eea1d6c3a28009002e26042bf850102fd002600480170a32027c490864d01470b6c26181508013028c01e809f001200cc2bf91890b9a1e52051c0a3013f059405a809f001e00cc3b98ffd039214644aa89670ec2068c0ba40b5813e07243a285190b9a025426080b51a32042c4cb8da70cad042e04b840302ca0d2426887f8816b027c28c800f016a07243b08165012a06f43a2810b069241ec21a406f898205c4037816d0805042e26889b6816b0724335816512b1027e08580b5013e003c01987731ffa07240b285cd12ce09440d186568217056c05ac10b02ca14642fc80b5130a025436f810e816b003c08580330efe1b1c05a816512cd042e0e4872d0e42072c36f81650826130c69a810b007a27cc0cb89da839705944aa82cf13e6110c01e41c98eea00cc007409f801e0594019809f12ed06de2c2856282bb06dc2aa86df0b9a2bec3298227007a155436f872f0c9e057421585b90b8620ec0b48232838b32f450440bb8e7e0e5432186090fae0b746a280f90d921bfc05d83c08377054c16e899b0b562c5a0dcc64d01f106b6557820d068d06a616d8182824f259c48d89d513ce049c51441a7834e06a40d6821f1e460e8479341ad9ee20e843e641a9834e0e9c1cd87cd043e3caa0d3c1a9034e087c6d283991b4506a66c2821f1b41069e6c383991b1506860a48fb0833709cc1d9801080a312dc3b68acb0f760f5c1cc84868007000c028419180062c420c7c003087103b600180ec8313000c11b4187800607120c1c003067105c6001823a82df000c19d4169800625aa0adc0030605054e001838482a3000c341414d800622c20a2c00311690506001894a827f000c3c1412b80060b8a086c0030219049600184e281f3000c31240f580061722078c579058e0ab2071d021070502fe007803f807e277c01f80bf01c600ec00185ef085e13043058bff17ca432c1938467023a0cd402d8d6d0b9223640cf81b9147d038e51189cd007e02fc167916520ba0db205fc03f0022277c04a89cd144628241748475239e1e4c3ba84c50dc6131c22e803c815703cc09040a38006115a01fc011001227340058a2312461dd439086e30016288c01f801721d616544af403f80060b6c326860b06721d541c284c3141200f45d189fc807b00fc00389dd007e028c01e40a5800a11bc22440a3922200fc0558a1b0146005c052895d084e106a052c0a3002e00fc2ac80270022281c002856c8147000c01f86490c16153450a80a312ba10e480b8b2b095627ec1f38a06814700fc48880ab14360b9416b404388fa004201fc03f1432286c04a87d703f2010a01fc0a31432003c50c803f02ca189c2878a12807f038c01f80bf143200cc3b98ffd014a284c4ee8361104a1e944fd84e90b0224ca071c0bf0afe28642ed80330eea1d6c3a2803f060202940da9215143206d401987731ffa068a01fc0a512f602fc50c80330ee63ff431388251d421e942c589a909d224cc21f803e817f02fc4ae8a1902ca028e31380a2817f009c05f40d181660d7c2ad40c780d614ea05fc013143200cc3ba86e30e8a029450989dd002e281c32e83b70cf627ea052ca19014a43ac00180090a320b6c49080bf09860ce205fc0330eea1d142138980814b286400580a39672284a03ac3db0021013e1a88010808b13140a8404392ba0594509403f8c1e09bc4d3403d8aa6284a01cc1c1156d00c6342868102b6066c0348296805b03cc0c28120801b0e8c0084003800618642cd40038062003401680030b5a16cc157831d173100c600185b10a862d8a006c02d000614bc2ea85af0ba600e413c8281039e328c28a854f002200c418e803d227e0e44070800d1a92002423d84890baa174c6a489230eea0204390872d007d003661f8c8717e231dc6478c69081a003201fc61f0baa18842eb8a09018e1754509403d805a0c7400885d5039e000c2eb863d0682150c00f803506ee) (ReplayFast.packedGroup 6 0x4c01582ff0be2191400580cf0422428401e87d50de6131421683b50a1500be0178003002600ac004800f00b2161c048806c80b3004c001802b0162003c05a80030056002401784ff125e0244002402f8006004c01580a9012a000c009802b001e02d400484ff016200ba009c7d700fe191430483e30026002400780b506d60252028c051010a3d5c001405180a20164154800280b301443eb86090c8a0f8c2ac801100b2041416e8153007a276c216800f13c2276417c80a480b3154c4ef40518aa6000c83689df0c8a154c2ac800320da01441d8801112122554782874d04ee1adc13480d480a3003c4f0401b8046154c4894015869e0042001c0150bce02e400a85590bce003c32286090afa024c2348003002a15642f386450afa044400d902102c5006e00a80590c8a000c1ea8cd6800700542ac85e7001e000c00880590aa61824322857d012602ec03e876f19ae025c0a4806308d203943048011039e2acc08f813f0856117c0288481034e006a04bc059002a179c217864f0e29024e0c888d880fb016403e801480b3001c00a401b91f2240438688fc802b003c322801504ea2cf200ac01b001e02d402c80d9002a0afa00dc095001e191454380930036070c0098555002219140e985ef1566003c05a807f069a01640578f330a563c02049c00f016a006c0e1801303a606fc1b981eb0aaa004432285ef1566016405784251e6d006e00780b5001245c42c28093016243ac00d8023010224b404240938012161400780b509fe00be25a892e803719143048b2b0009003e322859b0a9e19146b1873f0036151c2a691710012003c0518de7002209a416f80bd0d9219e405480b1205a0d3c049401b8022003c00d802f013a339c254803d0a9a151c00b80a100120dd42128c8c801f191430483e31bce09dc12f80970bda41543228609001e0c6c1958d630cee28fc0a0845f0489038e058892e812f19142cd80971bce415412f80fb07c903860ab8d2e81b710940084093a036024a068c54f016900260048a20819f00240dd40598012016205fc00909b502d60048a26816300246a440af8012198a056c0091a9502a6004899a814f00240a140a38012488a050c0091101027e0048830812b0024501409380122a5a042c00913c9020600489d280ff0024507406d8012268a025c009145d00ce00489648047002448c401585b6003e2618170801700240158b16801301fc0198015001209f432680a302be056404280ad00450026007803d001600244ef82e52225002e004800b1445003e004800b001e288a01dc1bf05ba054c25e803a801f002400789de80770f3c04086c90359003e004800f013e0b9450e8af91b3e4ba44e6403380fe002c0048a2300fe003c0048a1d00662be404f403380fe00cc00489cc8067002c2fc8b39002a00cc26181a90016002401d8093144500ce00580330eea01b4490804b012600ea025c0090b9a2744025409380661dfc363809f001202d2048c6df0ab501b62608015035217e40058b3901221b7c03640918bf2002c59c80330efa1acc8c485cd012200f404987950fd208cc04a822708fe03bc01d4095802a0024098815c812717e40058b3900d902462fc800b167200cc3bf86c70ee63ff43ba809f0b9a18b40548657044e024c01d400b801e00542fc800b012a05ac05385f10c16070c17f90a10ab61f5436f8169041218b40a080f080db003c403405d81e6053a01fc4c700d9003e00785470012153c01f400f802a003c202850d1ada024401b85470066003c00a8aff007a02443b98ffd0012017413e8a2313be131c3d2405d801e0174146801505162d5c07580910162171c2fa85470b360054305861b0c3a090c076817a8123003c00a8aff00ba0a341458b5701d628fc2e385f5028a18a455a821301b605542cd861b0c3a0a3414580150e2602ba007c05d0b8e00cc3bf86c70eea17d42a38015013e17340078091124228fc0a292a70cae02fc1194091802a017416e8b570f120a2c2e385f50a8e028430d80d1019e0a840488599053a0622067c0a10b32033a068d18f03a1033e00a82dd16ae1e2402e828d0516090c05684150dee0cf42a780e3002102862a3805d002a0b745ab80330ef61b042fa809f02a202840eb82a10b3609a40fe8073097a153c80e801111220e0a050c2dd02a214342a284bd15ad003e02e828b0a8e12ac2e38005001e00cc3b98ffd002a1ad4054405d802a1434305878f025617d407a842b002a143401e80950066151c00480a11445008e02e8362802b008c2878014817f002401d80b58b76257a01dc00913bd005601d80bf00661dcc7fe8775002a008c87580b501a2002432e89de816b173407b80a90cad00ee00a8023001202d406786df0166312426183330806045401d834900661dd4390924b153a197458f40cf816a008c0af803b00661dcc7fe80a900661dd42e680f70cad02a6004860f015102d60118015016a43ac019877505ba1734070803d097a033c02b80050cae03dc059832323da0f0c40940f780121bc2070c0330eea06fc25687450012173432b80e108e2009c54e8b1b163e197457940e181a227cc08940d18012288a05ac2dd001200ec326827d030e00f41928a2305be444a049c009261606748e389b4802b024c00280150ec206d200ac7610029024e00480b5007e)))) (q (q (ReplayFast.packedGroup 6 0xae4012819d00c500be0038764804700240038627001e459c012847300c6016c74f401d8012001c313800f003a008c8b380248047001c0028085022a00cc01189db121e067403d807e8047007416f8005010a04540178051013a011401e84c509e6008c227401d80ea0074042c033008500760038075022a001400e84c7005e13cc4ed8741033a23a200ec075010a027402882911fb6001c761813125263bf40ce801d05ba05b44aa86f91c663cb416682251ef63294109401d9dfa4a4400e81011bb6472c74f409d826201440b3801d1bb63bf409c8e9e810b001c03a808182620af40074075804a002400782b900923f6c03a890f0ab201b203ac009000e003c15c80491fb63bb426281491b86111c0408f1f00ea07dc036810913b5020600486050c0606c408681af01ea0294295816f2032073a03fc14709f5018e73b80631df901d66e180091e3e07dc0f98f891e9a15445e34063826e04ec724405b826639a202cc58709ad015e00482710aa62732024c00705ca3d82009c049002501361c9800122b5012e04b8aca800f001c004403b8a9a0022019c559001100ae0868eb680471ce42d0844a802b00540118dc1011a3f62011c07d012a371200acfd51b7e02447e8400f9a1a0022005c585001500260008008801700543d84009801e43ac0118005006600ac01d800904e20344005402b801e43ac015400b80fe002c83f8074801f0214001800f0066012c876800b000a195c37985bb004500ae01b80b0804f01b43b34001804e00040e7905d009a00ac161804d00b243ac000805701623b2c000804d21d602c40048533002e13bc8c240598056013416280010006029c18280a11e29015e82e804d00560b0c78b8027009a02c4000c057009a000202bc555071a013400180b500ae02c40e7805b009a015c00484ff000600ac26081a900b1016e026802b057e0c140538f1480b3005c0408033009602fc0ea404d805617a482e80b8805700ac2a9802b00021554015c4c1005617dc2ac8649120641745ff8fb10a9a10bc0128043090a1e2c0b68d6908d100ae0158bff02460474026805917ce0d5c1a4809f0e4e000c00b8009016230bc04e802280b300ac82e8bff009a0b1c01280b1039e3ec4051802280572f9c5ff842f0056302402c83ad00b50166026905d015100ae16d809f17fe04740158059007e06e2015c2db0bee013421780c901ba0bdc0ca8e6f14fa11a436f83590056049446c405997fe047402c8951015a199403140ad809a4174066893901531b7c32680b1039e0582052c45f0335004e00986ca814701ec6c140a1804e02c204ec00f0066021402583550e9900461bf801081330e5c0084097873a004204ac39b0021024e1cf801081230e84008407780ee004203cc079002102361d3801080f701ec008408388ee004203ec399002101be1d4801080db11bc00840638906137a02cc483211500f6251803c80a312f401e4045886e00f201fc60d007900ee0018b38805f12bc3a9402b897e067a009c5190bb1003e87580850a1e45c4025800f005600f400984b500a1004e007804b0a1e45c48758085005600f402282e50012002c04f8785211e450400983b7004e02b401d874e80570b9400584ad0c761684015400f805e005c05f80b5001e002c28791710caa1a542878009004e01fc2a78e6d002100be017803d21d6021428791710096002c172840e805f00fc00b802f00a30ffc04a402f896a00fc00b804521d6021428791710096002c01740458096002c2d085e30bc2020405a854f16ae1d2c0268011076a0254336807e807f43ac042850f22e20024025800b05ca003c32b87850d4a42443cb9141076a00fa007c21d001e001201fc6370b46131407082d2805f0b94848402b820e178405a400b805600bc00580168057160c2c0857f006602541b0800880170214001804b006e00242c385850066025416e83ff007a004c00584c30166183c2169151005500de001850e805f43ac16d80330b0e160c2c48009002e020c04a402b89221ccc35786c30f3a22aa009c4c5007d003e01380328003000c000400b804e01fa001c051061e00bc00182ff001646dc13b400b805e000c0058553039e15640088051001e191400987070be602340ce802a802700bc00585530026265c2ac800f0c8a00dc5068c29009100de005802f0aa6000c0e785590022179c02886450be6157c15c83c9033a0232017c00b0aa60b7439f8d45006e000a009c0030026002c2ac855300a2003c3228609005e0f8c3eb8a0911c6004401289f90132282a017c00b0aa600bc489800b0c8a004c2a9802f1412238c26080510ab20044187895f004a0db48e386f50d3a48a450b402f805e173c0288013001615640088645008a256c26088e3004a067423e869100f625640618d7c808b01440058559002219140e0846301a500be2e780510026002c2ac8011001e191448788f5122a238c012819d08fa1a44486802f007a12b43f080450e6d00be304800b24ea10c403785ab05820d2400b83b516a61d741f5401380161564008846f0c8a154c304801307c60b7442d803d085a110400281b3174e27f2015c8e30791004e0058559002201442a98441000a06cc2e886450036257c8ea80d28017003c05a8003002600ac00484ff005e110400280e3005e110400280510006) (q (ReplayFast.packedGroup 6 0x1cc3138087009200d2007c52f0066162c007400d806614bc2c5800d001f010c00b400d8066006404f800f0b362cec313808700920032007c0370b16005c0078019005a189c259852f07ee07ac043804b00cd003e00780330a5e162c016801900221f0c3138037002a29c400e8001008d0076038804f0002298a00ac037039e14bc3e183f718c6021c00a8071000202d2008c0370039003e0078019005d003e00c802d0b1e164401580330142003c02d9021003e00447688e831c1a039c0bb401f9c9e3b3473f8e0b0206039c0c08192802314bc29a80970082004476780291d01003e01b852f05e6362c0308d8703d6003c03e801f1b0a000409f401980aa009400c8053006600dc041805d039e01a409e405d80ba00040e240538066006407f80550a5e014c01b83c9039e01943838f2a80cb14bc29a80651e11014e00c8037039e03fc034862700a60b940598d8b00f60202029c52f0e0e01a404f8035015e166a00cc0ff0a5e00cc00c804398520c9c2b2401981fe01a400c80330a5e014c03d80431ba214d40328d9a80a70064019805301060176000890e80a714bc07f803300ca014c29a805c80cb0c9c419405d80d200cc6cd80930975014e2c8858f0b1600b407f8069003200cc10e852f0c4e3744032807700a63d6402e80bd1fb20b94040405380a6315c7ec8f9505de048202ec069043a027c5678f77013600dc0cd859b00ba1b24795817d025e3a72034c03300aa027c24b859a80330154313801880cf370429a8d9080c3360429a8d86805b00cc016858b002e017e01b807f052217842978627010202fc02f804507ee07ac043804906221b747a786a3025a025c7a6405f806e0a44297821d03f617940e081cf012a02440008f091e4e37640f5402d806600b42c78591052200ac09882e900be49dc25381dd04d61bd435f86db03fa4b9414b8079050e023a02fc001006e244c4878587009e00143d8402d8b1600b42f0801b03ba0ba4148852f0c4e005c01b895f07ee07ac0438f4f050a0a642748a38805b0ba42c785910bc2173c27f806100de00b4033805f13561bca016c4ff05d21784034802d1a7901a6034806b0ead01be03085cf09fe0a142f0876b0db24b92030c4ff01420ba42c785910bc210ac2d4806103ba4b9414c86dd098a1a8c61a812c80c316a417485e100c20a6c36e802d0d4601a4063406188560284033918b00c1017e18a805f0625018641b90c100bf0604055402d8cce1b6c3cf86f50c6a0c54016831280bb018486d400f992a003a02dc149001d0156053800e80a70a8c007405180a20022026cc49249e030419b805e803b0b2c029801d03a100d6026803500de025c6e0404d9b863f5c0488fda809701240e38074806b37140498fd8803b00d400f80cd003a03f4001809f006e00ec1c98089009a4274000833f009501360518055014e0222025c131001a02c405a806d1fce3f8c7c88ef700d6102402e400d801a3f647ed80991fa900360068fd700fa3f4a006c00d012e3f4200ec037003900ae04f805b01510076066803500760e4c0008dd90335004e009804b0ed9004e0fa8acb0122035a008c00f0066023400881a10056066c0008c29000600dc26c804d2526037c0c6801d0186004c062402b8066003c04680bb00220684223800110ca149c015408d814a04c404640a5800200cc0078011034202940538447006e053402f408d8006000401b8033001e00440d08025014e021c0468fe71fa601b4058408d810e02d47ed808d1b8502d6058804f016903166e582151ea5030e03d8a2b1bb5001e0038126817f001c06240bd800e2b6205dc00708a102e6003836c816f001c57040099052002205ac007035502ce00383b08163001c3f640af800e2cda056c007031502a666b8008814f0ae400440a58c060022051c5eb001102862f48008813f1924004409d800e276a043c0070609021600389e08103001c484407f800e277a03ac00713cd018e00389c280b7001c15e40558abe0022022c00712a901067838bc71e21008646b89cc802300242ac80010012003c73480411cca02446ab802103ca38fc724818120420cc415c8b3b1cae01ac0228e530492011c72881f1034a004407440478a561de2022c009165e032c02a81e703da15246ec4041801200840208d570076011400080df11ce394402381f31ca606342a98dd8808f0024010803b001e00043028a0d003b007448d404180120cd459780cd10b21524000833e804300247348e63011a01f46ab8e65016e408472980211cae154c2a68c2900020ff438e81f11ca2014c4cc80091cd2398c0468d57010e033403e8e65016e394c0108e5720420cc41c9852f0a92069472881cf09920b740bd40218012398c734808d1aae4084198804700fa399405b8e5300d2081c72480211c7e39ac0c080e704ae1534003833118520e4c46c804103c60cac10e8198808b39a404680911cc62164732403d80a2063a011c60b07c50076004800f003a0ae40128085000e008c01e89db05ca3f6a01ec009003a1564004800f05720094239803d033a3bf201ec007004a242403d8ddb0c7e1b1424b81db1c663cb47cb822512a9007602480050046007472e8e95005e3f6c081803300da272408c868d0cc205cc08b84f71872419a017c0070101008e0048007003a003c01189db005e) (ReplayFast.packedGroup 4 0x14640078013006600ec04f800b228e1e5c3cc87450e421bac5cf8a0b009e134400b80011416009c01e400b813e00044e4804f139e002c51289c70046005a008c0010a32003c01d8005002a004c09a91470022258200ac95300ae273a009c033002600dc03f401380760214009800300e9004e00084ff010202740278015008a161c05b85250e9a1adc3a186870a32073c2f0800d0a6e2e4429c837d00c6075c02a802500f6020c0ff82691e4e07940094015800600dc03a801f007602140068033002a017c03140158002020400a809c803f000403f8017010200cc04e804f09a21d0c3438501007602140568b9100c6005602a801f004a125c00a402b8ece00a601f8050803f01540008025013e01fc040809d0066013c03d808305ba022c2428dcd01f21de41b883f90c45005603d80831bc100463cd8b9e801f00ec0068a1d001a2454007800d002200542c2857f013e005c00ec02313fd006604f859a802b173c01581310bc6003400a82e9103a00243c290fb211e1cdc36b824d01e610640c2814b006244442c9918503e240fc14b82872291002631384ab010e00240ec84cf00661a7a00ac00d01090046006800f122a021400682e912c2161c25381c104561bcc1008745164e005c4a7851e801f003401d89ce801b00cc00c800d001e))) (q (ReplayFast.packedGroup 3 0x357a004d1470c661e642d38968800f000428c8003007600cc0048a111452013c003800b00aa0094041800f0e4a1a54558804d1409003e000800300562842005c0090006275401d8a2900261f141348018800f0004019800300122844027803b0026259c003801500aa01ec0124009800200cc01d801300120154012807b001e002c4ad8a0b00223c12005c03b001e004c019800900aa009403d804f002a002c4b040158fa6004635e8038801f000401980090076002c002800100aa0094505804f0106027c51284d7002e161400e400b8bc200340048055004a004c0ce8d5e8013000c008800b00960022005c0010022) (q (ReplayFast.packedGroup 2 0xc019800700da243a001c0010066001c487801b009e00140018001000e243c02c88f480070004003890f006601b40028003123600dc489804f0052099c263928101b62432003c009000e00dc01d8a1c801300dc009852f000e000c51185e1001a002c02a89cd00420ba4004400b800e000c51180130172) (ReplayFast.packedGroup 0 0x2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34887 : (runProg 6 (evenMask 217) (s34887,get4 s34887 0) p34887).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z463 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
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
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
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
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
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
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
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
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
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
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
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
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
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
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4325 := (m.poolC true [26, 37] [2] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4521 := (m.poolC true [37, 44] [2] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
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
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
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
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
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
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 36] [57] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 39] [57] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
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
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h26 h28 h29 h30 h48 h64 h75 h78 h80 h84 h90 h93 h104 h107 h108 h116 h118 h119 h120
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u43 := (R u107 Z2189 107)
  have u112 := (R u48 Z2454 48)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u57 (R u29 Z3131 29) 57) 62)
  have good : Claims4 f s34887 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4262 u26 26) u90 90),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1023,(R (R Z5369 u26 26) u90 90),Z1023,Z1023⟩,⟨(R Z1975 u118 118),(R Z6200 u75 75),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),(R Z6927 u104 104),(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨Z164,Z4548,Z164,Z164⟩,⟨(R u120 Z1228 120),Z5588,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2262,Z6376,Z2262,Z2262⟩,⟨Z3382,(R (R Z7210 u75 75) u104 104),Z3382,Z3382⟩⟩,⟨⟨Z387,(R Z5069 u84 84),Z387,Z387⟩,⟨Z1598,Z5730,Z1598,Z1598⟩,⟨(R u57 Z2512 57),Z6572,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3645,Z7489,Z3645,Z3645⟩⟩,⟨⟨(R u7 Z710 7),Z5243,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1787 u43 43),(R Z6016 u108 108),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u62 Z2780 62),Z6793,(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3866,(R Z7688 u28 28),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R Z4295 u26 26) u90 90),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1079,(R (R Z5406 u26 26) u90 90),Z1079,Z1079⟩,⟨(R (R Z2024 u104 104) u119 119),Z6248,(R (R Z2024 u104 104) u119 119),(R (R Z2024 u104 104) u119 119)⟩,⟨(R u126 Z3206 126),(R Z6995 u28 28),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R Z268 u14 14),Z4716,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1369,Z5613,Z1369,Z1369⟩,⟨Z2342,Z6418,Z2342,Z2342⟩,⟨Z3443,(R (R (R Z7289 u75 75) u108 108) u119 119),Z3443,Z3443⟩⟩,⟨⟨(R u78 Z479 78),(R Z5094 u84 84),(R u78 Z479 78),(R u78 Z479 78)⟩,⟨Z1650,Z5782,Z1650,Z1650⟩,⟨(R Z2584 u52 52),(R Z6626 u119 119),(R Z2584 u52 52),(R Z2584 u52 52)⟩,⟨Z3708,(R Z7535 u108 108),Z3708,Z3708⟩⟩,⟨⟨(R Z779 u14 14),Z5273,(R Z779 u14 14),(R Z779 u14 14)⟩,⟨Z1827,Z6056,Z1827,Z1827⟩,⟨(R u57 Z2940 57),Z6821,(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨(R Z3903 u84 84),(R Z7735 u28 28),(R Z3903 u84 84),(R Z3903 u84 84)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4330,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1127 u118 118),Z5443,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z2136,(R Z6296 u80 80),Z2136,Z2136⟩,⟨(R Z3263 u119 119),(R (R Z7049 u75 75) u108 108),(R Z3263 u119 119),(R Z3263 u119 119)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4791 u26 26) u90 90),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1443 u90 90),Z5655,(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨(R u126 (R u78 Z2393 78) 126),Z6464,(R u126 (R u78 Z2393 78) 126),(R u126 (R u78 Z2393 78) 126)⟩,⟨Z3512,(R Z7378 u104 104),Z3512,Z3512⟩⟩,⟨⟨Z559,(R Z5152 u84 84),Z559,Z559⟩,⟨(R u65 Z1701 65),Z5942,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u116 Z2647 116),(R (R Z6688 u104 104) u119 119),(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨Z3764,(R Z7588 u28 28),Z3764,Z3764⟩⟩,⟨⟨Z877,Z5312,Z877,Z877⟩,⟨Z1897,(R Z6102 u75 75),Z1897,Z1897⟩,⟨(R u121 Z2960 121),Z6849,(R u121 Z2960 121),(R u121 Z2960 121)⟩,⟨(R Z4121 u84 84),(R (R Z7755 u28 28) u108 108),(R Z4121 u84 84),(R Z4121 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4472,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u71 Z1167 71),Z5468,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u107 Z2232 107),(R (R Z6334 u80 80) u108 108),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3331,Z7146,Z3331,Z3331⟩⟩,⟨⟨(R u71 Z333 71),Z4853,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u29 Z1554 29),Z5694,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u48 Z2455 48),Z6524,(R u48 Z2455 48),(R u48 Z2455 48)⟩,⟨Z3589,(R (R Z7444 u28 28) u80 80),Z3589,Z3589⟩⟩,⟨⟨(R u78 Z632 78),(R (R Z5203 u26 26) u90 90),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1750,Z5982,Z1750,Z1750⟩,⟨Z2723,(R Z6751 u75 75),Z2723,Z2723⟩,⟨Z3823,(R Z7633 u28 28),Z3823,Z3823⟩⟩,⟨⟨Z940,(R (R Z5347 u26 26) u90 90),Z940,Z940⟩,⟨Z1926,(R Z6152 u104 104),Z1926,Z1926⟩,⟨(R u57 Z3029 57),(R (R Z6880 u108 108) u119 119),(R u57 Z3029 57),(R u57 Z3029 57)⟩,⟨(R (R Z4192 u26 26) u90 90),(R Z7798 u104 104),(R (R Z4192 u26 26) u90 90),(R (R Z4192 u26 26) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4270 u26 26) u90 90),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1046,(R (R Z5376 u26 26) u90 90),Z1046,Z1046⟩,⟨(R u7 Z1984 7),(R Z6212 u75 75),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 (R u121 Z3151 121) 126),(R Z6939 u80 80),(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨(R Z191 u84 84),Z4570,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R u57 (R u29 Z1253 29) 57),Z5596,(R u57 (R u29 Z1253 29) 57),(R u57 (R u29 Z1253 29) 57)⟩,⟨Z2306,(R Z6384 u104 104),Z2306,Z2306⟩,⟨Z3388,(R (R Z7234 u75 75) u108 108),Z3388,Z3388⟩⟩,⟨⟨(R u65 Z418 65),(R (R (R Z5075 u26 26) u84 84) u90 90),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1603 u93 93),Z5742,(R Z1603 u93 93),(R Z1603 u93 93)⟩,⟨(R u121 Z2541 121),(R Z6584 u104 104),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3656,(R Z7497 u108 108),Z3656,Z3656⟩⟩,⟨⟨(R u7 Z719 7),Z5248,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u107 Z1793 107),(R Z6028 u119 119),(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨(R u62 Z2792 62),(R Z6801 u104 104),(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3875,(R Z7700 u104 104),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4299 u26 26) u90 90),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1095,(R (R Z5411 u26 26) u90 90),Z1095,Z1095⟩,⟨(R Z2053 u56 56),Z6260,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨Z3228,Z7016,Z3228,Z3228⟩⟩,⟨⟨(R u78 Z288 78),(R (R Z4768 u26 26) u90 90),(R u78 Z288 78),(R u78 Z288 78)⟩,⟨(R Z1388 u75 75),Z5627,(R Z1388 u75 75),(R Z1388 u75 75)⟩,⟨Z2347,(R Z6430 u104 104),Z2347,Z2347⟩,⟨Z3470,(R Z7338 u104 104),Z3470,Z3470⟩⟩,⟨⟨(R Z515 u43 43),(R Z5117 u84 84),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1659,Z5828,Z1659,Z1659⟩,⟨(R u116 Z2590 116),(R Z6636 u104 104),(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨Z3715,(R Z7547 u104 104),Z3715,Z3715⟩⟩,⟨⟨(R u1 Z823 1),Z5287,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1836,Z6074,Z1836,Z1836⟩,⟨(R u57 Z2947 57),Z6831,(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨Z3983,(R (R Z7740 u28 28) u119 119),Z3983,Z3983⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4364,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u7 Z1135 7),Z5449,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2157,(R Z6304 u80 80),Z2157,Z2157⟩,⟨(R u126 (R u120 Z3301 120) 126),(R (R Z7077 u80 80) u104 104),(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4797 u26 26) u90 90),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u29 Z1458 29),Z5662,(R u29 Z1458 29),(R u29 Z1458 29)⟩,⟨(R u48 Z2409 48),(R Z6476 u104 104),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3521,(R Z7400 u80 80),Z3521,Z3521⟩⟩,⟨⟨Z586,(R Z5168 u84 84),Z586,Z586⟩,⟨Z1712,Z5958,Z1712,Z1712⟩,⟨(R u116 Z2694 116),(R (R Z6700 u108 108) u119 119),(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3780,(R (R Z7596 u28 28) u119 119),Z3780,Z3780⟩⟩,⟨⟨Z897,(R (R Z5317 u26 26) u90 90),Z897,Z897⟩,⟨Z1903,Z6114,Z1903,Z1903⟩,⟨(R u121 Z2964 121),Z6856,(R u121 Z2964 121),(R u121 Z2964 121)⟩,⟨(R (R (R Z4127 u26 26) u84 84) u90 90),(R (R (R Z7762 u28 28) u104 104) u119 119),(R (R (R Z4127 u26 26) u84 84) u90 90),(R (R (R Z4127 u26 26) u84 84) u90 90)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4476,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1182,Z5483,Z1182,Z1182⟩,⟨(R (R u107 (R Z2239 u75 75) 107) u108 108),Z6350,(R (R u107 (R Z2239 u75 75) 107) u108 108),(R (R u107 (R Z2239 u75 75) 107) u108 108)⟩,⟨Z3341,(R (R Z7163 u104 104) u108 108),Z3341,Z3341⟩⟩,⟨⟨(R u7 Z337 7),Z4866,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1560,Z5700,Z1560,Z1560⟩,⟨(R u48 Z2461 48),(R Z6538 u28 28),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3595,(R (R Z7450 u28 28) u80 80),Z3595,Z3595⟩⟩,⟨⟨(R u78 Z686 78),Z5209,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1755,(R Z5992 u28 28),Z1755,Z1755⟩,⟨Z2735,(R (R Z6760 u75 75) u108 108),Z2735,Z2735⟩,⟨Z3833,(R Z7649 u28 28),Z3833,Z3833⟩⟩,⟨⟨(R Z966 u84 84),(R (R Z5352 u26 26) u90 90),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1930,(R Z6166 u119 119),Z1930,Z1930⟩,⟨(R u121 (R u107 Z3047 107) 121),Z6895,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩,⟨Z4212,(R (R Z7823 u104 104) u108 108),Z4212,Z4212⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4275 u26 26) u90 90),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1062,(R (R Z5381 u26 26) u90 90),Z1062,Z1062⟩,⟨(R u7 Z1992 7),(R (R Z6220 u75 75) u108 108),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64),Z6973,(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4626,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1341,Z5602,Z1341,Z1341⟩,⟨(R Z2318 u61 61),(R Z6400 u119 119),(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3415,(R (R Z7254 u28 28) u75 75),Z3415,Z3415⟩⟩,⟨⟨(R u65 Z431 65),(R (R (R Z5080 u26 26) u84 84) u90 90),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1614,Z5749,Z1614,Z1614⟩,⟨(R u121 Z2548 121),(R Z6600 u119 119),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3670,(R Z7517 u104 104),Z3670,Z3670⟩⟩,⟨⟨(R u7 Z725 7),Z5257,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u107 Z1808 107),Z6040,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2843,Z6809,Z2843,Z2843⟩,⟨Z3879,(R Z7708 u108 108),Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4308 u26 26) u90 90),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1103,Z5431,Z1103,Z1103⟩,⟨(R u121 Z2115 121),Z6272,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z7026 u119 119),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z292,Z4774,Z292,Z292⟩,⟨(R Z1392 u75 75),Z5642,(R Z1392 u75 75),(R Z1392 u75 75)⟩,⟨(R u62 Z2356 62),Z6440,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3491,(R Z7353 u28 28),Z3491,Z3491⟩⟩,⟨⟨Z546,(R Z5128 u84 84),Z546,Z546⟩,⟨(R u1 Z1677 1),Z5837,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2626,(R Z6654 u104 104),Z2626,Z2626⟩,⟨Z3739,(R (R Z7563 u108 108) u119 119),Z3739,Z3739⟩⟩,⟨⟨(R u65 Z847 65),Z5299,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u116 Z1860 116),Z6080,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u121 Z2952 121),(R Z6839 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩,⟨Z3998,(R (R Z7744 u28 28) u108 108),Z3998,Z3998⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4424,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u7 Z1143 7),Z5454,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2171,(R Z6314 u80 80),Z2171,Z2171⟩,⟨Z3319,(R Z7090 u104 104),Z3319,Z3319⟩⟩,⟨⟨(R u71 Z325 71),Z4832,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R (R u29 Z1469 29) u30 30) u61 61),Z5668,(R (R (R u29 Z1469 29) u30 30) u61 61),(R (R (R u29 Z1469 29) u30 30) u61 61)⟩,⟨(R u107 Z2438 107),(R Z6490 u119 119),(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3545,(R (R Z7407 u80 80) u108 108),Z3545,Z3545⟩⟩,⟨⟨(R (R Z596 u75 75) u108 108),(R Z5192 u84 84),(R (R Z596 u75 75) u108 108),(R (R Z596 u75 75) u108 108)⟩,⟨Z1726,Z5966,Z1726,Z1726⟩,⟨(R u116 Z2700 116),(R Z6733 u80 80),(R u116 Z2700 116),(R u116 Z2700 116)⟩,⟨Z3786,Z7605,Z3786,Z3786⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R Z5323 u26 26) u90 90),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1914,Z6124,Z1914,Z1914⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z6865 u108 108),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,⟨(R Z4166 u84 84),Z7769,(R Z4166 u84 84),(R Z4166 u84 84)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4506,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1206 u56 56),Z5495,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u48 Z2254 48),Z6360,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3355,(R (R Z7188 u75 75) u80 80),Z3355,Z3355⟩⟩,⟨⟨(R u7 Z341 7),Z4900,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1572,Z5709,Z1572,Z1572⟩,⟨(R u48 Z2472 48),(R Z6548 u28 28),(R u48 Z2472 48),(R u48 Z2472 48)⟩,⟨Z3614,(R Z7458 u80 80),Z3614,Z3614⟩⟩,⟨⟨(R (R u78 Z699 78) u80 80),Z5220,(R (R u78 Z699 78) u80 80),(R (R u78 Z699 78) u80 80)⟩,⟨Z1759,Z6000,Z1759,Z1759⟩,⟨(R Z2743 u61 61),(R Z6779 u80 80),(R Z2743 u61 61),(R Z2743 u61 61)⟩,⟨Z3854,Z7660,Z3854,Z3854⟩⟩,⟨⟨Z971,(R (R Z5358 u26 26) u90 90),Z971,Z971⟩,⟨Z1949,(R Z6178 u75 75),Z1949,Z1949⟩,⟨(R u121 Z3057 121),(R Z6911 u75 75),(R u121 Z3057 121),(R u121 Z3057 121)⟩,⟨Z4224,(R Z7837 u108 108),Z4224,Z4224⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4284 u26 26) u90 90),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1074 u93 93),(R (R Z5395 u26 26) u90 90),(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨(R u7 Z1997 7),(R Z6236 u80 80),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 Z3200 126),(R Z6981 u119 119),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4647,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1363 u28 28),Z5607,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2332,(R Z6410 u28 28),Z2332,Z2332⟩,⟨Z3428,(R Z7262 u75 75),Z3428,Z3428⟩⟩,⟨⟨(R (R Z463 u14 14) u26 26),(R (R (R Z5086 u26 26) u84 84) u90 90),(R (R Z463 u14 14) u26 26),(R (R Z463 u14 14) u26 26)⟩,⟨Z1633,Z5767,Z1633,Z1633⟩,⟨Z2560,Z6608,Z2560,Z2560⟩,⟨Z3690,(R (R Z7527 u28 28) u108 108),Z3690,Z3690⟩⟩,⟨⟨(R (R Z754 u75 75) u80 80),Z5264,(R (R Z754 u75 75) u80 80),(R (R Z754 u75 75) u80 80)⟩,⟨Z1820,Z6048,Z1820,Z1820⟩,⟨(R u120 (R u116 Z2922 116) 120),(R Z6813 u104 104),(R u120 (R u116 Z2922 116) 120),(R u120 (R u116 Z2922 116) 120)⟩,⟨Z3883,(R Z7727 u108 108),Z3883,Z3883⟩⟩⟩,⟨⟨⟨Z35,Z4319,Z35,Z35⟩,⟨Z1116,Z5437,Z1116,Z1116⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z6280 u108 108),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R Z3258 u119 119),(R (R Z7038 u75 75) u80 80),(R Z3258 u119 119),(R Z3258 u119 119)⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z4786 u26 26) u90 90),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1430,Z5648,Z1430,Z1430⟩,⟨(R u126 Z2380 126),(R Z6454 u28 28),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3503,(R (R Z7361 u28 28) u119 119),Z3503,Z3503⟩⟩,⟨⟨Z551,(R Z5138 u84 84),Z551,Z551⟩,⟨(R u65 Z1694 65),Z5871,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2635 u52 52),(R Z6672 u119 119),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3759,(R Z7574 u108 108),Z3759,Z3759⟩⟩,⟨⟨(R u65 Z854 65),Z5305,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1885,Z6090,Z1885,Z1885⟩,⟨(R u121 Z2956 121),(R (R Z6844 u28 28) u108 108),(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨Z4018,(R (R Z7750 u28 28) u108 108),Z4018,Z4018⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4453,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u7 Z1149 7),Z5460,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2186 u108 108),(R Z6324 u80 80),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3323,(R Z7128 u28 28),Z3323,Z3323⟩⟩,⟨⟨(R u71 Z329 71),Z4845,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u126 Z1541 126),Z5683,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2443,Z6508,Z2443,Z2443⟩,⟨Z3574,(R (R Z7419 u80 80) u108 108),Z3574,Z3574⟩⟩,⟨⟨(R u29 Z615 29),(R (R Z5197 u26 26) u90 90),(R u29 Z615 29),(R u29 Z615 29)⟩,⟨Z1743,Z5974,Z1743,Z1743⟩,⟨(R u120 (R u116 Z2709 116) 120),(R Z6744 u108 108),(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩,⟨Z3801,(R Z7614 u108 108),Z3801,Z3801⟩⟩,⟨⟨Z919,(R (R Z5341 u26 26) u90 90),Z919,Z919⟩,⟨Z1922,Z6138,Z1922,Z1922⟩,⟨Z3018,Z6871,Z3018,Z3018⟩,⟨(R Z4184 u84 84),(R Z7778 u108 108),(R Z4184 u84 84),(R Z4184 u84 84)⟩⟩⟩,⟨⟨⟨Z160,Z4521,Z160,Z160⟩,⟨(R u120 Z1217 120),Z5502,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2258,Z6368,Z2258,Z2258⟩,⟨Z3373,(R (R (R Z7198 u75 75) u80 80) u108 108),Z3373,Z3373⟩⟩,⟨⟨(R u71 Z361 71),(R Z5063 u84 84),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1586,Z5716,Z1586,Z1586⟩,⟨(R (R u48 Z2479 48) u64 64),(R Z6558 u28 28),(R (R u48 Z2479 48) u64 64),(R (R u48 Z2479 48) u64 64)⟩,⟨Z3619,(R (R Z7469 u80 80) u104 104),Z3619,Z3619⟩⟩,⟨⟨(R u78 Z703 78),Z5237,(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1763,Z6008,Z1763,Z1763⟩,⟨(R (R Z2767 u118 118) u119 119),(R Z6786 u80 80),(R (R Z2767 u118 118) u119 119),(R (R Z2767 u118 118) u119 119)⟩,⟨Z3861,(R Z7674 u108 108),Z3861,Z3861⟩⟩,⟨⟨(R (R Z992 u28 28) u52 52),(R (R Z5363 u26 26) u90 90),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z1968,(R Z6188 u75 75),Z1968,Z1968⟩,⟨Z3071,(R Z6922 u28 28),Z3071,Z3071⟩,Z4240⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4263 u26 26) u90 90),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u29 Z1032 29),(R (R Z5371 u26 26) u90 90),(R u29 Z1032 29),(R u29 Z1032 29)⟩,⟨(R (R Z1976 u104 104) u118 118),(R Z6202 u75 75),(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,⟨(R u116 Z3106 116),Z6929,(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R Z188 u84 84),Z4551,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R Z1229 u84 84),Z5590,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2295,Z6378,Z2295,Z2295⟩,⟨Z3384,(R (R Z7211 u75 75) u108 108),Z3384,Z3384⟩⟩,⟨⟨(R u1 Z389 1),(R Z5071 u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1600 u93 93),Z5731,(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R u57 Z2518 57),Z6576,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3647,(R Z7491 u28 28),Z3647,Z3647⟩⟩,⟨⟨(R u7 Z713 7),Z5245,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1788,Z6018,Z1788,Z1788⟩,⟨(R u62 Z2781 62),(R Z6796 u28 28),(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3868,(R (R Z7693 u28 28) u108 108),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R (R Z4296 u26 26) u90 90),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1082,(R (R Z5407 u26 26) u90 90),Z1082,Z1082⟩,⟨(R u48 Z2035 48),Z6252,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u126 Z3209 126),(R (R Z6996 u28 28) u104 104),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R Z269 u14 14),Z4719,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1372,Z5615,Z1372,Z1372⟩,⟨Z2344,Z6420,Z2344,Z2344⟩,⟨Z3445,(R Z7295 u80 80),Z3445,Z3445⟩⟩,⟨⟨(R u78 Z484 78),(R Z5098 u84 84),(R u78 Z484 78),(R u78 Z484 78)⟩,⟨(R Z1655 u80 80),Z5784,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2585,(R Z6628 u119 119),Z2585,Z2585⟩,⟨Z3710,Z7539,Z3710,Z3710⟩⟩,⟨⟨Z811,Z5275,Z811,Z811⟩,⟨Z1829,(R Z6062 u28 28),Z1829,Z1829⟩,⟨(R u57 Z2941 57),Z6822,(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨Z3955,(R (R Z7736 u28 28) u104 104),Z3955,Z3955⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4347,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1128 u118 118),Z5444,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z2141,(R Z6298 u80 80),Z2141,Z2141⟩,⟨(R u126 Z3291 126),(R Z7050 u75 75),(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4793 u26 26) u90 90),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R Z1444 u84 84) u90 90),Z5657,(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨(R u126 (R u78 Z2394 78) 126),Z6468,(R u126 (R u78 Z2394 78) 126),(R u126 (R u78 Z2394 78) 126)⟩,⟨Z3515,(R (R Z7388 u104 104) u108 108),Z3515,Z3515⟩⟩,⟨⟨Z561,(R Z5153 u84 84),Z561,Z561⟩,⟨(R u65 Z1703 65),(R Z5950 u119 119),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u116 Z2649 116),(R Z6690 u108 108),(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨Z3775,(R (R Z7592 u28 28) u104 104),Z3775,Z3775⟩⟩,⟨⟨(R Z885 u26 26),(R (R Z5314 u26 26) u90 90),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1899,(R Z6104 u75 75),Z1899,Z1899⟩,⟨(R u121 Z2961 121),(R Z6851 u104 104),(R u121 Z2961 121),(R u121 Z2961 121)⟩,⟨(R Z4123 u84 84),(R Z7756 u28 28),(R Z4123 u84 84),(R Z4123 u84 84)⟩⟩⟩,⟨⟨⟨Z88,Z4473,Z88,Z88⟩,⟨(R u71 Z1169 71),Z5469,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R u107 Z2236 107) u108 108),(R (R Z6336 u80 80) u108 108),(R (R u107 Z2236 107) u108 108),(R (R u107 Z2236 107) u108 108)⟩,⟨Z3333,(R Z7147 u104 104),Z3333,Z3333⟩⟩,⟨⟨Z334,Z4858,Z334,Z334⟩,⟨(R u29 Z1555 29),Z5696,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u48 Z2456 48),(R Z6532 u119 119),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3591,(R (R Z7446 u28 28) u80 80),Z3591,Z3591⟩⟩,⟨⟨(R Z651 u93 93),(R (R Z5204 u26 26) u90 90),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1751,Z5984,Z1751,Z1751⟩,⟨Z2726,(R (R Z6754 u28 28) u75 75),Z2726,Z2726⟩,⟨Z3824,(R Z7639 u108 108),Z3824,Z3824⟩⟩,⟨⟨Z943,(R (R Z5348 u26 26) u90 90),Z943,Z943⟩,⟨Z1927,(R Z6154 u108 108),Z1927,Z1927⟩,⟨(R u57 Z3031 57),(R Z6882 u119 119),(R u57 Z3031 57),(R u57 Z3031 57)⟩,⟨Z4196,(R Z7799 u108 108),Z4196,Z4196⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4271 u26 26) u90 90),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1050,(R (R Z5377 u26 26) u90 90),Z1050,Z1050⟩,⟨(R u7 Z1986 7),(R (R Z6214 u75 75) u104 104),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 (R u121 Z3155 121) 126),Z6952,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R Z192 u84 84),Z4582,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R u121 Z1276 121),Z5597,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2310,(R Z6386 u108 108),Z2310,Z2310⟩,⟨Z3390,(R (R Z7244 u75 75) u108 108),Z3390,Z3390⟩⟩,⟨⟨(R u65 Z421 65),(R (R (R Z5076 u26 26) u84 84) u90 90),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1604,Z5745,Z1604,Z1604⟩,⟨(R u121 Z2542 121),(R Z6586 u108 108),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3663,(R Z7508 u108 108),Z3663,Z3663⟩⟩,⟨⟨(R u7 Z720 7),Z5250,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u107 Z1796 107),Z6030,(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨Z2836,(R Z6802 u108 108),Z2836,Z2836⟩,⟨Z3876,(R Z7701 u108 108),Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4300 u26 26) u90 90),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1098 u30 30),(R (R Z5413 u26 26) u90 90),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2083,Z6262,Z2083,Z2083⟩,⟨Z3229,(R Z7017 u104 104),Z3229,Z3229⟩⟩,⟨⟨Z289,Z4771,Z289,Z289⟩,⟨Z1389,Z5630,Z1389,Z1389⟩,⟨Z2348,(R Z6432 u104 104),Z2348,Z2348⟩,⟨Z3471,(R Z7339 u108 108),Z3471,Z3471⟩⟩,⟨⟨(R Z517 u43 43),(R Z5119 u84 84),(R Z517 u43 43),(R Z517 u43 43)⟩,⟨(R u1 Z1663 1),Z5830,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u116 Z2602 116),(R Z6638 u108 108),(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3733,(R Z7548 u108 108),Z3733,Z3733⟩⟩,⟨⟨(R u65 Z840 65),Z5288,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1844 u52 52),Z6076,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R (R u57 Z2948 57) u61 61),Z6832,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩,⟨(R (R Z3986 u26 26) u90 90),(R Z7741 u28 28),(R (R Z3986 u26 26) u90 90),(R (R Z3986 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4366,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u7 Z1137 7),Z5450,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2159,(R Z6308 u80 80),Z2159,Z2159⟩,⟨(R u126 Z3303 126),(R (R Z7078 u80 80) u108 108),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4798 u26 26) u90 90),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u29 Z1459 29),Z5664,(R u29 Z1459 29),(R u29 Z1459 29)⟩,⟨(R u48 Z2411 48),(R Z6478 u108 108),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3524,(R (R Z7401 u28 28) u80 80),Z3524,Z3524⟩⟩,⟨⟨(R (R Z593 u75 75) u80 80),(R Z5170 u84 84),(R (R Z593 u75 75) u80 80),(R (R Z593 u75 75) u80 80)⟩,⟨Z1713,Z5960,Z1713,Z1713⟩,⟨(R u116 Z2695 116),(R Z6708 u119 119),(R u116 Z2695 116),(R u116 Z2695 116)⟩,⟨Z3782,Z7597,Z3782,Z3782⟩⟩,⟨⟨Z909,(R (R Z5319 u26 26) u90 90),Z909,Z909⟩,⟨Z1905,Z6116,Z1905,Z1905⟩,⟨Z2965,(R Z6858 u104 104),Z2965,Z2965⟩,⟨(R Z4142 u84 84),(R (R Z7763 u28 28) u108 108),(R Z4142 u84 84),(R Z4142 u84 84)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4482,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1193,Z5486,Z1193,Z1193⟩,⟨(R (R u107 (R Z2240 u75 75) 107) u108 108),Z6352,(R (R u107 (R Z2240 u75 75) 107) u108 108),(R (R u107 (R Z2240 u75 75) 107) u108 108)⟩,⟨Z3351,(R (R Z7166 u104 104) u119 119),Z3351,Z3351⟩⟩,⟨⟨(R u7 Z338 7),Z4867,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u29 Z1564 29),Z5701,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u48 Z2463 48),(R Z6542 u28 28),(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3596,(R (R (R Z7452 u28 28) u80 80) u119 119),Z3596,Z3596⟩⟩,⟨⟨(R u78 Z687 78),Z5210,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨Z1756,Z5994,Z1756,Z1756⟩,⟨Z2738,(R Z6761 u75 75),Z2738,Z2738⟩,⟨Z3835,(R (R Z7651 u28 28) u119 119),Z3835,Z3835⟩⟩,⟨⟨(R Z967 u84 84),(R (R Z5353 u26 26) u90 90),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1931,(R Z6168 u119 119),Z1931,Z1931⟩,⟨(R u121 Z3048 121),(R Z6896 u104 104),(R u121 Z3048 121),(R u121 Z3048 121)⟩,⟨Z4215,(R (R Z7826 u104 104) u119 119),Z4215,Z4215⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4276 u26 26) u90 90),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z1070 u93 93),(R (R Z5391 u26 26) u90 90),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u7 Z1993 7),(R Z6224 u75 75),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 Z3195 126),Z6976,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4627,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1352,Z5603,Z1352,Z1352⟩,⟨(R Z2319 u61 61),Z6402,(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3422,(R (R (R Z7256 u28 28) u75 75) u119 119),Z3422,Z3422⟩⟩,⟨⟨(R Z436 u75 75),(R (R (R Z5082 u26 26) u84 84) u90 90),(R Z436 u75 75),(R Z436 u75 75)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5752,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2550 121),Z6602,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3672,(R Z7518 u108 108),Z3672,Z3672⟩⟩,⟨⟨(R u71 Z745 71),Z5258,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1814,(R Z6042 u80 80),Z1814,Z1814⟩,⟨(R Z2848 u56 56),Z6810,(R Z2848 u56 56),(R Z2848 u56 56)⟩,⟨Z3880,(R Z7713 u104 104),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4310 u26 26) u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1105,Z5432,Z1105,Z1105⟩,⟨(R u121 Z2117 121),(R Z6274 u104 104),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R Z3233 u61 61) u64 64),(R (R Z7027 u104 104) u108 108),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u78 Z293 78),Z4778,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R Z1393 u75 75),Z5643,(R Z1393 u75 75),(R Z1393 u75 75)⟩,⟨(R u62 (R u48 Z2360 48) 62),(R Z6446 u119 119),(R u62 (R u48 Z2360 48) 62),(R u62 (R u48 Z2360 48) 62)⟩,⟨Z3498,(R Z7356 u28 28),Z3498,Z3498⟩⟩,⟨⟨Z547,(R Z5132 u84 84),Z547,Z547⟩,⟨(R u1 Z1678 1),Z5856,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2631,(R Z6656 u104 104),Z2631,Z2631⟩,⟨Z3741,Z7570,Z3741,Z3741⟩⟩,⟨⟨(R u65 Z849 65),Z5301,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1866 u104 104) u108 108),(R Z6082 u104 104),(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨(R u121 Z2953 121),(R Z6840 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩,⟨Z4002,(R Z7745 u28 28),Z4002,Z4002⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4428,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u7 Z1145 7),Z5456,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2180,(R Z6316 u80 80),Z2180,Z2180⟩,⟨Z3320,(R Z7102 u104 104),Z3320,Z3320⟩⟩,⟨⟨(R u71 Z326 71),Z4838,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R (R u29 Z1470 29) u30 30) u61 61),Z5670,(R (R (R u29 Z1470 29) u30 30) u61 61),(R (R (R u29 Z1470 29) u30 30) u61 61)⟩,⟨(R u107 Z2439 107),(R Z6492 u119 119),(R u107 Z2439 107),(R u107 Z2439 107)⟩,⟨Z3546,(R Z7412 u80 80),Z3546,Z3546⟩⟩,⟨⟨(R (R (R Z597 u75 75) u80 80) u108 108),(R (R Z5193 u26 26) u90 90),(R (R (R Z597 u75 75) u80 80) u108 108),(R (R (R Z597 u75 75) u80 80) u108 108)⟩,⟨Z1729,Z5968,Z1729,Z1729⟩,⟨(R u120 (R u116 Z2703 116) 120),Z6735,(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩,⟨Z3787,(R Z7607 u104 104),Z3787,Z3787⟩⟩,⟨⟨(R Z915 u90 90),(R (R Z5325 u26 26) u90 90),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1919,(R Z6130 u28 28),Z1919,Z1919⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6866,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,⟨(R Z4170 u84 84),(R Z7771 u104 104),(R Z4170 u84 84),(R Z4170 u84 84)⟩⟩⟩,⟨⟨⟨Z141,Z4508,Z141,Z141⟩,⟨(R Z1207 u56 56),Z5498,(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R u48 Z2255 48),(R Z6362 u28 28),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3357,(R (R (R Z7192 u28 28) u75 75) u80 80),Z3357,Z3357⟩⟩,⟨⟨(R u7 Z342 7),Z4903,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1578,Z5711,Z1578,Z1578⟩,⟨(R (R u48 Z2475 48) u64 64),(R (R Z6550 u28 28) u104 104),(R (R u48 Z2475 48) u64 64),(R (R u48 Z2475 48) u64 64)⟩,⟨Z3615,(R Z7461 u80 80),Z3615,Z3615⟩⟩,⟨⟨(R (R u78 Z700 78) u80 80),Z5221,(R (R u78 Z700 78) u80 80),(R (R u78 Z700 78) u80 80)⟩,⟨Z1760,Z6002,Z1760,Z1760⟩,⟨(R Z2744 u61 61),(R Z6780 u80 80),(R Z2744 u61 61),(R Z2744 u61 61)⟩,⟨Z3858,(R Z7663 u108 108),Z3858,Z3858⟩⟩,⟨⟨Z973,(R (R Z5359 u26 26) u90 90),Z973,Z973⟩,⟨Z1950,(R Z6180 u75 75),Z1950,Z1950⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z6917 u80 80),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩,⟨Z4230,(R (R Z7843 u104 104) u108 108),Z4230,Z4230⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4291 u26 26) u90 90),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1075 u93 93),(R (R Z5396 u26 26) u90 90),(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨(R u71 Z2016 71),Z6240,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 Z3202 126),(R Z6988 u108 108),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4691,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1364 u28 28),Z5609,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2334,(R Z6412 u28 28),Z2334,Z2334⟩,⟨Z3430,(R (R Z7273 u75 75) u104 104),Z3430,Z3430⟩⟩,⟨⟨(R u78 Z467 78),(R (R (R Z5087 u26 26) u84 84) u90 90),(R u78 Z467 78),(R u78 Z467 78)⟩,⟨Z1634,Z5775,Z1634,Z1634⟩,⟨Z2566,(R Z6610 u104 104),Z2566,Z2566⟩,⟨Z3691,(R Z7528 u28 28),Z3691,Z3691⟩⟩,⟨⟨(R u48 Z768 48),Z5266,(R u48 Z768 48),(R u48 Z768 48)⟩,⟨Z1822,Z6050,Z1822,Z1822⟩,⟨(R u120 (R (R (R Z2928 u104 104) u118 118) u119 119) 120),(R Z6814 u108 108),(R u120 (R (R (R Z2928 u104 104) u118 118) u119 119) 120),(R u120 (R (R (R Z2928 u104 104) u118 118) u119 119) 120)⟩,⟨Z3884,(R (R Z7729 u108 108) u119 119),Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4322,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1119,Z5438,Z1119,Z1119⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6284,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R Z3259 u119 119),(R Z7040 u75 75),(R Z3259 u119 119),(R Z3259 u119 119)⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4787 u26 26) u90 90),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1439,Z5649,Z1439,Z1439⟩,⟨(R u126 Z2382 126),(R Z6456 u28 28),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3505,Z7364,Z3505,Z3505⟩⟩,⟨⟨Z553,(R Z5142 u84 84),Z553,Z553⟩,⟨(R u65 Z1695 65),Z5874,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2637 u52 52),(R (R Z6674 u104 104) u108 108),(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3760,(R Z7578 u28 28),Z3760,Z3760⟩⟩,⟨⟨(R u65 Z856 65),Z5306,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1893,Z6092,Z1893,Z1893⟩,⟨(R u121 Z2957 121),(R Z6845 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨Z4030,(R Z7751 u28 28),Z4030,Z4030⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4462,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u71 Z1158 71),Z5462,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2187,(R Z6328 u80 80),Z2187,Z2187⟩,⟨Z3324,(R (R Z7133 u28 28) u108 108),Z3324,Z3324⟩⟩,⟨⟨(R u71 Z330 71),Z4847,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u126 (R u78 Z1542 78) 126),Z5685,(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,⟨(R u107 Z2444 107),Z6512,(R u107 Z2444 107),(R u107 Z2444 107)⟩,⟨Z3575,(R Z7427 u80 80),Z3575,Z3575⟩⟩,⟨⟨(R u29 Z618 29),(R (R Z5198 u26 26) u90 90),(R u29 Z618 29),(R u29 Z618 29)⟩,⟨Z1744,Z5976,Z1744,Z1744⟩,⟨(R u116 (R Z2716 u84 84) 116),Z6745,(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩,⟨Z3803,(R (R Z7623 u104 104) u108 108),Z3803,Z3803⟩⟩,⟨⟨Z922,(R (R Z5342 u26 26) u90 90),Z922,Z922⟩,⟨Z1923,Z6144,Z1923,Z1923⟩,⟨(R u57 Z3019 57),(R (R Z6874 u104 104) u108 108),(R u57 Z3019 57),(R u57 Z3019 57)⟩,⟨(R Z4187 u84 84),(R (R Z7787 u104 104) u108 108),(R Z4187 u84 84),(R Z4187 u84 84)⟩⟩⟩,⟨⟨⟨Z161,Z4523,Z161,Z161⟩,⟨Z1222,Z5505,Z1222,Z1222⟩,⟨(R u48 Z2259 48),Z6370,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3375,(R (R Z7199 u75 75) u80 80),Z3375,Z3375⟩⟩,⟨⟨(R u71 Z363 71),(R Z5065 u84 84),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1588,Z5726,Z1588,Z1588⟩,⟨(R (R u48 Z2480 48) u64 64),(R Z6560 u28 28),(R (R u48 Z2480 48) u64 64),(R (R u48 Z2480 48) u64 64)⟩,⟨Z3620,(R (R Z7470 u80 80) u108 108),Z3620,Z3620⟩⟩,⟨⟨(R (R u78 Z704 78) u80 80),Z5239,(R (R u78 Z704 78) u80 80),(R (R u78 Z704 78) u80 80)⟩,⟨Z1764,(R Z6010 u104 104),Z1764,Z1764⟩,⟨(R (R Z2769 u118 118) u119 119),(R (R Z6788 u80 80) u104 104),(R (R Z2769 u118 118) u119 119),(R (R Z2769 u118 118) u119 119)⟩,⟨Z3862,(R (R Z7678 u104 104) u108 108),Z3862,Z3862⟩⟩,⟨⟨(R (R Z994 u28 28) u52 52),(R (R Z5365 u26 26) u90 90),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨(R (R Z1971 u104 104) u118 118),(R Z6192 u75 75),(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨(R (R Z3092 u52 52) u64 64),Z6923,(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩,Z4248⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4264 u26 26) u90 90),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u29 Z1038 29),(R (R Z5372 u26 26) u90 90),(R u29 Z1038 29),(R u29 Z1038 29)⟩,⟨Z1977,(R Z6204 u75 75),Z1977,Z1977⟩,⟨(R u116 Z3115 116),(R Z6931 u119 119),(R u116 Z3115 116),(R u116 Z3115 116)⟩⟩,⟨⟨Z189,Z4559,Z189,Z189⟩,⟨(R u57 (R u29 Z1248 29) 57),Z5592,(R u57 (R u29 Z1248 29) 57),(R u57 (R u29 Z1248 29) 57)⟩,⟨Z2297,Z6380,Z2297,Z2297⟩,⟨Z3385,(R (R Z7223 u75 75) u108 108),Z3385,Z3385⟩⟩,⟨⟨(R u1 Z398 1),(R Z5072 u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1601 u93 93),Z5739,(R Z1601 u93 93),(R Z1601 u93 93)⟩,⟨(R u121 Z2535 121),Z6580,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3649,Z7494,Z3649,Z3649⟩⟩,⟨⟨(R u7 Z714 7),Z5246,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1790 u43 43),Z6020,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R u62 Z2789 62),Z6798,(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3873,(R Z7694 u28 28),Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4297 u26 26) u90 90),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1088,(R (R Z5408 u26 26) u90 90),Z1088,Z1088⟩,⟨(R u48 Z2041 48),(R Z6254 u28 28),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u126 (R Z3210 u118 118) 126),(R (R Z6997 u28 28) u108 108),(R u126 (R Z3210 u118 118) 126),(R u126 (R Z3210 u118 118) 126)⟩⟩,⟨⟨Z270,Z4730,Z270,Z270⟩,⟨Z1374,Z5616,Z1374,Z1374⟩,⟨Z2345,Z6424,Z2345,Z2345⟩,⟨Z3446,(R Z7316 u108 108),Z3446,Z3446⟩⟩,⟨⟨(R Z490 u90 90),(R Z5101 u84 84),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨(R Z1656 u80 80),Z5785,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R Z2586 u52 52),Z6632,(R Z2586 u52 52),(R Z2586 u52 52)⟩,⟨Z3712,(R Z7541 u104 104),Z3712,Z3712⟩⟩,⟨⟨(R u1 Z814 1),Z5276,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1831,Z6068,Z1831,Z1831⟩,⟨(R u57 Z2945 57),(R Z6825 u108 108),(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨(R Z3978 u84 84),(R (R Z7737 u28 28) u108 108),(R Z3978 u84 84),(R Z3978 u84 84)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4350,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1129,Z5446,Z1129,Z1129⟩,⟨Z2145,(R Z6300 u80 80),Z2145,Z2145⟩,⟨(R u126 (R u120 Z3292 120) 126),(R (R Z7072 u28 28) u80 80),(R u126 (R u120 Z3292 120) 126),(R u126 (R u120 Z3292 120) 126)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4794 u26 26) u90 90),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1445 u84 84),Z5659,(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨Z2401,Z6472,Z2401,Z2401⟩,⟨Z3517,(R (R Z7394 u108 108) u119 119),Z3517,Z3517⟩⟩,⟨⟨Z564,(R Z5155 u84 84),Z564,Z564⟩,⟨(R u65 Z1704 65),Z5954,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2665 u119 119),(R Z6692 u108 108),(R Z2665 u119 119),(R Z2665 u119 119)⟩,⟨Z3776,(R (R Z7593 u28 28) u108 108),Z3776,Z3776⟩⟩,⟨⟨Z887,(R (R Z5315 u26 26) u90 90),Z887,Z887⟩,⟨Z1900,(R Z6110 u80 80),Z1900,Z1900⟩,⟨(R u121 Z2962 121),(R Z6852 u108 108),(R u121 Z2962 121),(R u121 Z2962 121)⟩,⟨(R Z4124 u84 84),(R (R (R Z7759 u28 28) u104 104) u108 108),(R Z4124 u84 84),(R Z4124 u84 84)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4474,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u71 Z1172 71),Z5471,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R u107 (R Z2237 u75 75) 107) u108 108),(R Z6340 u80 80),(R (R u107 (R Z2237 u75 75) 107) u108 108),(R (R u107 (R Z2237 u75 75) 107) u108 108)⟩,⟨Z3337,(R Z7153 u104 104),Z3337,Z3337⟩⟩,⟨⟨(R u7 Z335 7),Z4862,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u29 Z1557 29),Z5697,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u48 Z2458 48),(R Z6534 u28 28),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3593,(R (R (R Z7448 u28 28) u80 80) u104 104),Z3593,Z3593⟩⟩,⟨⟨(R u78 Z683 78),(R (R Z5206 u26 26) u90 90),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1752,Z5988,Z1752,Z1752⟩,⟨Z2729,(R Z6757 u75 75),Z2729,Z2729⟩,⟨Z3825,(R Z7643 u28 28),Z3825,Z3825⟩⟩,⟨⟨Z958,(R (R Z5350 u26 26) u90 90),Z958,Z958⟩,⟨Z1928,(R Z6156 u108 108),Z1928,Z1928⟩,⟨(R u57 Z3033 57),(R Z6886 u80 80),(R u57 Z3033 57),(R u57 Z3033 57)⟩,⟨Z4206,(R Z7803 u104 104),Z4206,Z4206⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4272 u26 26) u90 90),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1053,(R (R Z5378 u26 26) u90 90),Z1053,Z1053⟩,⟨(R u7 Z1987 7),(R (R Z6216 u75 75) u104 104),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6955 u108 108),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z194,Z4586,Z194,Z194⟩,⟨(R u121 Z1277 121),Z5598,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2313,Z6392,Z2313,Z2313⟩,⟨Z3412,(R (R Z7248 u28 28) u75 75),Z3412,Z3412⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R Z5077 u26 26) u84 84) u90 90),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1605 u93 93),Z5746,(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨(R u121 Z2544 121),(R Z6588 u108 108),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3666,(R Z7512 u28 28),Z3666,Z3666⟩⟩,⟨⟨(R u7 Z722 7),Z5254,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u107 Z1799 107),(R Z6034 u75 75),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨Z2837,Z6807,Z2837,Z2837⟩,⟨Z3877,Z7705,Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4306 u26 26) u90 90),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1101 u30 30),(R (R Z5414 u26 26) u90 90),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u57 Z2089 57),Z6264,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3230,(R Z7018 u108 108),Z3230,Z3230⟩⟩,⟨⟨(R u78 Z290 78),Z4772,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R Z1390 u75 75),Z5631,(R Z1390 u75 75),(R Z1390 u75 75)⟩,⟨(R u62 (R u48 Z2351 48) 62),(R Z6434 u108 108),(R u62 (R u48 Z2351 48) 62),(R u62 (R u48 Z2351 48) 62)⟩,⟨Z3472,Z7340,Z3472,Z3472⟩⟩,⟨⟨(R Z518 u43 43),(R Z5121 u84 84),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R u1 Z1666 1),Z5831,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2611 u118 118),Z6644,(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3735,(R (R Z7557 u104 104) u108 108),Z3735,Z3735⟩⟩,⟨⟨(R u65 Z843 65),Z5290,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u116 Z1847 116),Z6077,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u121 Z2949 121),(R Z6834 u104 104),(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨(R (R Z3988 u26 26) u90 90),(R Z7742 u28 28),(R (R Z3988 u26 26) u90 90),(R (R Z3988 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4367,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u7 Z1139 7),Z5452,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2161,(R (R Z6310 u28 28) u80 80),Z2161,Z2161⟩,⟨(R u126 (R u120 Z3305 120) 126),(R Z7079 u80 80),(R u126 (R u120 Z3305 120) 126),(R u126 (R u120 Z3305 120) 126)⟩⟩,⟨⟨(R u71 Z322 71),Z4826,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u29 Z1461 29),Z5666,(R u29 Z1461 29),(R u29 Z1461 29)⟩,⟨Z2417,(R Z6480 u108 108),Z2417,Z2417⟩,⟨Z3528,(R Z7404 u80 80),Z3528,Z3528⟩⟩,⟨⟨(R (R (R Z594 u75 75) u80 80) u108 108),(R Z5171 u84 84),(R (R (R Z594 u75 75) u80 80) u108 108),(R (R (R Z594 u75 75) u80 80) u108 108)⟩,⟨Z1723,(R Z5962 u75 75),Z1723,Z1723⟩,⟨(R u120 (R u116 Z2697 116) 120),(R Z6727 u108 108),(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,⟨Z3783,(R Z7600 u104 104),Z3783,Z3783⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z5321 u26 26) u90 90),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1908,Z6118,Z1908,Z1908⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6859 u108 108),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,⟨(R Z4146 u84 84),(R (R (R Z7765 u28 28) u108 108) u119 119),(R Z4146 u84 84),(R Z4146 u84 84)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4494,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1203,Z5487,Z1203,Z1203⟩,⟨(R u107 (R Z2241 u75 75) 107),Z6354,(R u107 (R Z2241 u75 75) 107),(R u107 (R Z2241 u75 75) 107)⟩,⟨Z3352,(R Z7179 u75 75),Z3352,Z3352⟩⟩,⟨⟨(R u7 Z339 7),Z4882,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u29 Z1566 29),Z5703,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u48 Z2467 48),(R Z6544 u28 28),(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3610,(R (R Z7456 u80 80) u104 104),Z3610,Z3610⟩⟩,⟨⟨(R u78 Z695 78),Z5211,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1757,Z5996,Z1757,Z1757⟩,⟨(R Z2740 u61 61),(R Z6775 u108 108),(R Z2740 u61 61),(R Z2740 u61 61)⟩,⟨Z3837,Z7654,Z3837,Z3837⟩⟩,⟨⟨(R Z968 u84 84),(R (R Z5355 u26 26) u90 90),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1937,(R Z6172 u75 75),Z1937,Z1937⟩,⟨(R u121 Z3055 121),(R Z6897 u108 108),(R u121 Z3055 121),(R u121 Z3055 121)⟩,⟨Z4216,(R Z7827 u108 108),Z4216,Z4216⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4282 u26 26) u90 90),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1072,(R (R Z5392 u26 26) u90 90),Z1072,Z1072⟩,⟨(R u7 Z1995 7),(R (R Z6232 u75 75) u119 119),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 Z3198 126),(R Z6978 u108 108),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4628,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1358,Z5604,Z1358,Z1358⟩,⟨(R Z2320 u61 61),Z6404,(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3425,(R (R Z7260 u75 75) u104 104),Z3425,Z3425⟩⟩,⟨⟨Z440,(R (R (R Z5083 u26 26) u84 84) u90 90),Z440,Z440⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5762,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2551 121),Z6604,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3675,(R Z7522 u28 28),Z3675,Z3675⟩⟩,⟨⟨(R u71 Z746 71),Z5260,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1818,(R Z6044 u80 80),Z1818,Z1818⟩,⟨(R Z2849 u56 56),Z6811,(R Z2849 u56 56),(R Z2849 u56 56)⟩,⟨Z3881,(R Z7714 u108 108),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4311 u26 26) u90 90),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1108,Z5433,Z1108,Z1108⟩,⟨(R u121 Z2119 121),(R Z6276 u104 104),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z7031 u108 108),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z296,Z4783,Z296,Z296⟩,⟨Z1426,Z5645,Z1426,Z1426⟩,⟨(R u62 (R u48 Z2362 48) 62),(R Z6448 u119 119),(R u62 (R u48 Z2362 48) 62),(R u62 (R u48 Z2362 48) 62)⟩,⟨Z3500,(R (R Z7358 u28 28) u108 108),Z3500,Z3500⟩⟩,⟨⟨Z548,(R Z5134 u84 84),Z548,Z548⟩,⟨(R u65 Z1689 65),Z5858,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2632,(R Z6660 u108 108),Z2632,Z2632⟩,⟨Z3754,Z7572,Z3754,Z3754⟩⟩,⟨⟨(R u65 Z851 65),Z5302,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1871,(R Z6084 u104 104),Z1871,Z1871⟩,⟨(R u121 Z2954 121),(R Z6841 u28 28),(R u121 Z2954 121),(R u121 Z2954 121)⟩,⟨Z4006,(R (R Z7747 u28 28) u119 119),Z4006,Z4006⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4430,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u7 Z1146 7),Z5458,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2183 u108 108),(R Z6318 u80 80),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3321,(R Z7114 u108 108),Z3321,Z3321⟩⟩,⟨⟨(R u71 Z327 71),Z4839,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R (R u29 Z1471 29) u30 30) u61 61),Z5671,(R (R (R u29 Z1471 29) u30 30) u61 61),(R (R (R u29 Z1471 29) u30 30) u61 61)⟩,⟨(R u107 Z2440 107),(R Z6496 u28 28),(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3548,(R (R Z7413 u28 28) u80 80),Z3548,Z3548⟩⟩,⟨⟨(R (R Z598 u80 80) u108 108),(R (R Z5195 u26 26) u90 90),(R (R Z598 u80 80) u108 108),(R (R Z598 u80 80) u108 108)⟩,⟨Z1739,(R Z5970 u80 80),Z1739,Z1739⟩,⟨(R u120 (R u116 Z2704 116) 120),(R Z6738 u28 28),(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩,⟨Z3789,(R Z7608 u108 108),Z3789,Z3789⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R Z5326 u26 26) u90 90),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1920,(R Z6132 u28 28),Z1920,Z1920⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6868 u119 119),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,⟨(R Z4171 u84 84),(R Z7772 u108 108),(R Z4171 u84 84),(R Z4171 u84 84)⟩⟩⟩,⟨⟨⟨Z158,Z4510,Z158,Z158⟩,⟨Z1210,Z5499,Z1210,Z1210⟩,⟨Z2256,(R Z6364 u28 28),Z2256,Z2256⟩,⟨Z3359,(R (R Z7195 u75 75) u80 80),Z3359,Z3359⟩⟩,⟨⟨(R u7 Z343 7),(R (R (R Z5057 u26 26) u84 84) u90 90),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1584,Z5712,Z1584,Z1584⟩,⟨(R (R u48 Z2477 48) u64 64),(R (R Z6552 u28 28) u104 104),(R (R u48 Z2477 48) u64 64),(R (R u48 Z2477 48) u64 64)⟩,⟨Z3616,(R (R Z7463 u80 80) u104 104),Z3616,Z3616⟩⟩,⟨⟨(R (R u78 Z701 78) u80 80),Z5235,(R (R u78 Z701 78) u80 80),(R (R u78 Z701 78) u80 80)⟩,⟨Z1761,Z6004,Z1761,Z1761⟩,⟨Z2764,(R Z6782 u80 80),Z2764,Z2764⟩,⟨Z3859,(R Z7668 u104 104),Z3859,Z3859⟩⟩,⟨⟨Z976,(R (R Z5361 u26 26) u90 90),Z976,Z976⟩,⟨Z1955,(R Z6182 u75 75),Z1955,Z1955⟩,⟨(R u121 Z3059 121),Z6919,(R u121 Z3059 121),(R u121 Z3059 121)⟩,⟨Z4232,(R (R (R Z7845 u104 104) u108 108) u119 119),Z4232,Z4232⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4293 u26 26) u90 90),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1076,(R (R Z5403 u26 26) u90 90),Z1076,Z1076⟩,⟨(R u71 Z2018 71),Z6242,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 Z3203 126),(R Z6992 u28 28),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4702,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1366 u28 28),Z5611,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2336,Z6414,Z2336,Z2336⟩,⟨Z3434,(R (R Z7274 u75 75) u108 108),Z3434,Z3434⟩⟩,⟨⟨(R u78 Z473 78),(R Z5089 u84 84),(R u78 Z473 78),(R u78 Z473 78)⟩,⟨Z1637,Z5777,Z1637,Z1637⟩,⟨(R Z2581 u52 52),(R Z6612 u104 104),(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3696,(R (R Z7530 u28 28) u119 119),Z3696,Z3696⟩⟩,⟨⟨(R u48 Z777 48),Z5267,(R u48 Z777 48),(R u48 Z777 48)⟩,⟨Z1823,Z6052,Z1823,Z1823⟩,⟨(R u57 Z2933 57),Z6815,(R u57 Z2933 57),(R u57 Z2933 57)⟩,⟨Z3885,(R Z7733 u28 28),Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4325,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1124 u118 118),Z5439,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u121 Z2126 121),(R Z6292 u119 119),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3260,(R (R Z7043 u28 28) u75 75),Z3260,Z3260⟩⟩,⟨⟨(R u7 Z310 7),(R (R Z4788 u26 26) u90 90),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R (R Z1441 u84 84) u90 90),Z5652,(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,⟨(R u126 (R u78 Z2384 78) 126),Z6460,(R u126 (R u78 Z2384 78) 126),(R u126 (R u78 Z2384 78) 126)⟩,⟨Z3509,(R Z7366 u108 108),Z3509,Z3509⟩⟩,⟨⟨Z555,(R Z5149 u84 84),Z555,Z555⟩,⟨(R u65 Z1698 65),Z5906,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u116 Z2642 116),(R Z6680 u104 104),(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3762,Z7581,Z3762,Z3762⟩⟩,⟨⟨Z859,Z5308,Z859,Z859⟩,⟨Z1894,(R Z6098 u119 119),Z1894,Z1894⟩,⟨(R u121 Z2958 121),(R (R Z6847 u28 28) u119 119),(R u121 Z2958 121),(R u121 Z2958 121)⟩,⟨Z4042,(R (R Z7753 u28 28) u119 119),Z4042,Z4042⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4466,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u71 Z1161 71),Z5463,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2188 u108 108),(R (R Z6330 u80 80) u104 104),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3326,(R Z7140 u104 104),Z3326,Z3326⟩⟩,⟨⟨(R u71 Z331 71),Z4848,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u126 (R u78 Z1546 78) 126),Z5686,(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,⟨(R u107 Z2446 107),(R Z6516 u104 104),(R u107 Z2446 107),(R u107 Z2446 107)⟩,⟨Z3577,(R (R Z7430 u80 80) u108 108),Z3577,Z3577⟩⟩,⟨⟨(R Z621 u14 14),(R (R Z5200 u26 26) u90 90),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1746,Z5978,Z1746,Z1746⟩,⟨Z2719,(R (R Z6749 u75 75) u80 80),Z2719,Z2719⟩,⟨Z3805,(R Z7627 u108 108),Z3805,Z3805⟩⟩,⟨⟨Z926,(R (R Z5344 u26 26) u90 90),Z926,Z926⟩,⟨Z1924,Z6148,Z1924,Z1924⟩,⟨(R u57 Z3020 57),(R (R Z6877 u104 104) u119 119),(R u57 Z3020 57),(R u57 Z3020 57)⟩,⟨(R (R Z4190 u26 26) u90 90),(R Z7788 u104 104),(R (R Z4190 u26 26) u90 90),(R (R Z4190 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨Z162,Z4532,Z162,Z162⟩,⟨(R u120 Z1223 120),Z5508,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u48 Z2260 48),Z6372,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3376,(R (R Z7205 u28 28) u75 75),Z3376,Z3376⟩⟩,⟨⟨(R u71 Z366 71),(R Z5067 u84 84),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1589,Z5727,Z1589,Z1589⟩,⟨Z2507,(R (R Z6566 u28 28) u119 119),Z2507,Z2507⟩,⟨Z3642,(R (R (R Z7479 u80 80) u104 104) u108 108),Z3642,Z3642⟩⟩,⟨⟨Z705,Z5241,Z705,Z705⟩,⟨Z1765,(R Z6012 u104 104),Z1765,Z1765⟩,⟨(R Z2771 u119 119),(R (R Z6789 u80 80) u108 108),(R Z2771 u119 119),(R Z2771 u119 119)⟩,⟨Z3863,(R Z7682 u108 108),Z3863,Z3863⟩⟩,⟨⟨(R (R Z995 u28 28) u52 52),(R (R Z5367 u26 26) u90 90),(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨(R (R Z1973 u104 104) u118 118),(R (R Z6194 u28 28) u75 75),(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),Z6925,(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩,(R (R Z4254 u26 26) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4266 u26 26) u90 90),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u29 Z1041 29),(R (R Z5374 u26 26) u90 90),(R u29 Z1041 29),(R u29 Z1041 29)⟩,⟨(R u7 Z1981 7),(R Z6208 u75 75),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R Z3120 u108 108),(R Z6934 u80 80),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R Z190 u84 84),Z4566,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u57 Z1251 57),Z5593,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2304,(R Z6382 u104 104),Z2304,Z2304⟩,⟨Z3386,(R Z7232 u75 75),Z3386,Z3386⟩⟩,⟨⟨(R u1 Z405 1),(R (R (R Z5073 u26 26) u84 84) u90 90),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R Z1602 u93 93),Z5741,(R Z1602 u93 93),(R Z1602 u93 93)⟩,⟨(R u121 Z2538 121),(R Z6582 u104 104),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3651,(R Z7496 u104 104),Z3651,Z3651⟩⟩,⟨⟨(R u7 Z716 7),Z5247,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1791 u43 43),(R Z6026 u119 119),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u62 Z2790 62),Z6799,(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3874,(R (R Z7696 u28 28) u119 119),Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4298 u26 26) u90 90),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1089,(R (R Z5410 u26 26) u90 90),Z1089,Z1089⟩,⟨(R u48 Z2048 48),(R Z6256 u28 28),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3211,Z7003,Z3211,Z3211⟩⟩,⟨⟨(R u78 Z287 78),(R (R (R Z4752 u26 26) u84 84) u90 90),(R u78 Z287 78),(R u78 Z287 78)⟩,⟨Z1378,Z5626,Z1378,Z1378⟩,⟨Z2346,Z6428,Z2346,Z2346⟩,⟨Z3469,Z7337,Z3469,Z3469⟩⟩,⟨⟨Z514,(R Z5116 u84 84),Z514,Z514⟩,⟨(R Z1658 u80 80),Z5788,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u116 Z2589 116),(R Z6634 u104 104),(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3713,(R Z7542 u108 108),Z3713,Z3713⟩⟩,⟨⟨(R u1 Z817 1),Z5286,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1833,Z6070,Z1833,Z1833⟩,⟨(R u57 Z2946 57),(R Z6829 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨(R Z3979 u84 84),(R Z7738 u28 28),(R Z3979 u84 84),(R Z3979 u84 84)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4362,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u7 Z1132 7),Z5448,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2151,(R Z6302 u80 80),Z2151,Z2151⟩,⟨(R u126 Z3294 126),(R Z7075 u80 80),(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4795 u26 26) u90 90),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R Z1446 u84 84) u90 90),Z5661,(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨(R u48 Z2404 48),(R Z6474 u104 104),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3519,(R Z7398 u80 80),Z3519,Z3519⟩⟩,⟨⟨(R Z572 u28 28),(R Z5156 u84 84),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨Z1706,Z5956,Z1706,Z1706⟩,⟨(R u120 (R u116 Z2693 116) 120),(R (R Z6698 u108 108) u119 119),(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,⟨Z3778,(R Z7594 u28 28),Z3778,Z3778⟩⟩,⟨⟨(R Z888 u26 26),(R (R Z5316 u26 26) u90 90),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z1902,(R Z6112 u80 80),Z1902,Z1902⟩,⟨(R u121 Z2963 121),Z6853,(R u121 Z2963 121),(R u121 Z2963 121)⟩,⟨(R (R (R Z4126 u26 26) u84 84) u90 90),(R (R Z7760 u28 28) u104 104),(R (R (R Z4126 u26 26) u84 84) u90 90),(R (R (R Z4126 u26 26) u84 84) u90 90)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4475,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1177 u119 119),Z5472,(R Z1177 u119 119),(R Z1177 u119 119)⟩,⟨(R (R u107 (R Z2238 u75 75) 107) u108 108),(R (R Z6348 u80 80) u119 119),(R (R u107 (R Z2238 u75 75) 107) u108 108),(R (R u107 (R Z2238 u75 75) 107) u108 108)⟩,⟨Z3339,(R Z7158 u104 104),Z3339,Z3339⟩⟩,⟨⟨(R u7 Z336 7),Z4864,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1558,Z5698,Z1558,Z1558⟩,⟨(R u48 Z2459 48),(R Z6536 u28 28),(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨Z3594,(R (R (R Z7449 u28 28) u80 80) u108 108),Z3594,Z3594⟩⟩,⟨⟨(R u78 Z684 78),(R (R Z5207 u26 26) u90 90),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1753,(R Z5990 u28 28),Z1753,Z1753⟩,⟨Z2731,(R (R Z6759 u75 75) u104 104),Z2731,Z2731⟩,⟨Z3830,(R (R Z7648 u28 28) u108 108),Z3830,Z3830⟩⟩,⟨⟨(R Z964 u84 84),(R (R Z5351 u26 26) u90 90),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1929,Z6160,Z1929,Z1929⟩,⟨(R u121 Z3045 121),Z6893,(R u121 Z3045 121),(R u121 Z3045 121)⟩,⟨Z4207,(R (R Z7808 u104 104) u108 108),Z4207,Z4207⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4274 u26 26) u90 90),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1056,(R (R Z5380 u26 26) u90 90),Z1056,Z1056⟩,⟨(R u7 Z1990 7),(R (R Z6218 u75 75) u108 108),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u62 Z3191 62),Z6965,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4587,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1282 u90 90) u93 93),Z5600,(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R Z2316 u61 61),(R Z6398 u119 119),(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3413,(R (R (R Z7253 u28 28) u75 75) u108 108),Z3413,Z3413⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z5078 u26 26) u84 84) u90 90),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1606,Z5748,Z1606,Z1606⟩,⟨(R u121 Z2547 121),Z6592,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3668,Z7515,Z3668,Z3668⟩⟩,⟨⟨(R u7 Z723 7),Z5256,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u107 Z1805 107),(R Z6036 u75 75),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2842,(R Z6808 u28 28),Z2842,Z2842⟩,⟨Z3878,(R Z7707 u104 104),Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4307 u26 26) u90 90),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1102 u30 30),(R (R Z5417 u26 26) u90 90),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6268,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨Z3231,Z7024,Z3231,Z3231⟩⟩,⟨⟨(R u78 Z291 78),Z4773,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R Z1391 u75 75),Z5639,(R Z1391 u75 75),(R Z1391 u75 75)⟩,⟨(R u62 Z2354 62),(R Z6436 u108 108),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3489,(R Z7343 u28 28),Z3489,Z3489⟩⟩,⟨⟨(R Z519 u43 43),(R Z5127 u84 84),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R u1 Z1672 1),Z5834,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2613,(R Z6652 u119 119),Z2613,Z2613⟩,⟨Z3737,(R Z7561 u108 108),Z3737,Z3737⟩⟩,⟨⟨(R u65 Z845 65),Z5291,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u116 Z1854 116),Z6078,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u121 Z2951 121),(R Z6835 u108 108),(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨Z3990,(R (R Z7743 u28 28) u104 104),Z3990,Z3990⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4422,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u7 Z1141 7),Z5453,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2162,(R (R Z6312 u28 28) u80 80),Z2162,Z2162⟩,⟨Z3318,Z7088,Z3318,Z3318⟩⟩,⟨⟨(R u71 Z324 71),Z4828,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u29 Z1464 29),Z5667,(R u29 Z1464 29),(R u29 Z1464 29)⟩,⟨(R Z2427 u43 43),Z6484,(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3534,(R (R Z7406 u80 80) u104 104),Z3534,Z3534⟩⟩,⟨⟨(R (R (R Z595 u75 75) u80 80) u108 108),(R Z5189 u84 84),(R (R (R Z595 u75 75) u80 80) u108 108),(R (R (R Z595 u75 75) u80 80) u108 108)⟩,⟨Z1724,(R Z5964 u75 75),Z1724,Z1724⟩,⟨(R u120 (R u116 Z2698 116) 120),(R Z6731 u75 75),(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩,⟨Z3784,(R Z7601 u108 108),Z3784,Z3784⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R Z5322 u26 26) u90 90),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1911,Z6120,Z1911,Z1911⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z6864 u104 104),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,⟨(R Z4150 u84 84),(R (R Z7767 u28 28) u119 119),(R Z4150 u84 84),(R Z4150 u84 84)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4498,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1205 u56 56),Z5494,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u48 Z2253 48),Z6356,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3353,(R Z7185 u75 75),Z3353,Z3353⟩⟩,⟨⟨(R u7 Z340 7),Z4897,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u29 Z1569 29),Z5707,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u48 Z2469 48),(R Z6546 u28 28),(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3613,(R (R Z7457 u80 80) u108 108),Z3613,Z3613⟩⟩,⟨⟨(R u78 Z696 78),Z5218,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1758,Z5998,Z1758,Z1758⟩,⟨(R Z2741 u61 61),Z6776,(R Z2741 u61 61),(R Z2741 u61 61)⟩,⟨Z3839,(R Z7656 u108 108),Z3839,Z3839⟩⟩,⟨⟨Z969,(R (R Z5357 u26 26) u90 90),Z969,Z969⟩,⟨Z1945,(R (R Z6176 u75 75) u80 80),Z1945,Z1945⟩,⟨(R u121 (R u107 Z3056 107) 121),(R Z6905 u75 75),(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩,⟨Z4221,(R Z7834 u104 104),Z4221,Z4221⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4283 u26 26) u90 90),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1073 u93 93),(R (R Z5393 u26 26) u90 90),(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨(R u7 Z1996 7),(R Z6234 u80 80),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 Z3199 126),Z6979,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4646,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1362 u28 28),Z5606,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2323,Z6408,Z2323,Z2323⟩,⟨Z3427,(R (R Z7261 u75 75) u108 108),Z3427,Z3427⟩⟩,⟨⟨(R Z462 u14 14),(R (R (R Z5084 u26 26) u84 84) u90 90),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5766,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2556,Z6606,Z2556,Z2556⟩,⟨Z3689,(R (R Z7526 u28 28) u104 104),Z3689,Z3689⟩⟩,⟨⟨(R u71 Z751 71),Z5262,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1819,Z6046,Z1819,Z1819⟩,⟨(R Z2850 u56 56),Z6812,(R Z2850 u56 56),(R Z2850 u56 56)⟩,⟨Z3882,(R (R Z7723 u104 104) u108 108),Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4318,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1114,Z5435,Z1114,Z1114⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z6278 u108 108),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R (R Z3235 u61 61) u64 64),(R (R Z7033 u108 108) u119 119),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4784 u26 26) u90 90),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1427,Z5646,Z1427,Z1427⟩,⟨(R u62 Z2365 62),Z6452,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3501,(R Z7359 u28 28),Z3501,Z3501⟩⟩,⟨⟨Z550,(R Z5137 u84 84),Z550,Z550⟩,⟨(R u65 Z1692 65),Z5864,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2634 u52 52),Z6664,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3756,(R Z7573 u104 104),Z3756,Z3756⟩⟩,⟨⟨(R u65 Z853 65),Z5303,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1879,(R Z6086 u108 108),Z1879,Z1879⟩,⟨(R u121 Z2955 121),(R (R Z6843 u28 28) u104 104),(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨Z4010,(R (R Z7749 u28 28) u104 104),Z4010,Z4010⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4439,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u7 Z1148 7),Z5459,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2185 u108 108),(R Z6322 u80 80),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3322,(R Z7123 u104 104),Z3322,Z3322⟩⟩,⟨⟨(R u71 Z328 71),Z4843,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R (R u29 Z1472 29) u30 30) u61 61),Z5681,(R (R (R u29 Z1472 29) u30 30) u61 61),(R (R (R u29 Z1472 29) u30 30) u61 61)⟩,⟨Z2441,Z6500,Z2441,Z2441⟩,⟨Z3572,(R Z7416 u80 80),Z3572,Z3572⟩⟩,⟨⟨Z599,(R (R Z5196 u26 26) u90 90),Z599,Z599⟩,⟨Z1740,(R Z5972 u80 80),Z1740,Z1740⟩,⟨(R u116 Z2706 116),(R Z6743 u104 104),(R u116 Z2706 116),(R u116 Z2706 116)⟩,⟨Z3792,(R Z7613 u104 104),Z3792,Z3792⟩⟩,⟨⟨Z917,(R (R Z5340 u26 26) u90 90),Z917,Z917⟩,⟨Z1921,Z6136,Z1921,Z1921⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6870 u108 108),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,⟨(R Z4182 u84 84),(R Z7777 u104 104),(R Z4182 u84 84),(R Z4182 u84 84)⟩⟩⟩,⟨⟨⟨Z159,Z4511,Z159,Z159⟩,⟨(R u120 Z1212 120),Z5501,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2257,Z6366,Z2257,Z2257⟩,⟨Z3372,(R (R (R Z7197 u75 75) u80 80) u104 104),Z3372,Z3372⟩⟩,⟨⟨(R u7 Z344 7),(R Z5060 u84 84),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1585,Z5713,Z1585,Z1585⟩,⟨(R (R u48 Z2478 48) u64 64),(R (R Z6554 u28 28) u108 108),(R (R u48 Z2478 48) u64 64),(R (R u48 Z2478 48) u64 64)⟩,⟨Z3618,(R (R Z7464 u80 80) u108 108),Z3618,Z3618⟩⟩,⟨⟨(R (R u78 Z702 78) u80 80),Z5236,(R (R u78 Z702 78) u80 80),(R (R u78 Z702 78) u80 80)⟩,⟨Z1762,Z6006,Z1762,Z1762⟩,⟨(R (R Z2766 u118 118) u119 119),(R (R Z6783 u28 28) u80 80),(R (R Z2766 u118 118) u119 119),(R (R Z2766 u118 118) u119 119)⟩,⟨Z3860,(R Z7669 u108 108),Z3860,Z3860⟩⟩,⟨⟨Z982,(R (R Z5362 u26 26) u90 90),Z982,Z982⟩,⟨Z1957,(R Z6184 u75 75),Z1957,Z1957⟩,⟨(R u121 (R u107 Z3060 107) 121),Z6920,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩,⟨Z4236,(R (R Z7850 u108 108) u119 119),Z4236,Z4236⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4294 u26 26) u90 90),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1077,(R (R Z5404 u26 26) u90 90),Z1077,Z1077⟩,⟨(R u71 Z2021 71),Z6244,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 Z3205 126),(R Z6993 u28 28),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z247,Z4707,Z247,Z247⟩,⟨Z1368,Z5612,Z1368,Z1368⟩,⟨Z2339,Z6416,Z2339,Z2339⟩,⟨Z3439,(R (R (R Z7283 u75 75) u104 104) u108 108),Z3439,Z3439⟩⟩,⟨⟨(R u78 Z477 78),(R Z5092 u84 84),(R u78 Z477 78),(R u78 Z477 78)⟩,⟨Z1643,Z5778,Z1643,Z1643⟩,⟨(R Z2582 u52 52),(R Z6614 u108 108),(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3707,(R Z7534 u104 104),Z3707,Z3707⟩⟩,⟨⟨(R u48 Z778 48),Z5269,(R u48 Z778 48),(R u48 Z778 48)⟩,⟨Z1825,Z6054,Z1825,Z1825⟩,⟨(R u57 Z2939 57),(R Z6817 u119 119),(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨Z3886,(R Z7734 u28 28),Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4327,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1126 u118 118),Z5441,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u121 Z2128 121),(R Z6294 u80 80),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R Z3261 u119 119),(R (R Z7048 u75 75) u104 104),(R Z3261 u119 119),(R Z3261 u119 119)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4789 u26 26) u90 90),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R Z1442 u84 84) u90 90),Z5653,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u126 Z2391 126),Z6462,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3510,Z7367,Z3510,Z3510⟩⟩,⟨⟨Z557,(R Z5151 u84 84),Z557,Z557⟩,⟨(R u65 Z1700 65),Z5918,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u116 Z2643 116),(R (R Z6686 u104 104) u119 119),(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3763,(R Z7584 u108 108),Z3763,Z3763⟩⟩,⟨⟨Z864,Z5309,Z864,Z864⟩,⟨Z1895,(R Z6100 u119 119),Z1895,Z1895⟩,⟨(R u121 Z2959 121),Z6848,(R u121 Z2959 121),(R u121 Z2959 121)⟩,⟨Z4046,(R (R Z7754 u28 28) u104 104),Z4046,Z4046⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4467,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u71 Z1163 71),Z5467,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u107 Z2226 107),(R (R Z6332 u80 80) u104 104),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3328,(R Z7141 u108 108),Z3328,Z3328⟩⟩,⟨⟨(R u71 Z332 71),Z4849,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1553,Z5693,Z1553,Z1553⟩,⟨(R Z2451 u112 112),(R Z6520 u108 108),(R Z2451 u112 112),(R Z2451 u112 112)⟩,⟨Z3579,(R Z7437 u80 80),Z3579,Z3579⟩⟩,⟨⟨(R u78 Z629 78),(R (R Z5202 u26 26) u90 90),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1749,Z5980,Z1749,Z1749⟩,⟨Z2722,(R Z6750 u75 75),Z2722,Z2722⟩,⟨Z3806,(R (R Z7629 u108 108) u119 119),Z3806,Z3806⟩⟩,⟨⟨Z938,(R (R Z5346 u26 26) u90 90),Z938,Z938⟩,⟨Z1925,(R Z6150 u104 104),Z1925,Z1925⟩,⟨(R u57 Z3022 57),(R Z6878 u108 108),(R u57 Z3022 57),(R u57 Z3022 57)⟩,⟨(R (R Z4191 u26 26) u90 90),(R Z7791 u108 108),(R (R Z4191 u26 26) u90 90),(R (R Z4191 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨Z163,Z4540,Z163,Z163⟩,⟨(R u120 Z1224 120),Z5587,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u48 Z2261 48),Z6374,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3378,(R Z7208 u75 75),Z3378,Z3378⟩⟩,⟨⟨(R (R Z386 u80 80) u104 104),(R Z5068 u84 84),(R (R Z386 u80 80) u104 104),(R (R Z386 u80 80) u104 104)⟩,⟨Z1597,Z5728,Z1597,Z1597⟩,⟨(R u57 Z2509 57),(R (R Z6568 u28 28) u119 119),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3644,(R (R Z7483 u80 80) u108 108),Z3644,Z3644⟩⟩,⟨⟨(R u7 Z707 7),Z5242,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1771,(R Z6014 u108 108),Z1771,Z1771⟩,⟨(R u62 Z2777 62),(R Z6790 u80 80),(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3864,(R (R Z7684 u108 108) u119 119),Z3864,Z3864⟩⟩,⟨⟨(R (R Z996 u28 28) u52 52),(R (R Z5368 u26 26) u90 90),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R (R Z1974 u104 104) u118 118),(R (R Z6196 u28 28) u75 75),(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨(R (R Z3094 u28 28) u64 64),Z6926,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩,(R (R Z4255 u26 26) u90 90)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34887 ok34887)
