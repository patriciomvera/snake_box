import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s35427 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 3375481) (lf 7305793441184017317910) (lf 548869)) (node (lf 819750800901554310) (lf 1080958476085575724) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 14497161412) (lf 13690945612) (lf 14497161412) (lf 14497161412)) (node (lf 7315742765) (lf 1130534361105285182) (lf 7315742765) (lf 7315742765))) (node (node (lf 112710479126669) (lf 9329000506) (lf 122056528871456) (lf 112710479126669)) (node (lf 1450033) (lf 136350985551916) (lf 1450033) (lf 1450033)) (node (lf 101553901350691461298487368) (lf 131948912394330) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 1728691) (lf 972865486348091400) (lf 1728691) (lf 1728691))) (node (node (lf 1237015) (lf 15301640199) (lf 12349423658) (lf 1237015)) (node (lf 16711622839) (lf 12885426234) (lf 16711622839) (lf 16711622839)) (node (lf 66526963769417) (lf 1130525561656688652) (lf 66526963769417) (lf 66526963769417)) (node (lf 3326211) (lf 666609716033650700) (lf 3326211) (lf 3326211))) (node (node (lf 1302559) (lf 7896107269240841109532) (lf 14496235600) (lf 1302559)) (node (lf 14161600707) (lf 1026926274868314176) (lf 14161600707) (lf 14161600707)) (node (lf 141302345441441) (lf 138000118136868) (lf 141302345441441) (lf 141302345441441)) (node (lf 3211591) (lf 82473304375316) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1597575) (lf 3383707) (lf 828750302701420570) (lf 1597575)) (node (lf 58827831861283) (lf 900814489514475564) (lf 58827831861283) (lf 58827831861283)) (node (lf 44535388921925) (lf 136353133035596) (lf 44535388921925) (lf 44535388921925)) (node (lf 62129856929871) (lf 138003205521488) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 1695889) (lf 109956800512011) (lf 972874282441244708) (lf 1695889)) (node (lf 132503030833297) (lf 864791190053584950) (lf 132503030833297) (lf 132503030833297)) (node (lf 51132995625029) (lf 15435907174) (lf 51132995625029) (lf 51132995625029)) (node (lf 16577781943) (lf 972868784883023880) (lf 16577781943) (lf 16577781943))) (node (node (lf 5972959255) (lf 774704901707366428) (lf 108863462883376) (lf 5972959255)) (node (lf 4362575917) (lf 126450682986554) (lf 4362575917) (lf 4362575917)) (node (lf 52232909840411) (lf 1130488178931875862) (lf 52232909840411) (lf 52232909840411)) (node (lf 3326223) (lf 7010456379322219577356) (lf 3326223) (lf 3326223))) (node (node (lf 14966579355) (lf 85767947452444) (lf 14966579355) (lf 14966579355)) (node (lf 125907840311491) (lf 123158187999296) (lf 125907840311491) (lf 125907840311491)) (node (lf 15369789603) (lf 1130512369261789222) (lf 15369789603) (lf 15369789603)) (node (lf 3375445) (lf 91269397528596) (lf 3375445) (lf 3375445)))) (node (node (node (lf 13221601413) (lf 864785690750451723) (lf 999900282681540634) (lf 13221601413)) (node (lf 90673421238059478307651596) (lf 1008900880974118956) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1062970472097464516) (lf 125351439925332) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 62129856716849) (lf 882782497342062600) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 3288473609) (lf 13691347020) (lf 999917870841004068) (lf 3288473609)) (node (lf 1507506) (lf 1080963973643927606) (lf 1507506) (lf 1507506)) (node (lf 119311441748167) (lf 137999044263944) (lf 119311441748167) (lf 119311441748167)) (node (lf 2056315) (lf 1507336) (lf 2056315) (lf 2056315))) (node (node (lf 50031738707987) (lf 819740899725983772) (lf 14899675230) (lf 50031738707987)) (node (lf 105015575691422) (lf 1026943867054456890) (lf 105015575691422) (lf 105015575691422)) (node (lf 15101305037) (lf 16845553686) (lf 15101305037) (lf 15101305037)) (node (lf 3178785) (lf 91268860657676) (lf 3178785) (lf 3178785))) (node (node (lf 123708011454623) (lf 8855446047466539712540) (lf 123708011454623) (lf 123708011454623)) (node (lf 98531217821735768226848774) (lf 1008916274136907848) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1892455) (lf 16845717546) (lf 1892455) (lf 1892455)) (node (lf 3342687) (lf 6272586621870053474326) (lf 3342687) (lf 3342687)))) (node (node (node (lf 221195) (lf 100064618512438) (lf 855785095008075808) (lf 221195)) (node (lf 3154468903) (lf 8412724198492798189612) (lf 3154468903) (lf 3154468903)) (node (lf 7449862223) (lf 9150593984532266614870) (lf 7449862223) (lf 7449862223)) (node (lf 974899) (lf 792716001010696200) (lf 974899) (lf 974899))) (node (node (lf 10403094675) (lf 14362001419) (lf 882796791798988838) (lf 10403094675)) (node (lf 101717107957927) (lf 9150620988537844842550) (lf 101717107957927) (lf 101717107957927)) (node (lf 9076798001593970114710) (lf 138004682096648) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1941725) (lf 111056043720712) (lf 1941725) (lf 1941725))) (node (node (lf 85837127663781805736280084) (lf 85769020981276) (lf 111063828348996) (lf 85837127663781805736280084)) (node (lf 141300197630113) (lf 7527172407557188288576) (lf 141300197630113) (lf 141300197630113)) (node (lf 123160269275294) (lf 1130534358689366042) (lf 123160269275294) (lf 123160269275294)) (node (lf 3359035) (lf 909828289194442764) (lf 3359035) (lf 3359035))) (node (node (lf 11476983971) (lf 819749696221659180) (lf 11476983971) (lf 11476983971)) (node (lf 48933166964805) (lf 9150666034429723279432) (lf 48933166964805) (lf 48933166964805)) (node (lf 1071983720075411622) (lf 1130534360165761072) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3441003) (lf 747680006884605974) (lf 3441003) (lf 3441003))))) (node (node (node (node (lf 286739) (lf 3473785) (lf 891795194960723990) (lf 286739)) (node (lf 8486322024707295297670) (lf 7527136367765052981292) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 58829979607107) (lf 1026932872340865100) (lf 58829979607107) (lf 58829979607107)) (node (lf 7315693645) (lf 1130525565414785092) (lf 7315693645) (lf 7315693645))) (node (node (lf 6346382602072256233604) (lf 1138746) (lf 855775192826560548) (lf 6346382602072256233604)) (node (lf 4362477613) (lf 963870381587251254) (lf 4362477613) (lf 4362477613)) (node (lf 101553901350691461298454544) (lf 16643981402) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 958549) (lf 96760244764680) (lf 958549) (lf 958549))) (node (node (lf 84023517546408279781031942) (lf 15435874315) (lf 11409162282) (lf 84023517546408279781031942)) (node (lf 34638710399003) (lf 109958276907066) (lf 34638710399003) (lf 34638710399003)) (node (lf 123709622509769) (lf 1130491477332590612) (lf 123709622509769) (lf 123709622509769)) (node (lf 3547567) (lf 6124994649384040972300) (lf 3547567) (lf 3547567))) (node (node (lf 2080595991) (lf 9150485866255372320796) (lf 130856380121176) (lf 2080595991)) (node (lf 8338874188302428700867) (lf 1116998268757901376) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1153045214564941984) (lf 138001863180324) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3457353) (lf 7010456383720266088468) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1335443) (lf 900805696441352220) (lf 6272640667264605274138) (lf 1335443)) (node (lf 90068884532267569981440010) (lf 9150485875051465343020) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 59928820162629) (lf 1117010363385823316) (lf 59928820162629) (lf 59928820162629)) (node (lf 13503521126143666798638) (lf 1130525566756962392) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 1302663) (lf 13422362631) (lf 108863999754276) (lf 1302663)) (node (lf 1080961229026328720) (lf 109963377180726) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 102762974708232082422267924) (lf 16107044970) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 1693419988264583256) (lf 11408850952) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 5972860937) (lf 774704903452196892) (lf 118759067680816) (lf 5972860937)) (node (lf 35738356244535) (lf 688186) (lf 35738356244535) (lf 35738356244535)) (node (lf 104576584816600607743361050) (lf 1130496975025029142) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3326231) (lf 720652908609404940) (lf 3326231) (lf 3326231))) (node (node (lf 8191210140627843104918) (lf 1116978477548601372) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1026932878649893058) (lf 126456722931776) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 1876069) (lf 1130525563401519142) (lf 1876069) (lf 1876069)) (node (lf 3490133) (lf 972878684514615316) (lf 3490133) (lf 3490133)))) (node (node (node (lf 73735) (lf 900814492802809900) (lf 891797393983979546) (lf 73735)) (node (lf 130303739125901) (lf 1080958476085788716) (lf 130303739125901) (lf 130303739125901)) (node (lf 8707854107422429315212) (lf 1117019159478976596) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1657386792527724592) (lf 9395339272) (lf 1657386792527724592) (lf 1657386792527724592))) (node (node (lf 5436219409) (lf 123154631229524) (lf 6494019617145101828134) (lf 5436219409)) (node (lf 1499191) (lf 9150548930943806783542) (lf 1499191) (lf 1499191)) (node (lf 122610110881943) (lf 137999849668616) (lf 122610110881943) (lf 122610110881943)) (node (lf 1007725) (lf 12751192072) (lf 1007725) (lf 1007725))) (node (node (lf 85232590957989897410068490) (lf 8855256896282189807644) (lf 108864402407486) (lf 85232590957989897410068490)) (node (lf 35738356162593) (lf 15033172026) (lf 35738356162593) (lf 35738356162593)) (node (lf 1826911) (lf 1130494776270176282) (lf 1826911) (lf 1826911)) (node (lf 3408169) (lf 7305676342096147333132) (lf 3408169) (lf 3408169))) (node (node (lf 123708011454609) (lf 9150620974244193681436) (lf 123708011454609) (lf 123708011454609)) (node (lf 118211393167559) (lf 8265105225299742343240) (lf 118211393167559) (lf 118211393167559)) (node (lf 13208400242012121219142) (lf 138001058758704) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3490145) (lf 828750302432985110) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1269899) (lf 1008906381149601846) (lf 7969849211738563002400) (lf 1269899)) (node (lf 7449468967) (lf 9150593961442522431532) (lf 7449468967) (lf 7449468967)) (node (lf 14966972615) (lf 126458199326806) (lf 14966972615) (lf 14966972615)) (node (lf 811059) (lf 999881586956746760) (lf 811059) (lf 811059))) (node (node (lf 12013723795) (lf 131950724382810) (lf 108862791794726) (lf 12013723795)) (node (lf 101717107859607) (lf 9150666024534118629430) (lf 101717107859607) (lf 101717107859607)) (node (lf 66526426882133) (lf 1130491476795719692) (lf 66526426882133) (lf 66526426882133)) (node (lf 17249018049) (lf 655368) (lf 17249018049) (lf 17249018049))) (node (node (lf 88521223397525) (lf 7379562406379015110684) (lf 118760409858116) (lf 88521223397525)) (node (lf 1153027619828400288) (lf 8265042170506912530496) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 53332690051153) (lf 1130500274231050272) (lf 53332690051153) (lf 53332690051153)) (node (lf 3277119) (lf 104463000387596) (lf 3277119) (lf 3277119))) (node (node (lf 15235113123) (lf 819749697295401004) (lf 15235113123) (lf 15235113123)) (node (lf 48933166964745) (lf 1008918473160163404) (lf 48933166964745) (lf 48933166964745)) (node (lf 61030211084363) (lf 16845832272) (lf 61030211084363) (lf 61030211084363)) (node (lf 3342703) (lf 7453250300183650320406) (lf 3342703) (lf 3342703))))) (node (node (node (node (lf 1106053) (lf 3219847) (lf 999881586957221910) (lf 1106053)) (node (lf 3288637449) (lf 8412580083304722071596) (lf 3288637449) (lf 3288637449)) (node (lf 99740291233317385788735498) (lf 1035940071595622476) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16175177933) (lf 1130525565549002822) (lf 16175177933) (lf 16175177933))) (node (node (lf 7527046286980775231620) (lf 105562445086784) (lf 792726996127137828) (lf 7527046286980775231620)) (node (lf 7583703057) (lf 100062672142390) (lf 7583703057) (lf 7583703057)) (node (lf 5704933443) (lf 15033253984) (lf 5704933443) (lf 5704933443)) (node (lf 8121147447) (lf 118753161674760) (lf 8121147447) (lf 8121147447))) (node (node (lf 963857191810515078) (lf 1138794) (lf 12349472816) (lf 963857191810515078)) (node (lf 34638576050203) (lf 1035940071326974010) (lf 34638576050203) (lf 34638576050203)) (node (lf 123159866687688) (lf 138001058529300) (lf 123159866687688) (lf 123159866687688)) (node (lf 3244301) (lf 675616915288408076) (lf 3244301) (lf 3244301))) (node (node (lf 6375596055) (lf 918820091930968092) (lf 6375596055) (lf 6375596055)) (node (lf 46734412161093) (lf 8855401031261475225664) (lf 46734412161093) (lf 46734412161093)) (node (lf 6913040483) (lf 138003608223780) (lf 6913040483) (lf 6913040483)) (node (lf 3244363) (lf 6272613642368306118676) (lf 3244363) (lf 3244363)))) (node (node (node (lf 872488965) (lf 85771235967004) (lf 828755800259641370) (lf 872488965)) (node (lf 95668988559498) (lf 8412634126500250615852) (lf 95668988559498) (lf 95668988559498)) (node (lf 100344827939109294114947140) (lf 131948912263252) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 132507192058031) (lf 16846274670) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1695903) (lf 112159514853452) (lf 12751192100) (lf 1695903)) (node (lf 3959873587) (lf 8412634131997808754742) (lf 3959873587) (lf 3959873587)) (node (lf 52232641470535) (lf 137999447662624) (lf 52232641470535) (lf 52232641470535)) (node (lf 141303956299961) (lf 972874282441244680) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 1261056276323024904) (lf 774704904928591900) (lf 12752191550) (lf 1261056276323024904)) (node (lf 11732417495893935505438) (lf 14362001466) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 6241869901) (lf 1130507970141470742) (lf 6241869901) (lf 6241869901)) (node (lf 3162395) (lf 7453205258689818394636) (lf 3162395) (lf 3162395))) (node (node (lf 6509830173) (lf 117658213859356) (lf 6509830173) (lf 6509830173)) (node (lf 1026932878448541828) (lf 136352327729216) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 13134604253569890156580) (lf 138001058709546) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3424599) (lf 882786896194338836) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1237127) (lf 1116987274916986924) (lf 972865486348124192) (lf 1237127)) (node (lf 1062946280693907596) (lf 9150548925446248644652) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 5436465223) (lf 868436) (lf 5436465223) (lf 5436465223)) (node (lf 1153054011731837104) (lf 792714901499052040) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 96767761850508) (lf 1106004) (lf 7453277330577507614758) (lf 96767761850508)) (node (lf 65425170161703) (lf 12214550582) (lf 65425170161703) (lf 65425170161703)) (node (lf 118211661586583) (lf 138001460477960) (lf 118211661586583) (lf 118211661586583)) (node (lf 892989) (lf 107757508788232) (lf 892989) (lf 892989))) (node (node (lf 85772310036618) (lf 900805692213379100) (lf 118760007204926) (lf 85772310036618)) (node (lf 1441187618913386528) (lf 126450951569466) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 105784551419033653416149022) (lf 138001058578458) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3391789) (lf 8191120057635816423436) (lf 3391789) (lf 3391789))) (node (node (lf 1008911880453079184) (lf 10469851164) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 127008023109831) (lf 9150593976835685220424) (lf 127008023109831) (lf 127008023109831)) (node (lf 131407143526567) (lf 1130512369932877872) (lf 131407143526567) (lf 131407143526567)) (node (lf 3424613) (lf 87970996813846) (lf 3424613) (lf 3424613)))) (node (node (node (lf 42333143965709) (lf 1116992772206690358) (lf 882793493264105504) (lf 42333143965709)) (node (lf 12819243183) (lf 125355869110316) (lf 12819243183) (lf 12819243183)) (node (lf 53331750412365) (lf 131955757547606) (lf 53331750412365) (lf 53331750412365)) (node (lf 2023651) (lf 855768595756695560) (lf 2023651) (lf 2023651))) (node (node (lf 7748434236364146507923) (lf 737291) (lf 8191327237512327004198) (lf 7748434236364146507923)) (node (lf 135801968320663) (lf 918839882200645690) (lf 135801968320663) (lf 135801968320663)) (node (lf 5973401673) (lf 1130496974353940492) (lf 5973401673) (lf 5973401673)) (node (lf 1157561459784024256) (lf 15972810760) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 88521223348365) (lf 8265006121918684200988) (lf 972886377069412422) (lf 88521223348365)) (node (lf 5033746499) (lf 109964048269376) (lf 5033746499) (lf 5033746499)) (node (lf 53332287299617) (lf 1130512368859136032) (lf 53332287299617) (lf 53332287299617)) (node (lf 3440961) (lf 111060070252556) (lf 3440961) (lf 3440961))) (node (node (lf 6778298373) (lf 900814488306401324) (lf 6778298373) (lf 6778298373)) (node (lf 48933703852041) (lf 1117004865827668044) (lf 48933703852041) (lf 48933703852041)) (node (lf 61030076604459) (lf 1130511271360757822) (lf 61030076604459) (lf 61030076604459)) (node (lf 3482023) (lf 7969786155846221561878) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1597573) (lf 3441021) (lf 122055857782806) (lf 1597573)) (node (lf 162730942431240) (lf 9150449846254446313516) (lf 162730942431240) (lf 162730942431240)) (node (lf 113263389532298) (lf 1117004865827848268) (lf 113263389532298) (lf 113263389532298)) (node (lf 15906480301) (lf 1130522267282505802) (lf 15906480301) (lf 15906480301))) (node (node (lf 1187979) (lf 12886007872) (lf 101166881308708) (lf 1187979)) (node (lf 132503030849709) (lf 7379562420672666271798) (lf 132503030849709) (lf 132503030849709)) (node (lf 102157552558725185994768402) (lf 1080989262411546724) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16712130791) (lf 101166210138120) (lf 16712130791) (lf 16712130791))) (node (node (lf 2214780949) (lf 16644104312) (lf 8781505959779352690736) (lf 2214780949)) (node (lf 94905178115550791936065562) (lf 13690830906) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 52233044189211) (lf 1130514567077117972) (lf 52233044189211) (lf 52233044189211)) (node (lf 3211535) (lf 6125012663782550487052) (lf 3211535) (lf 3211535))) (node (node (lf 12819112095) (lf 8855355975473992138780) (lf 12819112095) (lf 12819112095)) (node (lf 55530505150469) (lf 12885639232) (lf 55530505150469) (lf 55530505150469)) (node (lf 7181459523) (lf 1130500274633703462) (lf 7181459523) (lf 7181459523)) (node (lf 3211601) (lf 87970862596116) (lf 3211601) (lf 3211601)))) (node (node (node (lf 4630618117) (lf 10469212171) (lf 765696604417376282) (lf 4630618117)) (node (lf 24741897609229) (lf 9150503889449974857772) (lf 24741897609229) (lf 24741897609229)) (node (lf 112713566560397) (lf 1080987063388209236) (lf 112713566560397) (lf 112713566560397)) (node (lf 1080995317645164718) (lf 76968229961736) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 1140957193) (lf 1080976070084001868) (lf 108857020432420) (lf 1140957193)) (node (lf 1466515) (lf 100061598613558) (lf 1466515) (lf 1466515)) (node (lf 65427317907479) (lf 138001460928574) (lf 65427317907479) (lf 65427317907479)) (node (lf 140754200477880) (lf 107764488110088) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 32437539397651) (lf 819740897981153308) (lf 118759604551760) (lf 32437539397651)) (node (lf 106115691372703) (lf 7114276922) (lf 106115691372703) (lf 106115691372703)) (node (lf 6510321693) (lf 1130514567211335702) (lf 6510321693) (lf 6510321693)) (node (lf 3391773) (lf 972854491231846412) (lf 3391773) (lf 3391773))) (node (node (lf 6510092321) (lf 1116978477548650524) (lf 6510092321) (lf 6510092321)) (node (lf 56630687883331) (lf 918844282260521032) (lf 56630687883331) (lf 56630687883331)) (node (lf 15839568098) (lf 1130514568553513002) (lf 15839568098) (lf 15839568098)) (node (lf 3473755) (lf 9932767252) (lf 3473755) (lf 3473755)))) (node (node (node (lf 139273) (lf 100064886734902) (lf 91270202834976) (lf 139273)) (node (lf 3288719403) (lf 94565114265644) (lf 3288719403) (lf 3288719403)) (node (lf 6375989323) (lf 117654858448982) (lf 6375989323) (lf 6375989323)) (node (lf 140753663525040) (lf 9932275720) (lf 140753663525040) (lf 140753663525040))) (node (node (lf 1812127763) (lf 1008923973335646294) (lf 891813892429758502) (lf 1812127763)) (node (lf 11437512784544503578646) (lf 123157516910646) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 8191327264458147414166) (lf 138003205521416) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2056429) (lf 108857020432392) (lf 2056429) (lf 2056429))) (node (node (lf 18143888236557) (lf 85767947239452) (lf 891820483728162884) (lf 18143888236557)) (node (lf 106115691323553) (lf 868410) (lf 106115691323553) (lf 106115691323553)) (node (lf 123710025162911) (lf 1130514567479771162) (lf 123710025162911) (lf 123710025162911)) (node (lf 3359031) (lf 7305703363693911605260) (lf 3359031) (lf 3359031))) (node (node (lf 2886000675) (lf 819749694074175532) (lf 2886000675) (lf 2886000675)) (node (lf 8486466157489772093574) (lf 125357748158536) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 131407143297191) (lf 972874284790382640) (lf 131407143297191) (lf 131407143297191)) (node (lf 3359079) (lf 972859988789985302) (lf 3359079) (lf 3359079)))) (node (node (node (lf 81000833945388945089052676) (lf 9060433978) (lf 108862389141536) (lf 81000833945388945089052676)) (node (lf 16040452267) (lf 1080958476085968940) (lf 16040452267) (lf 16040452267)) (node (lf 62127843418185) (lf 15301640282) (lf 62127843418185) (lf 62127843418185)) (node (lf 2056403) (lf 792721498568917000) (lf 2056403) (lf 2056403))) (node (node (lf 5704425477) (lf 15033491552) (lf 7010555475006696325162) (lf 5704425477)) (node (lf 9076626847213796245654) (lf 1035933474257109050) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6510288981) (lf 1130511268005314572) (lf 6510288981) (lf 6510288981)) (node (lf 3219847) (lf 6272559594774731063308) (lf 3219847) (lf 3219847))) (node (node (lf 990879889489084564) (lf 9150449837458353291292) (lf 122059079008326) (lf 990879889489084564)) (node (lf 13624713411) (lf 8855355995265201438784) (lf 13624713411) (lf 13624713411)) (node (lf 123710025212121) (lf 1130525562998865952) (lf 123710025212121) (lf 123710025212121)) (node (lf 3547567) (lf 5903633724897170210836) (lf 3547567) (lf 3547567))) (node (node (lf 88859811120685952352403462) (lf 94564040261676) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 118760746303684) (lf 117661435084876) (lf 118760746303684) (lf 118760746303684)) (node (lf 1941613) (lf 1130522266477199422) (lf 1941613) (lf 1941613)) (node (lf 3473779) (lf 12349259798) (lf 3473779) (lf 3473779)))))) (node (node (node (node (node (lf 548871) (lf 3408249) (lf 7453367393773962166294) (lf 548871)) (node (lf 1035923583015338118) (lf 1116987273641410604) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1663051) (lf 8855446073854818779212) (lf 1663051) (lf 1663051)) (node (lf 7584194661) (lf 1130512371275055172) (lf 7584194661) (lf 7584194661))) (node (node (lf 95118293049477) (lf 131950724382778) (lf 130852622024736) (lf 95118293049477)) (node (lf 4362477615) (lf 864791188308705334) (lf 4362477615) (lf 4362477615)) (node (lf 101553310987325458780586000) (lf 868442) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1126035161941164210) (lf 999887084514967560) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 3691175955) (lf 15301640203) (lf 7231979454286396899370) (lf 3691175955)) (node (lf 16711688377) (lf 963880277192015930) (lf 16711688377) (lf 16711688377)) (node (lf 6510288969) (lf 1130534357749841932) (lf 6510288969) (lf 6510288969)) (node (lf 3350935) (lf 81373255860236) (lf 3350935) (lf 3350935))) (node (node (lf 2214846491) (lf 8265042150715703230492) (lf 14898937936) (lf 2214846491)) (node (lf 15235342531) (lf 1035933474257272896) (lf 15235342531) (lf 15235342531)) (node (lf 1153045214564942040) (lf 138000520839204) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3227975) (lf 693635708891643924) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1204363) (lf 1105931) (lf 7010483408616565243930) (lf 1204363)) (node (lf 90067113590792198824411146) (lf 8412616112101741101100) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 44535388921869) (lf 1008923970718318676) (lf 44535388921869) (lf 44535388921869)) (node (lf 62129856929839) (lf 138003608223824) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 1302667) (lf 963880280480464968) (lf 999895880608120868) (lf 1302667)) (node (lf 132504104607889) (lf 8412580088802280210486) (lf 132504104607889) (lf 132504104607889)) (node (lf 48933972254741) (lf 131956831289446) (lf 48933972254741) (lf 48933972254741)) (node (lf 16577650871) (lf 999890383049900040) (lf 16577650871) (lf 16577650871))) (node (node (lf 5972877321) (lf 7084324429206577840156) (lf 111062486171696) (lf 5972877321)) (node (lf 4362575901) (lf 7114227770) (lf 4362575901) (lf 4362575901)) (node (lf 50033349713947) (lf 1130491477466808342) (lf 50033349713947) (lf 50033349713947)) (node (lf 3162391) (lf 7231817308207136849932) (lf 3162391) (lf 3162391))) (node (node (lf 12819095703) (lf 1008892084881096732) (lf 12819095703) (lf 12819095703)) (node (lf 125907840344261) (lf 1026926275271098432) (lf 125907840344261) (lf 125907840344261)) (node (lf 15504007363) (lf 1130514568285077542) (lf 15504007363) (lf 15504007363)) (node (lf 3391829) (lf 828755799856988180) (lf 3391829) (lf 3391829)))) (node (node (node (lf 13221666949) (lf 864785695783780396) (lf 12349292570) (lf 13221666949)) (node (lf 90673421238059478307602444) (lf 1026915279752036396) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 990904631520952460) (lf 1117018059967332436) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1657386792662171728) (lf 891789696731021320) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 5435957257) (lf 117656804573268) (lf 14496235556) (lf 5435957257)) (node (lf 12349489300) (lf 1116992771199762486) (lf 12349489300) (lf 12349489300)) (node (lf 119311441748119) (lf 87969184874504) (lf 119311441748119) (lf 119311441748119)) (node (lf 1007723) (lf 882809985133166600) (lf 1007723) (lf 1007723))) (node (node (lf 85231410240267290920763402) (lf 819740900128636956) (lf 15973417070) (lf 85231410240267290920763402)) (node (lf 1581121) (lf 1035951066443415610) (lf 1581121) (lf 1581121)) (node (lf 15101304989) (lf 1130534358420930582) (lf 15101304989) (lf 15101304989)) (node (lf 3227943) (lf 828755799320117260) (lf 3227943) (lf 3227943))) (node (node (lf 106113677893777) (lf 123155772080156) (lf 106113677893777) (lf 106113677893777)) (node (lf 98531217821735768159698950) (lf 1026930672914825288) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 61029808365639) (lf 1130534359763107882) (lf 61029808365639) (lf 61029808365639)) (node (lf 3375457) (lf 7010456384819777716246) (lf 3375457) (lf 3375457)))) (node (node (node (lf 352267) (lf 100064886947894) (lf 972878685319921696) (lf 352267)) (node (lf 4228243499) (lf 8486511174787770613804) (lf 4228243499) (lf 4228243499)) (node (lf 13893198023) (lf 123159664394326) (lf 13893198023) (lf 13893198023)) (node (lf 1007715) (lf 101165136265224) (lf 1007715) (lf 1007715))) (node (node (lf 12013707411) (lf 14362435670) (lf 107763280150566) (lf 12013707411)) (node (lf 101717107957911) (lf 126456051843126) (lf 101717107957911) (lf 101717107957911)) (node (lf 1777753) (lf 1130484879725854732) (lf 1777753) (lf 1777753)) (node (lf 140754267504860) (lf 13556596744) (lf 140754267504860) (lf 140754267504860))) (node (node (lf 85837127663781805736280076) (lf 1080949679992553500) (lf 972885277557784644) (lf 85837127663781805736280076)) (node (lf 1153027620231119024) (lf 900825484228100160) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1008928926440472734) (lf 137999446999072) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3391803) (lf 12349177868) (lf 3391803) (lf 3391803))) (node (node (lf 12013854883) (lf 8264961094718503436332) (lf 12013854883) (lf 12013854883)) (node (lf 40136939708425) (lf 131954818023496) (lf 40136939708425) (lf 40136939708425)) (node (lf 1108012517094375590) (lf 138001461477438) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3457387) (lf 7969741119849947774998) (lf 3457387) (lf 3457387))))) (node (node (node (node (lf 548883) (lf 3506553) (lf 8191246163922941165590) (lf 548883)) (node (lf 3288653861) (lf 864785692092792876) (lf 3288653861) (lf 3288653861)) (node (lf 99739700883462732043010058) (lf 8855464088253328293964) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7315693613) (lf 1130534361507938372) (lf 7315693613) (lf 7315693613))) (node (node (lf 7526974222789667537028) (lf 900825487650652224) (lf 891803990382395428) (lf 7526974222789667537028)) (node (lf 7583703085) (lf 100061598400566) (lf 7583703085) (lf 7583703085)) (node (lf 1728595) (lf 125359358771296) (lf 1728595) (lf 1728595)) (node (lf 2023543) (lf 12348325896) (lf 2023543) (lf 2023543))) (node (node (lf 118209782145171) (lf 131950724382826) (lf 130853293113386) (lf 118209782145171)) (node (lf 33539064422427) (lf 13422362682) (lf 33539064422427) (lf 33539064422427)) (node (lf 136904298930391) (lf 1130496974890811412) (lf 136904298930391) (lf 136904298930391)) (node (lf 3383707) (lf 6272568601973985820684) (lf 3383707) (lf 3383707))) (node (node (lf 4228112411) (lf 109961632350236) (lf 4228112411) (lf 4228112411)) (node (lf 1613893) (lf 12885590080) (lf 1613893) (lf 1613893)) (node (lf 1153045214564909216) (lf 138001997414436) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3490121) (lf 7453178241490100633620) (lf 3490121) (lf 3490121)))) (node (node (node (lf 1597587) (lf 918820095219302428) (lf 7231871359099246788634) (lf 1597587)) (node (lf 783720904639398026) (lf 109962706092076) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 44535388872717) (lf 14362001492) (lf 44535388872717) (lf 44535388872717)) (node (lf 13503521126143398363182) (lf 1130534362850115672) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 1433735) (lf 13422878792) (lf 12348686372) (lf 1433735)) (node (lf 1080969475564880016) (lf 918834385179476022) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 102762974726246480931749908) (lf 16643981418) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 206716307161204) (lf 101166881308680) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 5972959241) (lf 774704903854850076) (lf 130853695766576) (lf 5972959241)) (node (lf 35738356244527) (lf 117653784674362) (lf 35738356244527) (lf 35738356244527)) (node (lf 1810525) (lf 792716006044074006) (lf 1810525) (lf 1810525)) (node (lf 3408153) (lf 6125039685380314759180) (lf 3408153) (lf 3408153))) (node (node (lf 1318945) (lf 10469670940) (lf 1318945) (lf 1318945)) (node (lf 918844288368394372) (lf 12885770304) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 59930162274341) (lf 16845684774) (lf 59930162274341) (lf 59930162274341)) (node (lf 3539285) (lf 7969849205141493235732) (lf 3539285) (lf 3539285)))) (node (node (node (lf 188423) (lf 94564040146951) (lf 7969903251635556663322) (lf 188423)) (node (lf 130304007577741) (lf 1116987273641623596) (lf 130304007577741) (lf 130304007577741)) (node (lf 1062970472097415308) (lf 15435874388) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 132507192107185) (lf 675621309442588680) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 10805715085) (lf 125353654517844) (lf 7453250308979743342630) (lf 10805715085)) (node (lf 34638307680295) (lf 117659958689846) (lf 34638307680295) (lf 34638307680295)) (node (lf 135804250415303) (lf 138000118136840) (lf 135804250415303) (lf 135804250415303)) (node (lf 1007709) (lf 1071961172301299720) (lf 1007709) (lf 1007709))) (node (node (lf 87421711769747) (lf 9150404801462079504412) (lf 111063425695806) (lf 87421711769747)) (node (lf 1441187619047702576) (lf 125351439925306) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 53332690034775) (lf 765696606900404250) (lf 53332690034775) (lf 53332690034775)) (node (lf 3457321) (lf 7453250294686092181516) (lf 3457321) (lf 3457321))) (node (node (lf 864779649745649808) (lf 126454307012636) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 127007486189767) (lf 117661166649416) (lf 127007486189767) (lf 127007486189767)) (node (lf 13208400242012121219110) (lf 855780694075883568) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3514795) (lf 7010483406417541988374) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1400971) (lf 1008906381418037302) (lf 8191210140623480274976) (lf 1400971)) (node (lf 7449600047) (lf 123156845821996) (lf 7449600047) (lf 7449600047)) (node (lf 16040714439) (lf 1117010363385987158) (lf 16040714439) (lf 16040714439)) (node (lf 679987) (lf 10066509832) (lf 679987) (lf 679987))) (node (node (lf 14161207443) (lf 136348502523994) (lf 111061815083046) (lf 14161207443)) (node (lf 135802102669479) (lf 131953610063926) (lf 135802102669479) (lf 135802102669479)) (node (lf 5973401685) (lf 137998104821772) (lf 5973401685) (lf 5973401685)) (node (lf 17248952545) (lf 999917870841004040) (lf 17248952545) (lf 17248952545))) (node (node (lf 88521223397517) (lf 7527136358968959959068) (lf 122058944790596) (lf 88521223397517)) (node (lf 1597507) (lf 8412616123096857378880) (lf 1597507) (lf 1597507)) (node (lf 53332690018385) (lf 138001058627616) (lf 53332690018385) (lf 53332690018385)) (node (lf 3350935) (lf 7453376395475658784780) (lf 3350935) (lf 3350935))) (node (node (lf 1017911383730471075) (lf 8855256905078282829868) (lf 1017911383730471075) (lf 1017911383730471075)) (node (lf 48933703852101) (lf 1035940071327039564) (lf 48933703852101) (lf 48933703852101)) (node (lf 61030211084331) (lf 138003608961118) (lf 61030211084331) (lf 61030211084331)) (node (lf 3375473) (lf 8191120063133374562326) (lf 3375473) (lf 3375473))))) (node (node (node (node (lf 1138821) (lf 3375485) (lf 10066984982) (lf 1138821)) (node (lf 162730942447652) (lf 8486367059599694495788) (lf 162730942447652) (lf 162730942447652)) (node (lf 113263389532354) (lf 9150621000632472748108) (lf 113263389532354) (lf 113263389532354)) (node (lf 16175177901) (lf 16845946950) (lf 16175177901) (lf 16175177901))) (node (node (lf 253969) (lf 963875882433953856) (lf 855777391849848868) (lf 253969)) (node (lf 62126769446929) (lf 1080963973643714614) (lf 62126769446929) (lf 62126769446929)) (node (lf 6107619411) (lf 131956428636256) (lf 6107619411) (lf 6107619411)) (node (lf 7986798679) (lf 122052099211272) (lf 7986798679) (lf 7986798679))) (node (node (lf 963870385950048390) (lf 16107233392) (lf 855780691592855600) (lf 963870385950048390)) (node (lf 32439015923739) (lf 112157300195386) (lf 32439015923739) (lf 32439015923739)) (node (lf 136354476007638) (lf 1130507970007253012) (lf 136354476007638) (lf 136354476007638)) (node (lf 3293453) (lf 82472767504396) (lf 3293453) (lf 3293453))) (node (node (lf 6375858207) (lf 8265060165114212745244) (lf 6375858207) (lf 6375858207)) (node (lf 55530505183301) (lf 9150548936441364922432) (lf 55530505183301) (lf 55530505183301)) (node (lf 7181475939) (lf 2056228) (lf 7181475939) (lf 7181475939)) (node (lf 3260747) (lf 7010483405318030360596) (lf 3260747) (lf 3260747)))) (node (node (node (lf 2483101701) (lf 1080949681804935196) (lf 7231889373497756303386) (lf 2483101701)) (node (lf 1417261) (lf 8486421102795223040044) (lf 1417261) (lf 1417261)) (node (lf 100344827939109294114947084) (lf 136347495645268) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 131957436235982) (lf 666609712007053320) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 1695919) (lf 112159514902604) (lf 1071961172301299748) (lf 1695919)) (node (lf 3959840787) (lf 918834386655871030) (lf 3959840787) (lf 3959840787)) (node (lf 52232641470487) (lf 137999850315814) (lf 52232641470487) (lf 52232641470487)) (node (lf 136905775325369) (lf 999895880608120840) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1261056276323008520) (lf 8855211860285916020764) (lf 108863999836230) (lf 1261056276323008520)) (node (lf 11732417495893667069982) (lf 123151745499194) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 6241869853) (lf 1130511268676403222) (lf 6241869853) (lf 6241869853)) (node (lf 3195163) (lf 792710503452672012) (lf 3195163) (lf 3195163))) (node (node (lf 53330676293661) (lf 1008892084881145884) (lf 53330676293661) (lf 53330676293661)) (node (lf 1026932878649892996) (lf 918844280784126024) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 107598678076771388835266596) (lf 1130507971483648042) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3359067) (lf 7969885233938512265236) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1368199) (lf 11543830572) (lf 10737713184) (lf 1368199)) (node (lf 129753983303820) (lf 117659287601196) (lf 129753983303820) (lf 129753983303820)) (node (lf 6376005711) (lf 1117024657037197396) (lf 6376005711) (lf 6376005711)) (node (lf 132507124990128) (lf 855765297221763080) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 1204243) (lf 688139) (lf 7969786164642314584102) (lf 1204243)) (node (lf 65425170161687) (lf 8412724203990356328502) (lf 65425170161687) (lf 65425170161687)) (node (lf 135804653068487) (lf 138001997414408) (lf 135804653068487) (lf 135804653068487)) (node (lf 761917) (lf 972885277557686280) (lf 761917) (lf 761917))) (node (node (lf 86871821664394) (lf 918820090991296540) (lf 8781623061066245931070) (lf 86871821664394)) (node (lf 106115691389105) (lf 1117019159478976570) (lf 106115691389105) (lf 106115691389105)) (node (lf 12913153249393756454942) (lf 1130507970409906202) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3457325) (lf 93467883945996) (lf 3457325) (lf 3457325))) (node (node (lf 1008911880453062800) (lf 9150666010240467468316) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 7896134315035445444742) (lf 123158724870216) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 127008828350631) (lf 1130514568956166192) (lf 127008828350631) (lf 127008828350631)) (node (lf 3457381) (lf 747680004066017302) (lf 3457381) (lf 3457381)))) (node (node (node (lf 42333143932933) (lf 12214919222) (lf 107762877497376) (lf 42333143932933)) (node (lf 16040468655) (lf 1035922479409578028) (lf 16040468655) (lf 16040468655)) (node (lf 62127843434569) (lf 136353804124246) (lf 62127843434569) (lf 62127843434569)) (node (lf 2023635) (lf 909811792090447880) (lf 2023635) (lf 2023635))) (node (node (lf 1220629) (lf 1138778) (lf 118758396592166) (lf 1220629)) (node (lf 7010591510958326464662) (lf 105558753935418) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8120901719) (lf 1130500272888872972) (lf 8120901719) (lf 8120901719)) (node (lf 3162371) (lf 5534689831825006821388) (lf 3162371) (lf 3162371))) (node (node (lf 121506840682645) (lf 8412580074508629049372) (lf 999907975236288582) (lf 121506840682645)) (node (lf 5570617411) (lf 918839882737614912) (lf 5570617411) (lf 5570617411)) (node (lf 12986944728738600517712) (lf 1130514567882424352) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3473729) (lf 8781559983183671934988) (lf 3473729) (lf 3473729))) (node (node (lf 1368103) (lf 918828887084318764) (lf 1368103) (lf 1368103)) (node (lf 12101460469257547055112) (lf 13690896460) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 109412288176133265261609034) (lf 1130512370872401982) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3359091) (lf 96767089967126) (lf 3359091) (lf 3359091))))) (node (node (node (node (lf 1138823) (lf 3473789) (lf 720660605190799386) (lf 1138823)) (node (lf 1400875) (lf 105564659515436) (lf 1400875) (lf 1400875)) (node (lf 112163810721930) (lf 13691076684) (lf 112163810721930) (lf 112163810721930)) (node (lf 1080994217999302828) (lf 1130525565817438282) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 1187975) (lf 12885426187) (lf 855780690384781348) (lf 1187975)) (node (lf 132504104607919) (lf 7527136373262611120182) (lf 132504104607919) (lf 132504104607919)) (node (lf 14430134467) (lf 15301689444) (lf 14430134467) (lf 14430134467)) (node (lf 16712130775) (lf 855775192826560520) (lf 16712130775) (lf 16712130775))) (node (node (lf 1543675913) (lf 16643981323) (lf 107763951239216) (lf 1543675913)) (node (lf 4362575931) (lf 117653516222522) (lf 4362575931) (lf 4362575931)) (node (lf 51133398278171) (lf 137998642053140) (lf 51133398278171) (lf 51133398278171)) (node (lf 3244303) (lf 6272586616372495335436) (lf 3244303) (lf 3244303))) (node (node (lf 14966595743) (lf 9150503880653881835548) (lf 14966595743) (lf 14966595743)) (node (lf 97926090784102505085681668) (lf 8412724209487914467392) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7181459491) (lf 138001058676774) (lf 7181459491) (lf 7181459491)) (node (lf 3244369) (lf 891794094777729044) (lf 3244369) (lf 3244369)))) (node (node (node (lf 4630683653) (lf 10470121500) (lf 7969759136447480545306) (lf 4630683653)) (node (lf 59926403964941) (lf 112161729380396) (lf 59926403964941) (lf 59926403964941)) (node (lf 130305886871693) (lf 1117015860944044116) (lf 130305886871693) (lf 130305886871693)) (node (lf 131407076245678) (lf 747674506507681800) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 2214731789) (lf 13690830855) (lf 13288128548) (lf 2214731789)) (node (lf 12282388643) (lf 1008906378532257846) (lf 12282388643) (lf 12282388643)) (node (lf 103367511432038939215151126) (lf 138002266234954) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1153058410315055288) (lf 108863999754248) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 50029725442067) (lf 7084369465202851627036) (lf 122058139484240) (lf 50029725442067)) (node (lf 105565935550638) (lf 131948912263226) (lf 105565935550638) (lf 105565935550638)) (node (lf 6241820749) (lf 137998776270870) (lf 6241820749) (lf 6241820749)) (node (lf 3440925) (lf 9395535884) (lf 3440925) (lf 3440925))) (node (node (lf 53330676293649) (lf 10469720092) (lf 53330676293649) (lf 53330676293649)) (node (lf 56630687948871) (lf 9150503904843137646664) (lf 56630687948871) (lf 56630687948871)) (node (lf 15369781444) (lf 138000118448170) (lf 15369781444) (lf 15369781444)) (node (lf 3490139) (lf 118757188632596) (lf 3490139) (lf 3490139)))) (node (node (node (lf 4899086345) (lf 864791193073483830) (lf 7969759139746015428640) (lf 4899086345)) (node (lf 3288719399) (lf 1080958476085837868) (lf 3288719399) (lf 3288719399)) (node (lf 7449731147) (lf 1080981565830021206) (lf 7449731147) (lf 7449731147)) (node (lf 1007735) (lf 693636807732150280) (lf 1007735) (lf 1007735))) (node (node (lf 5570224147) (lf 1008923970718318603) (lf 101166210482214) (lf 5570224147)) (node (lf 11437512780695877238806) (lf 1026920777712959542) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 9076798002144061571222) (lf 138003608223752) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2056413) (lf 972886377069330440) (lf 2056413) (lf 2056413))) (node (node (lf 15944730714125) (lf 1008892084880883740) (lf 7969885260326791331908) (lf 15944730714125)) (node (lf 106115288670369) (lf 1117024657037197370) (lf 106115288670369) (lf 106115288670369)) (node (lf 123160269340878) (lf 137999044706330) (lf 123160269340878) (lf 123160269340878)) (node (lf 3408183) (lf 7453277316283856453644) (lf 3408183) (lf 3408183))) (node (node (lf 6644097059) (lf 7084369473998944649260) (lf 6644097059) (lf 6644097059)) (node (lf 8486466157489704943750) (lf 126457259802696) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 135805189808295) (lf 1130522265537675312) (lf 135805189808295) (lf 135805189808295)) (node (lf 3408231) (lf 10066624534) (lf 3408231) (lf 3408231)))) (node (node (node (lf 81000834017446539126980612) (lf 9328869434) (lf 999887084515360800) (lf 81000834017446539126980612)) (node (lf 12819226791) (lf 11543593004) (lf 12819226791) (lf 12819226791)) (node (lf 62128917192781) (lf 1080990361923141722) (lf 62128917192781) (lf 62128917192781)) (node (lf 2056371) (lf 101165807435784) (lf 2056371) (lf 2056371))) (node (node (lf 10537312403) (lf 15033171979) (lf 7969786166841337839658) (lf 10537312403)) (node (lf 9076653869361651826838) (lf 105560230330426) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 66526426865737) (lf 1130512367516958732) (lf 66526426865737) (lf 66526426865737)) (node (lf 3252619) (lf 7010429357724455305228) (lf 3252619) (lf 3252619))) (node (node (lf 990879889489084556) (lf 105563585773596) (lf 999910174259544138) (lf 990879889489084556)) (node (lf 14161584323) (lf 112163071557696) (lf 14161584323) (lf 14161584323)) (node (lf 141302345490649) (lf 16845635616) (lf 141302345490649) (lf 141302345490649)) (node (lf 3178821) (lf 6124994653782087483412) (lf 3178821) (lf 3178821))) (node (node (lf 100617059360931) (lf 1026915279751823404) (lf 100617059360931) (lf 100617059360931)) (node (lf 118760746303684) (lf 1008918473160212556) (lf 118760746303684) (lf 118760746303684)) (node (lf 7584194667) (lf 1130525565012131902) (lf 7584194667) (lf 7584194667)) (node (lf 3506547) (lf 7969849206241004863510) (lf 3506547) (lf 3506547)))))) (node (node (node (node (node (lf 155659) (lf 3424633) (lf 882787995705966614) (lf 155659)) (node (lf 1035927981061849222) (lf 11543199788) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 50032947060803) (lf 123158993305676) (lf 50032947060803) (lf 50032947060803)) (node (lf 7584194637) (lf 138001863278660) (lf 7584194637) (lf 7584194637))) (node (node (lf 112711552835717) (lf 1105978) (lf 765703198936973348) (lf 112711552835717)) (node (lf 7583703087) (lf 918834384642457654) (lf 7583703087) (lf 7583703087)) (node (lf 101553901283135817486237712) (lf 1117024657037197402) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 991349) (lf 10737680392) (lf 991349) (lf 991349))) (node (node (lf 3691241495) (lf 15301959780) (lf 7453340383171314171946) (lf 3691241495)) (node (lf 136352328261814) (lf 109957203165242) (lf 136352328261814) (lf 136352328261814)) (node (lf 8120967257) (lf 1130485979774369812) (lf 8120967257) (lf 8120967257)) (node (lf 3482023) (lf 5682272791614206427148) (lf 3482023) (lf 3482023))) (node (node (lf 2214846487) (lf 8412616103305648078876) (lf 15972810832) (lf 2214846487)) (node (lf 14161633475) (lf 105560230494272) (lf 14161633475) (lf 14161633475)) (node (lf 1013431976714764448) (lf 16845832228) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3260743) (lf 6125012668180596998164) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1335435) (lf 819740903416971292) (lf 765696601867190298) (lf 1335435)) (node (lf 90068884478223274941366282) (lf 8486403088396713525292) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 42336231399437) (lf 1035945568885194836) (lf 42336231399437) (lf 42336231399437)) (node (lf 61030076833871) (lf 2056272) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 1433739) (lf 1008916276754251848) (lf 11811553316) (lf 1433739)) (node (lf 864788446912544912) (lf 8855301946572114755638) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 102762974726248130400632900) (lf 136354877866086) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1117028512710705334) (lf 11140382728) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 2214764553) (lf 7379472334386467536924) (lf 972874282441506864) (lf 2214764553)) (node (lf 4094009373) (lf 131948912214074) (lf 4094009373) (lf 4094009373)) (node (lf 104576584825608357357961290) (lf 137998775910422) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3227927) (lf 7453178237092054122508) (lf 3227927) (lf 3227927))) (node (node (lf 14966579351) (lf 85769021194268) (lf 14966579351) (lf 14966579351)) (node (lf 125907571875973) (lf 8855464081656258527296) (lf 125907571875973) (lf 125907571875973)) (node (lf 15504007331) (lf 137999850012710) (lf 15504007331) (lf 15504007331)) (node (lf 3424597) (lf 96766955749396) (lf 3424597) (lf 3424597)))) (node (node (node (lf 107762072780933) (lf 900814492534374444) (lf 8191210137324945391642) (lf 107762072780933)) (node (lf 97318390292621) (lf 1035922479140995116) (lf 97318390292621) (lf 97318390292621)) (node (lf 1062962225558880396) (lf 15301640276) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1657386792662171696) (lf 909804095508938760) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 3288604689) (lf 9328869460) (lf 14898937892) (lf 3288604689)) (node (lf 1458324) (lf 12214501430) (lf 1458324) (lf 1458324)) (node (lf 122610110881991) (lf 137999446966280) (lf 122610110881991) (lf 122610110881991)) (node (lf 1007707) (lf 104458973855752) (lf 1007707) (lf 1007707))) (node (node (lf 85232590831888008332066826) (lf 8264961085922410414108) (lf 107764890763326) (lf 85232590831888008332066826)) (node (lf 35738356260913) (lf 123152416636986) (lf 35738356260913) (lf 35738356260913)) (node (lf 14832738461) (lf 1130491477735243802) (lf 14832738461) (lf 14832738461)) (node (lf 3260711) (lf 7010528436916257636364) (lf 3260711) (lf 3260711))) (node (node (lf 123705863938193) (lf 125354795368476) (lf 123705863938193) (lf 123705863938193)) (node (lf 118210990497987) (lf 1117002666804412488) (lf 118210990497987) (lf 118210990497987)) (node (lf 65428391780423) (lf 101166881873968) (lf 65428391780423) (lf 65428391780423)) (node (lf 3408225) (lf 8191048005539336503318) (lf 3408225) (lf 3408225)))) (node (node (node (lf 614411) (lf 100064618561590) (lf 12349341728) (lf 614411)) (node (lf 7449468971) (lf 1008900881645305900) (lf 7449468971) (lf 7449468971)) (node (lf 14966972619) (lf 125358687682646) (lf 14966972619) (lf 14966972619)) (node (lf 1007699) (lf 855766396733407240) (lf 1007699) (lf 1007699))) (node (node (lf 14161191059) (lf 123154631229530) (lf 891803991053746214) (lf 14161191059)) (node (lf 105015777091751) (lf 1080963973644107830) (lf 105015777091751) (lf 105015777091751)) (node (lf 53332287348821) (lf 1130485979237498892) (lf 53332287348821) (lf 53332287348821)) (node (lf 17249018097) (lf 118753162035208) (lf 17249018097) (lf 17249018097))) (node (node (lf 85837127663780156267462668) (lf 1116978477548388380) (lf 999906875724660804) (lf 85837127663780156267462668)) (node (lf 1153027620231119008) (lf 7896107289032050409536) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 122609909481630) (lf 1130494776672829472) (lf 122609909481630) (lf 122609909481630)) (node (lf 3440955) (lf 7231979437793722482700) (lf 3440955) (lf 3440955))) (node (node (lf 15235080355) (lf 8412535047308448284716) (lf 15235080355) (lf 15235080355)) (node (lf 48933703852103) (lf 136352864600136) (lf 48933703852103) (lf 48933703852103)) (node (lf 1108016365720617126) (lf 138001998348358) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3285391) (lf 8191102048734865047574) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 548899) (lf 3539321) (lf 108861718052886) (lf 548899)) (node (lf 2617548809) (lf 7896071249239915102252) (lf 2617548809) (lf 2617548809)) (node (lf 99740291179273090748661770) (lf 9150611993433217990732) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7315497005) (lf 1130514570432561222) (lf 7315497005) (lf 7315497005))) (node (node (lf 7527046280383705464964) (lf 900825483422728203) (lf 972868784883023908) (lf 7527046280383705464964)) (node (lf 62126769446957) (lf 1008906378532044854) (lf 62126769446957) (lf 62126769446957)) (node (lf 5839167571) (lf 126458870415456) (lf 5839167571) (lf 5839167571)) (node (lf 8121147495) (lf 104457765683208) (lf 8121147495) (lf 8121147495))) (node (node (lf 118209782210711) (lf 1106026) (lf 855785096081817648) (lf 118209782210711)) (node (lf 34638576115755) (lf 112155823800378) (lf 34638576115755) (lf 34638576115755)) (node (lf 136903762043081) (lf 792714906532446228) (lf 136903762043081) (lf 136903762043081)) (node (lf 3178765) (lf 7231799293808627335180) (lf 3178765) (lf 3178765))) (node (node (lf 6375596059) (lf 918820091528314908) (lf 6375596059) (lf 6375596059)) (node (lf 55530505150531) (lf 8265105220901695832128) (lf 55530505150531) (lf 55530505150531)) (node (lf 1153045214430691488) (lf 138002265882660) (lf 1153045214430691488) (lf 1153045214430691488)) (node (lf 3162443) (lf 720657306655916052) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1597603) (lf 963856091224653852) (lf 7453232287984164061210) (lf 1597603)) (node (lf 95669055742090) (lf 918828887621337132) (lf 95669055742090) (lf 95669055742090)) (node (lf 51132727140365) (lf 123151745499220) (lf 51132727140365) (lf 51132727140365)) (node (lf 13503516619794991923246) (lf 16846143582) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1695879) (lf 13422362635) (lf 1507364) (lf 1695879)) (node (lf 1080969475564863632) (lf 918834385582129206) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 102762974726248130400518164) (lf 136355548954736) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1693419988264583256) (lf 891809487940616200) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1261056276323024916) (lf 8412490002516081475612) (lf 972881985465417790) (lf 1261056276323024916)) (node (lf 34638576148527) (lf 1080981565829988410) (lf 34638576148527) (lf 34638576148527)) (node (lf 6510321755) (lf 1130500273559961622) (lf 6510321755) (lf 6510321755)) (node (lf 3490073) (lf 6272613637970259607564) (lf 3490073) (lf 3490073))) (node (node (lf 6509830175) (lf 8855401011470265925660) (lf 6509830175) (lf 6509830175)) (node (lf 8412634141899923931268) (lf 9150666030031676768320) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 13134604257418382426180) (lf 1130534359494672422) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3359063) (lf 104463537258516) (lf 3359063) (lf 3359063)))) (node (node (node (lf 319495) (lf 94567328858156) (lf 10335420442) (lf 319495)) (node (lf 96768634470540) (lf 11543412780) (lf 96768634470540) (lf 96768634470540)) (node (lf 1695823) (lf 131948912394324) (lf 1695823) (lf 1695823)) (node (lf 141303419363505) (lf 693635708220506120) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 11879456909) (lf 9329000532) (lf 828759099599880230) (lf 11879456909)) (node (lf 34638307680279) (lf 1026920777310224438) (lf 34638307680279) (lf 34638307680279)) (node (lf 119311441649815) (lf 138000520839176) (lf 119311441649815) (lf 119311441649815)) (node (lf 1007677) (lf 891820483057057800) (lf 1007677) (lf 1007677))) (node (node (lf 711654513434574986) (lf 100066027552796) (lf 972881979022901310) (lf 711654513434574986)) (node (lf 1441187619047702560) (lf 1080989262411497530) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 53332690034767) (lf 1130496975293464602) (lf 53332690034767) (lf 53332690034767)) (node (lf 3522857) (lf 765688907835981836) (lf 3522857) (lf 3522857))) (node (node (lf 1008894837821505680) (lf 1080949679992946716) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 127008023060679) (lf 1117002666804461640) (lf 127008023060679) (lf 127008023060679)) (node (lf 13208400238163494748198) (lf 1130507971886301232) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3375461) (lf 7969714098252183502870) (lf 3375461) (lf 3375461)))) (node (node (node (lf 1663115) (lf 100064887128118) (lf 104464342564896) (lf 1663115)) (node (lf 11879702699) (lf 1026915280154820652) (lf 11879702699) (lf 11879702699)) (node (lf 16040845519) (lf 14362165334) (lf 16040845519) (lf 16040845519)) (node (lf 111830139851395718072385586) (lf 720660604922314760) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 12013756563) (lf 737287) (lf 972868784883367974) (lf 12013756563)) (node (lf 135802102669463) (lf 136351656640566) (lf 135802102669463) (lf 135802102669463)) (node (lf 66526963769431) (lf 1130494775330652172) (lf 66526963769431) (lf 66526963769431)) (node (lf 17248952513) (lf 14496235528) (lf 17248952513) (lf 17248952513))) (node (node (lf 121506840682651) (lf 864776895999770652) (lf 130855037943876) (lf 121506840682651)) (node (lf 4765294659) (lf 900825485704495168) (lf 4765294659) (lf 4765294659)) (node (lf 53332690018337) (lf 1130507970812559392) (lf 53332690018337) (lf 53332690018337)) (node (lf 3375425) (lf 7969885229540465754124) (lf 3375425) (lf 3375425))) (node (node (lf 6778298403) (lf 100067101294636) (lf 6778298403) (lf 6778298403)) (node (lf 44535120437257) (lf 112157300260940) (lf 44535120437257) (lf 44535120437257)) (node (lf 61030076801099) (lf 2056376) (lf 61030076801099) (lf 61030076801099)) (node (lf 3408241) (lf 828759098526138390) (lf 3408241) (lf 3408241))))) (node (node (node (node (lf 1204357) (lf 3391869) (lf 8191327228716233981974) (lf 1204357)) (node (lf 162730271342600) (lf 864785693569187884) (lf 162730271342600) (lf 162730271342600)) (node (lf 927853687049044106) (lf 126457528238156) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 15906676941) (lf 1130534361642156102) (lf 15906676941) (lf 15906676941))) (node (node (lf 647199) (lf 1035933476740448320) (lf 972870983906312228) (lf 647199)) (node (lf 91882494649641645491191824) (lf 1116992771199549494) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 6107586627) (lf 136354475212896) (lf 6107586627) (lf 6107586627)) (node (lf 7986798647) (lf 294920) (lf 7986798647) (lf 7986798647))) (node (node (lf 963870386419851398) (lf 16107044875) (lf 7969849220534656024624) (lf 963870386419851398)) (node (lf 94905178124558541550665770) (lf 1080976068271767610) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 136354006221000) (lf 1130511268542185492) (lf 136354006221000) (lf 136354006221000)) (node (lf 3326221) (lf 5903651734897633214476) (lf 3326221) (lf 3326221))) (node (node (lf 10805829787) (lf 8412634117704157593628) (lf 10805829787) (lf 10805829787)) (node (lf 55531042054213) (lf 117660629778496) (lf 55531042054213) (lf 55531042054213)) (node (lf 6778806307) (lf 138004682096676) (lf 6778806307) (lf 6778806307)) (node (lf 3391821) (lf 7453205263087864905748) (lf 3391821) (lf 3391821)))) (node (node (node (lf 4630585349) (lf 1116978478555529244) (lf 7305676349792728727578) (lf 4630585349)) (node (lf 26941055131685) (lf 918828889097732140) (lf 26941055131685) (lf 26941055131685)) (node (lf 100344827939109294114897932) (lf 737364) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 131957436235950) (lf 693631310173929480) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 7600842271574581133446) (lf 1008918476045942860) (lf 107757508788260) (lf 7600842271574581133446)) (node (lf 1499315) (lf 112162400469046) (lf 1499315) (lf 1499315)) (node (lf 65427317907527) (lf 138000118751274) (lf 65427317907527) (lf 65427317907527)) (node (lf 141303956054201) (lf 11811553288) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 1269787) (lf 9150359765465805717532) (lf 972886383511928902) (lf 1269787)) (node (lf 11732412989545260630046) (lf 125351037190202) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 6510321749) (lf 1130512368188047382) (lf 6510321749) (lf 6510321749)) (node (lf 3277083) (lf 855760899175383052) (lf 3277083) (lf 3277083))) (node (node (lf 4362346513) (lf 1026906483659063324) (lf 4362346513) (lf 4362346513)) (node (lf 1630279) (lf 8412634141893413404744) (lf 1630279) (lf 1630279)) (node (lf 13134604257418382180388) (lf 1130511270018580522) (lf 13134604257418382180388) (lf 13134604257418382180388)) (node (lf 3391835) (lf 108861583835156) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1630343) (lf 11543085067) (lf 7969741125347505913888) (lf 1630343)) (node (lf 129754184654988) (lf 1008900880974168108) (lf 129754184654988) (lf 129754184654988)) (node (lf 7449747535) (lf 16107044948) (lf 7449747535) (lf 7449747535)) (node (lf 1153054011731837104) (lf 891794094777597960) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 1543675923) (lf 1138772) (lf 96768163708966) (lf 1543675923)) (node (lf 11437260579116744491030) (lf 8486511180285328752694) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 122609976533143) (lf 138002265882632) (lf 122609976533143) (lf 122609976533143)) (node (lf 14020074998952721350716) (lf 999906875724562440) (lf 14020074998952721350716) (lf 14020074998952721350716))) (node (node (lf 1286173) (lf 85767544586268) (lf 122058542137406) (lf 1286173)) (node (lf 106115691389089) (lf 15435874362) (lf 106115691389089) (lf 106115691389089)) (node (lf 12913148743045081579550) (lf 1130511268944838682) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3522861) (lf 7010555458514021908492) (lf 3522861) (lf 3522861))) (node (node (lf 1335331) (lf 131951865233436) (lf 1335331) (lf 1335331)) (node (lf 8486430125394151096454) (lf 1026930673317609544) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 135805726941383) (lf 138000521101360) (lf 135805726941383) (lf 135805726941383)) (node (lf 3506533) (lf 765694402843934742) (lf 3506533) (lf 3506533)))) (node (node (node (lf 42334217805837) (lf 12214255627) (lf 891800692518862880) (lf 42334217805837)) (node (lf 11745452199) (lf 9150620983040286703660) (lf 11745452199) (lf 11745452199)) (node (lf 62128917192783) (lf 1035951066443415642) (lf 62128917192783) (lf 62128917192783)) (node (lf 2023603) (lf 10334978056) (lf 2023603) (lf 2023603))) (node (node (lf 5704425491) (lf 1026943869671735392) (lf 122056931524646) (lf 5704425491)) (node (lf 9076653869361651925158) (lf 963875879145439290) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 53332287332425) (lf 138001058463756) (lf 53332287332425) (lf 53332287332425)) (node (lf 3187075) (lf 666609713080860684) (lf 3187075) (lf 3187075))) (node (node (lf 121506572181645) (lf 864776897476165660) (lf 13288210502) (lf 121506572181645)) (node (lf 6644359235) (lf 8265060184905422045248) (lf 6644359235) (lf 6644359235)) (node (lf 12986944728738600517664) (lf 137999447359520) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3506497) (lf 8781623033578455236620) (lf 3506497) (lf 3506497))) (node (node (lf 3691372583) (lf 94563637608492) (lf 3691372583) (lf 3691372583)) (node (lf 12101460473106039078920) (lf 8412679180088710447180) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 109412288176133265261609002) (lf 1130514569895690302) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3391859) (lf 855785094336987158) (lf 3391859) (lf 3391859))))) (node (node (node (node (lf 1204359) (lf 3506557) (lf 6125039693076896153626) (lf 1204359)) (node (lf 58827831877675) (lf 7527172396562072010796) (lf 58827831877675) (lf 58827831877675)) (node (lf 113263322349706) (lf 9150666036628746534988) (lf 113263322349706) (lf 113263322349706)) (node (lf 1957999) (lf 16845979722) (lf 1957999) (lf 1957999))) (node (node (lf 1302673) (lf 918844280247222283) (lf 891809487940616228) (lf 1302673)) (node (lf 106114751766673) (lf 864791189650931766) (lf 106114751766673) (lf 106114751766673)) (node (lf 14430134419) (lf 131956697071716) (lf 14430134419) (lf 14430134419)) (node (lf 16712130743) (lf 891803990382395400) (lf 16712130743) (lf 16712130743))) (node (node (lf 5972877333) (lf 16644137080) (lf 891809488611885104) (lf 5972877333)) (node (lf 4094124077) (lf 123151745450042) (lf 4094124077) (lf 4094124077)) (node (lf 51133398212635) (lf 1130525562193559572) (lf 51133398212635) (lf 51133398212635)) (node (lf 3260687) (lf 6493947545257412608012) (lf 3260687) (lf 3260687))) (node (node (lf 10671579287) (lf 112160655638556) (lf 10671579287) (lf 10671579287)) (node (lf 112713432342723) (lf 1008911876761583680) (lf 112713432342723) (lf 112713432342723)) (node (lf 15504023779) (lf 1130507971215212582) (lf 15504023779) (lf 15504023779)) (node (lf 3342673) (lf 9932406804) (lf 3342673) (lf 3342673)))) (node (node (node (lf 4630814725) (lf 94567328596012) (lf 93468823470106) (lf 4630814725)) (node (lf 26941055082509) (lf 963864884029325356) (lf 26941055082509) (lf 26941055082509)) (node (lf 121509793800333) (lf 15033172052) (lf 121509793800333) (lf 121509793800333)) (node (lf 1974385) (lf 765688905285599240) (lf 1974385) (lf 1974385))) (node (node (lf 5435957261) (lf 13691314252) (lf 118753162035236) (lf 5435957261)) (node (lf 12282388627) (lf 1026920777310175286) (lf 12282388627) (lf 12282388627)) (node (lf 103367511405016791359471638) (lf 137998104625160) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 136905708208312) (lf 12348686344) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 50031738724379) (lf 7379517370382741323804) (lf 1507408) (lf 50031738724379)) (node (lf 105565935550622) (lf 136347495645242) (lf 105565935550622) (lf 105565935550622)) (node (lf 6241820701) (lf 1130522263792844822) (lf 6241820701) (lf 6241820701)) (node (lf 3490077) (lf 7453232280287582666764) (lf 3490077) (lf 3490077))) (node (node (lf 87046201075363972919820304) (lf 8412724189696705167388) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 98530627489893313900199942) (lf 112163608428616) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 129757741859012) (lf 1130522265135022122) (lf 129757741859012) (lf 129757741859012)) (node (lf 3277151) (lf 5903651740395191353366) (lf 3277151) (lf 3277151)))) (node (node (node (lf 598025) (lf 864791193341919286) (lf 7010555469509138186272) (lf 598025)) (node (lf 4228259887) (lf 1116987273641672748) (lf 4228259887) (lf 4228259887)) (node (lf 6375989319) (lf 1117010363385856086) (lf 6375989319) (lf 6375989319)) (node (lf 974947) (lf 720658405899026440) (lf 974947) (lf 974947))) (node (node (lf 5570256915) (lf 1117010364392734806) (lf 12349390886) (lf 5570256915)) (node (lf 11437512784544503480342) (lf 8855464076158700388406) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 9076770979996205891734) (lf 1007624) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2105581) (lf 999907975236206600) (lf 2105581) (lf 2105581))) (node (node (lf 18143888187405) (lf 1026906483658801180) (lf 8191246189211708604484) (lf 18143888187405)) (node (lf 141300197695665) (lf 16107044922) (lf 141300197695665) (lf 141300197695665)) (node (lf 1008928926440472734) (lf 1130525562596212762) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3424567) (lf 7969786150348663422988) (lf 3424567) (lf 3424567))) (node (node (lf 3422904355) (lf 7527091331768779194412) (lf 3422904355) (lf 3422904355)) (node (lf 1646665) (lf 1117002666804592712) (lf 1646665) (lf 1646665)) (node (lf 1108016365720846534) (lf 1130525564072607792) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3457383) (lf 6272640665065582018582) (lf 3457383) (lf 3457383)))) (node (node (node (lf 81000834017453136398098442) (lf 123154631229498) (lf 10738073632) (lf 81000834017453136398098442)) (node (lf 16040452263) (lf 9150666019036560490540) (lf 16040452263) (lf 16040452263)) (node (lf 62128917192777) (lf 1117019159478976602) (lf 62128917192777) (lf 62128917192777)) (node (lf 1859795) (lf 855771894291628040) (lf 1859795) (lf 1859795))) (node (node (lf 10537312389) (lf 15033524320) (lf 96768432144426) (lf 10537312389)) (node (lf 9076653868811560468630) (lf 1080969471201902650) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 5973385289) (lf 1130514566540247052) (lf 5973385289) (lf 5973385289)) (node (lf 3285391) (lf 7231790286609372577804) (lf 3285391) (lf 3285391))) (node (node (lf 990878240020267148) (lf 7527172387765978988572) (lf 13556645962) (lf 990878240020267148)) (node (lf 15235326147) (lf 963875879145603136) (lf 15235326147) (lf 15235326147)) (node (lf 123710025179297) (lf 1130534359092019232) (lf 123710025179297) (lf 123710025179297)) (node (lf 3227973) (lf 675621313334919188) (lf 3227973) (lf 3227973))) (node (node (lf 127005875298467) (lf 1035922479140782124) (lf 127005875298467) (lf 127005875298467)) (node (lf 13490503876) (lf 1026932871938129996) (lf 13490503876) (lf 13490503876)) (node (lf 7315742821) (lf 12751691838) (lf 7315742821) (lf 7315742821)) (node (lf 3539315) (lf 8191210135125922136086) (lf 3539315) (lf 3539315)))))) (node (node (node (node (node (lf 286731) (lf 3449251) (lf 107762206408726) (lf 286731)) (node (lf 1035927981531652230) (lf 7379562415175108132908) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 58829979623499) (lf 8486529206778466173004) (lf 58829979623499) (lf 58829979623499)) (node (lf 7584194605) (lf 1130522266879852612) (lf 7584194605) (lf 7584194605))) (node (node (lf 112711552966797) (lf 475147) (lf 101166210138148) (lf 112711552966797)) (node (lf 62126769446959) (lf 100061195747382) (lf 62126769446959) (lf 62126769446959)) (node (lf 101553901350691461298487312) (lf 16107044954) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 958565) (lf 93461307228168) (lf 958565) (lf 958565))) (node (node (lf 5838921751) (lf 15436144742) (lf 104465013653546) (lf 5838921751)) (node (lf 34638710399019) (lf 1035937872303685690) (lf 34638710399019) (lf 34638710399019)) (node (lf 8120901705) (lf 1130488178797658132) (lf 8120901705) (lf 8120901705)) (node (lf 3514795) (lf 675616912335618060) (lf 3514795) (lf 3514795))) (node (node (lf 4228128799) (lf 8486403079600620503068) (lf 122060286967896) (lf 4228128799)) (node (lf 15235375299) (lf 1080969471202066496) (lf 15235375299) (lf 15235375299)) (node (lf 9445746397716005191840) (lf 138001460477988) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3342663) (lf 6272586620770541846548) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1597579) (lf 85771235573788) (lf 792718200034066458) (lf 1597579)) (node (lf 90068884532267570048622602) (lf 900814490588217388) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 51132727140421) (lf 1080981565829988436) (lf 51132727140421) (lf 51132727140421)) (node (lf 61030076833839) (lf 138004682096720) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 1695883) (lf 1026930672914726923) (lf 104465953177636) (lf 1695883)) (node (lf 1080969475564880044) (lf 105565330604086) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 102762974726248130400632852) (lf 1117024657037197418) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2039929) (lf 792726996127137800) (lf 2039929) (lf 2039929))) (node (node (lf 5972959253) (lf 7527046286976412385308) (lf 11811815472) (lf 5972959253)) (node (lf 1564735) (lf 136347495596090) (lf 1564735) (lf 1564735)) (node (lf 104576584825608357357961242) (lf 1130494776001740822) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3277079) (lf 7969687071156861091852) (lf 3277079) (lf 3277079))) (node (node (lf 14966841503) (lf 1080949679992766492) (lf 14966841503) (lf 14966841503)) (node (lf 125907840311429) (lf 125357211287616) (lf 125907840311429) (lf 125907840311429)) (node (lf 1035953273856082082) (lf 1130522264866586662) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3473749) (lf 855785094202769428) (lf 3473749) (lf 3473749)))) (node (node (node (lf 1105927) (lf 900814488306286603) (lf 107762474844186) (lf 1105927)) (node (lf 130304007577771) (lf 94565114216492) (lf 130304007577771) (lf 130304007577771)) (node (lf 1062970472097464460) (lf 1080990361923141716) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 1657386792661942320) (lf 76971182751752) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 5436088337) (lf 123154362794068) (lf 15972810788) (lf 5436088337)) (node (lf 1507476) (lf 8486466144289054965814) (lf 1507476) (lf 1507476)) (node (lf 135804653084887) (lf 16844619784) (lf 135804653084887) (lf 135804653084887)) (node (lf 1007675) (lf 972881979022753800) (lf 1007675) (lf 1007675))) (node (node (lf 85232590957989897477251082) (lf 8412535038512355262492) (lf 7969885257028256448574) (lf 85232590957989897477251082)) (node (lf 35738356260897) (lf 1080987063388209210) (lf 35738356260897) (lf 35738356260897)) (node (lf 123160135041180) (lf 137999044345882) (lf 123160135041180) (lf 123160135041180)) (node (lf 3309863) (lf 7231889365801174908940) (lf 3309863) (lf 3309863))) (node (node (lf 123708011454621) (lf 8855473069064303984668) (lf 123708011454621) (lf 123708011454621)) (node (lf 127007083520195) (lf 13422461000) (lf 127007083520195) (lf 127007083520195)) (node (lf 61029808136231) (lf 101166881923120) (lf 61029808136231) (lf 61029808136231)) (node (lf 3440993) (lf 6125039690877872898070) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1155211) (lf 100064886997046) (lf 855771895499833376) (lf 1155211)) (node (lf 4228243495) (lf 8855446056262632734764) (lf 4228243495) (lf 4228243495)) (node (lf 16040714443) (lf 9150621006130030886998) (lf 16040714443) (lf 16040714443)) (node (lf 811091) (lf 972859988789870600) (lf 811091) (lf 811091))) (node (node (lf 10403111059) (lf 9329000538) (lf 7969885243834116915238) (lf 10403111059)) (node (lf 105015777091735) (lf 12214681654) (lf 105015777091735) (lf 105015777091735)) (node (lf 48934106603593) (lf 1130488178260787212) (lf 48934106603593) (lf 48934106603593)) (node (lf 17249018081) (lf 122052099571720) (lf 17249018081) (lf 17249018081))) (node (node (lf 85837127663781805736230924) (lf 10469457948) (lf 13153992772) (lf 85837127663781805736230924)) (node (lf 1153027620231053472) (lf 900825484630753344) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 1843297) (lf 1130496975696117792) (lf 1843297) (lf 1843297)) (node (lf 3506491) (lf 7453340366678639755276) (lf 3506491) (lf 3506491))) (node (node (lf 12013887651) (lf 8486322023603420708908) (lf 12013887651) (lf 12013887651)) (node (lf 44535120453641) (lf 112156226519116) (lf 44535120453641) (lf 44535120453641)) (node (lf 9076870067985174806694) (lf 138002266783818) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3309935) (lf 91269531746326) (lf 3309935) (lf 3309935))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3187075) (lf 909809593470238742) (lf 77978150488493595035746308)) (node (lf 3288653833) (lf 864785692495446060) (lf 3288653833) (lf 3288653833)) (node (lf 99740291233317385855918090) (lf 125358016593996) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 16175177957) (lf 138001997496390) (lf 16175177957) (lf 16175177957))) (node (node (lf 7527046286980976582794) (lf 105562176651328) (lf 11140382756) (lf 7527046286980976582794)) (node (lf 7583834161) (lf 1026920777309962294) (lf 7583834161) (lf 7583834161)) (node (lf 6107603027) (lf 1080987063388291168) (lf 6107603027) (lf 6107603027)) (node (lf 8121147479) (lf 108856349065224) (lf 8121147479) (lf 8121147479))) (node (node (lf 819742003734659206) (lf 868363) (lf 972878686393663536) (lf 819742003734659206)) (node (lf 34638576115739) (lf 1026932871938015290) (lf 34638576115739) (lf 34638576115739)) (node (lf 136904298930377) (lf 1130500273425743892) (lf 136904298930377) (lf 136904298930377)) (node (lf 3195149) (lf 7453160222693544607756) (lf 3195149) (lf 3195149))) (node (node (lf 4228112407) (lf 7896125283639350624284) (lf 4228112407) (lf 4228112407)) (node (lf 55531042021443) (lf 8486466149786613104704) (lf 55531042021443) (lf 55531042021443)) (node (lf 1859683) (lf 16844980260) (lf 1859683) (lf 1859683)) (node (lf 3195211) (lf 6125039689778361270292) (lf 3195211) (lf 3195211)))) (node (node (node (lf 7158066364012550996100) (lf 1026906486276390940) (lf 6494019610548032061466) (lf 7158066364012550996100)) (node (lf 94569476931722) (lf 918828888023990316) (lf 94569476931722) (lf 94569476931722)) (node (lf 51132458639373) (lf 7114276948) (lf 51132458639373) (lf 51132458639373)) (node (lf 132507192058063) (lf 1130534363252768862) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1433759) (lf 13422911560) (lf 882809985133166628) (lf 1433759)) (node (lf 1466419) (lf 8265060179407863906358) (lf 1466419) (lf 1466419)) (node (lf 1761367) (lf 137999045009434) (lf 1761367) (lf 1761367)) (node (lf 206716307144792) (lf 96762392346632) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 1261056275651919880) (lf 8486276978811053899804) (lf 999903583229689918) (lf 1261056275651919880)) (node (lf 96111964126363120197550110) (lf 1117010363385823290) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 6241869909) (lf 138001058545686) (lf 6241869909) (lf 6241869909)) (node (lf 3522841) (lf 7010483400919983849484) (lf 3522841) (lf 3522841))) (node (node (lf 4362346525) (lf 9150548916650155622428) (lf 4362346525) (lf 4362346525)) (node (lf 1026930679425286276) (lf 131954281152576) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 13134604257418382426148) (lf 1130500274902138922) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3408215) (lf 7453367392674450538516) (lf 3408215) (lf 3408215)))) (node (node (node (lf 581639) (lf 1035922479140667399) (lf 101165807468576) (lf 581639)) (node (lf 129754184655018) (lf 963864884297777196) (lf 129754184655018) (lf 129754184655018)) (node (lf 5436465227) (lf 136347495776340) (lf 5436465227) (lf 5436465227)) (node (lf 140753663541484) (lf 720657306387382280) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 11879587985) (lf 136348502523988) (lf 7305703377987562766374) (lf 11879587985)) (node (lf 34638307581975) (lf 1080963973643976758) (lf 34638307581975) (lf 34638307581975)) (node (lf 122609976631495) (lf 16845832200) (lf 122609976631495) (lf 122609976631495)) (node (lf 893021) (lf 909834881834975240) (lf 893021) (lf 893021))) (node (node (lf 86871888846986) (lf 864776894657544220) (lf 12751339582) (lf 86871888846986)) (node (lf 1441187619047604256) (lf 15301640250) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 52232909938767) (lf 1130500273828397082) (lf 52232909938767) (lf 52232909938767)) (node (lf 3195179) (lf 7969759128750899150860) (lf 3195179) (lf 3195179))) (node (node (lf 1008911880453079196) (lf 1116978477548781596) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 127008023044291) (lf 13422510152) (lf 127008023044291) (lf 127008023044291)) (node (lf 131407143526599) (lf 1130511270421233712) (lf 131407143526599) (lf 131407143526599)) (node (lf 3391845) (lf 8191075027137100775446) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1155085) (lf 1080963975456096310) (lf 7305793446681575456800) (lf 1155085)) (node (lf 11879702695) (lf 8855464070661142249516) (lf 11879702695) (lf 11879702695)) (node (lf 1071978770998051014) (lf 9150666042126304673878) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 2056439) (lf 765696601867108360) (lf 2056439) (lf 2056439))) (node (node (lf 14161240211) (lf 1106010) (lf 11140726822) (lf 14161240211)) (node (lf 105015642742935) (lf 900825483422728250) (lf 105015642742935) (lf 105015642742935)) (node (lf 6510288983) (lf 765688910721662988) (lf 6510288983) (lf 6510288983)) (node (lf 17248821441) (lf 14898937864) (lf 17248821441) (lf 17248821441))) (node (node (lf 86322065875085) (lf 7896071240443822080028) (lf 111063962566726) (lf 86322065875085)) (node (lf 5570601027) (lf 9150485886046581620800) (lf 5570601027) (lf 5570601027)) (node (lf 53332689952801) (lf 1130511269347491872) (lf 53332689952801) (lf 53332689952801)) (node (lf 3408193) (lf 7969903243938975268876) (lf 3408193) (lf 3408193))) (node (node (lf 6778363941) (lf 864785690750566444) (lf 6778363941) (lf 6778363941)) (node (lf 48933166948361) (lf 1080976068271833164) (lf 48933166948361) (lf 48933166948361)) (node (lf 61030076801067) (lf 138004682702958) (lf 61030076801067) (lf 61030076801067)) (node (lf 3457393) (lf 7010555464011580047382) (lf 3457393) (lf 3457393))))) (node (node (node (node (lf 1335429) (lf 3416479) (lf 118757322850326) (lf 1335429)) (node (lf 162730942447624) (lf 8855301941074556616748) (lf 162730942447624) (lf 162730942447624)) (node (lf 927853687049044106) (lf 1080976068272013388) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 15906676909) (lf 138002265931850) (lf 15906676909) (lf 15906676909))) (node (node (lf 81605370723245044590002182) (lf 1080969473014235200) (lf 11408850980) (lf 81605370723245044590002182)) (node (lf 106114751783085) (lf 12214288438) (lf 106114751783085) (lf 106114751783085)) (node (lf 6107586579) (lf 126459138850916) (lf 6107586579) (lf 6107586579)) (node (lf 7986667575) (lf 765703198936973320) (lf 7986667575) (lf 7986667575))) (node (node (lf 7896026205551422750854) (lf 16643981319) (lf 104465416306736) (lf 7896026205551422750854)) (node (lf 94905178124558541550665754) (lf 1117004865827602490) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 136354476007624) (lf 1130512368053829652) (lf 136354476007624) (lf 136354476007624)) (node (lf 3162383) (lf 693631310845132812) (lf 3162383) (lf 3162383))) (node (node (lf 10805829783) (lf 918820093004709916) (lf 10805829783) (lf 10805829783)) (node (lf 55531042086981) (lf 1080969471202115648) (lf 55531042086981) (lf 55531042086981)) (node (lf 7181492323) (lf 1130496976098770982) (lf 7181492323) (lf 7181492323)) (node (lf 3178833) (lf 7969714097152671875092) (lf 3178833) (lf 3178833)))) (node (node (node (lf 2483134469) (lf 10470088732) (lf 7453250302382673575962) (lf 2483134469)) (node (lf 26941055131661) (lf 8855355984270085161004) (lf 26941055131661) (lf 26941055131661)) (node (lf 130305886871749) (lf 1026943867054456916) (lf 130305886871749) (lf 130305886871749)) (node (lf 131957436039342) (lf 720652908340805640) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 1187857) (lf 112159515033676) (lf 13153894436) (lf 1187857)) (node (lf 1466531) (lf 963870381587464246) (lf 1466531) (lf 1466531)) (node (lf 52232641372183) (lf 138000521404464) (lf 52232641372183) (lf 52232641372183)) (node (lf 140754200477912) (lf 104465953177608) (lf 140754200477912) (lf 140754200477912))) (node (node (lf 32437673631771) (lf 94568469331996) (lf 13289062470) (lf 32437673631771)) (node (lf 106115691372719) (lf 126450683035706) (lf 106115691372719) (lf 106115691372719)) (node (lf 6510321741) (lf 909809595953266710) (lf 6510321741) (lf 6510321741)) (node (lf 3375389) (lf 909804095509135372) (lf 3375389) (lf 3375389))) (node (node (lf 6509830161) (lf 1080949679992815644) (lf 6509830161) (lf 6509830161)) (node (lf 56630687899719) (lf 8486421118188385828936) (lf 56630687899719) (lf 56630687899719)) (node (lf 129757741859012) (lf 1130512369530224682) (lf 129757741859012) (lf 129757741859012)) (node (lf 3440987) (lf 909808493958610964) (lf 3440987) (lf 3440987)))) (node (node (node (lf 73733) (lf 11543863340) (lf 8191102054232423186464) (lf 73733)) (node (lf 1433647) (lf 1035922479141044268) (lf 1433647) (lf 1433647)) (node (lf 5302214727) (lf 16643981396) (lf 5302214727) (lf 5302214727)) (node (lf 140753663541424) (lf 972858889278226440) (lf 140753663541424) (lf 140753663541424))) (node (node (lf 1812111379) (lf 117656804606038) (lf 855785095410728998) (lf 1812111379)) (node (lf 11437512784544503578662) (lf 8855446061760190873654) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 9076798002144061571270) (lf 16844980232) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2105595) (lf 13153894408) (lf 2105595) (lf 2105595))) (node (node (lf 18143888236565) (lf 963856087936090140) (lf 130854635290686) (lf 18143888236565)) (node (lf 141300197744825) (lf 136347495776314) (lf 141300197744825) (lf 141300197744825)) (node (lf 123710025162959) (lf 1130512368456482842) (lf 123710025162959) (lf 123710025162959)) (node (lf 3309873) (lf 7231916387398939181068) (lf 3309873) (lf 3309873))) (node (node (lf 2885984291) (lf 136349911810076) (lf 2885984291) (lf 2885984291)) (node (lf 8486466154191170060422) (lf 9150611991234194735176) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 135805726941351) (lf 972874284387729456) (lf 135805726941351) (lf 135805726941351)) (node (lf 3539301) (lf 792716001010810902) (lf 3539301) (lf 3539301)))) (node (node (node (lf 80999653353768227677749252) (lf 12214951990) (lf 8191246169420499304480) (lf 80999653353768227677749252)) (node (lf 12819226795) (lf 126455380754476) (lf 12819226795) (lf 12819226795)) (node (lf 53331750395977) (lf 15033172058) (lf 53331750395977) (lf 53331750395977)) (node (lf 2056419) (lf 747685501624123400) (lf 2056419) (lf 2056419))) (node (node (lf 5704491029) (lf 123154631311456) (lf 130853024677926) (lf 5704491029)) (node (lf 9076653869361651925142) (lf 1026926274868150330) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 66526963769429) (lf 1130507969470382092) (lf 66526963769429) (lf 66526963769429)) (node (lf 3195139) (lf 6124985642184786214924) (lf 3195139) (lf 3195139))) (node (node (lf 720662262378037388) (lf 8855301932278463594524) (lf 118760544075846) (lf 720662262378037388)) (node (lf 13356277955) (lf 918839884214009920) (lf 13356277955) (lf 13356277955)) (node (lf 12986944727638820388896) (lf 1130522264463933472) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3522881) (lf 5682272796012252938260) (lf 3522881) (lf 3522881))) (node (node (lf 6912663591) (lf 963864884029112364) (lf 6912663591) (lf 6912663591)) (node (lf 119310502125765) (lf 9150548943038434689100) (lf 119310502125765) (lf 119310502125765)) (node (lf 109412288167125515646877738) (lf 138001460625470) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3424627) (lf 972878684648833046) (lf 3424627) (lf 3424627))))) (node (node (node (node (lf 1335431) (lf 3539325) (lf 6272613645666841002010) (lf 1335431)) (node (lf 58827831894059) (lf 900814489111822380) (lf 58827831894059) (lf 58827831894059)) (node (lf 1679437) (lf 131955086458956) (lf 1679437) (lf 1679437)) (node (lf 62129856929895) (lf 1130534361910591562) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1433745) (lf 109960223162440) (lf 909823886718533668) (lf 1433745)) (node (lf 132504104607917) (lf 7896071254737473241142) (lf 132504104607917) (lf 132504104607917)) (node (lf 117661905731730) (lf 136354743648356) (lf 117661905731730) (lf 117661905731730)) (node (lf 16577781975) (lf 91264834125832) (lf 16577781975) (lf 16577781975))) (node (node (lf 2214780937) (lf 6715389547731715719196) (lf 7969885249331675054128) (lf 2214780937)) (node (lf 4094124061) (lf 125351037141050) (lf 4094124061) (lf 4094124061)) (node (lf 52232909905947) (lf 1130534358286712852) (lf 52232909905947) (lf 52232909905947)) (node (lf 3293455) (lf 828747003226963980) (lf 3293455) (lf 3293455))) (node (node (lf 12819095707) (lf 963856087936303132) (lf 12819095707) (lf 12819095707)) (node (lf 125907571876035) (lf 8855446067257749012544) (lf 125907571876035) (lf 125907571876035)) (node (lf 15369789635) (lf 1130511269750145062) (lf 15369789635) (lf 15369789635)) (node (lf 3342675) (lf 7305658332095684329492) (lf 3342675) (lf 3342675)))) (node (node (node (lf 10000375941) (lf 864785690750451719) (lf 909828290133966874) (lf 10000375941)) (node (lf 90673421238059478307651620) (lf 94564040474668) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 130305886822541) (lf 1035953265466703956) (lf 130305886822541) (lf 130305886822541)) (node (lf 62129856946257) (lf 792710503452475400) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 2214731785) (lf 13690830859) (lf 655396) (lf 2214731785)) (node (lf 12416606357) (lf 1035927976699134006) (lf 12416606357) (lf 12416606357)) (node (lf 122610110882003) (lf 137998775795720) (lf 122610110882003) (lf 122610110882003)) (node (lf 140754200232120) (lf 118759604551688) (lf 140754200232120) (lf 140754200232120))) (node (node (lf 50031738740763) (lf 7527091322972686172188) (lf 14497022040) (lf 50031738740763)) (node (lf 105565935485086) (lf 737338) (lf 105565935485086) (lf 105565935485086)) (node (lf 6241755165) (lf 1130525562327777302) (lf 6241755165) (lf 6241755165)) (node (lf 3522845) (lf 7969741114352389636108) (lf 3522845) (lf 3522845))) (node (node (lf 123705863954589) (lf 1008892085552283676) (lf 123705863954589) (lf 123705863954589)) (node (lf 98531217785703672605851654) (lf 963880277192114248) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15839568068) (lf 1130525563669954602) (lf 15839568068) (lf 15839568068)) (node (lf 3318163) (lf 693636808403271702) (lf 3318163) (lf 3318163)))) (node (node (node (lf 106507) (lf 918834388870463542) (lf 96767761055776) (lf 106507)) (node (lf 7449485359) (lf 11543461932) (lf 7449485359) (lf 7449485359)) (node (lf 7449731143) (lf 14362034262) (lf 7449731143) (lf 7449731143)) (node (lf 974931) (lf 82465788182536) (lf 974931) (lf 974931))) (node (node (lf 10134659219) (lf 14362402902) (lf 104464745218086) (lf 10134659219)) (node (lf 105015777091763) (lf 125356540198966) (lf 105015777091763) (lf 105015777091763)) (node (lf 9076798002144061472918) (lf 2056200) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2105565) (lf 13288128520) (lf 2105565) (lf 2105565))) (node (node (lf 51129505521677) (lf 1035913683047759900) (lf 108864805060676) (lf 51129505521677)) (node (lf 141300197695649) (lf 16643981370) (lf 141300197695649) (lf 141300197695649)) (node (lf 123160269340830) (lf 16845586458) (lf 123160269340830) (lf 123160269340830)) (node (lf 3522871) (lf 96766418878476) (lf 3522871) (lf 3522871))) (node (node (lf 6644129827) (lf 819749695819005996) (lf 6644129827) (lf 6644129827)) (node (lf 44535120453701) (lf 13422641224) (lf 44535120453701) (lf 44535120453701)) (node (lf 1108016365720846502) (lf 16845766704) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3391851) (lf 6494001593950499291158) (lf 3391851) (lf 3391851)))) (node (node (node (lf 95118293082253) (lf 126452897726522) (lf 118757993938976) (lf 95118293082253)) (node (lf 16040583343) (lf 131952938975276) (lf 16040583343) (lf 16040583343)) (node (lf 62128917192721) (lf 15435874394) (lf 62128917192721) (lf 62128917192721)) (node (lf 1859763) (lf 882793492458504200) (lf 1859763) (lf 1859763))) (node (node (lf 85771907383428) (lf 1080989264223535204) (lf 909828291207708714) (lf 85771907383428)) (node (lf 12953526455) (lf 1116998268757737530) (lf 12953526455) (lf 12953526455)) (node (lf 8120901717) (lf 137998105182220) (lf 8120901717) (lf 8120901717)) (node (lf 3318163) (lf 7453151215494289850380) (lf 3318163) (lf 3318163))) (node (node (lf 990879889489035404) (lf 900805693018800156) (lf 130855440597066) (lf 990879889489035404)) (node (lf 13624729795) (lf 1008911876090396736) (lf 13624729795) (lf 13624729795)) (node (lf 123709890961569) (lf 137999849668644) (lf 123709890961569) (lf 123709890961569)) (node (lf 3162439) (lf 7969669061156398088212) (lf 3162439) (lf 3162439))) (node (node (lf 127005875364007) (lf 94565114003500) (lf 127005875364007) (lf 127005875364007)) (node (lf 14497161414) (lf 1080976068271882316) (lf 14497161414) (lf 14497161414)) (node (lf 7315742797) (lf 16845881406) (lf 7315742797) (lf 7315742797)) (node (lf 3252619) (lf 104463671476246) (lf 3252619) (lf 3252619)))))))
set_option maxRecDepth 524288 in
private def p35427 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d5c67a4295852a025a3abc2370db21b5c32a8de90c8229fa37cc6f500063724062d22b244609ec02986db05ca293c1a08201014602c40c081a7033e00b40ea817b083a1d5c0628d691a9e33cc6c18daf1bba374c0ac8521047224aa062c04b246a1be40628235046e33aa37cc04b0df2363291ac6db02f633c46c08d4d1ace36e46df823d02b2148449547578346028c91192351a511bfe39287ff0e350a5638f82950dfe1d5a91cc189031a34fa91bc5f11a71489603080631a9948266a781891a59333e033817124291c8e40787228007000c13d80530cf64824100484b896e0422001c6d904f6019c919824f0dea005c014802d109a333c04e80b10302069c0cc808d0112107420f81550006068c4254003805221340ea86d904f648cc127806304ca48dc02580030df2353c6ee8dd301b2118429085f1081e48940a246f9842208d466a80c584ca018c22d85f114b208943a786f90e32025c0628d450a4235e2001cd831a8e358c6c88d8d01b203140014ccf84f60d041728d851b92084466752378db209ec919824f246a0d0417282ef1a5d48d6014884d005a02c40d381a3083a34b46928d211a7234fc11a85f10a422962425c84b1a51482617282c09bdf1b5c04e80cb241136266c48cc707c6362a425cd671b5e35346df8db9018a097c03080d90007118429080028deb1b6442586f500ce48b413d8def049e48ce0f082309bdf48b49178deea46317041e1522f86a60b9419d522d9b2a36b41068ce0a44f09ec17c521f82d6488237ac6f50146487a37ac84b0db21bd4129521f909648ac1389227067d1cc640887328deb340c425922b06b235f405d921f04e2017c11982311b2a00a40168037109a35840ac80770e1a1bd4398922d067e02c40d381a3083a38bc6a18e1f01b214840a2522d9096489c915c6d904a946ee1078dac8f27107c8ef84391c2a382c713804f08a20db41ef87351c5e11942b085650ace12bc8dd473588a2013c0c680970e2e1c6c37a86fb0f2e1e0c241854b07791bf640887188007051439987350df21bf438c8793012e000c2054359833209c41ac833e9097212c6f752258e6a1f943c9521b812e486c3a0522180d2053a90bd21702b2019c681520f8cf619bc028805305f2483a90cc09d0549293e0cc8355067d21360cf833c8e8b037c08747278e4e1f943a2484ba432293c17f884b2446370c19f809d054a213290cc84b2446370c138884c949f212c9118dc306760d4c426cde1046a3652425c84b149e37bc17f884d0681293e425884d067d212e912884a909b09ec1388dad1bc2082c6ca484b909a212c91092231b8619e4337809d034e068c0cf81991c5e350c6b080d92432387c8ef8e1509c212dc527522990421fca912c6790cde069c0d1819f1c5e350c6b085211c3e477c9128e14a44f0d4c6f7522589c212dc529522380d6488a8e8c06d23a11f7e40b87dea44709dc1165221a43e35f49108d610312350c6f782e706aa0cea910d21f1afa0604034814f02a605a40738d1f1a86046c670521f8302060c0c28d611a86487603480e702a5486e4078716a43335846be9217242601842908a5913f2087c0a287330df21c6404b80c71c4d485e0aa815702b2347c6819215807e0222909c45d08b2484670a91df1c3d483e05480ab068148361088d94a417027404f83408fdf0c0435c47058e0a1fba904c369067d0cf6034815286770cf4057833a8ebf02c419f47098e121d7a903c1e303ca1a0a0e1c545038548160f982d68d5b129c3d486ad0e0f1c1c40552038a7206c42ba52018d1a1aa20b0c13d02c147ce8f98760a3ff0ad416151f7834e47dc19f51fd8d3a0c0435d476d8dca1ada385c70b0ed947ee1478a6ea3f31db43acc8210eb147de05985628fef1e8c40b87c48f77041c16c47b38fee19b239dc73b0f4b201c3d247378f66208439b472d8e0e1cb23b3c7bb0f961d9a8fac8210f6547ce4108800a3e3033c15251ef8f421eb641087aca3db47a434151eb85460a6c05a51e9805200ac2d340818a8a02040e2817a8387070c040817aa3cf1a5c277877b820e12ea149c293036a0d42379c2750455125e24784970736003c3bd880f0de54796354857323c7201440387c689cf1a24273848d0949478600a802b075510561bf8414a3bf01b4231837f0839477604e80a10ac1476e05080b1039947663c287e50e4d475e05380ad005d475636a87d1100e20628e9c05508c60f4a8e8c4650839473e34d855aa39b015435b86990d360f6a8e5c64f0cb209cc8e4c46d0169471e072849ea38b150422351c38ce219f426d51c1889e121a0e9c5410895073e0e9809d039d46fe28786bea37b033c1ad82aaa3770ef424191b98efe157e407879689bf09cc31c441580da118c20a44d989be19cc26c455b8abe02c42ad51b78d020b028dac6d50696205440b876ea3671a4428286aca363151437151af8a4a46b636a87b32357208440951a984f208b28d3c6850d5616bc8d2c8030f9f205c3e751a3847e468636a87530fe2206a8cfc619233b1504371519b8d8a14c42038528a3331a1434784f30d59465e33e86730bc6177413e8200a32b1a1434886aca327464c18d832312c5464e4bb831f15f946461918325142d463e4bb832112654636303828d0c910c5636382b106520c6c18a518b83ee084a354c6850d51) (ReplayFast.packedGroup 6 0x66c6a2530195a20ca459f52efa3be138459852df841a3612946c4af0ace156a6d5cd931b55486e2e0863a9b2708346c9419fa5be4bbc0ca81a1243a02c405792c32612236c980819e91b71b6c33786d70cf2018c0328d671b7249cc8ef84b709c216246dd856f11b5067e96192ef032a067c08f8d66833f4bbc0ca819f243a060405180492616486c08f8d6d251a3424131803101c2025c0a8871702aa203c38680770472358a986c26304b23732946cce9251a3422985c19525c94c26977819503424c1e08f8d78a60b02c4057845708b6384471793038bb218ea96fd2df1b554c06230845308ba484c97fc63b0bb2383a97ec26b1b85362605880a3009236348ef841d1b160dac1bc84b71b120ef2918c0b1015e02a40518df523be10746f9802d06d612dc9188208a5f712dc59852f9816202bc05480a30092477c20e8d35005a0dac1bc82091a66170497bc3e3077d4bd62e08202a5e715bc24452f1866618f41a182aaa5df48746a052ed841e360e1068d82a5d3118490952df832a08340d092df243a067c33d866f03e60bf497452eb9ae6477c6b852e99ac61b6c36b8d911b1e16242b78ad8a5cf1f943b452e5817e030c6ba52df833e4b7c16792e3841a361a970c34304660a9296fd21d25bb0834692529788b2114c22e9296a52709c494946fd801e025c37e86f6a5b709cc31b52d984e618ea969d2d31ac14b5e20e8d8ca5ab03cc16252d38622370a3bec7ff0ef94b463b58786a59f019c122822ca59b492c04b52cb9afe3662964c0970912157c38b52c784e6193a6c0d2c31b014b166d783111b994b0e0358cc0a58333241a852bf8cf60b0290dc11b24354af61728366a5770c440a14d118236344295cc19f256f09c419f52a7858620220a7c0690db609bc152809d019a053c945c33d01c205fa919c32105120d4205dcd5f00d219ec05d8195029e05a41624d6984da08c205dc0bb1ad20bfc9194763902e1d8a671c069029e1b6c19e80e102fe01bc90e8ce2a467357c90e80bb0cf619bc94582f699c7338c682921b824a348a6b4cd5f01764874034867b0cde1b6490d8d69024a047c68292a7246634b26b4d21d00d219ec33786d91ad2348c08d8d0924f648ce94680e105fa054c137809d2466094c152521b8422358c08f8d249aef1e7438ac76b0e2934f66a4820d1a8d1c4e3df8712999320143b84cc183c209d41184cbf87c63552486c26f04011d2e355854f8daa200c40b881485871fc43a540bba4d20b0c5ac8cc100d2487494680e102a20cf40aa8169015e06040d080bb0a9e047c02e8ae7121a19bc33c8107059e31b45ef8d6509c20f34103454f8db232f457382cf199248cc6638ccb04a608e453d40bb9aee34f46728d231a7e32fc02f80bb009201742a78c6d17be1424648856f1a75153e94f8ae7065a320c2a5854f243606f26bbcd771a4604ac65f4d77824604846624d3d9a7a35dc08f8cd899830b0c94f929d256e3484660811f1aa235141ad92b31a9d4ade02880df021e044c0cb81a51a8a357495b8c910ade356a95bc6db0dae161c2848cc100ba2f7a356c685091e13fc29786ac8e0f1c1c3d452b5a3c615d2959c2111a8d4abe1a9833aa4d319ec1624d07a4d236623dac8170f690b0e9578bab121a244433d82c3058a03cc9598d5306aa341c6a2811f19814ace070927b02a24aa40b48d6d023e3342161c67b0586378a958c28f06954abe1a192ad867637fa402c80710094aae38f8096a553354c90e8d309a0f4a9c0d1921d05ce043c06f8d06a54f348493d8d04a54b34bc951d21d1aa11e8e40b87a285870b0c93d8d50a54310746fa529f86861d863b08b58a53b2bec3b0cae706522eaa385c34b0e161d8294dc47b16254a660e38366a52f49846fa52959bea116c700529180d24a42949c19f06814a46117822d005202bc19e528f832a487a90ec19d24394a3603480e102de0542667c0cb199d338e08f811b1a12487c671528ba4f60b0a944cd4d0be23562943c6d70db211b4942c6590c6d4a0e06c86fea503096412d8d96909711b42b04757809636fc6db87570322212a93fccdf0422364a93ec1a305ce0d026bfc2111afd49ee070884ca4f302740519214a4ef49dc93c8ce302ae339a93cc15d02b2341a93bcd091a8a056c67442958c6a18ec31e844d0529497e92f8d210306348a0c2c1811ace060c0c28d4d243a34a293ad1df1c2d49ce6dc91df1b6d49c60ec85c703f149be3ff8742a4db34a4685811b1995335666a91df19a549a60019268a4d717c46d152699afe0844664526788aa369237fc04b012e1bfc084526590421d82931c0b1068149868ef8e0ea4bf06140c48d44a4bb05540a2525b8cf619bc0cc8a4f05f20d0292ccda30b8e383292bc8110e1d49566a48d590b8e477c6ab5253899a160a8d5c66d0daa46ac3f952519c1e48ec71152298cda48a43e6524f8c3e320a926c1c706d148ee234923aa4971c5c407870ca4930104046524788b6117c70647038f0e025c38187208df71bec922c71b012d490e3ff8782a4830dc425b83c2a47f00a41185235859248d419d523da43e35a291dc4d50ac948d61aa8dc8a457116c22f92239ba6477c6e846f98be20dc42908410818b477c7084003800648ac91186f5018a1be46d84cf588aa36ea3abc0d301b221346a646f98df21bd400180c52456)) (q (ReplayFast.packedGroup 6 0x35be0cf8dab2586489495981810092377c97580970e2e203c3cb80b1014636ec6b383e725fa36fc290856f1b72120c68ac41f083134260cf8dab2586489495981810092377c97580970e3220443a7873305a6027405780a9014605546848d6f24ee4d2c18892e10292002406b82231a2a08cc0208088a697359c0ab8d0a9adf34240aa819f1b564b0c91292b3030201246ef92eb012e1c64408874f0e6602740518d6f062205249a5800b00124d1c111823301124d041f38cfe9adf05540cf8dab2586489495981810092377c97580970e2e203c3cb809d014636ec6b383e702b233c401f808b083e06c42414d098db61b5c6b78589034a342436b86db1ade16240d28dab2586067c9128ddf25d64acc0c08049012e1c64408874f027a4d2c0aa934ea6a7107c2414d6f9b564b0c0cf92251bbe4bac95981810092025c38c88110e9e04f49a581551ade06949a78d09a6a6348c08d8d08a6a7055c08f8d04a69f067c6d592c3244a4d4408f8ce91ace4d3c6b153519a523394692934fa4f24c2e0eb930aa69705646b38d6303ae08e41114d6f833e04f40aa8327035235bc0ab81592696346c68e934d8ade2d229a5c0df268e03fa9a4c0b1013a028c20c808b19fa148468053479b564b0c6ef92eb25660b4c0cf92250302027405780a9008600fc67892e119f135be6d592c31bbe4bac19392b305a6067c91281810162027405780a9014635f46b38d7925c24c646b7934586f210729a1c4b523554d060cf8dab2586489495981810092377c97580970e3a1f943b4871b0ffe1e0c169809d015e02a41df933f8b820cbe10382a505920d0c19752e18092025c38e87e50ed21c6c3ff87830e3220443a783e306da0efc2e08203040e0754164822325c20cba99ec34305494cee00b8202a67334fc68e8d0101b2056c0a153378cf2152433783b509c22cfc5988521266712dc69c532b9b564b0c0cf931781764a246b053098be2104297ecdab2586069497cc11f1a514bbe0c08197033634a46df84b70a421552975c26325f94b2638d87ff0f060dac016804907c64bd41df52b39bbe4a8622f84511c4d377e6ef84511c49377e05880af0c6e18f431d85c11b56067c96192250302028c0248ddf1b82389413183e7012e4a7c38d84850ffe107c3c18419077e0dc470e529f8f361e743ff876b0f061c841df809706d60dc41319297883a36e2909d2251a9a356c131856f2591377e6ff8199034635ec08f8d409b031fd46fd81991af133d69178dea997f48bc69742d385a6377a2f6c5f116b112e619291aa8813098c188800b001a05242048228869300b410042d3816202bc36b86d9250a0d240cf8dab25864894024800326524a5c1a4920d05a60d1622d85ec85a7067c6d592c3244a000c99481810092025c38e87e50ed20b4c1988345042236021a2c19f06224aca169cdab2586000c9948349033e48940c080b10146012495082d31ac235f496981970336350c71780d92426025c38c871b10221ffc39987830292148470f91df083a38541b58379096e0ef41f18e0a85a701240cf8dab0692000c961932925420d1491281810162028c94f84b90bd617c42f785ed012e1c6c3ff878305a635149848d59032e477c20e8d211aae0dac1bc84b7197e0ef22f6d2eb08c24c5a169c311167e0d240cf8dab258648940c080490cde1b0433c80970e321c6c38e88110ffe1f9439987830ed20cd416485ed19ea065c0cd82d301b2050c29982cd0a3e124c9778e1a99eb4b0c36c8d63049e08d450242d39b564be469c42cd85a60b348d545ed8162028c33b86d90d0e32ec5a78419083a17a61d085bc897348940c0866f0d8219e46b38d4d196a33d40cb819b012e34a46df87190e361c7406c88110ffe1f9439987250f7a12cc6dc927323be12dc270810906522cc2259c0d90a4217b42f48149028a154c2aa830f0a7212e425991aaa53f48940c08d5f253e0b249958d6719ea065c0cd8d291b7e036437f84b719061484939532b86222d6298bc45f0336031296bd1df1c354a869619225252f1fd46b68d531c0236cc6fd81971a62036498b923183024a5c04b871b0ffe1e0c6fa923123be0b246f9929d896e1bfa112cdab258636cc0cf92250162028c024803303ae003c112836b0be24a821a4c349051e4cbc6d580b1015e18dc00186d703560d9c1a4828b25864ca40cf86d926664a746b08dc3049e4caa94ecdab016202bc05480a304224cdc1008d81253a00b42f892d6a66f067c6d592c3244a06040249337012e1c743f2876905920cca99bc62117554cd61448bae869336ac05880af265e18dc00186d703560d9c5d78349266708446c35247a48e385422b8e1ea66337ec0d28d30a65f1b5c36c8658a65b1c5c04b532b86920c444f75329a61a09746d9532787ce1222992c31116654c8e991826904d63672991cdad04ce3802990cdad041a3652988d3111b5103160628e1aa63f35241078d4ea63b083467552f78b8e4bda1a3c5c71b490b46360831106622cfc19a8b59068e148428f85190bde17ac6d18cbb05970b4416591aaa6334c646b6531b8be22ce298ccd73062217c42908b38a62f148498ac5f119054b7696e8d26a5d7116c22f92eaa62717c46d947f58336069c6b64747902e1fd433647138e261d1a988c20d1b214c3e0ec8311261708cc11153099aba) (q (ReplayFast.packedGroup 6 0xd260c0809d014605541a487f5242e37cc6b691df02ae05646fa8d1319ee17c401f840f083e022a90bc311167d1fd66be8e01242e0c4411981490012088a1a4cd671b7e06c42a943458e42025a166c0d7033e36ac9619225030202c405780a9014601241a281970332066c37c8d6b03ae360418880970e321c7440887e50e661da4692834923be1fd46b782cd01b2050a166c3110d8214cc93b8e1b1976147c5ac8331066a17ac2f78323059949de18885ec9adf34fc2908d388feb38bc290921086934b0c0eb83111c2214847068335083a0b241a4434581ae36ac05880af1ade069c0d28d6b0fea361c8ef930324ee047c1a252779a86116c69c4d87834a361a6c4d2c31b6e4c0c93b4d6b9ad6098c1328df3260638026b5d2c31b6636dc98192ea8feb1fd46b781a5034e035c0cf8dab258648940c080b1015e012404b871910221ccc3a78d8923be4c0c9598d6b0286002406c8229246e350a6b5cd6f2566069c2a483111ad635b2959cdab25864bf46b34d899a6a36dc6f980d925751fd66b781a50fea34946c48345868a35f26c4c0d72566115422d92611b114ace908844f1c4d49de939845b1b851fd66b781a71b564b0c69287f51a0b4bac93b47f59ade349409e815501ae067c6d592c3244a060404e80a30092025c38c88110e661d3c3c7923124f2477c6828d7d0fea35cc20485f1081a089c20f80750466023c6744d05827a05540d2819f1b564b0c912815702b2047c9a88d04a4f305546b8815702b2345c67d92792616362a918cdab1c274b0c6e04d6f9ade384c9838d3e9c2735bc2908d8723be377e6b98d89823e34e26c3c0d71ae2047c69a4d6f9b56035c6c092c303ae067c91281810092068c37c831104c6025c6b7871910221ccc3a781430012088c119819f1b564b0c91281810092025c38e87e50ed20b4c04e80af267a0cc26c0c0b1015e36049748e11260a4b5a6c0d3031c22114c7074d6f82aa36ac96180d703ae068c37c82630622067c91281810092025c38c871d10221f943a787691a4a35bc7088e2f1af2477c0ab81591c36347468085f124f208cc1134d6f8df2098c188852124220cc40d78d7123be4c62692c0d71b5602c40578cbfa606384a37ccdf31bf6477c2908df483af49cc2908dbe81af067c6d592c3244a06040248ddf2566035c6b08d4d1ade099404b40d7997e075c59f86f901ae34940d387f5023e34c2692ccbf0df24acc6ef819f1b564b0c91281810092349491880969a6703646944d259a6632fe37c80d71bbe0ed46d592c30cde19e40d58199033636046d98e011b0e34c427084b71bea17c42908c5883af075c37c80d72566377c0cf8dab258648940c080491b1232fc04b92c9076a19bc33c84e10352349437a4cbf8df2035c169819f1b564b0c91281810e322044399814501b232fc6984d898df2035c9598ddf033e36ac9619225030201246c4809724624b260d392779b66099470052319b564b0c0cf81a90dea09946c8d2f91acd362606b8d330a92069c3fa8d6b823e4cc2699c6f905a636ac0cf81a9245e35ac08f86f9256636ac05880af0152028c69f85211a72107496483791a651be606b92b31bbe067c6d592c3244a0604024810103464cc46d98e0104ca025c38c88110f1e361c37c8df49b0f067c6d592c3244a4acc0c0804901ae377c7008db304ca025c05880af0152028c697c41d25920de46f841d781ae377c1da819f1b564b0c91280490cde19e409e813903ae06ac0cb81990336360469884e11b66380425b826518b217c49184d2584ca34266948dbf19cb12dc62f41d783ae068c1698dab245e08966b5811f1a5d075e0aa80d72566377c0cf8dab258648940c080491b6638046b6826502ae056404b8d1319ee1c6493c88111b0e08cc37b874f0449035e9598ddf033e36ac96192250302012497580970e321c6c38e88110ffe1f94399874f0f061ef46b78d09032e066c67c81d71b12050c93b800901ae03641118d050466333c692823919c936260cd81971b564b0c05880a300920c449778dbb1a5236fc6dc83e7096e10741b583bc99f32cfc1888d291b7e12dc2aa41d782aa067c6d592c3244a4acc0c080491bbe4bac04b8d6f1a12066c0cb871b0ffe1e0c38c88110e9e1ccc09e927719f2364499c93410466088c6c481d71a494d06058809d01461b6c36c8089011e0064020841d08814ce633c866f076a138499c92fb19c94b8616483349b2319e433783b509c201bc0ad933925f6341267cc0a9015e02740c08dab033e4b0c91282d32566377c9758049012e35bc6848197033649dc970871b0ffe1e0c38c88110e9e02c405186db0db24d049a3935126923624119927919f24d142234d89833e36ac96192250446089c0eb8d951b2217c46c45341815e36ac1698ddf033e4b0c91292b30302012497580971ade342404e86d900de094c9a081c105494d060cf8dab2586489495981810092377c97580971ade342438e87e50ed2073c1a18330a4ef19e433783b509c234a497d8dbe9adf4acc6ef8dab033e02c405780a901464cac20e92c906f23552684c19f1b564b0c91292b3030201246ef92eb012e1c743f287bd1a1236ec6b38d6f25fa36fc2b785529a1334240cf8dab2586489495981810092377c97580970e3220443a787330622050c0058009044608cc9a083e71c49) (ReplayFast.packedGroup 6 0x114406186370c7618f42e0848523724c1239ac87d0e6a4926139827d26551cd643e8e2301ae1cd49248dbf2622062c91c81831bf635e41a0835905de4cae6ee820f1b514c4631d85c110fa386c06b93191bf60d04995931125f7113c024837125f54c6631d85c1089e030c030804904c6025c38c871b10221ffc399874f0f06102498293119c224c0c988530580924bee1f383bea49321f497d473590fa386c71180a7014211ac70893191bf64be46df8735260a48e239ac0d7067e0d041f3887d1c360dc422780c30e6a0184024932b077e170431a863d249209646ee932f86a637aa924c44f012e1c5c38c880f10221e5c3a79248a657386c22780c300c201243c187ff0e36025c12c82611bba36a41ac82ef1af2047c6b7531990fa11ac70883e706e20284053844f01861cd4030804903164be46df8263012e1c5c38c871b101e20443ff87970e9e1e0c1df85c10c6a18f4924c485083e101c2108423044e382468082332491373e024845d0df6373a679c0c1017233ca6e7c0490f060efc1f18d9f041e373a97ec419083a107c1b5923090fb21f413e827304ae02cc05285211bde477c20c841d083e0dac97e52ef831a018402480c308a648c404b8e030e2e0fb440792d78f2e1212907cda51c0b083c6ea4defa5ca374a43ec0d70db61b5c36c92d70c6e21f403684191bde1072527c3e31c0921f696b86370e6a293c29080d70db61b5c6fa8e17067e4cbc1ac920f0b1235cc2b7887ca5cb083c6d1520fa3d60d4c90752d78e6a293c290846b08ce383496b9336949f035c36d86d70db2293c03684670832107431b8def80420de497280b4949f293c13192ef0a42063439a8061009235bc70b80d90186114c04b87170e321c6c40788110ffe1e5c399874f0f061d0c0a18def0c6e18ec31e85c125ea38349818da3059e07640fc4def9c2e114c05380ad014211ac70683e7242a37bc1114a4f8a423604527806d08ce008420e52ef80a21cd406b86db0dae1b64527826325de01b42338419083a02d431b837925cb4b9422552fda5fa4c2e6d09307841e374297ed2311b1f363c1068da4a5df14840c680610092385c0618453012e1c5c38d880f0ffe1e5c3c192ef0c6e18ec31e85c125ea3834981819ea5eb114c061804907ce12242a583c0a5df01842908e17018606340248453012e1c6c3ff87830e3220443a7873300a2035c05380a108d638341f39215044637bc0a180d300164a5e1de9295895e044290ac04903aa00340ec83bf25ea368a6f7c1550db61b641198def0112023c02084409bdf1b6c36c844719fa01d458c4d8782aa0284053815702b2346490a8cfc949f14846c092c91b0e49ca39acdef0e6a293c13f92fd1bf5293e69f92fd1bf6047c6bc8a4f1bd51cd694a8061252e01b42338419083a107c1b592ef04ae09fc6fb87350df14bbe36c929700da119c20c86db083a0de4225802125dd4a5e94a85211bde35bc6fa827f023e35cc5278de6a52b14841889295003e006c01080ab015a08c494b4def9bde4bf46fd827f260b49f46f552fd862236fc97dc06b25f333049884def80a24a5497c86f904fe035c19f927d0a421b6c36c92d700da119c20c841d016a18dc1bc82a31bde112a97cc52100a24a5496b806d08ce106420e841f06d64be412b827f246237da97cc6d90a424b5c036846708321b6c20e837908960144977c0d70dae18dc05a92e5819a196296bcdf504fe49f46f352958a420c4494a81d700d633040cf92c980d609e4118802d08ce107294ac3111b0f148406b86db0db2360403684670832107420f802d06d60de42258d87246236ec13c8230a463018439ac0c307ce1cd26c3c25704ba02d411880cd1b5d36066dc8d3380d60b36660819f9b4606061068d8c81af067c06b80c31ab60b3459f81810332035c0618d33062237da699cdab01ae030c692d2c31b750b3616680d70186498470b81810a42035c061819b1c45342671784b71a850b4e33c866f076a138468442cd8cf206040cd866f032e0ed4270819901ae030c6d592c31b7634ec6fb831125f6388a0c0d2e501af36ac0cf80b1015e035c0c08d5723be4c0c995418181ae067c6d592c3244a060405880af00920b3416981970332066c6b58d81012e1c6438e88110fca1ccc3a7878f0f7a361c9818d25028a48c46994d259b0e477c94a8d2524f203640a4831125674c546fa4d259a86349470052958d8232d46d992731a5236fc6e180d90292320c18f84b29b0f34d46db8df31a4b03641a4c31102910b4e16680d7033e36ac9619225030202c4057804905a6069c0d28d6b1a4a0d246c391df256648c439988110e324a5404b5231828a051c06c83111a610d2669282d3034e0b3406b923106924b248ef9295a42e4a52964ce15248e1fd622a9260869348c469280af016236ac06b82d3034e35ac0d282cd033e4b0c9128181013a012404b871910221ccc3a7878f0fea0d248ef927901b20524188811f1ad949e66988d3908124c221a4cdf3062249e2169cdab25860d2469280af0162035c6b586f504ca0b4c95dd22f1b610d266928dab05a6035c6c082cd033e4b0c91281810092025c1a4922f034608921a4c71d0fca1ef438c88110f1e1d3c399922503020d240a3814500164aec1888df31c02477c9848df4a5771c743f287bd1ace36fc2a9856f1b75)))) (q (q (ReplayFast.packedGroup 6 0xb4437d806d016610741bc836b04ae477c974818d00c2012404b871b0ffe1e0c3fc82712616373c2e38d068ff31cd437d80490df2367497b8df085a301b4059841d06f20dac20c841f04ae19bc8ef86770bce4ba40c6806100920c44168809701864984713834716a90b4612b866f0cee179c0c6871d0fca1da4168833516aa2d6430f92ef03ee3692168c71d0fca1da433786770bce0b446d647938ff21e4c700c0bf0182030c6fb8dd5196f0d646ba479383ae1cd43fc86fb04ca19bc16591df0cee179c974818d00c2012404b871b0ffe1d0c98e930b1c024ba4030818d0df6099402480970e3e1efc3f3871b0ffe1e0c38b880f0f2e146428f86c12672171c97a8b550c5a083c2fd8313061632dc3c953399a0e367298ec73525d201840c681d70ff21bec1328049012e1c6c3ff87430e2e203c3cb866f0596477c33b85e70db61b5c99c931d16aa2d6430f93431ae337cc1ac8d710b124d329a1c3e70b8e4bcc6ce83591ac94c76030818d04ca012404b85190a3e04f4189830b263a4cda9a0cdf3067e4cf61a98de4a6733804707531d8e2e203c3a080d7263a32866f98ca106b215bc6b8533781ae36566ce8d95067d4c7638f87bf0fce1c6c3ff87430f06099406b80490d8207642e3925303f232e4924c2c90681380613280d7009236946fb81d90b8e0d0416481f8994337cc19f8359068606f46b847f98e6a19bc16591df0cee179c0eb818d00c20c441318ca116aa380406187f89c032d6433791df0cee179c5aa861f16ba1b5c36c865525d2012404b87170e3a203c3f287970ed20cd41988343110a01b406b86db0db2380420c841d016a48c61bc80cd0895380633791df0cee179c5aa92e9014248c42e38e011b4948c60fb8da09c032d6430f80d70b8e0f9c24492f30ace07446b24ca19942030c7134ca19b5a098c33791df0cee179c9748049012e1c743f2876905a32d540fb833483af1cd406b82d103ae4b0c6d9827b0682000c17783591b21075e16881d7194209dc1368d6f9b3a083c6e64ca183ae1cd416886fb0596035c6508d6f2646097c134833f1b3236561a98d9a9adf01b4118802d0836107c11682330cde477c33b85e725d206340308049012e1c5c407870d262235bc21c92cf1b291fe66d285c71c1d1bee37a8e0083af0b4416591df0e6a4ba40c680610092370c6cb8db304d2075c65086fb2461075e39a8dc31b2e09a40eb82cb00da02cc20c841d083e0dac3fc52318e4a035c1a082c90eae34a493e8db085a30b2c03682d10166095c20c841d083e0dac92492c324614926165806d05a202cc20e802d249209b498e822ea66303040618dd4a63b1cd433782cb23be19dc2f3806d083a0de420c92fd1b2b1b6c36b86d9089619540438d95027a2d645aa861f16b94bf66d6820f1bc14926165806d05a202cc20e836b0832107c12b923183ae1fe69188dba85a30b2c39a8ca105a24b0c0eb92c325d601b428c851f0a4236ec18780a125f90c3e9618dbb25d201840c6804925d6025c38e87e50ed2370c36b86d9061e0ccc32a92491b5d0cce96192eb06620d0c36b86d90c9e0aaa187d2c31b760f9c9748061031a012497580970e3e1efc3f3871d0fca1da438d87ff0f061c5c40787971b8632d436086d70db20c3c18492530b82170c2e2866d0ff21fc43f183330caa36bc3208ca9090a17fc2fb433380a601b41038203059200b4199841b0686107c155863d0909494e316862b0bf61e4a650c0c10172030c6dd8dd5259e33fa168c735064e4c8c33782cb23be19dc2f3806d25d2063403080490dae1b6404b8717101e1c341688ca1045a08c4119802d0836107c929813d16b22d5430f8b5d0caa4b3c6b79311806201ea929c41f0466012404b8717101e1c3433786770bce1b5c36c807d1ade4b3c04386551b2b27544e8861f139535be98e8cec99431cd49748061031a0c9c9918049012e1c7c3df87e70e361ffc3c1866f0596477c33b85e70a32147c36081d7196a365c2e38ca116aa18ac18783090bf636ec3c9c04907ce4c141e0837526850b46036806101ae370c1168231046600b420d8d95083e1e4c019807b1a050b3670f86770cde35ba165c7350a424ba40c6806101ae012470b80c30596095c04b871d0fca1da41668db905a237d413d82711bdd0b4604f80ab0a42385c70f86d70db20c44168826f24a50b462908e1f062219dc33782d11adf179c43ed25916a90b360528cc104da37ba165c5211c2e030c39a8e1f0a32147c974818d00c2035c02482cd1a6636e413280970e321c7440887e50e9e1da4165805310fa37d41a0800305de0d646b7811f1ae521f670b8e1f0dae1b641888889016a21f406792538caa374c924c64116b921f670b86db0dae16249a68d728597035c6d182cb1bea382419f42cb9b4607641328cbb031a01843608311044608a419883350c020c842f782ca859b148470b80c30e6a387c974818d00c2035c02480a108de0ed41668db904ca025c38e87e50ed221f437c8341067e38246d182e51bcd38261078de706a6374a43ec5211c3e099470b818d0dae1b6418883310686193c5ae86410556374a168c311031a099419a82c906620d0c29086db0dae368c16882cf1ae635bc08a925303a10b36053852105991cd643e873500da477c2338419083a384420f836b06f238241f18e232492) (ReplayFast.packedGroup 6 0x7c13180610316012404b871b0ffe1e0c38c88110e9e1ccc38b880f0f2e0c440de80d7081238141f392fb1b3e0ef42e0841f080e108c257933b1102089c2b28233014211b40468d02a5430ed40de86770cde4a8470f846d259f09cc2f1863aa543007c13180610316012404b871b0ffe1e0c38c88110e9e1ccc38b880f0f2e0c440de8409251a38141398e26a51b035c02483e71b3e0ef420384af045215940ec846d1b59381606b80491b4e159425783c30b8218ec7134da788da389a6cfc04907ce0ef49468482803f062c0de8061003e100c6cf8da725924a843fac7f52421369e201927308a236ea6cfc0d708ca1594257806d083a0de41b5802d23be0c9c0248da719824b24118932304da025c38d87ff0f064bf49858049077a0f0c1f185c71b3d369e06b84650ac2159c036841d06f20dac20c841f080649cc6da8da707c61dfc4078797090636ea00fd2cf003e115422d8e16803f4b3c135818b037a018406b8049012e1c5c38d871d101e1ffc3f287970f061da400f92c31b7207546db923b08d234a42b284c51bb7048c6de41d5a58601241b88da703aa36ec6d7864107ce122494683bc9b4f035c0248565095e0ef41f38dba83ab09bc1b892c300a609ac02480a11b760f9c97d83bd0b8212bc2ad8567040e122416492f0803f4b3c135818b037a494c03b81d5037a007c6c6c0d71b4248ec2348d270aca13140918da6803f035c00f80b30aca4c1c91d84c5041e376c0918d2c803f01ac06b86db0dae1b641168231003e095498384690aca158405a84c5019616320eac26b031604ee6f780612596012404b871b0ffe1e0c2e392fb1c0901de03580610092025c0de80d704da101411682310466007c0ea807719d604ec7064ceb8db61b5c23485650ac202d426281d7819e163209dc71910221bdc38b880f0e1a01840248d8b19f600cc0eb407780c2012404b871910221bdc38b880f0e1a04ec019820d1b4633b41b8807682771c6440886f70e2e203c3868061009236346758371006201de09d8076a4a709ac030818b0092025c38d87ff0f06035c6dc8d9725c236dc91d846924a634a2970c5c725f636ea967c1bd1b9e37c2929c56501b20b3c25786fe9c270f9c7134df19b8601ac66093209b9f384c06b846d0df21cd46b8cd97041e36ba67ac45708a2385a65cc25d04ce366239ac6d70db209e494246f988da159425785610316018436d86770cde1b5c139863b0bc6015491d84c50b1a033c05a806b1b72365c6dd8d2904ce113c168c0d905970b3c37f41bd8e6a06f41658cb9066237ec16886f8866333d4030818b06220cc267ac0c31c450cc671783311bba388c43fc6d70db2190432a8b5c8663477c1988e2f1c22117c1328049012e1c6c3ff87830e8621fc029871d0fca1da41378e2319ea4c142e092e1040d33d6137806d06d61074050833290ff38bc1328e1108be035c02486770cde36a42f381d90b8e07e443f83c105920b3c25781151a7d32e60de82cb197236fa198d1df0662384265cc06d25f10cc61f38e2285971cd40de8e2f1c360b2c05f80c1017235e46ee8d0106b237ec20283309963179c2e38b50880b09b496742cb8e6a06f470d82cb1bf6101437ccda919ea000a202c1bd05a30b4406b8271265e0cfa165c735037a38bc16592c3066349dc6df42cb8e6a06f4717845b00c2062c024826b012e1c64408874f1b520b2c6df85f10622076411442cb837a36a439a8e2f08b601840c5804904d6025c16582d1841e3772165c06b0e32204437b8717101e1c340de8061009209b4967822d0462340411981d50062075e9888077080a04ee09d800e837b1cd416581d705a20cc40de80bf018637dc65b8002837b075c39a82cb05a20cc437d826525d206340308049012e1c5c38d871f101e1ffc3df87970f061f9c0de80031b9a1be46fb86298c82147c31441bd8e6a4ba4030818d03ae0b2c16883310df6099402480970e361ffc3c18717101e1e5c0de8ca123be1b6c36b8b591ae2147e036804907ce146430f8cb08a330f9c0368049263906f6030818d04ca146428f813d06260c2c0de8ca19bee1d069178de8837b09bc02480970e2e203c3a091df01ae328402480970e2e203c3cb871b0ffe1e0c137806d07ce06f42e285c30c7e32c624484850a96107c1de836b083518fe360861f0c7e46ac3448c50837b0f9c02480970e2e203c3a0871b0ffe1e0c38f87bf0fce1b043fc925307820d0c65c854b037a0d646584331831a01841888dcf04de4cc46e7826f04c64ba4024809725de1c5c38d871d101e1ffc3f287970f061da41984dcf80b2098c10d92e90092025c38b871b0e3a203c3ff87e50f2e1e0c3b48dcf25de0cc619893390dae1b6432a8df11ba94ce65ac91df00da4ba402486d70db219545ae861f0c8237441f3931da60a0f041b5854b25ef4d4c20d52efa5d2098c02480970e3a1f943b486d70db2378432a83311be30a3c5ae4dcfa5d2012404b871f0f7e1f9c38e87e50ed2014c6f8833506620b241a18dcf0db218ac31e82ab019a094c1534df1a5d2012404b871d0fca1da402991df1c2a389c19a833105920d0c3fc8dcf8b82081a3fcc049012e1c6c3ff87830e2e203c3cb806d260a4bd41b5863d083a1e4e05082aa85a3075c16587350f260b443fc80c1018637dc1388dd48ff31cd416581d70f26)) (q (ReplayFast.packedGroup 6 0x104c22f866f0cee179c030830b16a9170e1da92590b8e01b420e8d97005a35a2291c3c123721222209c45f076a1c5c38d880f0ffe1e5c3c18483077a0f0420f836b0826496228ec3e7003e0ed403b8cb10df6117c0de80d70ac2159c2b284af00c201241b883bd0efe1e0c40787ff0f2e1c6c241840716b20c2e09f809704ae09a499b4077803e06f4234846d00ee37cc1858dd1000612e61078da08617035c059801f037a11a49a08077803e06f423680771bee0c2c6ea80030627083c6d2430b81ae02cc00f80771bee0cfc1a98de880ef007c0de846d0df6119436b86d900ee0c2c32a8313000637d46e685f10c8232a2189c1bd08da0c2c25c41df8e361ffc3c18717101e1e5c1f3804906e24bec1de85c7095e36642ad864103bd0c2e00f81bd08ca1c3c1858df5245e379a185c30b003e06f423686fb0bda01da185c70f037a1194059801f01ae0c2c6fa834106b20bbc6ef430b889a018400f81bd08da1bec03b8265009204fc04b871b0ffe1e0c38b880f0f2e0c2c18983e70a4614741b892fb077a170c2e284af0ab6159c31f84888e1f007c0de807708ca02cc06b870f0e2237d419f83531bcd1c460de846d0cde11a433b85e7003e1bec05980d70be22d442e38d948e1f007c0de846d0df601dc1328465089a02cc03080d7009204fc04b871b0ffe1e0c3a1933703b2171c97d81f9249237d203bc1bd08da007c03b870f2586000c6d9470f837a11b403b84b9803e1bec2328469089a19dc33785e7027604fc21ccb550b8e21fc6cc413b8276061612f82691b31050e1078d9680ef007c03b92c3257636ca03bc01f037a11b437d846508d2113403080490cee19bc2f3814310fa10e403b84051b66365c1ac826925c206143814077803e33dc03b8359030633a221cc6db0db201bc21184471631050e00f81bd089a02cc03080d7027e04f40a180b700ee10146d9833f06a636c203bc01f037a11b437d8465089a33c403b8cec8287007c0de846d0df611942268db91b4601de1348076816f00c41b8842300f21c4438787ff10221e0c3cc8d9e803f06f406b801f016e030405c80c31baa33d41888cff00ce050c21c8e0724c210e419385490cf619bc7078e1724a212e46d2805505fa0b3c1148a910be2389a21cc4691c1d050e0de801f017e02e40618cff00ce03046ea8cf5062202dc06b86770cde0ed43fa85611c0e32c40a18e270bce10646ba8da5087215f42e38a4f07f62c1a703c05304de02d23fac1bd08ca1fd20a1c3b51962385c71385f1028533d667f84051b7532c633b866f259d1fd600f80c3017203040de8da71c2e375467f840524ee36ea0a1c3b50cee19bc6588da4803f06f406b8143080611942b0801f19ea1fd465f92611b0f1b5c36c84551c2648423fac06d037a119420e91df01ae00846d087f504524c1a3fac4030fe933d600f81bd01ae050c23285610dae1b6422f84511c4e33d413e8cbf250933d60368465083a008406b8229241d293e1f483e31c0d007e0de80d7028611942b085670aca12bc036841d06f20dac20c841f23be007c131818b00c2012404b87170e36203c3ff87970f06293c701926107da120a65fc06d083a0de401084190db209bc05a80cd03a5293e0248d9f149e0ef20a1c01f062206f406b8143089a33d465f8e0d2476361c7028e1f08aa385a702c27d2605361e69c83270cf619bc6d182fd059e2a5a65fc1bd028633d422780d7089a15942a480d71c1e131425c81231c4108a633b866f04e618ec67585e28287007c0de80d7028608a493b8e0d247611a469c8565098a048c70c42298286007c13181bd01ae07742b284af081a32ec6c6822905a2383491d8d38997709f41669286881b035c0ee85651c2a103426281231c550b361378cbe845306f406b81dd0aca12bc00f826300c2062c02480970e3220443a783111b1a0764114840705a2103416692ec8973494469d42cd84e60b32206ce152476350a168c18b00c20b42166c049012e1c5c40787971c4a035c0ee85610ace15948e084830c7a0fc431b8e2b098a38520eec46908da38520a1c01f04c601840c58049012e1c6c3ff87830e32204418881bd0a92035c3608e0524ee32ec0ee8565095e089c0a183bc844f0f9c70b41438e9e1ccc030800b001a0dcc0a18229044614cc19285eb235d077600f826300c2062c02480970e3220443a78e0524ee0774029861d0e361ffc3c183110166385c1f39215044608cc113887f1ba5089e1f380a10166014c030818b0092025c38e87e50ed21c6c3ff87830e3220443998717101e1e5c113933f2609089e05080b300c2002c0a181551b0e0aa46b9863d23b6077e2b3848883bb381430e83b5003e098c030818b0092025c38c88110f1e1d3c3998311059a187433783b50cee179c18882630316018436085230a3a10242f8840d04522d44113860d001207640ef81dd0b8a050c65984b89c0b06f436b86d925424a347028e1f08da384e13e92849c0b007c13180610316012404b871b0ffe1e0c38c88110e9e1ccc0de80d708123814059827d0aca12bc70983bca51b4a846f7801f04c601840c58049012e1c6c3ff87830e3220443a787330e2e203c3cb8311037a1024946920ea543007c13180610316012404b8717101e1e5c0de80d7254209bc7028e1f08da18dc2b0863d1c2e159c9934e0580a6) (q (ReplayFast.packedGroup 6 0x8341948d85173218ac1ad847d0e2b162463b44098316113405980ad014e0b442aa8d3f1b7e38a411884cd0e29051e38c88110e9e1ccc0c58061242237c420481468e23062c22680610d8232cc6d48da31b5a155459f8c830aa612bc18485670ade12cc6b287111a4d31d600f86d70db231d40a38c83179e0f2c63f861f0c9e321a0a3c71910221e3c399818b089a0284053801f00c248446f8840b0622107c2108423028e382c68181550082022a63ac71910221ccc0c580a1003e018406b800b028a08340aa8d8516122d461ad81ca96131b6c36b85891ac606c463b4b078f0e368243fc18b089a02cc053806108ce11ac7068da104ce025c38b8719101e204438687330e9e1e3c3cc840b0002102443ecdb7080a08b467d823300f51e6613380a1014e018420f84210846380c67d8405008236dc987808c8f0f08346c541bd803e19dc33783b5037a32c42f387871b3a0d1c37d4787876a06f4658932307ce114400f806101ae01240c580970e361c743ff87e50f061ef439084af0f0e033c3cc806d083a008401580b504da044467c47998e361ffc3c1871910221e3c33783b50cee179c228801f00c21e649828e3124b2171c20587f5a612108c6cb840519d91e661dc8c7e8f0f012422883e7076a32c438d87ff0f061c8438c88110f1e1ccc38b880f0f2e062c33786770bce007c3cc878700da106420e841f06d6121492793048f0f1b5c36d858907ce11441da801f00c21e1c98292590b8e10446d48d650c3e4bca3ccc6d70db6162400f8e2f1afa37c42b793248f0f007c030800b06e20ee40a28d73036231d2390c3b5077a0f041b583710b86496470f41bd837a37fa387c5e7068f171c63f41bd87ce11441da806101ae01240c58347264611bc04b87170e32203c40887970e661c3c2578721037a02b405381110e2200ac2b392f6837b02b400f80d703791c86030818b0092025c38e87e50f7a029c00f8cf925f212dc96e470f8e361ffc3c1871910221ccc38b880f0f2e062c05080a707ce114400f806101ae01241de83c106d6002c20d8149028a107c1888155090637c42b381b10b8e07346b24347831602cc05680a708a2018406b80490e1e12bc1a3809704c6099c6d48d97096e08c46938715805204421a3c70f095e0d1c23380b307ce114406b87170e321c6c40788110ffe1e5c399878300ee4c142e086350c7a12240eb85670e230284056867b0cde04540e8835b05e91c3e233818b0166029c1f3845100c20124209809704c6099c6c08d9706e2101411683bd19da08cc3c384230e2a4c42209c0490e321c6c40887ff0e661e0c03b83bc868f119c0c58451003e018402486db0dae1b642c48347012e098c1338d811b52365c6b284050ade111c676842317f50d1e23380ad07ce114400f80d700921c6438d88110ffe1ccc3c18077077a12bc0de81d79c5a12dc6a041bd8222062c05980a700c200a406980df046205240a28311269501de0c5801f00c2002c1b881490622360200fc01f1c0206f438880770e1e09ec943800280ef104c0eb81bd01ae01dc2b08565003e0d1c36d86d70e42383a388c413241e1c3c0de80d700ee1c42390c4c50b19104e0eb8077003e104c390879900061c3a3ccc01f00ee06f406b85650ac2075c20987210df6115496184af00c21b6c36b826f0e1e0d041ac82c905de060c2c684c51b6e34d413292828e43035c36b86d904fa381431b8df3067e4cf432c441383ae06f406b80770ac21594257801f0db61b5c20986fb08aa1c3c3888185261648ec262858d0e42083c6c6472180c204d49048d2d01b248d437f47118ac2159436d867b0cde1b5c1388359067e0d042c6835309920be2387c1d7037a035c03b8565003e18fe6f9923b098a34c40918df8882706f400f807703be104c2f6c6d70db2171613f92848827007c6b741df81ae15842b286db0dae32c4262858d06b237fa0ebc077003e075c0ef84130872000c6fb44398dae1b64709441383be075c90741df83ae06f406b80770ac2159c2b284af003e0184024845107ce077c961830b0df6000c6d98dcd04ca1904244879d0ed61c8404b813f10fd0c2e13e830a83bf0f9c22881d7037a035c03b85610ace1594257801f00c2012411386fb030a10e409f809703be104a21cc66f076a19dc2f38438844f0f9c024830b04fe35ba0ebc01f044e075c6504183826a060c92f8d6d0a470bbc1a041d7844e09bc06b81bd00ee158465f92c30ace1594257801f00c2012422883e706161bec0eb8df51b720d641a082651ae60b241778183250634e20ebc01f009201dc0de80d70aca12bc2b08567044e09bc1f3830b0df6114403086db0dae0dc41de877f0f06203c3ff87970e36120c21184070a46025c09f88811612381c28481d68a474b0c1328cf1122214760668e068617114431b863b0c7a17042914227876a01dc00f81bd00c2012465886fb08be0c2c28e82270f061ffc38d809703060d1c65b8d6c868f0d646fb422788be0ed406b8565095e01241a3836b06e2170c92c82270781170e036841c8a3b09a46d2434788be035c2b284af00920d1c1e1430b803e0ed403b8cb10df6117c0de80d70ac2159c2b284af00c201241f3851d08260c2c2e385c31b3a09941ac809703063592185c04900ee06f406b8565095e15842b3801f076a32c437d83e70a3a) (ReplayFast.packedGroup 6 0x158465f8df483ab1c6c3ff87830e3220443c7873300024b0c00f806101ae012419885650ac212bc65f83bd03aa002c1a44331803e01847178dbf06620c3c70d463f87ce0ed4000826f25860c2c31f8dfa86170f9c06b80490aca15842578567061518fe00f8dbf26320c443888e1a8827051c000826f2586014c00f80610092104c68280970e3220443c784b31b661bec1878df500da34ba259c147000209bc029801f01ae12cc38e87e50f7a0004961801f167e154c188856f1acd104e0a3800104de014c00f80d70db61b64209863f1ada033c05a806700da33dc2238df50e43108c459463f8a9218fa209c00104de051c31d85c10c6e18f49618053003e035c20984b3819e23cc05a44138a920f9c1da801f00c2012436d86d70b1212cc2098d67012e0c4403b871190f62c1420c841d073a0ff2259c56f25e6239494f4147800209bc06b8147044b0d641a0922f05de08921e0c46b1bc90c3e1b8930883bf0ef40058371021234e20a3c30f028e062c38784691be5051e18780012586077c00f8147065f36cc6f986fb23be4aca0a3c0012586077c68280610092025c38e87e50f7a1c644088733061e028400f80d7028e0cbc90b8dbf08d236da197d2c300a601843608555167e320c2a984af06220c242b3856f24e632d42598d671a5204440e680d324b90c3e0ef8001003e018406b804907ce0c3c0c581890e1e1bec69884651bea0dc438887910ffe1e0c1e0430f80024b0c0ef8d05003e01840248097061e1c64408878f065e37ec37d84651bea0dc4388432f80024b0c0ef8d0500c2012404b871d0fca1da438d87ff0f061c64408874f0e660c3c050826f00a6007c39083110292002c004930504461704119832e8e434b0c6df846503ab1c743f287690e361ffc3c18717101e1e5c9618df103aa36e2187c3e703be000400f806101ae012404b871b0ffe1e0c187872107830f046f147218a920ed4337867909c23394698430f80c2012404b83b50a9211bc050801f242e1c743f287bd08060004137801f0aaa154c2588569061d0f06137805305d2243410380290b82045c25783c083bf0004961801f08da11ac38781df0e2b37cc90b8db68e1f062c0c68dfa8c7f1b6c36b81ab0ade1c520efc1df00024b0c6d88de30ad7007c90b41df88ce11b405080012586018402481df012e37041318dfe882735b41318d6683bf077c00083e704de014c06b871700ee203c2e087970c6a081c31e82e90912159c209835b03a1104e6b68d791a4612dc20941df80024b0c00f806100921b6c36b81ab0b12077c04b8c770ade37ec1318dbe83bf00041f3826f00a61c5c407879700ee170431a82070c7a0ba4979811f1a7d01de38d87ff0f061c64408873325f64c1403b8df48003000413880d7067e0d4c6cd80d7000209c419f835325bd0036035931311cd00066c7800d000215ac226845108aa113c0ef92108ad700046ce800d003e035c2b5856503be1bec31f86770cde0ed4387456b803e0184234846d08ca37cc37d8df50b8e0dc497d871105a31e040c0c8110f1d0006006801f01ae0004226845108aa113c0c092108003062c006801f00c2035c02486db0dae00042b28561095e060499180970e321c6c40887ff0e661d3c3c78783037a15ac2068d8d00aa477c91d84c505a249e42c69253019e1be6035826d016915ae06b8565095e007c0c080610316012404b871b0ffe1e0c0de8b06881f01b420c41bd80920f9c3904181996209cc02a91df19d61be4188887a8003062c006801f00c20124234846d08ca4c8c04b87170e321c6c40788110ffe1e5c3c78783000236846d18dad06e21fd46cf400180c2062c02480970e3220443c7874f0e2e203c386846508d202cc053801f03020f9c0ee8e0d0f32103c20585f1000221f20c0c66f08da19dc23485e708ca02b43c380610316012404b871b0ffe1e0c38c88110e66007c06b81810622052459b80d3001603642e383bd252a350a0c0c0610316012404b871b0ffe1e0c6f885c725f60602006c1bd081200349718d9c8813114c22780c4801b062c00681bd003e018406b804918ea4c8c04b871d0fca1ef46508055081236a459f88f30aa60c442b78d971aca09b406780b4881301840c58049012e017400f8b09242e477c02a871d0fca1ef438c88110f1e062c00f806101ae10242a98bcf0ad62d441368d3310fe102c23d8c8696a349cc6de840b07ee10846da4b098e322044399818b003e018406b800b028a08340aa8d851612033c5a84ca18cee19bc70a85e718fe2cfc64188ef0c3e0c446438db704da21fa63ac01f01ae32c4139863700aa21fc6c992171b2d21fe035822d054202d2006c1bd003e018402480a7016611340068dfb1be606348ef846b1bea4c8c37d80970e2e1c6440788110e1a1e3c388800110fe4c546d9487f880a08b467b8233084601ea388d309081636cc211840519ed003622681bd003e018406b8049031621fc99180970e321c7440887e50e661e3c3de8b0723be1c4463a800d242e1b6c36c84090aa611dc2058c0124e6101422344099c3636fc205840508463402006c1bd0092007c43f844d00c2062c9918097028e2c1c06b871910221ccc38e87e50f7a477c3888c7507e20f7438f87bf0fce1c6c3ff8743015a1b6c36b836b001600340a48311081212bc1eb85c103f2))))) (q (q (q (ReplayFast.packedGroup 6 0x33d2113c44d04e604ec71241df8002035c6ab81df1b6d089600080d71a92077c6cb42238002035c6ac8db903bf48fc0a9413b800202ec203800c803f063c0c98d3f243a3572006c06507ce012400580970b821c5c31a880f0c7a4b5a005c04900ca1c0c97d400180b2000400681df00161bd4001801f041e499a005c001001600342268dd508720c4a05bd301173101de93a8e0e803f48ac6f0400d800200340ef801f000604ea00fc1df001a002c00080d704fe0d0403b8259003e0b240308da505de10e469d80b7028e03640c4929c83bf002c6fb856b00ef002c6928076828749ac6d640778016369400fc20f001b002c0008dd48017000400f80d70cf619bc005844d08a2115422784092422361c2f6922300ee477c91d8df51b4600346e7407788a212e2006c2fd1a720c441678a8a80170004006800b000601dc09dc20f1a0d01de000800d0016000c197400b80021b5c36c800d0caa007c03b8185001a04ec9618d0500c2012400f800b00021b5c36c865500ee077c0c580970e3220443a78733026a050a0efc6fb1be636cc32091df0825050e6e192d3044504ee03b801f001a000436b86d90caa04ea03bc001003e0cc4000806b19820cba006c00b0002035c006827f068201dc21c82e5078101de000814300ee17b20a1cdd108d617b2006c00b0002007c00692c3087211ac38a400d80160034112801f242e0004005800d00ee1cd40a1407788d612e2006c001003e374423587350661002e000801f0cee19bc36b86d9076a002c32a800d000648b42f38185068e3662006c0010dae1b640058655003e01dc9618331001a062c1a4400d801601dc9618d05003e000436b86d90caa0cc400683e700c2012404b87170e32203c40887970f1e077c37d8db30c820c3c47484851a2a37d20efc00b00ee4b0c68280610092025c38c88110e9e1ccc00f80010dae1b6432a833103be0c4411140778002002c00f86d70db2195403b813b830a46ea03bc3b50cde19dc2f38d99068e3782005c00d00021b5c36c85c50002003421c80d70016062c38785650ac212bc2b3822680170f9c0008061009201dc98680970e322044399874f001604ec1888225841e367209dc0010dae1b6432c8222801701840248001261a025c38d87ff0f061c6440887330436007c06b92c510f20524069800b01b20ef494a8d2c80ef000409d80771972096c6ce4077827600340308049012e050c9648279243601da09dc0011b9a36bc964827904490036000801f0dae1b6400692c30276000c32a8331059a062c38786fb1b66119432084139bea17c464042cd803e000400692c30276000c36b86d90caa0cc468280610092025c38c88110e661d3c166822306220d260c286fa8447007c030814916760024145822286634b1459f42cd8dae1b6432a8daf03bf370c0c2c641190d04ee00680b301ae11b409d870f0a4648e209dc46708da003496180b307ce0ed4000801f01ae0124337867902760cfc1a0834305920b9417784e1030a077c12c81d518b2087c59541df87ce00040308049012e1c6c3ff87830e4a077c0ea8deb08264cca0eacddd096e34b20c2c3b51b7e36e469483710eae12dc39492d1077904ee23380b30002018402486d70db204ec98681d48277119c00692c30166000403080490dae1b646d98daf04ba0752006c001003e1b5c36c82cd0caa00340c586fb190e1904197400d80020b340c280b300c2035c024809702761c6c3ff8743001a0d0491682c924e2341a006c001059a0614006813a830b0614916413b800202cc05382cd1ae208c401680610092025c38b880f0f2e0cbc198813b23750cc61f3841b083e121432092fc859b000423682cd031a4caa166c46d00024cac000833104360b3494082611b310b3619880d701660b3419f834308ce0f9c00080610092025c38d87ff0f060d242098e091b45104e0308049012e1c6c3ff87830e3220443c7801f06e24bec20885c1081b0a5410e8b3e869302cc0248dd306e20ef46e484b724fa34b2198c2cd00020184198834904b635fa1a4c001065d0cc605980a701ae0cfc1a18d71045a08cc2338049012e1c6c3ff8783065e0a542e0820f25f6368a197cd831b310b3623380b3000235bc112c00100c2012436b86d91972075604b80770b82196431a400d800215ac6b7400181ae000402992c304de003422681d5059a362497f92e9065e1bec22d8224865f4ba400f80d706620c44707887b19d50b360ea844d08ae1174112ce231c2e32fc2b041d5889a114422a844f081248442b08e05197e38320c1ce27016f11ac707400d801a00043a080b6828f11b471140b7801a37dc00f9217001a3494000400d800209bc029801f00c2035c0a3800d031606240c18359019e1c3c69880b50aca1354033806d10f637cc67b8df5026e02da006c00d0002035c1378224801b051c000826f00a6007c06b81d5059a0cbc1a486fb1bf637cc8ef8ceb001a37d21a4c26f2586014c00f80d7066215942b0840d197e0d241888b3910f617c46758e0c869336dc26a84c51bb634a2198ce111b7e38bc8ef83112636386a197ce0519763842166c0610092051c000826f03aa35ac04b92c3003e0b34259832e859b051c166800083ab051c00092c3003e018406b804907ce104c31f8d05012e1c64408878f03aa36cc37d8dfb061e) (ReplayFast.packedGroup 6 0x34c90e8001003e350c6848dad059e1bfc05f80b90595030e09d83b5248e000400f932300ee02ec06b80490cf619bc061819f00d248740a9818305fa038413681470542018c04b871b0ffe1e0c0de8225096e48da0cfc0c3076a491c0008d611a9235642e3800a83071b6c0cf414380024c5a03bc13b000202ec0a18227003e075c96192eb04b2060c6dd85f100ed096605692c303be487405380d702a600a40698227089a243416483311c4634ec6dd84b700c61bfa0efc0011ab5075e0008143044e02cc053813b01ae077c6ad921d02a600a4070823124c2075a113c0b3014e000405d80d71b4e11946ad8e1702a617c401482311b75077e337813b0cee0ed42f38143000219e47138d5b1b4a388c2e3921d1a7613840eec4b718d1051e3378677076a179c12c82268287029c09d800101ae050c0ee801f03be4b0c9758147243a054c070830d2586000405d8dc11c620c3e2f88e1c83bf00040a181dd003e04ec991830e83bb02cc05680a7000202ec06b81dd19d611940ef85f11c190c3e05980a701ae051c90e81530052038411881d7061b477c185c3131a69075e00080bb24da08942f882d2828f030c22680b3014e000405d80491aae35848ef92891ab2101411680651a8e339c11980970066108c925807a828702cc05680a70276000405d80d703ae48740a9802901c208c4975807d040617040a18465028e0bbe061844d00160b4e1778d38828719ec337813b03ae487403e80ad014e035c0a98029076a02cc101890d05ee170411892eb00560f9c061844d0002012400f846f0836107c0a182d300c6025c38b880f0f2e121431e91bd19c5050e1da846f0002007c05980a701ae075c0a9802904624bac070921d01861134024814300c6025c38b871b101e1ffc3cb87830a3234fc08d8d1c828702cc05380d703ae054c014823125d6030c2268001003e19e490e866f076a13842378dbf1b2234a41ad84b711c21fe203ec0b3014e035c0a980290462038490e8001017619ec33782fd00fa11940a18147831e350c69c85f11a51050e97580010176051c12c81430b8e08966a1811b1a3d051e1da866f0cee179c061844d0016368c1128d3880fb487433d866f05fa0ed433b85e70166029c06b8153005208c497580d3005648840aa83e70186113400080bb0092007c237841b083e0a840a382d300c6025c38b880f0e1a1e5c24284830ade2cfc10e807d18fe187c165cd7d243e340a150c3b50cde19dc2f38e2f1b5234fc2e38224828f4bac1f380c3000202ec024814704b2018c04b87170e36203c3ff87970f06120c28f854b1a860b2c6d642599b86171c6cb4147876a19bc33b85e725d6030c024822700c6051a113cd971a5208961678ae283af030c22680a10166000405d80490d8232bc6b0826b029e4b0c9128d4d251217bc2f58465003e357404b87170e361c7440787ff0fca1e5c3c187690f7a147c19985530aaa0c1c1868569096a12c48d5414f800234f20a3c0970e2e1c6c40787ff0f2e1e0c28c413b861e09cc00080d70db6051c11281470276000411381d704b209cc31b800101ae014c7028e0723d6355c06782a1029d096613981470c6e04ec00080d70cf619bc658805523d602dc17e921d1a79075e139863706620ed422883e719620c2c0eb42278db61b64034806700da339c22387211ab1075e000801f2586014c31e833101ae012470391eb019e0a840a78d5d242635120a3c13b000219bc33c846d08d609640eb8d5b028e48741138d3a84b3000423580a7065d075e000846d08d6119c09d866f0cf2075c6ac8e1b243a34e4113c4e119c9075e0eb92c3000211b400f844d015a029c198827301ae0d2490e81530052038410185c10016098c111c2271a51075e000846d003e119c22680a7066209cc06b81d71b46088c6ac8e1b04ce018c12c41d7800211b400f844d014e09cc06b8349243a054c014823103ae098c1338d9683af0dc403283e70662012404b871b0ffe1e0c0eb83bc869300046af413b82760c3e000825ba552354c03480d70453054c070811b1a2504ee19882730002035c36d830f027608966ad819f80d248840a9801d01c2096c05a413b86620c3c00080d70db604ec0cf8e051aae01a491081531c0e038412d419f86620c3c00080bb0db61b6465891df033e01a40338d59088e101c460419f86620c3c65891df00aa04ec1398637044a098c031800101ae012411480b5003e102406780970e2e203c3cb819f0c7a0cc400080bb080e4704716856f1af504ee1398331061e18dc31e863b0b8208941318063000201241da845107ce32c4185801f012e04ec38b871b101e1ffc3cb878325ea12146ae8e1b083e01a420c43318002035c05f80b9018635d467f921f1ab50c3e000846d003e11ac233844d014e0894131827301ae0cc41878d5b243a054c69d80e1068f046c68d433180020cbe06b8d57243a054c69a80e10627046c68b430f8002035c09d8d59243a054c69c80e105df046c68c42cd800211b400f8467089a029c06b813b1ab2386c6d18259a43a054c69c80d3059e4a72112c2252586096212dc0cd019e05fa12cc0011a9a4874694806901ae054c07082278236342a112c27301ae0894658863700aa21fc6c98d96844b09641398001014e119c236846b044a077c111801f04ce089a12cc0b90186)) (q (ReplayFast.packedGroup 6 0x1e2254c689095112b634484ac89571a2425544a78d12129a208c065082118fe34286aa8a531b1429445278d8a149a18cc6c706310c5e36383168c531a1435744a58d1212922f7d191231d16d634385b48b5b1a1c2d645af8d0e16ba2f6c8070f6517ae40387b08b8b201c3ae456b900e1f421ecc81707b115a640b87948abf205c3a84553902e1ce2291c80f2659147e407878c8a331de43bb44b98ef21d5225ac7790e9912ce3bc873e89631de439744998f961f22244c7cb0f51121e3e5878a88df1f2c39e445f8fe21f8a226c7f10fb910e63f88788883b1fc43e9434990420d2220dc8210fb10d1e3b5834688331dac3f444178ed61f02209c76b0f3910363df87e688131f943de433390220cca202c81f0da90f6e40e86d487b3205436a43d790261b521eac81b0da90f4e40c86d487831ff433643598ff619b21a4c7f30cd90d1e3cf8498801f1c0400743338dee003a198c05312190cbe03586f28123019c048408d80ce0232100c05304010c4e0368416861f01b420d420980a60822102c0530409080e0298202840f014c103423180d608c2115c06b045508b6035822c845f01ac117430d80aa0f52087c051021d04560288114822f014408b408b80ce022a044c0670111023e033808e82270144089411180a204420a6c069029905460348150861701541eb42ef80aa0f62169c05507a50b360358d688597000466a42a18d321db214ac37f23a5096e0008cda84b3000466c42298002335a113c00119a508960008cc68447000465e41df832e0776028874483af1fc43a941d58dd619620a7c0cb00ce022c04481cd029e072a0dec6ef2339067e0288197021d061630c824e8307143434d86b682a7054c0ac81571dfd054e798815b1f29053e377919e828f186422041438afe160437140d780aa0f6a069c02b076103160cb80b481870f3426e40c180d646a205dc0df0589025e0008cc4812b000466640938e3a025a03ec00119c101de0008cd0803f4b3403d400d8002332a005ccdf0003002c0008dab001a01f4001400d80ee0d22000c00b001a007c93d800b01ae09ec1a082e51a22002c06b827b06820b9400092a480ef035c005835919c5007e005800d01ae09ec1a082e500023542006c00101760034005814f003e09dc13f819f0dea35c42f892e4803f035c90e800b24b6338a006c00b0002035c33d866f04e20cfc1a0835325460be2005c00104b601dc00080d70092002c03691df001a014c96180d300fa03040498095003e11942b285c30832051c257836b06f2107c90e84c91a9e355c6b08a4f077a356c3bf855f03a903068ef806d0806000406b80490cde1b5c36c8679018648449118d5724e6030490e815300c600ac20e841b089a119420f80971c1e195406284e10e2e19040c2880f18e21e5c2a58486818701b406b80490306050c0a980c30056038420e841b089a119420f81bd044a075c04b806300be34a46df8cf1243e236a0ebc717101e1e5c0ea83471a7507561f386410909050e00080d70092353c69092251ac2030422f80970e2e1c6c38f880f0ffe1efc3cb87830fce050c2e1836b06f235541f183bd095e12dc2b28d5c8307000406b8049243a353c9128d610182117c04b87170e361c7c40787ff0f7e1e5c3c187e70286170c015836b06f235541f19296828700046b0845f1a9e030436b86d908ca356c32a8d5d0c52061203ec4670871003603b800b23be100c00684b92445003603b800b0286477c03680d70cf619bc33c800d243a054c17e802b083a01f42328d3b1b4a388c27082cf096e2b2a0a1c00101ae119c2e1802b067a4c7a005c00b03064b0c0a1806901ae054c070921d05a6002c0c192c3028601a406b815301c201dc90e80010176067c00080bb258648342f8926c837b34b408d8d0e833f374c6d785f11bc1002e03b800b0872060e03b92cb00ee4bb20a3c00101ae19bc33c818f030e007c69185650ac204ee2be84dc8187035c05f80c1247a33ca006c001263d002e03b80d7014e11ac005921d02a6038418580770166029c06b800b02a600a411880d301c24874000846d003e02b400682030b82030a069d30d265236ba061c2ef1c49003603b920f1bde0dc4226807719720004236801f0662012405980a701ae002c0a9802904624874070926d00c6025c38d87ff0f0619ec33782fd01760f9c17782cd077a1704980840d03a9002e000846d003e0cc4235844d014202cc05380d70092353c6ac8d5b1aba355c12e8065001a002c1f38097083e108421185c10e2e35546738635101e0104046863d0f2e08cc24492f3052a159c6a2834303a101de00080d700ee354c9548069045101de09d80d70db61b6403b80c3258609bc0c1814300da106420e92311c0d030e03b800101ae030c069806d23be10746ab802b02a5034e09d8077000202ec06b814f030609b4990830f1b7201a406b815301c2487400080bb0be2088a061c07701ae030c2b28561076a19bc33c814f243a13742be8ce2818719bc09d8677076a179c99180770002035c024801f0186100c036841d00560dac1bc833d1aaa358492a83e308be0efc48487830ffe1c6c1988096818719bc09d8677076a179c9918077000202ec06b867b0cf2491c06181df243a060c17e84e104da051c03180d30be2496470d81dd1a71034e03480d702a6) (q (ReplayFast.packedGroup 6 0x18fc404870502a5209e033806b053e33020a9cccd104e01b4033806b049a094c140835306b60a7c2fc88e71162220c44081530be2191266ac01b107a333466a4ce78dc2094200dc01b1111070e0338069038518ae348863e81871a7c061440d8c5610349554cd19f1a056477a4cc59ed208e48584b399e0a3c641678f209163019c0348cc51671006e00d835b116233440528025040201ac0349029205e083c73748b186b60294012820100d6339c4588ceb1d2e08448644ceb841a082c75348b1814a0094100806b1161339e1aa835b00ce0c44672cce5047208d47aa4cd199a2019c0348239046a3c72672cf35046e426a669c6910e971a143a54cbd8b2616ba00dccb10606247400d8cd51076239c47ac21d1221239e0358cbd11ce05640ad8f9091cf32f4033806b1df2055c79648cb900a18fa458d0911d0e083c842479d91ce20c200dc06700d2006c0e1c543038e05ea00dc0a5004a080418e86c7014e028c00d806700d2334c4588545038605f41ad835506be03cc00586e30bf21854465879d10d6339447a48cb814a00941008863119633960f78ce48f3b14d43ce4cd3814a0094100831d0d8e1a1403380690c1a339c6748ceb02ee0d5466984f707a62014354869110ed334e036806b10d6239466988f699d71b1c079879d10d6239434886ac8f3b1a1427b83db07a612243ce4ce98d0a218c464854f8a9e46ca673c53b0a6e2322458c31d0d8e1a1442f88b52366201445b83d30a6a22c245bc601116d33960358cd119ca0c448448e8d041e426a672d0931faa0b3c8424ce389f2338624784a699bf3ddc77981591ef11eee34b87ba99b7123427584a699b314f434b810709d603dc25d8cd7a3de129a66ac023002603fa669c21d080e44147f482cf21953346033806b00d23c5c8128237204d3336033806b00d20934129835b19971b840bd4cc9859e396c1068fbe998b33141678f771f7a05747824cc786a60d6c7e19023023e39c2662c06700d240747c2815d1e311c06363806b00d20c646a587009983184c1284cbf87aa10742d64cbd80ce01ac0348f1b203e05747c348e7827a239a5a8c67f05892ce6033806916722d42384c6910e112ce659c8f9302b63cba65dc7630eb52d465a890228e130b643548709101932e6300886c996f218c27b886a996b1c1c2534cb38d361aea658c0230146043a657c0a501320aa2650c70507a91ece3d983d298eb1f9c2524c598f9e0f6433185ae96a33e240ae8f209673055c0ac8efa966f09d40f082028823010404641e783ce07a434142d188ae0dc41e182d108212c26067835b05492c1e816842520552c16210842b1ecd293e067819b0169243623582ee91b700ac07f48c1a34a18fa16ec05105b916ce2c985b290ff108c2108efc90fb1a148ca83210a9d198632284d98e0a202216ec05509b10b5616a866105b921ee13882a490f312641ed482184f6080240fc0ed0679207635086829037028404f8636822f067407381169033131440bc46905dd1fd623187f4902b14241d542ad8496033404642a7855a027c153481382e20b12408c545010e05fa407c2710681201e23684de8fff25541918af28ffb16442d747fb891a139425347f98cde1b8a3fac37f06191fce37286e28767183c32c43a9875200641d947f18d6e19c42dc47e98cfe16f23f3c48907b51f9637386e28fc714b42ba478b8bfa1e2a3eec7a30f9e16b433384a48fb31a8c27047d38d460bda3e8c6eb0b191f2e37586e28ecb1e943b247c98dde071c1b2446f88de0f6a3e0c7c50ae51efe2d0802e8f7b122440586a88f671e9425347b184ee0cfa3d4c6ed0dc51e7e3e287c70f461e7640284a70cbe1aa23ccc5a10b3e00ba3cac4f7094a0e2c225477f8a5e1dfa3c8ccc9069906fe0e281bf01691e3e14682408f1b153c354478b80ca018c3c34789900a1f823c3c5930bed1e0e37786e28eff123c29441c38a8a070c05a806702f51de61bb83f705a51dde020808a8ed7103c2e1837903a5062e0c581890ed5062e0c58fc3032241120c5c18f0316064c7e2476b831a062c7fe4769a4ae1e023aec04b096e1aac8ec81088e471c8c38647578a8605fa3aacf730b8e3daa2c5c619089116162c586df0b091d4e076814c8ea30674087474f81c206540b4814c8bab06640e845cf8b9e1754341474d80ce05f23a2c38307021a0a3a1c54108811d0617d83aa8e7f0d74371473d856a0b0239cc2a90dda0d9239ac1a5021d1cce8fc834a8e5f09cc15240c580a20312394c0af0395099613292448e4b1844371472185561c7e30982528e3b18448d84711834e1c4238dc0ff01c60b0238cc36d07791c5e17d83ae8e2b14ec202471184fe4722387c42b00f11c0e04f809d067d1c0693283d68df70ddc1d546f78a464b5a37ac37701ad1bce044818501151b6e235837706191b5628c84048d83180c1ec43c18e120f02357c377075d125e202851906990bee1be837b0d050bd617a8110829f00fc0b8814e85eb1a8c17a42f385e619d417d401f80be007a24ac495092d1aae22c92408cdb017c98840038006341a2fbc6c30bed17d636185f48be71b0c2f945258d8a14922d8c6870b6116ce34385b280f7017c03d414580c205120a4c06102910efe02783be877b013c1de43c3809e0f0a0fcc04d03f10426025810888170194205407980be) (ReplayFast.packedGroup 6 0x4042688d07b07ce41da449c05500a234441f3915d200215f44494d11a2ca40142be811f20e1343e10690aa9117222c47c4cf380aa014c8738cf321c9342e8ba83f122ed342602a8e5500a63e7c1068f9a9a0b017472c4d018d520d24400488b8ace222a451c5930bfa16ba445c8a3111533a633e867109b9335600e8011236203fa445c88b1dd1228e45183dd0ac6145a46cc5910b59228e45183e91116014c85e820d21d9228e281888b00aa45c22f2c3e322cd17862f286710bc1227e054809b03a1224e08f906e911f1864043844a9117336c680486980420044308860f0759216e0dc8e7e8fef014c7518e9304163aca38ec71d1c9e38cc0ac8e4c8e3b1c7471b815b1cd91c760ae81571c69158e674889f19aa158c28688ab0152026c0e88d051d0a341c08c8e591d82007400880ff0156026c02a805300421ad40058edf1d4a3a541ef820b1dae3ad41d5871d0555158e2b187f7020e342c08d811f113e138c02a851107fa0e2c434885b19f6218242dc48d09521e8c3e2885a90d333ec434485b8a6a15d23fbcd0b0ac6046c08f8d09113e138c02a88a311b20ff4461838b0a6a15d43fb84ac8ac7342c68480a919d2026c0e8889f09c6015442d8563111604941fe888f0716224c42bc697091a215c2544563815a02a4028856290b702a4674809b03a202b4028885b0ac7158c7e74d0b9a16014405480ad0ac639a2685c0a919d2026c0e88d0b020e224c7424d0b815233a404d81d1015a342c2b18e829a1733a442dccfb10b534260548cd5015a158c6804d0780a239aa682c05500a20f9c806811f20f1340e30785b68b6b182c2da4103820a040c37e47698ed201e2674c6e906061ae467491409a0301548bc83e71ddd33ae106820f19d60d6c850489f99b6227c8c34cff891a129267dc69d060232e244fc05507fe227a67cc28f06a133de02a80531d3a33d68458211219d33ce02a805307ca0fc474e4ced841608347584ceb80a23f64748811f20a1231e730811d1ca1229602980511d423f8c08f9054913f227c27e84f91149227e4638503113d33a605680a90d36158a671cebf0242398a66accdb19a904260fc87270211336e05680a90ac1335689d8cd51dce336c08f908099b7014480c4cd58152026c18181d090b721a40dc885a911722940dc888a999b0b3c8364cc9823e04947be489391b206e4449488f918e06e44474cc7841e083484c4cc18c2e1fa41604cb980a6014415a82f8996f185c2df4cb3841a3ba259cc59d0bc52c1e02a8ebb041a42a23e1c7ad0f850d368fc834c960b11ac1864911a0be083c82c490b816202840e848ff8142027c31d48fda40e08020a4c521029123de0c480d902110e1e1c386828caf09840fc46538ca61b7432b48f5831e0422474c1b911cf1e4431441bf837e22e2472c3d508be17ca3dcc45f0f71238e0298203004a02d239bc8030f9e16b20b1c73702c523363518682916f182445b48c9872a23162c985ac9173150c2c448b7872616b245ac3950fb922ce2ce85b69163187c2cb85f291130e7c1d2802e81a7005406948838c160c840f7828904852206020809090ef1a6c3ce486d8fae12d4109486b8d321e72011c0231111215e3d0883b8f5a12ea011c02310ae070c41d801b11e604f447a806b00d240c2418c53d01ee336a011c83100462472413c8270b7116d60f785b490cf03cc253483d81fe0b1a418c01b0dd220c435c869b11c520c6418883c90c7218c78884211e19218e2118425200920f643b84af003632c405380a501460d042b1883c90bf1a6435c483d80d601a4820912f0622041c7f5483191fa152c479479d8dd21ae2380c8790ae9054e2858cb2804721dc42b815300361e7441d891111aa087430082b1063a019c011801300d614f43808f4302b603fc7d148278cfe0b023cec1c300da01ac3ce8545116a239447b821d080e43fa1acc359104b1224252479d83862324435869100ce01a40be80f30d5a239211dc60f0dc5054e42b8153003608ec41d879d0a6a14b4462479d8ace0c74363879d09ee20923cec79d19d1209618e86850d8e01b4033919510060f642fc860d116e153e2a284468477159c18e86850d8e32e44128cb710c614d41ed8489093214d403380690a9e06ac11d81768a9f14d403680670aee153c2a2885f10ce123c41384a48a9f14d4033806902fa08ee0798ce310cd054e00d823b10ce04f40aa85670146026403481528477215c11d8539063a1a14363854f0f3b1804466423b90ae006c03584f70a72055418e86850d8e019c0348831232a200c1ec86010f3a40c411d8f1e906301ac436821d220120be307882b8b3a16e2413c42b08423d820a9c1cd0362408200dccb10606247400d815310ae21dc41e8827014a00941008353050220cc66686910d8e21bc2fc861910560c7c3a5853f0a6622ca415c6910d8e01b40338069105e20ac418863f0b26200c40487cf0e0a16b4324842708562c143a58309167121be033806b04a520ce033806b10b1209e05280250402209c033806b10de20cc42cc61704a520ce413806700d623fc129882706b60d4c363806d00ce01a42fc86e10c3205ec45c890b1066164c18f853f10b210742d6838b11d204f459c8b071992331a42cc68507a920f6033806b0499054e00d883d19aa32c4181891d10b21a4405280250402)))) (q (q (ReplayFast.packedGroup 6 0x36b6014802b046202cc2e14d9f815e02c46cf47758eea0d423e0c7b50f8136ae3018d989b53126c0174da7a5821aa23c3c5fd0f0d1e562a288030f461e526cdc6c30b2e1a343a38d9a9b4b12ac6d1c4890fa936868d6877e83d307a42dc4d9f846200b42e147898d1a1e243fd48b3874622ca6cec4e90f19366e401863e9b330f646cbc8030c51364e2ce8d929b2b1f7c3f686429b271a642ee4d91a38e1a0a6c7c49d0d05363624e810b0fb1362e3ee88029b1317f45cd4d8781ee1ab26c2c6eb0b11360e3de84ac9b0313dc2564d7f853a09526bec0af03a135ee8f186289af3187c62545ed8bda1f842fb4d75872a139a6b9c50f0b0535ae1db8fb29ac31e448ca4d59874e16f2689c29f1a25355e30184049a9b0e542d94d4b84da0aaa66cc8030d5120a6010882899af09e431b48e98a0a23a2434c68f19ad053e36c814e8ebb06443ae45818bfa352a0b0c31f02c106362c08868829306340a448c98bfa2322387c0bd0e1d22c62468cd88d57184432c404f809e1aaa170c1e305c1223e2a2888e8b6717f42d947fb8bf622c23a8c5350ff519b60738750817302e43364d4980c201946ac91df1aae018c6a692c31a924b246b086770cde35aa6b8c685236535be0d080ee82a71b9c0a94d6d887609246b6808d002e006411580b3062535b604f80a1045600b41894d6b8b8e179c4844d6988d213143bc4d6788f615ca6b2c6c511e11c1e38391989ac7071c45c48a78a1e229c1cb88a09abf0e2c1fe4d5d83de182c3fe4d5b84de081a3a4c7cf0e910b8617082048f131e243544d558c9213643144d538d020be26a8c35b1a41195e0ec865699af123466b47ff8ffe0c6c18f896c9a9f0c6c18f896e9a8726c418f8b3099af350c2748cd6932314bc4c84d4b872e16ca6a3c5fb0bfe17f46054d45948e181c6264d4389d2123425e49918a7a14ec4c84d418d261a3c6524d3f819e161269ec6a30d420c2a691c3e71a4534ee5ed861f17bd34e65ed8393182934d6493892d072e24a20b0c53302c134c62d2802e9a271bb432a432f83c20cba077c0ef067933d667a820f1a2534be23285609a4f0a9430982aa9a43033c0e581d1054a0aac31ac5430dd61fda319c633016618d268bc26f0405344602080889a0f13ac27784f318752c1e30485ac8e6f1a342c887370c7d222e2a2817e804300844458d06913f0c14449c2b50589222e68b802100a20f9c80940219a2e222c1f183e70042459a445cd17004234421d6c6750589089e297848f09490086010822702363ba2010c2270232345c1f383dd160e224c1d68e850152026c0108011113e073469783ab06b6002c02985450dc610fc71d8e3f041638e21d6c8931a2e0f9c4458d3100160eb47248d27087e071c69043ad91160f7468b83e7004200441d68e490016026c0088d27011a071c30b8d209127224c68b4d339d4a3ad41058e949a630f9c7424d2f86be227a449c3e7004202b403785c307ba224c0108011075602a404d8d2f238a15140e68e849a5f008400883ab1126111a43cc8790aed34b624f86828eeb12643ba4d298d020bf2693c0a9013600440e581cd011615fc21f87829a4b0a3419083509a47457c1f691749a43050c44f4d1780aa014c8748d1700aa083485d4d13841a427212dcd131d1d089e113825b00aa3b7c688ced707be3ba2679c69f0bc5096e02a805304b634441f690e51a220fb412d805519e5344612d822700aa457a684c8090c51096e1f383e31a22089e1ee802100220eac583888b04b615241ee80210022089c44983af0b7219dc6878d230d6a1452113cfb9044e0f9c72c4227844e342268ec21d0629089e583888b002200841ee83af1126096c2a483ab00aa089c69186b50a2a343c2dc4d198e0e18a2687c05500a219f433884e09a17152c46f4b0780a62c1c75e8d0f21b52c1e58383e71d812c1e02a913300aa2c1c75d4d058d0219d42704cd58d1e1aa2445c0550af315e46858ede8af315e468c8eec90d3457c1f791768b030f8c1f491688af30fa41f3918084b70f74055888b04b615e4000858119aa0f9c1f183e91a0a34748b191390b1a46f443486e29a0b34148b14d1d8af2335412d83e907ce014c876820f2249335612d8cd50af133ce10690b899ab015468545818dde1bac2c08cd500aa347488e83f1223d335637586ef07ce0fa468e91248b03014c2c083e707d2083c8764581841e33ca2bcc25b1116015476f8cd50af216041ee80ab00a634647508ee507be3b4c6828e911a4a16343718869237a3482692c0531d421bbc3758d1d1a43082c7584d1987ca3ba2682c021002215041d54cd580aa3aec75f83e51d791fde30986e28b0302b4054805500a219e433784dd0ac915e602a8eeb1dba0f94773425b8b02222c68283dd0042004468c857904b63b9c1ef8ed50756224c66a86ef0dd61fdc68ec0ab01360aaa2bcc88b0b0234641ee85790af634741ef8d209a47224c66a4d219a3e224c76b4d1f80161b8a68ec5811dd1346e77084251c8d34662c08d1780aa3b7a68ac52f19c1344e1058eac8b03222c02a80510b020fb41f19173201215f408f9074960f015402983e7160e43622c0cd050b02222a688c05321c2083485a4893804200441d786150755160600083dd00aa0144010801d0022224c1d783ab01fe18548d885810af6344408f900b07ce) (q (ReplayFast.packedGroup 6 0x45de351849d057a1a0a3e5c5430f9514068b284ff0a01227e44f82c6a2e713dc543516597ca315c27a8c94977f13e45df50cda19a331c7555141808645041d5515d857a0b122a7c0870a9d450615a82faa2770c6c18c51398a861f92071c0e301ca1a0a899c19b02f1162e2a2858aa24b0cf40bb511f83a205da88ecaeb06522d72882c0e909b943fe302878ca1db1a3c3468c68a1d318143a550e7810e094a872c4fd179d2d9687284fd16c943965be84f116c5382e7008e0a96cb13ac5b250e188d20ffa86dcc5309d631ba86cc4ff0a0e287a867c4ff1499432e28384ff178d432627f84f31479219e247852f10cd42f634f85dea17342f485c50bba17642f627e84eb179542ee5e384f1185542e661484f1178942d652584eb14a1135e26e873509ad42ae2c988b6908b1a445754021804221122fbc21b080617da854c377061542662c985f297ef101c5fb508b9caa1aa2844c1071fed0fe628483f8a10b15243bdc48d0ef536ae3438daaa08b0e5c82250818a12163283dc5090fa1402e80582269dcf150c2c6458183de1602433cee707ad17ae297848d0d2e041c2f584bb026a1ebc0bc87a310cd41e618282c0a0ef0c0c1b250758d3241c6373850f0d6d41be373850f0b1941161ca8bbaa083123c2498c288f731ee48cd4daf9e5e36ba817c6ed23d60da2816c69f0d0634c62d18d30a0571a446fcc5930bfa37e2684cd090b5d20ee41d8800a02317f48085029a5aa1ab21fcc3cd07f14096308844aa0470a2c10c50218936168c708501f9aee120a386cda3044d147e28f870c9a1310746844cbd83de32f431450198c1617f452350118d5232f68d28cbc8bd71a5c2f5500d8d2e318a2f5c1070bd6149a805cda30b65154604984090aa1402618082c0a00b31dc2978c3ca00314d42968c349ffb04d40bc4feb8a8a3f0a7f4c39517e51fbe372869d0fdd3f5634d850d0ed921e623d88788d7b143435e4fcf864230b264ccc990bf618042fe8a6e9f8b14d451f4fc38c221fca2fac5930be93efe36191d511891d263a482189f7b0a3c53c4fb38b2e1a5430f8fa383ee172a2f5c5eb09753e7e2558da311893e6e3ea848707e9373607984ac981337346044f9583de283a7c8c74501ad3e261cb8e069efb136c26e84690ac13dde13e88fc977f140c2778bbe979313f42758bc89ee70a3c6aa4f6b8d1237827b3c28f140d3d86201849b078a0e227aac615074616fa3e0c52d0f8214926f0c321037237842024f438d363cd618086bc9e63183c2dc4f2f88ca103a796c28b0c893c4624d86829dfb11ec77dc28b1aa93be63d192d5094d3bd620184409de70c048ff4ee7a3ea149a770c0fd05891afe35c86bf0d361442741ce83008205f276ec4930a96479a76ac28d0c891fae1d285ba8837106c3f54c038a76300a75ec6c319551ef6232831289cf1a3c3de84e69d671b0c1ec4ead901211342e54dbf8b3a36fa74ec27d04013a5e1e683fe9d2716742dd4dbf879a36fa6cec68f1b393a3e30785be985b06e41a84bfb97f630b2746ce8d0c1a17fc5234e8d97da18045164e8382f205f4065808c9cff123c8cd4e71802e00b41d54c2d985a39b629b852d17cd30b65f48531185920762ce881c9c4b1b0c7124d459a8a17ec3008a48985f1b143618c2e8a0330f42808bc69cd3141461e4e638b2e172a68ccd190951396e144834a9b0314d46c04e558d221a345714e518b2e187c2fa4e4d84da0334154474d80d21d3254fc6910d1e2a7a71dc1d102f538de05980a1055136be8ef840f1b5e1382719c17902fa032c0e8422b84da08aa718ce310bfe180451d4e3194f6183460d4e219c4218042fd8a7e8f6f1edc2ff86010bf628da717c6dd0d6d38b630787f29c57178c2ef8e2988d60b4a459c6151165389e09a85289c4b1b146414e2387b21dbc1a84e219952181c53d4e1f8a6a14b461747b78f6e305c3068a789c3b0de418747b78c0a181c51a45eb8bd61eda64ccc990c0e180c5364e1b8d222b9a64ccc990c1629e2044c03f011138662a58aca9c2f00fc06680888f1b1a143c64e15a56a1aa2709d1a50d51384634f86829beb17f46fa4e0f991614dc6074e0d8c1e374a705cc350a622fca51fca3f0a5a2902689c6131a2523062fe88c11189382630583d89c0f2314412c8250fa93816247848d18b926ce29e89b29c0718241cb8c74936714bc29a89b29c0314bc29d8c008ad715ac3b84dff872e1f726fdc1f30bc537e60f791a697f714bc29d853517f537de4f6810714a537d63008a109bcf379c6de4df38a82160a6e0cdc10fa937c629d83d49bdf0a9432949458a6a25126f5c41b100137a60fb908e8f7f16fc2dc83a70f7d379e96386589bcb4b6432c4de18a3248ca6efc0cf0e520a9263ac68918e937763d584b10265376e08387ab096204b26eac50f0ed90e1e346863e870b0e141c34dd38dca193a6e6c5fd1b99374614086589b9f119c05a4c099812182c3048a34981329b43068c089b9b18042ff8a309347122c2534993932637344c685371345373629c853f17d1264e29d85350a7a264a6e4cb730a7e25b26e1c281049d370624484ac8fcf1f9c2564dbf8d3e17726dec4670c75366e2478d9a9b7747542d748e58d86164c2fe88e49b6f1a7c2f34db5836225ca6d9d1e30d5136c61948d609157008445547678ece0c626d7c0b1021d) (ReplayFast.packedGroup 6 0x242962c32106954b0619892bb856e0b0295ac2a72567185c415525f8c2e16e2918c0f3113d47168e2802ea1ab11b4918508f83ee497a699cd33211e083c10690a4a11f423c10890d4a5570a3c524414d8a860532758c46d1d614aa630a85bea54b05740ab8f18a2ff319c2758c48a2df061c0638344a1d709e41184f8f8d2a07dc929470b862a0ca43854f858d1214f41ec4ef7a1d645bc2e3917e82b33bdc7c281591f1d136626c86489fb3083c7f14eb184fe18da671cce30256047c7fb4e619cc204ac08f8ff09cc33ac47304e5f9cbe04ac7ec4eb182423ac272fce910242397a951c20704060bac9034037806200dc74a4fb59f720f9c7da431785620c5a950c1a502294a7e03180611e354a76373858ca52f078413a82009c67081c0578114833b38cc0cb817881cf039c0ce446388c60dfc06b5295a52a2e840d8897aa52b06e40d789c2a51b09cc3c984de8f7b0de43de528988c211542b952878096013416d52858c26093a941c0df02254a0613e8206a4ff13fc29e878c8fc7152c3f152398dce48e293ec5390e011af634d86bca4f714f407b84ac9ba31eac28c8dd106a137766ee84aca4f31a0433a84daa4ef292c27c8a689483141427f8a40a16b432485a51ff85fe47fa93ac31f07b149ce17f873ca4a3117c9285271853e1bb41b34d998d0a14fc1918d989b2b36542f94195832a0532936c6110c320a9a935d20704093e4617080d71f2200b41758204a4cf115c1b883bc9fb3047c7ec432b86560d2a89ad135096e3fda930c53707b1359e35188de81b714dc6b340d581b60354253525f85620b5a8ead1d5160d385629a84f71c29136626c863ea4bb046c92dc1191d0949661578348a4af143416e5255891a32d665a86a8a4a70ac419482d6a4a317d410d824ea49f1a8465c524b82060b6a924c1e70461491e2ec91aa9ae715046b952398d3648e22c5c0870b1541be2a0906ea13317f484c45f58bfa17d26b1c6ef1ac5356630c8d58a4831b9435548c58bfa2312222c6172431040e02581028887111437084429c131a1c7044c598d0e316291fc53107a548f602191e101fd48ee2d182d2a473142c35b5237851e46d291ac04307551e463c8863e8e7714cc24780f7094e1cec0b0523184e6293a917c1b30a7215d26f2cde50c9d30669178ca70c0a3062917c5fb0bfe3072916c25504a60a5c1184d7f80fe35fa915c041008605da912c0af016218da71dc06900ce38ea224c06700da11220c6c18d1dd9488e08584dd23de136a17cc10b05f147168d991c4a23f01a403380990146447a910c329069546468c885be8baf175c341521f838e1d5a90dc48f095537be0d3833e83d31a842f1400d9bde07a400652198b4216e28fcc09f1af9478e0ca833ca31f478c5d841e98c1e094c0f49092a1f7168479850f989360e22788c6a31e2143368618eed041a43ca84ac8ff0ca9424e1298255053208c2006cd8f0a0200325f4c50517d13d1610e823e801b00346c7c60f0f9619dc2dc4d1f8e1e194a010c69f1b1d00366f7800d0041212647f86528043183c2dc867f0b3e16847708517058a347c07d8021005e3bb402e884899cb339487c8f45047a424a71dc099014638ea7aec33d02f53ce603691f89a3f16e42d0822f1a3e43ec7ae82392141347e68f8235047a3d3a68fcf39046e4252136c5350aed003668f800d1bde183c387826d242e111c866918f0032470290bc099014a0a9290ac0cf03a1463e2dc85bf0cfe3b841d5426d8c1e09b42e1859f0bd1433604d80ab054909b68c78312845b09b4116470f81661c3a68fc6df1a3e0eca0cec19d02213f3614482189f2f02bc90c4d1f8dbe0034307882b18ba3f32635c31b140921ee381887a98bb23fc397470f81420a92006c60f0dda00342a18d1e807300e43874bf780ba3b4a111cc5d17ee31aa006c6ed1bde183c9078f970dc6145c12c8223044a433411e8239012a003414d822ca3f30de40174f978c1e3e5c0b992149f2f37bc7cb86ed1f9944968fc827f24c53e5e307882b0a8a1bb42dc85bf0cb2167c8f0829b07563e5c31d4fcd8c1e193a7cbc0b10086449272bcfcd1f2e395c08f8f7ea41f0a7c12a4def9bde183c9078175242b0b14909c67f0b713f369098e67024a3f32909c11902363a02908c2770461483e30786ed1a3d483693f80949cb70c8472d520984f6080a8fcc27f0c7547be234830ca393472454051e396be0ca457651bd867a05e26f7c60f1bde16f42d0867f23c6019c4558ee1237923363428d9885eb0ad446642f385ea0bca8f1cdef0c1e167c2de4def8c1e20ac6f751d9863a0c8458051998d4246cc3414defa33208cc03380411bdd474e1948b589bdf183c8e0809b015602b431d8deea10f0ddc8dc4e99837248ca745cb01043a2eaa663ce991d16331c8435005a00240128e4ccab043a2d7a8e2c6a31b1d466630791990082019c01091c09b370ac43428d9aa38316e433f859f0b4246f616291bb81f600ba8dcc2b7057200ba8d9c2bb23654596058830ca19b43648b24e999d3243328d9c2bd005d46be88b8ec9041e437a8d6ce6b096e3b7a8d5c27d040546a600587caa34b06e429b91a4a26744cc71951a588ee15da8ccc041010e183c8c8c3ab231f167c2dc4e6d8a6a39b274cc21104163a626b0c329063635828bcc1e90461342e47c8d0b11dd))) (q (ReplayFast.packedGroup 6 0x46862fe860b1429435619280750a7e46841214bc38d0e1a245e14c238b4a08c25e4c4ff18552f0686a8658977f2efc5e48bc109e2308a99fc043075d4cf62ce8e1089bb137406f84d6a67707dc99cc10705b54cde13882a9013a203a35dc303058219d435d5333851e44423dcc4070f7217ca998d20723554cbe36382b10e8d33562768cd4a65b2f945e984ed1795132610690e281cf1324073532b963211e45855329891a1a3c65a5327a64a34ca0f5c1fd03d54c96326864b0dc54c8e26492a0a0ef1ba483b4921a646248c18d8920a6470c8418e894ea5f70c9418f8a02a10f11941bc500380aa421a3f3c6890fcd3b3e76884231d9d1da64319002806302f4018876925f54c863a282d2a63f005c01480fe8e53027c394531d805200b473887bf075d4c6e07e80fb1a614c6602187168197032c04752758d8e49d298bc32916e14c5610e8e50a6270f4c33185ac9f3f0e5c7cf4da981ca36a2237c6090bfe326a0b0c31f08de0582988c0cb261f00fc045530d8e8a0c2a3f4c7e905894c2e8dc930980161a0a983c4f70f194c16363831f0f194c0e3cc85baa60311ec32152a78c221bac8ce50f7a1ee3a8e863820d1de13a7e751856f1d3d43169539053218a15bc85f52a799664a9c10690590ade43d2953ce850ade3bba659ccb321dd495619481af0f2144063768613053e1962274c69709d24952821d1b905892d465a885ba9ea70e5c5834d098cc6469a3f5c59d0fd51a2e0d788e687f30fe463b868b18f21a44568865d056a49cc5cc8f5314be0b140799043137606bc19191010c52202c406872d0a3204cc1a8821105020a3c6848c870bf21bac328510189fe30d285ec629025a1cb440550438cbe30d427f8d19072e0e2c4478c009ea707bc30582890b5e34243eb8519096a48cc09582189b9f142474b468b8d1a31fc3478c5f0d16373c0f9859d0bba4acc1e68a5f179e141c02e882f190e0a2c31492a7042d373e3468c7f0b3a1a3c85e8c5e87f30fe463b4311a262440418890429b670f3459c43f98d1a31fc3478c5f1b66321c6418c3509fe18a440187cf105e31e446288c907160fe45e74db3990636cc5e7868f18be14243468e9718fd36ce28385fb0d222b4430e862910121c143228db305fe0a3c5cc4db380ba3b021bcc3790b851f0629e87c09a0f0a3496247c181ee1eca2b9c52d0f8215cc32f8db294d329f4534847b147131866838c6109fe1414611423780da014c13e8dce846b08dc7af8f3b046a3d4a630cd0718c2341c27c8c28a5ff322c3018c929db7068419e4e7b9da60fb476d4ce399c639ea97ec2b901f60b12728c5fb1ca14be630b85bca1fb12341cb853b0949425e1908e0890cf1b74220454f8d8a1a24433423d8c32153a11bc23721fa08e48524237847a08dc84b52f78dbe05fa976c37705a549de94b825291ef49cc6ad4719a40e080a385c6eb25d9176e20485548baf174c2ed86828ba317442eb46ff8826120a084c3df0e31002618d870a800f11ac06b4005831e012c1678005248a1bfc937800903f10016002800702111c9e0fc872711ed491e23686369dcb06940884dbd813e028431c427984f236f209dc13b09c13b4e7728ed307ce458a772c3df07c63b9261bc4ff0a0a30da8f9c211218543765d48b5506522b8a856cadf174e0ca45a7501b899613043415009943627b41948a049f93133c26992069cf7418c73d81231f913ede2c885cc9ef3048c094812b1ef13ec652092769e0346cc3e94eff821a1a8c26d4d778a8a110243fc87f1f6110966bb8fb7084a3c026bbc42b08423bfa2ecc46b248e176401680d6890b35dc2424f8da15a43741068ec0922324447424ccd9fa2333482c4f839f4a39641078fa09e57080c17e499f9e56267c27e89809e5713c4275897e9e532b14594832917153a9e5988acb06522e524a8cb7106460c6c4a84e898d8e2c2a0afc15f11051dd60dc87750ae93a1e877820d217d38f61f383df1dad38e600b802d075d33460eb824090f314dc43c48e588f615da3aec48d09d2129a3a6c48f0e6303dc2534315a32a47cc18a471f80ce01ac38f44b780da019c1d1844288af184432743718dbe38ea19fc30310d50b4634388e4843f18648d841898cea19fc2ee4181856a40220adccd11f050526794901b02b63e320a2c06700d205dc051809903a2150c3a64139814a028c19f4137826e04e437e40d982b63caa039ce3d00e638e411a8e3e80e708dc11c8e8880e3349c327404f831203641b88457096e14843ae804f05a21e04398818102920514205821f044201c403981029c7b38f4743823d1d4d1efe30a87be9c2719d416045b78c2a16da3f9c6130fe52dfe36185ff0a7e0f624b6cb7f0a7225b2599ce131189256697b8b330a72256297bc5330a5a256a97ac25325e7033404552f18d8617ec3c652ef8b064bb6370864ea5d70e5c46245878c0619121a3c1c70b0d003e1a3800ea45348a42d65267817a499c211876897eb180c3028bf49f7f17f47df47918d221e42974c46b07fd435686a864ea5cb1a8417e52e3843a0c627d1c6951f454b869408d5b0ca1370e18d8329062a0d2c10d8dc2a5bf0a3c96ec32925b31b1c18d91b4a20b441426b52d78086227a969c27b25a308040f182c0a59f07bc45152cd84f623f27a2c31d1e894b2e1e684d6a5931f7466c52c7807e) (q (ReplayFast.packedGroup 6 0x22140fa9245248604241de873f04b50ef636382a5001617e436e878d06ce0c74429829f043e244c06d88bc86e70a94005847108ea22f4489832d8c221ea20fac2b103ea0cb416b410982120ef41b984a490530144671814d11f220a428284f9119d20a641482dd10e522960a682a500a20bfc65c86a30a26338a0a6c2a5029a0bfc7ef414d829a21ca41ac4ff01ee4d4a12dc05500a633d412d8cf68ef703fc162414d829a15249b584e30a122464348919510021eb446f877b11a120a60298051122239847508e5e85bb0a94028835b06a622946758e67059e3b1a0a6cfdf029a0b744148f7f11b920b60288d211ccd20a616e82a500a6014446f84f3020e399c6758fe2829b138c284814d232a200c3d1882911860a946b1882d0e9a235a414c10700aa014c0288fe717d608347ed414d8a123f7c46e8107119e0a940298051003a0044414814d1ac620d407f80f71ef520a646782a500a200740088d63106a03fc07b8e4a829b083c41482a506b6233c15286ef0152026c028801d0022358c2c4883501fe05342a080f70116337a7efc0531f1917ae2a485ea86b312341ac4fd989d633fa7bfc2a5068e20d4028801d0022233c07f80f71efd161e14785869a43014c0288fd91fe120a602980511fae08347ef42a58156026c0298829054a34ca414c0ab26e2002c0548d211052014c44cd0531d0a083482c4829913206e447c81af26e6184c005801d00221f2c07f882926d6143c44f5371a6e6184c0ea9370a6e702ac04d8053055634ca9b8c8990152026c02988f903a206e44884e5d8c3e3b521dec4510779393e04681768a37397408e8e4e801f146c0074ea180a608441058ea0a47f1b1491f536f810e186412a536d8c2e44e2964c60925914756304859123a94a7e18d929e8a4f14bc293536b80aa0ffa206c05500a6014420687d89d5b16447564f778a6649d271ec2111d41348e18e831f126917966918ee90bca45d20c4c67f0cea19ec34085e31eee0622691cd231c7a3b7a9b4c9d9064a24e2321d2e103ee3a9220dcfb308361912239c62108e6190a3aec6b70ce216ea214c61f0852190a0aec53d01ee1d720add157229617c48834157a58609320a4c15b029205740ab8f16a6cf07bc8bdc4b91e89116e22a846108b645ea1d5c3af075618544154f2580be01947925335a66a29fa9b2c289051e29f29b1c6870d12310a87fc68f21fd4716031805f00ca3d2a807c61303a93c46638828f1729218e78891c48a9f0c7c2a740f18cfa03c23b4c8630ed23c3c215900e9b3b18640e9498f931a266c4c789911b3915962368564a6c316340cd8582a6bf1b9c2858582a35b10f43bb4c079d6a19047744beba35a3bba5dbcbb717d60e546035227a44e259a2f9c54b179510a621484210be533a667491c2a6bb012c0268fe6a6b714fc29d897ea6b30c944fa4f1380ea3c4a39ccc5709f232520d1c0af013a068c0cb87391f2d4d5e90e8176909b21340bb4f4980c6017c7a453558dd6150432c8447019a34429a9c53b072e37047a944658342119419e802b0b854a1633a867f0bbd34462238d1108811ee6249813d0f7122de2c888b6a3df06c427c873a9f7f1a1c301927499770ca43998f8e8f674a7c65d8f8e8adb1a1c7df454f891e04f4363854f0f6615b40b0446789ee34521bcc46706f13bfe2ac8efea36718143018c0e9e03080c59b826f049933a68f78ce88aa302948d98f0088b3018429084590aa1489e942897a9e031a8c9138f00803f108c227801e892f0ca424b40f181e234c29a7ccad051e2ec2988c2ab04994a7e1948316a50b0ca44a64f999f3249747e8496d92da14f429a897097d313fc5f4520f8bfa306a6c4cd891739456e0dc81af12b52b9665485fd19392b7656e85fd15c926fe9a78b9d035e26fa86bceb7214e0844106910d1ab6435a4c1c9690372260a16fc2df0675456633a867b0d024922076c0ed02a143fe3488acaa1731a5c5764ed58c0e3b526ffc6091bfd1d36297874c828b0c0c0a24f458c023d127dbc68d1f6d0d1e3778346821311440844e4d8ace0fe2122c2451c991476033851c8e8718443a15093853e4a12840c613241d374e3088dd29ae71b9c6b94fc582e24c427c4c05f253d17ae27585ea9dfb1a3487f4d9d8d1236721acc68906b13b6630990929da717f47c44ed18c1a3bf2703c5fd1c0d3b3686590b89cf715048404d538ace3f12433c54110ce1632206c6731aa50f960c9840c87c339ec76983e907ca0f847684e7b9cf63b341f783eb1db13b368ac83f11d9939ee73d915a9be71bac6f946bb8dd21aea9a8c27b040d4d3e0d881b912e94b2629b839709ee4b226c5cd8b0c51239629b88e4a69b0ca43dd508f8d2a423a9a5d21904050a8e37682a307654d2623b8f9b916e0e4c7cd44bb891a1a3c27b85350d52385440188010f461eb43ae8119097501fe03f80d08deb100437a83fe8ad735742b59232a603181498052478b3a2ce42ee827d248d4d1e15787468f770ac43dd4ffd8d121eca773c6ef1dcd33861399246907720ec35446618cc218fa293c48f19c2149c0798ffc9b9b0e2c6e64dff8a7637fa3e0c6890f813dfe08384eb1efd4d1607b8cb4868f150c1a3508989e6422291bc323246d4d0e30987828e0f14f407b87070eb945c637585410b1139ee73d9170a6833294656861f1955) (ReplayFast.packedGroup 6 0x93c066930e9e732cdc79c40e381c603fa7efc59d16720ddc7154fd9893a3a7a601cc03187214dc5f74c038a6a300a7e3c6c319513ea627f850518713dfe29d8bfe9dd720ac37086dd1d26163477585889ef7185c12a4f39840609bc1274efd819e0aa2775cd69248d3b9e5e085889d9f155c6f24ea18b7e16e48c8867f1b6d001e1ff80070c9d118e23184429d3f1a8c9114e779d7e3ea4092906299d3167c6744de7a3d2038a612c4ff09e6309222bc6eb08ae18446f393549ccf284418e8af695f3284c18e8af89c97152c7254e61a3d245da72fc60924c1392e191927c9b2f10b412049219242365c18f832513dd29de53b831d16a9268629889a09c4f477c1fe49578646255a70ac6a7113d38462378c0e84ef09dc6114bb5802e2ed26dbc04305892ed6162803f1db1236e00c88da905b2ed44168bd49b6317842ef8469247536a632780a11a4d365e191892096ff2dfc91f89a09acf19f42e984e088af1bac22b4bb5905a17fc5da4d5f8a0e2f2a5e4c4f317910546070815099e71b1c6794d4b8c1a4352698c48d0f81040608092e490f3181443c4d298d86326a19cc339016934861918f849a3723ac708449b893623725d9ceed219a47cc1989128905320a49ad8bb29a1f13fc9a24d0b99d62f9267dc6eb19ef15042c64cf580a21f2440781a71ac533ce18e8e08827f07bc09f4ceb95521a445858bd9178e0ac427f86851d122f7c2c986a910061d1c2478bce99c70c6c0dc8db08de31bc48d84cdf8dde4a6266dc1c71dcd1e7e2a2879e99b3336454c8cd9262e2bba66ccb0b06522aa266acffb1d8e047c8344767843a1d9a2f6c21d0bd91d9e2038493027a1d9c2944cb98a721d2a0b1c1630a511cce399934c97c304f48cd4bd1832e04525e0c0a10162072a210c11f041a413a00ec01d1a3610842158e4497733bb480b811f20fd2c1e298878c869b0ca40dc834d0f75002610e800883bb45940ee4a4f849e094c4bec0cd055515762ae8aef064227c20cec66d033906fe05180af037d246698f82c49227033404740f183de357414487d7096a462a008c01101e1218e00888628aa300442a8491180222f02483c011260523e6008904291df004498e48eb802236a246fc0111a612376008902c91af004498d48d180224c2a467c01123311e660088798918700448e048bd80223ce2455c01123712296008902e8f7f00443df48898022222237cc0110df122160088a4e8e2300443884873802247aa438c011239502d600880b4805f004401748658022465a430c323035e0d42411cbe1177612944118bd090a70e5c4be48378faa12247ec482d8c1217f45dc48298a7a14ec4be41bf802202c40df48258a760e5c964865d0cbe2094583482388f6458a3eccdff19b11ea61c5888e8adf13fc2b7479f810e162c0be84031c4d1e1630585fd144d1d9627f87c08e1304f43a68765062d050615782c0827f0504451403b807604fa334c61921cd17366ae81ef051205068bd87d6827f04fc0a086fc8adf37fc6cb4563863a0f4a2aec31d0636281a292c31d0e9513b618f8efc897745ac8b08521208d12965e2904517ad11d66ff87ec88e33d4c6d190fc88cf0e5c5b1440d8c22074a1dec01101fa46ea1cdc0870a8a20440be8ed90052478a152c0cf1a9502a6375864e808f037c088401d9d9e3902008c01101520a94023839b060633ec163871b003a203c3e4439b808e158c2a488ab24ae342a1b9c36d07350d5e32d866519690b762468ffc829b185c41340ad8c2a06f202ac609247d0076152801d002203fc028c6ef2499011e4558055008e053447c835709da12bc056851310ca01440838ff705ba20b2056ccd510021eb42a5849323ce12ec4304055808e12bc1ab814d11f202b4054805110e213bc08388eb0aba152c2899014808f24641ab8047029a23e446f88730d2235c4401880b0f461ed424c83730a92015446888ef25aa119a1b9c5050a56479490188370a8a22f446888ef091e089c210852486af0a9417f8cb91ace246415282ff249e47fc0a688f909da03cc483920110061e8c3a888d084b703cc2334109891a4cba04dd0c11dd608348784053841e3f9a023c14d0152026c02381cd029a014c289814d00a631840238051003a004407f8e5680a7011c00e801100a603fc162805580aa01446824053829a336a023c8d1029a2464023810911f214d428281ab054a21cc02985750f3e03cc8ff4053854a015402980510a92096c20686a30fb20d54694425b854a0154028851311be0bfc89a4109829a23e448c8505232a200c3d1810911dd041608281930e11042602a8d5f044d011e7ef814d114a20a428984af09c623e41ee805500a601440238d0f123221cc46891950d2214d440188091002202c3d1844d0eb212641ab861d251236dc48381f704b617341b98fc720ae15dc73b81050212046c3c286ad0bb50dce0298373023e3a7a1b9c05300a23f942b78fe086af465440087591012113440185350d221a14687805500a60d5c0fb8cf3120d0d5e3d1805500a2096c7d189070d3e1384245932f1109096e02986670cd2129c16d8119023639da023c14d11f2229441484e30a26152448c84af07ba011c43940ab86ae1b8a023c69111a214d48f283731c2a06b40db8823232a202c24c88010eb2200c3d182a5001602ac05480470682)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3dc29e83571f09379e70f9134972f379c07f49f793ee2d2a5a3c6010bf6285a500cb5d1fe229fa2e4c6c30d222d1c5cb8c250c02172450052238d86285c5a38601184948865058b8717064c545794d778cea418a578c5fb0bfe2de2530c6111aee100c555878693e7399c3a5431586360c844f9422194120c7457840dda32a200c3b18c38801f4654400875910061d8c348868505624a7c18a8221265e4a1c06e800e91d33fc419488e914c142e62fe90b89c9f20cc30b8e4ea2ff0b1c66080f30716360a727c5b90cfe393a85cc593166642261c5858a9c9f3b844614117822a045c941809d032e393a73bd089022a4a0c0cb8e7692730c8c18d89388c4b0c8c190891e8b930ca447443bb8b2e18941dd85c89b6b26f40b3496192c206bc6da8b9a99d316746744d678ce2359a1a6c31b06991ece18d87b2904b13dc4124f9f8d1e42e2364c65b0d91099e01282668f7f16dc3df4f258c0623622dbc59f0b6d3b4e0308f249b2b1a149b1413780c204da3cac5350f293626343931282c31b1c0b04d4f8c123e7a684c31b24a9309629a9306809f01940274afb8bf63652477c26f26951b263648d088063108c0184267802e23ba002c26700092bd637592ee95bb30948bf4adb8a763b4a2fbcadd0c0617ec56d458b8cd217dc2c549bd937e17f44b081af1b6a36224b0c973037226f24aac0430e3524a6494831f26b124a64aa831d125124c64988325063a25824abc31f123d24c64ff831f12611b366a789570d992a265448a0b063a2bca544c321063627d24fbc31b0da61b445a2896b104a1f743d48b128d9b353c57a410995121aa440087591006276436986cd0d0a164c4fb8109063a2bcc57d8af482131a1451e8a0d021227ba4fbca890b261aa440087591006276436986cd0d0a0c8418d8a3d13ee2bee24692591df1285658d8a15063a2bea58dc321063627fa54fc4ff09e62c6a544c68f0d222a7c18d8a8892a7254c3ec87fea4072ddc18d8b1292d72c8c18d8b8492a7254c578831f12d548068f38afb063e25d28ffcb2506362e1a855c31b16312dce18d8b28916b1aa440187cf0da61b4459988b52156466418d8b72a3d72e9c8f4c31b169d479e191831b12c1254e191831b12a5112e30c80850086112a8f1c8cd06ae30ba8ecc9d115ce2eac92a8b58a397318489f51c19c4a2fec4664d0f9a1e23328ddd0eb0bc146e602183b0a3433894466519b85f648d28ccc39507262c328c5c35123160d2a8cbc6850b2623042508348908b21143a54c81970e49fc4bb4b97970e2b046268a491fe22c92567cc81172e2b3c59d8ff114b5464608d9016a31706bc9134e1f9c3e324255cd1df210e13824a0c9410a7a14bc4a14941957214cc4a04ad3957a14d4569517b89c616346305165a3a60d2a51eca0b13ea4d3451e516398a23e144e84d0f8d8e196c33286c312c2343c59151359c4a334a882cd8318a941165ae831d14fd03860e38543243e03840bd4d838da6360a3cfc38b0f3d3dfe7bf895d064a27ea7bfc31d063e24b257bcf7f12ba0c8c57b49a393461a0a6fdc58f076a37ea499d04512c60c744995045863e0c945004f7f86360c7c4b94d1d958e3a746df4c3998a22ca45c58d1d14992ff62978f7e97db00ac0894865983e14ec62a4381805a0e044324be79292273449989771a3a258a56bc189078e22aa4cac9950a7e2ff24e0c4f309fe309a4d2cad709ee2b024c7c991208a263a4d0c53317cd265e4d089a50a76265a4d0c53d0a7e2fb24c7c6cb0da626444d0898e934f27044d385391871270629a853d138140767fa81231d6d3fee340867511fa4a1277bc30502992be62038ef689b72be4190831b13f9056626d83f709c103660ac92a501b24072566cacd15792c3e58f853b161d399e7fd8e6698832e6c29a8b8094872af46208a431a3a2e024a2c94512da48844ac4a238d1a288a878c67f056e0ae4873c8891a05435627f8c4492bf13fc625492f92be24bc18f89fc92bf0c9418e895e95ab272c7c28c4a957f2b5427b8abea1830c94502477b805600643bd5097956a14ec5624e8b96f60ca458c4abb8a762a6a557cc0f0a763112555ce8b143514de29b8aaf0a762aea29bc5370a6a2aaa834c1a306ca069c27050638d02441282bcad909ee2b12827c2c1058e03f44554c6b877a0b124edd1d918d6286a4ecc9db06420c6c4ec49db95060c744ed5047a08e26ac29d899ca08f14f4822c53f17e537266e4853d0a7625aa4a2c945157614e44a050439632087460d4ff78bfa29ea6fad195101a14644018e2506963fdc84b900887cb11841f249e59bea27942fe89e89beb18043058ada974746846fa8ba2a05f180464d5019856e24626d9c39716f52ffe3618ae697ab4064521860118812b1e34f8db28bdb0ac42f64a238d1e1a4456347858f0a288c3008bd4960f2de45838b96955b2ab44cc8531136d2ab629f853317fd26d629f8533155926564da853113292ff62998bfc95fb2bf418d832114012bf650b831d15f92a4e4f5831d1525323e9128340968f323c5cf8ad714ce3fc45a3476785621d9a4a2c53d128940b61bb8578a02b1bac3554ffb86360c844fd4ff7974e326c5388b4f1fe3087418a4fe58dd6145a566c52f15993b9646f85de9aa718bc1e885e094ab037c7724a3f9aa628fc2978a548b6f0e842db4fe184a6) (ReplayFast.packedGroup 6 0xe2c1d0839f02050a9635380dd001e1a443618305170e225c660904f22fe0e845788b068283003c06e86a7060a050415282a72666037457e85c8854b1a9c34886a9101a14644018763060a185c4198cc125fa413c1608dc306ee0dec1cf86750a2e135c75f8e7700ba2c0a0a0c00f01ba1a443548809089a1a9c1828141054e0a947d983f508964bc42958e3b209e46dc0158ba90d3e078c1e7851709ad112e18284db03c6145c413855c83c72b1c68e81e320f10fd635383050a260e3e73b910f05162832152cb8715fa488a0a0c6910d52200c3d186c30d4e0c140a085fb054a20cc660904f05820e7c1bb836f8cea145c83142a58d221a9c18285131cee2df45c6917f184905065c38b9f113e330429a8dcc821320449b782a50cd1040e5b88b7b00ba11e41fa400f81ba042400786910d52203428c81030d221b0c4b98b81174a14f42fd8af70e95040e64e828f10c22712007c6910d52042408180dd101a14643538305071e003c23f836e801f17f4361919319a60504007438f8d221aa440187cf1146042408186a7060a0e3c0f7847f25e214ac6e4844b14c214f4505444b8d4e112c44f447f8d4e24844a9889f0a82112e225871a871f17f408480dd0d862e1c4bb853d232621121b7c28f231504261b781090d221aa44068519071e47ac14790ad06950e3e1b780dd19390dbe34886a910061a9c18282c1055e042406e87df06de0e3c85c8421854e4cca1c7c10901ba17f434886a910061f3c353830505820abc1b78f73051e2314406851910021b0c1c78cd30696465c213832916190e3e084869106362dcc3ec8b1886df17f434886a910061f7c361800f0f1a2bf485c89f2801f1a4435488030f9e231434286c30b261d1c1b788a3007a1f7c3c588010eb2465c592934d001d04265d386910d52200c2fe80dd10021b0c35383050d0a0b04157810907b2465c5c541098d221aa440187cf11461a9c18282c1055e202422681ef02123ecc15b867f0cea1a0444f88c50716164c2fe87df071e162c4f7438f8d221aa440188010eb21f3c462838b0fbe22d4675842111222bcc5c183bd078e0e2420190990f0e187418392050bcd042635488030f9e23141c585930bfa1f7c4ac858b142d040e353830501ba04240e788e912ba1a9c34886a9101a1464405872d10121c1440187df0f9e1b0c2fe88a3118a1e2c0f681f112da0a3c7b988610c8a188c3108103128a334a081c31b0ffe227c8ad895b071e03cc23f8103025925b68c989a719a523a635383050212073c474895d92c24192474c6a7060a042434886c30bfa25b43a5892112a6227c80c86190e3600fc24ac253059a0952084c6a7060a34d435380dd12ba1a4435488010eb2200c3ef87cf0d860c1434283dd13f632644748593114623143c58df903da07c41c59079113e1a04157867f01e64a1c0848747095e36bc20f8545092a38ec82783c50712100c3c38acf147e27e48f18307051e4b624fdc6a701ba257418289fb147a151471d888f073a413a51ec6c31a8e28f47b98c0f08f6322a51ecc03119a0c6c5a649fb8d4e037434886a910021d6440187df0f9e1b0c34285fd0b26228c462878b217207c483c82af0e8e0dbc4fd828f1ee628f43ec919721561e3251ec685147a0ca49a6800f25b128f6586847b163927ee60188cd13e70c6c8ff87d91629257634880dd0d86257464c89ef188227ca4f7c6910d52200c3e786850b26228c6fc8a0b13de4cbc2478f9492bb2e9c34886a910061f7c85c8421171525665c387d916f1209e02e8ebe8b6f183c41340dd92b2037225bc5b7096e413a4acc60f0d4e0c14413492d85624cea06ec69101ba1aa4406851912b22c7c5d389fb12ba3fc449649fb9a1206bc91989fa92b31a4435380dd0d52200c3b18959163e23a451e8e670d861f2c95385f919a62c3c7f88a430a7628c2474c6910d52203428c8e6711d227ec74c8b40963f03744ac86910d4e1aa4406851910061e8c3b18613113e370c0798b1f1a2a2cd269ac517227d22f644788bd04792cce3e58a3d8cf641e24accba701bb1a4436185fd01ba28f487c919516664044401880d07161f7c28c892119a625643758d350c221d0c20190990c3a1954140918a9a6b07bc69a8d211b3228b24acc959232a203428c88010eb21a44194925304160d2a87cca3d01ba1a4435488030f9e228c36185fd1242298446685331f2929860f78922947b0374353830510fb227c16082b71db200fc38d42d7a2b2093a084d19510021d6434890110bfa1b0c0848cd3232e07bc51e40dd8d4e1a4416b907914c2465440186c3055e227c07987a3100217f406e91971a2a21f4669831b13f136be3488b33232a200c34286c30b261d1c1b788010bfa36bc3ec9197062a334a6d7d19510061f7c3c586911666404401e85930bfa1b0c5448cd3001e07bc4fa4a618d4e1a4416b9079057219fc33a867b0d020c14599838b232a203428c88030fbe1d8c30990b91b861c7c31a9199209e342c89f8513078a36bc87c42d78d221aa416b88030f9e1f7c4518a6103de282c3ec8a0894c323141c58a6085af1a9c18286910b2617f435488030f9e1f7c462838b20f2227c2c582af056e3b640b8833b0d221aa4400875905ae3ca4210c7d916f50b5e16b82d908423ada91dc539119939de35383051ced2a6e2c58a9aa26b)) (q (ReplayFast.packedGroup 6 0x144435d88970a862efc49c45d98bb24332317c2051a650346329862f0c6202d40e480d08ec3250c26482cf003a1d84559495586060bfc6854953820e3c4a391d12923e63bb20a4c2d30bc903660a4820d01b1132639184c9216d251e0f78d4a928b404c1f69006928742c486f820d1d910b3e73582cf1d4922464488d329273209c49c493f8dde3e3496092cd06c524ee714865292734cb4495c5f30ab6461a1c4c6730711249e7e98fdd04723c2247ad2811a6523a62f28d0a916b0c0c3748368912f49cc80c847f1d9a14545d94895a12643ac6894891866220841b3487d90fa33b4748820f214121f68698e3d2119217602180e28ef70afc021877b075d21161d483e0908740645d948419262468241fd02d075d209e776916907da460216bd2f90c2e0b5c3c147dd8dde1632367c6cf095a35123e1c0f3057e268a16bd22d008210f48d692f30e82027c16b479f813e02bc0e647918e8a475c990427f84fe323a2a7c6890a9d17ce5e785f317a51e1e7208e4707be390a3c0c043058d1d867718ea90be23bc200dc2ff00351c8e1f68e868e37301c7784709a31244a432091808d1734ec5f14625a4e6203a311cec1227a0f9c89b45f79852041c561447988f23e6a2f7c0b324c517a63e18edc8bcf0c7c38445c987c6412229bc47f1955135e3748472896f3704792436586d24cdc1b2447f8dd20c0c239ce130d71119e2c893528897170c8e88bc122e1074e36981d31342263221cc9ab0a6630d2213c4270a7e14c44954427924e14cc5174421936a24fc298894287eb18fc40188050f9e36221e1c6c90e950e3e3638cd286f71f3c3d185ad0cce12aa1b5c4f704d90cce68a822701e61e7a16cc619058a0b6433f85e885b320cc16288f90cfe3562152c6850d52200c2c986c3268e3be20f1c593211223020e9c5ff16fd05061c98466822f1b3c4c740f9813e08c206ec83319820b041cf83a5115502e636185932451003e05c800f09fe2b1205cc00f01ba02e427f8b2881bb037400740f589fe39a206ec4ff171502e6348863f10021d6418d82b106520b640908790801f003c57380dd0172003c8f391d881bb1a44354880d0a32003c3538305017203d407c8b1b0282037408b41418d221aa44068519028248cc72d81b906522d120a0c9ff19c6299207cc0f501721a44354880d0a32003c58d80f9022f474c72d8fbd069503e63538305001e1a443548803101a146405c80f501f22c6c308833b022e1f2c6f386cf1bea0a2453d41178ec2378a07cc0f9022e29b472d83291695045e6ff8a3516260ca472d40f9948e396c1948b2281eb02e434886a9101a146440187a30ec6003c353830501ea185c419889f1982413c6e180f307160e845918b130a7612b207ac00f017203d407c86910d52203428c8ca9051e459207cc00f01721a44354831b01f22d2c007896b010e186418d86d30da2200c3ee838b03a627da07cc00f01720c6c5a5800f0d221aa440180f91bfe480a07cc00f12d503d600780b90d4e0c1407a8c91037235845ac40f58c6a1d8419d8de281bb183c95f87ca81732eac007c0dd0c52203428c80f5001e0a2472d8861244d003e00780b901ea0374312891f20121a2a07ac0b9001e1a9c18280dd01ea0a9c07c8289222103e699989ea81eb1a9c07a860113ca17fc4ee84b7001903d636186a701ea183c4ec88cd001a12dc6f687cb0a6d03d636189ed0642035456688cc81bb003c55340d58c0232f205cc6a7060a037407c800f01ba03d449c862910161cb440187a30aa608cc3618941119a17f42ff8947157a06bc34580f70e0e42f4099816701aa23d439180b881eb03740078685127603d455286290bf6200c5418f77154103d6353830510fa03763538ef701ba003c07a85f715be18a440187df0f9e1b0c2c988c50716162c55a86851bfe2b045438f730636109c1ec40f58d4e184c59980f50bfa2b7a07ac6c301ea2b4c466831b151d03d631488030fbe1f3c3618593118a0e2c2c58537119a0c6c5438dff1509037600786a7060a217431480dd10062a8c3d1889f1982413c54e80f307160e8455d84ac81bb164c2fe86a70c52200c3e787df113e23140798a9d07164d4c54d400f81ea1a44354880d0a32037408b800f051e24848c5411781ba17ec07a86910d52200c3b1800f124225ec89a8c3881bb045c07a80dd001e1a44354880d0a32200c3b18be7266a218208bc0f501ba003c2f786910d862d1c640400f81ea003c3538103860a03e644f8955198103d606e86a7060a03d407c842101ea03e42fd800f0d221aa4406851910061d8c35383050c2e3dcc4198cc1209e370c1cf83a1265503e607a80dd140203d400780dd0d221aa4406851910061e8c3b186a7060a185c419889f1982413c6e180f307160e845928bfd095903d60a0800f01ba1a4435488090e0a113440186a7060a040c1538b47175e3ecc08b81e3054a03d41458b7100ba3aaa07ac4af0d861a9c1828685107e282c4208843140e413c239805d005600641b583cf257e3aec507849b0786123c35682af0f0203e407a87470b360cca152c2a714260a2c88841e38a12078c887828b1425045e35382a5022e14541c741178fd622cc08b91111ff20a2c0838a0c854b2e3c44a8a13020e413c1458bed1fd9040e00786910d52202421c86a7060a0a944198cc1209e) (q (ReplayFast.packedGroup 6 0x19b472b404b87520c0c040800501da067c1ad835d0a86163417f804a833f0c0c28b835481db00140ee80ed038e150c3778cdf037e067c11bc23702f1067e0408543038e03f415f87410fba131c6b140ed81020c0c00280ed0a2e0bfc00d81dd0a02095c16291e10cea418c8018041031a067c14bcfbb23223bb212bce7123c203f415f87991a36081443e4237903e0b120eec0ed16a20014076801b02a303ec07e890681db0ea4002830305fe02042128517038e150c3778cdf0b1212fc26392cd1a65012e37781c70a86162426288e8800b002c18182ff010200140258615015a145c0ee404b846e012c002815106ba0d6c18182ff0a2e15042c4877b01d908de025835b06ba00140a88cf70ef60c0c28082c5056e0bfc5d941c98d16063e31990f682a3001495481508317145c1f54151884a0014025835d06b60c0c17f80810a2e342c2a081c8808b0b1433f925e800b01142ab923d000a012c1ae835b06060bfc16285170cfe16e4370858901db4c8c00f4045800a32dc002855700960d741ad830305fe16ec7478e930b7e167c71b8d5b0dc20c3428b85e50b121a2c40390f6800b0ea4002401f846e095a002c0810096155c1ad830305fe03b414e8d0b0bca13340ca8005261e062a002c2ff0606012c1ad835301da342c2f280050aae02042668195052e130426588fd031617943fa84cd26ba06542658233057e1d14582894321ee063c13584c91d2a3a147748e491dae3b8c01e80c7003d001617f804b01da0a5c040855706060a7c14e8d0b0bca130426588fd07a2001498782c50c6e4a12002c0810bca1334262835306b6006c1e782ff052e130426588fd032a10544a180450b82179425782bf0b9e43dc22d805d1d4a3a1477480c7000903b6040804b06a6155c140830305fe03b40a885e50996130426681a912261c2c3fa90191c6e137c37d470b8096244c17f8303050202040a885e500360f3c3858045858a0114455470b85fe0c0c025828101020d4c2ab81510bca132c26081a91226105480c84cd057e173c37dc22b0ec106a613788fc82a33a246758bd713122eec5148687128d03b6040804b06ba155c1ad82ff053625542f284cb0982133426288fd01da05442c4870b08d618ea0a8c5570606145a076c04b06a60d6c00d80811aa621cc0d4815101da0b1235fc11f1fcd155e2ab889500960d741ad830305fe02040ee86e10b1a48f416282b712b517662bc857d8d1643da0eec5b9105607722abc89505fe020422cc5bb1d260772212c30306ab0bfc1f542d78ab2155c43940d981b21c7212ec5211dc508de11b8f9884af39ac92d8e58846f049408f8f8083cb15e437d80d0832b2514735418b909a176492e83ed1cb1055e80d85e282770ea435f40218042126c01740cb884a21fc7d7404b9086032c025920d0159012e06588430ace0bfc04084af03ca0b145a890190d0219ec33a867f05720b5c117888112da06ac1aa819f032a04ec20a818b09c615f4025823500ba055a0c5c0cb10860bfc18181e5058a406433d867f0cea0b5c5a88881045e08d45d9895d0315079606582ff203248f4749862e8317436451441579442287c4f8873b1249032e421856706060bfc04084af02ae406406582c50d0219d415c8d0b12da0d542be819f032a04ec8ef805d0097062c75a8e751dc63b247748e6b1dde032412e804a8393208c2c440cb8102210c0ab830300161bbc065919f05fe0afc3bd82570afa07240e081df199e110c69981e5046e1a7c6b3901b0bb9095e42190190dde0bfc448415790860c0c00586ef0196467c0de82ff2032342c0ab843f01a1055e685822f046a25745d940cb8606002c42186ef0ace0bfc04084af112a40641d480cb058a1a0433a82b91a1622441aa857d033e065409d818b082a34cc47e896b04ae22941f68eb51cea3b8c7358eef0192012e02584588197210c44a90190196002c37782ff11223f142bf87830c36055c699489586060bfc1d483eb9a16034641380d107de0fac77440d19dae0fc48b340cb9086405480c884300360bfc44a896d0382032c32980d111e925b637788908b930fb42e4495da1b225724b5ced7216e084488d495d89fa292a26ec00b254d077633e867f0ce2167c67482c503ba13724adc5011765210e18182ff0a2e1404421495980560eba49cc6e10cb1229677490bf0422449a426cee9199241f2411c4c50bc9079610281e5203623a235fc8270d7d17668398ed7023e401a154c27b2545063697b884d06cd020644b88230bb22294288818d010106fe0d381be81030c0c3e4805104e2070c939904f005a4844334929301020aa2452c82306060b1c939889701fa208c45283030f9201440e382c10cf644e415692931995229628885d8904714542ecc6bb1d9a1764133927317651766766913f0bb2225c00d879d8b762d442d0859f07791afe67588228bb33b3441392731a15063644b86ed0bb21454181818d0c1e1e7435f866f227106360c688970bb214541d4800b1fd5176635d85d88e4b15141d445d98bb2225c006818d0dda3b341d482590e4917660c688970a8a00341d4418d831a24e444b8515060614440e381c30f9249cc6c281a70bde22920c6c8970d762564766800d24e60b0468582b7031a3b347c685d90662194a4acc8970d76003417f8d0b1d9a209a49cc8970a86) (ReplayFast.packedGroup 6 0x165c4f041198d1a0ac431581f7110a200c400880b14b2299451a87a30eb2126427b8d1505b604644724789948e22144ef44cb8d1a132a3bdc63d116a1dec5a189fd125a2c423bdc63d0f6e1dec442891f051627fa3bdca8b150a1dec3c48a90923f1a3444284d925362d1245ac91f1641165e2cb88b48ed30c743b446058c0a2fbc3068a488c0b181c3028a2c925b13dc768492793ea2c345928ed11639247e5918b25110a2a1a3adc3d90eb63e3a3b4c7691199241e158871c854b123c15247698ed21d2a47ac885125d23a68dc82c4916b187c203847b15f51dfe7e38cd28be34da418e8956863304f418c85f10efd22c61458a18914b1a141e9878d0f4a197c3478691094e2ada44ac7eb15ad004633f8010912307bc0df41bd98323124629861f037922163158deb1f6521fe24684e515b5210695d82048f13101c3c447cd91b222143e647b987ba00123b0c329246d1a561cb91d48a4b1494564869315c1149634a869718cd132e3638524897f1d8485a4223a0a63f6c08f8e9483af041c0fb89268317062c43f89348317062c53a8a0314a2297451c85970f71062e702804b1c4a0a2c420821d03ae1e9c418818b1592088c26541d783ae117c1208e51097d222e3cc90e6910b1d6484748818366392a43fcebd1372266c4d789651392252c4e79041080e1a4c265484196a62a5459e8b1716ae07dc203807521a2244c79e47b3827a1eca2f6c28b0cc106f60de8c4e8997165c2f644bf80ea304a0aec1171446057485a87610995057651187b70d52200c40087a30f6a1d6442084bf02ba21fc3a689cd080e266243fcc4d080e2fba420ca230d522024382844d10061e8c71288410f1a24a44978fb30c3e3cb448f874d13c11d8630387610a4a2a7a25fca2302ba12fc613874d135912fe24984bf0a5204f44a4892d138d057662d8c3102ba26da43bc28f1b4d21364268979063e2bfa41ec8db263e20f20b0c53302c114fe87086f4894b308429f89d6846f08dc25241bd9892165c0de45f78d1230cc62785f717e2101c69b4767994e30745748c6f14fa274c5568c850ece2d6a3dcc61f0f7121ae419879890a73f142c6484382263184421484d86460c6c4b248438a26395a0e9c9971322200c40281d2907f0bec696483d8b4e3642411d2a7100f144c8e547f58d8e199458c86af16511fa632e81be8b971f74401852b0d9624848b18ef50f1110e62c885ca819710e429e80ca8fbb315429e89d48f9348845c2479f85363b54526477ba2e62a323b4c68d0d222afa3b0c6c50d8e13cc59547418d221f6225fcb25097e129a391cb150a762c9238ec68509fe123c680470b96020c7c4bd46fb9f6a396236dcbdd1776101c5e646af872e36947a9462598f21ab462245dd8a76380a2d1d2c32375155e043839d1b39151e2a3812b024239922a3ce7d02463f2a065c52f13750076065801d02361da2265c9c121b5132608f8ffe841302cc10444c79ffe046483644bf92c603dc592436398e6041c576435586c60d5224dc90d0c9d116e4bf8853130911666629106884b236c99f43eb9dce0bba1d3c5170a0245421c4c11d1fe908e688190af04723d921b7cc890a5e315a1b1c31d06422bfa018cec9229645248a780311ed10d56501831b14310d4e2d183890bb90c565a48ba106522b6214ec25302ea1b8a110c31504410a6e62a8d7918a109a6764914f07ce452212bd2f5049d08de11b8257188509866698ade84af0e441ca8c0c846f0e4c1ca8bf083cb407489641dda29a3b1c1f39146837f1a1c6dd41bd935230cc5938bf10f7230a20c5cadd0315068e6398c571162275a0ccc31d1ff9062e63e8d15189104ee36f836102f503b607686070c0a180c51840ed81da29bc3068c0a81db18243058a368103152c5fc4013a4920932002c013010200143e486ef037e014431287c8810304ec00285011a6901b636d85788027001495f9273000a0b0433a8681127e001495f813b24e6004a025cd2325f62592009c04b010203b4009806700da008c22188330d5d03b6040804b000a0b0407692a903150206002808106de0b02025d273009604ee00288770101012e00282c70102012c28b8501247a116409d4151879e0622025c0050e7a054400280810d3621ac0cc829f0582008c34082b90346012c00c883c834717bc8ed907680970a6c14f86ed10e60c34025419982a222d43cf80050dda0d8c0cc834082a349cc37685470476342c1d4815081db1e04801404b834641a444284e0803709a4130910a800b002c002830305fe0204025801b038e06f40568d0b01da358c26284c70bca10fc445819f857e4c62076c6ef038e15142c6401b8096006c07692a907420e9c45582c5003603b4025800501f61efa076c04b000a151418182ff01da0d6c39f8d0b02a210fc44580fd0a2e20fa0a8c51701a103b618185170a021c8a025c00500360204076835b06ba012c0a891e103ba150c2c68d63097e131c2ac819f23790776181851701020c0c00d8005009603b4006815103ba0d6c17f91e1058a19d48319003008248ac9ab833d034249e20eec0fb01fa0afc28b92350a02126c0f286330d1646220a8c08100360014076804b06b6054466d8d630a8612fc2638559046e067e07d80fd057e1e64341415185fe0c0c00d800501da0d6c02581510a02145c3f486e102f2)))) (q (q (ReplayFast.packedGroup 6 0x31445f980c1843a365a018c8b3071617046df83cd11ba373c70e881b04fe0304912848b2382104419e8d190062249c18483072079068e71290ff0d52200c3d184ad114a04de5268119863a2ca201dc1191d1e0464712804b00760ad493982c501e6068c3db82db026d068e2a286150b32112409a413783b6389409b853b183e18a451d88090e0a2dec60a8e5d183504de3db862910121c1440187df0f4612b425388cd0cce285411084db08522bf201dc04b014e04d42cc803b09c6068c00741358cfe167c2d08c6a8077046402585bd0dba1b8401d81bd2116200c2af876317f61b4c15787b7001e071c1b282bf026e487c0bc853b00de04d451d823b0e464b8c60b423b8516410c12041bd8f6e389446690451caa29dc0de831d0862187c5ac41bf8a12336a01dc1190b7a1edc0258e5505823b8416286a910061e8c01d8136837b29dc53d888513d900ee0798d1501f61b8436c800f000a1a9c70587c30ce61a9401d81c70a1206f41a382ad0ab23d7201dc03b1676101c63d41bd99be1424154887c8233012c3538119056a49cc77082c501f606f40068f3121f6222c90b81be837b012c08c82b5058a03ec7709273054e06fc11d85991c4a06f416dc9db12be382c1ba423b80160e2c0258119056a0b1407992730e7a18a440187a303b612a42458ee101f60a9c0df868305d634ca0edc62910121c1440187df0f921e7c62a41bf81461e6208cc04b014e003c00283a5073e22ac16280fb0f323cc4007804b0232138c0d1ccdb1caa29047d4843109fe0a6a08cc00b023104de72a829b18aa17b452641198096003c0538005074a0e7c45582c50d4e03ec3cc80f307460e2c08c81c71ac61cd409b8509177104de352883e8233395401d91050231012e0df859d026e1a8415a81a3009620aa0d1c13724e606fc41789212196068c954823a834704dc0df882f071649cc490862910061e8c0d180f30d9e032c68741bf837e04dc939892103b63a3c71282db1eaa0e3a16dc1db1d1e04dc93982db0c2a38944908e210c52343c40185cb15a9076e0df813724e624841d181db1c4a257c8238e3106e90e3e82387b712be0dd6346874a83b706fc1d181da85b7248411dd0470f6e343a0dfd0cb037d07d63878654837f06fc95481db826e49cc0fa41bf826e49cc15a86a7037e0b1480c923d11b6010c11780ff01ca076c74f84570a2d076e86589210d4e14548768259254e073c94a81db1556416a0face251242411c71888cc83b7073c94a90511d0208446d341bfa1963894490818b1c4218a40f98d0f100620248b18ad5089a1f7430f868d1cc506f627f8d44834704dc9398e1483170a9c6994165835e2dea0aecac518aa22146284137814e1a9c003800f022f3d5400240e3949a396c5c540a78046003a048c94d158a20d427f865d0fb1001e00380571812024482380a680af015c8608966814f029c363874b0cba1a440df81ef13d9029e54b8a050d2207bc1e1409198123dfc4ca8b4f071e2b7a025c7eb0db2038c1624007800e003c002804b0d8e015c82390191a3a3954718874a80af0c7418f89368097411c5948a9712ce2c645028691064a183427f80f70a6d001e04889d718422a0403a84a516be3af40258007055e31cc62b848d0d122bb434b891713ae0d8c0d180f7106213ac3d087ab0eb21eb41a484b1096607d416d84bd06ea04bc0b281db08ba015c02c8136812306f4003800f0cfe0ae415b8005111216ea003c15d000e0b1406f8015012200a411789d718422a041b191c900ea3c2a003c15d00560b1483c800701e6045c87f8c090a4a2f2429b400781e643fc7128007105e1edc749838b131e1d2c4998929097e360a003ce25000a03cc87f80a70c1e3cc4376867704763a3c295838b000e1aa440187a3095a24a474688a4800f138c003415d82ba0b1427492c7022603fc0c5882f0fd6225c21044e9858a057496380f3022603fc0219079000a1fac1fe83b521fe411c5e4866509d22ad43ec8ade89d317dc27487d917f117de2fb8c648ccb26ac5f98c2b158a254c52645f7820e21a229bc6a90f1a200c3d184268a4b24a42f884e91a85109e3638665094e2ca2210c33b060a0a9c213418b93ae3084540836303161082213c4cb231e4432210c0751e0d06f660490ff037a1b4c7bf89311bf243245029305126d06f687f8e2518121d2c2108427132a40ac4cb418b993e07bc54040a78f6e389487f9047014e1d2a0aec2c50d4a0574005883c82bb0b140799079000a044c80c88db040a22241878e8f02ba1edc02585370a4a06f43b385f70315029e49985f111ea24c2051c0a30132029405388e31a65175e347883a8ba313042eb42cd8c2e4c7c2e882cd1fc1174698f8f7b0ba203e607c930e8d7f027c98745d1849e093430b803f172d166e03580670132029498845998c2a16e22cbc60f03a906f60de8c4e8ae70bec474454d8ba246aa167c223199a15341678ec88a9b083435f44cba6ca2eb49b288b08863181c2f644078d1a046418e8a9314f229246cd8a5a82331edc7128bfb0efe26943c6403b9c4a2fec342863d0f6e1dec08c89090ed229cc5228a33109e279c52b8a63080e1a44158862b091e11ec27b85731006200465a834909b215342b487b50b32166c1428291086200ec73f41198c7a1edc5fd84cb0f1204644f189e913ba) (ReplayFast.packedGroup 6 0x35629a8e1f01aa29aa1c6c7cf149a4b3c628437b8c5218fc348905686eb18642a2873f26dd0dae36e836686cb141427f8b1c854b182c448405780ae003a0e9d1490b8e437a02bc091000a015c32f8691129a250456281d320ae18a440187a30e61074e34890ff158a1bbc73d8a971c9a06ac27f873a80af0d9402b85fd0d86074c36985930bfa1b0c31f88030d0e0a941b589671356241c4dd40578c7e200c1b2805713a2387c8808ca91f7e2d621b5d275167e361c59443658122015c192c6ef0016467a0e9c74b136626ac65c8c3c820b182c0824057864a1b0c2fe80570cbe1a444a685f10eca2b1202bc05703a50a965628ad109fe0a920e9c5930bfa1b0c31f91a70e96200c0e9853d0f9e4b3c526432594f6274470d860b064a07bc364927f18a10d5e1b2870a812300c40488c0f06ae0dac003800f056a00c404882c501e61a144e28c79169e06bc0b0436b806211ba1abc00700622e9c048c09106ca0d5c04840f981f212520b2c397095502461b58347056a02440038685163226740b282c501e60584600436b8122483a025c6850ede1dc402583d883a707bc49b40918c12074c4c9830901220e5c36189ab187a141491d41d38c121a1471281d30cbe3934823830907ae0e5c8fa8b2913562f84628436586460c6c4b34357800e1c2a1a3c007001d0c2634283f50cba196c65f421d872a0872183c6630fe90b6e079837a85530ad46bb42918d260eea142c02b1fb1076e3658356831b16940ed416389d634c20aec53302c504be13583e4823314ec6a7410583de0462048cc91104a314201dc6090c06307a003c03b000e49cc5fd815d01222ad45f98b190d8e1a4409740918c1215bc4698c3d18aa2b145948d710a0a11ec34882b1101220046aa91e50e0a1d6414282912602118462888c120220e341cc81ed0416492a003c03b0d4e05740488bfb24e6001c0188adf120a303c4808903193a322c6228c37169e1a448d9862b08f60ac44018809101635548f285690e0a126414082850522041498088e508c206ac0498409031a03cc99486ad0aa906360029273058a19fc15c818d00de020c21a8433108623e41c58f60812305749398031012200ec939803115be303c4e28c9d1916311423d862b101612640d8836a84ff005c01688f882bb4404003403ba4e6057401d8691158a15bc55a403b9c4a49cc0ae803b156a2fcc58c812f98360ac42c9871d180100ee003800524e604bc13f815d0c7e200c71286850ade0aa401d8c51158a2ca407d859305621d1c2458c35092630ac284869f25950576018812f24e62b7c34882a901e61892097c00705b60a7c9398031012302440978691158902468238091156a307c4ce8b190d2246cc27f93048123411c3048091072e362c348815c85b749cc018868515be27144ca869105b632748d9863f100649d45a742db853e001a154c1c70a8649cc0bc866d003d0a7e14f900e84ff150c0e181c70c2649c46c28d7f0e22344a08cc6c90fd21d2a003d273000e00c46048bfb055209fc0f786c905b630f4282811911990b6e36484ff05b6233418e8b1885b720943ec869115b10aa65fd803118121a145388c370c5220145a786c70ac509fe5358a3b104a2932003c031000e001413f82a903de00140df90ff17921aa440187cf114616d460d839718a109fe56f8c4521aa09fa166c1070bad0aee63290851ac5001e3538006855327b451d8a4d09fe1d02151c39707262f1a003c023000d09fe0df8d6318ca15240838241891a175a11dd3511a65023e4898849011d088618e8a70843b13ec27340e381c63ce207cc03f01f107ee2798d5e83a71a1431f81d30e9507ae059875e83b70aec0f54021804200bc34083cf09c1068e7ce8fa504223962081c1f7189504067538cd9076e4372025c65b119500c60188e4f0095038e59b81fb149d012e35380e3056a00c4419804b21e2001408140e38062012c16281a3105e1a9c0ed8f55176a003c46d80ff01ca038c01882c50096068c08041db8062012c1628617176a111407c8ed88347001484082a31eaa4c3a080c031058a012c41786170d4e2ed480c8f391db203e47aa84dd0a2e073c94a810081f303e412b4101a0a241541068e80809700c465b8031009600141d1927325663954080815d89fe04be8238b2917e626ac62a86c7063e43a2080c04b000a00c441983a5073e23e40799273256639541d1838b0d52200c3d19047084e12b45948bf3189626ac2768c5481c7138c74f8ecc80971a9c018889f0086185c02586770cfe19c42ce886b0b42037c0078f39059a0bf43819211030a029e13882aa8097497c018403b82ba312a018c03b1d26012c01883a3219500c60258031056a0b1401d86a10346002c8cd404b8716012c01882b5058a03cc01d9273014e0e841d181db0c52203428c880b0e5a03cc15a8bc711aa038c02e83bd025e0c9c0fe8100814f0e2c01882b5058a03cc01d882f24e618a440187a30d9e029c0edcd19091606f6005881c814f31547128a89119a18a4401855f165231445c58a4d17e608743c7842d1ee500c601d8e93014e00ec417804b02aa003c002882b112a17e436c82c501e603ec01881a389c63a5c5e44031814e225445987eb071600c40d181db037a31520edcd190a7612345fc41bd9652293487f86a91006157c1458efb0da6)) (q (ReplayFast.packedGroup 6 0x2cc6d4409f85b23a4a044c0d90a2240640028141021213b4515818b252e2084100809f19b202246724109a032042469992970402027c987824d0c3504262889019000a1b8c2bf81091a66080413e842717c5050606c851120321a640028331054e132c27681410dc216246708db08283001407c82a68213262c0d78b7081b31444953901909c60364329863101fb080469940d9850220b4002895119b220a45e18e8901f9028e0208005060a1a6435b86dd10561b9c15f931901370344249409981661e4a047c60302c5010600580050082028c045c0a50132485c38f82aa8083023c00283050116010404d8feb075213ec020808b013600141828feb011e18d41c782ef121a347a04dc0d90136144400281cf058a0ae408984308137026c0478005060a022c02086e5000a4a9c1d481090bca205c1f541098dc207d42f2409b81b2023c00282c50572044c0ad808b0c26001418286e5008213b41d4849b0bc9023e002808b011e026c1628cd90676042431a814082130ae408980050212056e0e7851108610426002867500820c1404586e50fee13b435b895119b22f0c29586131d121b942718659050220b407ed1b515322bbc5b189690bce2d9a04dc005060a022c372808f0fee036431a8175177e14442ad85f30952026a06cc8db238e00141829019057e010406c86b30b4e1a0a06cd0bb1765023e0208005060a022c04780d901fa3fac39282c51d060b846998f97103d03f606c808f0082022c1d48269022603f422b851081fb001495384a081b3023c0458041000a0c1406c8feb0751036604780410849023e00283050116042407e808f1fd60b1428882e122720b1415b822f0a22150c002833b19b234cc387932505de43dc06c81d3144903666998459055a0064189815b17bd023e045810901fa14441629019254e0b8404782b9022600146998f971bbe08ac3a980d88283156c1d940fd800a0c140848041011628ac0a08feb01fa144489c800503ba4a5c6ad820726a2027c0468cd919c907760028d33055a336419d822d08b107265ec82a3177905062888a2b0812023c98f8205081200146998cd9067608ac11c845b1bbe41b40d7814116d5042685d84348117022c020845d2152001418281c903ba136c08483a889b742a40ee82c505c2136a0eec2bf03ba4c620e4c505058a0b840e445058e4a001418282bf26320ea413386b10ff208149368d3288bb117404544e7a42a02bc2534297852e04740948e6a88bb0014182845d09f61b9c27382c505c2179440b82ef016612fc45c44fb977e144441344e788ba001418282bf01a21acc273445d800a18cc34590f71ab64d4422e4493977e144424944a9a52e356c12641dd8d6615e2045c0410952022c8548005084a0772276c6e7233d09a600a895883bb0cec37d81dd04d113a67438ee88953022c0028267040a0f86699928d0af909fe1c2831281170f842548511000a0c1435986b504fe022c26d82e109cf4c342f2408b800a467c16286810bca0bbc18580b301420064155808b0025136e002818a84ff072413f82048953001418286b3057e4c7c98682050951132e39484bf894e34ca255c2b90226007a254c5e503910f861f084a4894f033c15544a5800a0c14162867505721adc08986e70943073c2184435800a034424943e191b60c2c1f0843489270cec66c9150886b4c7c10281c8876717cc8aa4041800a0c14020860f0dca0ecc3e585110fe10ece002830500821b9421a849305b2011437280050765124e002830500821b9430787f088df04d416285b90cea38ba020c041086a0014727846e808310d4002830500821ad416c8045086a0014237c2a704ce18ba16cd23d086614420eed22701ee3ca2020c43521520014249846f0c2e0b6480c849500824bcc0ee446f800a10d424982a721520776237833b2176077491390dd1e523a9c07b8d6a892718cc21a90a9263e08142ec43b39c1a31741d9446f8c660cec345845d99b2446485982111d9510d60028305086a1acc2df85bb1d1e185c33e82a724d634ca21ac43508931b742df4435800a1d7418244338c2a4672218ce5716ca3de44cf81af0a35075e4c181b1035e2da206cc0d9127a261c4c081d7124910b615e91ec88530a248fd4427a0fa420c320905e865b151419641f585de24340fa4421836609b203ec63300f90be635182f888231b14440440d8c0e32847964409881a385c80a440789960a9c319934122550fd63438e5e87cb1b1c50243cf9bfe1f148d243c39b4620c217cc2bd05f10eee61d81b113510e8e24785dc87431a1c29d8694873340541c7c3a90bc90e36610839718ad0dee1518fe880431a8c46f81fd00410946035806704a10dd6079839a86cb03ec45e414182822d821b0c0af016218ea166c00f01ab001c02b80d5059a09041b0936e859b021c2a2881102f603ec07e806904821b5c1ba904f005a22f2120c00b043d035602b8545000a1a9c06a86ef038e39ec6b1917b21fe1524354880304820e343e785b5259e0e646368ae709420b32120c0d500ae00146b185490dde071c73d85450d4e45ec5268a531bee090206ac37b1002200c06a86a71f62415c1b28691056233cc712838d232e387a06ac37b10060e3406a8399071e27b21ccc7cf259e33cc5ac438f8d220e347128a0514f60ac42c9871d14bd) (q (ReplayFast.packedGroup 6 0x165c054822f105e3172117c0310286062c0e585970dd622e430781e70a1e02a417f82df122601d479d820d9e820834724407593ae2a0403a8c208397072c1178565105e0d82117c6eb0c1e20bc76741cb8c1e02a20c5c14322e2062c91c906f03960d2a0c5c18b1eaa00320c5c14322e2150430786eb105e1b8c3fc86790cee19ec121822f210e062a0f3c6eb00da193a0a1c1431e621bac30787f12472143c33886b903971fbc02041438b2e16dc1ad80cf0c1e227c6c781cb1bbe066c0f382430285079e3078df321f603e20e6c03117c906ee3df83ae831718442238d11019b033484a4135837609b4064835082431c3c7cb86f882071a7479a408d891e0cca039c8411f19019e76484c920d900ce30f828f083500860108f551d1e20bc30783a5073e00cc01880af1e62168433b891d192a019c1028f8d020634cc7c680b3014202c41828d510dda21c4862406780423a3c1d28f311eaa00c4057891d0f323084655882f194a1684338867d0216019c05983c9040613843de846d0241019e0108e8f105e3cc41d28f55006202bc48e8c21195617fc62b860f073e00cc8028ebd0cfe0e2c6f286ed17620b1409a80f313ae050419187e68067205437580a925d23792010c1e71d263d5470e80af0062019c34f87eb0b3a2b1c6df827d073e20ac36c8387093a062c19783cd0b8212bc1ee92470c6e489440d8e971b9e38dc04684c300420d04656833d0066463c027c305226100ce36e8367039a0554019828b150100ce027807300663d7c891912724ce4482039ceaf00e629a2027d0a31fae409c7999091213a013c84f4387919e23f21b8cd332662063a0f3c1e7015e0e1a0f3c1e70c66063a0f3c18b054e38dc26f88f721ed063e8958ef10422431a0c5c0af0c2e111492f859d1e7201ae0189341031d019e035806710b2019c0358caf046a2142090caf91911040e6f286ed060902ee0818ac4815f02bc28683fe815f02bc0c186dd0a1a04840c186dd09a2062c90981830d361b5c34180bb0b4232c44448448831714347a14121a38616e2057c3cd0792060c36e86e91faa48e42df92191eaa0e940c591dd0ac21ddc09080af040634ca0c5c1830dba1ba41b888c3071e060c37483710dae3f541bb83b1077a133c2698fc903ce19a40c5438f83061ba436f8d6909a6133c26a913303423df21c3c03126810e0628f840a8697183c70686e508da217c6f242eb817a121403c40398856407c01c42dfa4323a7216cc1351e610ace343860307ad0ab6372885e854721b46ae429f851604fa148c7a90b5909ce2ef85e308d6335a132c19b2429095e34c86b684a743dc9468d32848719dc92f42399b3e0cf2117c5bd0db21a0a0a6d18f059a42b2036c6eb0b0601b40a6822f054247f40028b710a86262c5548bcf17b61ecc585422f829a01b41218be4829b1bac2c185430dc237cc2c2814d047209cc584822f07fe10042358377239a0c1415a88e9074a45e412b42398dd624e42c1414d8dd6160c37086591be634fc11783ff08021cbc1bb8781029a0ec2036cdf304720f74417806d1d1d090e37585830a8637cc048423987ba0ea4068422f8b0a070414f835b07fe11ac439873d004508ae91c850f0a7e35ca0fdc68d1d5a0e1a0fac1b10a7215da0f8c06304c907b68178a7083bb001419d41d38c0e3cb20dac1b511fe0d84319890d0c3a2f2c6a082b517b622bc5ec8bdf17ca16442fe863f234e37e44048a2b089a184c21c82c524a20834023864d10e22faa0dacbcb1a822f6c5ec8bdf17ca16442fe863f234e37e44018809101a07b40f88a2b089a146414881fb0016074c34586270c2606d428a90cc836b0ad4160800517b616443438b71115a22a474481f305d62cdc79c8fb7049e2c2c90383b905020c6c245834b06a21d1c0c381b505661bf20e9cea3087106a6180804082eb1a643f786e500821ae20b1c429174a0a2c508415b8dba20aa0a2c63f0d1a2f6a0a0c0f50e71049e093812b1ca5048636e82a701121be412941098242048c74240fd8bfa1a1c2b683d50716117c2c540d98d1237c2053c6870c1a1f3c2af83d90b6a10bc121409f921636f46be8638811302bc044409d89de13ac61e409b8a8e3352044c09d055501060058005060a0104044809f028a026c06c846e81370224002830500821a6416286810cfe062404d83771c56029c169409b8212027c002830500820224162809b0a220adc16f80fd028205248568f2900ba0e5476b414181320cc496d92848213027c002830500820224162809b05be04240028cd9058a06243408699028206a40a4d0b1222e08447644141a50a34cc23592da8213144407ec2c50d021a6407e81a911fa09f432940fd8a860b14993928481370c1434c86b70dce026a053c0b311f9027e0028305014e010404486b5013e12ac28882b7000a1ca42bf8ffb040212fc37180050e5208043258d3281b31a645a88fdf04ce080413e80b30ef2364a053c0890949028e24a824f019a029a04fc0890589022e9508582811300141828041057e022434c808b013e1a0c1c091c6813f19f446b80a511f9022e002809f11ae022c699409f8d060e047154089800a0c1402080a30d6a027c21288db0112036408488db2032179416980b301f9042600280990291036628888db084a036449d839881b300142f282d31c52) (ReplayFast.packedGroup 6 0x21c443889b117e234c0a7831b0d120f5c3048e4f1205053e4788121a4ca47d4030806500c614a4443889b0cd644ea077d21d082a1a6c68284e104fe02c4077411d80c20194031811d001644e40be824902d640dc0b781210a1e053a0b5c00b22720924373821f0a864db40308063082a3cbc70e840f061e05fc058935f0b0600ac0b581110a1e40d48198fc100c2018c81c83df1cde227409188a7207505fe37388b882fb1b9c005821f0a864db40be91c5082a3d24373805f00c63cbc70e8f471e9a160c1ef850f114e22720bec05f00ca05f400591391e6e091c7ad805f00ca082c9618f3c82fb002c89c824700c2017c11c8f1d1e2e4b0c1058f18823b1b9c032805f00c604746a4929119e236e494784651171047608e829482d30adc162414f8a1606a416341218a8605ac94e411d837a053c2a186e720ea143c0b4811d1d0605f4090816b0b1904862a1806500be018c0bf81c51e96391459b81211e7a083c7ad417d8a1e1b9c3de8582823b06f483a81691212143c0a78ef32272150c02f8063057a05f4781866d05f204747a7832f04f2105479f8f750b8e3db208ec05f06160474786430b8946234a17cc06500be3dbc08e8f0e857b143c030806305f205ac15e8d6d1f0e40ec0948e6e85f3143c2a1929c857b018403282f882d3143c0a791390dce01840328cf71ae605a415e816b08760be68258e7302523e2a15ec44323be0c2c8e8416980ca017c21b843f1ede3c0c0948e44829f44e4373814f052a143c15e833919ee10dc0b48ed2852b1b9c91c81a908e5053e89c85f90a861b9c0a7829505f205a40b7833707760e04153858d1172142c2f2817510310eee1dd805d00be1e1a1ddc06500be018c20a8f4b1c8a0cbc1078f3c8703019402f8f571eb638fc1f184151eb10cde02f80631d12223442388a1113a0c841448cd101b10be62a1806100be018c17c817b1e3638d40e2832f02423c641078f1c85f30a542a1814f22721b9c429850b0352018403182f91ada40c217cc06100ca40fa14ac14f01f644e4373806100ca49b430882f90a1606a419b8295087640fa14ac06100be3b4c7918e351e3a0a542e4841a866f05a476d88b885f31844936854306720be419b43398a8605c42c6433780c2017c7938f231c6a3c741f7841a829f44e42a186e720ea143c15e8cf71ae64d841fd8169029e118c2348ed3078a170a15ec6e70a1e47f42a18853057a0be60b4858c857b018402f817b1e4e38d40ef81231e090a1628786e70fa2244403642399b5a08e20dec47f1235057e0f7815e820b050c11989db200a04120afc15f246502f619b833880f702f4211838100f505668b5918307da3bba095d295039e2262069cef3113d030e8ae92730256042c0698159093a3bfc01480c3037a482414241bd893a042c15e86a305fa002c38c8729021105660ac927325290566095810b0d46034c24e80c324e600840e780970859034e09586a3093a042c0ac8509037a1434939802101a640141fb84e30a9203cc15e802907160be417e84310406168c712844700160eec2a684350da217e4224828108723e5a224c653030a3262223c12b0a121274014810b0d460af40ac81bd05f20bf401080d30862080c71283f70b46143493984e30a9203cc1c5884b0ac20eec21a84470bf2326404c824e888f1b4480280290ca61844140870f087312540378439095a1eac3d1851909661f141a881670aea25c221cc6d1200a30f42ba87750f8e2e244028628886b365480284350fce1c0461e4435909a10d457b43bba00a25844de83bb109a10d66c587fe877740148f187e7077510c60ff800b08590be693981a705ca0a1695b8d32837b49cc08582bd005600542a88def0fa504ae01581bd267d04265dc8109025506f600a849d02160af401586a3037a154417c92bf267a1c620dec49d057a10c40de8284886347849398301093a042c35185171572002c2a080750c2a127415e802b002a1a8c99e84330af6111c6c6830d0166028404c92490de510be2c882a486d34af41b4442b9f3e31ca1ced0f71ab6063a103c20701663e42185c39d07f504ae735812b1fa105967a9866702c9082618582ef005a0822214cc2b0a762fe2213c9c31362152c4dd427d860241c413e441b97c60a2c7b3440b867e4ad21f5c28f0512299a1e4c6c70636125a1dcc3230daa21821d9c31b19f10ebe1808dd50a1601020afc3210c16157c0af8c58874b1a1c36042db8c1214ec1cb82db058900ce2fd803285470a240f782a2873f0c6c3ad43998a2e461a05cc6870171000e957800283971b9c0e5422ba0ea08aa0b2c53b02c901b60368af481d30b2416640a981d202a21c7c52f24350c6618f8318870f1a1c34a43678d8e1d821b0c4ff226902e62fe80b886a720bc775434b8a5e153a199c53b0d5d0b8e27c8f53072e1c3216fc30120ea09f691c804083c717f40f14003a24a000a046c7a30f6a0232136cff31d6a046c7d242438e8a0d4a0f3c3a9046e4d048b641cb8dd20c5201cc0bd0071062e2f487e2828749cc06a41138a7635d46d188b681bb03dc0d78ddc81530b8c089407580ea062c3078ea080eb050c0c581cb0dd622e430781e70a1e02a42cb80dd122600c403a8f628153072c37581430c1e079c28788b90b2e02a488092b3006223bc5d88899045f06bc4eb40a98c1e))))) (q (q (q (ReplayFast.packedGroup 6 0x39c2013c04301a5006e00d802d056a009c00c800b0706218c3a2869d0a2a034200dc0d5000a1c0c068873d01aa0b9c17282b5000a0b240f5830d05a6170426084c50036002c17a85cf21de09dc8098ee9009a06440ac404d809a05648c2910908c2195c937805b03e1006e068800501aa07ac16984c5098212bc18685c10e7a0b9c1728301056a0b24005901b0b9e09dc00d80c904e2349c1558fe50c9d032688d8ed7041e438a00dc3ed032a3a94777935d0322114c778801b1d52195c0ec926f0e4e07c473a80c925723ad206ac0d101aa1cf4180851481ab34f415a80d1099a130417e811300160352089c30d001602cc38c40d5856a133480d85d325c9032e62b8c9513ae0d2c5af40b7974e36cc5c5404b888a183c8bc90eb0532194201cc04b1912060405b8ad101aa2e640258c89022600e463c40b7816e297c56880d5173231fc06592971ab6093c64186130066321a065cad118fe07dc06a8b99167e0cec19490de816f2b4406a8b990096322405b8bcf02fe05f47ea8c7f18be07dc1518c7900ea064a025c03118f2012c0a18b98809700c463c86a7009502de05b80cb18f20f740028b990097012c61a40cb816e00c464440b787ba001405b80cb02274acc52f817d02fd032e63c83dd026a00e601c8c34816f017463f80b707ba060456881a1190d02de37280b7019631fa05bcc7f022631e42c880b7034a297a05bc0b70c26186464384791801069663f811318f2164405b83dd1aba1f5424381a5190e1844600839326920fcc63b83b5076e317c2858844834b35743eb84b503de408a089c113190e01740d28ad106023b020d2cc7f07ba06866418033026b00145cc411380ba31fc372860f019706941648642816f141c28184f1191231dc91c8c5e807306845e78395009604d405b803903de297c0898c7709ea032c02e83cf037230041ba8ddc82272f3c1ca85a9038a30041d481e318be05d40898c7e83c72f3c28590e517ed071600584ec834304d40f78a5f03420e2c1cb8c01111e032a0d0c0b70072012c7ea8c5f091a068401c804b1faa13ac62f41a19c0e320a09ac135009732240258c01072e320c460882507f104d601c85a903422f3c1ca813513761b940de83a9216d06f6308800b2361068601c8fd518be1fbc56881bd072e300430881a10fde2b4437282a118fe4b846f441bd80723f5462f80b7037a0a8463f8591106e16c20dec0390fde2b447ea8c5f0343143c0c9cc77069a2cfa09ac039072a04d40c987a7083a3534641419389c60e5493d41358dca0a848fe8c7f15a216440fb85b10fae12d402e8214819700e44dd8323016e1a1c0658c8903022b447128c830342164c2fe8c7f07b20e843ed8c011f4618746e940cb8122012e20f80b7007218f4476804b13760c8c06583f90c7e38944018f850bfa320a065c05f064613dc0d9862911ce202c40684990a3248bc09a842106a2114c0c982830dee024c10e85da809700e4308804b020a297c63b808709ee18a43ca865f10061f7c0f18c828097012c01c40b7816e322406590050072382c479852b0c220a1487286eb23624afc12c87f9075d02de01c90051c16032c025c04b05024052025ce4d0c7e200c3ef8b3f190604fc0f18a5e8073017c4768c870c0602dc644828f00721b4c80290010a76393431f84d90cc2200c40684550f9e14641498cf9256209ac8b784130832120c1ca88c90e6e18b201ccc87051e02dc6448603037a300401c89bb0646012c43041bd990e02dc6448603072e082c184403982aa321c14780b71912180c27f86291b163dcc4018809101a0e2c1ca855f0e0a1464447858714be11547e78039110502de7128c87051e180c05b81c5137502de6438c830b260a3c0de86030686085c3698b3f027e297c14887d70a324ac40c080b6842f320c2c981bd041603f41528a5e84170c6c59f41c586463e143b78860837b321c1478e010c061a1c0c08ad125ba2cfa0d0c9bb0542138c61a80cb03422f3c7ea850f18be31dc41881b101ee1eac258812d020e06963f78ad083431ee45cc839519060c8c2b6417f973208cc1538c8702fe31dc3038321051230b43b781a106022b440bf8c770372181c61a90050d120f2459f41a19b8e371480283d882ff0a24888832105120c0456882df18fe32ec59f417d97320ab416f8e25190631dc8028c350c023daa06ac2c901aa05f464440d5859203540188c7882fb0c0c19f807282df44a410790f282d74a0c286830482bb06e461e414f8c26223c11e83790c9d04863448714823f0c742064065864210ba030c04d0092085a02fc06100be243c3c587e1100a18a427f88d280c717ec7594061920600c402fc063037a0184032805f11e220e444d832311a6123c0d7815c823b0b7c15640ef8d0e355a031c91b037a04740318181110e215444d89db00c221d419483170ec61dbc72d4063829e018c02f80651ee1018e0b7805f029e018c08f8f511f1233bc678816b11f6226c44388f101de0c6c29681211c9e3fac48182b3122905be6cf87b10472053c030805f1e42226c443832910ea0c0478f416b91c223ec2a588f0823f053c030805f02d606840cd81a51e2a3c1408f8e3482d7053c69791cf00ca017c67e8ed3067a207c6b780290d06158402f806500c63d2c059846d08d2308c484875504063cf20a7cd65200a) (ReplayFast.packedGroup 6 0x34c415403f99f2146407740338e9a00e2001cbdb000a2dc40328015155200fc5ef80e30b82034c0668e8903ee00cc0398be300961b940018bd923622f1c1c38bbc80cb00145b8831b161500fe4c58065064600fa032cbdf00ca038c0698e89002a2aa40758bd90d0e17f41ec83d70ede49940028b711b862c2a075c005019a012c5858be316e20a3c18d80ea80cb0334032804b17c600fc515828d06422c2c075ccbb002a2aa2032c0e317b200fc7448065145503960fb8fa081c7170400a8aa903ee0054002852b01a6033403980030fca4012001c00319b201da069c0d3019a1b6437087f317c60014071828f16e1038e0698617000a005466c8bd90d0e18642fc803f177a2c2c96c80d58a6200e2069ca2b01aa034c5ec800508360a9c0f7801519b20cec84d40d3800a2dc45158bdf01aa2f640698b0b019a17345ed923902e9034e07186e10db203347e180d5000a2f64343855d0bf23a243f78cd9200a0f54072841d01a603ac1448a1d25d6289a075ca0716c216045b640e581aa2f6434380050aba17e474491b5080a281c5b6936715dd038e00282a70836005466c833b222d0356002855d0dc21b640668e2d0c2a0a9c20d80d5002a00145f185f91d12336419d8dcb222640148da8b6108f62da206ac6e1019a1b647168be3000a0a9c20d801519b20cec04986331a764462069ca1f05122e2a066c1cd17ca005467540539f06046c029826c81934a2c0bd40a59af615d2025c47f105e02940258c5d1c19031648580c4814b183c37286588097185c2dc86e50c2e167402580c910660b642df80a510b10326372804b0cee185c2df87f7087a2162052c0cd0eed024e37392390352217a035c05f10061a1471283d880bf18a45e4801500d6373c02f406b8c7e1a344af862880bf03d4314405b80be45ba02cc05f0689013602f80928093017c2914047a66a0a2c1478a1a807f00145b8401b8c061a1c14783b8802b0ad400d8181058a002c01f80470c26005431a85170a0243340248b372312093c326829c802b006c0238613007e002c15a82c5030200540028059009a4c7c79c40599d1201d49538bd901222dbc652898917762f1419183a0809b073c0eb8898808f00fc15a801b058a00540028047009a0f840718f010406186435f404d808e0ad448c4047802a00fc00d8181000a393c5ec804704ce0f840f980e30c321a2c31981e722da07ec69c4047800a00fc0058015008e19f4338868b04a6345c1b840478036393c15a8ee1002a00fc0c080050b36002c43181b4807f002c15a801b058a060439e8005008e166c01f8ee111ae016443185151d9a013202cc6a103fa09cc0c6404da19a430c77682e903fe084408484a7225100fe0028015003606040238be50122002c3508619056a0b1480c8495007e03fc06f80e5009a061469982752491013624a82450132022428e80a305f9011e005801b008e18d400d804725660ad41628181002a236c953933f01220c3c36d823722c1011e00a81810e7a001402381cf03ae226417485170211011e0c085170a02011c0fe90cc808f006c15a82c50302140428b82590c2621bc46b8ee1002a218c495401b80b2060400a801b0ce21a8c3508f310369006e0268005002a0ad41628d331f2e21ec17e804701a6002c02c8181045a006c417818d20422f6498c83bd17ca0244204805a80370054005805903022f94018814517b21e14401805b0f9e4a9c0e4801a809b060400a8be50e7a0ba400a800500622f64035826f23e20134111406b802a00c45ec82b5058a1cf4174832f145608d40f78ccf0445016e0828a2a80b3060400a8005054e106c5f28031214a2f64026c1ef1455012615a80050582060416285170a02012477690cd23e617041749129166e0424067826f039e05c4390404980be001428b85011dda43348f9804900b20ba4172912902120e9c06784e703a218f40cd812f0731006e2da88d91449005600d80150bc9009e0f78c9e8037006c00a80270d42013439e82e91671013615a82c1004e005400d82e903d20df499f8892804f060415a80270589010e1178bb0804f009c005801b056a010c17893188087006c00a804305ce188a021c01b01be005415a8043226e3b0417983e9021a145489f40438036009c00582b505da4c62013c0270036010c02682e900d5013600a8622808700541808622804f224c021801b002a0ad43f7802700161c5c1d486a305da208a013c0750a2e15e200dc2b500361a8400582fb058a010c1d540258c3221ba00dc01b0e7a0c0400a82b504ce1454351800b004e0bf410180a50049009e13382b5000a04e4012c2c5060214543518517056a010c47584e10af64c642199140803715e400ac04d004a006c1bb82b5000a005401381391b6e00ba013c01b06ee001415a8d3d004a013401380c905ee0c041bb830d000a4b5c1d54027802a0ddc0058d3d056a00140138790802b0ddc00a805b075642a202dc3771a7a0ad4002805b019302cc0f583d11e55016e1bb800b22ee0324186404d80360ddc69e82b500b601340759308809b0134268800b05e9016e00d805b21520134064c59d04d1016e266801b004a042c02d8377061a167406440d3a42e34ca064c103000a4cfc44f405b86ee001401391d6804b009400d404da5da02c4088402586ee009401480170376)) (q (ReplayFast.packedGroup 6 0x3cc01b9005060e01ac16d8be9095a16a405b8b190636483c1e9406b804a0ad401e82c501e6050c01b9005060e017c4018b8b187a2ca418d83f517e5010e5b98b8a806f0244017c61323510096166803d004a006401682b5058a0d9446d4025859a009404782b5007a017c40187df0f461f3c30c85a9006e17f42c988c50716162c162901901e61254042802f01be010c01c806b04364b0c90885f525ca002c14d8e6117923452035c2b5058a037c30c849524e60614051897d013209bc00592e51cc2035c1fe4043859a00f402f88030f9e00dc3ef85fd0b2623141c5858b011e40640128619092a021401792730d4e010c22580bc80871d0c802835700d500de04780430a8200f435382cd004a00dc04680850c32043401c805f10061e8c1c580791792089c6284043807a023c35382cd00be200c0128037011a021403782b50aa616a480280b100f22f242899273058a010c90089bf01e602940358111084d02c6353803d011e0b3402f88030f46009401b9019011a021401782b5101a1464058803924e648044df80bd028e1b7c355828106a20b145ce825b171502f68ef91d107f6363428940b1a00a389402f88030b5249cc900806b074a2b92046c03d011e1a9c1668025006e406430c8494806f413c05882ff0016023433480870c324b0c2a2936f02aa0f7420f86f1264a18f4659803708aa43da01bc20d006e0baa046d36f010e15140aa83dd0c32107c11286f1264a18f479d90c7217e00dc0644025804a00f203cc0c301fe23e2024c52d09ee023201ec14300f202f4166805f10121c1401e8ed5019900f6166805f101a14644048705058601e40828567007a02fc20f808f07ba02f44ed8047258a0d441358187019a463422a80c70092120a066c2cd00be200c3e78079007a4b3c65440bd80f20b3402f88030f9e02f2053c2870655015e22a86ff00b500f602b803d00f30b344ed8079007202d4526403d9c4a0b3402f880d0a32202416180d30abe1f3c4ed81050a86023c15a83dd007a033496781ef1cb6357491982891106084c19381ab014e01bc0f98d8520f630443ab8a5525c900f608292a7007216d420f81050ace182c31e838b0e86100c11482cb08a20db4240879b24861df41df87fd007a02d41b940d39006017c16640cd801e017c15a88030f9e2e2c16d8a09259e2dda05fc0bf00be203428c88090e0a0b0c40182b5019a2e2c16d8b7a819b033460f82db18a9033604783dd019a28ec1468ed5231a341c6928455018e120c135818700931e5c0308048819b276c16d8c2f149a011c07540bf93b6033440186290c7e433c32e865b017e0a92066c0790d4e0c144ed8685054e02fc1ec80471b8d02fe074909680f317f43058a7a80af015c02f88030f9e038403c8923259e25d203cc0e1019a276c49b805700be203428c88090586200c2af87cf0c1607bc2da8e5b1aba48cc14480d311061b242d780a7047e084c01a80bf00f21654131871303f1038602b805f101a146440180e102be015c09a853d149904d61f2805f1006276c3428ff707b103865c5853d1436017c4018cf3160102f69678baa816b14bc035407f8722000a028c0e119be358c0d38543000a071c90693431d62070c03f8051017a02d413d8d32817b337c0d381c70dde02cc1e585e106d20d02028c0e100a2337c05e82ff0bdd02f60e380e100fe337c0e180bd01c2337c2a18005025e48349a18d631d620c94003813481c3002c2a187830496071c0bd80e11db6358a09ad341073904be28786ba80e70b24039412781ee20c42758dda81fb2ec47278c9f1d7a2d7c18d8cab0b260dbc07e4113a0ea31a2047c01501e9010e021808f0226051464a41138b524a84089408f808647dc0e78181254204d2021c043024e04bc5a48df30b0a06ac047805f153e200c40687a30a320d5c0a6813912c633e44a7414d971633e45924139906203dc29e8b2d03b636aa047c84d1d7a2c9c5978965011e2d6a097c1270d8e05344268c951be616140d5812f171604e45d6412f909a04bc9a78350825f1dbc3d1812f18e50536021805f101a146440181451be616140d5814d0d9a053c7888350829f2e2c5c8896f0c060d820a6cdf30b0a06ac02f88030f4605345c5883112f50536279868f06360534383887718a9053643b89d4828b017c40187a3187a318c41889c282732e4c0478978825f315c41889d6824f0604021c5a900ae010a089c33b0289010e021833b022635cc0e78315025d010e19d8139008635cc61e81cf084e0c5407b8fab024e3e4a021c33b060a05340219061225a3e9c5e8838882730cec94181391ae60516182814d03c904e6941833b039e04d618a809a825f4a54835411b8d2e4ce2089c33b060a053489741118da249cc6da410d9c4e1102085c19702ed04261bd80028207396c53840f5800a003a049d075012503be281800281d707bc0534041802a0102071c3950005034e0f78fcc819b0b2400740c988aa0baa058c325010e18642a18557209e08f43b580b3016203249b780991aa2019636b814e800703ac4c5800516e203bc0668003055a2f8c0328bd901c61b9c06992bf0dc614ac744801a81df03340d480cd2472038a075c015000a038c06980cd2272336495640e3802a00145b88bd31552038c5ec8687200a2f7c2fe81b907922c2a071c00300cb) (q (ReplayFast.packedGroup 6 0x9c0268019006e0c7c032803d018208cc08b8325008649d420283d30e561f1425987a5005605040d880f70f8249ec0fa813302ce124401a807a805700f48f7804c804700dc0608033004e013418f8065007a003408b83d507ae117c8fa92650ff6029c959800705a249cc01882b1063200e200cc619004e002c10f80870a8a015c011904f005a00ac00c88bc804701a409d8250801b00340118807004e49cc0138005058204bc03980308047003401380552202018c002850905820ae415a82a90046161493c81c1021d018e02a800d00ea001c013803d00c60b2467a80c1058219ec15792a700a20e5c01982c9016201942c9804909d60d62031c03100b749cc013400d807a015400680430066137403a8007004e039c8808039014a001c1c787a7083a03fc2d9400d80aa13e402d80f301ee018c01b8033004e4404934832d001a001c07f80a5201600e2031c02700aa13e429a82ff016200c4024804d00c61ebc76e803880c7123434487a3265e33fc2c7838b1a06001c2c9803280b7009c27c85352202045c012803900ca0134247819880af002c055835f06ba04d2017c005015a22cc03c807c804f009c02a803d005e00dc02b811700ca34843b7828f10c100be0138117005e016c035803d00a2013402b806f004a14ec344810b0066018c3b78d250356019406c845f024212e41468f45262a029c350802501fe0d4c6f0804280df015c026806506360364382841d010a1914019807925d64acc003406b809a009c02d802f00d602f4051406b802a22cc00380bd00660a7c012405b804e0152027c0d50272016a017c33b00de013a013c04d004e0234017808d0072009c035800700ca015c01e80bd0282014418d83a2811b00e4013806b1b2a001c0488065022e03041ed8489007a00dc247813d01ee04140b080b5071e3ff420181ab07160294271886680d73bdc0358f55002901ae30980f8804f015c046814300ea36540128027051200f40328117027201ac8d14143804a019402b9005022e00f47b58042827314bc01c40f9888a393c07c8044822f045c02885ff0065045e08b80070bfa00ca08bc0330c02045c7aa80151dee009209ac36b04a904be1e68188822341348c1852122f904360cd8560820b1a24082400d80420032085c32100ad04162978da08207015423d804281ff009c01240fd80f218cc8a182ff073903d624783328047008c16b8005079a133c26981d50ca61b6430e837081cf0014097803d000a04bc07380f7006d039e3778543038e162407981c70a8605e466d80e7003d03ae777825d1ce9004646f814b02160042001c3df000503a61f1800281c30f9c00140df87da000a02ec05d0005035e27e800281a711f400140d187e2000a066c4f5000503168fc80c480f7113c03d40cb863632ea064c0f3052d031e025840a818719ec7fd40c1807214cc01b400f8802003a05fc4770005001e0038c9e817b001c07e4027800e009a05ac007019502c6003842a814f001c65240a5800e0e32051c007080d0246003884c811f001c1b1408d800e0d52042c007269d01e6003934080df001c8c7406b800e4722032c0071d790186003891c80bf001c48b405b800e2fc202bc007176101560038cac80a3001c610404d800e2d7a024c00718e5010e0038c94807b001c62b4037800e275a019c007195500c60038aec804b001c540400f81a2000a003c031000e003c02f88030f46009462289c521aa00ca007c025188a001c4e28adf0d22435435488030f4600ca003c00f000e00dc01e802500a2322c01c8c45004a2b7c315880300920d1a01ed273001d00de0128b4f004a29c418e8c991a5200dc0128d29007a40144664037804a023c0e386ef24e643546228adf04c218a43488aaf100239ec3d682ba801f00940038685001e0b2402f8803101220342af82c30e0a146401b8c9902c6018404783dd193629c45d38103193a074c8c6832124663f3c135862100c60a4c0c3805b009a104c973848301820cd201bc037001e017c40187a3004a4354622888f0716089c01c4037800e003c02f8803004a1a1464d8ba7193a2abc8f48062800f00945a78055000e015401b81c70072010c02f88030f6a1e8c2a18cfb22e2138c2a48527004a311202ac043006e015431a802500be200c694868500ca2abc02b83d906362e9a02bc0251c21015601280391cce07b401280b51889010e01c80370a86009407a800f15be071c0df8d6318ca17ac6224037806e00940218055010e0e6c2a29081204a03cc007838b00be200c3d18d81188901560128007169e003c02a8025174e017c40180251a521a1418d8e1107b101560128e0e80870094645403d804a30da01bc037001e1bb401e85f9181227948d88691007219ec8148bd4807b00dc0128d29200a09840128221169d00de01b805f100600946948685200a0f649398e66806f017c4068519006e49cc5d14037804a322c01281b9246629c2012c2cd004a00f401b814300862c6201bd2730d8e00f401b805f101a1464404870510060094342803b00aa0c6c1ec8e6d0a76219445d80a709fe0a4c04783dd0b0e0ecc95880571ee5015601e80250ade2dea021c05f10061e8c3e786a72462059201ec02517e600f49398042807b017c402868500aa00e201bc03d004a050c02f88030f46201434282b5058a) (ReplayFast.packedGroup 6 0xc4c1bf81890709031e8a2914f01be3b22061c443003a024a028c59d009602fc05580cd000e04f4070800d029a014400586370bbe031c06185d0829b012c41586e10c6e041406383f70f39033601180ab026a01f205fc0cd015602d405986dd017e01f408f814d02e209520a9c3c700a1053600680ab016a02cc09e80bf01c218dc06182c48267375c6ec8e22824302cc03e86df02650336066808f015602d4059815b029a02fc09e8efd001a048403980ab016a02cc02a828b02a613e407e911482a70a2c0a7c1ef2149048602a84f901de4542066c0ab016a02cc0ad80bf200a06ac0668a4d064248cc3b78c451a8a07bc62c40cd815602d406680b3029a02fc09e8efd200a06ac08180ab016a056c05f815302421a24023814f1c45048627c8a7f0c06048489441538d1202fc14483510ede053c1ec8e090c0e1edc4598c9c829f13e46ec414d817e02ac05a80b3001a40140d58c3d0d12053456c8a6b1926181c1e48b48829b02ac05a80b300d1052e04782892555033600680ab017e02d403d80b300aa011c89480cd222d0436070810c806b02ec61e4003800600d2009c0830025051e2fd806e828b38e400141438112203a099c1df020101569058054800b00144d5409381262ad2066c133019a006a056c3eb069d00d601a916680bf017c01b4041815a01020a0c0b3016904ae00d80e301f9017e02f8ee8804b00940954093804a3a2a003c093000d047608e80068097012c00340b7804a02da09fc02502d504f601291f88277095c003413584fa001a099c1cb000d04be1158006824300940b1411f804a139a04cc025013104662768006813f009404f4089804a022208bc0252429044e012911e8223009418a410b804a3a9a082c0251c75040e01289da820300940ce40ff804a489a07ec025215903e601290dc81df009480440eb804a4a52074d239000d039e0128f9681c3009448540dba0de001a06cd075000d03567ea800681a33fac00340cf9ba6001a063cd93000d031692080068183060c00340bf8542001a05ec76d000d02ee28780068173143400340b58d6e001a059c6e7000d02c63598006815f1a7400340ad8d36001a055c699000d029e3728006814b00945bd40a3804a2c02050c02512f502460128b94811f00945c5408d804a2dd2043c025067502160128b9a80fb00940e7407b804a0a9a03cc025143501d60128aa680e700945d74071804a2e9a037c025175501ae0128ba880d300945d040658d6a001a02fc05f09d1018e0038025239a02cc050809908d601c202fc05f224e001c0008fb9001a356c94b83310d3200a401685a5240e031c03184010a1a127a031c007004a21748dc86690a8a3f0c1534061800e060c29f405f842242fa023c025008d016e012826480b3001c91c811280af009406780c480ab00942ea402b81ae03bc61e4015802a00ac01b40518082008a013c02710f22fe4027c34d1631009e0138c70802b009400a81dd062a013602e8ec8800b00940068ac51716013461e8005069a2ca2026c025000e00345628005095e2e2c1918023008241d40d781070176006c16a85c50ee24ac41a78c5505020a248078a4c803700947944019800e185c37380230082143c3f84005800a14cc01c4005800a31140038c2b015e00540038025185602bc0258b8b06460774794801b051e4ac43b987050032142c049829b0c66191c76580d122a500660128c3d0032073c06990668037001c0258c54800b00945c5800500721b1400d4005809a30f46158007000a0c042858039004a001c5c58ac518aa0a8462587b3165101360268025171606cc1918c2f007d01360128b8b0366159c003802500460c046158c551faa073c0ee805d1e5239f2024c05d1cb1010e07184b6807b2a5c0838b30806f0174774402588fe001a001c0251dae000c76f4035a2ea03a4774403381d612ec06f8110804b037c070915e80471cf401192d11f19008e01192d31f19008e0128f8d04de008a018ce1915b100be60a81f71569009600384d7001a0092015c0bf01a6307a012c02500ba3b02012c025058d009e1a68b5c804b001c35e8ea7000a0c5419380252506009c55381b920ca2a5c3a78310804f041c7fc4025a52e3e32002c0070dce46fc0038093000e00540028153004a3ca4080805d1d7642a410482ef1d72331c0718099009642b2012c005002a0cec86b40239d6e429c108910c803305745c5400d8302001e003803d0d120064012802b005e0032003c05b004e001400380230042012403088950062003400c8025051600f44158e9305820b1436e86e107164a0c04780f309d6215c7f990170a920d6c2c48512800f0064003800d004a0a2c026813f006500be032811f009900ae013800d0c7a4014027802f000e00cc00c8025053e013200cc02724e600c4006802b2566001c00c803d00a200d401b80432602050423a4037807a014401392b3000e039c02b8036806b00f401392b3000e006401a805500af123c01c405581ce014401bc119006500d601e801900a214ec9598007014a17040a080350cbe381c0194035801a18f40818043007a14ec02f8117028237fc3e287ed01b623949448649036e06b412f804d00b20ac420b84190c5a02e443f848f0aa900ae006863d01fa009a011c00d0c7a01e200cc0190d1200f200cc0190046)))) (q (q (ReplayFast.packedGroup 6 0x3962008c011004a000c00d8007009604741d480c7001a04ac088805d10b50096012801b801a006c023804b001a00fc071803d00870044026403f8022003407e804c807b017406b813901ba00c407f401b8022003400d8c5500ee184400f8004804b00f40128c550096003400d8c45158a2ca45f981090c121f32012c03d000e003402583a9004a04ac02e8ed6804b012c1d48011004a038c8a240258022003401283a900220034558805d00fe3b0a01ec00d01f2004401e8c470096017461f83a91a723b0a01ec00d01f20044003804b075200f402e8ec2807b01fc5db4017802e017a01bc01700c100c600b81bc805b005c09d402b802e4b82014c017043d008600b8dd0803f005c8d8401d802e030200cc0d518c9005e0538006802b012c003400f9a66081400b802d0762003a009c23b0291001e0118007002603dc00680f3003a020c07f80190222007c00a81010042034c01b40218172032200ac6df0a8a030400a401f800e03cc00f80290589007e003800d010603cc00c801f0006008404f811f00a61c6a00ec01d0291009e05d807c8047003404340218006009c162401d800e004c07b800d01e602240a18021003a0b1407f82b9021e131a010c00701e6006408f401d800e03cc044800d003e4bf40874013800e03cc0098045011e003400e9005187a06e462a8ac5188a1a1c30183c91651007600380f30031004e00380f3002600661d680308027001c07983ad011e30f40dc814b00f6003400380f30026138c09488c7016a048473c4013829601ec04a808f187a06e4802814b00f6023c006801b010e30bc09b91151b9646d482e80130bf218148d8807c8013023c2758090800f0024006800700460064959808700ba0124764800b00aa04ac76b4019800e008c0189005005600340438065001201747768ec9003603e4021801d01f9001e0068065001200840748007006200643378119007a03a4043803f0d1213ac048805902162fd46fe8acb166210a41cf403f810e006c319829b22ad00f60108009006219bc08c80e9003202ec003800d010e454400d80f901fa119c0494021801a0084047868900d213e403a80a30d8e0ac401f80ab007a02442468751020e1a5c3d087590f5a0d2408d8dfb097900fe032800d010e008401f80f900a24a046ad818f0c3e01ba028c00d0042023c03484f900ea021c01f80f903ee34cc87980e5023e0144167403f801a01d401f806b004b07dc012403f801a000c7d6803d2506019a01ec0b91d2d00860068065007a2d24088831b00422b64631828f0e6500860108c3d0d1240140068ad925fe4b7a01ed00500ca06e401e8c2f010a00845948c45063600fa042c00d00f330ac594834d158900f60dc800d00ca13e403c80850ea21eac28c84b1076600f40964079817213e40dc806500f241fa042c689200a00340328acb16620a3c96e85fb18d901e6001811f013e1c22015c4e3028200aa032c00d010e020c0a480890132019403980790006045c07480bb0de901e60068083010e41b403c80e90176045404d40798372324a032c00d008f020c043804c80130214032800d00f6002407480bb008e3e9489492831fe6048c75a40098012022c03d807900e2011c0a7408b80f601940048047011a3114343808a811b401400686890116322c5388adf09f206e43038321011a04cc05c8c64811740140068603214a07bc4f692dd14090026004806580f6011c032400980f6003404280210012023c04884eb008e051c03a81070116040c046408b804214ac80280b30176022c80b400982060214010807b001a011c00489ed14a603bc3998a0480130084303800900423d5471280ad01524a0c0d140ad958a425c27582dc8153021c0838fef0126006c29d808c80132b2c598800918d90236083848d09d63ff46ec8d2b00a23432042c00d010e020c03d814881074474039406580ba3ad2031cc6915c62d541a6806a80bf0ddc0314025a1be356c0a4401d803a00c42228e4f040a009202dd1af10fa010600d84f90221008e020802280ab067c0114051827e008a019c207004500c609a8022805302a4011402785c2008a00ec0b10045004e0328022802300340ee40038046014405f806509c606ac003807d027a004458480130dc214ac2a2803902da1964006810d0206007405c872500061054019401d8d8a03b4014801d07b2009c247876f022202b404685dd010900a634386891889009e36280ed003a1c042478c750062009c05b4013801a004a001c3fd00050076047814b1c45004e05f8007027a01f402880ab020a004c1008017005200b42d282b70016234416280f300be127c05c901b0289004e0118007027a00445848d328023008c05f800700fa038409e805100ca02ac00682410016033400985731026004431b8243000e01f405580e10016004c770813d0022047c31b801d02e603ec0828c6b049a0784772401d804602fc00380e1027a004408f807d0156003402a80650482002c00980510ae603340b482010462339c08080c3235d004601180bf000e01f405580e1001a015403282410016004c77080510ae603343fb86130cb205cc01c805b022e49dc08981970022055c061801d22aa02046024013804601f409e80ab0d020adc15f811301be22ac04180131db2047a06fc00d031205440a940cd8156) (q (ReplayFast.packedGroup 5 0x318c2388c0480571a1c5758a7f005200ec432802a804b1644343800d0ace06e4802856b004a2bac53f8029007600ae1e48b5c804b004400680d501a201e400880d50ace008c30980390056156c1718081005e43d2011ca5308e228ea007c0150022000c000800d15c6312c64b806b0046006c65180d5001e03446348c1521fa1e843ac934d16a9008e00a801118961a240358c97001a2b8c4e5853d035e049c63480d51946180c1b38b54801f004427180d5006e31a4271802d189613946464003802a000c271802d001a008c00380c5001d008e008800d0006138c01180250285008e001800d007a159c0208022807f159c04e84f91855008e008800309c600b40068d5b007a159c74d802301aa027427c8c6903ee2ada011c003004600f42b3811f0a8d008e01e8567001a000c0118cb1008200fc02b8e7d0ae23b1201fc011007a159c00680030046138c016800701aa38cc02d403d807a0074008403d8006138c0198007006f0044016803700d900ce61e84eb18c5005e0888b4905620f043dd40038022005400b80070176000c038801919160034005cadf069a2d3a001c011002e02ec05c8003012201a401c854b0ab63bba001c003001a004400b8035017201e2001c0110d0e005c05d90050172002c63181b9001a2b2c0018bf90c1200c61e48b308007004400b8007019e187406282810c2202ec05c8c6303721a1c80282c9006231a40018cc3012e31b400f85fd077226c2005c011002e02ec006800b006643f43d087ab0f461d6425887c5007a2b640dc87e3007100f600880170176041c9a68049026100ce55a804f1809002e008801701764014006800701721844067861d007e010c2fe85ab006600f406e800b0062012a021c011002e001c067861d018a0a0430880bb200a00343438043008a002c018801f19ba0ee44a640438022005c00380c50502003405d9005000600cc02386c315b20ee40dc894d012e034201fc011002e001c06282810c2202ec802800d0d0e00fc02180450006011c56c8bff03720ee404b804b803e2532023c011002e001c06282810176401496e8047009306e45a44047800e184404b8127003e259a022c00d200a2b8c96e8b5480871d243fe403f8022005c00380cf0c3a031414080bb001a02e436885fd006600f4018821915b20b0c3b98c2c807b00340318c8c806700340018ae7192206e4093809701a22742018c5c103ee3bc49408ea4802f004412c802d000e035405e80af006200cc43e8017080100c61ff8010804b035401685ef0de90046008801b8c7a001a008c011000e023c021804b001a04ac02e8ed7075200c407f842501ee) (ReplayFast.packedGroup 4 0x322c038800b00310016008801500060004007800d000a2b7c0fb801b138a002406a8019004a034401180211ab603f400940238022005400c80710c6a00e464581b9031500860088015188a303c29d800d15be041c344807114e2302401080bb191634a46f0402182de3f8c0738114801300540068adf001201c200dc011002a003456f8c4500e206bc09380190013327414780cb169d0016008800f001a164401180050036008403980750012028406a80f701224d4c09380a5025e03aa010c0110036003c0118005001a00a480c8205004e2bac4a680d50c260c8c0d78acb004220c2013c01103ee00ac4ea8025004e43cc05d80ea805706bc003802780220094879802720b100a60088005005203c449b8a7f035e03540938a5280530044002800d15d625344f680d51aba0f0c56540238036003c2c8800d000600040118009004a315457580f1025229fc014803901ea307a012c01109c6035401b803f00650026008807301aa0022011c011001e164400180010046023c03980d501a2024423880a480470044007859100060004012802b0356049401d803501a216440069353004600bc151403b80223154649935301b6307a015c0030002003c01280110b22003400180010ad600ac0688023006b00d401b8c3c8047004406a80230c6a))) (q (ReplayFast.packedGroup 2 0x1400680090d0e001c01684e3003a000c000800b15ce2b2c2fe8013156a034401c84111299004e43f80088017004400280090d0e0364802801d0372002c63685fd0061002e0dc8005005a138c005400f8022001400680d9005a138c00e8c2b158a30f40dc800b831600e2004c005001a004400a80d9000e) (q (ReplayFast.packedGroup 1 0x1d4048806f00d2004c0528611003e03ac09380a08013004400680090d0e001400e80d9001e002c56c8c631922403424686c30b26005a005c011001e) (ReplayFast.packedGroup 0 0x11000a001c00e80d9000600040068009011e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35427 : (runProg 6 (evenMask 217) (s35427,get4 s35427 0) p35427).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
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
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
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
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3971 := (m.poolC true [62] [2, 4] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4233 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4509 := (m.poolC true [35, 62] [2] 0 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4549 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5971 := (m.poolC false [3, 15] [60] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 51] [60] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6055 := (m.poolC false [5, 20] [60] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6127 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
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
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6191 := (m.poolC false [10, 23] [60] 0 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6209 := (m.poolC false [10, 36] [57] 0 0 (by decide))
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
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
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
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6517 := (m.poolC false [23, 43] [57] 0 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6595 := (m.poolC false [30, 51] [60] 0 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h12 h20 h28 h52 h63 h64 h68 h76 h82 h84 h90 h93 h94 h104 h106 h109 h116 h117 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have good : Claims4 f s35427 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z3858,Z7265,(R u1 Z7 1)⟩,⟨(R Z964 u84 84),(R Z5232 u93 93),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R (R (R Z1870 u68 68) u104 104) u116 116),(R (R (R Z5731 u63 63) u109 109) u127 127),(R (R (R Z1870 u68 68) u104 104) u116 116),(R (R (R Z1870 u68 68) u104 104) u116 116)⟩,⟨(R u62 Z2781 62),Z6600,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨Z288,(R (R Z4408 u93 93) u117 117),(R (R Z7486 u52 52) u116 116),Z288⟩,⟨Z1182,(R (R Z5312 u63 63) u127 127),Z1182,Z1182⟩,⟨Z2051,(R (R Z5832 u109 109) u117 117),Z2051,Z2051⟩,⟨(R u121 Z2963 121),(R Z6789 u68 68),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z493,(R (R Z4689 u63 63) u127 127),(R (R (R Z7650 u28 28) u52 52) u116 116),Z493⟩,⟨(R u90 Z1424 90),(R (R (R Z5520 u63 63) u93 93) u127 127),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2259,Z6092,Z2259,Z2259⟩,⟨Z3327,(R Z6896 u104 104),Z3327,Z3327⟩⟩,⟨⟨Z705,Z4993,(R (R (R Z7844 u52 52) u104 104) u116 116),Z705⟩,⟨(R u65 Z1700 65),(R Z5611 u106 106),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2499,(R Z6356 u82 82),Z2499,Z2499⟩,⟨Z3644,(R (R Z7051 u52 52) u116 116),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3881,(R Z7297 u28 28),(R u65 Z27 65)⟩,⟨Z1041,(R Z5250 u109 109),Z1041,Z1041⟩,⟨Z1925,(R (R Z5752 u63 63) u127 127),Z1925,Z1925⟩,⟨Z2828,(R Z6676 u104 104),Z2828,Z2828⟩⟩,⟨⟨(R u71 Z322 71),(R Z4475 u106 106),(R Z7518 u82 82),(R u71 Z322 71)⟩,⟨Z1224,(R Z5435 u109 109),Z1224,Z1224⟩,⟨Z2141,(R (R (R Z5865 u63 63) u117 117) u127 127),Z2141,Z2141⟩,⟨(R u121 Z3059 121),(R Z6814 u68 68),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u12 Z553 12),(R Z4923 u93 93),(R (R Z7716 u52 52) u116 116),(R u12 Z553 12)⟩,⟨(R u62 Z1515 62),(R (R Z5546 u93 93) u106 106),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2310,Z6172,Z2310,Z2310⟩,⟨Z3390,Z6923,Z3390,Z3390⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z5013 u106 106) u109 109),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1744,(R (R Z5637 u63 63) u127 127),Z1744,Z1744⟩,⟨(R u121 Z2542 121),Z6424,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3707,(R (R Z7105 u52 52) u116 116),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4203,(R Z7359 u28 28),(R u65 Z68 65)⟩,⟨Z1100,(R Z5270 u106 106),Z1100,Z1100⟩,⟨(R Z1971 u104 104),(R (R Z5775 u106 106) u117 117),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2888,(R Z6723 u68 68),Z2888,Z2888⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4552 u63 63) u127 127),(R Z7561 u82 82),(R u7 Z340 7)⟩,⟨(R (R (R u90 (R Z1336 u82 82) 90) u94 94) u122 122),(R Z5470 u106 106),(R (R (R u90 (R Z1336 u82 82) 90) u94 94) u122 122),(R (R (R u90 (R Z1336 u82 82) 90) u94 94) u122 122)⟩,⟨Z2217,(R Z5968 u68 68),Z2217,Z2217⟩,⟨Z3124,(R (R (R (R Z6846 u28 28) u52 52) u68 68) u116 116),Z3124,Z3124⟩⟩,⟨⟨Z618,(R Z4956 u106 106),(R (R (R Z7766 u28 28) u52 52) u116 116),Z618⟩,⟨(R (R Z1605 u93 93) u127 127),(R Z5566 u93 93),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R u126 Z2388 126),(R (R Z6228 u52 52) u116 116),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3469,(R (R Z6969 u52 52) u116 116),Z3469,Z3469⟩⟩,⟨⟨Z794,Z5039,Z794,Z794⟩,⟨Z1790,(R Z5665 u106 106),Z1790,Z1790⟩,⟨Z2613,(R (R Z6488 u52 52) u116 116),Z2613,Z2613⟩,⟨Z3757,Z7176,Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4330 u106 106),(R Z7444 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1141 7),Z5292,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1997 7),Z5800,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z2941 57),(R Z6753 u68 68),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4619 u63 63) u127 127),(R Z7607 u104 104),(R u65 Z418 65)⟩,⟨Z1369,Z5501,Z1369,Z1369⟩,⟨Z2241,(R Z6028 u68 68),Z2241,Z2241⟩,⟨(R u126 Z3207 126),(R (R Z6869 u68 68) u104 104),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z675,(R (R Z4975 u93 93) u117 117),(R (R Z7806 u52 52) u116 116),Z675⟩,⟨Z1652,Z5587,Z1652,Z1652⟩,⟨(R (R Z2451 u109 109) u127 127),Z6292,(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,⟨Z3589,(R Z6995 u28 28),Z3589,Z3589⟩⟩,⟨⟨(R u65 Z849 65),(R Z5214 u109 109),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1820,Z5705,Z1820,Z1820⟩,⟨(R Z2662 u116 116),Z6532,(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3805,(R Z7222 u104 104),Z3805,Z3805⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3862,(R Z7273 u104 104),(R u1 Z15 1)⟩,⟨Z969,Z5236,Z969,Z969⟩,⟨Z1888,(R Z5739 u117 117),Z1888,Z1888⟩,⟨(R u62 Z2789 62),Z6620,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨Z294,(R (R (R Z4420 u63 63) u93 93) u127 127),(R Z7492 u82 82),Z294⟩,⟨(R u20 Z1193 20),(R Z5422 u93 93),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z2055,(R (R (R Z5837 u63 63) u109 109) u127 127),Z2055,Z2055⟩,⟨(R u62 (R u57 Z2971 57) 62),(R (R Z6795 u68 68) u82 82),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z519,(R (R Z4707 u63 63) u127 127),(R (R (R Z7680 u52 52) u104 104) u116 116),Z519⟩,⟨Z1450,(R (R Z5528 u93 93) u117 117),Z1450,Z1450⟩,⟨Z2273,Z6112,Z2273,Z2273⟩,⟨Z3339,Z6904,Z3339,Z3339⟩⟩,⟨⟨(R u7 Z716 7),Z5000,(R (R Z7851 u52 52) u116 116),(R u7 Z716 7)⟩,⟨Z1706,(R Z5615 u106 106),Z1706,Z1706⟩,⟨(R Z2504 u104 104),(R Z6372 u82 82),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3656,Z7059,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4074,Z7320,(R u65 Z31 65)⟩,⟨Z1049,Z5256,Z1049,Z1049⟩,⟨Z1936,(R Z5759 u106 106),Z1936,Z1936⟩,⟨(R Z2849 u63 63),Z6692,(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4509 u63 63) u127 127),(R (R Z7524 u28 28) u82 82),(R u71 Z327 71)⟩,⟨(R Z1231 u84 84),(R (R Z5453 u63 63) u127 127),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2160,(R (R (R Z5870 u63 63) u117 117) u127 127),Z2160,Z2160⟩,⟨(R (R Z3092 u52 52) u64 64),(R (R (R Z6827 u52 52) u68 68) u116 116),(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨(R u12 Z561 12),(R Z4927 u106 106),(R (R Z7728 u52 52) u116 116),(R u12 Z561 12)⟩,⟨Z1554,(R (R (R (R Z5550 u63 63) u93 93) u106 106) u127 127),Z1554,Z1554⟩,⟨Z2320,Z6188,Z2320,Z2320⟩,⟨Z3430,(R Z6932 u82 82),Z3430,Z3430⟩⟩,⟨⟨Z754,(R Z5019 u106 106),Z754,Z754⟩,⟨(R Z1759 u106 106),(R (R Z5646 u63 63) u127 127),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨Z2560,Z6440,Z2560,Z2560⟩,⟨Z3713,(R Z7133 u28 28),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4208,(R Z7378 u104 104),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1112,(R Z5274 u106 106),Z1112,Z1112⟩,⟨Z1975,(R Z5781 u106 106),Z1975,Z1975⟩,⟨(R (R Z2904 u52 52) u64 64),(R (R (R Z6729 u52 52) u68 68) u116 116),(R (R Z2904 u52 52) u64 64),(R (R Z2904 u52 52) u64 64)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4564 u106 106),Z7567,(R u7 Z344 7)⟩,⟨Z1341,Z5479,Z1341,Z1341⟩,⟨Z2222,(R Z5980 u68 68),Z2222,Z2222⟩,⟨(R u62 Z3181 62),(R (R (R Z6854 u52 52) u68 68) u116 116),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z625,Z4963,(R (R Z7780 u52 52) u116 116),Z625⟩,⟨Z1614,(R (R (R Z5571 u63 63) u93 93) u127 127),Z1614,Z1614⟩,⟨Z2401,Z6244,Z2401,Z2401⟩,⟨Z3509,Z6975,Z3509,Z3509⟩⟩,⟨⟨Z804,Z5049,Z804,Z804⟩,⟨Z1796,Z5673,Z1796,Z1796⟩,⟨(R Z2634 u52 52),(R Z6496 u28 28),(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3762,(R Z7192 u28 28),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4342,Z7457,(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1148 7),Z5296,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2021 71),(R (R Z5810 u63 63) u127 127),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z2946 57),(R Z6761 u68 68),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4640 u109 109),(R (R Z7616 u52 52) u116 116),(R u65 Z427 65)⟩,⟨Z1375,Z5506,Z1375,Z1375⟩,⟨Z2245,Z6044,Z2245,Z2245⟩,⟨(R u126 Z3303 126),(R (R (R (R Z6876 u52 52) u68 68) u104 104) u116 116),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z679,Z4979,(R (R Z7813 u52 52) u116 116),Z679⟩,⟨(R Z1658 u94 94),Z5591,(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨Z2456,Z6308,Z2456,Z2456⟩,⟨Z3610,(R (R Z7007 u52 52) u116 116),Z3610,Z3610⟩⟩,⟨⟨(R u65 Z856 65),(R Z5218 u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1827,(R Z5710 u106 106),Z1827,Z1827⟩,⟨Z2722,(R (R Z6552 u28 28) u104 104),Z2722,Z2722⟩,⟨Z3825,Z7232,Z3825,Z3825⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3868,(R Z7284 u104 104),(R u65 Z19 65)⟩,⟨(R u20 Z982 20),Z5241,(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z1897,(R Z5743 u117 117),Z1897,Z1897⟩,⟨(R u126 Z2812 126),Z6644,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨Z298,(R Z4432 u106 106),(R Z7501 u82 82),Z298⟩,⟨(R u20 Z1201 20),(R (R Z5427 u93 93) u117 117),(R u20 Z1201 20),(R u20 Z1201 20)⟩,⟨(R u57 Z2091 57),(R (R (R Z5849 u63 63) u117 117) u127 127),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u57 Z3022 57),(R (R Z6802 u68 68) u82 82),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R Z541 u76 76),(R (R (R Z4720 u63 63) u117 117) u127 127),(R (R (R Z7695 u28 28) u52 52) u116 116),(R Z541 u76 76)⟩,⟨Z1461,(R Z5537 u93 93),Z1461,Z1461⟩,⟨(R (R Z2290 u76 76) u106 106),(R Z6132 u28 28),(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨Z3375,(R Z6912 u104 104),Z3375,Z3375⟩⟩,⟨⟨(R u7 Z723 7),(R Z5004 u109 109),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1723,Z5622,Z1723,Z1723⟩,⟨(R u57 Z2509 57),(R Z6392 u82 82),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3665,Z7070,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4108 u117 117),(R Z7333 u28 28),(R u1 Z36 1)⟩,⟨(R (R Z1075 u93 93) u117 117),Z5262,(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨Z1945,(R (R Z5765 u106 106) u109 109),Z1945,Z1945⟩,⟨Z2858,(R (R Z6712 u52 52) u116 116),Z2858,Z2858⟩⟩,⟨⟨(R u71 Z331 71),(R Z4516 u106 106),(R (R (R Z7537 u52 52) u82 82) u116 116),(R u71 Z331 71)⟩,⟨(R u57 Z1248 57),Z5458,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2200,Z5894,Z2200,Z2200⟩,⟨Z3104,(R Z6835 u68 68),Z3104,Z3104⟩⟩,⟨⟨(R (R u12 Z571 12) u28 28),(R Z4933 u117 117),(R (R (R Z7739 u28 28) u52 52) u116 116),(R (R u12 Z571 12) u28 28)⟩,⟨(R Z1577 u63 63),(R (R (R Z5558 u63 63) u93 93) u127 127),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R u62 Z2356 62),Z6200,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3441,Z6940,Z3441,Z3441⟩⟩,⟨⟨(R u12 Z771 12),(R (R Z5028 u63 63) u127 127),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨(R Z1763 u106 106),(R (R Z5652 u63 63) u127 127),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R Z2584 u52 52),(R Z6456 u28 28),(R Z2584 u52 52),(R Z2584 u52 52)⟩,⟨Z3719,(R Z7147 u104 104),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4248,(R Z7407 u82 82),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1126 u94 94),Z5283,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u7 Z1984 7),(R (R (R (R Z5785 u63 63) u106 106) u117 117) u127 127),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R Z2926 u116 116),(R Z6737 u68 68),(R Z2926 u116 116),(R Z2926 u116 116)⟩⟩,⟨⟨(R (R Z386 u68 68) u104 104),(R (R (R Z4586 u63 63) u106 106) u127 127),Z7582,(R (R Z386 u68 68) u104 104)⟩,⟨Z1359,(R (R (R Z5487 u63 63) u109 109) u127 127),Z1359,Z1359⟩,⟨Z2230,(R Z5996 u68 68),Z2230,Z2230⟩,⟨(R u62 Z3192 62),(R (R Z6858 u68 68) u104 104),(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R (R Z650 u93 93) u109 109),(R Z4967 u93 93),(R (R Z7792 u52 52) u116 116),(R (R Z650 u93 93) u109 109)⟩,⟨(R (R Z1632 u28 28) u64 64),(R (R Z5577 u93 93) u117 117),(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨Z2423,(R Z6256 u28 28),Z2423,Z2423⟩,⟨Z3528,Z6979,Z3528,Z3528⟩⟩,⟨⟨(R Z809 u76 76),(R (R (R Z5053 u63 63) u117 117) u127 127),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1808,Z5691,Z1808,Z1808⟩,⟨Z2652,Z6508,Z2652,Z2652⟩,⟨Z3778,(R (R Z7200 u52 52) u116 116),Z3778,Z3778⟩⟩⟩,⟨⟨⟨Z262,Z4362,(R Z7463 u104 104),Z262⟩,⟨(R u71 Z1163 71),(R (R Z5302 u63 63) u127 127),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2032,(R (R Z5815 u63 63) u127 127),Z2032,Z2032⟩,⟨(R u121 Z2955 121),(R Z6770 u68 68),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z436,(R (R (R Z4647 u63 63) u109 109) u127 127),Z7627,Z436⟩,⟨Z1387,(R Z5510 u93 93),Z1387,Z1387⟩,⟨(R u12 Z2251 12),Z6056,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨(R Z3315 u127 127),(R (R (R Z6883 u52 52) u68 68) u116 116),(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨Z689,Z4984,(R Z7823 u104 104),Z689⟩,⟨(R u1 Z1672 1),(R (R Z5597 u63 63) u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2472,Z6324,Z2472,Z2472⟩,⟨Z3616,(R (R Z7025 u52 52) u116 116),Z3616,Z3616⟩⟩,⟨⟨(R u20 Z880 20),(R Z5223 u93 93),(R u20 Z880 20),(R u20 Z880 20)⟩,⟨Z1836,(R Z5715 u106 106),Z1836,Z1836⟩,⟨Z2735,Z6572,Z2735,Z2735⟩,⟨Z3830,Z7244,Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3876,(R (R Z7290 u52 52) u116 116),(R u65 Z23 65)⟩,⟨(R (R (R u20 Z996 20) u28 28) u52 52),Z5245,(R (R (R u20 Z996 20) u28 28) u52 52),(R (R (R u20 Z996 20) u28 28) u52 52)⟩,⟨(R (R Z1921 u109 109) u117 117),(R Z5748 u117 117),(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨(R u126 Z2818 126),Z6660,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4466 u63 63) u127 127),(R (R Z7512 u28 28) u82 82),(R u71 Z318 71)⟩,⟨Z1212,Z5431,Z1212,Z1212⟩,⟨Z2105,(R Z5857 u117 117),Z2105,Z2105⟩,⟨(R u121 Z3046 121),(R (R Z6808 u28 28) u68 68),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u12 Z547 12),(R (R Z4730 u63 63) u127 127),Z7704,(R u12 Z547 12)⟩,⟨Z1472,(R (R (R Z5541 u63 63) u93 93) u127 127),Z1472,Z1472⟩,⟨Z2299,Z6148,Z2299,Z2299⟩,⟨Z3384,Z6919,Z3384,Z3384⟩⟩,⟨⟨(R u71 Z739 71),Z5009,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1731,(R (R (R Z5631 u63 63) u109 109) u127 127),Z1731,Z1731⟩,⟨(R u57 Z2524 57),Z6408,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3690,(R (R Z7080 u52 52) u116 116),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4119 u63 63) u127 127),(R Z7338 u104 104),(R u1 Z42 1)⟩,⟨Z1082,Z5266,Z1082,Z1082⟩,⟨Z1957,(R Z5771 u106 106),Z1957,Z1957⟩,⟨(R Z2876 u127 127),(R (R Z6717 u68 68) u82 82),(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u7 Z335 7),Z4544,(R (R Z7547 u82 82) u104 104),(R u7 Z335 7)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R (R Z5465 u106 106) u109 109),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2208,Z5918,Z2208,Z2208⟩,⟨(R (R Z3119 u116 116) u122 122),(R (R Z6840 u28 28) u68 68),(R (R Z3119 u116 116) u122 122),(R (R Z3119 u116 116) u122 122)⟩⟩,⟨⟨Z605,(R Z4952 u93 93),(R (R Z7759 u28 28) u104 104),Z605⟩,⟨Z1585,(R (R (R Z5562 u93 93) u109 109) u117 117),Z1585,Z1585⟩,⟨(R u62 Z2364 62),Z6212,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3452,(R Z6955 u82 82),Z3452,Z3452⟩⟩,⟨⟨(R u12 Z777 12),(R Z5034 u109 109),(R u12 Z777 12),(R u12 Z777 12)⟩,⟨Z1779,(R Z5659 u117 117),Z1779,Z1779⟩,⟨(R (R (R Z2608 u82 82) u116 116) u122 122),Z6472,(R (R (R Z2608 u82 82) u116 116) u122 122),(R (R (R Z2608 u82 82) u116 116) u122 122)⟩,⟨Z3738,(R (R (R Z7165 u52 52) u104 104) u116 116),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u20 (R u12 Z158 12) 20),(R Z4316 u93 93),(R (R Z7421 u52 52) u116 116),(R u20 (R u12 Z158 12) 20)⟩,⟨(R u7 Z1132 7),(R (R Z5288 u109 109) u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1992 7),(R (R Z5792 u109 109) u117 117),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R Z2930 u104 104) u116 116),(R (R (R Z6746 u52 52) u68 68) u116 116),(R (R Z2930 u104 104) u116 116),(R (R Z2930 u104 104) u116 116)⟩⟩,⟨⟨(R u1 Z398 1),Z4594,(R Z7590 u28 28),(R u1 Z398 1)⟩,⟨(R Z1364 u28 28),(R (R Z5493 u63 63) u127 127),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2237,(R Z6016 u68 68),Z2237,Z2237⟩,⟨(R u126 Z3197 126),(R (R Z6864 u68 68) u104 104),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z654,(R (R Z4971 u93 93) u109 109),(R Z7798 u104 104),Z654⟩,⟨Z1640,(R (R (R (R Z5583 u63 63) u93 93) u117 117) u127 127),Z1640,Z1640⟩,⟨Z2434,Z6272,Z2434,Z2434⟩,⟨Z3572,Z6985,Z3572,Z3572⟩⟩,⟨⟨(R u1 Z823 1),(R Z5208 u93 93),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1816,(R (R Z5697 u63 63) u127 127),Z1816,Z1816⟩,⟨Z2658,Z6519,Z2658,Z2658⟩,⟨Z3784,(R Z7211 u82 82),Z3784,Z3784⟩⟩⟩,⟨⟨⟨Z269,(R (R Z4390 u93 93) u109 109),(R (R Z7472 u52 52) u116 116),Z269⟩,⟨(R u71 Z1171 71),(R Z5307 u117 117),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2042,(R (R (R Z5827 u63 63) u109 109) u127 127),Z2042,Z2042⟩,⟨(R u121 Z2959 121),(R Z6782 u68 68),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u12 Z455 12),(R (R Z4670 u63 63) u127 127),Z7634,(R u12 Z455 12)⟩,⟨Z1391,(R Z5516 u93 93),Z1391,Z1391⟩,⟨(R u12 Z2255 12),Z6072,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3320,Z6889,Z3320,Z3320⟩⟩,⟨⟨(R Z701 u94 94),Z4989,(R (R Z7830 u52 52) u116 116),(R Z701 u94 94)⟩,⟨(R u65 Z1692 65),Z5605,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2481,Z6340,Z2481,Z2481⟩,⟨Z3620,Z7038,Z3620,Z3620⟩⟩,⟨⟨Z943,(R (R Z5227 u93 93) u109 109),Z943,Z943⟩,⟨(R (R Z1865 u104 104) u116 116),(R (R Z5724 u63 63) u127 127),(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨Z2772,Z6588,Z2772,Z2772⟩,⟨Z3839,(R (R (R Z7255 u28 28) u52 52) u116 116),Z3839,Z3839⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3859,Z7266,(R u1 Z11 1)⟩,⟨(R Z966 u84 84),(R Z5233 u93 93),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1871,Z5735,Z1871,Z1871⟩,⟨(R u62 Z2783 62),Z6604,(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨Z290,(R Z4412 u93 93),(R (R Z7488 u52 52) u116 116),Z290⟩,⟨(R u20 Z1187 20),(R Z5418 u93 93),(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨Z2052,(R (R (R (R Z5834 u63 63) u109 109) u117 117) u127 127),Z2052,Z2052⟩,⟨(R (R u121 Z2964 121) u122 122),(R Z6790 u68 68),(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨(R u12 Z496 12),(R (R Z4691 u63 63) u127 127),Z7652,(R u12 Z496 12)⟩,⟨(R u90 Z1433 90),(R Z5523 u93 93),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u12 Z2260 12),Z6100,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3328,(R (R Z6899 u52 52) u116 116),Z3328,Z3328⟩⟩,⟨⟨(R u7 Z707 7),Z4995,(R (R (R Z7846 u52 52) u104 104) u116 116),(R u7 Z707 7)⟩,⟨(R u65 Z1701 65),(R Z5612 u106 106),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2501 u104 104),(R Z6360 u82 82),(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3645,(R Z7054 u82 82),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z3971 u63 63) u127 127),Z7298,(R u65 Z28 65)⟩,⟨Z1044,Z5252,Z1044,Z1044⟩,⟨Z1928,(R Z5754 u106 106),Z1928,Z1928⟩,⟨Z2829,(R Z6680 u104 104),Z2829,Z2829⟩⟩,⟨⟨(R u71 Z324 71),Z4478,(R Z7519 u82 82),(R u71 Z324 71)⟩,⟨Z1228,Z5437,Z1228,Z1228⟩,⟨Z2151,(R (R Z5867 u63 63) u127 127),Z2151,Z2151⟩,⟨(R u121 Z3060 121),(R Z6815 u68 68),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u12 Z555 12),Z4924,(R (R Z7721 u52 52) u116 116),(R u12 Z555 12)⟩,⟨(R u62 Z1516 62),(R (R (R Z5547 u93 93) u106 106) u117 117),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨Z2313,Z6176,Z2313,Z2313⟩,⟨Z3422,Z6924,Z3422,Z3422⟩⟩,⟨⟨(R u71 Z748 71),(R Z5014 u106 106),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1750,(R Z5639 u117 117),Z1750,Z1750⟩,⟨(R u121 Z2547 121),Z6428,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3708,(R Z7108 u28 28),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4204,(R (R (R Z7360 u28 28) u52 52) u116 116),(R u65 Z70 65)⟩,⟨Z1102,(R Z5271 u106 106),Z1102,Z1102⟩,⟨(R Z1972 u104 104),(R Z5777 u106 106),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R (R Z2899 u52 52) u64 64),(R Z6724 u68 68),(R (R Z2899 u52 52) u64 64),(R (R Z2899 u52 52) u64 64)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4554 u106 106),(R (R (R Z7562 u52 52) u82 82) u116 116),(R u7 Z341 7)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R Z5471 u106 106),(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨Z2219,(R Z5971 u68 68),Z2219,Z2219⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z6848 u68 68),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z620,(R Z4958 u109 109),(R (R (R Z7768 u28 28) u52 52) u116 116),Z620⟩,⟨Z1606,(R Z5567 u93 93),Z1606,Z1606⟩,⟨(R u126 Z2390 126),Z6232,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3501,(R Z6972 u28 28),Z3501,Z3501⟩⟩,⟨⟨Z798,(R (R Z5041 u63 63) u127 127),Z798,Z798⟩,⟨Z1791,(R Z5666 u106 106),Z1791,Z1791⟩,⟨Z2625,Z6492,Z2625,Z2625⟩,⟨Z3758,Z7179,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4332 u106 106),(R Z7449 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1143 7),Z5293,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2016 71),(R (R Z5801 u63 63) u127 127),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z2942 57),(R (R Z6754 u28 28) u68 68),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4620 u63 63) u127 127),(R (R Z7610 u52 52) u116 116),(R u65 Z421 65)⟩,⟨Z1370,(R (R Z5502 u63 63) u127 127),Z1370,Z1370⟩,⟨Z2242,Z6032,Z2242,Z2242⟩,⟨(R u126 (R (R Z3210 u94 94) u122 122) 126),(R (R (R Z6872 u52 52) u68 68) u116 116),(R u126 (R (R Z3210 u94 94) u122 122) 126),(R u126 (R (R Z3210 u94 94) u122 122) 126)⟩⟩,⟨⟨Z676,(R Z4976 u93 93),(R Z7808 u104 104),Z676⟩,⟨(R Z1654 u94 94),(R Z5588 u106 106),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R Z2452 u127 127),(R Z6296 u82 82),(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3591,(R (R (R Z6999 u28 28) u52 52) u116 116),Z3591,Z3591⟩⟩,⟨⟨(R u65 Z851 65),Z5215,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1822,(R (R Z5706 u63 63) u127 127),Z1822,Z1822⟩,⟨(R Z2663 u116 116),(R Z6536 u28 28),(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3806,Z7223,Z3806,Z3806⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3863,Z7275,(R u1 Z16 1)⟩,⟨(R u20 Z971 20),(R Z5237 u106 106),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1893,Z5740,Z1893,Z1893⟩,⟨(R u62 Z2790 62),Z6628,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨Z295,Z4422,(R Z7494 u82 82),Z295⟩,⟨(R u20 Z1195 20),(R (R Z5423 u93 93) u109 109),(R u20 Z1195 20),(R u20 Z1195 20)⟩,⟨Z2083,(R (R Z5842 u63 63) u127 127),Z2083,Z2083⟩,⟨Z3018,(R (R (R Z6796 u28 28) u68 68) u82 82),Z3018,Z3018⟩⟩,⟨⟨Z535,(R Z4712 u117 117),(R (R Z7687 u52 52) u116 116),Z535⟩,⟨Z1455,(R (R (R Z5531 u63 63) u93 93) u127 127),Z1455,Z1455⟩,⟨Z2274,Z6124,Z2274,Z2274⟩,⟨Z3341,Z6905,Z3341,Z3341⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z5001 u63 63) u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1712,(R (R (R Z5616 u63 63) u106 106) u127 127),Z1712,Z1712⟩,⟨(R Z2505 u104 104),(R Z6376 u82 82),(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3658,Z7062,Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4080,Z7324,(R u65 Z32 65)⟩,⟨(R Z1072 u117 117),(R (R Z5257 u63 63) u127 127),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1937,(R (R (R Z5760 u63 63) u106 106) u127 127),Z1937,Z1937⟩,⟨(R Z2850 u63 63),Z6700,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4510 u63 63) u127 127),(R (R (R Z7526 u28 28) u82 82) u104 104),(R u71 Z328 71)⟩,⟨(R Z1233 u84 84),(R Z5454 u106 106),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨Z2161,(R (R (R Z5871 u63 63) u117 117) u127 127),Z2161,Z2161⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R Z6829 u28 28) u68 68),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u12 Z564 12),(R Z4929 u109 109),(R (R Z7732 u52 52) u116 116),(R u12 Z564 12)⟩,⟨Z1555,(R (R Z5551 u93 93) u109 109),Z1555,Z1555⟩,⟨Z2348,Z6191,Z2348,Z2348⟩,⟨Z3433,Z6933,Z3433,Z3433⟩⟩,⟨⟨Z758,(R (R (R Z5020 u63 63) u106 106) u127 127),Z758,Z758⟩,⟨(R Z1760 u106 106),(R (R (R Z5649 u63 63) u117 117) u127 127),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2579,(R (R Z6444 u52 52) u116 116),Z2579,Z2579⟩,⟨Z3715,Z7141,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4221 u109 109),Z7384,(R u7 (R u1 Z99 1) 7)⟩,⟨Z1118,(R Z5275 u106 106),Z1118,Z1118⟩,⟨(R Z1976 u104 104),(R (R (R Z5782 u63 63) u106 106) u127 127),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2908,(R Z6731 u68 68),Z2908,Z2908⟩⟩,⟨⟨(R u71 Z362 71),(R Z4568 u106 106),Z7572,(R u71 Z362 71)⟩,⟨Z1352,(R (R Z5480 u63 63) u127 127),Z1352,Z1352⟩,⟨Z2223,(R Z5984 u68 68),Z2223,Z2223⟩,⟨(R u62 Z3182 62),(R Z6855 u68 68),(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨Z626,Z4964,(R (R Z7785 u52 52) u116 116),Z626⟩,⟨(R (R Z1628 u28 28) u64 64),(R (R Z5573 u93 93) u117 117),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨Z2402,Z6245,Z2402,Z2402⟩,⟨Z3512,Z6976,Z3512,Z3512⟩⟩,⟨⟨(R Z805 u76 76),(R (R Z5050 u63 63) u127 127),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1797,(R (R Z5679 u63 63) u127 127),Z1797,Z1797⟩,⟨(R Z2635 u52 52),Z6497,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3763,Z7193,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4344,Z7458,(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1149 7),(R (R Z5297 u63 63) u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2022 71),(R Z5812 u117 117),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z2947 57),(R (R (R Z6762 u52 52) u68 68) u116 116),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4642 u109 109),(R (R Z7621 u52 52) u116 116),(R u65 Z428 65)⟩,⟨Z1376,(R (R Z5507 u63 63) u127 127),Z1376,Z1376⟩,⟨(R u12 Z2246 12),(R Z6048 u82 82),(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨(R u126 Z3304 126),(R Z6878 u68 68),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨Z680,Z4980,(R (R Z7815 u52 52) u116 116),Z680⟩,⟨Z1659,Z5592,Z1659,Z1659⟩,⟨Z2459,(R Z6312 u28 28),Z2459,Z2459⟩,⟨Z3613,Z7016,Z3613,Z3613⟩⟩,⟨⟨(R Z859 u82 82),Z5219,(R Z859 u82 82),(R Z859 u82 82)⟩,⟨Z1829,(R Z5712 u106 106),Z1829,Z1829⟩,⟨Z2723,(R Z6560 u28 28),Z2723,Z2723⟩,⟨Z3826,Z7235,Z3826,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3873,(R (R (R Z7285 u52 52) u104 104) u116 116),(R u65 Z20 65)⟩,⟨(R (R (R u20 Z992 20) u28 28) u52 52),Z5242,(R (R (R u20 Z992 20) u28 28) u52 52),(R (R (R u20 Z992 20) u28 28) u52 52)⟩,⟨(R (R Z1918 u109 109) u117 117),Z5745,(R (R Z1918 u109 109) u117 117),(R (R Z1918 u109 109) u117 117)⟩,⟨(R u126 Z2813 126),(R (R Z6648 u52 52) u116 116),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u7 Z304 7),Z4434,(R Z7503 u82 82),(R u7 Z304 7)⟩,⟨Z1202,(R Z5428 u93 93),Z1202,Z1202⟩,⟨(R u57 Z2095 57),(R (R Z5851 u63 63) u127 127),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3032 57),(R (R Z6803 u68 68) u82 82),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R Z543 u76 76),(R (R Z4726 u63 63) u127 127),(R Z7700 u104 104),(R Z543 u76 76)⟩,⟨Z1464,(R (R Z5538 u93 93) u117 117),Z1464,Z1464⟩,⟨(R (R Z2291 u76 76) u106 106),Z6136,(R (R Z2291 u76 76) u106 106),(R (R Z2291 u76 76) u106 106)⟩,⟨Z3378,(R (R Z6915 u52 52) u116 116),Z3378,Z3378⟩⟩,⟨⟨(R u7 Z725 7),Z5005,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1724,Z5623,Z1724,Z1724⟩,⟨(R u57 Z2512 57),(R (R (R Z6396 u52 52) u82 82) u116 116),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3666,Z7073,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4112,Z7335,(R u1 Z38 1)⟩,⟨Z1076,Z5263,Z1076,Z1076⟩,⟨Z1948,(R (R Z5766 u106 106) u109 109),Z1948,Z1948⟩,⟨(R (R Z2872 u117 117) u127 127),(R Z6713 u68 68),(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4524 u109 109),(R Z7538 u82 82),(R u71 Z332 71)⟩,⟨(R u57 Z1254 57),(R Z5460 u117 117),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2202,Z5902,Z2202,Z2202⟩,⟨Z3107,(R Z6836 u68 68),Z3107,Z3107⟩⟩,⟨⟨(R (R u12 Z572 12) u28 28),Z4934,(R (R Z7749 u28 28) u104 104),(R (R u12 Z572 12) u28 28)⟩,⟨(R Z1578 u63 63),(R (R Z5559 u93 93) u109 109),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R u62 Z2358 62),Z6204,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3443,(R Z6948 u82 82),Z3443,Z3443⟩⟩,⟨⟨Z774,(R Z5029 u109 109),Z774,Z774⟩,⟨(R Z1764 u106 106),(R Z5653 u106 106),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2585,Z6460,Z2585,Z2585⟩,⟨Z3733,Z7154,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4250 u63 63) u127 127),(R (R (R Z7409 u52 52) u82 82) u116 116),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z1127 u82 82) u94 94),(R (R Z5284 u63 63) u127 127),(R (R Z1127 u82 82) u94 94),(R (R Z1127 u82 82) u94 94)⟩,⟨(R u7 Z1986 7),(R Z5786 u106 106),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R Z2927 u104 104) u116 116),(R Z6739 u68 68),(R (R Z2927 u104 104) u116 116),(R (R Z2927 u104 104) u116 116)⟩⟩,⟨⟨Z387,(R (R (R Z4587 u63 63) u106 106) u127 127),Z7584,Z387⟩,⟨Z1360,Z5488,Z1360,Z1360⟩,⟨Z2232,(R Z6004 u68 68),Z2232,Z2232⟩,⟨(R u62 Z3193 62),(R Z6859 u68 68),(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨(R (R Z651 u93 93) u109 109),(R Z4968 u93 93),Z7793,(R (R Z651 u93 93) u109 109)⟩,⟨Z1637,(R Z5579 u93 93),Z1637,Z1637⟩,⟨(R Z2425 u63 63),Z6260,(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3531,(R (R Z6980 u52 52) u116 116),Z3531,Z3531⟩⟩,⟨⟨(R Z810 u76 76),Z5054,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1813,(R (R Z5692 u63 63) u127 127),Z1813,Z1813⟩,⟨Z2655,Z6512,Z2655,Z2655⟩,⟨Z3780,(R Z7202 u82 82),Z3780,Z3780⟩⟩⟩,⟨⟨⟨Z265,(R (R Z4366 u63 63) u127 127),(R (R Z7466 u52 52) u116 116),Z265⟩,⟨(R u71 Z1165 71),(R Z5303 u117 117),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2036,(R (R Z5816 u63 63) u127 127),Z2036,Z2036⟩,⟨(R u121 Z2956 121),(R Z6773 u68 68),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z440,(R (R (R Z4648 u63 63) u109 109) u127 127),(R (R Z7628 u52 52) u116 116),Z440⟩,⟨Z1388,(R (R Z5511 u93 93) u106 106),Z1388,Z1388⟩,⟨(R u12 Z2252 12),Z6060,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3317,Z6884,Z3317,Z3317⟩⟩,⟨⟨Z691,Z4985,(R Z7824 u104 104),Z691⟩,⟨(R u1 Z1674 1),(R Z5598 u106 106),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R Z2475 u64 64),Z6328,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3617,Z7026,Z3617,Z3617⟩⟩,⟨⟨Z917,(R Z5224 u93 93),Z917,Z917⟩,⟨(R Z1842 u52 52),(R (R (R Z5716 u63 63) u106 106) u127 127),(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨Z2740,Z6576,Z2740,Z2740⟩,⟨Z3833,(R (R Z7246 u52 52) u116 116),Z3833,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3877,(R Z7293 u82 82),(R u65 Z24 65)⟩,⟨Z1023,(R (R Z5246 u63 63) u127 127),Z1023,Z1023⟩,⟨(R (R Z1922 u109 109) u117 117),(R (R (R Z5749 u63 63) u117 117) u127 127),(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨(R Z2821 u117 117),Z6664,(R Z2821 u117 117),(R Z2821 u117 117)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4467 u63 63) u127 127),(R Z7513 u82 82),(R u71 Z319 71)⟩,⟨Z1217,Z5432,Z1217,Z1217⟩,⟨(R u121 Z2123 121),(R (R (R Z5859 u63 63) u117 117) u127 127),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z3047 121),(R Z6809 u68 68),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u12 Z548 12),(R (R Z4731 u63 63) u127 127),(R (R Z7710 u52 52) u116 116),(R u12 Z548 12)⟩,⟨(R u62 Z1504 62),(R (R Z5542 u93 93) u106 106),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨Z2302,(R Z6152 u104 104),Z2302,Z2302⟩,⟨Z3385,Z6920,Z3385,Z3385⟩⟩,⟨⟨(R u71 Z740 71),Z5010,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1734,Z5632,Z1734,Z1734⟩,⟨(R u57 Z2525 57),(R Z6412 u28 28),(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3691,(R Z7088 u82 82),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4120 u63 63) u127 127),Z7339,(R u1 Z44 1)⟩,⟨Z1086,(R (R Z5267 u63 63) u127 127),Z1086,Z1086⟩,⟨Z1960,(R Z5772 u106 106),Z1960,Z1960⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z6718 u68 68),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4549 u63 63) u127 127),(R (R (R Z7550 u52 52) u82 82) u116 116),(R u7 Z336 7)⟩,⟨(R u121 Z1276 121),(R Z5466 u106 106),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2212,Z5930,Z2212,Z2212⟩,⟨(R Z3120 u122 122),(R (R Z6841 u28 28) u68 68),(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨Z606,Z4953,(R (R Z7760 u28 28) u104 104),Z606⟩,⟨(R (R Z1601 u93 93) u127 127),(R (R Z5563 u93 93) u109 109),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R u62 Z2365 62),(R Z6216 u104 104),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3454,(R (R (R Z6957 u52 52) u82 82) u116 116),Z3454,Z3454⟩⟩,⟨⟨Z778,(R (R (R Z5035 u63 63) u109 109) u127 127),Z778,Z778⟩,⟨Z1782,Z5661,Z1782,Z1782⟩,⟨(R (R (R Z2610 u82 82) u116 116) u122 122),(R Z6476 u104 104),(R (R (R Z2610 u82 82) u116 116) u122 122),(R (R (R Z2610 u82 82) u116 116) u122 122)⟩,⟨Z3739,(R (R Z7168 u52 52) u116 116),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u12 Z159 12),Z4318,Z7430,(R u12 Z159 12)⟩,⟨(R u7 Z1135 7),(R Z5289 u109 109),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1993 7),(R Z5793 u109 109),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2938 57),(R Z6748 u68 68),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u1 Z402 1),Z4595,(R (R Z7592 u28 28) u104 104),(R u1 Z402 1)⟩,⟨(R Z1365 u28 28),(R Z5495 u117 117),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2238,(R Z6020 u68 68),Z2238,Z2238⟩,⟨(R u126 Z3198 126),(R Z6865 u68 68),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z657,(R Z4972 u93 93),Z7799,Z657⟩,⟨Z1649,(R Z5584 u93 93),Z1649,Z1649⟩,⟨(R (R Z2448 u109 109) u127 127),(R Z6276 u104 104),(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩,⟨Z3574,Z6986,Z3574,Z3574⟩⟩,⟨⟨(R u1 Z827 1),Z5209,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1817,(R (R Z5701 u63 63) u127 127),Z1817,Z1817⟩,⟨Z2659,Z6520,Z2659,Z2659⟩,⟨Z3786,(R (R (R Z7213 u52 52) u82 82) u116 116),Z3786,Z3786⟩⟩⟩,⟨⟨⟨Z270,(R (R Z4392 u93 93) u109 109),(R Z7480 u104 104),Z270⟩,⟨(R u71 Z1172 71),(R (R (R Z5309 u63 63) u117 117) u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2044,(R Z5829 u109 109),Z2044,Z2044⟩,⟨(R u121 Z2960 121),(R (R Z6783 u28 28) u68 68),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u90 Z472 90),(R (R Z4671 u63 63) u127 127),Z7639,(R u90 Z472 90)⟩,⟨Z1392,(R (R Z5517 u93 93) u117 117),Z1392,Z1392⟩,⟨Z2256,Z6076,Z2256,Z2256⟩,⟨Z3322,Z6892,Z3322,Z3322⟩⟩,⟨⟨(R Z702 u94 94),(R (R Z4990 u63 63) u127 127),(R Z7834 u104 104),(R Z702 u94 94)⟩,⟨(R u65 Z1694 65),(R (R Z5607 u63 63) u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2486,(R (R Z6344 u52 52) u116 116),Z2486,Z2486⟩,⟨Z3632,Z7040,Z3632,Z3632⟩⟩,⟨⟨Z954,(R Z5229 u93 93),Z954,Z954⟩,⟨(R (R Z1866 u68 68) u104 104),(R Z5725 u109 109),(R (R Z1866 u68 68) u104 104),(R (R Z1866 u68 68) u104 104)⟩,⟨(R u62 Z2774 62),Z6592,(R u62 Z2774 62),(R u62 Z2774 62)⟩,⟨Z3840,Z7261,Z3840,Z3840⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3860,(R Z7267 u104 104),(R u1 Z12 1)⟩,⟨(R Z967 u84 84),(R (R (R Z5234 u63 63) u93 93) u127 127),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1876,(R (R Z5737 u63 63) u127 127),Z1876,Z1876⟩,⟨(R u62 Z2786 62),(R Z6612 u104 104),(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨Z292,(R (R (R Z4418 u63 63) u93 93) u127 127),(R Z7489 u82 82),Z292⟩,⟨(R u20 Z1189 20),(R Z5420 u93 93),(R u20 Z1189 20),(R u20 Z1189 20)⟩,⟨Z2053,(R Z5835 u109 109),Z2053,Z2053⟩,⟨(R u62 (R u57 Z2966 57) 62),(R (R (R Z6791 u52 52) u68 68) u116 116),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u12 Z499 12),(R (R Z4692 u63 63) u127 127),Z7654,(R u12 Z499 12)⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R Z5524 u93 93) u109 109),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u12 Z2261 12),Z6104,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3335,Z6901,Z3335,Z3335⟩⟩,⟨⟨(R u7 Z710 7),Z4996,(R (R (R Z7848 u52 52) u104 104) u116 116),(R u7 Z710 7)⟩,⟨(R u65 Z1703 65),(R (R Z5613 u106 106) u117 117),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2502 u104 104),(R (R Z6364 u28 28) u82 82),(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨Z3647,Z7055,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4064,(R Z7308 u82 82),(R u65 Z29 65)⟩,⟨Z1046,Z5253,Z1046,Z1046⟩,⟨Z1931,(R Z5756 u106 106),Z1931,Z1931⟩,⟨Z2837,(R (R (R Z6684 u52 52) u104 104) u116 116),Z2837,Z2837⟩⟩,⟨⟨(R u71 Z325 71),Z4486,(R (R (R Z7520 u52 52) u82 82) u116 116),(R u71 Z325 71)⟩,⟨(R Z1229 u84 84),Z5440,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2157,(R (R Z5868 u63 63) u127 127),Z2157,Z2157⟩,⟨(R Z3069 u127 127),(R (R (R Z6816 u52 52) u68 68) u116 116),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u12 Z557 12),Z4925,(R Z7723 u104 104),(R u12 Z557 12)⟩,⟨(R u62 Z1520 62),(R (R Z5548 u93 93) u106 106),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2316,(R Z6180 u82 82),Z2316,Z2316⟩,⟨Z3425,Z6926,Z3425,Z3425⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z5017 u106 106) u117 117),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1754,Z5640,Z1754,Z1754⟩,⟨(R u121 Z2548 121),(R Z6432 u104 104),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3710,(R (R Z7126 u52 52) u116 116),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u82 82),Z4206,Z7367,(R (R Z87 u68 68) u82 82)⟩,⟨Z1105,(R Z5272 u106 106),Z1105,Z1105⟩,⟨(R Z1973 u104 104),(R (R (R Z5778 u63 63) u106 106) u127 127),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R (R Z2900 u52 52) u64 64),(R Z6725 u68 68),(R (R Z2900 u52 52) u64 64),(R (R Z2900 u52 52) u64 64)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4560 u106 106) u109 109),(R (R (R Z7564 u52 52) u82 82) u116 116),(R u7 Z342 7)⟩,⟨(R (R (R u90 (R Z1339 u82 82) 90) u94 94) u122 122),(R (R (R Z5472 u63 63) u106 106) u127 127),(R (R (R u90 (R Z1339 u82 82) 90) u94 94) u122 122),(R (R (R u90 (R Z1339 u82 82) 90) u94 94) u122 122)⟩,⟨Z2220,(R Z5972 u68 68),Z2220,Z2220⟩,⟨(R u62 (R u57 Z3130 57) 62),(R (R Z6851 u68 68) u104 104),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z621,Z4959,(R (R Z7774 u52 52) u116 116),Z621⟩,⟨Z1608,(R (R Z5568 u93 93) u117 117),Z1608,Z1608⟩,⟨(R u126 Z2394 126),Z6236,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3503,Z6973,Z3503,Z3503⟩⟩,⟨⟨Z799,(R (R Z5046 u63 63) u127 127),Z799,Z799⟩,⟨Z1793,(R Z5670 u106 106),Z1793,Z1793⟩,⟨Z2630,(R Z6493 u28 28),Z2630,Z2630⟩,⟨Z3759,Z7185,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4338 u109 109),(R (R (R Z7451 u28 28) u52 52) u116 116),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1145 7),(R Z5294 u117 117),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2018 71),(R (R Z5806 u63 63) u127 127),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z2943 57),(R Z6755 u68 68),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4624 u109 109),(R Z7613 u104 104),(R u65 Z422 65)⟩,⟨Z1372,(R Z5503 u117 117),Z1372,Z1372⟩,⟨Z2243,Z6036,Z2243,Z2243⟩,⟨(R u126 Z3301 126),(R (R Z6874 u68 68) u104 104),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨Z677,(R Z4977 u93 93),(R Z7809 u104 104),Z677⟩,⟨(R Z1655 u94 94),Z5589,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R (R Z2453 u109 109) u127 127),Z6300,(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,⟨Z3593,Z7001,Z3593,Z3593⟩⟩,⟨⟨(R u65 Z853 65),Z5216,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1823,(R (R Z5707 u63 63) u127 127),Z1823,Z1823⟩,⟨(R Z2664 u116 116),(R Z6544 u28 28),(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3823,Z7224,Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3864,(R (R Z7276 u52 52) u116 116),(R u1 Z17 1)⟩,⟨(R u20 Z973 20),Z5238,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1894,Z5741,Z1894,Z1894⟩,⟨(R u62 Z2792 62),Z6632,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨Z296,Z4423,(R Z7497 u82 82),Z296⟩,⟨Z1197,(R Z5424 u93 93),Z1197,Z1197⟩,⟨(R u57 Z2086 57),(R (R Z5846 u63 63) u127 127),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3020 57),(R (R Z6797 u68 68) u82 82),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z538,(R (R (R Z4718 u63 63) u117 117) u127 127),(R Z7688 u28 28),Z538⟩,⟨Z1458,(R (R Z5532 u93 93) u106 106),Z1458,Z1458⟩,⟨Z2276,Z6127,Z2276,Z2276⟩,⟨Z3372,Z6909,Z3372,Z3372⟩⟩,⟨⟨(R u7 Z720 7),(R Z5002 u106 106),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1718,Z5618,Z1718,Z1718⟩,⟨(R Z2506 u104 104),(R Z6380 u82 82),(R Z2506 u104 104),(R Z2506 u104 104)⟩,⟨Z3661,(R Z7068 u82 82),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4086,Z7326,(R u65 Z33 65)⟩,⟨(R (R Z1073 u93 93) u117 117),(R Z5258 u106 106),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨Z1939,(R (R Z5761 u106 106) u109 109),Z1939,Z1939⟩,⟨(R Z2851 u63 63),(R (R Z6704 u52 52) u116 116),(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4511 u63 63) u127 127),(R (R (R (R Z7529 u28 28) u52 52) u82 82) u116 116),(R u71 Z329 71)⟩,⟨(R Z1234 u84 84),(R Z5456 u109 109),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨Z2162,(R (R Z5872 u63 63) u127 127),Z2162,Z2162⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z6832 u68 68),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R (R u12 Z569 12) u28 28),Z4931,(R Z7737 u28 28),(R (R u12 Z569 12) u28 28)⟩,⟨Z1564,(R Z5556 u93 93),Z1564,Z1564⟩,⟨(R u62 Z2351 62),Z6192,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3437,Z6934,Z3437,Z3437⟩⟩,⟨⟨(R u12 Z765 12),Z5026,(R u12 Z765 12),(R u12 Z765 12)⟩,⟨Z1761,Z5650,Z1761,Z1761⟩,⟨(R Z2581 u52 52),Z6448,(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3716,(R (R Z7143 u52 52) u116 116),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4224 u109 109),(R (R (R Z7390 u52 52) u104 104) u116 116),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1123 u82 82) u94 94),(R (R (R Z5276 u63 63) u106 106) u127 127),(R (R Z1123 u82 82) u94 94),(R (R Z1123 u82 82) u94 94)⟩,⟨Z1977,(R (R Z5783 u106 106) u117 117),Z1977,Z1977⟩,⟨Z2913,(R Z6732 u68 68),Z2913,Z2913⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4576 u106 106) u117 117),(R Z7578 u28 28),(R u71 Z363 71)⟩,⟨Z1353,(R Z5482 u109 109),Z1353,Z1353⟩,⟨Z2224,(R Z5988 u68 68),Z2224,Z2224⟩,⟨(R u62 Z3183 62),(R Z6856 u68 68),(R u62 Z3183 62),(R u62 Z3183 62)⟩⟩,⟨⟨(R Z646 u93 93),(R (R Z4965 u63 63) u127 127),(R Z7787 u104 104),(R Z646 u93 93)⟩,⟨(R (R Z1629 u28 28) u64 64),(R Z5574 u93 93),(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨Z2403,Z6248,Z2403,Z2403⟩,⟨Z3515,(R Z6977 u104 104),Z3515,Z3515⟩⟩,⟨⟨(R Z806 u76 76),(R Z5051 u117 117),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1799,(R Z5685 u109 109),Z1799,Z1799⟩,⟨(R Z2637 u52 52),Z6500,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3775,Z7198,Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4356 u117 117),(R (R Z7459 u52 52) u116 116),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1158 71),(R Z5299 u117 117),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2023 71),(R (R (R Z5813 u63 63) u117 117) u127 127),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z2948 57),(R Z6764 u68 68),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4645 u63 63) u109 109) u127 127),(R Z7623 u104 104),(R u65 Z430 65)⟩,⟨Z1377,(R (R Z5508 u63 63) u127 127),Z1377,Z1377⟩,⟨Z2248,Z6052,Z2248,Z2248⟩,⟨(R u126 Z3305 126),(R (R (R Z6879 u52 52) u68 68) u116 116),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨Z682,(R Z4981 u106 106),(R (R Z7817 u52 52) u116 116),Z682⟩,⟨(R u1 Z1663 1),(R Z5594 u117 117),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2461,Z6316,Z2461,Z2461⟩,⟨Z3614,Z7018,Z3614,Z3614⟩⟩,⟨⟨(R u20 Z868 20),(R (R Z5221 u63 63) u127 127),(R u20 Z868 20),(R u20 Z868 20)⟩,⟨Z1831,(R (R Z5713 u106 106) u117 117),Z1831,Z1831⟩,⟨Z2731,(R (R (R Z6564 u28 28) u52 52) u116 116),Z2731,Z2731⟩,⟨Z3827,(R Z7238 u28 28),Z3827,Z3827⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3874,Z7287,(R u65 Z21 65)⟩,⟨(R (R (R u20 Z994 20) u28 28) u52 52),(R Z5243 u117 117),(R (R (R u20 Z994 20) u28 28) u52 52),(R (R (R u20 Z994 20) u28 28) u52 52)⟩,⟨(R Z1919 u109 109),(R (R Z5746 u63 63) u127 127),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u126 Z2815 126),Z6652,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u7 Z315 7),Z4452,(R Z7508 u82 82),(R u7 Z315 7)⟩,⟨Z1206,(R Z5429 u93 93),Z1206,Z1206⟩,⟨(R u57 Z2100 57),(R (R Z5852 u63 63) u127 127),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z3033 57),(R (R (R (R Z6804 u52 52) u68 68) u82 82) u116 116),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R Z544 u76 76),(R (R Z4727 u63 63) u127 127),Z7701,(R Z544 u76 76)⟩,⟨Z1469,(R Z5539 u93 93),Z1469,Z1469⟩,⟨(R (R Z2292 u76 76) u106 106),Z6140,(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨Z3380,Z6917,Z3380,Z3380⟩⟩,⟨⟨(R u71 Z733 71),Z5006,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1726,(R (R Z5624 u63 63) u127 127),Z1726,Z1726⟩,⟨(R u57 Z2516 57),(R Z6400 u82 82),(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3672,Z7076,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4114,Z7336,(R u1 Z39 1)⟩,⟨Z1077,(R Z5264 u117 117),Z1077,Z1077⟩,⟨Z1950,(R (R (R (R Z5767 u63 63) u106 106) u109 109) u127 127),Z1950,Z1950⟩,⟨(R (R Z2873 u117 117) u127 127),(R Z6715 u68 68),(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z333 71),Z4528,(R (R Z7541 u82 82) u104 104),(R u71 Z333 71)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R (R Z5463 u63 63) u127 127),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2206,Z5906,Z2206,Z2206⟩,⟨Z3116,(R (R (R Z6837 u52 52) u68 68) u116 116),Z3116,Z3116⟩⟩,⟨⟨Z599,Z4935,(R Z7750 u28 28),Z599⟩,⟨(R Z1579 u63 63),(R (R Z5560 u93 93) u109 109),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u62 Z2360 62),Z6208,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3446,(R Z6950 u82 82),Z3446,Z3446⟩⟩,⟨⟨(R u12 Z775 12),(R Z5030 u109 109),(R u12 Z775 12),(R u12 Z775 12)⟩,⟨Z1765,Z5657,Z1765,Z1765⟩,⟨(R Z2586 u52 52),Z6464,(R Z2586 u52 52),(R Z2586 u52 52)⟩,⟨Z3735,(R (R Z7156 u52 52) u116 116),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4251 u63 63) u127 127),Z7419,(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z1128 u82 82) u94 94),(R Z5285 u109 109),(R (R Z1128 u82 82) u94 94),(R (R Z1128 u82 82) u94 94)⟩,⟨(R u7 Z1987 7),(R (R (R Z5787 u63 63) u106 106) u127 127),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R Z2928 u104 104),(R Z6741 u68 68),(R Z2928 u104 104),(R Z2928 u104 104)⟩⟩,⟨⟨(R u1 Z389 1),(R (R (R Z4588 u63 63) u106 106) u127 127),(R (R Z7586 u52 52) u116 116),(R u1 Z389 1)⟩,⟨(R Z1362 u28 28),Z5489,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2233,(R Z6008 u68 68),Z2233,Z2233⟩,⟨(R (R u62 Z3194 62) u64 64),(R Z6860 u68 68),(R (R u62 Z3194 62) u64 64),(R (R u62 Z3194 62) u64 64)⟩⟩,⟨⟨Z652,(R (R Z4969 u93 93) u106 106),(R (R Z7794 u52 52) u116 116),Z652⟩,⟨Z1638,(R (R (R Z5580 u63 63) u93 93) u127 127),Z1638,Z1638⟩,⟨(R Z2427 u63 63),Z6264,(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3534,Z6983,Z3534,Z3534⟩⟩,⟨⟨Z811,(R (R Z5055 u63 63) u127 127),Z811,Z811⟩,⟨Z1814,(R Z5694 u117 117),Z1814,Z1814⟩,⟨Z2656,(R Z6516 u104 104),Z2656,Z2656⟩,⟨Z3782,(R Z7203 u82 82),Z3782,Z3782⟩⟩⟩,⟨⟨⟨Z267,(R (R Z4367 u63 63) u127 127),(R Z7469 u104 104),Z267⟩,⟨(R u71 Z1167 71),Z5305,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2038,(R Z5818 u109 109),Z2038,Z2038⟩,⟨(R u121 Z2957 121),(R (R (R Z6777 u52 52) u68 68) u116 116),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u12 Z444 12),Z4652,(R (R Z7630 u52 52) u116 116),(R u12 Z444 12)⟩,⟨Z1389,(R Z5512 u93 93),Z1389,Z1389⟩,⟨Z2253,(R Z6064 u28 28),Z2253,Z2253⟩,⟨Z3318,(R Z6887 u82 82),Z3318,Z3318⟩⟩,⟨⟨Z696,(R Z4987 u117 117),(R (R (R Z7825 u52 52) u104 104) u116 116),Z696⟩,⟨(R u1 Z1675 1),Z5601,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R Z2477 u64 64),(R Z6332 u104 104),(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3618,Z7033,Z3618,Z3618⟩⟩,⟨⟨(R u20 Z922 20),(R (R Z5225 u93 93) u106 106),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R Z1844 u52 52),Z5719,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨Z2741,Z6580,Z2741,Z2741⟩,⟨Z3835,(R Z7248 u28 28),Z3835,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3878,Z7294,(R u65 Z25 65)⟩,⟨Z1032,Z5247,Z1032,Z1032⟩,⟨(R (R Z1923 u109 109) u117 117),Z5750,(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨Z2825,(R (R Z6668 u52 52) u116 116),Z2825,Z2825⟩⟩,⟨⟨(R u71 Z320 71),Z4471,(R Z7515 u82 82),(R u71 Z320 71)⟩,⟨Z1222,(R Z5433 u106 106),Z1222,Z1222⟩,⟨(R u121 Z2125 121),(R (R Z5861 u63 63) u127 127),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z3048 121),(R Z6811 u68 68),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u12 Z550 12),(R (R Z4732 u63 63) u127 127),(R Z7713 u104 104),(R u12 Z550 12)⟩,⟨(R u62 Z1509 62),(R (R Z5544 u93 93) u106 106),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2304,Z6160,Z2304,Z2304⟩,⟨Z3386,Z6921,Z3386,Z3386⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z5011 u63 63) u127 127),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1739,(R Z5634 u117 117),Z1739,Z1739⟩,⟨(R u121 Z2535 121),Z6416,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3696,(R (R (R Z7093 u52 52) u82 82) u116 116),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4200 u93 93),(R (R Z7341 u52 52) u116 116),(R u1 Z45 1)⟩,⟨Z1088,(R Z5268 u106 106),Z1088,Z1088⟩,⟨Z1968,(R (R (R Z5773 u63 63) u106 106) u127 127),Z1968,Z1968⟩,⟨Z2878,(R Z6719 u68 68),Z2878,Z2878⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4550 u63 63) u127 127),(R (R Z7557 u82 82) u104 104),(R u7 Z338 7)⟩,⟨(R u121 Z1277 121),(R Z5467 u106 106),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2213,(R Z5956 u68 68),Z2213,Z2213⟩,⟨(R (R Z3121 u116 116) u122 122),(R (R (R Z6843 u28 28) u68 68) u104 104),(R (R Z3121 u116 116) u122 122),(R (R Z3121 u116 116) u122 122)⟩⟩,⟨⟨Z609,Z4954,(R (R (R (R Z7761 u28 28) u52 52) u104 104) u116 116),Z609⟩,⟨(R (R Z1602 u93 93) u127 127),(R (R Z5564 u93 93) u109 109),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R u62 Z2367 62),Z6220,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3456,Z6965,Z3456,Z3456⟩⟩,⟨⟨Z782,Z5036,Z782,Z782⟩,⟨Z1787,(R (R Z5662 u63 63) u127 127),Z1787,Z1787⟩,⟨(R (R Z2611 u82 82) u122 122),Z6480,(R (R Z2611 u82 82) u122 122),(R (R Z2611 u82 82) u122 122)⟩,⟨Z3754,Z7173,Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u20 (R u12 Z161 12) 20),Z4320,Z7435,(R u20 (R u12 Z161 12) 20)⟩,⟨(R u7 Z1137 7),(R Z5290 u109 109),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1995 7),(R Z5794 u109 109),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2939 57),(R Z6749 u68 68),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u1 Z405 1),Z4614,(R (R (R Z7595 u28 28) u52 52) u116 116),(R u1 Z405 1)⟩,⟨(R Z1366 u28 28),Z5496,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2239,(R (R (R Z6023 u52 52) u68 68) u116 116),Z2239,Z2239⟩,⟨(R u126 Z3201 126),(R Z6866 u68 68),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z663,(R Z4973 u93 93),Z7800,Z663⟩,⟨Z1650,(R (R (R Z5585 u63 63) u93 93) u127 127),Z1650,Z1650⟩,⟨(R Z2449 u109 109),Z6284,(R Z2449 u109 109),(R Z2449 u109 109)⟩,⟨Z3575,Z6988,Z3575,Z3575⟩⟩,⟨⟨(R u1 Z828 1),Z5211,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1818,(R Z5703 u117 117),Z1818,Z1818⟩,⟨(R Z2660 u116 116),Z6524,(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3789,Z7215,Z3789,Z3789⟩⟩⟩,⟨⟨⟨Z271,(R Z4396 u93 93),(R (R (R Z7481 u52 52) u104 104) u116 116),Z271⟩,⟨(R u71 Z1174 71),Z5310,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2047,(R Z5830 u109 109),Z2047,Z2047⟩,⟨(R u121 Z2961 121),(R Z6784 u68 68),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u90 Z483 90),(R (R Z4672 u63 63) u127 127),(R (R Z7641 u52 52) u116 116),(R u90 Z483 90)⟩,⟨Z1393,(R Z5518 u93 93),Z1393,Z1393⟩,⟨(R u12 Z2257 12),Z6080,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3324,Z6893,Z3324,Z3324⟩⟩,⟨⟨(R Z703 u94 94),Z4991,(R (R (R Z7835 u52 52) u104 104) u116 116),(R Z703 u94 94)⟩,⟨(R u65 Z1695 65),(R Z5608 u106 106),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2487,Z6348,Z2487,Z2487⟩,⟨Z3635,(R Z7048 u104 104),Z3635,Z3635⟩⟩,⟨⟨Z958,(R Z5230 u93 93),Z958,Z958⟩,⟨(R (R (R Z1867 u68 68) u104 104) u116 116),(R Z5726 u109 109),(R (R (R Z1867 u68 68) u104 104) u116 116),(R (R (R Z1867 u68 68) u104 104) u116 116)⟩,⟨(R u62 Z2777 62),(R (R Z6595 u52 52) u116 116),(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3841,Z7262,Z3841,Z3841⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3861,(R (R Z7270 u52 52) u116 116),(R u1 Z13 1)⟩,⟨(R Z968 u84 84),Z5235,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1879,Z5738,Z1879,Z1879⟩,⟨(R u62 Z2787 62),Z6616,(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨Z293,(R (R (R Z4419 u63 63) u93 93) u127 127),(R (R Z7491 u28 28) u82 82),Z293⟩,⟨Z1191,(R (R Z5421 u93 93) u106 106),Z1191,Z1191⟩,⟨Z2054,(R (R (R Z5836 u63 63) u109 109) u127 127),Z2054,Z2054⟩,⟨(R u62 (R u57 Z2970 57) 62),(R (R Z6794 u68 68) u82 82),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u12 Z503 12),(R (R Z4706 u63 63) u127 127),(R (R Z7658 u52 52) u116 116),(R u12 Z503 12)⟩,⟨Z1449,(R Z5527 u93 93),Z1449,Z1449⟩,⟨(R u12 Z2262 12),Z6108,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3337,(R Z6903 u82 82),Z3337,Z3337⟩⟩,⟨⟨(R u7 Z713 7),Z4997,(R (R Z7849 u52 52) u116 116),(R u7 Z713 7)⟩,⟨(R u65 Z1704 65),(R Z5614 u106 106),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2503,(R Z6368 u82 82),Z2503,Z2503⟩,⟨Z3651,Z7056,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4068 u93 93),(R Z7309 u82 82),(R u65 Z30 65)⟩,⟨Z1047,(R Z5254 u117 117),Z1047,Z1047⟩,⟨Z1935,(R Z5758 u106 106),Z1935,Z1935⟩,⟨Z2838,(R Z6688 u104 104),Z2838,Z2838⟩⟩,⟨⟨(R u71 Z326 71),Z4491,(R (R Z7522 u28 28) u82 82),(R u71 Z326 71)⟩,⟨(R Z1230 u84 84),(R (R Z5442 u63 63) u127 127),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨Z2159,(R Z5869 u117 117),Z2159,Z2159⟩,⟨Z3071,(R Z6818 u68 68),Z3071,Z3071⟩⟩,⟨⟨(R u12 Z559 12),Z4926,(R (R (R Z7725 u52 52) u104 104) u116 116),(R u12 Z559 12)⟩,⟨Z1553,(R (R Z5549 u93 93) u106 106),Z1553,Z1553⟩,⟨Z2318,Z6184,Z2318,Z2318⟩,⟨Z3427,Z6928,Z3427,Z3427⟩⟩,⟨⟨(R u71 Z751 71),(R Z5018 u106 106),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1757,(R (R Z5642 u63 63) u127 127),Z1757,Z1757⟩,⟨(R Z2556 u117 117),Z6436,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3712,(R Z7128 u28 28),Z3712,Z3712⟩⟩⟩,⟨⟨⟨Z88,Z4207,(R (R Z7375 u52 52) u116 116),Z88⟩,⟨Z1106,(R (R Z5273 u106 106) u117 117),Z1106,Z1106⟩,⟨(R Z1974 u104 104),(R Z5780 u106 106),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R (R Z2903 u52 52) u64 64),(R (R Z6726 u68 68) u104 104),(R (R Z2903 u52 52) u64 64),(R (R Z2903 u52 52) u64 64)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4562 u106 106),(R (R (R Z7566 u52 52) u82 82) u116 116),(R u7 Z343 7)⟩,⟨(R (R (R u90 (R Z1340 u82 82) 90) u94 94) u122 122),Z5476,(R (R (R u90 (R Z1340 u82 82) 90) u94 94) u122 122),(R (R (R u90 (R Z1340 u82 82) 90) u94 94) u122 122)⟩,⟨Z2221,(R (R Z5976 u68 68) u82 82),Z2221,Z2221⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z6852 u68 68),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z623,Z4960,Z7778,Z623⟩,⟨Z1609,(R Z5569 u93 93),Z1609,Z1609⟩,⟨(R (R Z2396 u106 106) u109 109),(R Z6240 u82 82),(R (R Z2396 u106 106) u109 109),(R (R Z2396 u106 106) u109 109)⟩,⟨Z3505,Z6974,Z3505,Z3505⟩⟩,⟨⟨Z800,Z5048,Z800,Z800⟩,⟨Z1794,(R (R (R Z5671 u63 63) u106 106) u127 127),Z1794,Z1794⟩,⟨Z2632,(R Z6495 u28 28),Z2632,Z2632⟩,⟨Z3760,Z7189,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4340 u109 109),(R Z7456 u104 104),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1146 7),Z5295,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2019 71),Z5809,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z2945 57),(R Z6760 u68 68),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4636 u109 109) u117 117),Z7614,(R u65 Z424 65)⟩,⟨Z1373,(R (R (R Z5505 u63 63) u117 117) u127 127),Z1373,Z1373⟩,⟨Z2244,Z6040,Z2244,Z2244⟩,⟨(R u126 Z3302 126),(R (R Z6875 u68 68) u104 104),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z678,(R (R (R Z4978 u63 63) u93 93) u127 127),(R (R (R Z7810 u52 52) u104 104) u116 116),Z678⟩,⟨(R Z1656 u94 94),(R Z5590 u109 109),(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨Z2454,Z6304,Z2454,Z2454⟩,⟨Z3595,Z7003,Z3595,Z3595⟩⟩,⟨⟨(R u65 Z854 65),Z5217,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1825,(R (R Z5709 u106 106) u109 109),Z1825,Z1825⟩,⟨Z2665,(R Z6548 u28 28),Z2665,Z2665⟩,⟨Z3824,(R (R Z7225 u52 52) u116 116),Z3824,Z3824⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3866,(R Z7278 u104 104),(R u1 Z18 1)⟩,⟨(R u20 Z976 20),(R Z5239 u109 109),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z1895,(R (R Z5742 u63 63) u127 127),Z1895,Z1895⟩,⟨(R u126 Z2809 126),(R Z6636 u104 104),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨Z297,(R Z4430 u106 106),(R (R (R Z7499 u52 52) u82 82) u116 116),Z297⟩,⟨(R u20 Z1200 20),(R Z5425 u93 93),(R u20 Z1200 20),(R u20 Z1200 20)⟩,⟨(R u57 Z2089 57),(R Z5847 u117 117),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3021 57),(R (R Z6799 u68 68) u82 82),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R Z540 u76 76),(R (R (R Z4719 u63 63) u117 117) u127 127),(R Z7693 u28 28),(R Z540 u76 76)⟩,⟨Z1459,(R Z5536 u93 93),Z1459,Z1459⟩,⟨Z2285,Z6128,Z2285,Z2285⟩,⟨Z3373,Z6911,Z3373,Z3373⟩⟩,⟨⟨(R u7 Z722 7),Z5003,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1720,Z5620,Z1720,Z1720⟩,⟨Z2507,(R (R Z6384 u82 82) u104 104),Z2507,Z2507⟩,⟨Z3663,Z7069,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4100,Z7332,(R u65 Z34 65)⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z5260 u109 109),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z1942,(R (R (R Z5764 u106 106) u109 109) u117 117),Z1942,Z1942⟩,⟨Z2857,Z6708,Z2857,Z2857⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4512 u63 63) u127 127),(R Z7531 u82 82),(R u71 Z330 71)⟩,⟨Z1235,Z5457,Z1235,Z1235⟩,⟨Z2189,Z5890,Z2189,Z2189⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R Z6834 u68 68) u104 104),(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R (R u12 Z570 12) u28 28),Z4932,(R Z7738 u28 28),(R (R u12 Z570 12) u28 28)⟩,⟨Z1574,(R Z5557 u93 93),Z1574,Z1574⟩,⟨(R u62 Z2354 62),(R Z6196 u28 28),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3439,Z6937,Z3439,Z3439⟩⟩,⟨⟨(R u12 Z770 12),Z5027,(R u12 Z770 12),(R u12 Z770 12)⟩,⟨(R Z1762 u106 106),(R (R Z5651 u63 63) u127 127),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R Z2582 u52 52),Z6452,(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3718,Z7146,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4233,(R (R Z7401 u28 28) u82 82),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z1124 u82 82) u94 94),(R Z5277 u109 109),(R (R Z1124 u82 82) u94 94),(R (R Z1124 u82 82) u94 94)⟩,⟨(R u7 Z1981 7),(R (R Z5784 u106 106) u117 117),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R Z2925 u104 104) u116 116),(R Z6733 u68 68),(R (R Z2925 u104 104) u116 116),(R (R Z2925 u104 104) u116 116)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4582 u106 106),Z7581,(R u71 Z368 71)⟩,⟨Z1358,(R Z5485 u109 109),Z1358,Z1358⟩,⟨Z2226,(R (R Z5992 u28 28) u68 68),Z2226,Z2226⟩,⟨(R u62 Z3191 62),(R Z6857 u68 68),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R (R Z649 u93 93) u109 109),(R Z4966 u93 93),(R (R (R Z7789 u52 52) u104 104) u116 116),(R (R Z649 u93 93) u109 109)⟩,⟨(R (R Z1631 u28 28) u64 64),(R (R (R Z5576 u63 63) u93 93) u127 127),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2412,Z6252,Z2412,Z2412⟩,⟨Z3519,Z6978,Z3519,Z3519⟩⟩,⟨⟨(R Z807 u76 76),(R Z5052 u117 117),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1805,(R (R (R Z5686 u63 63) u109 109) u127 127),Z1805,Z1805⟩,⟨Z2651,Z6504,Z2651,Z2651⟩,⟨Z3776,Z7199,Z3776,Z3776⟩⟩⟩,⟨⟨⟨Z247,Z4360,Z7461,Z247⟩,⟨(R u71 Z1161 71),Z5300,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2024 u104 104),Z5814,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u121 Z2954 121),(R Z6767 u68 68),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u65 Z431 65),(R (R (R Z4646 u63 63) u109 109) u127 127),(R (R (R Z7625 u52 52) u104 104) u116 116),(R u65 Z431 65)⟩,⟨Z1384,(R Z5509 u93 93),Z1384,Z1384⟩,⟨(R u12 Z2249 12),Z6055,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R u126 Z3306 126),(R (R (R Z6881 u52 52) u68 68) u116 116),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z683,Z4982,(R (R Z7821 u52 52) u116 116),Z683⟩,⟨(R u1 Z1668 1),Z5596,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2463,Z6320,Z2463,Z2463⟩,⟨Z3615,Z7023,Z3615,Z3615⟩⟩,⟨⟨(R u20 Z877 20),(R Z5222 u93 93),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1833,(R Z5714 u106 106),Z1833,Z1833⟩,⟨Z2732,(R Z6568 u28 28),Z2732,Z2732⟩,⟨Z3829,Z7239,Z3829,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3875,(R (R Z7288 u52 52) u116 116),(R u65 Z22 65)⟩,⟨(R (R (R u20 Z995 20) u28 28) u52 52),Z5244,(R (R (R u20 Z995 20) u28 28) u52 52),(R (R (R u20 Z995 20) u28 28) u52 52)⟩,⟨(R Z1920 u117 117),(R Z5747 u117 117),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u126 Z2816 126),(R Z6656 u104 104),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u7 Z317 7),Z4460,(R (R (R Z7510 u52 52) u82 82) u116 116),(R u7 Z317 7)⟩,⟨Z1210,(R (R (R Z5430 u63 63) u93 93) u127 127),Z1210,Z1210⟩,⟨(R u57 Z2102 57),(R (R Z5856 u63 63) u127 127),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z3034 57),(R Z6806 u68 68),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z545,(R (R Z4729 u63 63) u127 127),(R (R Z7703 u52 52) u116 116),Z545⟩,⟨Z1470,(R Z5540 u93 93),Z1470,Z1470⟩,⟨(R (R Z2294 u76 76) u106 106),Z6144,(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,⟨Z3382,(R Z6918 u82 82),Z3382,Z3382⟩⟩,⟨⟨(R u71 Z736 71),(R Z5008 u117 117),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1729,(R Z5629 u109 109),Z1729,Z1729⟩,⟨(R u57 Z2518 57),Z6404,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3689,Z7078,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4118 u63 63) u127 127),Z7337,(R u1 Z41 1)⟩,⟨Z1079,Z5265,Z1079,Z1079⟩,⟨Z1956,(R Z5768 u106 106),Z1956,Z1956⟩,⟨(R (R Z2875 u117 117) u127 127),(R Z6716 u68 68),(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩⟩,⟨⟨Z334,(R Z4540 u117 117),(R (R (R Z7544 u52 52) u82 82) u116 116),Z334⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z5464 u106 106),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2207,Z5910,Z2207,Z2207⟩,⟨(R (R Z3118 u116 116) u122 122),(R (R Z6839 u28 28) u68 68),(R (R Z3118 u116 116) u122 122),(R (R Z3118 u116 116) u122 122)⟩⟩,⟨⟨Z602,(R (R Z4936 u63 63) u127 127),(R (R (R Z7752 u28 28) u52 52) u116 116),Z602⟩,⟨Z1584,(R (R Z5561 u93 93) u109 109),Z1584,Z1584⟩,⟨(R u62 Z2362 62),Z6209,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3451,(R Z6953 u82 82),Z3451,Z3451⟩⟩,⟨⟨(R u12 Z776 12),(R Z5033 u109 109),(R u12 Z776 12),(R u12 Z776 12)⟩,⟨Z1773,Z5658,Z1773,Z1773⟩,⟨(R (R Z2607 u116 116) u122 122),Z6468,(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩,⟨Z3737,(R Z7158 u104 104),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u20 (R u12 Z155 12) 20),(R (R Z4252 u63 63) u127 127),Z7420,(R u20 (R u12 Z155 12) 20)⟩,⟨Z1129,(R Z5287 u109 109),Z1129,Z1129⟩,⟨(R u7 Z1990 7),(R (R (R Z5788 u63 63) u106 106) u127 127),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R Z2929 u104 104) u116 116),(R Z6744 u68 68),(R (R Z2929 u104 104) u116 116),(R (R Z2929 u104 104) u116 116)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4590 u109 109),(R Z7588 u28 28),(R u1 Z392 1)⟩,⟨(R Z1363 u28 28),Z5491,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2236,(R (R Z6012 u68 68) u104 104),Z2236,Z2236⟩,⟨(R u126 Z3195 126),(R (R (R Z6861 u52 52) u68 68) u116 116),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z653,(R Z4970 u93 93),(R (R Z7796 u52 52) u116 116),Z653⟩,⟨Z1639,(R (R Z5582 u93 93) u117 117),Z1639,Z1639⟩,⟨Z2432,Z6268,Z2432,Z2432⟩,⟨Z3550,Z6984,Z3550,Z3550⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z5056 u63 63) u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1815,Z5696,Z1815,Z1815⟩,⟨Z2657,Z6517,Z2657,Z2657⟩,⟨Z3783,(R Z7204 u82 82),Z3783,Z3783⟩⟩⟩,⟨⟨⟨Z268,(R (R Z4368 u63 63) u127 127),Z7471,Z268⟩,⟨(R u71 Z1169 71),(R (R Z5306 u63 63) u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2041,(R (R (R Z5822 u63 63) u109 109) u127 127),Z2041,Z2041⟩,⟨(R u121 Z2958 121),(R Z6780 u68 68),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u12 Z453 12),(R Z4660 u117 117),(R (R Z7632 u52 52) u116 116),(R u12 Z453 12)⟩,⟨Z1390,(R Z5515 u93 93),Z1390,Z1390⟩,⟨Z2254,Z6068,Z2254,Z2254⟩,⟨Z3319,Z6888,Z3319,Z3319⟩⟩,⟨⟨(R Z699 u94 94),Z4988,(R (R Z7828 u52 52) u116 116),(R Z699 u94 94)⟩,⟨(R u65 Z1689 65),(R Z5604 u117 117),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2480 u64 64),Z6336,(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3619,Z7037,Z3619,Z3619⟩⟩,⟨⟨(R u20 Z926 20),(R Z5226 u93 93),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1846,Z5723,Z1846,Z1846⟩,⟨Z2744,(R Z6584 u104 104),Z2744,Z2744⟩,⟨Z3837,(R Z7253 u28 28),Z3837,Z3837⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3879,Z7295,(R u65 Z26 65)⟩,⟨Z1038,(R Z5248 u106 106),Z1038,Z1038⟩,⟨Z1924,(R (R Z5751 u63 63) u127 127),Z1924,Z1924⟩,⟨Z2826,Z6672,Z2826,Z2826⟩⟩,⟨⟨(R u71 Z321 71),(R Z4474 u106 106),(R Z7516 u82 82),(R u71 Z321 71)⟩,⟨Z1223,Z5434,Z1223,Z1223⟩,⟨(R (R Z2131 u106 106) u109 109),(R (R Z5862 u63 63) u127 127),(R (R Z2131 u106 106) u109 109),(R (R Z2131 u106 106) u109 109)⟩,⟨(R u121 Z3058 121),(R (R Z6813 u68 68) u104 104),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u12 Z551 12),Z4922,Z7714,(R u12 Z551 12)⟩,⟨(R u62 Z1510 62),(R (R Z5545 u93 93) u106 106),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2308,Z6168,Z2308,Z2308⟩,⟨Z3388,(R Z6922 u28 28),Z3388,Z3388⟩⟩,⟨⟨(R u71 Z745 71),(R Z5012 u106 106),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1741,Z5635,Z1741,Z1741⟩,⟨(R u121 Z2541 121),Z6420,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3706,Z7100,Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4201,(R Z7356 u28 28),(R u65 Z66 65)⟩,⟨Z1098,(R (R Z5269 u106 106) u109 109),Z1098,Z1098⟩,⟨Z1969,(R Z5774 u106 106),Z1969,Z1969⟩,⟨Z2881,(R Z6720 u68 68),Z2881,Z2881⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4551 u63 63) u127 127),(R (R (R (R Z7559 u52 52) u82 82) u104 104) u116 116),(R u7 Z339 7)⟩,⟨(R u90 Z1317 90),(R Z5468 u106 106),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2216,(R Z5964 u68 68),Z2216,Z2216⟩,⟨(R (R Z3123 u116 116) u122 122),(R (R Z6844 u28 28) u68 68),(R (R Z3123 u116 116) u122 122),(R (R Z3123 u116 116) u122 122)⟩⟩,⟨⟨Z615,Z4955,(R (R (R Z7764 u28 28) u52 52) u116 116),Z615⟩,⟨(R (R Z1603 u93 93) u127 127),(R (R (R (R Z5565 u63 63) u93 93) u109 109) u127 127),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R u62 Z2368 62),Z6224,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3458,Z6967,Z3458,Z3458⟩⟩,⟨⟨Z788,(R Z5038 u117 117),Z788,Z788⟩,⟨Z1788,(R Z5663 u106 106),Z1788,Z1788⟩,⟨(R (R (R Z2612 u82 82) u116 116) u122 122),Z6484,(R (R (R Z2612 u82 82) u116 116) u122 122),(R (R (R Z2612 u82 82) u116 116) u122 122)⟩,⟨Z3756,(R Z7174 u82 82),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4328,(R (R Z7442 u52 52) u116 116),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1139 7),(R (R (R Z5291 u63 63) u109 109) u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1996 7),(R (R (R Z5795 u63 63) u109 109) u127 127),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z2940 57),(R (R Z6750 u68 68) u82 82),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4618 u63 63) u127 127),(R (R Z7603 u52 52) u116 116),(R u65 Z415 65)⟩,⟨Z1368,(R (R Z5498 u63 63) u127 127),Z1368,Z1368⟩,⟨Z2240,(R (R (R Z6024 u52 52) u68 68) u116 116),Z2240,Z2240⟩,⟨(R u126 Z3202 126),(R (R (R Z6867 u52 52) u68 68) u116 116),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z667,(R Z4974 u93 93),(R (R Z7801 u52 52) u116 116),Z667⟩,⟨Z1651,(R (R (R Z5586 u63 63) u93 93) u127 127),Z1651,Z1651⟩,⟨(R (R Z2450 u109 109) u127 127),(R (R Z6288 u52 52) u116 116),(R (R Z2450 u109 109) u127 127),(R (R Z2450 u109 109) u127 127)⟩,⟨Z3579,(R (R Z6990 u52 52) u116 116),Z3579,Z3579⟩⟩,⟨⟨(R u1 Z830 1),(R Z5212 u106 106),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1819,(R (R (R Z5704 u63 63) u117 117) u127 127),Z1819,Z1819⟩,⟨(R Z2661 u116 116),(R (R Z6528 u52 52) u116 116),(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3803,Z7216,Z3803,Z3803⟩⟩⟩,⟨⟨⟨Z287,(R Z4402 u93 93),(R (R Z7484 u52 52) u116 116),Z287⟩,⟨(R u71 Z1175 71),(R (R Z5311 u63 63) u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2050,(R (R (R Z5831 u63 63) u109 109) u127 127),Z2050,Z2050⟩,⟨(R u121 Z2962 121),(R Z6785 u68 68),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R (R Z488 u76 76) u106 106),Z4684,(R Z7646 u28 28),(R (R Z488 u76 76) u106 106)⟩,⟨(R u90 Z1421 90),(R Z5519 u93 93),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u12 Z2258 12),(R Z6084 u104 104),(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3326,Z6895,Z3326,Z3326⟩⟩,⟨⟨(R Z704 u94 94),(R Z4992 u106 106),(R (R Z7842 u52 52) u116 116),(R Z704 u94 94)⟩,⟨(R u65 Z1698 65),(R Z5610 u106 106),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2493,(R Z6352 u82 82),Z2493,Z2493⟩,⟨Z3642,Z7049,Z3642,Z3642⟩⟩,⟨⟨Z961,(R (R Z5231 u93 93) u117 117),Z961,Z961⟩,⟨(R (R (R Z1869 u68 68) u104 104) u116 116),(R Z5729 u109 109),(R (R (R Z1869 u68 68) u104 104) u116 116),(R (R (R Z1869 u68 68) u104 104) u116 116)⟩,⟨(R u62 Z2780 62),(R (R Z6596 u52 52) u116 116),(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3854,(R (R Z7263 u52 52) u116 116),Z3854,Z3854⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35427 ok35427)
