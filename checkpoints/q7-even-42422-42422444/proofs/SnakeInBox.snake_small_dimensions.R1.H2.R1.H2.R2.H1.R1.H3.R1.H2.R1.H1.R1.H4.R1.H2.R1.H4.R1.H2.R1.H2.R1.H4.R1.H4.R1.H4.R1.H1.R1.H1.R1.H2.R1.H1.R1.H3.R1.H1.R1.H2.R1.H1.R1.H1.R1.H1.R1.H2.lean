import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s34183 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 105562444922920) (lf 8191147077034557440008) (lf 155653)) (node (lf 516145) (lf 8412670146501176623132) (lf 972878685991010346) (lf 516145)) (node (lf 48933972254741) (lf 1026920777310224438) (lf 48933972254741) (lf 48933972254741)) (node (lf 132507192107185) (lf 14362165334) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 112710479126669) (lf 1138746) (lf 1044936278015803404) (lf 112710479126669)) (node (lf 34638576050203) (lf 105560230330408) (lf 8781623065464292442182) (lf 34638576050203)) (node (lf 136904298930389) (lf 131948912263226) (lf 136904298930389) (lf 136904298930389)) (node (lf 1007725) (lf 1130484879725854732) (lf 1007725) (lf 1007725))) (node (node (lf 118209782145171) (lf 14362402902) (lf 909811792090497050) (lf 118209782145171)) (node (lf 125908377215173) (lf 8264961094718503436332) (lf 125908377215173) (lf 125908377215173)) (node (lf 15504023779) (lf 1080969471202246720) (lf 15504023779) (lf 15504023779)) (node (lf 3309863) (lf 1130507971215212582) (lf 3309863) (lf 3309863))) (node (node (lf 158336117375009) (lf 8412490002516081475612) (lf 1044926379994693668) (lf 158336117375009)) (node (lf 1044953874296258696) (lf 8855464070661142249516) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 66528037642313) (lf 1117004865827717196) (lf 66528037642313) (lf 66528037642313)) (node (lf 3506533) (lf 7010429355525432049672) (lf 3506533) (lf 3506533)))) (node (node (node (lf 1204363) (lf 136348502523944) (lf 8560145008904202862600) (lf 1204363)) (node (lf 106114751766673) (lf 10469720092) (lf 7305793455477668479024) (lf 106114751766673)) (node (lf 52232775721031) (lf 136351656640566) (lf 52232775721031) (lf 52232775721031)) (node (lf 1007715) (lf 1035951066711900256) (lf 1007715) (lf 1007715))) (node (node (lf 1695883) (lf 12886040640) (lf 855765297221861396) (lf 1695883)) (node (lf 12886466742) (lf 1080976068271767592) (lf 12886466742) (lf 12886466742)) (node (lf 1810525) (lf 900825484630753344) (lf 1810525) (lf 1810525)) (node (lf 17248952545) (lf 1130507970007253012) (lf 17248952545) (lf 17248952545))) (node (node (lf 118759605059720) (lf 1117015862219309152) (lf 972878684917268506) (lf 118759605059720)) (node (lf 1468220762355195970) (lf 11543199788) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 128108474425541) (lf 8265096218100487585864) (lf 128108474425541) (lf 128108474425541)) (node (lf 3408193) (lf 1130525563669954602) (lf 3408193) (lf 3408193))) (node (node (lf 56627600613411) (lf 9150404801462079504412) (lf 127555697704996) (lf 56627600613411)) (node (lf 51132458688525) (lf 1008906378532044854) (lf 51132458688525) (lf 51132458688525)) (node (lf 1080992019110461640) (lf 13691076684) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3391859) (lf 8559964864919107715080) (lf 3391859) (lf 3391859)))) (node (node (node (lf 4630814725) (lf 1116987274916986924) (lf 8560262102494514708488) (lf 4630814725)) (node (lf 12282388627) (lf 864785690750451752) (lf 909835988728627270) (lf 12282388627)) (node (lf 122609976631495) (lf 1008916274136809530) (lf 122609976631495) (lf 122609976631495)) (node (lf 958565) (lf 131956697071716) (lf 958565) (lf 958565))) (node (node (lf 10403094675) (lf 13422878792) (lf 8781623037976501747732) (lf 10403094675)) (node (lf 140750441873584) (lf 14362001448) (lf 140750441873584) (lf 140750441873584)) (node (lf 14832738461) (lf 112163071557696) (lf 14832738461) (lf 14832738461)) (node (lf 3260681) (lf 1130496975293464602) (lf 3260681) (lf 3260681))) (node (node (lf 18143888236557) (lf 131950724382826) (lf 96760244764704) (lf 18143888236557)) (node (lf 8486466157489704943750) (lf 900814490588217388) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 128108608643271) (lf 8486529204579442917448) (lf 128108608643271) (lf 128108608643271)) (node (lf 3490125) (lf 138002266783818) (lf 3490125) (lf 3490125))) (node (node (lf 57727112241161) (lf 7822284264148849655836) (lf 828759099599880230) (lf 57727112241161)) (node (lf 1062970472097415308) (lf 900819987072614454) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 7315742765) (lf 8486511196778003169364) (lf 7315742765) (lf 7315742765)) (node (lf 3441021) (lf 1071931485487104008) (lf 3441021) (lf 3441021)))) (node (node (node (lf 145140367032329) (lf 12214919222) (lf 101164465258508) (lf 145140367032329)) (node (lf 105015642841239) (lf 1116992771199516712) (lf 8191264200311683235902) (lf 105015642841239)) (node (lf 53332287332425) (lf 963886874261880890) (lf 53332287332425) (lf 53332287332425)) (node (lf 13872496543863466164312) (lf 137997836353544) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1286293) (lf 1008922874092453972) (lf 882806692101259286) (lf 1286293)) (node (lf 46734143692867) (lf 126450951569448) (lf 46734143692867) (lf 46734143692867)) (node (lf 53332690018337) (lf 1008911876090445888) (lf 53332690018337) (lf 53332690018337)) (node (lf 3326231) (lf 138003608223776) (lf 3326231) (lf 3326231))) (node (node (lf 86321998758028) (lf 963856087935942684) (lf 972881979022753824) (lf 86321998758028)) (node (lf 5973286921) (lf 954857686116761644) (lf 5973286921) (lf 5973286921)) (node (lf 62129454243941) (lf 8265096220299510841420) (lf 62129454243941) (lf 62129454243941)) (node (lf 3342681) (lf 1130534361910591562) (lf 3342681) (lf 3342681))) (node (node (lf 59926672416811) (lf 900805694495195164) (lf 8560145025396877279270) (lf 59926672416811)) (node (lf 1513271053890715720) (lf 954863182601158710) (lf 1513271053890715720) (lf 1513271053890715720)) (node (lf 7584211051) (lf 136353669906516) (lf 7584211051) (lf 7584211051)) (node (lf 1008892087498440732) (lf 7969741112153366380552) (lf 1008892087498440732) (lf 1008892087498440732))))) (node (node (node (node (lf 548883) (lf 112159514787880) (lf 882806691161735176) (lf 548883)) (node (lf 909355) (lf 9150539909450900865052) (lf 8191210146121038413866) (lf 909355)) (node (lf 102762974726246480931749908) (lf 1008906379203444790) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 132507057856689) (lf 15033172058) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 112711552835717) (lf 954868683447631936) (lf 8560262104693537964044) (lf 112711552835717)) (node (lf 4362575931) (lf 954873077803057192) (lf 8560262138778398425162) (lf 4362575931)) (node (lf 16711885013) (lf 1080987063388209210) (lf 16711885013) (lf 16711885013)) (node (lf 761917) (lf 1130494775330652172) (lf 761917) (lf 761917))) (node (node (lf 14563860629) (lf 126453166162010) (lf 972862187813240858) (lf 14563860629)) (node (lf 117111747289221) (lf 9150404810258172526636) (lf 117111747289221) (lf 117111747289221)) (node (lf 15504007331) (lf 136352327729216) (lf 15504007331) (lf 15504007331)) (node (lf 3244337) (lf 1130522264866586662) (lf 3244337) (lf 3244337))) (node (node (lf 3422871587) (lf 9150359765465805717532) (lf 1044928579017981988) (lf 3422871587)) (node (lf 58829979607107) (lf 8855473077860397006892) (lf 58829979607107) (lf 58829979607107)) (node (lf 108807456308923179341512744) (lf 1008918473831350348) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3457383) (lf 8559955857719852957704) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1597587) (lf 94567328596012) (lf 7969876220142187741192) (lf 1597587)) (node (lf 105564995944592) (lf 8855446047466539712540) (lf 8781695110963702595632) (lf 105564995944592)) (node (lf 52232641372183) (lf 963875879145439290) (lf 52232641372183) (lf 52232641372183)) (node (lf 2056439) (lf 1080987063388291168) (lf 2056439) (lf 2056439))) (node (node (lf 927828394321723526) (lf 963880280480464968) (lf 7305676346494193844244) (lf 927828394321723526)) (node (lf 1581121) (lf 1008922871206674472) (lf 1581121) (lf 1581121)) (node (lf 6241869853) (lf 8855337980866691924032) (lf 6241869853) (lf 6241869853)) (node (lf 3162371) (lf 1130494776001740822) (lf 3162371) (lf 3162371))) (node (node (lf 50031738724379) (lf 1035953267949748324) (lf 7969849208440028119066) (lf 50031738724379)) (node (lf 113812943986883) (lf 7896071249239915102252) (lf 113812943986883) (lf 113812943986883)) (node (lf 127558718603460) (lf 116561655005256) (lf 127558718603460) (lf 127558718603460)) (node (lf 3195205) (lf 855780694075883568) (lf 3195205) (lf 3195205))) (node (node (lf 3691307043) (lf 918820090991296540) (lf 1044939574134423588) (lf 3691307043)) (node (lf 7315496973) (lf 12214288438) (lf 7315496973) (lf 7315496973)) (node (lf 61030211084363) (lf 8265105231896812109908) (lf 61030211084363) (lf 61030211084363)) (node (lf 3375481) (lf 828747002958528520) (lf 3375481) (lf 3375481)))) (node (node (node (lf 10000375941) (lf 900819990360948790) (lf 828743704692031500) (lf 10000375941)) (node (lf 1458324) (lf 94565113888808) (lf 1071965575314260038) (lf 1458324)) (node (lf 8191327264458147414166) (lf 1080973869248479290) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8121147479) (lf 9150666050922397696102) (lf 8121147479) (lf 8121147479))) (node (node (lf 12013756563) (lf 1008918476045942860) (lf 792716001010778134) (lf 12013756563)) (node (lf 5570601027) (lf 737320) (lf 5570601027) (lf 5570601027)) (node (lf 192420978090070) (lf 8412670166292385923136) (lf 192420978090070) (lf 192420978090070)) (node (lf 3195149) (lf 1130512368456482842) (lf 3195149) (lf 3195149))) (node (node (lf 18143888187405) (lf 1138794) (lf 101166210138144) (lf 18143888187405)) (node (lf 40136939708425) (lf 7822338316140471222316) (lf 40136939708425) (lf 40136939708425)) (node (lf 131407277777063) (lf 125357748158536) (lf 131407277777063) (lf 131407277777063)) (node (lf 3260753) (lf 1130511271360757822) (lf 3260753) (lf 3260753))) (node (node (lf 57727649128457) (lf 8412580074508629049372) (lf 8191147093527231856678) (lf 57727649128457)) (node (lf 14966972615) (lf 8855337975369133785142) (lf 14966972615) (lf 14966972615)) (node (lf 7315693645) (lf 123159530176596) (lf 7315693645) (lf 7315693645)) (node (lf 3383707) (lf 891787497707962376) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1155211) (lf 116557561364538) (lf 1044912086343516172) (lf 1155211)) (node (lf 9076626847213796245654) (lf 112155286781992) (lf 8781650082664010203198) (lf 9076626847213796245654)) (node (lf 12691792317210438565960) (lf 1035944469373550650) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 136905775456473) (lf 1130500272620437512) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 1745045) (lf 1080980467862077524) (lf 7305766419586253045782) (lf 1745045)) (node (lf 55531042086981) (lf 131948912394280) (lf 55531042086981) (lf 55531042086981)) (node (lf 12986944728738600517664) (lf 12885639232) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3277083) (lf 16845832228) (lf 3277083) (lf 3277083))) (node (node (lf 120956816359564) (lf 1080949679992406044) (lf 1044942872669356064) (lf 120956816359564)) (node (lf 128106595147973) (lf 8412679162496524402732) (lf 128106595147973) (lf 128106595147973)) (node (lf 66528037642343) (lf 8855392030659290234956) (lf 66528037642343) (lf 66528037642343)) (node (lf 3490139) (lf 5682227753418909384712) (lf 3490139) (lf 3490139))) (node (node (lf 90673421238059478307651620) (lf 7822338307344378200092) (lf 7969885243834116915238) (lf 90673421238059478307651620)) (node (lf 6107619411) (lf 954863183674900534) (lf 6107619411) (lf 6107619411)) (node (lf 131957436235982) (lf 14362034262) (lf 131957436235982) (lf 131957436235982)) (node (lf 85771235967004) (lf 6494019600652427411464) (lf 85771235967004) (lf 85771235967004))))) (node (node (node (node (lf 1138821) (lf 123154362794024) (lf 999900281473581064) (lf 1138821)) (node (lf 1450033) (lf 8412679153700431380508) (lf 7969885246033140170794) (lf 1450033)) (node (lf 119311307415701) (lf 1026920777712959542) (lf 119311307415701) (lf 119311307415701)) (node (lf 1153054011731837104) (lf 131948912394330) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 7527046280383705464964) (lf 1008911878976176192) (lf 6272586620770541846548) (lf 7527046280383705464964)) (node (lf 4362575901) (lf 1080973869248479272) (lf 4362575901) (lf 4362575901)) (node (lf 16711885001) (lf 15435874362) (lf 16711885001) (lf 16711885001)) (node (lf 2056413) (lf 1130507969470382092) (lf 2056413) (lf 2056413))) (node (node (lf 12416360585) (lf 1106010) (lf 828755800259641370) (lf 12416360585)) (node (lf 7822338331541218279556) (lf 954857684640153644) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 59930162520133) (lf 8265060189303468556360) (lf 59930162520133) (lf 59930162520133)) (node (lf 3522871) (lf 1130534359494672422) (lf 3522871) (lf 3522871))) (node (node (lf 15235080355) (lf 7379517370382741323804) (lf 972874282441244708) (lf 15235080355)) (node (lf 927853687049044106) (lf 9150666019036560490540) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 136905372803303) (lf 1026932872340865100) (lf 136905372803303) (lf 136905372803303)) (node (lf 3441003) (lf 6272568599774962565128) (lf 3441003) (lf 3441003)))) (node (node (node (lf 1409359877) (lf 954857688062918700) (lf 7453376393276635529224) (lf 1409359877)) (node (lf 131954281685136) (lf 125354795368476) (lf 972881985465417790) (lf 131954281685136)) (node (lf 103367511405016791359471638) (lf 1035933474257109050) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 2056419) (lf 136354475212896) (lf 2056419) (lf 2056419))) (node (node (lf 96766755176584) (lf 1026930675263766600) (lf 972878684514615316) (lf 96766755176584)) (node (lf 1441187619047702560) (lf 1080980466318344232) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 6241820749) (lf 7896125303430559924288) (lf 6241820749) (lf 6241820749)) (node (lf 3326211) (lf 1130507970141470742) (lf 3326211) (lf 3326211))) (node (node (lf 87421711769747) (lf 1117018061242564708) (lf 7305793443383040573466) (lf 87421711769747)) (node (lf 127008023060679) (lf 8486367059599694495788) (lf 127008023060679) (lf 127008023060679)) (node (lf 57731273482311) (lf 9150548940839411433544) (lf 57731273482311) (lf 57731273482311)) (node (lf 3227975) (lf 1130522265537675312) (lf 3227975) (lf 3227975))) (node (node (lf 126455045701766) (lf 1008892084880883740) (lf 1044943972181000228) (lf 126455045701766)) (node (lf 112713566560397) (lf 7896071254737473241142) (lf 112713566560397) (lf 112713566560397)) (node (lf 109412288176133265261609034) (lf 8855401042256591503444) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3473785) (lf 747672307484590088) (lf 3473785) (lf 3473785)))) (node (node (node (lf 1122439) (lf 963870385144250422) (lf 6272586616372495335436) (lf 1122439)) (node (lf 34638307581975) (lf 100059450884136) (lf 1071975470918910040) (lf 34638307581975)) (node (lf 9076798001593970114710) (lf 963882476215304250) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 7986667575) (lf 16107044970) (lf 7986667575) (lf 7986667575))) (node (node (lf 46731190509573) (lf 112159515033676) (lf 891795194289356822) (lf 46731190509573)) (node (lf 14161584323) (lf 1080987063388209192) (lf 14161584323) (lf 14161584323)) (node (lf 123160269340878) (lf 9150539929242110165056) (lf 123160269340878) (lf 123160269340878)) (node (lf 3195157) (lf 1130534358689366042) (lf 3195157) (lf 3195157))) (node (node (lf 33537050976269) (lf 16644104312) (lf 101166478606368) (lf 33537050976269)) (node (lf 48933166964745) (lf 8486421102795223040044) (lf 48933166964745) (lf 48933166964745)) (node (lf 131407143297191) (lf 1080973869248757832) (lf 131407143297191) (lf 131407143297191)) (node (lf 3391829) (lf 1130525565012131902) (lf 3391829) (lf 3391829))) (node (node (lf 7181131819) (lf 9150449837458353291292) (lf 891813892429758502) (lf 7181131819)) (node (lf 6510190665) (lf 7896125297933001785398) (lf 6510190665) (lf 6510190665)) (node (lf 16175177933) (lf 125358553464916) (lf 16175177933) (lf 16175177933)) (node (lf 85771235573788) (lf 1071931485487136776) (lf 85771235573788) (lf 85771235573788)))) (node (node (node (lf 1155085) (lf 125353386082362) (lf 7453250294686092181516) (lf 1155085)) (node (lf 16711622839) (lf 136347495383080) (lf 8560181070686570725444) (lf 16711622839)) (node (lf 14564384981) (lf 117653784674362) (lf 14564384981) (lf 14564384981)) (node (lf 1153058410315186360) (lf 891787500862357512) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 1237015) (lf 14228217940) (lf 7305793441184017317910) (lf 1237015)) (node (lf 112713432342723) (lf 16107044904) (lf 112713432342723) (lf 112713432342723)) (node (lf 1153045214564942040) (lf 9150593972437638709312) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3522845) (lf 138003608223780) (lf 3522845) (lf 3522845))) (node (node (lf 12819095703) (lf 774704901707366428) (lf 999917870841004064) (lf 12819095703)) (node (lf 128106595147913) (lf 94565114265644) (lf 128106595147913) (lf 128106595147913)) (node (lf 66527500754985) (lf 8265105227498765598796) (lf 66527500754985) (lf 66527500754985)) (node (lf 3408225) (lf 7010393326728413020168) (lf 3408225) (lf 3408225))) (node (node (lf 130304007577741) (lf 8412634117704157593628) (lf 8560262118987189125158) (lf 130304007577741)) (node (lf 14295916739) (lf 963870381855916086) (lf 14295916739) (lf 14295916739)) (node (lf 1974385) (lf 8855446079352376918102) (lf 1974385) (lf 1974385)) (node (lf 10470088732) (lf 8191120055436793167880) (lf 10470088732) (lf 10470088732))))) (node (node (node (node (lf 1138823) (lf 126453166161960) (lf 7305766411889671651336) (lf 1138823)) (node (lf 62125695672361) (lf 1008892084881145884) (lf 972878686393663536) (lf 62125695672361)) (node (lf 972894631594852500) (lf 126456051843126) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 1007735) (lf 8486529217773582450784) (lf 1007735) (lf 1007735))) (node (node (lf 1187975) (lf 1080969473014235200) (lf 7969687075554907602964) (lf 1187975)) (node (lf 4362592315) (lf 112156226453544) (lf 4362592315) (lf 4362592315)) (node (lf 104576584825608357357961290) (lf 16643981370) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 140754267504860) (lf 137998641659924) (lf 140754267504860) (lf 140754267504860))) (node (node (lf 101165137297544) (lf 1035951068926492768) (lf 7305703371390492999706) (lf 101165137297544)) (node (lf 8412670172896167501956) (lf 1035922479140782124) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 107598678076773038304280612) (lf 9150503904843137646664) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3506491) (lf 1130511270018580522) (lf 3506491) (lf 3506491))) (node (node (lf 55528357437477) (lf 819740900128636956) (lf 107764488110116) (lf 55528357437477)) (node (lf 1679437) (lf 900819985864540214) (lf 1679437) (lf 1679437)) (node (lf 132506789388489) (lf 1035940071595622476) (lf 132506789388489) (lf 132506789388489)) (node (lf 3408241) (lf 7231799291609604079624) (lf 3408241) (lf 3408241)))) (node (node (node (lf 2483134469) (lf 94567328989228) (lf 8781541966586139164680) (lf 2483134469)) (node (lf 1499315) (lf 131951865233436) (lf 891820490707484740) (lf 1499315)) (node (lf 135804653084887) (lf 12885426234) (lf 135804653084887) (lf 135804653084887)) (node (lf 1859763) (lf 1080989262411546724) (lf 1859763) (lf 1859763))) (node (node (lf 1812127763) (lf 1080973870792310856) (lf 7969885233938512265236) (lf 1812127763)) (node (lf 141300197695665) (lf 1035945568885194792) (lf 141300197695665) (lf 141300197695665)) (node (lf 15101305037) (lf 8486421113790339317824) (lf 15101305037) (lf 15101305037)) (node (lf 3547567) (lf 137999044313114) (lf 3547567) (lf 3547567))) (node (node (lf 85772310036618) (lf 1080990363735162982) (lf 7969903251635556663322) (lf 85772310036618)) (node (lf 7896134315035445444742) (lf 105564659515436) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 61029808136231) (lf 1117002666804461640) (lf 61029808136231) (lf 61029808136231)) (node (lf 3162443) (lf 104465953628222) (lf 3162443) (lf 3162443))) (node (node (lf 22542605918217) (lf 1116978477548388380) (lf 7010528451209908797478) (lf 22542605918217)) (node (lf 990904631520952460) (lf 105565330604086) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1941613) (lf 1080980466318393428) (lf 1941613) (lf 1941613)) (node (lf 3219847) (lf 909801896485847048) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1122313) (lf 1035927979182309430) (lf 7453178237092054122508) (lf 1122313)) (node (lf 105015777091763) (lf 1026920777309929512) (lf 7969885257028256448574) (lf 105015777091763)) (node (lf 66526426882133) (lf 1035940071326974010) (lf 66526426882133) (lf 66526426882133)) (node (lf 16577781975) (lf 138001460928574) (lf 16577781975) (lf 16577781975))) (node (node (lf 14295408787) (lf 963886877550231636) (lf 828755799991205910) (lf 14295408787)) (node (lf 15235342531) (lf 125351439925288) (lf 15235342531) (lf 15235342531)) (node (lf 1008928926440472734) (lf 8412679173491640680512) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3211543) (lf 138000520839200) (lf 3211543) (lf 3211543))) (node (node (lf 86322065875085) (lf 85765799608348) (lf 104465953177632) (lf 86322065875085)) (node (lf 4899512329) (lf 112161729380396) (lf 4899512329) (lf 4899512329)) (node (lf 9076843046387410583718) (lf 131954818023496) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3359063) (lf 1130514570432561222) (lf 3359063) (lf 3359063))) (node (node (lf 11476942986) (lf 7896107269240841109532) (lf 1044936279760633894) (lf 11476942986)) (node (lf 184724396539976) (lf 8486421108292781178934) (lf 184724396539976) (lf 184724396539976)) (node (lf 15906480301) (lf 1080980466318524500) (lf 15906480301) (lf 15906480301)) (node (lf 954848892238331932) (lf 7010510420318724866056) (lf 954848892238331932) (lf 954848892238331932)))) (node (node (node (lf 1207006484530044932) (lf 131950455947322) (lf 882806691430170636) (lf 1207006484530044932)) (node (lf 1581241) (lf 963875879145439272) (lf 8781695121958818873412) (lf 1581241)) (node (lf 136903762043081) (lf 1080981565829988410) (lf 136903762043081) (lf 136903762043081)) (node (lf 2056315) (lf 1130522262853320712) (lf 2056315) (lf 2056315))) (node (node (lf 1252047979033059346) (lf 1035945571099918422) (lf 765696601867157530) (lf 1252047979033059346)) (node (lf 125907840311491) (lf 7379517379178834346028) (lf 125907840311491) (lf 125907840311491)) (node (lf 6913040483) (lf 125357211287616) (lf 6913040483) (lf 6913040483)) (node (lf 3277089) (lf 1130500274633703462) (lf 3277089) (lf 3277089))) (node (node (lf 53330676293661) (lf 7822194192156302082076) (lf 855775192826560548) (lf 53330676293661)) (node (lf 1044953874296258756) (lf 8855446056262632734764) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 62129454227497) (lf 1008918473160212556) (lf 62129454227497) (lf 62129454227497)) (node (lf 3375461) (lf 8190984947447971807240) (lf 3375461) (lf 3375461))) (node (node (lf 129753983303820) (lf 112160655638556) (lf 828759099868315690) (lf 129753983303820)) (node (lf 1744981) (lf 8855401025763917086774) (lf 1744981) (lf 1744981)) (node (lf 7584194609) (lf 125358687682646) (lf 7584194609) (lf 7584194609)) (node (lf 100064886702120) (lf 7010555456314998652936) (lf 100064886702120) (lf 100064886702120)))))) (node (node (node (node (node (lf 286725) (lf 109960223064104) (lf 8560081958509419560968) (lf 286725)) (node (lf 909361) (lf 8486457122796149047324) (lf 999900283755282474) (lf 909361)) (node (lf 102762974726248130400632900) (lf 12214550582) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 141303419363561) (lf 131955757547606) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 112711552868493) (lf 900825487919087680) (lf 8560145011103226118156) (lf 112711552868493)) (node (lf 94905178124558541550665770) (lf 1116998268757737512) (lf 8560289158177139441734) (lf 94905178124558541550665770)) (node (lf 15101272277) (lf 737338) (lf 15101272277) (lf 15101272277)) (node (lf 1007709) (lf 1130485979237498892) (lf 1007709) (lf 1007709))) (node (node (lf 7896026205551422750854) (lf 14362435670) (lf 972862187813208090) (lf 7896026205551422750854)) (node (lf 117111478853765) (lf 8412535047308448284716) (lf 117111478853765) (lf 117111478853765)) (node (lf 15369789635) (lf 12885770304) (lf 15369789635) (lf 15369789635)) (node (lf 3391789) (lf 1130511269750145062) (lf 3391789) (lf 3391789))) (node (node (lf 1335331) (lf 8486276978811053899804) (lf 1071947978161569828) (lf 1335331)) (node (lf 1044953874296242312) (lf 9150611975841031946284) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 66528037642281) (lf 13690945612) (lf 66528037642281) (lf 66528037642281)) (node (lf 3539301) (lf 7231790284410349322248) (lf 3539301) (lf 3539301)))) (node (node (node (lf 1335435) (lf 136348770959400) (lf 8781505937789120135176) (lf 1335435)) (node (lf 132504104607917) (lf 8412724189696705167388) (lf 7453376415266868084784) (lf 132504104607917)) (node (lf 52232775720983) (lf 900825483422728250) (lf 52232775720983) (lf 52232775720983)) (node (lf 1007699) (lf 8855473106447699329120) (lf 1007699) (lf 1007699))) (node (node (lf 1302663) (lf 918844284206678088) (lf 891794094777729044) (lf 1302663)) (node (lf 12886466718) (lf 1117004865827602472) (lf 12886466718) (lf 12886466718)) (node (lf 6510321755) (lf 8265042170506912530496) (lf 6510321755) (lf 6510321755)) (node (lf 17248952513) (lf 1130488178931875862) (lf 17248952513) (lf 17248952513))) (node (node (lf 118759605043336) (lf 15033491552) (lf 999900282681540634) (lf 118759605043336)) (node (lf 1468229558448218178) (lf 7379562415175108132908) (lf 1468229558448218178) (lf 1468229558448218178)) (node (lf 130307766132933) (lf 8412670170690432434248) (lf 130307766132933) (lf 130307766132933)) (node (lf 3440961) (lf 1130531061228175402) (lf 3440961) (lf 3440961))) (node (node (lf 3691323431) (lf 100066027552796) (lf 130854232637476) (lf 3691323431)) (node (lf 59928551710733) (lf 1026920777309962294) (lf 59928551710733) (lf 59928551710733)) (node (lf 1117020816129425608) (lf 9150666036628746534988) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3473779) (lf 693629111553441800) (lf 3473779) (lf 3473779)))) (node (node (node (lf 9463472261) (lf 11543863340) (lf 8560289124092278980616) (lf 9463472261)) (node (lf 12416606357) (lf 918828887084204072) (lf 972886383511928902) (lf 12416606357)) (node (lf 135804653068487) (lf 1026930672914726970) (lf 135804653068487) (lf 135804653068487)) (node (lf 958549) (lf 136354743648356) (lf 958549) (lf 958549))) (node (node (lf 10403111059) (lf 954875280248963148) (lf 6125012669280108625942) (lf 10403111059)) (node (lf 1597507) (lf 123151745499176) (lf 1597507) (lf 1597507)) (node (lf 1008927826794610844) (lf 7896161332227578953792) (lf 1008927826794610844) (lf 1008927826794610844)) (node (lf 3293449) (lf 1130500273828397082) (lf 3293449) (lf 3293449))) (node (node (lf 51129505521691) (lf 136348502524010) (lf 12348325920) (lf 51129505521691)) (node (lf 1646665) (lf 8855337969871575646252) (lf 1646665) (lf 1646665)) (node (lf 128108608643239) (lf 1026930673317609544) (lf 128108608643239) (lf 128108608643239)) (node (lf 3178833) (lf 138003206307928) (lf 3178833) (lf 3178833))) (node (node (lf 26940786647049) (lf 7896071240443822080028) (lf 7010555472807673069606) (lf 26940786647049)) (node (lf 13893198023) (lf 8265042165009354391606) (lf 13893198023) (lf 13893198023)) (node (lf 7584194661) (lf 1008922871877861460) (lf 7584194661) (lf 7584194661)) (node (lf 3473789) (lf 747672307484622856) (lf 3473789) (lf 3473789)))) (node (node (node (lf 9731907717) (lf 12214951990) (lf 855760899175350284) (lf 9731907717)) (node (lf 105015642742935) (lf 12214255656) (lf 8560199081786545356862) (lf 105015642742935)) (node (lf 66526963769429) (lf 116554273030202) (lf 66526963769429) (lf 66526963769429)) (node (lf 1693419988264583272) (lf 137997836386312) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 14295474325) (lf 1026937272333533268) (lf 891813891356016662) (lf 14295474325)) (node (lf 46734412161093) (lf 1080990361923141672) (lf 46734412161093) (lf 46734412161093)) (node (lf 6510338081) (lf 1026926274868363328) (lf 6510338081) (lf 6510338081)) (node (lf 3162395) (lf 137999849668644) (lf 3162395) (lf 3162395))) (node (node (lf 120956816408724) (lf 1008892084880736284) (lf 999903577189629984) (lf 120956816408724)) (node (lf 7047028745) (lf 8855392013067104190508) (lf 7047028745) (lf 7047028745)) (node (lf 66527500755045) (lf 8412670172889455689804) (lf 66527500755045) (lf 66527500755045)) (node (lf 3359067) (lf 1130525566756962392) (lf 3359067) (lf 3359067))) (node (node (lf 24741897609229) (lf 8855337961075482624028) (lf 8781505954281794551846) (lf 24741897609229)) (node (lf 1728595) (lf 8265096208204882935862) (lf 1728595) (lf 1728595)) (node (lf 7584211047) (lf 1008923970718351446) (lf 7584211047) (lf 7584211047)) (node (lf 1008892087766876188) (lf 8191102041038283653128) (lf 1008892087766876188) (lf 1008892087766876188))))) (node (node (node (node (lf 548899) (lf 116557292929064) (lf 891813890416492552) (lf 548899)) (node (lf 516135) (lf 116558702215196) (lf 8560145027595900534826) (lf 516135)) (node (lf 102762974726248130400518164) (lf 8855446061760190873654) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 141303419314353) (lf 125351439925338) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 112711552966797) (lf 963875882433953856) (lf 7305586274501646270484) (lf 112711552966797)) (node (lf 4094124077) (lf 1008916274136809512) (lf 8781695136252470034526) (lf 4094124077)) (node (lf 136904298930377) (lf 15033172026) (lf 136904298930377) (lf 136904298930377)) (node (lf 14020074998952721350716) (lf 1130496974353940492) (lf 14020074998952721350716) (lf 14020074998952721350716))) (node (node (lf 12416376969) (lf 9329000538) (lf 828753601236353050) (lf 12416376969)) (node (lf 125907840311429) (lf 100067101294636) (lf 125907840311429) (lf 125907840311429)) (node (lf 1876069) (lf 7822338331533634011208) (lf 1876069) (lf 1876069)) (node (lf 3359031) (lf 1130525563401519142) (lf 3359031) (lf 3359031))) (node (node (lf 6644097059) (lf 94568469331996) (lf 1071950177184858148) (lf 6644097059)) (node (lf 1486237360156401730) (lf 126455380754476) (lf 1486237360156401730) (lf 1486237360156401730)) (node (lf 132506789404901) (lf 8855446073854818779212) (lf 132506789404901) (lf 132506789404901)) (node (lf 3309929) (lf 8781316786604770230280) (lf 3309929) (lf 3309929)))) (node (node (node (lf 1597603) (lf 864785695783780396) (lf 8191237149027105013768) (lf 1597603)) (node (lf 131954281685164) (lf 123155772080156) (lf 882809992917844030) (lf 131954281685164)) (node (lf 65426780905495) (lf 105559156588602) (lf 65426780905495) (lf 65426780905495)) (node (lf 2023651) (lf 15033253984) (lf 2023651) (lf 2023651))) (node (node (lf 9731940489) (lf 109960491647048) (lf 7969759133148945661972) (lf 9731940489)) (node (lf 35738356260897) (lf 1026937269984591912) (lf 35738356260897) (lf 35738356260897)) (node (lf 6510321749) (lf 9150485886046581620800) (lf 6510321749) (lf 6510321749)) (node (lf 3195139) (lf 1130496975025029142) (lf 3195139) (lf 3195139))) (node (node (lf 50031738707987) (lf 1080989263955099748) (lf 8191210137324945391642) (lf 50031738707987)) (node (lf 118210990497987) (lf 864785692495446060) (lf 118210990497987) (lf 118210990497987)) (node (lf 129757741859012) (lf 8265105225299742343240) (lf 129757741859012) (lf 129757741859012)) (node (lf 3227973) (lf 1130507971886301232) (lf 3227973) (lf 3227973))) (node (node (lf 10847144912192706764834) (lf 954848888547131420) (lf 891820483057057828) (lf 10847144912192706764834)) (node (lf 59928551661581) (lf 7379562420672666271798) (lf 59928551661581) (lf 59928551661581)) (node (lf 61030211084331) (lf 8412679184486756958292) (lf 61030211084331) (lf 61030211084331)) (node (lf 3408249) (lf 7010456377123196321800) (lf 3408249) (lf 3408249)))) (node (node (node (lf 13221601413) (lf 918834388870463542) (lf 7010429357724455305228) (lf 13221601413)) (node (lf 1507476) (lf 1080958476085461032) (lf 999910180299456586) (lf 1507476)) (node (lf 9076798002144061571222) (lf 1117002666804314170) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8121147447) (lf 131956831289446) (lf 8121147447) (lf 8121147447))) (node (node (lf 14161240211) (lf 1026932874287022156) (lf 101165136347158) (lf 14161240211)) (node (lf 5033746499) (lf 1026943867054456872) (lf 5033746499) (lf 5033746499)) (node (lf 192420910940246) (lf 8486457142587358347328) (lf 192420910940246) (lf 192420910940246)) (node (lf 3244301) (lf 1130514567479771162) (lf 3244301) (lf 3244301))) (node (node (lf 51129505521685) (lf 1117024658312331376) (lf 891803990382395424) (lf 51129505521685)) (node (lf 5973286983) (lf 7896125292435443646508) (lf 5973286983) (lf 5973286983)) (node (lf 135805324288199) (lf 1035937872572366920) (lf 135805324288199) (lf 135805324288199)) (node (lf 3342673) (lf 1130512370872401982) (lf 3342673) (lf 3342673))) (node (node (lf 1400875) (lf 8486367050803601473564) (lf 8560081975002093977638) (lf 1400875)) (node (lf 16040714439) (lf 9150485880549023481910) (lf 16040714439) (lf 16040714439)) (node (lf 7315693613) (lf 1026937270387376212) (lf 7315693613) (lf 7315693613)) (node (lf 774704907143184412) (lf 972852292208590856) (lf 774704907143184412) (lf 774704907143184412)))) (node (node (node (lf 1269899) (lf 117656804573242) (lf 828753600296828940) (lf 1269899)) (node (lf 9076653868811560468630) (lf 116553870164008) (lf 8781695118660283990078) (lf 9076653868811560468630)) (node (lf 12691900407449987498056) (lf 116555346772026) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 141303956185305) (lf 138001058430984) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 10537312389) (lf 1080980468130512980) (lf 7969849206241004863510) (lf 10537312389)) (node (lf 97926090784102505085681668) (lf 136347495776296) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 123710025212121) (lf 8412724209487914467392) (lf 123710025212121) (lf 123710025212121)) (node (lf 3326235) (lf 138001460477988) (lf 3326235) (lf 3326235))) (node (node (lf 10671579287) (lf 1116978477548240924) (lf 972886377069330464) (lf 10671579287)) (node (lf 110514274869385) (lf 963864885371519020) (lf 110514274869385) (lf 110514274869385)) (node (lf 62129454243913) (lf 9150539935839179931724) (lf 62129454243913) (lf 62129454243913)) (node (lf 3277151) (lf 630578716770140168) (lf 3277151) (lf 3277151))) (node (node (lf 90673421238059478307651596) (lf 7896125283639350624284) (lf 8191246172719034187814) (lf 90673421238059478307651596)) (node (lf 5839151123) (lf 8855392018564662329398) (lf 5839151123) (lf 5839151123)) (node (lf 16108085454) (lf 8412724221582542372950) (lf 16108085454) (lf 16108085454)) (node (lf 1080949681804935196) (lf 828755799051681800) (lf 1080949681804935196) (lf 1080949681804935196))))) (node (node (node (node (lf 1204357) (lf 125353386082344) (lf 1044936277747367944) (lf 1204357)) (node (lf 4362477609) (lf 8486466129995403804700) (lf 8781541985277836836906) (lf 4362477609)) (node (lf 121510330671253) (lf 8855464076158700388406) (lf 121510330671253) (lf 121510330671253)) (node (lf 1153054011731804336) (lf 868442) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 7527046286980976582794) (lf 1026926277485690944) (lf 828747003763834900) (lf 7527046286980976582794)) (node (lf 4094009373) (lf 1117002666804314152) (lf 4094009373) (lf 4094009373)) (node (lf 9150593986187843240136) (lf 131948912394298) (lf 9150593986187843240136) (lf 9150593986187843240136)) (node (lf 2105581) (lf 1130514566540247052) (lf 2105581) (lf 2105581))) (node (node (lf 14563844233) (lf 1138778) (lf 7010528444612839030810) (lf 14563844233)) (node (lf 8412634141899923931268) (lf 963864884029112364) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 59930430971973) (lf 8412634141893413404744) (lf 59930430971973) (lf 59930430971973)) (node (lf 3359035) (lf 1130500274902138922) (lf 3359035) (lf 3359035))) (node (node (lf 12013887651) (lf 7527091322972686172188) (lf 1044931877552914468) (lf 12013887651)) (node (lf 113263389532298) (lf 131952938975276) (lf 113263389532298) (lf 113263389532298)) (node (lf 132506789404873) (lf 8855464088253328293964) (lf 132506789404873) (lf 132506789404873)) (node (lf 3457387) (lf 6493929528659879837704) (lf 3457387) (lf 3457387)))) (node (node (node (lf 2483101701) (lf 963864887317676076) (lf 7969885227341442498568) (lf 2483101701)) (node (lf 1466419) (lf 8855473069064303984668) (lf 999903583229689918) (lf 1466419)) (node (lf 122610110882003) (lf 105560230330426) (lf 122610110882003) (lf 122610110882003)) (node (lf 2056403) (lf 8855473108646722584676) (lf 2056403) (lf 2056403))) (node (node (lf 1204243) (lf 1035937874518523976) (lf 7305766418486741418004) (lf 1204243)) (node (lf 1441187618913386528) (lf 1117009263874179112) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 6241820701) (lf 918839883140268096) (lf 6241820701) (lf 6241820701)) (node (lf 3449251) (lf 1130514567211335702) (lf 3449251) (lf 3449251))) (node (node (lf 711654513434574986) (lf 15301959780) (lf 8560172040397571784730) (lf 711654513434574986)) (node (lf 118211393151171) (lf 864785693569187884) (lf 118211393151171) (lf 118211393151171)) (node (lf 61029942616135) (lf 117661166649416) (lf 61029942616135) (lf 61029942616135)) (node (lf 3260743) (lf 999895882554654768) (lf 3260743) (lf 3260743))) (node (node (lf 1035927981061849222) (lf 1026906483658801180) (lf 1071965570347876388) (lf 1035927981061849222)) (node (lf 121509793800333) (lf 8265006136212335362102) (lf 121509793800333) (lf 121509793800333)) (node (lf 109412288176133265261609002) (lf 9150548947436481200212) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3506553) (lf 792708304429383688) (lf 3506553) (lf 3506553)))) (node (node (node (lf 1237127) (lf 100064886997046) (lf 828747003226963980) (lf 1237127)) (node (lf 65424633159703) (lf 954863182198259752) (lf 1044957171689521246) (lf 65424633159703)) (node (lf 1777753) (lf 112156226453562) (lf 1777753) (lf 1777753)) (node (lf 16712130791) (lf 16643981418) (lf 16712130791) (lf 16712130791))) (node (node (lf 1243008891726479364) (lf 1080976069815566412) (lf 828753600967917590) (lf 1243008891726479364)) (node (lf 15235326147) (lf 1117015860944044072) (lf 15235326147) (lf 15235326147)) (node (lf 1008928926440472734) (lf 116561118134336) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3227925) (lf 16844619808) (lf 3227925) (lf 3227925))) (node (node (lf 85837127663781805736280084) (lf 16644137080) (lf 101166881308704) (lf 85837127663781805736280084)) (node (lf 57729259986953) (lf 918828889097732140) (lf 57729259986953) (lf 57729259986953)) (node (lf 9076870068535266394310) (lf 1117002666804592712) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3424597) (lf 1130531062570352702) (lf 3424597) (lf 3424597))) (node (node (lf 58827831861283) (lf 105563585773596) (lf 909828290939273254) (lf 58827831861283)) (node (lf 7583932489) (lf 918834385582129206) (lf 7583932489) (lf 7583932489)) (node (lf 16175177901) (lf 1035944469642133588) (lf 16175177901) (lf 16175177901)) (node (lf 864776899690758172) (lf 6272640657369000624136) (lf 864776899690758172) (lf 864776899690758172)))) (node (node (node (lf 42334217805837) (lf 125353654517818) (lf 8560054939110678544396) (lf 42334217805837)) (node (lf 12953526455) (lf 475176) (lf 8781541999571487998020) (lf 12953526455)) (node (lf 123709622509769) (lf 1008923970718318650) (lf 123709622509769) (lf 123709622509769)) (node (lf 1153058410315055288) (lf 891787501265010696) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 152835740327954) (lf 1008923973335646294) (lf 7969885235038023893014) (lf 152835740327954)) (node (lf 117111478853827) (lf 16643981352) (lf 117111478853827) (lf 117111478853827)) (node (lf 140752589668572) (lf 123158187999296) (lf 140752589668572) (lf 140752589668572)) (node (lf 3178785) (lf 138004279394340) (lf 3178785) (lf 3178785))) (node (node (lf 14966579351) (lf 7084324429206577840156) (lf 765703198936973348) (lf 14966579351)) (node (lf 128107668906181) (lf 11543461932) (lf 128107668906181) (lf 128107668906181)) (node (lf 57731273269289) (lf 8412679180088710447180) (lf 57731273269289) (lf 57731273269289)) (node (lf 3440993) (lf 7231754255613330292744) (lf 3440993) (lf 3440993))) (node (node (lf 96768634470540) (lf 918820093004709916) (lf 8560289140584953397286) (lf 96768634470540)) (node (lf 14295916691) (lf 8265105215404137693238) (lf 14295916691) (lf 14295916691)) (node (lf 7584211049) (lf 9150593984532266614870) (lf 7584211049) (lf 7584211049)) (node (lf 10470121500) (lf 8560054936911655288840) (lf 10470121500) (lf 10470121500))))) (node (node (node (node (lf 1204359) (lf 9329000488) (lf 7453340364479616499720) (lf 1204359)) (node (lf 62126769446957) (lf 1026906483659063324) (lf 999900284157935664) (lf 62126769446957)) (node (lf 990909030104334484) (lf 1080963973644107830) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 974947) (lf 1026943867457142880) (lf 974947) (lf 974947))) (node (node (lf 1302673) (lf 1116998269764829248) (lf 8781343814799604269076) (lf 1302673)) (node (lf 4362592311) (lf 1008918473160097832) (lf 4362592311) (lf 4362592311)) (node (lf 104576584825608357357961242) (lf 7527172407557188288576) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 17249018097) (lf 1130494775867523092) (lf 17249018097) (lf 17249018097))) (node (node (lf 118757323341960) (lf 123154631311456) (lf 855785094605422618) (lf 118757323341960)) (node (lf 1630279) (lf 94565114003500) (lf 1630279) (lf 1630279)) (node (lf 107598678058756990325784612) (lf 112163608428616) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3522875) (lf 1130512369530224682) (lf 3522875) (lf 3522875))) (node (node (lf 88255274378863047984037892) (lf 8264961085922410414108) (lf 108863999754276) (lf 88255274378863047984037892)) (node (lf 5167996997) (lf 918834384642457654) (lf 5167996997) (lf 5167996997)) (node (lf 136904835899593) (lf 8855473095452583051340) (lf 136904835899593) (lf 136904835899593)) (node (lf 3457393) (lf 7305586267904576503816) (lf 3457393) (lf 3457393)))) (node (node (node (lf 4630618117) (lf 1080958477629521964) (lf 7969903241739952013320) (lf 4630618117)) (node (lf 1466531) (lf 136349911810076) (lf 909834889216999492) (lf 1466531)) (node (lf 122610110881943) (lf 918844280247222330) (lf 122610110881943) (lf 122610110881943)) (node (lf 1728691) (lf 1117018059967381604) (lf 1728691) (lf 1728691))) (node (node (lf 5570224147) (lf 1080973871060746312) (lf 8191246162823429537812) (lf 5570224147)) (node (lf 106115624272048) (lf 117654858416168) (lf 106115624272048) (lf 106115624272048)) (node (lf 15101304989) (lf 918839884214009920) (lf 15101304989) (lf 15101304989)) (node (lf 3178761) (lf 137999044345882) (lf 3178761) (lf 3178761))) (node (node (lf 86871821664394) (lf 1117019160485757030) (lf 8191327230915257237530) (lf 86871821664394)) (node (lf 8486430125394151096454) (lf 7527172396562072010796) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 108203214782563847118798886) (lf 13422510152) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3195211) (lf 104465953677374) (lf 3195211) (lf 3195211))) (node (node (lf 57727112241189) (lf 10469457948) (lf 7305676356389798494246) (lf 57727112241189)) (node (lf 1062962225558880396) (lf 7527172402059630149686) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 7584194667) (lf 1117009263874228308) (lf 7584194667) (lf 7584194667)) (node (lf 3375485) (lf 972852292208558088) (lf 3375485) (lf 3375485)))) (node (node (node (lf 145138219294724) (lf 100064887128118) (lf 7969687071156861091852) (lf 145138219294724)) (node (lf 105015777091751) (lf 1035927976698888232) (lf 8191246185913173721150) (lf 105015777091751)) (node (lf 53332287348809) (lf 112157300195386) (lf 53332287348809) (lf 53332287348809)) (node (lf 16577781943) (lf 1130480481410842632) (lf 16577781943) (lf 16577781943))) (node (node (lf 10537312403) (lf 963886877818667092) (lf 828759098526138390) (lf 10537312403)) (node (lf 14161633475) (lf 1080989262411497512) (lf 14161633475) (lf 14161633475)) (node (lf 122609909481630) (lf 8486466149786613104704) (lf 122609909481630) (lf 122609909481630)) (node (lf 3227927) (lf 16845832224) (lf 3227927) (lf 3227927))) (node (node (lf 121506572230805) (lf 864776894657396764) (lf 107764488110112) (lf 121506572230805)) (node (lf 48933166948361) (lf 7896161321232462676012) (lf 48933166948361) (lf 48933166948361)) (node (lf 9076870068535266164902) (lf 136352864600136) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3408215) (lf 1130525565549002822) (lf 3408215) (lf 3408215))) (node (node (lf 1417261) (lf 900805693421453340) (lf 1071957877524906022) (lf 1417261)) (node (lf 184725470281800) (lf 8855355989767643299894) (lf 184725470281800) (lf 184725470281800)) (node (lf 1080994217999302828) (lf 14227947604) (lf 1080994217999302828) (lf 1080994217999302828)) (node (lf 963856091224653852) (lf 7231871349203642138632) (lf 963856091224653852) (lf 963856091224653852)))) (node (node (node (lf 1207006484530167821) (lf 131950724382778) (lf 891813890684928012) (lf 1207006484530167821)) (node (lf 16711688377) (lf 105559156588584) (lf 8781560015069509140550) (lf 16711688377)) (node (lf 14564384969) (lf 14362001466) (lf 14564384969) (lf 14564384969)) (node (lf 1007723) (lf 1130525561388253192) (lf 1007723) (lf 1007723))) (node (node (lf 14429642899) (lf 117657073172566) (lf 101165404782618) (lf 14429642899)) (node (lf 125908377182403) (lf 7527091331768779194412) (lf 125908377182403) (lf 125908377182403)) (node (lf 7181475939) (lf 1035933474525855808) (lf 7181475939) (lf 7181475939)) (node (lf 3326241) (lf 101166210785318) (lf 3326241) (lf 3326241))) (node (node (lf 158333969637404) (lf 7895981168451274506268) (lf 891803990382395428) (lf 158333969637404)) (node (lf 972888033719779464) (lf 9150593961442522431532) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 66527500738633) (lf 1026932871938129996) (lf 66527500738633) (lf 66527500738633)) (node (lf 3391845) (lf 6124985639985762959368) (lf 3391845) (lf 3391845))) (node (node (lf 129754184654988) (lf 7896161312436369653788) (lf 7010555475006696325162) (lf 129754184654988)) (node (lf 51132995625029) (lf 9150548930943806783542) (lf 51132995625029) (lf 51132995625029)) (node (lf 7584161841) (lf 8855473100950141190230) (lf 7584161841) (lf 7584161841)) (node (lf 9060171816) (lf 7231916385199915925512) (lf 9060171816) (lf 9060171816)))))) (node (node (node (node (node (lf 548869) (lf 109960491499560) (lf 8781442887394336833544) (lf 548869)) (node (lf 352295) (lf 954848890023739420) (lf 1044936280029069354) (lf 352295)) (node (lf 102762974726248130400632852) (lf 8412724203990356328502) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 132507192074417) (lf 136353804124246) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 95118293049477) (lf 918839886428602432) (lf 8560172032700990390284) (lf 95118293049477)) (node (lf 94905178124558541550665754) (lf 12885426216) (lf 8781650087062056714310) (lf 94905178124558541550665754)) (node (lf 136903762026697) (lf 1026943867054456890) (lf 136903762026697) (lf 136903762026697)) (node (lf 893021) (lf 1130488178260787212) (lf 893021) (lf 893021))) (node (node (lf 10134659209) (lf 123154631229530) (lf 1071941381091754010) (lf 10134659209)) (node (lf 125907571875973) (lf 8486322023603420708908) (lf 125907571875973) (lf 125907571875973)) (node (lf 15369789603) (lf 9150666030031676768320) (lf 15369789603) (lf 15369789603)) (node (lf 3457325) (lf 1130512369261789222) (lf 3457325) (lf 3457325))) (node (node (lf 2617548835) (lf 774704904928591900) (lf 792726996127137828) (lf 2617548835)) (node (lf 1663051) (lf 125355869110316) (lf 1663051) (lf 1663051)) (node (lf 62129453998121) (lf 8412724216084984234060) (lf 62129453998121) (lf 62129453998121)) (node (lf 3359079) (lf 7305577260705321746440) (lf 3359079) (lf 3359079)))) (node (node (node (lf 1597579) (lf 1105960) (lf 7305793433487435923464) (lf 1597579)) (node (lf 132503030833297) (lf 8486511165991677591580) (lf 7969885249331675054128) (lf 132503030833297)) (node (lf 48934106488855) (lf 918839882200645690) (lf 48934106488855) (lf 48934106488855)) (node (lf 811091) (lf 9150621011627589025888) (lf 811091) (lf 811091))) (node (node (lf 1695879) (lf 918844284475113544) (lf 828753600833699860) (lf 1695879)) (node (lf 105565935550622) (lf 13690830888) (lf 105565935550622) (lf 105565935550622)) (node (lf 6241869909) (lf 8412616123096857378880) (lf 6241869909) (lf 6241869909)) (node (lf 17248821441) (lf 137998775877654) (lf 17248821441) (lf 17248821441))) (node (node (lf 1269787) (lf 15033524320) (lf 1071957876719599642) (lf 1269787)) (node (lf 1468229559387750471) (lf 7527136367765052981292) (lf 1468229559387750471) (lf 1468229559387750471)) (node (lf 1062977070778040516) (lf 954873079279550536) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3522881) (lf 1130534359763107882) (lf 3522881) (lf 3522881))) (node (node (lf 6912548903) (lf 864776894657544220) (lf 891817184522125348) (lf 6912548903)) (node (lf 6241755205) (lf 100062672142390) (lf 6241755205) (lf 6241755205)) (node (lf 1117024664621465800) (lf 131955086458956) (lf 1117024664621465800) (lf 1117024664621465800)) (node (lf 3506547) (lf 6125012661583527231496) (lf 3506547) (lf 3506547)))) (node (node (node (lf 10000343173) (lf 100064886734902) (lf 8781650052977196253192) (lf 10000343173)) (node (lf 1507506) (lf 954857684640038952) (lf 999907981276201030) (lf 1507506)) (node (lf 122609976533143) (lf 1035937872303685690) (lf 122609976533143) (lf 122609976533143)) (node (lf 2023543) (lf 1080990361923174502) (lf 2023543) (lf 2023543))) (node (node (lf 12013723795) (lf 954875280517398604) (lf 828747003898052630) (lf 12013723795)) (node (lf 4765294659) (lf 7114276904) (lf 4765294659) (lf 4765294659)) (node (lf 1826911) (lf 954868680159297600) (lf 1826911) (lf 1826911)) (node (lf 3326217) (lf 138001058578458) (lf 3326217) (lf 3326217))) (node (node (lf 15944730714125) (lf 136348770959466) (lf 108856349065248) (lf 15944730714125)) (node (lf 4899528773) (lf 9150485875051465343020) (lf 4899528773) (lf 4899528773)) (node (lf 135805726957799) (lf 8855464086054305038408) (lf 135805726957799) (lf 135805726957799)) (node (lf 3211601) (lf 138003608961118) (lf 3211601) (lf 3211601))) (node (node (lf 57727649128485) (lf 864776896402423836) (lf 7305703377987562766374) (lf 57727649128485)) (node (lf 14966972619) (lf 8412616117599299239990) (lf 14966972619) (lf 14966972619)) (node (lf 7584194637) (lf 8855446078252865290324) (lf 7584194637) (lf 7584194637)) (node (lf 3506557) (lf 792708304429416456) (lf 3506557) (lf 3506557)))) (node (node (node (lf 13490004101) (lf 105562444922938) (lf 891789696731185164) (lf 13490004101)) (node (lf 9076653869361651925158) (lf 105557411708968) (lf 8191327250706466537534) (lf 9076653869361651925158)) (node (lf 66526426865737) (lf 1008922871206674490) (lf 66526426865737) (lf 66526426865737)) (node (lf 1693419988264583256) (lf 1130494775062216712) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1220741) (lf 1035944471588290644) (lf 1044936278686892054) (lf 1220741)) (node (lf 55530505183301) (lf 1117019159478976552) (lf 55530505183301) (lf 55530505183301)) (node (lf 53332555800609) (lf 1035933474257322048) (lf 53332555800609) (lf 53332555800609)) (node (lf 3195163) (lf 138000118136868) (lf 3195163) (lf 3195163))) (node (node (lf 120956816408716) (lf 1035913683047612444) (lf 1044939574134423584) (lf 120956816408716)) (node (lf 99135754527523827993837576) (lf 116559775957036) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 57731273498697) (lf 8486457149184428113996) (lf 57731273498697) (lf 57731273498697)) (node (lf 3391835) (lf 1130531064717836382) (lf 3391835) (lf 3391835))) (node (node (lf 59926403964941) (lf 9150485866255372320796) (lf 7305793449980110340134) (lf 59926403964941)) (node (lf 5839167571) (lf 8412670160794827784246) (lf 5839167571) (lf 5839167571)) (node (lf 7449960551) (lf 117654858448982) (lf 7449960551) (lf 7449960551)) (node (lf 1026906486007955484) (lf 8560036922513145774088) (lf 1026906486007955484) (lf 1026906486007955484))))) (node (node (node (node (lf 1161964990027153412) (lf 117656804573224) (lf 909828288926007304) (lf 1161964990027153412)) (node (lf 909351) (lf 963856088204754972) (lf 8560172049193664806954) (lf 909351)) (node (lf 119311307530437) (lf 9150593966940080570422) (lf 119311307530437) (lf 119311307530437)) (node (lf 1153054011731837160) (lf 15301640282) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 6346382602072256233604) (lf 105562445135936) (lf 7969669061156398088212) (lf 6346382602072256233604)) (node (lf 4094124061) (lf 1026930672914726952) (lf 4094124061) (lf 4094124061)) (node (lf 15101272265) (lf 125351439925306) (lf 15101272265) (lf 15101272265)) (node (lf 2105595) (lf 1130500272888872972) (lf 2105595) (lf 2105595))) (node (node (lf 14563860617) (lf 131950724382810) (lf 7305658335394219212826) (lf 14563860617)) (node (lf 125908377182341) (lf 864785690750566444) (lf 125908377182341) (lf 125908377182341)) (node (lf 59930430972003) (lf 7896125307828606435400) (lf 59930430972003) (lf 59930430972003)) (node (lf 3408183) (lf 1044926381270302758) (lf 3408183) (lf 3408183))) (node (node (lf 11476983971) (lf 819740897981153308) (lf 101166881308708) (lf 11476983971)) (node (lf 1486246156249423938) (lf 1080958476085968940) (lf 1486246156249423938) (lf 1486246156249423938)) (node (lf 136904835916005) (lf 9150593979034708475980) (lf 136904835916005) (lf 136904835916005)) (node (lf 3359083) (lf 675614713043927048) (lf 3359083) (lf 3359083)))) (node (node (node (lf 7158066364012550996100) (lf 900814492534374444) (lf 8560172030501967134728) (lf 7158066364012550996100)) (node (lf 131953275011216) (lf 1026906484061798428) (lf 891817192172601406) (lf 131953275011216)) (node (lf 103367511432038939215151174) (lf 1008911876090232890) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2023635) (lf 9150666047623862812768) (lf 2023635) (lf 2023635))) (node (node (lf 11879456909) (lf 1008916276754251848) (lf 7305703368091958116372) (lf 11879456909)) (node (lf 35738356162593) (lf 1035944469373550632) (lf 35738356162593) (lf 35738356162593)) (node (lf 6510321741) (lf 109964048269376) (lf 6510321741) (lf 6510321741)) (node (lf 3227907) (lf 1130500273559961622) (lf 3227907) (lf 3227907))) (node (node (lf 1270046982634954770) (lf 1080989264223535204) (lf 8560145018799807512602) (lf 1270046982634954770)) (node (lf 127007083520195) (lf 8265006130714777223212) (lf 127007083520195) (lf 127007083520195)) (node (lf 129757943210180) (lf 8412679177889687191624) (lf 129757943210180) (lf 129757943210180)) (node (lf 3162439) (lf 1130512369932877872) (lf 3162439) (lf 3162439))) (node (node (lf 127005875298467) (lf 963856087936090140) (lf 972886377069330468) (lf 127005875298467)) (node (lf 100344827939107644646129676) (lf 7527136373262611120182) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 59930565173291) (lf 8486466160781729382484) (lf 59930565173291) (lf 59930565173291)) (node (lf 3424633) (lf 7305604282303086018568) (lf 3424633) (lf 3424633)))) (node (node (node (lf 13221666949) (lf 954863185889493046) (lf 828744804203675660) (lf 13221666949)) (node (lf 1499191) (lf 1116987273641295912) (lf 1044946176573243466) (lf 1499191)) (node (lf 9076770979996205891734) (lf 13422362682) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 7986798679) (lf 136354877866086) (lf 7986798679) (lf 7986798679))) (node (node (lf 7748434236364146507923) (lf 1035940073541779532) (lf 1044917583901622294) (lf 7748434236364146507923)) (node (lf 13356277955) (lf 1035951066443415592) (lf 13356277955) (lf 13356277955)) (node (lf 123710025162959) (lf 954868681233039424) (lf 123710025162959) (lf 123710025162959)) (node (lf 3260685) (lf 1130525562596212762) (lf 3260685) (lf 3260685))) (node (node (lf 33537319477261) (lf 16107233392) (lf 999890383049900064) (lf 33537319477261)) (node (lf 7047028807) (lf 8265060173910305767468) (lf 7047028807) (lf 7047028807)) (node (lf 131407143526599) (lf 9150620998433449492552) (lf 131407143526599) (lf 131407143526599)) (node (lf 3342675) (lf 1130514569895690302) (lf 3342675) (lf 3342675))) (node (node (lf 7181017131) (lf 864776897476165660) (lf 855785095410728998) (lf 7181017131)) (node (lf 16040845519) (lf 109963377180726) (lf 16040845519) (lf 16040845519)) (node (lf 7315497005) (lf 8855464092651374805076) (lf 7315497005) (lf 7315497005)) (node (lf 819740903416971292) (lf 999873890375467016) (lf 819740903416971292) (lf 819740903416971292)))) (node (node (node (lf 1400971) (lf 9328869434) (lf 8560036924712169029644) (lf 1400971)) (node (lf 12953526455) (lf 117653516009512) (lf 7969885260326791331908) (lf 12953526455)) (node (lf 123709622509781) (lf 1080980466318344250) (lf 123709622509781) (lf 123709622509781)) (node (lf 136904835801273) (lf 1130507969201946632) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 14295474325) (lf 1117009264881107028) (lf 8191210135125922136086) (lf 14295474325)) (node (lf 97926681079912863791333380) (lf 868392) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 141302345490649) (lf 8486511185782886891584) (lf 141302345490649) (lf 141302345490649)) (node (lf 3391773) (lf 138001997414436) (lf 3391773) (lf 3391773))) (node (node (lf 12819095707) (lf 10469310492) (lf 999907975236206624) (lf 12819095707)) (node (lf 128107668906183) (lf 8855401020266358947884) (lf 128107668906183) (lf 128107668906183)) (node (lf 62129454243881) (lf 116561923440716) (lf 62129454243881) (lf 62129454243881)) (node (lf 3318163) (lf 6124949611188743929864) (lf 3318163) (lf 3318163))) (node (node (lf 90673421238059478307602444) (lf 918820091930968092) (lf 8560181054193896308774) (lf 90673421238059478307602444)) (node (lf 102157552558725185994768402) (lf 9150539923744552026166) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 131957436235982) (lf 8486511197877514797142) (lf 131957436235982) (lf 131957436235982)) (node (lf 1116978478555529244) (lf 7305676339897124077576) (lf 1116978478555529244) (lf 1116978478555529244))))) (node (node (node (node (lf 1335429) (lf 125353654517800) (lf 1071957875511640072) (lf 1335429)) (node (lf 7583834161) (lf 8855401011470265925660) (lf 855785096081817648) (lf 7583834161)) (node (lf 990910679573217476) (lf 125356540198966) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 1153054011597586608) (lf 16107044954) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 7527046286980775231620) (lf 1035933476740448320) (lf 7010456383720266088468) (lf 7527046286980775231620)) (node (lf 1564735) (lf 13422362664) (lf 1564735) (lf 1564735)) (node (lf 51133398278171) (lf 868410) (lf 51133398278171) (lf 51133398278171)) (node (lf 2105565) (lf 1130525561656688652) (lf 2105565) (lf 2105565))) (node (node (lf 14564139157) (lf 1026943869403299936) (lf 7453250302382673575962) (lf 14564139157)) (node (lf 8412670170696942895236) (lf 1008900880973905964) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 57731139018789) (lf 918844282260521032) (lf 57731139018789) (lf 57731139018789)) (node (lf 3391803) (lf 138001058709546) (lf 3391803) (lf 3391803))) (node (node (lf 15235113123) (lf 7822239228152575868956) (lf 1071953475719790628) (lf 15235113123)) (node (lf 112163810721930) (lf 136350985551916) (lf 112163810721930) (lf 112163810721930)) (node (lf 136904835915977) (lf 9150611993433217990732) (lf 136904835915977) (lf 136904835915977)) (node (lf 3285391) (lf 828744803935240200) (lf 3285391) (lf 3285391)))) (node (node (node (lf 4630585349) (lf 94567328858156) (lf 8191246156226359771144) (lf 4630585349)) (node (lf 3959873587) (lf 126454307012636) (lf 1044939579503476798) (lf 3959873587)) (node (lf 119311441748167) (lf 1080969471201902650) (lf 119311441748167) (lf 119311441748167)) (node (lf 2056371) (lf 9150621013826612281444) (lf 2056371) (lf 2056371))) (node (node (lf 1543675923) (lf 1035937874786959432) (lf 8560145015501272629268) (lf 1543675923)) (node (lf 106115691389105) (lf 14227767336) (lf 106115691389105) (lf 106115691389105)) (node (lf 6241755165) (lf 8265060184905422045248) (lf 6241755165) (lf 6241755165)) (node (lf 3482023) (lf 1130525562327777302) (lf 3482023) (lf 3482023))) (node (node (lf 711654513434574986) (lf 126453166194790) (lf 8191246166121964421146) (lf 711654513434574986)) (node (lf 127008023044291) (lf 8855301941074556616748) (lf 127008023044291) (lf 127008023044291)) (node (lf 61029942616103) (lf 1026930672914874440) (lf 61029942616103) (lf 61029942616103)) (node (lf 3342663) (lf 1130525564072607792) (lf 3342663) (lf 3342663))) (node (node (lf 126456052375686) (lf 85769020981276) (lf 1071984262045827108) (lf 126456052375686)) (node (lf 130305886822541) (lf 8412580088802280210486) (lf 130305886822541) (lf 130305886822541)) (node (lf 109412288176133265261412394) (lf 117661971955796) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3539321) (lf 101164196823048) (lf 3539321) (lf 3539321)))) (node (node (node (lf 1368199) (lf 1008906381418037302) (lf 7010456379322219577356) (lf 1368199)) (node (lf 11437512784544503578662) (lf 963870381587218472) (lf 1071978769453793374) (lf 11437512784544503578662)) (node (lf 53332287348821) (lf 1008918473160097850) (lf 53332287348821) (lf 53332287348821)) (node (lf 16712130775) (lf 136355548954736) (lf 16712130775) (lf 16712130775))) (node (node (lf 10182981046450943836164) (lf 1080976070084001868) (lf 7010510428015306260502) (lf 10182981046450943836164)) (node (lf 13624729795) (lf 15033172008) (lf 13624729795) (lf 13624729795)) (node (lf 123160269340830) (lf 963875879414054976) (lf 123160269340830) (lf 123160269340830)) (node (lf 3277077) (lf 137999849668640) (lf 3277077) (lf 3277077))) (node (node (lf 85837127663780156267462668) (lf 774704900767809564) (lf 891809487940616224) (lf 85837127663780156267462668)) (node (lf 5973286981) (lf 8855355984270085161004) (lf 5973286981) (lf 5973286981)) (node (lf 9076870068535266394278) (lf 13422641224) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3473749) (lf 1130534361105285182) (lf 3473749) (lf 3473749))) (node (node (lf 11544125578) (lf 7527172387765978988572) (lf 972878685722574886) (lf 11544125578)) (node (lf 7584096333) (lf 8265060179407863906358) (lf 7584096333) (lf 7584096333)) (node (lf 15906676941) (lf 8855473099850629562452) (lf 15906676941) (lf 15906676941)) (node (lf 918820095219302428) (lf 6494001586253917896712) (lf 918820095219302428) (lf 918820095219302428)))) (node (node (node (lf 1206988891270258692) (lf 126452897726522) (lf 8560081960708442816524) (lf 1206988891270258692)) (node (lf 136902151184567) (lf 918839882200645672) (lf 8560199085085080240196) (lf 136902151184567)) (node (lf 136904298930391) (lf 1026938369496236090) (lf 136904298930391) (lf 136904298930391)) (node (lf 1121531562716496056) (lf 1130512367248523272) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 152837887811602) (lf 1008923973604081750) (lf 8191246163922941165590) (lf 152837887811602)) (node (lf 125907571876035) (lf 819749694074175532) (lf 125907571876035) (lf 125907571876035)) (node (lf 140752589668568) (lf 1026926275271098432) (lf 140752589668568) (lf 140752589668568)) (node (lf 3211553) (lf 138004682096676) (lf 3211553) (lf 3211553))) (node (node (lf 14966841503) (lf 7379472334386467536924) (lf 792724797103849508) (lf 14966841503)) (node (lf 119310502109321) (lf 8412724198492798189612) (lf 119310502109321) (lf 119310502109321)) (node (lf 66528037642341) (lf 8855401037858544992332) (lf 66528037642341) (lf 66528037642341)) (node (lf 3490145) (lf 7305541231908302716936) (lf 3490145) (lf 3490145))) (node (node (lf 129754184655018) (lf 8855355975473992138780) (lf 8781650069469870669862) (lf 129754184655018)) (node (lf 14430134467) (lf 8412679167994082541622) (lf 14430134467) (lf 14430134467)) (node (lf 62129856913457) (lf 123159664394326) (lf 62129856913457) (lf 62129856913457)) (node (lf 94567060045864) (lf 8781415865796572561416) (lf 94567060045864) (lf 94567060045864))))) (node (node (node (node (lf 1335431) (lf 131950455947304) (lf 7969849198544423469064) (lf 1335431)) (node (lf 62126769446953) (lf 85769021243420) (lf 1044936280431722544) (lf 62126769446953)) (node (lf 990910679573102740) (lf 12214681654) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 974931) (lf 8855464099248444571744) (lf 974931) (lf 974931))) (node (node (lf 1695889) (lf 1116998270033264704) (lf 747678904554356756) (lf 1695889)) (node (lf 4228341815) (lf 1026932871938015272) (lf 4228341815) (lf 4228341815)) (node (lf 104576584825608357357895706) (lf 7822320312737077985344) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 17249018081) (lf 1130496974890811412) (lf 17249018081) (lf 17249018081))) (node (node (lf 118759605059732) (lf 1080987064931844192) (lf 882806692369694746) (lf 118759605059732)) (node (lf 47833655337027) (lf 1080958476085575724) (lf 47833655337027) (lf 47833655337027)) (node (lf 107598678076771388835266596) (lf 7896161336625625464904) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3350935) (lf 1130514568553513002) (lf 3350935) (lf 3350935))) (node (node (lf 10773348921001831055364) (lf 8412535038512355262492) (lf 111063023042596) (lf 10773348921001831055364)) (node (lf 5167996941) (lf 954863182198292534) (lf 5167996941) (lf 5167996941)) (node (lf 136905372803273) (lf 1080976068272013388) (lf 136905372803273) (lf 136905372803273)) (node (lf 3482023) (lf 7969669054559328321544) (lf 3482023) (lf 3482023)))) (node (node (node (lf 2483200005) (lf 1080958477897957420) (lf 8560199052099731406856) (lf 2483200005)) (node (lf 1466515) (lf 819749693805658152) (lf 972885284000301124) (lf 1466515)) (node (lf 135804250415303) (lf 954873077803057210) (lf 135804250415303) (lf 135804250415303)) (node (lf 1126035161941164210) (lf 15301689444) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 5570256915) (lf 1117002667811340360) (lf 8560181044298291658772) (lf 5570256915)) (node (lf 1153027620231119024) (lf 1080981565829988392) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 14832804045) (lf 8855355995265201438784) (lf 14832804045) (lf 14832804045)) (node (lf 3211529) (lf 1130494776270176282) (lf 3211529) (lf 3211529))) (node (node (lf 1286173) (lf 1117019160754192486) (lf 8781623041275036631066) (lf 1286173)) (node (lf 8486466154191170060422) (lf 8412616112101741101100) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 108203214755541699262988326) (lf 9150593976835685220424) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3342667) (lf 138001461477438) (lf 3342667) (lf 3342667))) (node (node (lf 26940786663433) (lf 7379562406379015110684) (lf 8560054953404329705510) (lf 26940786663433)) (node (lf 1062970472097464460) (lf 7822320307239519846454) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 7315742821) (lf 14227816532) (lf 7315742821) (lf 7315742821)) (node (lf 3391869) (lf 999873890375434248) (lf 3391869) (lf 3391869)))) (node (node (node (lf 145140366778372) (lf 1080963975456096310) (lf 8781343810401557757964) (lf 145140366778372)) (node (lf 105015777091735) (lf 100062672109608) (lf 8560181067388035842110) (lf 105015777091735)) (node (lf 66526963769431) (lf 1080976068271767610) (lf 66526963769431) (lf 66526963769431)) (node (lf 16577650871) (lf 1130485978969063432) (lf 16577650871) (lf 16577650871))) (node (node (lf 117108525670547) (lf 116557561413716) (lf 7969786155846221561878) (lf 117108525670547)) (node (lf 8338874188302428700867) (lf 1117018059967332392) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1843297) (lf 8855401031261475225664) (lf 1843297) (lf 1843297)) (node (lf 3277079) (lf 138001460477984) (lf 3277079) (lf 3277079))) (node (node (lf 121506572230797) (lf 918820090991149084) (lf 108863999754272) (lf 121506572230797)) (node (lf 57729259970569) (lf 8265096202707324796972) (lf 57729259970569) (lf 57729259970569)) (node (lf 9076870067985174806694) (lf 7896161338824648720460) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3178841) (lf 1130522267282505802) (lf 3178841) (lf 3178841))) (node (node (lf 26941055131685) (lf 8265042150715703230492) (lf 7305766428382346068006) (lf 26941055131685)) (node (lf 184725470445644) (lf 112162400469046) (lf 184725470445644) (lf 184725470445644)) (node (lf 1957999) (lf 9150666041026793046100) (lf 1957999) (lf 1957999)) (node (lf 85770967400476) (lf 7305658325498614562824) (lf 85770967400476) (lf 85770967400476)))) (node (node (node (lf 86321394720901) (lf 136348770959418) (lf 909828289194442764) (lf 86321394720901)) (node (lf 2039993) (lf 1008911876090232872) (lf 8191327255104513048646) (lf 2039993)) (node (lf 16711885015) (lf 125351037190202) (lf 16711885015) (lf 16711885015)) (node (lf 1007707) (lf 1130531058946473992) (lf 1007707) (lf 1007707))) (node (node (lf 14429708439) (lf 1080981567373705302) (lf 855768595756744730) (lf 14429708439)) (node (lf 117111747322053) (lf 7822239236948668891180) (lf 117111747322053) (lf 117111747322053)) (node (lf 7181492323) (lf 8855473088855513284672) (lf 7181492323) (lf 7181492323)) (node (lf 3195173) (lf 101166210834470) (lf 3195173) (lf 3195173))) (node (node (lf 158336117121052) (lf 774704903854850076) (lf 909818389160312868) (lf 158336117121052)) (node (lf 1044945627757707400) (lf 123156845821996) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 66527500738601) (lf 112157300310092) (lf 66527500738601) (lf 66527500738601)) (node (lf 3424613) (lf 6493920521460625080328) (lf 3424613) (lf 3424613))) (node (node (lf 401451) (lf 954848888949997596) (lf 7453277332776530870314) (lf 401451)) (node (lf 46734814781461) (lf 117659958689846) (lf 46734814781461) (lf 46734814781461)) (node (lf 13577312605488510992432) (lf 126458199326806) (lf 13577312605488510992432) (lf 13577312605488510992432)) (node (lf 9328607272) (lf 7305703361494888349704) (lf 9328607272) (lf 9328607272)))))) (node (node (node (node (node (lf 286739) (lf 112159246352424) (lf 855785093397463048) (lf 286739)) (node (lf 516139) (lf 8855392004271011168284) (lf 7969849217236121141290) (lf 516139)) (node (lf 102762974708232082422267924) (lf 8486511180285328752694) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 141303419363505) (lf 123152416637018) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 112710479093893) (lf 954868683179196480) (lf 8191327223218675843084) (lf 112710479093893)) (node (lf 94905178115550791936065562) (lf 918844280247222312) (lf 8781695123058330501190) (lf 94905178115550791936065562)) (node (lf 14564368585) (lf 123152416636986) (lf 14564368585) (lf 14564368585)) (node (lf 892989) (lf 137998104789004) (lf 892989) (lf 892989))) (node (node (lf 12416376981) (lf 125353654517850) (lf 101165404815386) (lf 12416376981)) (node (lf 125908377247941) (lf 8855256905078282829868) (lf 125908377247941) (lf 125908377247941)) (node (lf 15504007363) (lf 131954281152576) (lf 15504007363) (lf 15504007363)) (node (lf 3522861) (lf 1130514568285077542) (lf 3522861) (lf 3522861))) (node (node (lf 2886000675) (lf 8855211860285916020764) (lf 101166478606372) (lf 2886000675)) (node (lf 58829979623499) (lf 1035922479409578028) (lf 58829979623499) (lf 58829979623499)) (node (lf 66527500509225) (lf 8486511192379956658252) (lf 66527500509225) (lf 66527500509225)) (node (lf 3408231) (lf 8191020976244990836744) (lf 3408231) (lf 3408231)))) (node (node (node (lf 1335443) (lf 1138728) (lf 7453367386077380771848) (lf 1335443)) (node (lf 132504104607889) (lf 1008892085552283676) (lf 8560262124484747264048) (lf 132504104607889)) (node (lf 47834326425623) (lf 954868679756480570) (lf 47834326425623) (lf 47834326425623)) (node (lf 111830139851395718072385586) (lf 126458870415456) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1695903) (lf 954873081225707592) (lf 7305658332095684329492) (lf 1695903)) (node (lf 12819284126) (lf 963886874261880872) (lf 12819284126) (lf 12819284126)) (node (lf 6241869901) (lf 900825485704495168) (lf 6241869901) (lf 6241869901)) (node (lf 1157561459784024256) (lf 137998775910422) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 50029725442067) (lf 1035953267681312868) (lf 7453340374375221149722) (lf 50029725442067)) (node (lf 1468229559387742274) (lf 7822284272944942678060) (lf 1468229559387742274) (lf 1468229559387742274)) (node (lf 129757943210210) (lf 9150539933640156676168) (lf 129757943210210) (lf 129757943210210)) (node (lf 3547567) (lf 138001058758704) (lf 3547567) (lf 3547567))) (node (node (lf 56628540153895) (lf 900805692213379100) (lf 972881979022753828) (lf 56628540153895)) (node (lf 5167947789) (lf 1080963973643714614) (lf 5167947789) (lf 5167947789)) (node (lf 1117024664621449416) (lf 136353133035596) (lf 1117024664621449416) (lf 1117024664621449416)) (node (lf 3252619) (lf 6272586614173472079880) (lf 3252619) (lf 3252619)))) (node (node (node (lf 13221568645) (lf 864791193341919286) (lf 8781695088973470040072) (lf 13221568645)) (node (lf 12349489300) (lf 1035922479140667432) (lf 1044943977549987910) (lf 12349489300)) (node (lf 9076798002144061571270) (lf 109958276907066) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8121147495) (lf 15435907174) (lf 8121147495) (lf 8121147495))) (node (node (lf 14161207443) (lf 112159514902604) (lf 747680004065984534) (lf 14161207443)) (node (lf 5033730115) (lf 136347495645224) (lf 5033730115) (lf 5033730115)) (node (lf 53332690034775) (lf 8265096213702441074752) (lf 53332690034775) (lf 53332690034775)) (node (lf 3178765) (lf 1130507970409906202) (lf 3178765) (lf 3178765))) (node (node (lf 33537051025421) (lf 1106026) (lf 792724797103849504) (lf 33537051025421)) (node (lf 48933166964805) (lf 109962706092076) (lf 48933166964805) (lf 48933166964805)) (node (lf 131407277777095) (lf 9150611991234194735176) (lf 131407277777095) (lf 131407277777095)) (node (lf 3244369) (lf 138004682702958) (lf 3244369) (lf 3244369))) (node (node (lf 57727112224777) (lf 8265006121918684200988) (lf 7969786164642314584102) (lf 57727112224777)) (node (lf 16040714443) (lf 900819988146356278) (lf 16040714443) (lf 16040714443)) (node (lf 7584194605) (lf 9150593983432754987092) (lf 7584194605) (lf 7584194605)) (node (lf 3539325) (lf 101164196855816) (lf 3539325) (lf 3539325)))) (node (node (node (lf 900799099506311300) (lf 112159514787898) (lf 101164465291276) (lf 900799099506311300)) (node (lf 9076653869361651925142) (lf 109955995090984) (lf 8560262132181328658494) (lf 9076653869361651925142)) (node (lf 66526963769417) (lf 1026937269984591930) (lf 66526963769417) (lf 66526963769417)) (node (lf 1693419988130267224) (lf 1130496974085505032) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 14295408773) (lf 116557561544788) (lf 1071957876451164182) (lf 14295408773)) (node (lf 55531042054213) (lf 15435874344) (lf 55531042054213) (lf 55531042054213)) (node (lf 6510288929) (lf 105560230543424) (lf 6510288929) (lf 6510288929)) (node (lf 3244315) (lf 138000520839204) (lf 3244315) (lf 3244315))) (node (node (lf 990878240020267148) (lf 85769020833820) (lf 891820483057057824) (lf 990878240020267148)) (node (lf 119310502125765) (lf 8265105209906579554348) (lf 119310502125765) (lf 119310502125765)) (node (lf 57731273498665) (lf 954875278302806092) (lf 57731273498665) (lf 57731273498665)) (node (lf 3473755) (lf 1130534363252768862) (lf 3473755) (lf 3473755))) (node (node (lf 26941055082509) (lf 109961632350236) (lf 7453376409769309945894) (lf 26941055082509)) (node (lf 6107603027) (lf 8486457137089800208438) (lf 6107603027) (lf 6107603027)) (node (lf 16108085478) (lf 1117010363385856086) (lf 16108085478) (lf 16108085478)) (node (lf 1035913685262712860) (lf 8781397851398063046664) (lf 1035913685262712860) (lf 1035913685262712860))))) (node (node (node (node (lf 1106053) (lf 9328869416) (lf 972878683709308936) (lf 1106053)) (node (lf 909375) (lf 8265105201110486532124) (lf 7453376411968333201450) (lf 909375)) (node (lf 121510599237829) (lf 123157516910646) (lf 121510599237829) (lf 121510599237829)) (node (lf 1085498367919587504) (lf 15435874394) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 7526974222789667537028) (lf 1008911878707740736) (lf 8191029990041315360788) (lf 7526974222789667537028)) (node (lf 4362575917) (lf 1035937872303685672) (lf 4362575917) (lf 4362575917)) (node (lf 16711950553) (lf 15301640250) (lf 16711950553) (lf 16711950553)) (node (lf 2056429) (lf 138001058463756) (lf 2056429) (lf 2056429))) (node (node (lf 14564139159) (lf 136348770959450) (lf 8560036932408750424090) (lf 14564139159)) (node (lf 8412670172896167502018) (lf 918828887084318764) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 57731139264581) (lf 918844281186779208) (lf 57731139264581) (lf 57731139264581)) (node (lf 3424567) (lf 1130531060959739942) (lf 3424567) (lf 3424567))) (node (node (lf 12013854883) (lf 7084369465202851627036) (lf 891809487940616228) (lf 12013854883)) (node (lf 927853687049044106) (lf 11543593004) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 128108608659657) (lf 123158993305676) (lf 128108608659657) (lf 128108608659657)) (node (lf 3391851) (lf 6124994647185017716744) (lf 3391851) (lf 3391851)))) (node (node (node (lf 872488965) (lf 918828891312324652) (lf 8781532959386884407304) (lf 872488965)) (node (lf 1080969475564863632) (lf 8855464061865049227292) (lf 909831590682116158) (lf 1080969475564863632)) (node (lf 103367511432038939215151126) (lf 1026926274868150330) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2023603) (lf 131956428636256) (lf 2023603) (lf 2023603))) (node (node (lf 11879456905) (lf 1008916277022687304) (lf 891813891221798932) (lf 11879456905)) (node (lf 1441187619047702576) (lf 116555346772008) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 6510321693) (lf 7822338327135587500096) (lf 6510321693) (lf 6510321693)) (node (lf 3260675) (lf 138001058545686) (lf 3260675) (lf 3260675))) (node (node (lf 1270064574820999186) (lf 1117018060974129252) (lf 8781505947684724785178) (lf 1270064574820999186)) (node (lf 118211393167559) (lf 8412580083304722071596) (lf 118211393167559) (lf 118211393167559)) (node (lf 1892455) (lf 963880278534307912) (lf 1892455) (lf 1892455)) (node (lf 3211591) (lf 1130514568956166192) (lf 3211591) (lf 3211591))) (node (node (lf 100066766635142) (lf 85767947239452) (lf 999907975236206628) (lf 100066766635142)) (node (lf 121509793849541) (lf 7822284278442500816950) (lf 121509793849541) (lf 121509793849541)) (node (lf 61030076604459) (lf 963886875604074580) (lf 61030076604459) (lf 61030076604459)) (node (lf 3449251) (lf 74769206870024) (lf 3449251) (lf 3449251)))) (node (node (node (lf 882786900221427845) (lf 963870384875814966) (lf 6125012663782550487052) (lf 882786900221427845)) (node (lf 30239992635415) (lf 11543085096) (lf 1044953873154637912) (lf 30239992635415)) (node (lf 9076798002144061472918) (lf 954875276826345530) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 7986798647) (lf 1117024657037197418) (lf 7986798647) (lf 7986798647))) (node (node (lf 1220629) (lf 1035940073810214988) (lf 101165136379926) (lf 1220629)) (node (lf 13624713411) (lf 123152416636968) (lf 13624713411) (lf 13624713411)) (node (lf 123710025162911) (lf 8855392024062220468288) (lf 123710025162911) (lf 123710025162911)) (node (lf 3326221) (lf 1130531060154433562) (lf 3326221) (lf 3326221))) (node (node (lf 51129505521677) (lf 16107266160) (lf 1044926379994693664) (lf 51129505521677)) (node (lf 4899528713) (lf 8412634126500250615852) (lf 4899528713) (lf 4899528713)) (node (lf 135805726941383) (lf 126457259802696) (lf 135805726941383) (lf 135805726941383)) (node (lf 3375445) (lf 1130522266477199422) (lf 3375445) (lf 3375445))) (node (node (lf 58827831877675) (lf 8855301932278463594524) (lf 882806693175001126) (lf 58827831877675)) (node (lf 1071978770998051014) (lf 7822338321638029361206) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16175177957) (lf 9150611997831264501844) (lf 16175177957) (lf 16175177957)) (node (lf 85770967138332) (lf 1044909887320260616) (lf 85770967138332) (lf 85770967138332)))) (node (node (node (lf 1663115) (lf 123154631229498) (lf 828755799320117260) (lf 1663115)) (node (lf 1515703) (lf 7114014760) (lf 8191246189211708604484) (lf 1515703)) (node (lf 119311441764553) (lf 14227767354) (lf 119311441764553) (lf 119311441764553)) (node (lf 1153058410315186392) (lf 1130511267736879112) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 14295408773) (lf 14228185172) (lf 8560145016600784257046) (lf 14295408773)) (node (lf 97926681115941660810297348) (lf 1117024657037197352) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 123709958095064) (lf 8855446067257749012544) (lf 123709958095064) (lf 123709958095064)) (node (lf 3490077) (lf 138002265882660) (lf 3490077) (lf 3490077))) (node (node (lf 14966579355) (lf 6715389547731715719196) (lf 1044943972181000224) (lf 14966579355)) (node (lf 119310502125705) (lf 117659287601196) (lf 119310502125705) (lf 119310502125705)) (node (lf 66527500755017) (lf 963882476483821644) (lf 66527500755017) (lf 66527500755017)) (node (lf 3342687) (lf 828739306377019400) (lf 3342687) (lf 3342687))) (node (node (lf 97318390292621) (lf 8265060165114212745244) (lf 8781541983078813581350) (lf 97318390292621)) (node (lf 14430150867) (lf 116560447045686) (lf 14430150867) (lf 14430150867)) (node (lf 16040902862) (lf 1008923971389489238) (lf 16040902862) (lf 16040902862)) (node (lf 1116978478823964700) (lf 7453250292487068925960) (lf 1116978478823964700) (lf 1116978478823964700))))) (node (node (node (node (lf 1597573) (lf 126452897726504) (lf 7231979435594699227144) (lf 1597573)) (node (lf 35737416605737) (lf 117658213859356) (lf 891813893100847152) (lf 35737416605737)) (node (lf 990910679573217428) (lf 8855473083357955145782) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 974965) (lf 16643981402) (lf 974965) (lf 974965))) (node (node (lf 1187979) (lf 105562445267008) (lf 7453178241490100633620) (lf 1187979)) (node (lf 35738356244535) (lf 954875276826345512) (lf 35738356244535) (lf 35738356244535)) (node (lf 52232909840411) (lf 16107044922) (lf 52232909840411) (lf 52232909840411)) (node (lf 1941725) (lf 1130488178797658132) (lf 1941725) (lf 1941725))) (node (node (lf 14564139145) (lf 1035951068658057312) (lf 7969759136447480545306) (lf 14564139145)) (node (lf 8412670172895966150788) (lf 1026915279751823404) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 107598678076773038304280644) (lf 8855355999663247949896) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3440955) (lf 1130507971483648042) (lf 3440955) (lf 3440955))) (node (node (lf 1017911383730471075) (lf 7896026204447548293148) (lf 104465953177636) (lf 1017911383730471075)) (node (lf 113263322349706) (lf 864791188308705334) (lf 113263322349706) (lf 113263322349706)) (node (lf 136905372803301) (lf 125358016593996) (lf 136905372803301) (lf 136905372803301)) (node (lf 3375473) (lf 7010438362724686807048) (lf 3375473) (lf 3375473)))) (node (node (node (lf 1409392645) (lf 1035922481355735084) (lf 8560181037701221892104) (lf 1409392645)) (node (lf 3691405347) (lf 10469851164) (lf 1071961177267748926) (lf 3691405347)) (node (lf 122610110881991) (lf 1116998268757737530) (lf 122610110881991) (lf 122610110881991)) (node (lf 1859795) (lf 126459138850916) (lf 1859795) (lf 1859795))) (node (node (lf 1812111379) (lf 109960491778120) (lf 7305793440084505690132) (lf 1812111379)) (node (lf 141300197744817) (lf 1008923970718318632) (lf 141300197744817) (lf 141300197744817)) (node (lf 15101305045) (lf 8412634137495366893632) (lf 15101305045) (lf 15101305045)) (node (lf 3514795) (lf 1130531059885998102) (lf 3514795) (lf 3514795))) (node (node (lf 86871888846986) (lf 1080990363466727526) (lf 8560181047596826542106) (lf 86871888846986)) (node (lf 127008023109831) (lf 9150449846254446313516) (lf 127008023109831) (lf 127008023109831)) (node (lf 57731273252903) (lf 1080973869248626760) (lf 57731273252903) (lf 57731273252903)) (node (lf 3457353) (lf 1130531061630828592) (lf 3457353) (lf 3457353))) (node (node (lf 26940786663461) (lf 1080949679992553500) (lf 828755801064947750) (lf 26940786663461)) (node (lf 1062970472097464516) (lf 9150449851752004452406) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 109412288167125515646877738) (lf 1008922871206723668) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3187075) (lf 891787497707929608) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1630343) (lf 1026920779927552054) (lf 7305604284502109274124) (lf 1630343)) (node (lf 11437512784544503578646) (lf 1008906378532012072) (lf 1071984267011932264) (lf 11437512784544503578646)) (node (lf 48934106603593) (lf 1026932871938015290) (lf 48934106603593) (lf 48934106603593)) (node (lf 16712130743) (lf 137998776573974) (lf 16712130743) (lf 16712130743))) (node (node (lf 1220755) (lf 1117004866834595916) (lf 7305658333195195957270) (lf 1220755)) (node (lf 14161600707) (lf 1035953265466703912) (lf 14161600707) (lf 14161600707)) (node (lf 123160269275294) (lf 8265105220901695832128) (lf 123160269275294) (lf 123160269275294)) (node (lf 3162391) (lf 138000118136864) (lf 3162391) (lf 3162391))) (node (node (lf 85837127663781805736230924) (lf 819740897712603164) (lf 999895880608120864) (lf 85837127663781805736230924)) (node (lf 7047028805) (lf 9150503889449974857772) (lf 7047028805) (lf 7047028805)) (node (lf 8781695141208057757862) (lf 9150666034429723279432) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3490133) (lf 1130525565414785092) (lf 3490133) (lf 3490133))) (node (node (lf 94569476931722) (lf 7822320292945868685340) (lf 999900283486847014) (lf 94569476931722)) (node (lf 7584096329) (lf 8412634131997808754742) (lf 7584096329) (lf 7584096329)) (node (lf 15906676909) (lf 126458065109076) (lf 15906676909) (lf 15906676909)) (node (lf 954848891969896476) (lf 828753600028393480) (lf 954848891969896476) (lf 954848891969896476)))) (node (node (node (lf 1207006483456303108) (lf 9329000506) (lf 855785093665898508) (lf 1207006483456303108)) (node (lf 16711622839) (lf 954868679756480552) (lf 8560262135479863541828) (lf 16711622839)) (node (lf 15101272279) (lf 117654858416186) (lf 15101272279) (lf 15101272279)) (node (lf 1153058409375531192) (lf 1130514566271811592) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 152837888065559) (lf 1026938371845161046) (lf 8560181045397803286550) (lf 152837888065559)) (node (lf 117111747289283) (lf 7084369473998944649260) (lf 117111747289283) (lf 117111747289283)) (node (lf 140752589652184) (lf 8855464081656258527296) (lf 140752589652184) (lf 140752589652184)) (node (lf 3244321) (lf 1130496976098770982) (lf 3244321) (lf 3244321))) (node (node (lf 999903581552459926) (lf 7527046286976412385308) (lf 101166210138148) (lf 999903581552459926)) (node (lf 128106595131529) (lf 1008900881645305900) (lf 128106595131529) (lf 128106595131529)) (node (lf 62129454227529) (lf 9150548943038434689100) (lf 62129454227529) (lf 62129454227529)) (node (lf 3514795) (lf 7453115184498247565320) (lf 3514795) (lf 3514795))) (node (node (lf 1062946280693907596) (lf 9150503880653881835548) (lf 8781695105466144456742) (lf 1062946280693907596)) (node (lf 14430134419) (lf 8486466144289054965814) (lf 14430134419) (lf 14430134419)) (node (lf 7584210993) (lf 8855464093750886432854) (lf 7584210993) (lf 7584210993)) (node (lf 94567328481320) (lf 828759097586614280) (lf 94567328481320) (lf 94567328481320))))) (node (node (node (node (lf 1597575) (lf 131950724382760) (lf 8191210127429340741640) (lf 1597575)) (node (lf 11216124835161333661736) (lf 1080949679992815644) (lf 7969849220534656024624) (lf 11216124835161333661736)) (node (lf 1761367) (lf 131953610063926) (lf 1761367) (lf 1761367)) (node (lf 974899) (lf 125359358771296) (lf 974899) (lf 974899))) (node (node (lf 1302667) (lf 12886007872) (lf 101165002129428) (lf 1302667)) (node (lf 105565935550622) (lf 112157300195368) (lf 105565935550622) (lf 105565935550622)) (node (lf 104576584816600607743361050) (lf 7896107289032050409536) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 17249018049) (lf 1130500273425743892) (lf 17249018049) (lf 17249018049))) (node (node (lf 972878684649324680) (lf 1117015861950873696) (lf 891813891624452122) (lf 972878684649324680)) (node (lf 56630687899719) (lf 1116987273641410604) (lf 56630687899719) (lf 56630687899719)) (node (lf 107598678076773038304034852) (lf 954873078205808712) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3375425) (lf 1130522265135022122) (lf 3375425) (lf 3375425))) (node (node (lf 1368103) (lf 8855256896282189807644) (lf 122058139484196) (lf 1368103)) (node (lf 42336231399437) (lf 100061598400566) (lf 42336231399437) (lf 42336231399437)) (node (lf 1117024664621465828) (lf 1117004865827848268) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3359091) (lf 8191029983444245594120) (lf 3359091) (lf 3359091)))) (node (node (node (lf 4630683653) (lf 1116987274648551468) (lf 8191327221019652587528) (lf 4630683653)) (node (lf 12282388643) (lf 94561892663336) (lf 1044942878038360132) (lf 12282388643)) (node (lf 119311441649815) (lf 109957203165242) (lf 119311441649815) (lf 119311441649815)) (node (lf 991349) (lf 9150666049822886068324) (lf 991349) (lf 991349))) (node (node (lf 10134659219) (lf 1117002668079775816) (lf 8781541973183208931348) (lf 10134659219)) (node (lf 140750441922744) (lf 1117010363385823272) (lf 140750441922744) (lf 140750441922744)) (node (lf 14832803997) (lf 9150503900445091135552) (lf 14832803997) (lf 14832803997)) (node (lf 3227913) (lf 765696606900404250) (lf 3227913) (lf 3227913))) (node (node (lf 18143888236565) (lf 15436177510) (lf 91262015537184) (lf 18143888236565)) (node (lf 8486466157489772093574) (lf 8486403088396713525292) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 131407277777123) (lf 123158724870216) (lf 131407277777123) (lf 131407277777123)) (node (lf 3391821) (lf 138001998348358) (lf 3391821) (lf 3391821))) (node (node (lf 57727649128487) (lf 7527136358968959959068) (lf 8781415882289246978086) (lf 57727649128487)) (node (lf 8707854107422429315212) (lf 7896107283534492270646) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7315742797) (lf 8412724220483030745172) (lf 7315742797) (lf 7315742797)) (node (lf 3416479) (lf 1044909887320227848) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1188989886728839172) (lf 1116992772475125814) (lf 747674506507845644) (lf 1188989886728839172)) (node (lf 105015642841255) (lf 1080963973643681832) (lf 8781541996272953114686) (lf 105015642841255)) (node (lf 66526426882121) (lf 13690830906) (lf 66526426882121) (lf 66526426882121)) (node (lf 2039929) (lf 1130488177992351752) (lf 2039929) (lf 2039929))) (node (node (lf 14295408787) (lf 1008922873824018516) (lf 855785094336987158) (lf 14295408787)) (node (lf 1613893) (lf 15301640232) (lf 1613893) (lf 1613893)) (node (lf 6510338137) (lf 117660629778496) (lf 6510338137) (lf 6510338137)) (node (lf 3293463) (lf 138002265882656) (lf 3293463) (lf 3293463))) (node (node (lf 121506572181645) (lf 954848888546983964) (lf 118759604551712) (lf 121506572181645)) (node (lf 7047159881) (lf 8412670155297269645356) (lf 7047159881) (lf 7047159881)) (node (lf 1908841) (lf 954875277229064268) (lf 1908841) (lf 1908841)) (node (lf 3277145) (lf 1130525565817438282) (lf 3277145) (lf 3277145))) (node (node (lf 26941055131661) (lf 8412616103305648078876) (lf 7969849215037097885734) (lf 26941055131661)) (node (lf 184725470445640) (lf 7896161326730020814902) (lf 184725470445640) (lf 184725470445640)) (node (lf 62129856929895) (lf 131955623329876) (lf 62129856929895) (lf 62129856929895)) (node (lf 85771235835932) (lf 7453232278088559411208) (lf 85771235835932) (lf 85771235835932)))) (node (node (node (lf 95118293082253) (lf 1105978) (lf 972878683977744396) (lf 95118293082253)) (node (lf 16711688377) (lf 1035933474257109032) (lf 8560262136579375169606) (lf 16711688377)) (node (lf 123709622493385) (lf 7114276922) (lf 123709622493385) (lf 123709622493385)) (node (lf 1007675) (lf 1130534357481406472) (lf 1007675) (lf 1007675))) (node (node (lf 14429905047) (lf 1117010364392734806) (lf 891797393312579610) (lf 14429905047)) (node (lf 125907840344261) (lf 7896026213243641315372) (lf 125907840344261) (lf 125907840344261)) (node (lf 6913024035) (lf 126456722931776) (lf 6913024035) (lf 6913024035)) (node (lf 3260711) (lf 138001058676774) (lf 3260711) (lf 3260711))) (node (node (lf 1297089473536073756) (lf 8264916049926136627228) (lf 972868784883023908) (lf 1297089473536073756)) (node (lf 8560262138234951729288) (lf 1026915280154820652) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 57731139051561) (lf 1080976068271882316) (lf 57731139051561) (lf 57731139051561)) (node (lf 3457381) (lf 828743704423596040) (lf 3457381) (lf 3457381))) (node (node (lf 401447) (lf 8265096193911231774748) (lf 8560081977201117233194) (lf 401447)) (node (lf 51133264076869) (lf 1008906378532306998) (lf 51133264076869) (lf 51133264076869)) (node (lf 132507192107241) (lf 1080981565830152278) (lf 132507192107241) (lf 132507192107241)) (node (lf 105562176487464) (lf 7969786148149640167432) (lf 105562176487464) (lf 105562176487464)))))))
set_option maxRecDepth 524288 in
private def p34183 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1cae3d3872a8e6b1c7439a53cf815a4f2c77b820704123c0478893cd856a181411853cb80d207bc0ea53c98c0a17aa368c031027e017436880d2a78f02dc05a8ebd26663aa29bed37d01e601ac0598138a78b01b49a953c3a74a0aca9e0c0ad04514efe9bb817aa77b01d402e93bba6ea1b2a9dcc0b901e54ede25183e9098e126a9dac16d054504de03586910452026c0568137265203040b453b3851e085c15953b18d1e07640fc53af8e264e9c02c826f1d2f4ccc31a862902323a5c13347158f7e1c529d6c17b01e64d6437b53ab89ee13429d4c74b0e3a1b3a9d3c71304de3b129d2c7ad0e454e8e33193918d161eac3df87bc8e271c4c9c6c63504913d8e009804302d204e2389c713274601ac99980c102724ca40b7938d27221a3414a82bf0d2218a431980e304fe045422584f11c26376c7298e011c5611642638f62a7471c4c9c6939104f23b129cfc68d02220afa9ccc107057d1ade35b8756a5d74bac2744e59856a0a82389c71319291d9613c82448e3f1efc3b247138e26340c13c863527323cf2389caed0cf20aa414482a11cb23cf460e8235050a1c4c38b87c90f5e1c7c3d4870f273e09f472953a1843a0aba9cfc64b0cc609540df82aea63f1c4c3e4931e8f5b1ebc3d6539d9d8e4ccc75847518f7e1d429cdc0e1048d4e661238e971d894e5e13c82bea72b0e5c7a6539383b23c5a9c6c2a9271a32529c8d38d18654e3e15a8ec4a71b307414b8d02a71717c42f3538980d607529c3c16d054d4cce0b59332a70701ac9c1538580d600bc0188e911d424e0e060815902711b4636887b90d794e0676085af1d95135626a8e5ea67b4cf4108868d05822ce41098a4ea6ff07f49adc1ff1ded03e67908f1b26b603e29b2c17104ba0a9a74cc0ab26c93a5e06093409d033a6474b8e81027e3a1274bc14902823a5a74cce991d720514743537ba6f60a9a9bec0f3017202d474b533d84de4cf29bdc26d05454de678e92e51e354dde37b93758f4e1afa9b9ce7725ca39d29b5c1bd26d54dc61018f46a6df1f24389536d814e0a9a9b5c03100b54da678385391eb14d9e3dc86c8a553189c34592a90f3d4cde28c8627266e1de29b2c069008602329b1c7a70e614d861e284daa6bf14e41658326a6ab0b2c21483269e4f4ca401381d892fb4d549a693351e8e25f47938f14a6b702cc05c93411d813c9e7938f4726aa25f49a6935b1d1d4d7602d800101e54d6e0ef868f0d1a18442fb8b929e4f3d1c9aa8f2712fb4d3499a80550d22096c15381af013e029c0ba816d005605941cb82031db23b0c7468ee71e263cd47978141092e078c4be53598f4e1b6a9abc7b70dad03e621480f88dd31e543745355a6aa3d1a995c68d01364caa9aac06926a608241018f12a6a706340ec5351856a096c150534f8f721b929a6c68f03f54d2e3db872ca6931bcc0be534780d604da9a2c6350c52014c02a826926614d0e04d8228a68305b4994533f8dae1edc35d533d84f20a8299dc0d30dea4ce63dc86d09e8f4ce413c8f46a6730a841378f46a66f1f243cf533580da07523c7c7bf0f1d4cce03580c302754cc605182a6a65f026c153532d84e219c23cdc5fd0d6b1ad43cd532b85820a8a993c057059a4c9a994c06b02754c9e319862906760cf41e4844aa64b17bc05382a28e230bf425e84148d731ae43885323831e064431e53218b2a19ba35bc6b70f654c7e38f82b0a63b03fc134531b8c8e15bc33053198252054a97cd2f90e251ace3d686b30e460aba98bc64d063e10b298ac239048d4c4e1388672a5ef1a6c97b531181fe1132987c3ef25fd4c36158825726171c7c385c7c90e154c260ba82a4a60f09f412353058b3a1832981c0e302c54c061f7847125ff12fc07184168ccb18fc33252fd8caa11f434f92fb84f619ca3a9c7af0ea51c663b487770e311d8e3e48762a5f31f243d452f78b2219ba97ac59d0cdd4bce359870f04ad4bc621692ef8e9e1d663e48758a5db089c05445ff8bfe1a62240c4810d3a19ba975c7ad0f5e1dca974c64308ae0f9420152e7802600a4188438f85aa0e3a972c06f07860b541cb52e3a5b20d3481952e18d3a19da96fc09b25bb027426b52db888a134a96cc35f069640da96bc00500020d2c212832125ab03d4969c73325a31e5436e52cf86764b362a0854b0c794b2e05080a500594b26345877d0f5e1f02963c05707860ce2962c60d25870f3405452c18c5618dc22552bf8d3e19da95ec6530ce94aee25c83c0a57301441bb80668c5b0f64227c72d0f6e1d0a1c7c06f07860e3a224c44f0c5a112295bc68d0d2213da26ace77092e39ea268c4d5014e134295ac63b04894ace34582af0f7a1efc39052b189821a62957c4a70cfa0e1c2df92ad89324aae345876325531f243dd45b58cfa16fc1c385b4a54f18fc3318519254b1eac3bdc7bf0ef51c160f4868b0e0a1e743e152a38bb24a8625c8698a53f19f42538387093d4a7634e82771be3123c3394135819604d26d8cdb11b8a11646f84db188ba118c6d8529b8c7e192c33249b7a5360a2414889b6a537273c1468c34a5330a441498b34930f273c1478986a52f0fc41f9802ca52b19fc11a829705120a0a949c4a30cfa131c1f48498a5234a4422e845f19454a4664f846719ad4a3e9478bbf08ce2fca947c45d08be2f0a330c63f0cc14a361e983d71b19) (ReplayFast.packedGroup 6 0x4d447574f09a6ea1d1a561c0030aa2029c5618ec31e123cac0b8817512fa3ab479a85ef26ba4fac05c852f1e6e3cb41a98f0f885203d496983249e13000c9e28ac3040e3c4a77ac0330386016a75dc0a7013e3d7c97283971eb60b0c1678eba9db30be42954ac380064f140538ed90bd625f45614ed98d1a1a3c76c86109de73d440b98eb09db3000c346868f26ba1852561d3f904023c5a0d5cf370a8e3cb2001ced9158605c40d580030aa21a443468ef5041607fc102939d1dba3d4478b8f2b15324f2c7a981651d2213cc0e08ef29deb3b64561817103561544348868d1d7a3b547808f0b040e080477b8ef915324f2c78781651d123b8c27981c71de7050427189629db32b0c0b88ed39da608341078f009da73c441058f549d774f747ab4e8789c6322a561c0030aa23a8c0d58eb5013e029c7438eab03b200ac1cb8eb3092e3aa475381b90d221a3475284f309c62b0a743c003040a3aa254cc0a7279106ae00181731d5205d49eb40038006154475d86df03563ae236fc1751db906ae0d580030dbe000c54c8ee08f431efc3d08626953306ac00186910d1e3b4c76f849703fe081476c8ed727963a1c1de839d15313b4e053809f072e00ac0ec82051dad3aee10581aa8dbf06e476941ab80063b520c3cc03052e320a001c6df030e000c75d81ab049a396477f41ab8dbe061c00181751e16154475e93b90dae1edc37981aa9d77061c0ba86df0006029c346868f1df24dc42f785eb0c2a3c2c07886910c521a3431985470b2613cc782845109c610a41a78d2a8007000c75d81ff1dcd3aee001855103721b9435d86bf0f6e1e9c36b86f703023aec0ff8ec29d7705d405c80f51d763ba60ff8f349d77131c5644003800609340ba8e591e8a3ba437286bf0f4e1bdc0d5c4e30301000e2a881ab03fe4ee436b87b700061aec3728ee7056a3ba2372c1b90066016a0c3c551030e1b9476393b90dae1edc75d86bb1de60172372c20b01e215443728176830f03c42a88177030e1b9678086e51d124fb4380c2071ded1b962a88ebd0dbe027c0a0817b025a1be414087951dee1b340ea81db005e01d2096c0b90dca04b236fc2a90dbe09341508701030f094475d81871dca3bce0198eea9dcb154476380b901e205dc05380a3013e1a44346805d0d761edc35486d7001a03d4161841f072e13447a684f7058e0b2c7a48f4b06ce0ce20c3c09f0306061c9c94ebb81e215440bb834f06c23aec7a584371e9d3aee1a180a701460d3c1ac8f4b1e920b3419c46e58dce1b943d387b90db61bd407a817d1d1b107c26e84d08e030aa436f824d054215443488ebd1e0202e414b8eff0e0204f40b1812d01c6045437386e518de3c243d387b90db61bd407a845502f91c062a88ebd0d221a344dd813f02f23a6c64586ff822a13da36fc2a90aa2026c0018ebd27721b5c3db86c70d763b8c019805b038e070c7878ef91dfe08a49e781db27aa3a22001c551000606ae75d8551014e06e40c286df041a1db476887010355000e0ff8ee527721b5c3db86bb00063a34773802f0372016a001d3b90dba1e5437f86d70f6e1aec0538ef300b6083400180331dea06ae0d593db8a5e17ba779c09b03720704118820d1dea181477953d5828201d29e3ce13192a04a451b4ee5a78e4ee436b86dd0f6e1e5435d86ff27aa06f40dc8ee72796081477253d5814e016c0ff8205041a000c0198ee703564f2c29785ef1e494f1e2a881ff040a3b0c9e58ec0a71300d402e4551813e18d4314933302da05bc9ea93df27c215441358f011e163b549f293e91dee4e240ec81db004e04e409e93c7055a300c77c93db27961e5474486cd00e94f1e9f2817b275a1be49e387951d361b349c180751d1115469f993c527be05bc0b6933327ee3c5c9e28ed7014e1a44314868d0c66083c79285ef0aa213cc2288f1b09c610a46fa53f9840e07f479553f7a7e64f7c09293af02de05b499980a70d2218a43468633040e08240e88edd1eaa17bc2a884f308a23d2c9fac4e3085231ca9f9d3c502de05b49f8d3ef1ea14f869ea816f02da4f847858f51278a4fbe1038f20a7d715442f753e1a7aa05b404f93e11e023b549f293e91dee4e240ec81db004e04e409e93eb0f721b2403a8e8927db4f2c1008ef8a7d71bd414d817aa7d34f540b682071e014f9601780311d124e0c74d53e1a78a05b49f0872d0f6e1aec9f2803327d23c5c104805b1eaa071c9ae8f52a7d34f9401993e10e5a1edc35d93c5040e016c0e38f2326ba4f9e1078f24a7cb05b49f282071dd54f969e28ee4a7c34f849e2824d02da029c051809f035e00ac1cb8f4d27c7081c78e53e1a78a04949d7816d27c216bc1078f16a7c34f149ef816d014e4f842f793c50a5e4d542a88f4b040e3c6a9f0cf55040e3c929efd3d502da4ccc7548eb1278a081c75553dd86920c8a9ecc4e307bd4d7605385490bdd1b7e36186df26b94f569ec93d5266605b431a8629033e09ac53153d9837205bc9ea933302da18d4314819f04d64f629edc6f90dba027c07980f70166131c09c813d02f94f6676986910d1a3bc427984e3181d4f560b693d904a24f540dc8eeaa7b305b499993d784163ac29eac16d013e09449c2805b0d7a1ee436481ff040a3cac78b9389279607640ed8e91004e01d409e8138a7a74d6437353d18c0a179a12ec25d1cb1)) (q (ReplayFast.packedGroup 6 0xd4c9f6c7b70e860f7a995c00326564e06100820b1df14da6346868f0bd617bc2a38614a6cb000c1e684db083e4f741659345869e0c82995c3cd1ecf136c26b86910c6218a434685eb0bde18142ac8127886e13da040c081024e4cac1048f66a65702040938f671e4201b49a9820d1e153bb604e8230824f02040938eed1ec308247794f599e960a8c7aac2b51e7d3c3e0018f011e1e0a8a776c207024d27864f08396824f049c97280030c5218cc7768f55278a04b478b82a70546093413182a91d56114476b80b908524eb40948c7a9eab02047768ef300063b4c101820d05463be4787c2b51dfd3bce7a38f549ddf083477b4eed81024f3c0408ee1852a3b4a749c02f00f13a1e9b48c90824f125c0408f61024e04aa561c2810d221a342798e871dbd049e03681268257082478e4127a6a6020e1068f0681030204041806f25ca0f1c1c983971eb60e6416182cf1eae0d242f585ef0be214bc1ed844f0dbd020e0408083024e3c842f7852f01023d7c00182071ea20a9c095886f1eb64fac1028f0a90df0b2c36fc34f0645049e2f58081000601b49a981d503b23c2c00e80a9044a3ba2041c0811ebe02841e58f5b05960d3c0418f51024e3c8400182a3010207f479a82b51e8904ae12687330f2a1b741028f0b04c64ee49f04127a6a6076478581831de206e4019805f0d761edc354800d024e5002041c08101424ff49f740818256020400186910d1a1a3c5618e930bd617bc437806f25ca0e4c1cb801f059e02a41e08083015a18542c986df069e3132437ce930bd602040958ac3092e000c348868d1e9a0a8c7708eb509e63b7c271886e9dc307f47974eb5a5da0ad49a24e93810204ac24b83cb078e3d649fb93809587125c001868d0d1e2b0c2f585ef1d2601bc9f983971e2e007c15192ed0c2a3c4c2a4937e9d27000c7a68f1d054601b49a981d51e0e088c0ff8f2e9587049434880a1078e3c749a98f071dde06e40ff8f2f27963a4c76f816502822562095c207092e4f74561806f078e007c1cb4081825204ac99580811d6a000c9ff8f51054e0a8c12682a9275a3b824f0c01f01510206347936500de0f1c1c98691072e0b3c1e0801f27e64b947798497265604ac001868d0bd617bc054852f010602b404086150b263c3c4f086df8dbe3bb4796933d83ba4cf2787d3791d560d3c78753659de6125c995812b0252000c9f08f4d054e0a8c12682a9275a3b7a779c49705024fb400e8019003e02940ec8ef2a6574cac9ff8f5126ca3d12a00d401040a3c82a00c385024a1a4434781ff1e6a4f2c74a83bd02ca0e744ae53ff85023c8403693fda6a64fee1058f0aa657014c9f693fb0dbe000c1519365092e4fdc03783c7015217ac113932aa7f7125c02993ed27f61a3c24b93f700de0f1c1c98691072e0b3c1e0805300061a342f580a90bde02b404086150b262786094834f03a227829fdc05300061a4434793f700de0f1c1c993f3072e3c5c1679365078202a4056932aa7ef3d349b28f40a7e701b40ec802b078e0e5a9f6c2811587125c00186910d1e2b0c9eecf1d00da4d4c2a84ac380de0f1c1c9839700560b3c1e08201015207640568f128aa3082c783400ba6ea017a001c00b0006029c9ee8003278a1544053800b1d763d1c1048ac327d34d4478a53e7a78a3c529f2c28119051546001800b014e15440b88ebaa7c33ad424b8eb2a7bb05d475dcebb040e08247a593eb1ea93aee9e28f171e364fac75d53d78f4e1ab29eacebb27ad3b461048f468aa32b0c001855102ee4d4400580a727d63cfa36fcf4b1ea24b9424b8f4c825b4de424b8f208017154400193c5001604b476882091d8104b69f08c8327c24f949ea93dd27ce05d436f812d1d614f9e9f2800b0aa2000c9e281771e8e08249f380b91d554f769f2800b024e4f740ba93e6a7c34f949ea800b0aa2000c9e293ed27d20c6c314863308a205dc9f08f46a7db4f949ea800b00064f1409593e727d305d49eb53e780064f142a880a7013e05dc7a382091d563c84214849701ea3c7436e83970f2a0b0c167873306420d2478c53e5a7aa002c00193c502e24f5a9f0c2091d563c849efc4291bd14f769ea800b00064f149ebcf1704123d529eac00b00064f3e9e28ebaa79300cc02e5395814e026c04f8393011e3a4c24b8e94a70318cc2628629063611446418c7b092e10a4759535da75e4e0476844cb892e132a75dc20727cd002e001935d278a002c75d82071e453aee0058003278a3aec9c9c2071dad3cde24b8c829d77027c0538003278a15442f7852f00160d4c78885eb0be23cdc1ef84dd1d761ccc3ca86dd040e3b04790817309a23aac20f9371817203d275dc3250646107c16584d11d753cde04f80a700064f142f7852f00160d4c78885eb0be24f62788c7470f4e1cc419182c30596081c779c3971e393b961038ec080172b0c001855100163b1c9a88ec48017029c2f7852f00064d740058f5302e205d41a78eb726e23d92005c00b1dba2b0c00193511db5002e1a980a70bd617c42f7852f1e2213140ba8ef30172002c191872d0e661edc3ca87430dba0f7c74680f4801700140058ee49e232b0c0018f111ea24d447a24f1186a6029c2f585f10bde14bc79b81711e224dc605c8f0e9e6f029c04f84e307be1d1c3d3873106460b0c16593949e232b0c001855102ee) (ReplayFast.packedGroup 6 0x3bda093c08100063b2c7938f1c81f3061c6744081824e020407c897d0d9103e60408de50e75020607c812700060204153821f089e096c995421f824e087c63881ff26d23c12638c3cb1d19020607c8127010231c49e2844f07963bba638c0f91d22049c63893691e9531c607c820118e13a461e58f0504163d2a638c127043f3cb41e5936881f3049c04086310c521a34347831b01f2184410f897d1e8e15746388e911df1087e07c821f1bcb4f149ea421f9da603e607c834f024e0204346868f0bd617bc30a85931a7503e6093821f278a03e44be93d498e317dc70a40f9878e0f3410f93c5069e0c6c0938081000618a43198e9f054e0934131845101f207f47568de503a231c2756cf3508523ab207cc31b1e423c7475582cb01f210a4370873506413a7e09393f9043e4f1409387099e2e0804789421f824e087c364ced30d923d1a10fc3cd024e087c7748f0a843f049c10f81cb0d7f4dfc1028ef8843f000c39d82a305520f1c050834f024e3cac0ec81d50306076c74f81ff1e0e3b8c01981c300be1aec35f87b70f4e1cb4384886f043e14bc9c54e9f824e3be47978ee7059600cc0dc805f0d761edc39686a9064200342148421016e3ab479881091d3d3cae9ad8f128e77049c39d8ebb9e02378e0ff8f2a8e774e04093cde31ece049c00182a326a20a5439d93c501024d4c7798c830bd63ad4111890b039e20d26f1c73b024e3aec39d8127278a378c9ea8127278a4fc41a7800309b6135c20f84dd0649378e09393c527aa02046f193931db94f761ce88c6a727131476a4de3824e1cec2f7852f0bd617c49e284c5069e0204348868d09e63a1c27193d9120a3c4239dc127278a1cec9a88de326563d1c9a9c2091e294cae1e58f3e9bc71cec6f18f4704123d9e093935127cd378e39d812726a20f347a2873b024e000c1538263079a4f140408de3190607447094f59885203d26f1c6330c520c6c228868d0d2213cc76b8eab09c610a46f1473b824e4f1439d93d49ddf3d2c9f28f1a9dab1a4434684e31ddd1cee1e68127278a1cec743d3931db91cee09393c501021a4434684f31c12138c9f841278e76049c00180810d221a3474384f31ece3d6476a4f6780060a8c14a8081041a3bcc2f589131d691cee39d81271e8e000c15182b5041a3bfa7accf0b1d1f138c704473b824e0f2c00182a3056a3cfc093800305460ad477f8127078e028400182a3056a08147478f4105961cec4374e8f8a5e14dc2f3860504460754791473b80060a8c15a80810e5e1ee439d838b073a3c549e58e8e83571ee439d4127824e000c0d58f671da50e4e03783928357049c1e68ed2824f06ac0938f591e023d2c02b8ed3000617ac7aa82051e2d3d660938ed30102000c79285eb00ae3d5410593e51ded1c0610587009eab01b40ea8f0f844a02a2093c1ab024e3d2c1e58ed29ddf13cc70441ab863606ac770cf251da5278603789e09d133bdc9e58e8883570c6c04086310c52049c78081ab1de61574748c5391c1d06ae04083c71e9a0b2c0d5886f0a5e14dc2f386051ea506ae39787b90e760e2c1ce820502573a449e58f16824f3b4c1e380810d221a3434784f3040e082c9ee8f0b1dee3b549e584e3077a3a24041c39d1af1020677080830102000c26d84d70256049c0d58ef3278a1a4434684f7086e082478d41ab80061a3434793eb0bd617bc7a5854905463d5430a412782560204001808309ae136c77086910d1a06ac7798ed31d0e049c346868f0c223c1479681bd0bee2bc2743c4d709b61a4431a86290d1a0a8c15384f7056a10ec13441ab8256020c040868d0d1e3a1c2f585ef0c2a157c2a381ab1d1b07fc7824e8780063d9a398c05d000a0c82227c68d0d1e4caa095c12b0102000c04184d709ba136c20f8ee1069e113c9e283251de625f41048f16889f04ac04080030106135c26e84db083e3b84398834f064904ae74380030102020c26b9353278a137426d841f1dc20d3c1928ef302563b8404180810006136c20f84d709ba3a1c1a783251de60b2c190872d0f6e1d0c1ec839d070e4f141048e8b129202b49bc43258bd617bc2f8852f06490e5e0378396864b0c9422783de9d0f3b8418d80831e4a3bcc1068f0e81073b84040868d0d1e0f241e68ef301063d2c7438f2d0c2225f42fb8f05037a2bc2743c0031dc202041e48f5901073b8404083cd1de6082404083cd1dc2020c74393c512fa3c5a743c081079a020c77087319de61b26101820d1df1020e7708083278a4fa478b40839dc202041e68ef3078a0f2431886290aba020c74386c90e624f2c77746c98d221a3c038839d077a317a041cee10102000c09480830d921cc49e58f1705460ad478a47319dc202041e68ef3041a3a22041cee101020f3477983c501051b2601782cb073a01dc36586c90f4e1ee439887451d194de602a80a89e4b18c43148f249dc3081c770536586b20f629a9c06f072e0b3c00f83930d1e02a405692baa68b4ddc0c0532b8bd617bc2a486149e4b17ac2f786050ab13a361a783211d1a0f62770c0811dc20f1403783970056076400183c509ae13740378397059e0b0c1c98399070a4de478c8f25069218b2770c20f1dc13c9600184db083e4d12770c08126563c9403693531dc14cae00183cd09ae137499593c527d617ac2f78f1b0be215249b28f230e5a))) (q (q (ReplayFast.packedGroup 6 0x154476f8eb31eba3d7c27084231be915469e293d5025a15242f585f10db90e2609d93c50aa1098e0018e6a8277020413180031cda01ac348813b27960764013813902d2044479e426b808a01ac3488f6284c7020499986350c5209ac13181250e2601ac348868f02764f2c0ec83bd004e04e40b4939f022203e47a083871d5e2f741288efe81030e2404093c51dca3b1a2a4c54927a10e26040870901024f141c493d48dab0cc422643898712020402a8003079a04b42f585ef0be2181429787011cda3d3476e8f4b1ea602bc165834d06461cb43db874307be0f6c273839b1e9e1b547a4470181024f149f1808107120f342f7852f0bd618142f8812d278a154405786dd840e4f1402a8ed71e463c6c1a682cb06461cb43db874307be0f6c273839b1e3e3c6436ac04706ea019a2a8c003040e399a1c4c3890aa23d321c4c081278a0e247af8ac31e390e2604093c5040e3a1c1c48f20825b0f2c9f54081825a020475d45519dba3d441c4c4971da9096e1e4855c83ab177c707412da702020604083891d8d02060408ed2825705044f94081825a3c047a680031cda1b54040809b0146027c34886310d1e2a647a9813b03964f2c0ec812b1dd6149c1de8015073a06ec0338a9d06d614547a441cd8086026c051809f0d221a3c12d412d9da6154404080a70bd617bc54c86d50136028c04f80030d2218d4314868d0d1e04b4135813b279607540ec83bd0446005407c873b02ca1b740e68e6500ce1c0477f41cd84a23a9475b8e831d4e07340a081bb052e256a36ec0f90dba04a44d1473b892e4fea12dc25b011d1c0608b83312755099624684f6839b3a943808e82825b020405385eb15321b5404d80a3013e1a4431a86310c521a3c0b9812d279607540ec852702ca088c00a82630216019c132810506d603e4740849714623d9477885151ead04b604081730daa0c6c09682811e6e05cc0e6412d8d1a1a442798ed7025a3a3c790470182820e744d446dd974a2e7c1c38b9a81071a3434884f31dae3a2c0968f2109c6020a36ac081014e3b820c3c11102c5060e1b8806681033b4c09d806d03b24f2c00186910c6a18a43478633077a060c1e683cb01023b347648ec71d96397c75e8e85030e0e741358ea308a209442148bd0810304ec0c183cb079a1a3c34893cb077a01b40ec81cb000618a431980811cda3d340958f511e96061c1ce84971d621144227c4291add060e03681d9003a3d542f54081827601b40ec808104c6061c2a880810c5218d41358f25013a1a3c34893cb077a01b40ec8183003a00540ea81db039618c422780b90daa125c07c82230bce019c2ac8c03273e0ddc12881671d363c0c7448145074e27b236acf5b1de23a541658039073a01e400693d70d95113e3478691077a4f84741839d1b05061e013801d0c6a18a4319810b04ca061c08142638006082c732425b876e0dac033421f850222020e6c0031cf6042c7a24187821a111a09dc13b040e0814780413b8e763c5a093c4971e8902ce3ca86d481030f347924003824e02040c38003089e25f2001c1270102061c00182a704c6093415182a9278a01bc0e6934702761c0409e80b3078e3b4410f41cd8006049c63881868103049c0c38003054e098c12d93c50102000c09382a700b23a5a040c12700060a8c04093af0dba3b040fe81d1039a3b0c6f185eb1d6a088c4144de39d723a8c34886290d1a18cc1e683cb1d9a114427993f51d9131c6153825b01023b1235fd3b5270e0ad41344187824e000c31a862905460a9c154824d030e01ac9999347027609a409e802701660ad40ec86bf043d061e09380030546020475e81ff271e3b0a093c187024e31c43848f0098e3049c0c38de28e134f14384444f878e113a0c3c187279e31c20c3c187024e113c638c1272701061e09380030142061c09d802703b21c269fc8708830f02041008ec2824f049c0c38ef30412061c6384e918bbe2bc2380c6911d391b76040935c843f3aac9d68ed6830f049c9e78ed3024f02040018691024e3b1c03593470276006c060818701024e747639385078e0f341e58f4d1ea23d2c1658e90824f087c09380810e021b7474f85eb0102000c02a93eb26f24bb47648225026d3a7e10f85eb024e020400186350c523c9402b92ed01f209ac99983888dbb17ac18d86dd1e491c06348868f00d601a40378e85077a4f7476546dd81024f1402a800326f24bb411281371dc9087e36e83cb0142081c10f46dd81020f341e583c7024e18a431986dd1d963d7c9998eb308a24f7a36ec701278a0f3405280a100063a7c999813b004e02cc0d8852f10de1ccc10387951e423aac36e8f589d3f1c049e280811dc91c0605080031d3e04ec01381d90e013a7e040838984163af2093c08100061a440938ec700d64d1c09d801b0182061c040939d1d8e4e149d783c7079a0f2c7a68f5107123d2a74ec06b268e04ec00d80c1030f3a740544127840e02040018691030e4f14760806b268e04ec060812726f23a760568168824f020476093331d5601ac001813b01823a7401893af078e0f341e581271e42087c1c4c3891d230d3c2148e8d80ba0c846f2d34b0d7531c604080031d8e3c5c0358f26830f000c0c38f250bd6015c7aa873b84163bda0c3c0a10416061a10fc08100063b247938f1a830f02040018ebd1e4e) (ReplayFast.packedGroup 6 0x23a753c393072e0b3c95d4ea59d4a3fe4107900486bb00d40e4835d00bd3a96101820120453a8e25d8168869300d41a483231bca0172750c043011d3a7e0b580c302653a762ec83be89eb1234277c4f50d2a13ba15bc229045a0adc7324e9b819204ca74bc0af008e4ae24c3c2cd088a261a74ac03b074e01e2747c17509b13a2e2a6854f0c793a2603481669d0f12fc34c4e8585b20b5c31e4e8385a60c4215cc2b90d313a0611c82449cff08b473ec6a3057d39ee1e480829cf30da419d4e7780a605c40544e75805e0d641d3805d277601da737c6c50e960f7a736c60b0d3139ae98582ae9cd30ad414f4e67a6ae4d22732c5d10d31398e1188e618ba607e272fc1752585397623783ef0e21396e27383d89caf0b141904de3817e040a638c17d00ee4d9c37a4ba585a60c520cbc02f0282065a561c3cd0bd92a661e48445067d261e1e4833892fb0e9c03b46afa5a21aba3e4c09b05451f1e9b787a48f8b00ac18947c3a67605f23e0c0f527a604ba3dfc2c506451eee2e187a68f734b2428e47b7859a0c523d7c4e702f91e9e345872505610b4e16982d10c791e7634d86768f2b015c96746d1816e1b423c9c55f25c5135600184d48f1b0d8496c45b78cf616da2d9c67b0b6516c633d85b0893b19f424e44998cfa126228dc6410a351476320851c880f190c203440b8c86102a204c6430811101632184048cc718fc33142838cfe0a0a24fc67d093d126e33e849a850f19fc14342858cfe0a12333c63f0ccd100e32184028efb4a644c3451f8c82147a28bc6410a2d146632085188e1f1ebc38747778f5e1df239fc7bf0f751ce63df873e8e071efc38146ed8f7e1bb2356c7a70d591b4e3d386d28d531edc35447278f6e1ce2392c7270e491c6e393871a8e0f1c9c38346f18e4e1bc23bac7770ee91da63bb87688eaf1ddc3ab47418eee1d02377c7770ddd1e2e3ce87928f131e743c447378f3a1cda3bfc79d0efd1ac63e486b08f0b1f243c6471d8f921e121f6c71d07d91dbe38e876e8ec31c743b0474b8e3a1d2a3b6c76d0f151dae3ca876a8ebf1e543af46f98f2a1be2355c7b90d551ca63dc87288dfb1ee437e468b8f8e1a2a3dec7c50d151eee3de868a8f4b1eec34547a38f861a2a3cfc7c10d15189e3d286268e9b1e8c31346b18f3e189a1f6c74d07d90036358800c8d5f1abc00646ad8d5a0032355c6ab00191aa6354800c8e7b19f49db473b8d364bd204ac069012902460348090835f01540d7439180de0e421cac06f072906ce02a81b2836301540d841b580aa06d20ebc06d03ad0cee02b833a8207014c081408f80d2023a046c0690119024e034809280cf0144033413580d604d2099c06b026504e60358138867b015c19e433f80ae0cfa19cc057067101ee1c2807a83b301b40ec472d80064dca384c65325ed1c0616a92c68dc7000c73f46dd800639ea36dc0031cf11b5e0018e768d7f000c73a4679800639ba2a8c0031cd10e8e0018e668743000c73243898006398a1a0c0031cc10c960018e5c84d7000c72f425d800639b20eac0031cf907362ea8698832f4efc02d41838d4a4a8209dc5d903e9049e32a866e819b17641db408380ae0d0203dc0810c6a18a403d93330d7d01ee34881272796059403d93c7274d01ee040807b265e4cc415380a70542049c99a82230bd6027c0ec801502e205d49e581db030604ec7a380830199060e00181cd1cb9020e040807b054e05d472c8082827718c4314855503061572093c13b274e020403d8e591c2602041538175024d04ee040807b1cb23b1403d80810276396415380a705423c542d78f470bd6088c64181cf16e504ee04082a702ea39640934083824e3b1203dc0830c5218d403d82690c6a041412341378e3a1cf2066c1d51c29020e131807b849a020434882b5054605d409d807b01064f2c99a816503b607340888e81146d020e04082b50546026c051809f04ba1a4431a86310d1e18cc13580830086019c088819702c60334016808f05e20eda041c081056a0a8c04d82290d1e07e203dc13b01020ad41518175013e1a4404193cb266a07640b281db002a073409b811126fa3a0436b86db0f6e1e9c36386e703b60c94742839d00f50c9605c812f272a0e1c03d41cd8006397c73084d51cc6396c05c8039028201d409781878d8e1edc371408381020ad4151817504d6020c10281d11d7a3cdc785408381020ad41518175014e1a443478ec11dee08347a38f250636061c1de8082830f020415a82a30d22061c0e6426b800639941028e668277020412e8ea90276020412e82b5054605d475193e11cae3a9410882950d2219e49e581651d06050409b89c5135e27b414483a307424aca09dc2051d5504de348868f07790206040870901023aec0409380825b02d407940818276020409b8f4d1e7a04949ce80031cda09ac02a80af02223a8405a81171e9e019c1a18edd278a3c5c27383890e2606bc2d780271de64ca409680a702de3d2c7a8842906490e26126827301e608c436b85f127d904de09d93c500aa020499986350c521a343478551057e099c09b81af036a07e41c48015004e14bc9c180ad00ce4ca408e82310686029c0b7836f0be201ac76d8f3f1e8a3c449ec4551810204ec02a826f035e009c994816f0c524ccc31983890136045c22580a7036a14bc348868d09e6)) (q (ReplayFast.packedGroup 6 0x13842d7891a924b041c83147c7910216a42d5c1530042027c08187c70b5611f44a947c78d3e254a2d5c09f0042040c0a985aa8f3719fc036806b050e3afc3e347698ba607da387c79b0f4516ae7778952893b1e8c3bf851682a7127444092c702a61c3c3f982950b56426497988430ed2073c4a4476980d201b4035905121f2052484845ab910216a4387449d8e1e054c440849d214216a684a8862893b054c0368881258e1fcc14684a10c7e19fc050806f00d617ac98689131292416482e85a9222a16ac3de8769093a127c47884b709be249282ec06b20ba426c0839124a0bb01ac034909720b94166146806900d64164998913d20ba042484d90978292441282cc06f00d201ac89c90590212425c0a49100a66318fc2d4c67f0b5216bc345871b050e08d4431530d91024b1c985c7f325e704a448952e383ee4b3e04b82309d83073c76085b28e1f4b1c38787f2a1431a5c034806d044607da7b3c67f05163d9a387c70f02a6027c15390a0a40304a448551038c720922858d0b11282171c41c50b18b76170441e50a1a0c6426634a93989e0715f42ba881e8f9b19fc7b3470fa58e027c14f870f0f9a01a40359063020e1c5e858911a8e1f054c25086970c7e4b1c440867f01e201a403682350c961c5c3e9828904ae1c3438787150e7e1c8c94a82af042207840fb87ca8e2f027c14f88810e2e3c0a831c06900d6412e82590989e074c2c7814717851a192c11a80f10e2d054e96387f31102054c084810f25e6244a0a9c153122541563259330a097412c850814520c53c0e44092c70fbe0a34429864b046a03c404f8069053e223414b92cf04ae412c14287150e19054e04f80210206054c76b92c711023c0c14f886320aa425614b88a0a0ab03c4881812900d201ac84a905502924b3c45051038c9608d431f867f0fb21f4c1f384a505120a5c12b870d0e2a1e8439f92950b5a1fa2781cf0321571a9427b5099a15643f2847c29524013c0e04f80210206054c76b92c71102423c78187f302524c34492508f8f9a4b8c094908e9e07027c01081031dae03c413c8f02a11f01a4035908f21313c0e7819102a5e704a4034806b21f6414c0a49092a207192c11a92f322061f8a979c23525e6192c3ec84632663095c332932b8d721ed2979c64b046a440e146871782520a149798716a11f440c0a4905a82a7027c153815291231d5c3d9929a90ab04a43e382848ddf170442d4153912201bc04081070d320afc2dc80e92616041c067863f258e220433f908f0f9a2134423828d095204a41f387bd0dde1da40a9849b02f213142788854a11f18fc33f80f1046a192c84787d90fa61294144829725e61e7a847d08f11414c2e08392c710a64cac3ef489191224c2a995d08f11194c2e08392c710c61fcc84788a10d4a2492448c107258e220403580e911221f3442688530252118c8818179261a211a448c91309ba4c2c3f98129261a2244900530d814201bc036806b0d4623c42f58463227a44e488b85af12914c2e84787d908c6480297dc02f1d2701749dd8e92a5ef23742318904a5eb239c231891aa59f0a2496752e3909a118c42a48919112118c44852d980d201ac25d8164a40301b4035912124020a0491852cf8c9608d414b930ca58f01a403580e102c14b0e35b8404a57319543395299812e08b2764cec90f3d3bc67788402a1831dec39f86210a3142ae84a814920a9412e09f81412095423e03490ab211e42c683b814122b142ae035911b211f0a5c440507fa16244840a2907e831b06340d8508d80960242845caab152e0b9454450238c3618942164ff981fe0fbc20a844b089a0f2473c4f678b82073c3d2936f05053d960c981950c790b4616883ef062e163c18846a9830a1aa273cc2cd1cf13d8e072824a9ebf02b40f780909ebb05b40994f4b87960cfa221d2a50cc50b661fa844305b218f2465c0531e95228e7ae88a305ce232a7aec2e905c622c27adc63f1eaf4a6c14793909eab0a3c10d92b28f231e442d94f538bfa1ad43d84f51a15616bc8604f4d88d61d843624f4b80ae11227a4c02f073a01da7a3c49707153d1602e8f0907b53d0632192b29e7f03249944f378d561af279ac09d0bd505ae29585d50bae0252061c16b0186040a798c4371e5f0f2419f4f0187863c02796d08d211e10dc8454f2b8982022c0b44f27891e4b82792c4b709ed3c8e4d58291184d3c863bf8f1f89f2146278ec3e508aa101278dc4f9266d3c6634f86989e2f12dc34c4f15896e3ab2789c4b708293c4632b85971e171a6c3384f07818204ca782c6290d313c0e14a82be9e030b5419d4ef98d361a6218cc5cf0c290c3e187801706313bde02583b1059e0c42779c6390a553bc63ab87bc9ddf195497d4eeb894613a2774c7510ef6145c31284029dcf16642924ee584f2092a771c65d04cd3b861808edf87de106276ec30108393b6e35084f69daf0fbc20b4ed5860e14aa768c6a10d313b3637787bc9d9714140164ec98ea61012763c6a30d311dce3b887730ea23b163d684050c3a1992761c5050a0600b2760c7850f493af6231840305be0f0224fc4a5093d3aee9d282b09d7303b41244eb784f20b0275ac11502c53ace9c886608f231eb43c84eb18f5a1992757c4fb0b6d3ab63528698893f0f9c24f4eab859a0d9c19c474d8a761e243a64ea98096) (q (ReplayFast.packedGroup 6 0x4cc60db81b91ffd4c3602b805307de1132945c0a50146195426c52858bd6156a8fac0a50146135a8f9d28523e647ac29991f4a50b4a2c941853525094a2e29b853925154c2e922853924a94bd602b9244a00706dc80152f384a24592965c4bf09820c42949cfc7036e3fda8c6c1bd03724632926c5d724033bcc12251bd80aa014c11c8268a2a314042ac513d80ae014480581b9233544e602b8051201606f490b41878d821ccc1a78730816f051424b897d030e02da897c2c5068e0c82895ca1108ba288a894c3d90017002c3a35127a5960cea88bc3cb0675444e04e85eea2230b3c1c840b7816e05140974613a64606ba307c60f0d26184a887c0b9027e1f02882c0ab00cd1d9e3c58766a1ab0fbc32e863c90cf172443350c387e20c4a75fc2e7126b13ec28b4903897613ca47dc26f2629219e172857b0a2d216e1738ee890b31a5c0b2816300920242426c5011d7d037e11e80df0491212e2ef84fd0b6121262ec808b03ed121617a8305005907b62e5828f0332085c0f640958096025215ec82704f205548628935220a1a7c433885911f6215c15e84f90b8601a4036851703f21764122884b0c5e0b9417486731092121442642bd82aa431449a910510ce23ec42b85c310b2216c34f877b0f3209e404f82a7057a08442fe48fba1fa0552433c93f02aa43f40d3827902aa24d488881550ed202842f4827910ce431449a9105004606bc0a9809f004a01b432a8083054e443c33488fb1292240c2ef91be91f743548f191dd23be177c21288fa920701ac14091d51206430c212910ca21f01b403591bd221e0a048f051118ed21a7c439867309221682882c769129d24d60aa8769126a43f42cf4935a18a008c0d781550ed209e449a885d103e441449c4935a18a05543b48279126a2064050881b0bd2177c92b4935a18a05543b48279014201bc0369111240a49342f489350b5e495a888d0c502aa1da413c80a10bd2008c0d7910524ae216e2ef885aa20b069c8ec50db927a15b441150c5a18a157c0aa876904f2441440f89390ae215cc4a590db1175441686291052213160c2b48818a20b4314413855f04f216142b6893d116a436e24892bea18b05543b490c50ca6253c4a98583104d43162af81550ed209e443990c51296207c2be90fd125943160aa90c50aea160c87e8814a18b09e42af887302aa208c2bc90fd1261427e32988738d3e19c2433c15504f23b9407490fd10e621a40378069004a004403681f90bb2219c18b887710da0ba41c3923aa11f0b7c20c507fa1b64704128921482ab05544404ebf8b1e14920aacebf02aa254a82dc8d10a4d41660f3906e9e2b066428f4ebf84f21a7c75f491b8ca619c2478c023035d1fce03780690baa0ef23cdc475257105560aa88628d5f1abc09641e5897244120aac15320b209e44218155258e23c43f9879b03ca3c5448241e58c7e01a4036802300d612a40948235051619fc8889053218a0794345871b050a09440d7910a8f37210c13c92c70fe608d4145806900d616e448d84a902521e6c82981e3220d246e0aa88f1120a1a5c349848309ed23c64218279258e1fcc48d88f1039e170411a828b00d201b4259879b20de05048a8491b82aa246c35282791d7f027c492c2a7057d239e312824b019e1022468c6390489189e31388b78eae100a428c4b11d611c462e7869882ab055438847e9870e4a4a388d2c70fe51bbe26083bc853b1734492415590860a2c31f867f04f2054c2578ebf053a1bbc426868b0f4a1bc43b1885302521cf442883ef02aa01a4036806b08e2416c88b81e322110556257845308ce2124388884b00e60554067811c853b09e44218ebf0c7e12bc145867f053a172c3d287630d161c6c11a813d09ba2344473890b0fd21cf414288fb08e2423c23388b691cf0a2c2e58235039e4bcc3cd48d18516172c47381cf0f3604a446e429d8c9612bc26e828b0c7e19fc83f873f0f561994233845d116e08d4257829d1ecd22de229813d00d201ac97a88fb116e0fbc3f4871111a2414a83fc06f00d216e42e685c1124a24cc47384bd060e0efa75fc4af10860a2c31f867f04f2118c84f8ebf0c9619943d5873f0b9624ca75fc463095e18fc034806b0dde215c39f8ebf0f56033c332866720fe19242bd885108f6212284fc06d08c612bc09e828b0c7e19fc034806b213e444c893929b0f561cfc2e087e922220794829512780da216c0e792050b0615c442e8859224b173c88ac5010a4d444e4318023035e0a2c31f867f00d64a6c3d5873f0b8242c42c589350fd2069c885509f895e118c145863f0cfe427c39f87ab25361fe284fc5c11035424e0948284a093427c8498141209144162e890628ee71dcc27448398b7e20e2880c4b50952231a87ec06900da43e62eb81f88ed301a403682230ed1428634b81f6a13701a40359097897e03b40b350958cb21b52848c4b708da3b5a468c07311a13ac6758879ea0c701bc03483bc9ddf18fc777505d89f6146282cc09f00de0a9c0404eefa7223b162c186628fd348043f44ebf895618fc23187bd0f3e1d5c76249258b8223423e3c387093116ae1f3840482a716ac3e38153258e2204010809f02060a7c75f892504fa1fba29fc53f0c793afe4a980a1013e11f495c869d0d36135c2f5930b00de01b40359113224e44a489590fd225e) (ReplayFast.packedGroup 6 0x226c4914f6980ae014408a900a9e5b3cb47b44f7b80ae015499b91e89ed30d848d648f786c20d8c93f419d913623dc0ce805700a23e1402a90a71e5a428a0cec8f700ae01447c2836121723e0c02a90a70686007c0078483062a06748514f2d8372204247bc34f11ed0676285819c81a7050406948f791ee01447bf8f2180a201547bd8099041a082c0ff8f8b1f024f347be4189831606243584e698d6e198244dc4dd000d223e27d85bd0a3120c631b862b08991bf68018fe48dbb1fb40bc889a8db3169c2d285010a55156e04c86090b4e175c11645578ab618ac2ab4433897a3b5a0cec0330339001e1a1805700aa014400f800f111e001c80591d106c24de49218433215e104418a850b033744f48cd80330dca06140cd4433800e02ce0298051019e0462003c88f00ae014c00386d921e9001e003888f0866029405180570166136485d40d3805e01dc365937526b2016c0d180f28167001c1a18831111e3c84069849307f2028c02b801b016a1b648b680b3027a04fc09991348167015402b91eb0062035405986c10dca46ba36cc00726fd10e621c90ff028a419221cc149027e415a069c361014a028c0694433800e02940518f2106c20454069c4d9207d001e20f8f2106b2223c1a1805700aa014c00f800f1ed210cc003831501a510ce029805108e2046a003c007083e0d6402b805500a6034e7c190f123ca02d407a92d10d821b948d54007883e0d8c1b0805700aa014c00391ed21ee42f405a80f525a21b0437291b0800f107c36e805700aa014c7bc800721ae452c8538031016a03d436c933901a509661d9869881a7014c02b805521ae02d4051801b01a604f409f81332219001e290850b00ae014c0038f2d21a200c40cec18503721b940cdc6bd0dfa0672003c50b083e015c7c381db000e1b948d790a3087210cc9b5863d231e3e7c05182591cd1001e02b86bb0d7a4d5c37e80f501ee000400380b52146068c0cd4f878132015c7c386bb0dca428c9b5918f04520ad47cfc20b23493e1e02b801d26ae03d405a820503ae42a27bcc05300a2046a7b4cf2106b20d8c1b0888f068620c402b801f001e045493f926d1ef20c547b483129ef3015c02a91e9003a142c8d681b900661b940c286bd0dfa066c0ed820503ae48427b4d30d060e19642d14f21911e014402b91f5206924de2ec808b0781223e1eb894d014a028c44784d7208522b600f800f0ba2173c189488f869e223c30180a50146015402884d71fc60834822488f868a0d3c028888f23ea40aa447c34f07a20d0c456888f126d3c56051801b256204ca447c8310926107c00f800f0622223c36e805300a247d48088fcd1f3e04547c3803d016a03d436c93670d32028c028801b09820ecc0998f79115201da49bc34b126d22b61a586dd115a24de8fa903e8dbb0294051805109ae1b72456c343111e3c52454c8a91ed605147d148a9829204fc7b4488f803e003c2e88523062520c69ae8831115a19b4454888f091224da78ac40f0d3124de1a1809900ae0154028801f001e24dc80591d126f20c542cb9373046244e249bc34301320154028801f001e0d3c1a28fd720120c542cb937304624a4a447c3430cda015c028801f001e122423e88f3111e16442cb8936911f2044447809900ae014448e8231043a3fdc1a79216926f245c18a831f11f34de480548f780ae01447c4834d1f0923a626c8fbc9173015c02980511f420d347cd48b180ae01447df834d1f6d22b6454904326ba0294051847d09b122a6460849126b920c613d935d09121a7c9ae88310ce2194c945904311524bd402a928323ad22a624888b2914f00d402e82ed0e521af2418d35d0922230441885970b1a4e04067935d08fa229c45488df07ae23a2454d35d08a624dc1eb92ee914f0d649be4831a6ba12449c2801f001e0c5405280a300ae014423e88310b2222e4474892b05ce134c815834f24dd20ce2e58f1490634d7423e9381019e12449c288ad08a620c4458892711ee4e0c4714831a7024d7423e80cf0d3e12449c288ad0abe114c41888a7117222a445984ab20460f942028803105a1d542e581991e4120c69c0935d08fa033c34f8491270a22b400f800f062a157c02b80511066239446c88e9063e408c4058831033246ac1ac8fc890671a7c9ae8453126e12ac173840b0eaa1d3c3bf8759204623e427c85170b9620cc48ac3e5262d23e647c88370b962452811c223058124569ae845305ce029405180510a2e408c1a784d3205522b69ae8453115a237c48a891d08fa0b9c2c892ef91e6245c1f2931725de101a9c2c01f001e4d749c08491062a033c2af845300a24e1445688df122a11f417385c311e60f9420387550e9e1dfc3ac851720460d3c804538589220f5c4604937923a24dc47e938389560f9498b92ef1e394e06028805302314dfe05280a309b14df602b8051068a402a7c1c0571f060d3c1ac90b69f07015c0288f85068a3e0a9bcc34f06b248e2941c53724a509d632b827510e5410e02b805120864a0c1b19034a0870d3c1a69042a4fb175c34c503f80ae014481f834f24f94dce2cd859710060f5c40e536987ca100a9aec05300a209f4090535b8cae09c48de5353843a0aca1a4c2c50691222e445821d11f94d4602b805500a23f7499dd17b0386471299bc05700aa01441a583611fb9))))) (q (q (q (ReplayFast.packedGroup 6 0xa443598666807b02d405280511f720b2c7d7803d030a003439a935f064e4f6c7e0400780b6228c35686e5033a230c2ad834300a223947b588b105c223a400383d7085223f4456891d83fe0ae47d948e98dca016c02880a5014623cc21488e8922f0d0c00f800f07320f441e9831311e624742c5831f122d2396129892281e700dc05a80f3031513b624184ec9187007c052839681e71b2c9ac80f5063a03ca408c05100aa07fc7d846af800600dc12986ae8ab7028c9bd8080833b0144372855b00b606740ff88108ab71b9435688a306863e64336855b0db2016c02886e51f321814461820d1021230e1a2902e902301540288f7a8fbb1d4420147c3868639b2276cf8709da1a62356c003019e3de2079c037016a062c36593590d5a06a407946e5869e016a170c01f001e0ecc1704439a4aa492c2d79202823f014c08f407583ce01d20f8c21b051e0aca05bc35906c649c202dc0b70006015c02a805b22ba452c3e1915508721b940f887dd06c645bc8a281b90132003c047805700a21afc15c880709760f4440847dd8dca07c402b80510d7e0d8c8b782b907661f72372c05700a21afc04c800f011a0244260836322de0ae4304822c8873015c018906508721b94365807503b6026447246e580ae0154372914a8fbb0d648b3443980ae04f421c801b014604ca372d3750dca45123e1c05b00ae01540ff914a80b7230c3e180b7000600c4129817d0dee4dd402d47c39146094c05b836306c20d643ee88c3000600c41a18e73016a1f0a129c4dd04a539ce02b80510d7e014c00f800f21e243cc87b866d259639b2738c4bf06211f764618003019e014c028811b08a602dc1ac83630fc2120c23b848f0fae1f6c3f683e50c9219843d58751080612943ee4e658cda39b2472c2790451230e00d813d0146000c05b835906c604cc46142e1881e0c4202dc2e100b5230e09f813d00ae014435f809900aa003c21c910d223e44c489b808f07660ed415c81ff22311f8612987e0914702cc00146d3841a081490942e19f7a015c9a881a18372463a05bc05700a2000c05b8fb705c21374028805700a63e6c05a80f526b21bdc0d042e180a2015c0298f9b000602dc7db80b501ea4d6437b8253034305f409e814903423dd2129c4e3000d0686028805704a606847f6425380a2015c02a82051fb9068604c800f011a015402b80511fba07bc0ff8ffc8317052403b40b780a2015c0298f9b083e02dc8198423206a029405184da81ab007c00784b71f1502de229805100ae3e7c0018343014a028c04c801f0036003c241818b01aa13ac25c84bb206a04cc1888391011e3eb481290311eea00fc05b418b80063e7c24181a11f3e1a94028805700aa3f7404c81ff04623ff206ac00300a2015c7cf8fb70d7e0d0c04c800f09e61a642628f87204a035409e81491eea023c2ec808c81ab000c01f805100ae014c7cd8f9f09ba02d402a8fdd1ce639c40be86f70da64d6406a812d07ca0b841278253085a1d6c3d0818b0d59068602880570d7e1a840d084b91cc91abe0a48c708343014402b80531f3602d402a8fdd0686007c0078311204a3e6401f88a30b16239446688c3100e068417081a70d5d239617188e5034a202a7d1c63708353e862e08eb09f3f014402b8fb71f3e138c4914f9f80ae014420f80a50146136481a4f9980ae01447cc902506ae40da7ccc34d1e430d14816419d868a3fea001cf210006015c028819d20163e261a290089f0b015c02a86590ab13e0e0298051068a3e62451c34311450676001819d022a3e0a7bfcfdd1ef70d147ed4f2186b23c8203cc1e700f13c861a78003033a015c91c8115216d000e001819d022a3c82736c55b05730ae47368f689e433dec0018051069e0d347908f889ef7000c7bd805700a23e141b190bd00aa015c85381ff0416083485690b3217e0ad43028f689ef7000c08a819c9e5b073c94a49018d6e199a0cdc4c71201000e0ce805700a2000c2088f7f069e42ba001c003033601440ce8053069e3e542148fb509c6248c23b89008337014402b819b2015226e324866481a702e4069419d8006131402b84ef113606747bd836122d6138c796489b898a13bc44d48cb885206f4406488b9116203244dc34f06961314465805300a23eec7ce84e3085223ca0cec4c51196015c02980511f6e40cc2738f9b084623ca001cf9f069e067444d80031f3e3e8c1b0805706860d647d0926c9f7f19747fc47ff903a086c3ff4fbd842206f49a84fa38d4a1a847d1834f00ae3da41b092249f470d3c7bd81bd10493e7e001889b033a0d0c02b80511f3e40cc7bd8355204a3f247d086a50d423da47d18ffc9f3f01441a1834b068a40a47cf84f700aa01447f086a50d423da40ff8ffe9f4706dc4124fa189ee3e7e00f800f08263e2e25c831091c7174c34c41cd80a2238c2a840038006067402881cd022a40427b4c099046107360ce889b00063da41a1805109d613b41a281150906098c0e690089efb4cf41d148e3814a0154028801f072e1b5e03d86d69147228c46182e511c53da60018f69033916ae25285aa8007000c44d819d0686015c7be84eb09da045424181cd26f1066e00f800f06860c54285805700aa0d3c0cd91d09f0f007c00783150baa0c427c0c34f22b93df602b834f022a49120e6c01f001e0c540e683109137) (ReplayFast.packedGroup 6 0x28b42e589848a13196c284863ca2df01248b6c0ad011945ae4e284a3138d3ace31f8eb2a2cf4bac332515385be110a8a2c57d12d944f69528660a273173c280858b0a4944de2de85c1130142ce2de90b2a23f447c25684af13e144d689a8cb5096a271a89ac4ad095e26fa898c4b512c5447e6c284b51445446688c8d8f096a28aa88cc4ad095e27e288bc2172565428e2e790a2a21b36f42538d6ca20b16fc2de8d62863b174c18e50ffa1fe128c25489fea1ff36dc25789fc888716f42218934a1ef172c39f48b7926a1e0645b87809bcf0f946f350f1896643c287ac1af0ab943ce282852a8a1f143c95450f1894a12ac50c50d7894a12c46c150d18eee1c8a85fc2e91dd142f60cc92a69af3129425884ab1af142ee25284ab1c1142e634d859d0ced42de2318c04a167170459750af8b3a124433b50ad8452183a854c4ab13353b2e296852706163b2a093c47d024d3bc63218ef0a14f197407f844a82af01c40ab49438af6250a851c69b0b2e1832832c45908c637aa82bc5bd20ad36466c885cb0b922d4a6c8cb7f0b9a364282bc5c10b7e2d3a822c3e308111d0603987bd0e820eb2821c52b0a4e16641884d6b9ad6410c4f484ad13fd410e25784b51ac135ae25884ab096627ba504ca09096a35aa81fccaf096a2702819c1790f4d40be10881f4a05716fc811c5bd196d40260db82aea00716fc2de8d849fff16fc2de89f09ff314042c585269fcb0f1c3084fe38cb2154a7edc379008e0e027e6c459141d3f0633d84fb0b7a146696485189f7f161c2b78ad69f7b04a44ef4fbb814e0a927dcc5750aee354a7dbc2971e3d230600188c093db19244f64ebd88c63af43334f9f824a059248bc2ff122d3e769e186649d5f16f47574f998afa2bb27c9c2df122d3e3e32586629d7b13043d587511d793e3632c84469ef719ec27e86470f423dea7c5c7570f01127e955849e832b06542934f8785fe21327c1c4591d613dee3d586629ef31cfc3d586669eeb194c2a94d1da2a6138c90d473588ba119c68e43f787ee18f2372c6e50e693dae35084f29ebb118c2054887910e048200ec01d03b13c8e17392e89e3f3aec94d4f1d861614aa78ac59905fe0df218ec22306393afe18583c09d43170c3454e738f561982698c46108c611546984e6d8b7616f45174e658b7616f46e649ed88ba3ac215cc1cd057110c62388fbe881f19242184079851a103a01cc03900f1250e2de8ebe926f1a8430a491f805e4ef248ec16f0265062e01b818a922f130449b48fd8d46408a425c5bb109523de2558f1c8a8704e40149347014e0e5c0b68080839b01440e6805503fe0e82065c16f019506162a181848f371a743cd48398b9a20e2479c0e111f523a633f888091cb010c882413582de04d246fc3c9086e3aaa461c47b089122e62b381990b963c7a458c5c30a2d22b631c855891531aec02e48a3816a00c407a933f00b9221e6f18122907f3c8c144828d13812046144828d13851f8625287e09017202c40885c50b863642408c80b1c7217246ce480b8b7616fc2de8d92886311641f284308fc312cc25889ec8fbb12dc20b46af8aee1aba3e1c34f016d1e4e32d85010aa51b9637287928f1b02bc11847358dca1e3482046e5869e23da363c65d088a09a2359c6af1a8e160c54646af8b0a160456e46ad85d20b9c54346a986c2139c1ef466d81563a822adc97713020ba44bc44ed82de3c1a207c4a926310b4e31e82d3064f1424016431d8d461842170c547222d032e065932883434cec0de81a084a71a6c0f5c27d0ce106a625d86a111c506760b882a4830b18ac318863702974c8c0d840f38096023206ac5c90a2d016e02d88df08ba236202dc46308b223ca001c05b000603541a7805300a20d2c7ce40d580a60144001805b01aa0d3c7c640d581aa239203ac14900e9035602d88a3000603cc37288b90cda0d0c06a805300a20c940a587c31f25052e028805300aa07fc7c740f3869e3e0a01ec4bd0835006e25283e70805001e3d584a507ce1f72001c6ad000602d4451805b06860154028801f001e1b940ce88c30ab6001c038803700361a5c34a80d5081e0c4478a8399098222a43f080771f623ee47d786c705961aa200dc00300b61ab445186e511860674003801b00e2156c1a180511cca00f42418471122e1abc4088fb2807b007c00783111f0e0ef200dc34d00aa01444588fe5207a0e74079400780b6000c45186ad0dca0674461834d0ab60d0c02a8051000e3ec47b68fe504a60b84336801b1cda3f5200dc05100aa3ec405a801b007a03d49ac82010dee3f640be813d027e3d747d2403d86860b840288055014a028c20f84291fc613b426c400791461ab4372819d1186156c1a18051000e120c06a8f87007a2474458403d80b6000c05a86ad08a60674461834d000e11dc2478343003e003c2418311007a109c215831d1f0e035426e82df041607fc106820502961b8437d812d02fa068c0d4800d01a2202a0a5c05b073213741a688a30ab6000c3a583dd030a23b40a585bb1285052e06785fd0f321c0c3a892e90d12052c0f587ed1e5620fa0c2c6610f561ec43da87510d6a1c942fe86870d0a0abc2018ead110d00f626e88ff030a03d2003c05b00061ab437288c3069a114c05a8007083e11f401e825301ea247c0c2d35904161bdc0ff818102fa)) (q (ReplayFast.packedGroup 6 0x4edc85d482d9ca6073c64c413182624f04416540f869a0d8c80543f78cba0fdaa06c5270c72140c282824901b600b2992d08d0132506a416c131009601a42e7882d28364c949f3c2f927324ed611d823d00594c96846809b2226184434a92e726524f9a758c63f261a3ac28acc23f22b139c63018e710d313dee31f8f7aa4975034a075159848200b2738d325010104c6025806902623bdc167924b014a50626f9c57115d9200e27391588263012c0458e7100fe01a42e7941303ea37cc25f82fb01c64c049da86990c16149c31b8505082e3b4419e941d0262000c4014131826213441e7541d867a507426283cf033604c601680a90262058aa0ec33d118200b426883cf24a602a40988eb4a76b02049da81629be7173ca0981f50096022c47283110056140c0d885270abe1b5c768808b05be3d746f95413803a012c034941328370beca0cc0e32829505e2df8cb4a82b037c124823b0059504e025808b0622504601581d89abf12ac6af540d838606dc7eb531b852e0a2478f521d81da092a738c5cf243a07d430286070a4e18c42818e710d3148762e785ef03b2029c1e3802b032a0a8c04083110c063a1a488c5990a4d066e491819b122122f680988b3a43a06f48ec4803900622cc2b888bc9da312ec7684f5da8224c6c7ae53af995a33041718cd2a63b197498e4df3a81a1eac3a88df3003634a46b683d11b9137ce70493af1b0534c6070824a99a337cc5f64ca3994632ac668846119e1328e698846508c6328aa08cd5b1bc21184718531b88ca118c69f40079a1233fc6568cd319d2001c98d540fa38246347fb540d8cce5026a048e30a81712fc0b45405a80a47040e08ff69d3b130474e54099b4e0f446ad4e2595a6069c71254078b8a3acaa02c1bf03923f5a428c63f08b22142777c5c51ddd500e04581f8a8030b3c295510da1ae44326d7c6a11a5f12ec27b401f801e007c0288057062e0dea1bfc00f003e014402b831706fd3496692846508b234ba692cd2508be36ba9ffcc9d08be330a9fec2e727554e1e1f384a5270d4fee061811a90cf13ec43353f98c96307a416c003105916de0e583850b6d4fde04d82a4a33b461c8d185af23394fd6166833ca7e313ec2d849e1878e27829f7c57b0afa15d45484cd587ce0f9466a53ed891a3b6a9d4c4731db50f769d483dca7d70f9c252812527d3126c26284eea7cf03840b15387a70e1e92203c0cf080d122e329848aa6430b9c2bb88b689171a742459320a7cb027426d4db387ce0fa46d953e3897e105a3b3c767253d4f8616f837ea7bf33e41478b84a7bb17045c24dab88ba36aa4f6c63f13d94f6e35192ed05814f5e2538d88a7ab196431e83278a0e0c9a9e9c5d105fa0eda85ec64b21794f462be8ad4a79f0bdc20d50bd89f616f485e53cd88ba118c5ad53cb85be1072952c5bd25492b062be8ac0a78f11bc76b50bd8afa42f29e1c57d149d4efe1988378a77b4ea41ec505d8332417433353bb8b9616f45b052a58cc24176952905ca17742ec6e45373a6e638ba9dbc4ab094636f29d7c3d11a751cee32a84790e7546be10e91aea75b11e433a51af8af217f25c0d1af0b7617042de8b808b6713ec2d953ab8cf64b2449a4e118cfa19ec70853a789fa193c2ef853b834e14ea9d2c2fd2449415e1e284d29b231d9c2d84b2ba0ae364253dcb2b033229ea9cfce8501053f063208fc0a73b0874591539981c209229cac27927354e4e2e78526a71f0f141c943f587ea18f29c5c751080a033c124470f84361c3a9c3c76309354e16656828f168d4e0e075824884ff124413f92be99530f541e88ca8a7031214292537f84ee19d299dd33b19d14df610d85fc8f2f0c14294471d8e3a1e5a9bdc4b11b154dce2ef8e26a6d719ec72952e985c64ba27f1c5011fc54d7e09281629dcf173c773535d86620e029a8c5010a513f8e1988fe2a68f19247c14db78b9e14b26bccd791b6d4cfe2e78ff8a67b4cf42e685bf16c14cf66b385c116914cee1f3929ea673005401583109b6f36dc6afc4ad0946357a6dbcd61094e36da99bcd0b095a3482901c67b24054c6698c85bf0b822d3298ccd890b9a2dda3c8c7910cc53afe325864717cd021e26085d5010e3afa7aecdc908ce34a26f9cc0d08c22f2a480c901080d34c66988cc69b8f085c1574d3188ce3272695cbe308ca2f0a39acd2b1a621cd498c4da989563d72695cda91a5637ca6d4cda91b8e117c6904d2b88b211946954df39a7a115c6f953199b66116c693530d8c96191c60c52f58c7e3ac2975c0ed25d54bbe056822ca5d712fc965c41b255718ec12452a98c6e14aa949c09d09a5458e26f84e722c54a2e8b084e324c93a260358e88a50705a4055811aa4ff192c3248bb0a4e30274116526f8cfa19ec673526d895a128c5e9524b860e44426a8cd510b7e49162e08b589aa32e3c2e68da0972735442e085bb17252e365c685bf0b8216ec5aa52398b8216ec5835225897e038c243841ca437173c77c521787960ce27c3c5d51f0d48465ff84a717a9480e33e8e12a3d7124495e4d9d8e7e1c841594d519ca2171c5c74b8d9aa236742e68b8ca3d312bc25689f2a3630b3c1ca4d518b8a171c5a94d439aa215d42c08d429aa338e42bd8d50a35f46bc2e385c316fd46be71c85cb171946b6024808ca35712b42518d7ca34b12bc2518a1ca31f) (q (ReplayFast.packedGroup 6 0x51471954778baa14b2a3ac4bf083543ee0a48e32a0c3193c0d3942aa0a712f420e4e498c8612cc39f4e33a0c204fc8294145828a43ea571cae31c922b74577856115c92b8e7198ae315b615a456b4ae38ac615d45714e338ae215f42c18e329c93392471f856d1c6939262b385791c9151ce2bf8e3e91e323c4054547183920182a37c57d12d151b605c812ea06b40d424b9030a8d70f1488854698cbe169a135c54304d50c8e1658322a8cf00bc02e54658b8e170c59e54638c9619245df40c7818e040aa2ec01328b9518611a8284a8bf174479a545d80520c4a945c69d09ed458e8b1928aa8b7266c4b181a714495166280858d0a4d0f0e1e182d50105515e77685ec830b06142954e5b8696396aa2ac69303e903fe07f8120a8a703a41254eeb898e3baaa28c6b71135513e3d4889a88eb1a7423a53ad8caa4eb2a26d3b5005a035c123544b84e23c2a283c507066a1562a24c0e9090e1062a23c3c50721112e31d862f089551160709282a8870a3439f542984da3a027bcc78b28511c6631f84b505223de224dc719093522ce02c94051165510629c8535248d2a7e2e28a9ea87f16ec2df8aa0a2af4c8c0d9512f884a44ba8aac2cb06414326270817c88030b141a3840105d510be8ab9155085243221f5c0b507d610baa1ed2370a7248b2a1dc1290e7950e611a8254a86f0f94216543582f64dde9bb805ca8670c0477352c9a59203528b3c4ab08c6459aa18c2330d6150be79b805ea58712cc1f292c30cc150b62148186a85708d414b8254a85316cc0e581f4909b173c180884c9d4f0e4c2e88ea69ecb3d940ec4075806e01d223ac65508e93a760458e9ca7e316f49f845b38b7a16ca9e9c4bd27a54e263528902a1ff43c487f4f1d8bb23c7249ac5bd12693b562ea8ed4a53b175ca1043bb8cae4a721dcc3bb0d2e0ee2746c3592711061e0c3834f25a203d400480011d1943de32090f6a84f0cc423d8380a18319048605303824a4c0aa0dc4a70f3d501e283833888eb11d433753b1843a4aca974c4b125d14d060268310a66f120c3ee4ebb9d76198a993c569280d13a60bc84af09d1429e2f7860c9ff3029c2f543bf80d201bc1df4ee3820209a21fbd15907ed3b4e07f90a70c763b8a668c0ab01212f0e28182fb0a491bbe25284b1118d148629685270a060c420cac3e7081104c699b84ab0962344200ecbc319a1001e2e781310d92001c7fc81f9031a00742e781fb098207e40ca86ef264e182c30280a725620a8c769401d8262173c00381f921fa506c29093b1003a4f02290c131000e506c2e784bf268214841a093fea84b16fca11c4ad13d90e561ca8080a84314142934195832a07629d7d3af1a11507e8e681b9200d4ec62e781f928364ec40ca93fea763173c0fc806d03f61484305834127621a62a0ec5050681506e2e781f90a5614140ec43f58cba0fd2a0cd1130c214ffe0ec81f883d3073c0f45205a7fe11642328c9ea103468484081e32409504e033811aa8130c7c702540183ba0aba9e0c30d28354ede17d83f108354e562e685c118b54e362e685c119754d069e093408683173c1a05059a3f241648c34007800e04c407081688db701bc36d4a6994d212c4535534f812e08a29a0c5270a5a18e49c18310a64f173c1cb839305f20f022b7c5870ade2b9a0b0c58b0c29001e0b086c90b9e3fe400384bf09763d72003c6950976130430a855f240612fc250800682c304c43648229013603840b04007800e3544a04863f1ef24b9e1478289164105860b08f3f04913df6889822898830274114497d807625f236dc2cf00591b2613c8d3089ab1354620846518c9135623193b687130e54281940086830054015904282ff02d407a413182621a8c0bf85cf097e03b49c68698864b18d49ca417f826205fc0af8ee4856b069c54a417f8b9e3fe435182a911ca01a409e86990c62073413183890a563bdc04082b50aa20d04973816304d6041c19280b90db613740bf86f5269e04bc26a8f7d00fe07d472f818d0d913df699a8f7c8db718a431981150db61cd4993844ca5cf3bdc040934128264b9c04581d71ef9504e015802726524d040538d2b872e02025e1cd2b08ce2f0a6e3c28f1b8d4f9604d93e4a7cf0f2419d482d905a2e529d7cc99052e30827c0c63f1ef1001e9d780069bcf3e047da4131826218e49cc41318b9e04c42954db39b66379c6dd4fe59fca0e4a5e1cbbd1786118c5e553c18a06149a992ca9315a60f4455141318b9e3fe409850ad85160a3c61c4d5f8cb6456431e41318262076c034804b1abe42b2903c297192942b62e7940d013202942f790ac9ce3353c2b88a949abf04c40ed93c10262076c2e792071dee357c25d86a11ce21842903c04b00d20c1c9924fa1859a4ed26afc06900962304a0d8f5d0262357c6698d0919fe30e46798d030c8612ac323867f05163e826afc06900962304a0d8131282650742af85cf27ce3d740ed908d0f92444c90386110d2a50247ae86670f561c5414780e111e609240b18d5f04660494a0c8286a83b01a4025941b03b6124c0708d310492043c31d862f276a0b3417c845125be42326afc63f03b6354464a8ba9191619ec6af8f56a8330a5c0e78c1ca82704c40ed81d704764e62925ca6314e60a5c542518da4963f1c8c69176a76f119c61e5207a43e469c0ee9206a177) (ReplayFast.packedGroup 6 0x231a3c9c4a7095a24123b4c06900da398214ec29d10722d62377c6ef11ba129c462449986a60062245c0190ed243f41a9c353102a160c49643539e06006218cc47101d210ca138c3870b7e364424c408380de01a417f83b88033254c00c80a1004a008400880230abe09c4893808304e709f49d6427180320284012855f0ca609cc19c847d04e109ce248827284ff16a442242738ca6157c138c27d0ce907de2ec92b083a3171c7aa40b78abe0d4c05b401983ee074400c826d847209c4122401984fa006404f80a1012e23c4136806f004201ac2af827304fe19c432a810309b617bc41381c123ae434c8e9910b23a2476c299885684ff157c04b869b046222cc41342738ca63c2c245426d8abe09d413c909f0579087e0e081c9038e45d20e8c87d03ee208c0e08945043e50a4050809f0032025c03688f104f207448db421f904625140fb81c10142027c00c809700da227410f88f110be21f414f829703a246e210fc8f310fa1fbc411894503ee071c0e481c10046087c0d7826d285243f404b806d045221040e7918484db008c0d78823128a07dc0e480590abe24c4320857f0af216f445f894b28fe248413394291139099e257828d0cfe05e46ce421f8fde45ec133821f00da45ca133c06f22f9087e0fb806900d60d4c10f904f0252243a10fc1cf005e0e7474941f7814201b4011821f03ee099c0d8826d100a251449e887d21fa21040e785ef04fd09b6133826d03ee087c2af88630cae09cc34e932c84e7157c40c8657014217a413987f30d2a4cb2139c023036209cc49c891907aa233a139c31904e63f9a32dc86d039e242a18cc5350a66471213fc27f0a6a14cc8dd427fa42614dc8df42738a6e40e2136c26703ee157c13689530cae512a136c0970abe08c413a886284cf07dc10f80970abe1e4c1338273267e087a133c26704fe43f40368f11128a208c43e8841039e3fa410b889d04da3faa13fc0a10bd5099e050855f125217ac40c865b06321a8c44e827f04cd24a699f809704e743f411641f7843e157c0fb82730142027c00c8097115a05543b488f10bd6155a456d0fd269d09ce0fb827321fa087a431d0db129509ce04b82bd045107de0fb809f054d07de10f81f71102218c139839fa1fa210a139c297129201b40e791fb042e209a0fbc8a100d201b40aa85d703ed087e10f8273073e254a33bc62f11590e7e04b80110abe0e7c34d8067092209f433b439f8142027c00c809711e224a42af848b073d24a6329839e84e7087c2af82731033195c04b801100ce12449bf439fa95e24fa139c21f126201b441185670af224f44a5865b128a099c13f889d0ed209cc43e88410332073c8c3427f813e0aa4151426791f609bc11c810504cd087e10f839f04fe24a449e8805127215e440c48058cae157ca25427f843e157c49985670ac2208c32b944b129d087e1cf827f100a008c0d9809f00da01ac7e98fa5054e087c7ec48058a6e24fa265cfd30b5e3f9a245c0a125090e7e1cf809f054e50a41514481828205f21cfc27f00da254c4028153073e122c24082071f21122e2af80a1013e135c23a84da890320140a9839f00da12041038ff0890301bc0368481040e3fba240c52f040e4d54399876b085201b403584cb1f4d0e7e297806f00d6406c7d5839f1f2e215c80f439f80de406c0348f710ca60094008855f1eea122c2408315069a405c1dc839f11493dd6050809f09ad215e05c842925aa4d52402c6530142157c13886710d3617ac4688f748ff320f44a081cf10f509fe13f895300d63eb40368fed00de40c4050809f0abe194c13e903484ff157c49f94ad295652bc42b85670aca027c0108023036220147ee873b04ee040c3fc8f9b04a2406413f82a490af52ac011881503623f740d3827110ad52bea5785670ac2207aa57c92d0ada2052a56c9310ace208aa3fc025002207941c0947f06f952ae0358fad00da3fb403790310142027c2af94ab206b19c434e869b0bd6135c81c90350b5e242aa55c0a10046195c2f781b3207214d47ee4ecb8baa3b2aa54c62f0489529e2ea8524a94b174c77c4fa3897a0c1c7d18ed4a94719ec2df84b50e7d52862bd8649293926aea5089b1095626aaa50c4af09663192a4fccc7095e2702a4ed13d12694bc62bd92f0a93712bc2558a0098c7318c25484a51355318e4d784b318c545ae8b584af095233829ebd1ab27ae381aa4cc0ad011d46968d28a270952381aa4bc67b0b764bd2a4ac293095e1cfaa49c2e9126937963b4815487db37948aa400d87da0032a48c4f909394eae2de93aa9d77192c75d548f91ca046a200c03f080114ee327853a9e2309c4788479189fa177c2b48790a91b0a2414b9295055e40be0e5902ea9170a5ca44c67f05124aca7bcc2111ef1521e0d79485831e091216dc2db072d07a614581e89dd33ba4739425f8c7a1574991825e8f8b00543e2425f84be06baa41c67f1d65520611d8244a873175c88a51cb8bae149a8c0c4bd060e10521fbc3f700593f3e0d394388dfb460437e8fcea30346040de81b9232546068c081c3239547168f78203238951fe18b847f062551f6522821d16c54c461f7865d262151ee241841c99a312ec099404380863342a3ccd2b059e0202978c94308ca44f287dd36907ca4bc23e3c3e90f8d3b163258ec49c670f342f54145a1f6)))) (q (q (ReplayFast.packedGroup 6 0x5182499c29528c124c633f82350f4124b613b892988fa4ae2490c45d113524666ad8d3f08ba34ca300c6070c021a62487c5bd27f9243617f94769217242c4b9828912e1242e147828b1349242614982911659241e149828d163d22061e28880920b015c7d048f1873a409a356c6ad11e22a7247ace85067123c684586ad05c62a32356c6ad211523ae33f944291d30e5c1dc48e1852e32b246ec35b11b74ddc86448d58f3e188428b48cf899a13ba464c5c90b7e38f2463cec310b101e61468ecd00f10126024808e867b3a1419e48c58466092245fca950afa352217dc69705f61b5677982488aef4ed4695863c8ad711ec36a45618aee15842b58a8c8aef2a3c2bb8ad6917b118c75948bb917622f47d981b9228d22f60e181b71f6122ee8a08faf037a44fa404c5d3101122d633f828d25e922ce2e886a1254116d62da91f7236a06e482345b58b6a3f9c0e39182915f1a8c2e982230c2922ae2cd94a90ce922969da82489143440c294489d85d2035201ec3090079226631092a68f2f14042c78796912f187430c84b31d9122563258c03111b09bc7404885847209bc98e488386624542440c2cf072d21ee1488289135d077e25989da83bb077c83a906903ba41ca43bc4c71c0521b60b7905690cb0fbc8c0486388e23b5a17dc2fb061a104ca0a40db847a036c1244741852617343a0485f85fa414a42ec301083218dc77348598bae14aa42bc45907ca0ba4258840290a70a3c87b4847a7a2387a375c0ef04911ba634983b6889f19f43219386871708b47638228826f0ec48d8412f873a125c09786eb0dd204dc366838b000a01da0f3c497089d077e0ef91ff03c6464a0efc1e703be4622264c4e30991211622e84631985210e166833880bf00d41ac805e801700d41ac800a907b0d3c02f48399d222bb241ad42903691efe1a287be85c30b34170482b85524c22413c74b07b1208e1a28e56903f05c4081438d858e0e3240dc051015e02a240cc09d0bd9203e2fd83de85b70f1416d454586d6079229fc5450a7d0b861b482e080ff01fc0b448098ba22162402c13f22412006675846319911ff62318b748ff3118c57e4145828a41223fbccff19220a5c60c47f3982a33e414b8c8e8fd710f421a863c8fc72ce43eccb0b052e2c823eaccd319e6118c68447d3972a2df42318b648683293c2b88b8a862f13041db400b80161f2a0c8c02b03220d0418b47d1884a03da3e6c4e706960f7a3e5c39b07b51e4e1b083df1e12017237ec18d03f107060048320837706ec8d091d90372404a0ddc6fd038206ec7e346fda2ee071c7eb46efa80a22f22dac1bb03823f4224cd0cd25e6453a10fc6fd0b6a087c24c86fd0b6a087c7e2465b97de31bc14b8cd28beb31ec5fe829719bd16d637e81c5038e06ec7ea4499837e3f0a245ccad05220a244d343af8cfe31321cfc65726590a66147829112e908be1a6834f1e41079602380668107123c23e84d080e70ebca3540199102025c3e5839f03b608a42af8019053208bc2da85cf00e619f404f828b0106225c44a88010b8244e42c382df0546079444185f5091624dc18083e71de209bc24c4083812e1f2c1cf81db0452006414c822f0b6a01cc4138587042e2524037806d039e47f41c3933f116a020c467439f873e08ba2fac8951106213444445b5803215c441345a982f201e224cc4530142027c26b8ed31089122e432863f108e08d42d48f6686a712ec9f641e580d201ac25284a310321f5484b81e50ddd0a6600c835300e643f424c839905321f8c96387ea853301cc33e801921fa42c424c84a70c7e122c3d287850532160c04b87fd045a00642c185b5039e1fda2dac073070e01bc03685b50bea47f2245d0fd258e122a24cc65b11aa1e4c7c384988f27202400c465b8cb6157c00c85810ad21754a3b911505fe22d232dc7f30031126600c9109103e15c449c429d8fa620aa14cc0191282160c40d4073900a203c03980190afa161c2b8890711562134484407380e643f4117c019104e15f44994073812e1f2c00c883911d20a74117848b045201ca117c63f11e64b644298793106a4bdc7ab888c80e71f2c450884310720a74436807311d21f6400c863f0f4a4dbc034806d0cb64a54429826f20b101ce41c80190c7e027c04b849921fa1f2c1178073053e1f342c1881b0ffa20043fb806d0436073c14c91fa8f9b23ac46a889910f621744a0883d09620a2411a82970f9901ce04b90fd045e01a4036826f11e61f4446a87eb0ff220f4039906e8fa309bc00c806d0b06200440d882304361ff40e791f88f9750a4862448b89161f4414587ca907320e400c48518c922142422c84508b2118c47a484591b6117447048399072241c04188ab0b0e203a41cc0190afa203a414c3e508b21012411d0fd0fed1f8e41e87f90fc623521dfc5d5077d205694d92f925291f4e3e98897111a221443281cf0fc701bc034806d00d601cc8389051070e04a443b47df8d423c5a245c29105260a34432848b10511f5640a806f0fbe1f6425393d30fa91f663ec84b3096a12bc46281e583ca23823ecc7d9096212ac3ea81e50fc5206625384a3114a07944574815895e12a488081e5120911fe23f8eda877f12f418383be901322ec2c3881e900b00644868583101d1fce46a858310111fbe25b847f1db91e4e3c988c90946) (ReplayFast.packedGroup 6 0x248c36e8825113e4a6c3d587510c9e003c04c8399011e12c402a81a70ae223fc0bc87e50fb616649b48f0d20da0eac4f648ff913e0a6c75d46dd92460294051805700aa014c47f86dd1042069c863914b0852134c8a648ed87320fe400f489188c622446d447e5913e05e436e87e511b31724774401f80ae01441c08599003d232e22c945110d712cc71a47d784fa016a2b9c0e90235143e2878ef0823f172427c92c881670a247f4405b8166227c465811f124621ac47688d900b6192449087b30eea41fc3eb81790ae613a283fc05300a245f2476d183118121ae43588c0823f02cc47788c1091a047a465c0b3118241fc476886b890e047e074811e816741fc4a880b312462304427c05300a2123409047cf913e1dce14882890f9d02ce44f88c100a601442558463016605e48c181192302033c87540b38166118c460877311e646f432291670ae7015c8ae8053219610a446540b388c6227c46080b3230a1dcc2b9884f0cca1ed4392886b0512461e14b82b09197227c02b805500a601443ed90cb22ba45247da829111963e723b9c4630956015c029847b1186047c26280cf0ee54616059889f118205e48c0918380a6014423d8120a303014c02887db22fb038408c40b387ca12ac231889b0f561d440598404a2f74ddc0be50eb91361adc414507fa6b641fa81bd037233541fe46090eb0b3a0264118889f0146015402982a5129a2184412821d20fd43ae46093ad014601442488886a06f14e48d14fe18d42184271ac45926d135360e18fe095cb3314875447f896e11fa2b9c6490c96213a2b2c5650ae638d42bf8d4c8ae715cc2b38d468acb2a4c56e856515c91f0e31c862f0c6a18ec3098558823f014408f422f8f8608bc81b5175a2ea30ec1ea8c48a2eb0f441eb8c5ca2e703a4772515195ea0a4c4c650e989f215fc8744f038cae3c0a38ec2690e3a17f2872c4bf08393f3e93592630b5e482a7dcd4210365393e14b8fcf2656412271dd3cd16ce11645ae4d43a4a6491c872942d20252bbe022806695b711dc27747079a8638ec7dc8e4e8d67124c39a924e83d31c1c0f446af8d5e4fbc3598d450b0e2b6a357c6af1aae51cc57746af8d5e1acc2bc8a92a29f085c683514788b237ea1fac65d089a20c4319863b07e9373e10b821d17212ff632086431b9d106e3248bfc87ef4a5c20d43f587ea0fda662ccc50852108c92c4cc5a4b6109493243e987d2331248ec13d1239438e21090e280f30a3403c51458976058a8a0c463156144fe4f489f713d61f847ab513188b2118c55b512184f20aea526caef149a086c5415109879a136a880c5f707bd43a63bf87370f12146c1b281b90a79436e1d98ea88f23191c3c850d1895a44c2866c59b2759431631f93a2878f0f1c1c850bf82da3a6a7f3cfe7137542c62638d32a12f49e490685af24e9405e80b92c0a1171ab491f4b5b88be11945ad4a09941212cc25889f69cff026c0b88e7f268541d69699370a0e7295c530846314a541c62eb85990a5a4a7424243c58842108c874439782de0f149948029072d41be31786390aa903ce1de80f3076d2e0e8378d950b9a2e0a837c5cb0b922d5a2d8c3e9025216c2834d1810c6e3b5282cc48710bd415e26f92aea0a319042e188ea9cd70a5c73590609d9319049d5407987ce04a433f844f1d92138403c4f75852e4c7c7f4486387de218c2388f7501b20b3420a504f88c616aa824c6470ae2198a821c58f222940d66ec85bf1ad140ce8a28a30a04f0a5c75d501f8b8a170c6cb501b8b7e317280bd3e710613fc694e9380893712cc09483e7093651827f3cfe713a53c4e1f78f129fdf12bc8194fed9caa2bcc10e8d08850f1c541434fe9852e51827f3c29713453f5690a85f7246d3f4ea4f84b30956271a7e2cc4f08c631527e1cd670b7635a27dfcdbf0b7a370a7d9ce510b7a390267bc5c30b7638f2105ccf70b7a3402103c20b040e46da7d7c62f08993eb631786350c763d927d5c20505050316062881e9f4f032409c4bfd8c962ff2073c6511841036606c80e700593e862e3937c9b2317246c8456b8cb215aa46ec03511b907a62e081e88f8f129c3e3438d87360e32749c4871d253e6e07792aa9223173c4884f9783de4bba7c8c4bd279d3dd623893108a0f19642834ee188de3b82790c5d11e413dc632393269eaf190c9a346278c86189a7aac5d327fd3d4e2de9320916f173c82145098b7a22da132c4b904c908fe11f85089e431a6c98246e98af63efa0adc701077904ce25c86e909ed03060b780c102b604ca19ec62b0c7218c419e4f1789721754788c2ff076d09ee34f827a9dd312b417484631dd13c2e07488629dbb121c76e4e878ba63a1a781c48926253bce3d2936f28c13b4ea1081b09d9b158c2e58eb29d27039c18184189d2322e486893b28aa7140471985529d0b08cc3d04de38c863b22063c0c71bc6105a730c6a51a5d395e17984149c07120c97f4d9d9ea6198a6c8c4b1217d215611a88549a570a449d84cff85221e7a60cc6a1097213ca5acc2df22712a762b981a723d926be1e690a6934f16548f549759c9a39542ef8e52929f1964226494b8b7a172c59949498c82190c691494185fe3b9a401c803246109a62b693a68297052c134493f8d3624a249ed32f045909ee13d8767848a18bc33945b1870e1d9c2d849398252)) (q (ReplayFast.packedGroup 6 0x2482018c0e10061074644f892312921f9447781d08fcb1f94a328d44913f227c4eb41d1875e349c6ab8cab168a077c0e84923896612a468f48f1875e1cfc3d588b11ab5238647888e11755248625d8ea302c6239447fd333023500c609e82a10926137475188e5179a238481090b522ca00c48bd48e191e2238461148f1989a0a5c5e6449d8c821272001d45d00051e1625790c48ef315c46a045b38ef21e142d948ef875e518c86248ed895212d468748d7894e2752469c0e911f523360749314918f26442548bc08fdb15cc3f68d1291873dbc7f581e31f8d230682690cf03c6436245cc8b9073a0e6c83c48b9a4760e9c83e442f885e0e6c1d38f76862712fc20b841d07e20c4c02581689163518c33048a59a8e329475d8bc489e312fc70180e3090613c40658162913f279422c89d89117192486243f7815a024a001c00307ed0fd600183f490c7000c43140d98006036243fc00320e121e60018ff090eb000c45248718006231a193c003064d218600193d485f7000c17d4577800615da427c0031abd21260018ec29077000ca2648378006503236dc0030db5209600193b49043000c9e0481d8006505240bc00322b1204e00193da901b000c76542d380060b4a242c0030909201e0018f0e8fff000c72f47fb80064bb23fac003258902a600180a8805b000c01647f180064a5a0f8c17903e11fb62e485c31a2d1f9e14c89bd05262c8a3f2c5cb0b862d0a289c4a50962343a288c5bf10a1143e32483e5046a1444286c50f0a1a144c31345118c920f9475986610f561d44498851126d11f6e778861d25e91e060708f2a81ab12c417488d90c3618743c080d48faf364473947cf891e4a2a0efc4a503bd1dce1d78d35194a2cf45e284a5052e07420f4c1e9111d1b76498851100351b462ec94028bfb1ad42e18f790bf90a161448235052e192c7d5942a8507192c86241cb85121eac3da87150e4a0a1414182af0252072c108884913bd19de45c8199042e07a60f487828c9f15f42b18a8e8a130f9428445738b8a17246a244d98cfa4ab224ac6a10c1910be4788f72885b0b1417543eb87ca378a1d5c5d720b50dfe13c86a5057d066e2ea81828007000c41240a5a486475429c925081471a5416040578c763eba001c0031181015611a828d2125014e317876480a30f944984003800609e4028837f00a60294051805509b2066c8eb81b9233d0146029837f1246000c05280a300a2136413c8fb509c64042029c05700a6230c1bf91f4843f087c124437f909e09e4001429f87ca3d4a128c2e709f23c8c7c588b0843f18ec3ee405b8ad2016a0e6d26b23c614dc92f400d892a00320c4c28f052e500494a405b8c8e0622001c05b04de000a0c4c5bb0bbe3672001c0031181034633e941a813333148764003800623bc0298051090e15ca01fd2ab266d007e243800fa5fe18ec75c400390c2003c01f801f0132028c02b805301c2092414f863b0c5e000c2298459089a222a001c64b042219943d580d10a16000c0c4855f1b2106263da87250f561c5444f81cd043a085c43c88d3031220ea0e6c7b50e4a1eac38a889f0ffe1fec40387f503131764a4640d18f6a1c943d58715113e06243ff87fb102603443fa41898f6a1c943d58715113e087410b8879125620ec068c5d729190266430801f0c9600fc108800f113e028c1a9892308c60384124829f0c722444001855f0b26026440989271c9e21c204cc64b113e118c33287b50e4a1eac38a84ab11b2026410b80d1106e21d42e9948c81a3192c727887e8133192c44f86650f6a1c943d587150ff6205c403867f05121744766948d0fe9000e325889f0cca1eac38a800300ae0154028821f0cee1fec409881705120a5c2b18fe91e3e408436890b4807f1f5c430800f12a2192c44f80e100a6014408d84530cca1ed4392803f055e0a5c43f403f913e0a2443f400f90c2003c00f80d1007e1fc40c484530c96026402b805500a6014411881cd0cc6157c10f881d101a15a44188f85102d073644f82910f6a1c9414d82ae8313227c148864b01320154029929b1f3a1ed40bc872512460abc2468231238e094486e403f81a2007c0078861039a116494d87ab0ea2248c47b84ab26d200fc3d4875907ca107c3258643014a028c7b4837f07d610b416284d300aa014479990012392062479b8e8c86ff015c02984c509c610ba0e6c01f10c21164068800f091a3da4051805500a6471c86e8251054a487a068c00f104a227c10e894c803f1f5c4a8400f8fae2544430800f003e0dfc02b805300a203442c981cd11990dfe44f87f105220dfa068c05700a20e0200fc8610fe203443e7801f06ff227c229848d2536248c3da81790e4a0ae614d82b0803f0fe402b805300a2007c0e6c37b05be046c0e680cf112222cc49140d18fe21f5c00785f110c2016c001889f039a026402b805500a2235c78a85d1125e20840d380d107020dec459892302f23a447d888bb25f60ae486d905e81a3016c001889f00aa01442468115124605e484e8fb101a23d12007c89f0ee60fe41cc83ab1246190c430805b00a6014400786dd0236033c13e87db06fe24ec231864e86ff164c99f837e8fb7015c02887ed0fce22442c993e08dbb114c24889510fe2193e94d87ab2946251a1d5c48d003d003e430805b04fa23b4229848d08f6) (q (ReplayFast.packedGroup 6 0x33e471e8b85191e36760e788148aab0c9c2aa4d879dca1d940728d638032157c3e183351049357e08a82be9a8f19fc33d8b1a9a8b0be4a534aad955a15c46ea4d419f86171481a4cfd851e0a2451f85831639324664885830ae233f269acd350ae215a4a1f8ae89a6b34d472285bf1b3534de22c8dec862f0df41e1939f062e0ee404e808c9a6b16ec2e28d98932326446c384b11b81349e33d8e469a47348c6e284ad1ad1348e255937a86f34b941bc4aad955a15a45584ab98aa615a455684591571154e5588459157913ce88a86970d264d4427b855309e5347e54b84b512bd345e258895c93af2a0453a8a7713ae29e2687c5d703f52e262b88b889217343c689856912162b32689d14115a1343e2c185711c46118c6ea4cc58032157c29488a11957140c4ed4ca58ae2392a648caf10ad229fa624c67b15d9310e62185830ae237542558e229887310c2b48acd09562ab2621cad109562ac2611c28b14812f2e6d88583123344c448c455391be154a51ac96d0ae228d2239c47326b927b600989ec978b19ec39f94a3248914862e7852d0a4e148431c804d0491037606e94749717118c22c8d70968b31048534b43a10e44ec0a09170967b0c049124ac19c4e15c456a4aab9bae15c455a4aa798c211746324845908a335c22c8cc6951b4c64231933c950b3f344ff49ed8032157c2968527061a21224f3c0bf0491278e2af88ae93b7141406c486588e221924ecc503202d15be2b78e7093af19ec42849d5851e0a444c04095812a010c1c14991895612b46b2495196620a2c618494d88ba118c6d6490b88c62ab2452c90b114a2526146829316191de625a8d628dd32e2c1458c908ac7158c56f85711c6d158e2b1857d15cd193e374864f0dd21de45464947895612c454d493b894e27f249cc09b252524ce14889ac925f0a44a51438182220e02495c2df26d1249e55a857d1ba1248e6d58dbe92332a9c22e8aa891e34f0c5c248ef851e2c52476ca850afa33e246bc649082b2b046fc42f7897a22fc20b841505ee036245fc4bd07e21fc406c8309083922c60f2811a8aaf155c2aa83c9280d2296148890a8af722fc2c3857b15bd228ea5180d113f921560ba80a88a1b12cc1f2850c902719ec7ab43f582020fd23f6c0cf11f51f9633d8e3c8ee7526c2598a228dbb37342c18aaa8d4f0a4472445f991da235c4ed451385be4baa278c2e908850ed60188d5a83ef11b47894031979a00c41da8de5039631343b9917313ce3524325863f1a5212cc0fb8f5d0cca22d43d587511a760c4e1f386dc83ef34a44f38d4903ee114c22c8d3303a20c3c68d82e906260dfc13c88cf102605b488e41f783ee0a541bf41f793ce192c27887ab03ee1982278c715062651821dac1cb006223841da8bcd091631346a489e7195a13c469f81790a2513c64f3864b075e13c422981d11a36172425a81f72189144e1898f7489e332b44f3864b25363c7c3d584830e2a0744a308d1b0286172445a41d18d4207421dacbcd0396122c31f83af189a352469489e7195a12cc1898fe90e361a2c2de8d54862704a469d41d1897213da0e5c1cb22e607420fbc57d1529074601881cb03a22f3432583af189a35246948f5d1a7e12ac33287ab06262d1c11186a3152a15f406a8d1b03ee022c9a64313851643da0e8c1cb0062074435184f083a3072c5e6864b189a3524694823503a218fc1d78a951aaa15f427d86610f561e841f38d3a839723840188bcd0626313465681cb076a4c0448c43b5851212fc94d87ab0e2a4c0ca304313979a31346a48d29062632b20b2c08b09820592189c2890c7e0ebc6aa85bd06261a2c35c871b05090c4e2528d3a83971a8427840319ab61abc0189173179a0c4c62687e511c2072c22985f9076a1eac28945f991c20a8401889df114a03a42d385f8839723845e6864b062631343f286610f561c54a3081cb076b1c54a308d5913ce32b482881431d750c4e357803122e62f3401887e5189a03b425f88e10fda114c20b90e50626502c31983b512421a9c95847ed8c9612fc33087ab0e2a4d7ca3047e5806231341449173195915ce35282c083a3114c73040319ab61abc3f285730062074462681df12920ebc6a48bcd1ab234ec7ae89e70b8604a43d2936f12660dfa0e8cbcd0c9625240e88d488fcb15cc3b9cc4d051a279a2b9c6c9006107461d78d591a5234ec33085c3094a4e42018c6af0061072e7de8d34806300c4470848b0ae6077c24588e112920ebc28987ab03a21c5439f81cb0b861dcc6248d371272278a0efc1df1246275a3b9cbc9173226444639050839723844a48d231a8a32946218bc51a6a1dcc11a81ca8ae725241d78d271a8e355c5e58c4b1a7227940ef85c310a900c6018845301c224847ae403191c20a8435785a70062107c9339235021e045c08a90ef2042228c85a45138cc6192c5e641d18f5a1eac4a483af0fda1cfc2898d1f01a2342a018c8e10542169c3578031091615cc44f81d11246356c91a8453091623841509205083623bc33185b90f561ed438a872505620abc5e685f9022240848d4948d0386299a2fcd0b5029204fc841912d11ca3a7c08d45738b4e1abc018848b11c20a844a489e724ce248c6ad849311e222c426e85730f6a1c948b283d90e921be40c082af0bf23562018c8e1054200c4933873501c2) (ReplayFast.packedGroup 6 0x2234609857d14bd154e2a9857d14692e1e2be8e4096332c642be8ad108ba2af258cce1d08ba37da560cac1140e12bc6e24ac1895612cc5144ab9957215c48a38dd4949f2f9422c8bf4946b373422c8df6942719243258bf893db15c460b49e399b60a4450949db8afa2b424d7d29d0f4f06bc44140bf824602fc09044159ad212d450340878ade10543d3808692a30c046db44158ade105444680190abe26bc3e1832d12a220924d7c0e904912546181848700ca0e0a4a6c63b0c5e184c837450d890e105c2438e5701b110562b780870a1a158c20a80870ade223400c855f273208ec3e18f55065a0214412412fa45e48cc88d812f20ed249e63e84c718e9248e27e805091db11645f947a78ac6143600c8940893717246b34415810e15bc00c8941111a248c20d80870ade18fc5fb89e3129a13d43d384c52066397c493841511da3b2c1488235093611642868e0c929b021c4f1903311da0a446084923810e15bc00c8923128321fc1bc80d70491248e2b7888d0ac611ec2af833107031f0c1248381048923c64a8828f05122c6242ecd2715564bd2423cc670962315a3bccceb09563322374ce710ef10d064a68d371b8103768328922818f191c5ec4087818e157c1a088470b9e21742b78341108e03740438d511af2480c063888d11e23ac43748571149e0a2c53940dd8b9e0064a19830113da18dc06e884890bb1a8424a8937214e0f349c48f7c86f318e411d823d090a3b9a043c8470682173c063856f0abe130417f8941010e3c4431883178c7218ac9cd837908f6045c18b43418abe15bc06383410d424fb434b84f5135e12523bcc77914010d0651a856f108e2174229834090bb00642af85cf28662f0c4ed885c946b0d0406388f08683031c2b7855f0ac628d456084af121a0d024c1cb3113060a3c4e54b3185220a4c5984b51980e118c5f34341946a2d44149834096a33544446930d1d622f146f98d2695eb3cb46454aab970e2d42528cb85182923c65608463155521361498b20908f031c2b143259e0e091a063c56f04ce0d4c446856f04ce0c9498084bf0abe211c2298e4701da502c42680430136031c08d484da1ca4234a05484784ce0c9425f856f109a223474880ed278e106c52886650f561c54595920315ea211c4788e5f11da3b2c97a8f2d23553b0e1458c2c9d23099c19293a50add0c9699f83249b33196c2588bdd19820a5c62f43258ade099c1a98324972f2e5c5ea84b117c52e5e25684ab179d0c9619288470956249a2b5c0fd0ad52cbe73f82bf02ea1142192c267064a0d4c2b74b03a15a2ce246bcc0f08c62fba2bdc245049603ac4124325864a4cfc46b432594a20c9499f920316561e9c2bd864b15ea4bd20b8c17502e2112257ac8f105163b2a528c6c904cd235e6cc88468c3f187c147828915e9187e5cb828b15ed0c96192856f1f0e187c46b8ee905162cba46bc28f05123a4230fc3250ade3e1c3d3857b11da235c423457b8c7e15ec5818a511ece0a2c30f8ec291af249c23188d6864b174413386a3064a4ac2727ce4f095e12d45ea4da99b52282c25889f89b5312cc4aec4b51ad911fe81f84b3096226fa17ecda917c612bc4ca426784ce12842b78ecd109a0bf423f895c85fb157c2e882fd27a60f0474c92e506f93b3699f8267206612cc4934c11982240ca4aed11f0afa434454d84af12b939c625984b113e1099e99f826692970a44147898a91af192c90192f525361eac5c288530b7a2e3a40dc94b216633d23d3c88d0fe615f44768ecb052e298a133d0330ade206c23f8e71114a2fdc446863f11da211c4788ecb11ae05e43d38267052e085c53148d78b96170471e481b903639c4452855f0ade2fdc60889370b721a5c4938f572752105240dce711d9a22949a18c41124e2fdc2b7863f091a206c0e888d7082a2cac7c14ee994ca15f46174ecd9ce22294608c88d11da211c493817908c63b2c7db8c109d9729cc2be8c8e903700642af881b284d3b0e5fb888d0cbe15ec58185c1182a4bd42be90729d8344dc8c74e91947e15f458b4e718ade09e444680190abe091412587c3065a3986072882494a32234528857d1745397e4468c109c9f264c256899a9c9747a45134b5fa7762d7c2e08dca9a3f347c5e784b51329347e25984b11325345e68f84b31a2d220e32c88828ee7526c3b98dbe965f2cbc2be8a4096072234581857d1479391e17e837927a538de00c855f07de0cc4749856b1c6b1f0c07d88609b33118c4934c1194c615f460a4bf78cf63e643f2457b911a30442be8a5c8adf15ec2b74bc782f24eca57ccbc70b822be25ecc6490c962fda5c3c5cd0b7e2e1a5a8cd9916a22f62713c029107532e62ee8ec096a32d4465c8d9d18b12f1631f8665178a1eaa6bfc4ab25e9345667d85c116612cee25b8f0a943f287c59d85bf1681287e2e085cd1a2927d66bf89f5094e287a6bfc4b5095235fa05bc0b7069a0d5c8124ded896a12a45e94c359436129c4f84b4f895235ea58ecb4f095a2dd22c0cc85095a315a2bdc57b0b0235642c18a948b0f161c144828f1639161e59a828b186916062bd85810b0e2bc2644cff9054d2de67148cef18162de46ce8c888c47188c3ed4dd7896612c44fa46238c46100a6d6c4b30956258a6d5c293052229026d4c4b3215115ee99f857a92ab0a341458954970b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x20924ebc087240635e47c049b39d660a0c947499d85ce0b9462743fb8c7e13ec22183fb0d6125a66678beb1bb22d8c6ce8c6c91ef23dc69984591a51255619a855c928f370c2578a0491ef117c2328db49137226c25984a51331226e5f084a9132921464ce84a918011e7e4e484a919c51d4e5f284ab18091c8e4b784af160100f611d80d9007a209210dc21b240e0aba378cddb1c9228da376ccc31c92270a35cc715050a39244dd466587d2330a2b8c571143a129c4f94571895212d46be456fa3d2392c25a8d888ad3106c86242b98c7e1e7c86287770c361924325851717e9021e2b882b9010e157c13c83aa81d706fc90c4087857203ac043856f0ad20a4c36489688adf22342b785710f2e0b4c3b282b88a5b25544ac8293147d0ae62b880eb010e15bc33285d70032157ca1c8c910a5a0a4418282b912d115a63a985690b06291a332c0eb010e161c2c18cfd184629922baca070522333a2b8c5750ae115f607184bf02c5158e2b189b305262c5a2b1c28b051a26020f8c1f113660a446174553996e0a444f8431794520a44677420b94460a4467541f185120a344e440eb8aa615bc10585690b060c5c0f8888d01d6296a2a9c6ed062d13ce4d984af190907c60f883178aea082a0f8c1f10ade0c5c2af830126a110562588b8a8703251c55484ad152d07c6446856f062e03ae3cb82d301d64e640f843178ade1ae41058583010e15bc2b4831701d62b8433d864b0ac50c5e2dd8ae11f0e28ca142cddb18de334c7968b6481d715bc35c820b0b0615a4043856f111a0a140758ae685734a7406d848510e103ae25d80e102c63a8c2af80eb091a3e1c27994390122030ca2242858416160c2b4828515cd082e043820b146a22340438317041615bc4f682b9167a28bc6058f8717b612b444d42b9862e1bb40f8420b8aa6082c18b80870ade0ae433d8fb311ee192c2be80e3260241641c09423082915f647b89db1afe1bc22a9c20b0c9615bc4468553003e15f43cb82d3273115f618b80870afa19ec2b1cc4312164bd2105c64b062e021c2b7863f0e46158c10580e920b238444fa880b0e7e1eac446866516323c2c3488e368ac7158c391c3170dda07c431f85530afa19ec0438969062e1c8c257873f0f56192c4858664862f0c5c59d8317010e15bc446855f0cbe275c4288ae306621f0c9cc4851810e0c5c279885093af0a140438851994a2bc218bc3170ae3021c5c38af0862f223404393f90ade12342af855313ae038425d800f02c63a8c07580c325060c5c7c3943901210c5e2b7848d010e157c5f98aad0afa19ec428857105fe529c78b85d51e564adc18b49d7810e18fc2a986ed050a2ae44b48aad0afa1994259867b272125760ba82a69137021c2af85532872384497a80871c2215bc446855f0c7e186c3258a1318362c1c5d38cb91fc503ae18280eb114115c655085711b351d4e5c48a4a8e472b442b88e228ddb15bc35cc301198915f60438ae90ae239122a9c0870ade157c2a9890d1a69154e7c3943917191056550857d1b250e0655e857d1bed055e3328f9d0f560844376815703f50a16043856f111a18fc2af81f1070250e47c38b8d0aa613cc20a85831892345c345871b13ae0a145298aaf148a3cb453542858c7e1a2c38d86b91eae29541428a6c882b22342b7808703e20e0427985530abe50e47c393f91c2210545c6863f0d164bd438d872289e7157c32c84f28e471c8c22c8dd917d6333c5b18f2d18d91c8e5fc8dff19ba2db47968c7887030e042bac5830aea2b7a1c0c0870702257425986f19b9a15f45584553891a157c13c837f0aa611cc05f455380ca0b4c3b240bf824202fc40f4381810e07c42b78e11111a157c1c085528dbb1f0c1224381866212341c045a98216091a2a9c88d010e4fe42d4855325e916a60438fb283e315bc446855f0dba1e5c16981f1048a0924088942683e322342b786dd0f2e0b4c3b281f085a700642af8c0683e3021c2b786dd17960b4c2c18f870abe50e45c68ac10c7e16a4391879f0cf62b3c4b38a8103e229222d4c88d0f5a226c94d8a5485a715bc36e8f870abe50e43cb8087171a2b04446863f0032296432c88831ac606bc01394211b0e4d4434782df05a609241f180cf1c221a2c3cf86f10ea610246368dc5140e333c2d48db894b322340438a131b6215bc36e8f870abe50e45c68ac11c224bd236ecac1010e223410585830aea2b2c56c86dd14b2118c5e2420b9582021c51a864b057219ec4ed92f50572021c1058e6c93b723dc68984630afa373247bc9db1c390ae60438e390afa2ba2105c56f111a157c105833108f60e02105c087146a2fdc70e86dd1b6237dc94d87ab0f6a1d4439288f7019e0ae4772820a980f1f0c1968824857338740bc82b897ef021c2be85bd15d1051e0a383ac92d325a42b4858312c92d3e61a84b5169d2fce6fd857115790996352826491db2fcc4768be297e7118c22e8bde97cf35042318e290b7e362a517cc0b08c62faa4aed46f145d24ee3f0895d12752b06043856f1ad62f9c5608f870aea1dca5f3cac10ad22f9c25584b314492f9e6e084af14052f665ec8a05096227ca5ecc4b3096a359a49dc6830d121f8449d913e882b375c20a4bc58c96525a54fcc05095e2672519c5bb153d25a64b48571146527b644689ed14bd2f0e2df8d74946b) (ReplayFast.packedGroup 6 0x198c3d5877b0e3e2174664864b0cc61eac27d8cc30cf618fc070824904660fa43d0485d8976380c071848307c6058c872812505be24d49f48ce28a27351466c451199e614445c380870c96144c422867b0cbe235442e84ab117a525c48b8923000e3372491c5b90cbe0f946bf80071669245e325867b117a197c0038bfc91ab14445c380870c96144c422865f10ba245c2ea80071246022c46a83e5193e0f5c66e492396f20f5c9c24917810e192c2898845170e144442e8917193e0f4465849178cc21eac3a8865f000e326c97483d71979217632f8c9d000e0f5c6674511970e021c3258513108a19843d5863f10ba331c66b83e50a2232d47c38ced09fa2f12288c9170cf6144248bc0870c9619843d587510d1220a40678d8710ff3b0c596485d970e021c3258513108a19843d5867b0c7e21747c3887f19a622f448b85c11a2a2ca44918b0c90ff2e1c42e8917160521765c380870c96144c33d885d01c221fc45e8d87181521fe33d8cc3284a32ba42ecb87010e192c28988450cc21ec43c480e110fe361c6148d87010e1a2433087ab0ea24da41f282df010e092445082330b1e3dec42e4d87a1fa036c1248639185b08ec242885890ff2ab406d8879010a0194182804e90f3175c444884910fe21e46678a770b1e09a46654b878a262e1c6164d69995e219c64e4c2d810e192c42286610f5618fc6638cd719d60f9427d8bc5926230b25c3c0870c96144c422867b1ad22e1c5e28cc919b222f41f285b9216635fe04588d4978b021c33087ab0f1e19ec2de8bc5117a2c9c67e8a40970f021c42286610f521eac33d863f0d122e1c9ef8aad14aa30a6614828b16512e1e34386610f561e3c5c3808b0bb2332466c83e511a935a628988450cf6192c0438d691afe332465b85bf117935fe33087ab0cf616f46a288bd284632ba6b4c0870a2621143448cf90c9619843d5863f0cf61ea46a28d6394aa334a6a2ccb11b22330a289c8210a2534de739922505be1dec38f8935274a2cf469accb719d633643f48ce28a27144c67c4c9b9952326a289c64b010e144c2214d299d923052693c64b0cf64312506ca0d01a20efc4f54d1f8b7e0a0a689c26919b533fe67f8b60949329240c4c18914dd33fe6e3829718d5126e24d8dca99fb170482e4cef94ae305c4ab4cc5922e001a3d3c8250489063e2c788830f4e063c9cc4a4194fa29dc5208a65051622f25bccccf0b0e2de24d7c58f135d32e667789b7182e273a655cc4f07aa3192652c289143a1f5c62e4c918ef22fd2560c67b0c7e256c53e8ac11481310e2e086a6986b13f40d38991863e14f242ec8f11322217251fc289051e28fa617c599000d25464a880069847174c34c82a10fe63cf2592c67b220a319c1448282859306f490a40419f5a07d2006c64b293a4a6c3d5863f0cf613ec3d082c90f5216f400687d707f62fcc141400d8c965274952804109f616f433d8aad050600341c08199162129d653a8199164e1f5c59249d993b202ca60bc4af1f0129d653b87d714e9016e817805a9827359c2568dc2966b17042dd8b34982316ec67f4c0b8b8216fc5924af595ea2df25bcc67b010e2cd45bc85c11179300686294970b822cd25fec5bb0b7e32f25fbcc27039e2c9a5fac08727be43125f9c289051e2c3a5f0cb25051630925e5c23507f5074e3eb92f11935003694d87ab0e2a192c31f80b3102a074c49880bd00192f162de8b868c47173425882e30c45093e1f2864b049d2f0e1f18900974f4a6c3d587510c9619eca4b828326d22f0a41bd0fd0bae149c31c8836971716fc5ed4b898cf6347c39f8afb8b8216fc57d4b8789f65274589c2df0b6d29b67ad8f8105122c4a4ccc4ad05051bb6148828f12f1103e53686ec849f13f47bd831f0a7a093c2074837a70620da4c9cded132603444cc498d85220a244c64b6d85220a3c4b74b639652270c66b8ac18b8252521dfced5077e2b0258cd39516352b066558fa293b304fc98d40df81be1b4442c86390dd500f631d803c8c9f14044ec40318cbe00c206ac46301a91596327856481cf192407348998c3222623c8c5bb0f212036560880c904320849754b078b1e3f8a4a8c59912a1220e2c788828f9f12ec3e74adf899e2b6a560c5031a892af631f8bfc818b09840624ab987e23e42558c68f27fd23562558ebc912f190446a4741896a1d0230bc617112d22f625588bc91331a0444c4191802a0642138c4a704e12a1622f94a090e343f417d46d1a1fa21c22dbc6d10b6e3a7252cca8508c611744fd4933851a25ba408c81112662962556c9c7164e0a2c61349c7851e0a24588498f931e0a4c57b49099212271a536cb290526270a52ac4fb14a9296e4e3828d185929664088c289043426c4104a5587ca50c49c54a4b948e2ccc1458c32948f0a3c1448b1a8a132914284927f0fae156e5938293138114262858689051e0a444bd855b0a1225e2522ca45137e0a4c5924a45851e0a444bb4a35946a2ccc14989cc946b0a3c1488984946726a43eb883e945331ac1448ccc935326a4612828d137d288e4f68c33051a273250ecc6d0512333a509c28918bd26761448c6e90b719843d5877b0d121a1ca4e885b10ce26741448cae940f33e44fac289191d27b61488289136926a61488289135127a64f48291195d276e4fc87d71415255632c863912aa)) (q (ReplayFast.packedGroup 6 0xfa243cc2910c962424518484581d23caa2bec095010e192c33187ab0e2a211405981250af9211625f80e90c964b2c16f8443191d1f7e32f89fb08be227a3eec0870cf636a4141430188a6034418087dc81a3192c33187ad0f5619ec31f85bf2946034414184ad14311f763ee846708be35c23eecd0d08ba34423bec5d5091a3e1c17f8f1725760f0c74c837a8ccb403480a85af1fd5156e2df8718880f35946858d5d080e13f44c8440f92d212c45aa8d9d18b9101e6b281a7152d0a764728e9703f50a1e1438deb08ce34b2143c45f1a9105466c2845d1ae5051e2c08d9d163902563258287108a051c332829d0cf6021c33187ab012a2cd44e98cd31292392204ac095240a192c33185d702a2101c280852b05be334c25988cb19ba2044a4b44078f621e244d988c482a3175c87e92050c96198c3d487590f621e243d587511386270446a89bd25d20f9428089bf0a563c7417c82df080e21d204ac64b0cc61ec43c487ab0ea219ec24687dd10f22cd4207877d1f0e163c23f8095218a156c22c882902a242223becb350cf61f7c724877d1b5609a459848798bae410c3ef84b310f2231666e8d1314f11f9e87e924d048a0bd418288248fbb270c4e089cf12b6144422c858f287225cc1158219244d0a7624184b701d2037c3ee93b7083a3e6c183829d10391f7e6678ccb04d229da332c64b0fbe21140a38229240a021c33087ab050e199489c82df19a6337c3a8886b13a519963259205010e19843d5867b13a619943f38b290b82103a3f3c64b010e19843d487590f621e2433d89cb0966231475987e7049e260a462c0870b8234541278b228ccb192c90286610f561d4433289b31986336c25984051ef6033c46249b38f621e243d587510c96272c259886b128720a416f80cf1257440c42c42298b9e16644a089370452224e9f284f48fbf051c2e7884509061e7e07487dd0c661f7a0a3ccf919be192c0a380870cc61eac27d863f0f3e24c461c479f87ca334a332ccd50cc9051e4228287090603a425b8417083a192c16f83f107c603a4043863f0cc6110c3d5889313921e7c671814706130c2443a41478e3e1ce465b85130b7e0e1c0a3929e908b211494882870cf6192c043863f0cc21eac3d887a90f121d644a189b31fa624ac5b188a5218a170459a8973164e2c8c465824f05be44e468a492b9256337a522c2df0da124ae4a182870c962114043929113663f4c33d865f148a24ac862949717fa273c66788cb05be1b62495cfd3252219843d5875114f6092431c883f1256216253dcfd3252219843d58751019e20a441f4a459286175c143864b108a021c94886610f5626cc7e987a90eb21ec43c48751267e23544e588cb10521b5616f80cf0da9272e64e8ccb186a29da4d9c0e922d6272c33d808710e226ca4e5c0df077e302a438c8a501bf21c487e80df04924edc18688249287021c32588452522272c33087ab0ef6291464f8cd91286330a522c2871396021c422864b252233e47e98b029397192c4228287121b021c8b59291121a021c33d8a7b1365243607481f1121319843d5877b08860b7c96584bd0916219c4d4484593960a1c33d864b010e18fc33187ab0f621e245868845121a242466e8b630bae29e48218d1292133f4c32586630f621e243d587510cf621e460087511fa621e43be8909158209a44c18f8707aa291243cd0fd10f2092431c823d185921e606780e501ae20a443c490d9fa6192c043867b12822434596c8a5218924362cc890d1815250687e8940961b272c20cc0e9090e0c061808edd08321a5c9544b038cc61ea43d5867b0c7e358a4e5c2870cf6192c043863f0cc61eac4918fd313961cfc53dc5bd19f1272e408864b124633e47e988450c96198c3d587a90cf618fc52a883e9247198c3d5871f0c7e03a424390591a6a0fa646283e891ab26f44e189c1049e272a289c67b0e7e528c811451192b6273c13489ca87d313ec33d877b0f4224d41f1908e850f144425d867b0c96021c32f83e9050e235407081630186113c00385131e562cd486284a519d122c617c88248a27021c3258511050e038425d81630186113c32f800707d2235433d8bfd198212c4862444f81c212ec0b18169091a361c08d80431e2e13d40b79360850f192c043828707f2113c90286610f561dec018894319f10e5e2e88c191da20a841cb8080889f14441f4828701c212ec0b181250c96021c33187ab0ef6144c79584f5103613142278cf914f6223a289c0870c960a1c33187a90f5619ec28984b1196e2f2c612428787d2144425d864b010e03840b1812501862c0c49188b1240a19846138bf70f5608d414348b18976120c872928311612c0e246821f19a5248e7958917240a44f44254917897605a40428f2b1c06120c86190e4909735a466443e98a2212ec32580870d12198c3d587510e3e1e3c1f4885d11aa212c90280e102d2245c58146d98baa1b64a3b491781b6021436882df19aa100a425c4bb27da1234070816902c6030c08d8d8700863c5c7c383851a0e4fac4258ce491ab334c42ec4bb01c6120c76e816321ca030c186928328250fa61f4885d08b2337a42ec64b010e198c3d587a90d1219ec31f8cf914aa337a289c0870a221dec38f885d0c9618fc289845919b2524c65845138a2619ec52a8cf887d3021c28886890c96) (ReplayFast.packedGroup 6 0x198c3d587150556175c3da8725291a043c02883090f621e243a885f1072e181a155c10f0612192c04a80870cc61eac31f82ab07fa16042598a1707ca28c427d8931137516062ec85098c96198c3da87250f561c54207d48d18dd0ff608783091b510e5e25086a111c6318c1508297072e3cf2155c10f00a20c2404a80870556103c1fe85090afb16f42dd8e408a13192c33187a90f5619ec31f90c50d4e285c52a81f0881f12e435088b30a121fcc1508c23072f3d3c08b825c8557043c18480950c96021c33187ab0e2a19ec28481f1050616fc7ff857d1af604a4059415d8b7a365a087c05125b2043c127805101c212ec0b1810f072e3cac04a808706122e04155815d17090aae32586630f521eac33d863f14da43145568a5527bd043e04a864b010e198c3d5871500a2038425d8163024a02cc0618ea325b20c243da87250cf6197c087844f000e036c5c682ab0d1229a4207821d1b320aba155c64b0cc61eac3a88a6d218a2ab45f992e92709036e00380db0492021441b8875109218bc11d86d11e7e16941668ff921e9043e04a864b010e198c3d5871500a2038425d8163024a02cc18487a90cf6043c423939904660fec637410f812a192c04386630f561c5402880e10976058c09280b30afa0c2433d810f055643122bec5bd0b7e315a155c087140e1f5c509410f8c9619ec882899d21890146184864b012a021c33187ab0e2a014408785810556229440889ab1b3a02cc98d857d028612ac4bf48118c96198c3d5867b218a17042be8815124e17045b388111629249e0bc931b164120562e0897112f620461f281468afb2c444bc857d16b90aae2ea864b0cc61ed439287b10f121eac3a88715291a26ac15594970c0f181c0988c7a8c0f31b46308941267e30f45358c3518d116062c086068f8f050c4bc4607810e181c34486850ee61f1c6d684b3095642f44bf47c78cf61da460b8aa9217a2d723b4c95f217a25e2303c64b010e19ec30389d527ba4312303c64b0cc61ea43d5867b0c7e16f4429828305221bb452a897a8b03021c2ec85810c96198c3da87250f561c542d6d48d1355160632580870cc61eac33d850903e243142c085ad18ea28442be8dea8b5b0f9464781478c9618fc0a3458198ce3efc2be8a008a13192c33187a90f5619ec31f85bd050620fc52a881087fb19ec732828306530a44505410f80a213040708e89021e093e2ea93990c7208f411d852b05f20c2c016415d8d12192c33187b50e4a1ea433d939904660fec0ae8d9d052e51f4157415d962242f4535410f821e01443c08a51010e0c2402887810c96198c3d487ab0e2a19ec9cc823307f60a12087c087012a0c2402887810c9619ec08790c50b7a2942087c64b010e198c3d487ab0cf618fc3438aad27be295453640518612025433d864b010e01440878d6b049e22940ae90c4849f35ac32580870cc61ed439287a90eb21ec43c487ab0ea21c5433d85d7291a0aac86294970b7e31446278c5d12824cfc61d824f18b10aae41f88110263250c9b4410f86120254043867b021e04c40ae81779af20a0a0aec64b010e198c3d5863f0b8216fc99e8b4b161e0f940a3c8150b5a24c2098c10f25ce0252087c0e100a20c243258095010e198c3da87250f561c5432f8d870bae0924a4686390a560b7c003810f028e04c4691917507a631520a3c67b0c96021c8628ba71a81043e33187ab0ea21a248ba8c6526d231ca028c309012a19ec325808700a22cac0068d6b12d21424862400d965619ec3258087001a051c5fa400d81c2192c33187ab0cf618fc27d8249046600343d083e5138e0a0c1c090bd1692508c5ae405180a20c2404a8087021e35ac33d815d12120a0a0aec2911461043e18480511ad6192c04a80870cf616f4862829113b50146184864b012a021c33187ab0e2a19ec31f80e1021e05740bb80b3102a04940b184a105062c942df85ad00a235ca0bbc67b0b02347c62b415d8b7a275a087c64b012a021c33187ab0e3e0a240878c8518ae31d463e89270f8d043e04a82890612192c043865f10b60ed44bb810f12e63292087c64b010e198c3d5878f293a0384124823309f618fc33d87a1061212641c2823b0c7218ec69882df0ba63d543b48085104a0aac0ae84d1054207640fa82dd065a0ca440385ef02ee03c408790551ea20ff432d4499a7e2082475742ab81c202540438249047608f431a88e30542058c2e980c32652029c7d681af072607d4305860709320aac7e7497798ca1f5c62a497385121a2433187a90f5619ec31f8cab07aa29546284309861200fe074803e92d3021c59589d52189256e241800e90e3010c9fd430986120efc4384879852e4e82438c0950c96021c18488210fd203a406f867b10e243142e085bf263225dc2be8b0e90e30c244109118861b4edc965830d10391fa6074887089e713cc2e0913716ea2c5c2bec17926350c26043809501d215f43f4905910f2235418493dd010e0254074857d0fd2416443c88d5061213ce33d828309e619ec31f8d9d052e2dd47f78980929304940598c8e861317640748ab9097a418c18492ca8fd315f40748095010e1fa432580870cf6235488f90c5121316fc6cb48d58cf6192c2de949d05060b7c25092ca8fd30a44074864b0cc61eac38f8879090e231450889f104161fa450d48c58c7e))) (q (q (ReplayFast.packedGroup 6 0x256043864b02a219ec02893011816025452086610f621e2432f8be10396161c13488f1031e0f4c9c241cb800e173c23d818f0b3223c40d38fb923e105460a891350cf6192c04381cb1d66087e2df8cc08397054489a8095010e014434381cb1352296c0e9c3d10915072e32586610f621e2433d8941135e144445a8a65186209a465c415180a202543258087260203841248d870c72198442c87ab05be1d440a8801b196633841e88ca082a3331c65783d11939043e31f873f117a12c465a40dd8cf6331c65785bf095a431204ac0510cf6192c04380dd103602546758cb7095a4f7c75940958c96021c0879135114a0252087c64b010e4c0453a92a481bb192c04380dd226a025406e8051010e33e432586610f5628cc23883fc81bb014433d864b010e4c0406e810f0ef232dc2df8eb2821f03742de80512602038433d864b010e1984759949d0f56128416f877b1d12013c0e9884a81bb192c028808519f1013e23d80e12732013c31d862f0c72037443a4085810e19843d5877b0d0e4c04070865f09f6145c16f93990c7618bc31c885b039611ec06e804f10ea01b403480971cc607ca027c08500ca013a06ec32b088e4e3c16e40958cf618fc3308eb30f56144c7ff40518c96021c04a86630f561ed438a872500a2114c08780dd09720544834821f050e1df447b428781c23a8c0b180c3089e523a10fc45320d21754a46860682a30254028810f0c96021c33187ab0cf6054410f8287072e0a6422c83011422310c5b443018cf616f422183ff21890a66043809500a2043c0a8821f05090a1e043809500a2043c06e8151043e12e4229864b0cc61ea43d587150cf603840b181d1024a2e040598287051e43149cc823318de0fec647428796ca11645b7421f843e16f4184421f8f02192c33187ab0cf6087c862858108b21a9c1ff84431421087e1488a0b08b2285a0a8c0dd01d2114c10f40dd88a6192c04386630f6a1c943d887890f561c5433d80dd068241a471d828f0b823cb448c828327661394632845918e503760a880dd07d2192c0a880dd09f616f422182df0cc61ed439287ab0f1e1c5433d85d90b6e523452c86a7154d0546229864b01d2217c8299153050d043e0288453012a043c0a88301080e0a6420785c10b7e4cf422c8b4a881f0254028810f08a60c04203815105321f741cbc291051e1bb422c897a8533021c07487ef05320e5c2e085bf143e117c5a5429985220a3c14c845f12f50e5e32586630f5a1eac33d863f050617e422f8a0d294612a46b74301821e01443258095010e198c3d587150cf60c0471d8a8d051e3cb41418415154d0c060a8805108a6021c074800f0fd20c020a8c10f00a2114c3258095010e198c3d5867b0c7e2cac0a8803f080e103c37683970dd21da468b94a3217a2d22207c77b0cf61a9c408440789760384751887102c505460a880dd07d338ec85e891882a3114c32580870cc61eac31f80e9080e0fa40a8440788a6003a087c0510c96025404386630f5619ec31f810f080e15d422c840f0522528c35385bb1ae9103e028857508ca116404a810f08a6192c04386630f621e241a0840f080e0ca42eb865f142a227c4b085bb208609a44f187dc8aeb0254028810f08a6192c04386630f621e241a0840f080e0ca42eb8d410fba0a442ba87df12be410c1348a02881f03848a28ea31b0e030ca4744078c96021c33187b10f120d0419484530f56197c31f8941267e36bc203845908ca227c4978d0c880f192c33187b10f121eac31f87df125e101a1a0c3290bae197c39a8941208636c448c826906810ca607480de821f0144229864b012a021c33187ab0ef6103c405810f0d7220543ee82910652204622c881113d52056074821e8d73043c028864b012a021c33187ab0e2a03844ad9145024a02cc303cc6f08b231ea184cdd108b237e2087c05108a6192c04a80870cc61eac18484a1021e181c0a8410f80a20c2420a8689081e114c3258095010e198c3da872501c2043c22182df21ca24646d88879154d103e0288453012a021c32f85d3081e36bc3cf86b90d0a24ea35cc64b0cc61eac38a867b0d720a2405982830b7a16fc7ff81291af51ae632586630f5619ec31f86b908b226b414894a30d4e16f46b94811a926284235cc64b0cc61eac3c7867b220a431414889e9140227f41c38498881f0144229864b010e0c24250840f223e181e6b5844301d24f2a207c05106121054229864b012a021c33187b50e4a1eac38a80e1021e110c16f90e5291a2a9a184c05108a6192c04a80870cc61eac33d830902a216f4862829114b20ff631f80e907d1054631f912b0522528c0a8430980a2114c3258095010e198c3d5877b0cf6038408785bd09f6110c86282df05124394553889d1f89043e143801f01b901461fe86850d12014408783090c96025404386630f5619ec14284b31316367435c42858c96021c33187ab0e2a0a121fec051021e0c243258095010e198c3d587510e2a19ec45282830b820a1440a8b2105562dba1cbc087267a1bb486242ab93b220a2028c10f0612192c04a80870cc61ed439287ab0e2a0aac2eb948d00a20e5c1fe84b313750ff632586630f561c542eb87b50e4a103a1cbc64b010e198c3d587150bae1ed4392948d0ea21eb4637867b0c7e04c463c8c11135901463258095010e) (ReplayFast.packedGroup 6 0x170459c41cb83960034105c4c103bf0384744824e83970374028800d0632072c452881b0cf6192c0438663218a1ea467c8cd309660fec11a89a48397003402884c101c2072c0e9c16315be3cfc9cc41cb81ba206c028800d063219ec32580870396290485e8b388397206c64840dd80a2003418c864b010e197c3c080dd21fa05dc06780e501ae203442486d105be0be4412824505fe04540e588cf03a2169415086630cb21eac2bb875107c6334c480840908ca077a0e5c64b0cbe3f4c65186610f561d440c78cd282ef176412481770c723b620c7c0cf01ca035c522840a82ef43f412488750c723c7200dc5ab0daa006a0aece9b0649037600680dd010e33e432586630f561e3c2ec84b902a3110c16f83b7070a126206ec051001a1e0406e410f8c7e19840a887aa81bb021c06e8cf90c96198c3d583190cbe18fc3ea83191fa616f40a883e7021d054627d867b1d0a4e2a087c9c511d630aa06ec31919a503467c98442809f11dc0e8400d80a20034027804301a205745c6867b0c96021c596404388ee12ec0708ea302c6010c47f40d1801a014459d804f01a2229488680870cf6354414140d18d4211dc697404f8c96013c04386630f561c5402880d10bae1ed4392948d001a025459d87ad0c7e043c06e815118bd037606e8d6c821f0a444dd40dd8b7e228a068c64b009e021c33187ab0ef60144006867b16760374405810f02ba0a0c14880d1107d057659d8da8821f00340288b3b0c96013c04386630f561c543bd80e1228a04940598c6f02ba043c0a8415d8c96198c3d58715024a02cc62f410fa926281a06ec04f010e014400684770cf636bc06e87e1021e0a0c0a8815c821f192c33187ab0ef60a44068c0d113f10376028800d08ee36bc59d80870cf6441441f910d050502161a98006809f01440068085012a013c23f80dd0cf6021c10f8282812b11dc0708094810b03740278087021e021423f410fa056349a06ec08513a60a3461c40d1a92607c204acd8712410216006804f010e3e3c0709145024a1eac38f8cc12676334a027c00d16760142006c0510cf6021c006804f010a229404a8a8d1ad60a0a04ac087012a119c98c828309423c2a04ac08701d23c2c250828316563b8450f4085809e0034028864b010e4c0406880850cc61eac38a8095021e054406e8b4c821f2d747968c64812b192c33187ab0e2a118c04a8b4901bb3cb47e24085809e021c006805126020344325808481a32ab4231887f051223ba027c00d00a219ec043804f01ba03446b582830b7a16ec2df8be7021e36146b0894108ca3442087c5bf08ce118c685894122090346043845301d20ca47858edf0942034416f8ec91b2d0376027800d00a2192c04380dd0522198c3d587b10ef61e24087817713fe27bc232949313ba082c4b18941135e0c5c1348a2482ef118c41f410f810e114c07483291dbe0b7c22181f081bb197c32580dd1946198c3d587b10ef61e240878463196a524c53e8801128226bc18b826919d9043e325883f01bb114c0748edf05be0ca42218cf8809f0144006864b010e4c0407080dd0cc61eac3da87150e4a013c08785d71b0e523426a410f8c96198c3da87250f521c2c3d5877b0cf6043c8018283070205dc18081511b0905de6df8c65111e0a5c804942a821f118c14c404f81ba03840289301001a0a240278d8709a9013e06e82890c96021c33187ab0ef60144087804f18aa524c642404f810e198c3d5877b260236fc6b08867009e3482087c0dd05120144980800d09aa003423180dd0512192c02893011ba2013e043930108860b7c434804e81bb0034028930101c2197c6518d871002192c04380dd08c613c465a40dd80a24c0432580871112110c16f804e812b19ec2df8998810b19ec33180dd0f56118ca0b810e801b014433d864b010e021400688a5012a35ac6a88eb2812b19ec325808701d23c2c25080d106123acc2e0882f05f50036042809500a219ec0439301001a072c0bb8087012a02140289301001a072c0e9929b0f521c2c20f85c126324cf45c68b0f148608d4830818f15562d6444841d38cf616fc0a88283095a2d746ce8c648397197c144828f17e628fc58a83d50396161a0c7d29b0f561c542e0933d161e0a5c059931b028e41541f3910e810b025494d87b50e4a1eac38a867b0c96021c042818f0bae0ca4a468d6b03a63acc2df929b0f561c542eb87b50e4a523462f41d3852226c44d483d5136e25040e9418f810a19ec3258087031e0c246b58eb30b7a2422184c0e911aa03446cb418f810a014404a929b0f56192c0438291031e28cc0f8418f8d121a1c0ed8739010e11c40748edf118a0b7c8d885530416286c1c39289075a0f4448f89df06ee40ea042c051012a4a6c3da87250f561d4438a864b0cbe4c0407080850bae361c124948d1af218e442c82df000e063c4eb94972035063e0c7801b187e32041e98c52831f32ac50e408580a24c0433d8087010a063c4058176831f02140289301012a19ec32580870ba6063c6bc815d1d650a6633d910502ed063e94d87b50e4a1eac38a867b0c9616fc0a88283095a36fca468976810b014404a864b010a27d20a8c67b0b7e12c414140958cf6192c04381511816025489a88a51d6502560a88c0b00a219ec3258087260219843d580951d66043c65784ad198d)) (q (ReplayFast.packedGroup 6 0x192c043825700a2198c3d587b50e2a1c9400a89ed05320c04259814318d50c060068e3d001a022c028808713da480c1418cf71ca202f412b800d0116014400a920313da18fc0278e011bb6325422c850e8533003451b40158bb2120c00a879f04d301b403492e2802b03a4241933704d2005445f426981d22ae443a42578116003402889ed04d2192c04386630f521c2c3d587150532095c6434299810e05e49038eba84d3192c04386630f521c2c3d58715136a095e94a8205285507c63a88312817b00343258087017a198c3d587b50e2a1c9412b85d7291a316c006808b0c9602f404386630f561d440f882570e2a175c3da8725291a26d45ec82690b8a31ac6498941188e31fc142c465003509a604382910469095e12b800d1b41095e464800d1b4202f4043800d0116192c33187ab0f5a07c412b829117b20a0c310877b1c7a22746ed425797b21dec4f98a2d140a172417489ed112d07c60f8803f0652095c4648da084af192c04386630f5618fc12b8d89095e23ac62d42578522021c25a8235a4060a0a0f8c329010e27cc516803f0b92392c4da89ed028f19fc14140bd8116003432589cd197612d405e85d706523334673926f028e17146808941267e329c5408cfb08ca412435b801a828f021c51190c482631164087ce69026102f6045800d139a32ec25a8cf50b92273432580870c7e02f433140dd8ef61d4428b8625081102f63d588eb1865022e0708f2b01160034028864b010e198c3d580e10e2a451409280b31929022e006864b010e198c3d5875101164c0405e80dd1b12359c23193011ace175c00d8d7c81bb02f400680510c96021c33187ab01c21ed439287150cbe03742e285d71b0e52340038c9281bb02f42eb864b00a2021c33187b50e4a1eac38a800d01ba523464340dd817a175c0459301001a014432580870cc61eac3da87250ea21c5425680dd08c6523400d8c7e81bb021c06e40bd801a36840459301001a014432580870cc61eac3bd87ad021e386c6e185c905d212c405e410f801a043c2e48e3c821f12b40459301001a192c043810f08c60372087c4ad011600343258087021e4c04325808718d628a4a41408b801a01440458147046a362425581f0846b022c25881470c96021c33187ab0ea2003411a8def049f116409842358962014400681f188c6175c32580870cc61ed439287ab0ea21c54098948d18ed051e0068da10c96021c33187ab0ea2022c00681471bde215c70d41478c96021c087c8d91c79022e006808b0652376a045c64b010e00340458dc31ace126c25680dd98d628a433f90c4817b386c44b8289190d022e25f80e300a200346d088c925960b7c04584ad1c55022e32580870cc61eac3bd87ad1c7a225c1448c9480a3340c006c64b010e19ec028800d01ba198c3d5808b021e21940a38285017a16ec353894b0506072e2528a20817b014406e80bd0116043c0068865028e0a1432580870cc61eac33d8a3917261a9a0a3c00d0416043e04580bd0c96037404386630f521eac33d8b810396051c353894b0506043c5e589ba828f003402880dd017a072c18c8087028d072e0068051098203840e9805101ba192c04386630f5602f4045930117021c5433d828525ce22f457a408b817a192c06e80870cc61ed439287ab0ea21c5400680510cbe17640458865039605dc87e80cf01ca035ca468849101a1b4416f82f905fe209412285a5022a19640f888cf054231bc63190450aed07c64d584d5031e20fca4b8c6c8397022c006816781c205da045c00d00a202f406e8087011615f432586630f520c640e581470f5619ec862810f07f608d463141478c96198c3da87250f561c5441f814702cd072e14882891375059e33d883f1cca0a0a0a3cc6f1416050e059814302cd043e33d86a71461022e006864b01ba021c04540bd8c96037404386630f6a1c940068051083e043c43281470396229402781f1049e1f6475d8b7d0c96198c3d4870b0f5619ec23188bd02f202f44b8424f92f22d74588821f82f2461a0f8c64b0cc61eac38a867b0b823cb44d5828283970034105810e817b0a5c05e414780a2003408788650ba2192c06e80870cc61ed439287ab0ea21c5432f8cc5039625040bb90fd01ca035ca4686d105f22094122811503a213544d5818e817b1c5432582350166051c12b80bd07ce1f020e5c8650ba214220b3c65b05610546036806903f1043e06e800d00a219ec3258087021e054402788a50632059c86285bd0b822d7c3fe84f282cf192c33187ab0e2a1ea433d8773135608d414b80b31e5a0fec3e38eba82a3043c0b38051001a013c26080dd021e192c04386630f561c5433d81cb02a24f7c45e81f082a3174432586630f561e3c0a841f1990a3cb45ba41cb80a24c04087828482cf16f49ee410f801a0144027808700a2003406e81670ba2192c33187b50e4a1eac38a83190b5a072c08786870b7a1fcc75d8a3102f2387a087c64b0cc61eac38a87b50e4a174418c85ad021d072e043867b107e072c862410f8c96198c3d5867b0d4e0a0c14481f110f626c41f38463021d072e2de8dd082cf192c045c6630f561c54260808b01a203844a4816681bb0034028831901ba072c10f8b35114a19ec3258087218a334c25989d2843f021c3258051001a0c6406e81cb009e3f4c452867b218a) (q (ReplayFast.packedGroup 6 0x128433380d10f5603a4422877b153e24d416f92ca81a3199c3d5878f0ef61a1417e875309f62c4c49a40bd82ee43f4926824501ca22c200ec015001a19ec043865f017a0efc068861f01be00747c38b510c8e43142e0821a81bf00340438015017a034430f867b0cce3e043da85c10e4a2bdc580820b12de28f40bc8213056503461df85d50cf6197c0bb80cf01c2035c07286d1031e0b7c17f801d0cce3e043d585bb0ea2102c5d78be3132a2fac0bc8157267e3afa05ec28301a2003433d808701be06242de80bc853317842fe40df81a2003433d808701bd0a0e0688015001a19ec043831901d2416494780df9f0216f460a40d1802a0034043861f01be0a0c0a1818f0bb235fc30e80d1046b2ed41448ba282872ebc1448b9c81bf005418c88450285016e91c90c4802b003400a805b172e2084727405b81be016c00688d680b7021c006801501be016c33d8f810cce16e42df87ab179e1d4400d8bd280b7037c00a800d0cbe08d4476801d053207b42eb8941135e28bc5a8805b0f210a6630f80e11b0d08d60438667001a08d4141cbb305122e8211ac00d046a063a12bcbaf0522265211ac7ab0ea2037c00a800d0c3e175c11a8289173a006c5cf4235802a003430f80e10cbe361c5d680071951037e06f8015001a19ec043823501d20ca457d90c51f02187422985691dc23b7c16f82571776119c5ea42578cf618fc12b899b16022ffc1c3874084af18fc2339057178108d633d865f167a4c049478f810b7616fc4a88bda81bf005400680df065207b206fc00d01c6037c30f4015801a0054936921084371fe458040158cf600340288087002a3e0446b8087001a005433d80511f02114c07485691dbe0b7c69441ed96da263a00ac015001a063e4c68bb8828700344c6808724fe248c4864015802a021c00680e100a219ec7c088d71f02114c98090e505be0ae200ac087001a00541448143173a2e845d180d51735062685b8be48287038425f92cb05be4c0400680870836110c60a4015975a00545da40bd91ae3e02028c5bd0b7e2f5a00acbb301aa2ebc9808bb124fe117469b949d05ca2eaa006c00d0312005402880bd0c96021c33187ab077e1a0c34286890de102f60c4820b00a3005405e8189001a192c04380510cc61eac38a8571094203841a081ed18b612c463540519976129c6734015802a0034325808700a2198c3da87250286063c51a8b8f0436394210fc4b903bd050e0c48143077e192c02880870cc61ed439280bd002a0034105804f0efa349410f8a37062e08d49038dc6846b192c04386630f561d4438a8a6f05562aea10fc64b010e198c3d587510e2a26145b08b1b05562daa0a1c0151aa20054006821f146a050a10fc64b00a2021c33187ab0ea21c5405e8189002a003432f84bb01c2010c0f68163080e0494229848d0166001c5c6821f051e3d6c1d78c6b0c46316a10fcb5316c22dac9748b4083db424442e40bd831200340f680bd0ade0efc0f0c947095612cc51340bd802a00340f68a350312192c04380bd00a2198c3d587b50e2a1c941df8235050607846438b77052e095c94a41e18c96021c33187b50e4a087c0f08463146e05e49d9931b14dd087e58d821f130907865028b61178e2aba05ec015001a07b451a864b010e02f433187ab0f6a1c54392823505062c6498c8297252a0ac4157817903c2261211ac64b010e198c3da87250cfe351c4da8c8702f24ecc53740bd802a00340f68a350c96021c599938d017907b60068189031e082c4108234831f00540068a4b0312063c105864b010e198c3da87250f561c54901828316320a5c94a81fd055d063e00a800d149606243258087166649bc862820b2719062600a800d0c96021c31f80510cc61eac3da87150e4a07b451a8189145a2dfc0c78c8d052e4a54475825783c20aba0c7c4a91c15062600a800d03da063c3258051010e198c3da87250f561c543bd8257062612841848189064a12cc14c418981d2120c20e82df0a3e20cc0c44313801a00540f68a350c96021c33187ab05060c4c8604309930a12a45b841ed831e192c02880870cc61eac38a800d097603840b1812501663234028864b010e198c3d5871501c2063c25d8163024a02cc75180710e06005400681ec831f192c02880870cc61ed43928015001a063c1848a2d16fe386c0bc93b315b10c2651a8381234a0c221c0c0870b963b045bb8b1b02f2409a184ca350c96021c33187b50e4a1eac38a90c1218a351c0cc8a4884af172c5c7418f8c96014404386630f6a1c943d58715002a00340708a47031e32343f28b7f052e02cc94a82af024a078486284a102c5063e00a800d00a2038432580870cc61eac38a818f09820c2412b83250956321c1a0d35f01650c9632580870cc61ed4392831799fe2aba12bc00d002a0144523864b062e1a0412b4317810e198c3d590c1218a0c4e33f8d47033229ba184c0e1031e0c062608e89007b2ae401e8eb883db2c6c0f68a6e84af192c04386630f56214c5c74235982612c42558d88831f2cac52393d70287021c11a40bda4de4312045c89921890056006864b010e022c05e85d9002a0ca40bb80cf01ae039436882df05fe050c33187ab0f6a1c543a88725291a26d46358c470966119420541438652021c4e68ccd194e12cc2328e69031d005605e808b001a) (ReplayFast.packedGroup 6 0xe1c56341e9833207a20c7c18f03da087c6ad81ed041608846f0420b84f215cc0f6820b04263d0c0cd8a091bc228ec702824b019e03940c4821a84273784109822188ae381210fc18f03da356c0c7820b08a607b41098a3b08a607b413c85730496033c072811304c6066c5048de10312086c1e98d768313526413c924d0bae062210dc3e50b7619ec4838de28427378451d84b304263d4c721421387ca3812105ce5503db09e4352848f0ecd063e0c78d5b1c620f5c72a41d387a2368a0c7c27b2852063c0e98279213e163422990ff1c5e34fc6fa8e1f053e37220e9c2790d3e074c13c865312ba4db42f581ed0eca18ec31a86391f5a097c3808439216234ea0f6d36d0bd6257413c86531dca035c072811304c60a9c04f832703be1c0419c82d71eca10e41eb88771c29077e95a825e80a709e402941d39abe092a0c7c279031e014e0298872831f168434f82790582010c125924d0bae02f4110804903134ce49ff4157a6f23e220a1ce3304bd04c6034806f0771043e1ac915a81bf190448740dba492476c29b9256818f2fa455781a71ba5025613c80bf06fd01568b992fd0d3e09e402a909f257e21cc247862f048e044c08482c11ca2355404a83ab045a027449c833f281e350a04ac27900aa427c04a85850ac1025613c8055257e123c84f92fd0129015613d80551aa902560f083d71bde370c71082511c350156a14809504f2092c247869f1abe0a5472881e1146e4bf41eb8def1b86302470d8f230e9e4dbc7038055190d0256a148d5504f2092c2c68279036a044c97e8095183637fc7228ae9034e0c7c7eb91d106b24fd48e74095891e02541eb8ace812b1a7c13c82c10b1a06d424792fd1c020f5c1e98e211812362418f81a7017a4744116809d067d016e4b3828d14dd013e70d8c870cfe013a028cc95051a28da027c6430f461dfc17385170c4a3bc2021c2c1127a0afa00ac4b30cf616ec00a403f941612a46de401d81c6245a00ac6171d65003600a800d18390056006801d002a010c44d4015801a013c00a8051003a00fc33d80870086025402d80db03da48e406340db88ee19ec32f90fd02ee02f406780d701ca090c0c782a1101a1b4446780c70b4a0b7ca3c85bb10c22fac06d8bc280b7005404a803f0baa010c006804f0cf6021c7c382ff261a4aec06f81ed00b5037e0bb808901ae1b4206dcbeb08ca2f2204ac095001a013c06f8043003a19ec043818f018d0256006804f01be010c028803f0cf6021c31f809503da43149fc930d17722c2c58385dd0e1d0256006804f01be010c028803f0cf6021c4d7930d021d010e00a8051007e025410f8042818f3e045f784651799013e00a801d007e003432f80851136197c00a803f00a2021400e800d010e18fc063804f03da2e243d5867b0c7e198c986889516162f744d19139070e0b7c3a040c7801a014400a865f007e02142e78477003a021c4a0933f261a074433d8663021e1eac2df8751179e2f4c1428bba80a3031c00e800d11360142063c051001a031c2528c02818f021c02884a1007e00541438453091a03840b481630cce1ec435a865f25b2036c063801d001a2ebc5f5815715f9031e028801d007e0054006865f0452001c44d40518312007401f80150cf60034043805103da031c91c8568818f021c0068015007e00740c480510452031c09881430b822be44b78aff16b6232c32483e50cc20b7c3d491390eb22c1498b84c51831050e0f6867b03a6050c5df41d383da204a098cbdf15fa26545ce8bbd0c92170422f88b4818f07b433d8afb03a63d5c5d8899717a22efc232871880a319ec0ef805102ee106c06b80e5031e198c36890c50f560b7c2dd8751133e2fac4358bf880a3175c33d80df04160144098899717a20a4438c90c508ca031c8219462826319240984051a4fe0142105cbdf04ae222a0efc6a103be12e40bb86ff0179077e99f80c7128219ec0e986630f561d4408785bf049e2f42087c18f21890146028810f1761074e33d8baf17be2f3c4ca8bbd08be156a0c4c03f002a19ec00680870cbe12ec070828702c605a496c8453091a001c06d92390c3e3e020abc5e11f41050e2328f8081bf16ec5c540d1a602217201fc00d002a00fc06880df1136128407081d281bf003400a803f01a2226c0068c15007e005400680d1010e038433d841b0cc61ea4124823307f62fba068c4a10d0a1a24043863f09062cec074841d05be256c42889350eee264c82c88c7150a2fc4254899680a32ebc22c8bb0807f00740068087007e03440288c15002a11dc33d800d010e18fc2de8ec91f821e8c86282df17de4c344878bcd14c64efc0cc859316164fe42ec829880a3021c006801d00a2034606f80d117dd037e5dc8289175100fe006803f182a19ec04385bd0ad100fe01f800d00a3063c3c0861e807f007433d800d010e014401f8f81218a0ae4527864917a20ba45ef403f801a08d400e800d010e106c33184430f561dec01f828902860ba45cd40d19a5230541748bdc807f2eb4a498bae803b00fc00ac0d1003a128400a800d077e077c17e40d1802a003406f8087001a005400e80d102ae1d4c0c484ab160233f452b418995fa33f45294157810e003400a801d01a21a14344867b02ae2a7c3918cfd19dd055e074830081a3034406fc8d7063203a482c928e81a3))))) (q (q (q (ReplayFast.packedGroup 6 0x82c15e863902560eac294819b046a241410d40b784f2092c117917304f20054122814326a202dc9a04143802a09e4122822f22e603940a18335268220949268154828707cc00a827900b6196411782450c76184c0729499047614042ae81430a464ffc93885ea8287091431d850124021a4c0a182be845f016c13c85a70256082e12281bb047606ba0f9c27903e6092a0cdcd6b075e2a245498a8b08c6066a0f9c05b03e6169413c82450c7618bc8ab86ef0256416c34982c0825704ac1da41f380b609e407282450476082c41d806d00d207cc0aa420b848a18e431d80150cb20cd415d825f02871964719814303eb042422340b7866a1f0a02dc01525fa50a4351827900b60afa047c44b0489016e02d80a701b1016e13c824b04f239f405b81f5044e088c0aa80a922e60fdc3518279002a0aa40b684c30e223b1c30083b5061e182402d843d086a039406b86130aaa15940dd808e816f07d48b986a309861c4476383b5061e182405b4205846a24120fac6a31d6d07b62f385b483cf092431c91ca83c7133c26687fa837b082c575418f8a821faa02dc18f06be016a0cdca93151e2a1c548852d1ee1065e1ac834f2441050e32c814308a1063e02d835506c240b20c4c0290629055e17d830c825704ac1e883d7154104ae56883d31535043e0188a92802b1b2400a40d9a8520a9a02dc05b06ae0d6482040d39aae34641ea8d3c802b45cc00a40c78b9e43ca062c63b07e203641244095812a3f5a047c6ad011d02561a791d0811b02dc1da405ba4ee0d8c814405180a24cc47e581bd232101468e38d4d22fd005613c828500a209e400a805b01ca50a4122862f0476094c31c93930c6a1a8c15488fd05820afc12b8227035e42fc249808d037622cc18786ad011e1594595906f0bba099c56e8abf12d62bac5388aa3158e13ec2d8408fa2d244cc84281972059016e3518279018a0afa02ac7010dad014613c828504f2005435182c104f20054a14824b048a08f431a86091d8e031c09082790496091411e94290c6a00543048ec7018e03941138223011a4cd411d81af0c0a379441d80510d46124c6af84eb1166023c9b68ea700b60ed454a858b067e015404a81b91f2a40448058fa91ede40341ce81e6812b46748cd91a30a72352a02dc095059a015408780d300b5043e0cd8aec81a706e41a7919a811f09e435182bf0242023c24940c7903e426204ac0c700b60254087835911724384069911c818f0ee4063822f1f623db47d2842f0255031e1ac91ce812b0d6483c408f8a8605b46688ec680b708141068ff480a309e400a86a303da16442cb9429048a092c13d863b0c6a18bc11e823b1bca033c07284531abe04248ab802d11fa0b047d690bf044e1824302808d1d8e128402d80511aaa055c16f830f07320154063840b0e9e1d640478de7012a3fac1049014812b06e4867910701a6419a047cabb159e2b8456283e5098e4c5a02ad1db041246da028c05b00aa2d1c54a895d011e0b3c028408f811e230446181b92332450c8839067074e034a047d17720d6078c8db405ba6da0cfa02ac157059e066a028c1190871013e577824a802b09e41428014808309447bf4015808209e400a942904ad005613c8041002a09eca148095009e169c38386b2809f1d9431786350c7609e42eb808f03e90106229801504f250a43b28ee50476033c072805b00820554482804f0c5e21cc3e181b303762bac4b38aaf14ba2aec043864b2585013e3b28ee501ca50a4020815500b62414317863500aa124c2d286a5031d010602d8015009e01046aa404f8eca18e48e5805080831d9411d86390c5e18d402781890a46124c0208f1880b709e402d942900aa124c0f0c6a50085016e3b28639002a2164028804f1aa901463b2823b0c5e09e4a148453002a21cc14c8bd9101606bc0dd8aeb155e312402d86ad0fb5013e2af85a7002a123c2298e51009e170c1eb8e1a809f07841eb8dc300a2013a14cc4930e0e1a940ea92a280ab005402a428787820e4a0c7c27901ae357c1538c8903be027c193418990b2175c7568041a7fe012c1d9949900823a0a0c1c54b11e9005600a80bf84f20a1200ac18904f2092c067824504763a040c780870cbe06bc0dd86b3012a114c05f83ab0506005205fc18f04f23a040c4803104f2092c072824504763a04043865f055202fc0d7818303761acc18794990d5a0dfc8b49085205a42fc0cb9132817f09e42b99121092602fa0c1c279048a18d474080870cbe1acc352837f03064a8c25c82b7013a517c4a6833f04350a0e13c824b01ca091411d8e810505066e332834f0da647420c4c279048a092c0728e81031e51a414c85730c6a1a940cd818900850056043852d1a2e0a1c52f8a53002a255a14cc2791d02197c24980bf05760afc349808e84af02fc12b82ba850f192c5c680870cf614b475942859d02092c0228067013602bc153912083eb3d940fa408f84960394122823b1d02221c12b809b017a023c9ff42838db202f417c81551075095e0908e7f110d01e63218078823334ec8588d3e818b091c062811884a30d641a791e4849f3fec1a28ffc845f132c7ef40b7816e08ba11ac04d049508a681e8ff30b5e411a110c5db22da0ee210fc679068a1afa10dd40f0435055e0ab88f88437404c1a79246842718e416e420b9546) (ReplayFast.packedGroup 6 0x10cc75441c1a6ae4d2c21481c11eb102661e280988603026c11842fd869640620c4c0130311096e1e6825a821f043c4a240efa62a197411c83ef21aa03bc991810085f71634338424184821212080c6370c62140c32e8817020200b2120c1b104810be62eb90f2847f08fc21842418cba09020d6d3431882136a0c8c883035a163c19893bf1fb60fd424241858b9e3b4c0c28191036109c627e827085a70cf49fa852485171244008423f87de08fc431424184823b8a08fc6410962047a0e9cda705d23782069c0d31c5a074c6ab42878252312a114c2291c99095e3208f1a827f04fc39e407f897e038c03f423d814e17ba0f8c00d0d9201ba0a5c5cb04ad01be037800c81bb497429c91e080df021c021801100de1874325841b1cba226c5f7826511ae199c3d587510296101206ac7651cc23b92037d17301ba01bc34386890cc61eac3a8864101aa08f44758c8303e231ba11ec751141628840f8d04f0297033c772406f8cc61eac06e814b00de480c11e406f8c82170c6ef806f183e38540f88c9682970b9406e814b0c3618643258b0b181e268c1438a630b9612bc12b414ba2e60a2c0a5423da18a43c450587851b91052e06e90ff0cc61eac32f86412406431487b8b650fa62c2c59081f116e5037602182650021010e44680430019036611c82d28087021c36491730085035651588eb1915010e02182f901b24464a14808b1dca033c11e80d517ba363c6d289f918be192c231901f116903562e4814b01aa0ba403788d715aa03743d58ec485f3036488c9429011630545188e411c3e3744325901f08c622d4647404380860b9613c88fc847b08f43258bee81b300441bf848d01b205d427742ab84f215ca021d4290085052e06a87d70c96303a021c1551dca038402141018202052a0d0c1a105563f22116c89304590b769fa91b1079d0b5e2c79350858317d4470831f0fed06de8cb91cd036e485215fc01100190af60bc8bb8828f0a7c124408b8116051c00882790fcd08f66d48c6f1ada282c55a8ddf0cfe0a347774147911a0032045c08b011b23cc69882790019022e446808b00861754006801105fe09e4900408b82aa0032021c043001a021c1458b2b047a051c046808a85170a2c42689ba811b45cc6d4408b811619fc862861b0c9602340cc8b0a81172ea4590864b0332022a0a3cb2b0ac62d3c6478147182908f62968b2b12da2a945318a73096a192c33f80872189010e00680110eca09e411d823d06f21214021920085170a2c146898a80871a4c02142bba83e465a15cd1bf231606e47fa42b78b3236da142c28514990ace2e78599126d0ac62388ede855706847ee81b71ff90a9e1488fee850b373c6828dcf05090a7e06b80e500590a662d9888e852742349754287a2a20a2c499428584322cda141c28905222562133c58f2871097e3cb858f180d095e0cc808c84a352040d9411f85d2047a127c31f153908be3f893368427084c5ab85c5172102460b4809102c5086e10d89d1051a30da0cbc197049d08a6a048d5a844f369c25a8a3a844319043dc421b85220a244dc42138b9a171c6d141cb806620f201fc03f0966072a048c04b0121050e8898fe0817f02fc0a18b3684171904a484143817e050a102cd531a320e1c69c41f385121cfc34587210e3652320f0c1f303c107d618588b0812302440b4412fa1be446c05c812e8123024404d932883e70a2c1478c3683c32c7c1448b3683bf14d429991dc825718ec10940b7816e04ac71f419b991633cc14b8c0e82e30d2c1b0903882870a444c4412b8b8617246d1410f9082073c43e40d3a51a034a07fc489082e1a5433940bf85260a3c4e840b78b8a170c6ca40a3a03a0d3c92c408d8c821462037cddf08c638ba00ac5cf0a55004605f86c904f2004431a8244802301bc0088279002a11dc07f406f802209e42b9806f0446055411380110d4a09e400a82bf08ee04844678e7680df0044352808d254609e412280150f3601bc02d80a3249a43f423b820502e20362051c2790b4e1abc187820b2115023613c81e1002101be1bf801080b711b4792401184f2098c00840258d221a3c0409479050d004600a92fd285200443518279058209e41258011044645bc03780251e02055402d8279048a08141dc406f84f2092c00882790446009402d916f002a0cd419b822302aa091410288e88023009402d82790022023412585a51e0201bc13c82450c720814a5380e50146050a046c05b002201bc13c808d049501be036806902aa4284095401184f2092c02d9173004a004404680b680230044034806f02aa0ee487e87b6816f16947808279002a0914105823d0476081440680e510761abc087833307723e5c2f68aed212e0d64114408d804a005419a82791cc20912012c279004a1a8c16080250d4609e411180150496091431d862f016e0afc59781de804b45cc012819b0b4a016c13c80150496091431d862f047a455c406808d016d077e9b684d6811b0ed435785a503762b0c0468af115da0f5c9b9408da50e0d3c8234025802200940aa8de521fa169c18a808c833709e40cd8245002a19643e186390d460b0415f860503bd066e02d8279048a1f0c14185a682870edc34985d904420b02095c1550bb2418a02dd429002a4bf402d40b783ea114202dc0b700b645cc2d28279048a)) (q (ReplayFast.packedGroup 6 0x72e1cc839d029f51ac8e9414d8136062c0bd8076825b519c35e87290d764d2c01783a71cea3a54411818b07b610b40a6814f0b8e0faa058c00b23a202ac05681cb0072002c8e8805f239e02d435d86c50e9602c41ed83df073204b20d7c41f087606ae0c390d2825b13749a580b5013a44448e98939083e4552058d34b0072002c055805f239e02b48e08fd723a23bfc2f885f70bf6476c8ec8373158614bc29f886f081a3bdc8e9405f815a47040558fd723a202d401a805f0692017429786c50e9602c42f885f71586476a058c0ad238202d477f87cb23a6080c0fe91db025a46da02fc0ab05be02b405a837d0dde2a52005c039016a027477f88df086e473c02f91d9016241ac05580ad1fae1bbc8e0835d0bf61b0c005876d23a60f0c29785890a2a45da058c03911be10dc05891c1015e3f5c16191cf074e00e405a83d90307137449c40b1807201c477f809d00be476421b80b5042217ec0c1836f0161060e79788f51ab2153c307405f886e0db40c18f2e8073475c01c84e3229100e68eb829923a2017c83581af016a0b8c7eb80af23820b843a3874526c606ac9b3803923a60b2c1ce91551e8e10a4885933321a500e601c8399074e0f1c16791ce85c302d404e82e085c702d404e818f0e8e0b861ec8399073a0e9c8e99111239d06be05a91db040647040578fd7035e474c1ce82c307b106be8ed8203238202bc7eb9149016a06bc9ec82c3831e1d1a0d7c203238202bc7eb80b5013a178c18a91cf031e1d1c1ec83992221063e05a81ae80bf0a648e880ad2382017c0c791d3015a02ac7eb82c303973f5c8c681cb22ed0b0e05a86bb0d8a4d2c3a5886f07be14bc2f8881880bf02b48e080b500be1aec362934b0e960b841ec910105860e641e391da85c302d405691c12202476c1ef85f101563f5c36f852f1031017e05691c1013a07f48db805f28220e4202fc0ad0156017c7eb42998532474c16a82e120d602ac0568fd72382080c1ab91db0e8e0f1c9ba805f8762473c8c6805e85c302d417086cb0d9e4dd43a58357238202bc17142e18532474c16a82e11fae02bc8e0820323b60f1c1cc803885c30a648e980b505c21b143a583d907320e3a170c0b528cd0a6605a833b0e8e1d149ba872b03564d9c14c91c1015a02bc171906a8533080c0fe829920d60e7401c4299816a02ac7eb829928e2476214cd1db016a157c17091cf006a0e6c02f82c7071a0bb40e18298867702d41ec839d073641ac8e780ad2382080c19d4357816a0f7c880880f0be2476c8ec854710310cee40791db05c2476205ac0b523aa0d841aa834b06be3f5c8e791d123b202bc17091c1031f080c8ed417b85fe429205ac343013a025c77f817b016a47641b183571fae473c0578047059a3aac8e0833b086a080c8ed854d109e063a16dc399073a0e3c8e9418f84024cbc8e640b582f6027405a85470bdd02d60bd809d012e3bfc8ed82db23ae02d48e78e791d56063c20f843f21a60e848e080ad20d64524271817f214a01344aa417f8292399c0bf43a19f5a07f48db40b585b6475c1ac8fd7015e02ac8e0906b229217dc1d380b509c60f7216dc17b11be473c1ac8fd7015e080c8e0417b812a01d603a91d0825b3eb416d853f2225043604e8399073a44448e940b58316044c8524075815641ac8a480af2382044c08690a521a6052405a80750d961b349ac82010df204b47ac91cd02f6093441591d680eb01d48bb42ff827a050417ecf07221500e601c917685c7519c7eb42b584fa4852140c69b123509ae7c9851682d7194c337413b88ae245209bc361225104be38b812e80f718c48e58137278a18d431886290c66175c10f82ff053a0e8409d81fb0dae4fcc03d413ba78a0e840f781ff0aa104de3188f1d02ce175c0fc816b027604dc74b80810dae0e8c14a85491ec108e625b947a84473ca4a44421f8a561a3c31e41d5a46648b42109230839f463457941bf8686004411c82a1275e028e051836105f906be9ba9466833f36ec6c082e31a71026604c8ae480ab17cc1ed402b8dee4d649b8841f09a1005e00b828700aa00ac1d780808057005c014802b25ca1b6c10f4055802e0a1c0158055035e067c6448ff91e6a2784040419f874201ee10686e280ab005c143826303aa005c143802b035e0e8403d8a6700aa0eb203dc017050e00ac0ea855f035e0e843188629033e39640ec86d700f609741d192e50e5a238414085590a6e088c38981cf167d067e0ea8017050e15440df8a9480ab157c3188629033e06fc283855900aa15420eac2bf002e0a1c13583b503aa16445e68017050e00ac0d983a1056a353a1d7c01105410eb65cc8a67034e3112143c8e500ce0274997802484d70eb469c800713ca0a1c13543ad8c521a342cb866f03aa045c338426b8a8618c4346826b1d9e0e04033858b22250c4e23e831281ff03a41c380fe87571a746f843a584fa1e6a1cbc27d11990bee32982fa8727194c129c59104a50e1e31d93068703173c2958e970c210dfe0be83df07b2060414885c5074a08549594345851e445a196c32d0f85024625f93e321ca0fcc04843418c0617fa19bc4410f290cce2de86411d921e8c16f878b0b6d095e1f2825684cf099c00843258332298218bc56709f214f218ac3a70c5a1efa189c6550ce90c362a38f4a86170e6c9b24309a602) (q (ReplayFast.packedGroup 6 0x41ac0f791ac8067452408490d302263f5c01b847b068603a485d8efb030e10a421391d7010601341b98055221602ac36586e7006641ac0178141123e01dc1d4943528da3d2414784d88067044c7eb810921a600dc23d81870852475c041804d06e6015488583430172476416f84270856124422980e91df63bf40dd80610d764d2c9ab93b922ee00cc05891d3076251aa058d0bb05960c8ca178531046e189c358944f156502ae0558fd680ab47647eb8037068621b40b791d300aa02ae9ba81bb00c1015600c80050e8e02a41e691db00aa08241018399073a46dc8e08f5f20d5020e08490d32292044c7eb81870852475c18d803708f6114c1a180051df63bf48e7837d006a3a3416283490abe1aec35e86c526ae4d9c3a5812d20d6020c8858159018221b48d680cd0091020e0c38427085602e49dc86ab046e13fc3d0874d0e1a083c12a405fa0ea208a01cc4e303824d2201bd14900be00dc0a48038806f00dc8e7805d800a0e6402483a720d500e6058810921a600e423e8d33006e473c20f805d058a02aa02ec0e90162107c0898fd7006e473c01a805d0d7a1ca435d805f08a642ec06782eb07ca10143a787590106474438091d30176442c7d3811923a2107c2298eff23ae50dc79881350c8a3a2c966855681771c9c9ab93b91e8e1944a1b40838162044c7eb8037239e00d402e86bb00720704041405f8162044c7eb8039006e473c09e805f1cea41aa02fc05f027a001477f815902be02ec6ac8113000a3f5c01a9435017b0aa410a8231238102ee4048ef8807302c401b91cf01d2124c08991491fae02ec2f88149006a0174362874b00724f648eb40bb806e473c05880e902263f5c01a810921a6124c20f84532176033c0a4805d0d761af49ab872901ee03d400480bb017a142c45382ef073210143ab87b32536034a0a4c0b1006e017c8e740bd8b4e1abc8ec40b181d202c47ae91d4816302f4268865f23aa00dc8e7841f06aa02c47eb8e8d0d821d7c235810f89ce452205ec65f000a475c05e810f15de3f5a087d1d523ae107c01b91cf006a0d6c8a484e11e9a017205ed1d5006e473c05e8fd706b6046205ec037239e0414869842306aa34ca01bc03723aa02f48e8834b2292139c69f403781d200dc08490d302263f5c24980bd23a2061c21480838106475a064c5cf0b2e428c34d83cd05f6429a01bc0bd23a2107c01b81131fae04240d54037883e02f48e891d501923f5c01b839922920d4472d874726c64dd43984037817a47441a880e9000a4d0416791d3006e455483587331d521be48a4813d0f5d0326026800500cd02f60748023804601340644023809a0b3418887b7004601b401080a10032449c8db833923b2163400880bd110a0034087410d8d8213040028eff22ee3bd41c591c081930b343d340b583ca0482058c00515dd02ae8e882c70e02474a02fc359008f044c7eb403786a20fb4a334005806e41ac0558fd7015a470400291d72292138c05a918d00c21b0436286f90e96060410a93d8806f00148eb914909c602d402383d90e921be40be8037214a452404d82fe808f0e9c08691ce806f00148eb914909c602d401b8149008e473c08693bd00ed011e1d393bd12f900169f28005083e011c8e7805f1fae3a3435d86c126964d5c37c882323a210dc22291d521a64dc488580c92292139c48e817c80bf011c8e7841f000a026c055805f20d645248e88437088a475486984e702fe429405886cb0d9a4d6437c937102fa442c09e8e9a816325f409e814100eb13b4885405f808e473c055906b00760e9c20f88230e5e4d9c0c14047808e475421b807500723f5a023c05f0162114c002862f0c76025c023814d089a0b3440b932e829b053400240b180be00147eb80b121a60536130932e816345242738295083e02d477d8efd01621b849ac92d10e961d8437b86c10d520f6423481810f5e01842e284b11a5502c68a4841f016a03dc07a824d00020a84154800a80bf45248e680b11fae02bc02f40b1816241ac20f80b5005e00e48ea84e70016017435d86c126ae1be414d848102fa03dc885813d1d3e434a058c0ad00bf08048e04039886e06bc8e8400b89ce4d1402e4005829a02c4835805f239e012c00591d5000a3f5c8a484e7015a470401c80b51dfe05ec02e87930d8a17c42fb85fb0e96476c8ec83d915860e64168853e82f700147eb803322ed05369f2803880bf002c8ea80051fae02c4835914909ce02b48e08039016a0b7c02f8e8d0d821b1437c874b22020c2c8ed91d305aa060415482ad239a4fdc36387011cf6151c1c140b1a29200147eb802f007202d402e86bd26ce02c48e781cb029902c60028fd7005e02d402e86bd26ce026c1d3897d031605ea002c09b015641ac8a48005027a05240a082fd21490016055906b000a473c00591d5229225f436686f90f5d001600291d1015e470401c80b5013a3bfc166836b27ce0ce419b844123b23a2c2fd860f1ab10016055906b0016475401c80b1239e072c8a480ab20d6002c8ea80b51cb61d1c3a2936326ce062c8528183000a0c84108c425031f04148694183815641ac0a6914881634524055906b074e396c3a393630e5644bc20090d3020a4292005c0b1001601d2058c0b10016474401c914920d63f5c22980b51dfa063c0d786cb0e8e04b48e7818307b2) (ReplayFast.packedGroup 6 0x8c08888a08047008c4688528804709cc045802f11063934000802b06d6179c011402f80ca11ec017836b0066064436e403380ca00bca428241036500be29482d70a0a04040d9402b856e24441b5830506ea18e4418802b13ce2122015c2b706ea24441b588310b9e022c139806d00d200640fc884102164202005c2790015008ea2080da801700a40108027107500260458974800b16441404001849600248e7800121a6041402f400181ae03c4015910b005e3f5c02291490016474400491cf004600cc00084dd000a019c1b891d900ba00dc835803b028231c201bc04500ce0dc497091ad00921b440e88ae301b20912017c02300a900ae015802309de0002015c03309d9002e01191d50012473c1a380330002137402e804707b23f5c3a3810526c644bc869400980460004004803723a200ac00591d300e613ba015c03723a2008c1a591d4801700cc002800921b641ac000802323aa1374165800b1fae0414869842522920c8403a873302824b4437c910b0fa20604783829b02da4732005c033000a002486d906b28ce1b143a5804c801300dc8e8802323aa00cc002834b00161d1c3a193750072474c015906b28ce3f5c08290d3084a0022015c3b10091002e01b91d10056008c8ea834b000213740058fd7005e01341ec906b23a60e64a3386c10ebe010c2358421288e475a005c03723a2008c8ea834b0002137408290d32156452427b84250f9a1a8400486f303020854005402b804647541a58033000a0b3c8e980390e8e01347eb81e505e24524754802b1cb5013600084dd005e00ac1ec4039804647541a58033000213749b1937522aa08447eb9467007241aa01bc04d006e3f5a026c04d20d60b6c01191d506c2519c362874b000213741ec404d8046475401b8fd706c2020c0174037809a00141b58066805f00cc00280490046475400084dd06c200da011c02f00b201848e7841100450186089805f808e3f5a017c00102263f5c26e8059012a011c8e78411005e011c8e78033000213740028ea9268241ac167946723a61b141ce882680b3123400040478066000426e805d1d1a3c249b240338002137409e91490066473c0be86f726ea3a347eb804702264752023c001008e00cc8e7914909ba04f40be86f726ea3a347eb86fb0e964d8c1aa805923a208444114059871e0f641cd91d2808f00cc8a4800109ba04f40be86fb0e960e6402391d50266396c97291d0808f00cc8e791490002137409e817d0dee4dd474680468067452409e800109ba05f437b9375006601647eb809500bd016601991d12292000426e813d022601dc8ea4033800a00cc2a28fd68067452400084dd027a05f437b93750066017a01bc39907b100ce02c82cd006641ac8a481590002137409e817d0df20d0c05583610d264754208934102ca0432019c001027a137401991cf00c23f5c8a48071221601ac01b8095059a15ea01bd467006e1b02038c071000212ec7cf40ab897613dc48188df012901868a480010066473c002811323aa04f426e84ef00c2474403bc34b031e01d60be842500121bca030c36b130e02d201bc6f902f900ce09e80330d9a25f2019c13d0002137437c817d2291000601991d5021e0002015c39d20d5000601591cf0066475401b8343229200041b58377020a47448ec90d3084a0024379874303021f3440782a90be2002e3c691c080134d2c9ab8321001203d2000d1490002475c01591cf006600dc1a18fd701c200e4835800b024205cc17f4039800a0124017c39901060f62005c02f28ce1af49b380771e920e640a740018066475401b8343001604f400090d3020a3f5c8a490c900ea1bda000c00b027a00cc8ea802b239e00dc1a1842300723f5c030935701ea452400088da8073002c09e802b239e00dc1a1836b23a200e48a4400b80164522030c423068602ac03091d106d24762030c4df0d761d0c3ae806107be160c23540aba5ae0704454400b806600ac8e7803700164754869842309be13141a1812106d60ddc8e8844923b2070455b875d08d61d0c2c193d8801700cc8ea84df0056473c01b8343000a04147eb808327b20f642f883991d5241ac01780bd0015020e3a38075a6ea017e9e49176805700cc8ea8037068600ac8eb84df2292017c86981051fae3a3446e86c5027a1d2c02e936480bf137c21184c90ed61dbc3a486fb07b202ac0be402ba2920b7c01980370056434c0b9810506f60f2496d402b805601d4015805d006e020c7eb803323aa139c1a180e90162107c9b8805f0dc247443a5876106e20cc41f0846b23b217c448540b180664754273802b00ba00dc1a180b10e8e0f62058c02b016200cc8ea84e7090241ac0c080831fae00dc9b19359225e4ee48e883c906e23a3c8ec800500920b7c8e6829722ee51dc28a8c84816300ac02e8037006647542738343104e1bea015c03323aa04f43d786f526ce25f483581590056442a041c0f10066015602c8120806700dc1a1800508f6044c08491491fae434c01991d106ce0db48e791d9003202c48eb8083221601548e08201239a080c3ff91da81633a34362874b0d821be4271817d26ca02ae09e805c81070f240b784d280ab00648e88e8d0d764d5c9dc86c50e961b0437c8035000a3bec77e8055239a0dfc27191d70792215202ac0050536081ca1a813d0282)))) (q (q (ReplayFast.packedGroup 6 0x1a3434a8dbd047e37a2016cac90172016c05a8a21052200fc320802d1c2e09b460192031c260e4c27d85bd1c1e1cfc2b3811f0f0e037c6c1853b1a76177479040bb84fa00aa01fc0b907f200fc3e790ba816b02d405cc04b1c2d02d69018e15159215e42e183f91c2602d4510803f0522392406f87991a7646bc2ef827d134e383a05ace15159215e470984fb043a02d42e182a901721a2464181e916e609ac3c18725274209b407c40b99c2a2b242bc8e1309f602d405c833302962dca05cc289190502d670a8ac9043a435c2e1864104da300ca458c82816300cc70740af9c322b2c0d38c04806f0a3401b406b8d3a123c03540598caa0162056c6411d4102ae0eb809184760922037c28b04f501a607684870121012e44681f0805b2234037402181d211c405383ef082e3b7c34b87c527fe03a4980866d00d2029c46983ef212211c415880ab00421f1402592df005a0b347c683b50b461b92055c309056102a6571820a814f0fbca248f0b05e60fbc74986970826054440e40a3950625ac0bc8ad28013163c00440a181ce3812010c02128b901260248754813f08b4155409581d245cc47d800c81270284193825a810b2a546ac821927390086013802105ee0622041c13f1dd5008e2dd856d0045006e00d8836810329fc0bc896480f30a4c0494077894a065203ac377053901ce252807880db11f49184017802e0e52035c27d0ecd01962c6912480c30a8415a405d9c4a3032019c2510065016e13e8d3080b309f407f404985ce43a2020c59b04e500ee2c6816a8033022c00c401b8b2e30ba00cc0590b2e00ec2c5801b00322b6c114403b8032016402084ef0076162c024801b0b9e11dc03640498036016400c8adb0619010602c85970b16022c02d8049003600ec02e860500c208140de8065032e01ac0ff804080d7162c0c24065a67206c40d0406180b2017430286a10076173c7f2858b244601840ff91e680bb016c02c858b0076173c2f884dd030a0194035807323ce01748d891e480e708341c4927a80d7019401d85cf00920e2481840658076016c02c858b030a01240329039041a3f72032c0590076016c2c581850b2e022c0de806b00ca3932035d1ef037246ca032c5970bca394a030c18d03fa483a02ece8d06b239ba02dc019096e3daa02cc01b00b2120c01d852080b300642774049803213bc08981170495006e27a801980764e3c350805900c205d4040801909d649f200cc01900ba01842c5823d00921664797801b00761314350808b1c9a13dc5798e05096e06146d9805b063e06948f74061809200642c585991e5e017400d84c500764f94884808b1c9a381403084b709d636cc02d831f250201ac1aa81e524e50186024910900b20c74350803b271e0a8c040927c80b739346a98d1904e234e200cc0490032173c350805b00b2173c35080a72872429a02ec597009200642e786a100b64cfc11e90a280b3017402485cf0d4206b402c858b00c208f43084061a212184202cc04900ba06b402c405d8106012400c93e50ffe1a849cb405ba7ca1fd2024c0190092078c02e404980ca006403086a1003613342e7933f214e3df404580730d42016c01d941d03ae3df4024818515e620b415c40738b321a84057838100ce11dc02286390b52193a032c6a10b9e184499f84cd0bdd018626684cf0b9e1a84403806102c2050a030c4cd099e02a200cd0fd00ca006400885cf0d424d3c99f80610c2100662e78599092a0064239806080cb028404f84da8037006c2ee85cf0d4218442ee8075002222b200dc5dd0076173c35080770c1a006c03280730b1606d4077818480e701cc01d8065099a133c40385dd0116428c03a800700361a842e7860d0b1639349c78085086e111473c864f0a550216000853924820fdc83d839d0bca367a032c5dd0d42173c306858b00ea3cbc00d808b00ee428c7268d5b1c0a0c7c38884b709d6378422b9242803717740458077010a428c35085cf0c1a162c7268075098a00ec7688d5b044e02540328e05003613ac388401b9c9a356c18f84f7096e378409d845721f61d6c0cf875100350256350805b0d42173c3068075012a04448818380812b133c13782a508ee162c04a8a99020e06fc124409588ee09bc01d864f0236039412188b7275e0b6405140858bba020e03a801080ef177403a803b271e02040ba8011054501d62e78599092901ce35085dd0b9e184201dcc19007609f4064403b810a306425c85cf0d424cfc34c8f050c6618c431a807b043e220401d40718c5607aa036c33f07120f3c16e833d0a5501ae0b8928080cb19347024061814217ba02fc08b1ab50176159801080b3173c49b4055896e120c76d404d8592401a024c59708e9011e0dc9036807717441de80f3015a506201ccd091c6205e451d40378c821ef424e875711cd00ce0d38000805f195c9bf402b84a20002011c5df043a1c72004c009056e0bd404582731222141431c8953028d0026139808b15e6002400c94268013008c13980088047006401185e70055008e0118019045649c42f488350b6900ae015802f208e070c8da402f839207147e8402ba45240140e39194804709cc00c929d239614040d8808b15e625d40f6401984e6022c015802300da01a487c801900d201b494c81dd1081008e011802f060a0bd40888874805f) (ReplayFast.packedGroup 6 0x8408380c90d16043439280bd1b8e0362077c0f70076008407740a981d202a207bc0e9007602a606e8156814f1a8c4924093883203a41f7846f014e425446981530126164c07d40a7807611bc98780a7015245cc05f40a98076029c0a2803b08de4c3c087810b021213e402f80a701de02a40fb802305be19f411040a988de4c3c01d810b021213e402f80a701de0fbc8b980a905be5122054c51d0f061c940608025017200e49d9409381d2024c23780230cfa00ec1f793e3021e3b7c16f8ee1014e017c07b9173017e02a406e80fa8153042c054810881f711bc76b86911dbe0c0c46983ef066238d484a409388de3b5c348803b07de3b7c1818ee12122234c1b4859f1f1a253c32c856b01f6135c30980928297190c06841498036052c2e481490215052e26080b08037128401184bf015a02e400d867d011a03040128643028e0d1200dc01b028f23cc073401b828e008c33e84bf0942006c04680f11e81006e25080230cfa12fc00d8abd0d2e23cc0f98094829317342e28025003602d20a3c0ad051202e206bc5bd00850346252849e810b034406b821d010905160298024828704a408a4141824e030209fc09f098e028a066c4a3094e0332018c365006104f61a6803082770d3c018413586b200c2096c3630061049e2bf803082430f5c018411f86c200c208dc45b006104662308030822f0a2443c41158cfe3bca088c88d01cd043e04384a9004504361e880308193035c06682a7019100ce04f80b9054e021a005c00b0065042e0058e4280a7002c029404980160122050c00b014100e600580388213002c726410780164c92080c00b064903fe00581d281f3002c10d40bf801602fa069c00b01a503de0058212816f002c05b40f580160782079c00b050903c60058fec81df002c5c140e780164eba072c00b1059037e005936a81bb002c4a940db80162fea06cc00b19e1035e0058cbe81a3002c6d140cd80163632064c00b13ed031e0058bec8183002c57940bd80162dea05cc00b1a1102d60058e548163002c6d340ad80163262051c00b1c09027e0058e30812b002c610408d80163782045c00b1611021e0058a3a810b002c551407580162aca025c00b1bb9010e0058e52804b002c5ca400d813a0092005c08b111a0234005800d057e0994021400b812a021c0258e1f1ba2118c33387b30eea1eac38f875100ea28c4011904f019e020c47d8df9001a11ec13c800b22be04e4402405980320162019c24d0066393203dc0e9012208ba001c027000501d644682be80bb0a8402e85f503361fdc26391f280cb0f4c018406185ce00c202fc0e920b1014608988e5028900c602f803100a21a7413e848f0ce6194c6a74051911a004465680650062194c129806100a235243208a95179a356410e85c329163132028c06500a251640184071a6a61c94056406180c242ea032cd4f00bf14bc4468a95179a069c44680bb0061014654a805100621a3c34b94a51ab2004402f821d1959017e02885d7002222344708d490c8217642dc805f1a363134a4484a70045017e0088cac80a301440088cad168e355454a805f1a92313401886770726353a030c03b00610146008805080bf004434b868f0062486c028c22b010a2234008803111c20182018c05f1ab622340184007800e0142029caf30332390a028d29d03ce149c281829e802b00542cb8052802b165c34d80510b9e00540328b4480bb02646fe80b1039901462cb85cf0d36185200ac69b000e01c48e58007800e175c00a805d03f2064c0288177022a0912028c05d0bae0054063858b000e07ec74b86fd00a2059c2cc8597016a0064045888d275e0a847ae9161234e40748ef81b90145017600a8f5480a3001c2eb84bd060e0f0200ac88d0b322394003807b0bae01443058259002901462c581b50b2e02d400680070032166402881cf022a05da028c00d20d23d740288af2800f2234194941d000e182c0ec9454800f00642cb8599000e0ca4a0e801500ba08947548ab10986238a02ec5d7002a02d42cb80750b16022c2cc8007003206d46878ea927ee4ebc57988bb00ba45e404f91c280bb393402e81a7176e05e44d04015802a140c17c90fd053e24aa05ac0110b3222ba058c1df01b900963e48024813f070c7ec4059813e0042024cde11c6228ec0398c98807f3d8c3d340139f763a3a005c013001500be17d869328b100b634d90ae804700b470b826d1592300c0168e17004634ec13e89a7016100b60458e0d0cbe02e2011c02d1c1a008c05c402d8046022c70b40238046194c129802f091e00b2017c0230ca600bc13e83aa805f008c384802d9c2a0f5c7044023804600bc1a185a1005a00fc601402d9c1a09d4674802d072e36f2017c0231c1a383c564802f0d3600fc60183bb125a3c0c85d8de91b7a193418f80491e4500fe5648e0f034e093405d40239c1e2b241a180231c2a1a6c2e78597073e049c0da8c031bd20b4c12740239592383c1eb8e09091e0eec13d8c0319d2008c709402f805e385c232846708be36f47048b3b1bd100be229827b19d200bc706802d1b7a00ee13e9452805f00bc6de846108ae38241d28de8805f2b24229827b19d200bc60180591bd2116c704869d0032034401d8e151442383c10e82911cd6320a017c45312260eec32b8277005e3824339846108b6)) (q (ReplayFast.packedGroup 6 0x490a00dc0030012008432d800d03360464003847d201d006600180090a5e00642d0869b1252000c00487f32496003401d85f50c9a066c08d852f058213e409390bb0cb601841f284030eaa1dfc39b87890a3600c40dc83168033000c92587f30012049c01d83130cb60b04030924727ea48fa004c0030fe6492c006819b001216542ce87f7003217d401090bb0056069c00d8ba91772307c33f828909ce01c200dc0030b2a1fdc925802b034e09fc12884790b3a006ca2b80a5065600fa00dc0030b2a1fdc925802b034e11e42ce92191772087460f4019800600340cd803b0cb6115424880090b2a1fdc9258d3101763f9c0d382bd22bd002600193ad0bea00340cd80090076124432d8455249d00260018009134e1fda00bc83915cd003e10c914e801b01ac001400b89a20044446865b1fce17d40cd81190b56131c891875102521dc42748c38800f001c001805b009e000c01d88e50022025c04d800d00c6002c23e815d002e00640078105011d003e001847d0f3619544468387048e184c2238825066a003a00bc00301361e6c96e400f911a0044150819b2096516c000400b813a026c26d80030016026c01d88e5111a004415084ef001e041478380190336005c380812e8033223400882a122c6196c7f381191686138c8af4017911a0044150819b01321c5c507400f8016018c04d8097111a047408180271c4d002e00188e50022003404d800b0cd2044c1238113111a239400882a10c763a6c309800f2096005c4b681a30001005e44689a2801f004444680511fcd002e125800306263c9c008888d020a011408980670f3a4af404e89391032094419f805d004500263f985672495001e13e8003800e02a400580b10216172400180870092027c087800901f2190406f80ad000e008405187a50ec650ec0114003800e007c0858141000e000c011800b019a00dc085800f25d602b402182df05123b22007c0df0006005c005810b0c820024077803280070074001800b000e006401c4003802e037c00580b7001200dc0858641000603d4079810f2565002e00380210016008c09f84d100be003c004888d01d22ae404880170542496c380921724c249a402185af03b24822005c01b003a002c2ec8009000e017c25e8021004a09a40ad808900f5006e004801a804b003c00b86af0b4e497200ec055000d002e00e8009017e043c003805f021603a411c82df00860154005401d807a00740118017000e008409f84d1001203b444680ab05420394904401d908a001a00dc88d054100660718e03228a007406584f4801f003c0128007003203b484d84bf012203142868019000e002400b888d0542012442280d3003604f4025401b80363a1c975807f03ca12fc1a0860b02763a92025c00725d601fc0f2813b2041012600c803d92b6001a007c007003203b40ed909b009200f4001c007243a03b484d84bf001e3ad40b48079013601f400193288093001c02f8068807300dc00480f9016e043c003803911a6039a01cc00901be042c32080f1256500de00480b880330064056401b911a18d412e86eb050d006600b888d012a021c00480f90216190406b810f022a04a4011401780120442005c6af1d9100268b980078182002c004856d0212001c2bc810b002e006400d40098016005c0038011006e00e40048f87016201641ea809e8073006404a80c1017a001a01bc017021603040058025043202b40f48042803700440aa825f0ec9005e06080072852002c003801b04ce042c2bc8017011a02c407f84b1011a001c06c82790d92037c0568037010d006e0648006802f024c00b80d9015a021c04680df051a00e400d80228073001c0568017010e0a3406f810f002203641c28265013e1e943b1802301ba023400380ad00220364039943b019e028c13c803f0656091c178812a802f1b24003400b816a005c060800700220b94a148155048a0de4085823301be00e4050800b00920352005c0d90212002c2b380c701b6022c08082568093164c1964039800e004423d82e5285205543b280d50656015c07e80a6803350a4003401784f2001e00380b5011a005c04380190171006e09480d080330a4406c80df0d4e1c8444680e72742030200bc8f3015a02e404a8017003242ec14480e7000e03848a2812501661c5439082af010a12c4025811700e9006615080e7000e052406c80b10032038406c801b0c862af40258d8700c9006e144935f0229005e15080e7000e036400b8781003303cc1158222802f03dc0464007815a005c4798017004600640038abd021603e406f80d9021e1ef43ab808d010e0f9c09487ed0296012403b8de3070a0b7c07f84530265005e0118019000e2af406c80e7002e043c07c80950286021a00bc019000e2af400b80b92176036400d80df05121e949b780e102c604940598094802f0a840d4878106a6005a003c5d3000d006605c80f50072006455e80250182014c10b808d01be036407b80e50e0900e601280df017203d485d80d9011a0304321873f068a1c849d98147007103de252802281df1724058400781ba001a06cc0d901ae042a06cc5b90086170406c80dd000e009206cc0b50b76010a064c095017b09e400540938c860232010c0930076234c00880e701be00ec07b810b01260044320930106322cec08780f901de) (q (ReplayFast.packedGroup 5 0x6dc3c682ba80232b345788a7f05062b5c04087ba800f000c0168000800b000c4d38001a90e000c00d8017000a0ebc0048007200e00440008015245600740268eed1086006200ac3af0012005200ec003000a2bc40048007200e004408f812d027648c491a922d061a3aac7768fd48037000c1d78009000e006c8034017800600241d78007200e005c916801d0037047c0364017875e0024003813b200d004e004852f0026001c1d79007002e006c00ed3f5026a48aa00bc013075e001c29781b50012007491b801f0576005a00fc93f00050076001852f00360f2c49f85ec803700240038019200d004e001852f036a0004004800d00264bf439d801d2612006c561943d065e135a00dc0090602006a00ec00300264bf415080030a5e004c00e8479275a010401081b5000200240069231287a48cc19783711cf2401c915803509be372405782e9057604da00ec0030e764bf40da80010012515c2f68fbb003707fc90a4013800614bc004801f003a09ec85c80130bda3eec1e683cb03a9004e001801d04f614bc0da80010012003400d8013041a48da00dc0030a5e007c00e801b078609ec00480250186067488d922f2466125c0114025803e00742978025036a08340004025a1ce495421192508037000c13d852f036a0004004800d287a0674009801a803f000c00f849100060024006827b0026200c6fa401f801a00746fa8003217214bc0da80010012007c91984df2461007e001827b27ee08c40ff8d1c803b1244001401b80020294985842321c5006609d922c802b001c09a9006801f0a84005c06f00050026001806f111a000c004802f0006003c0058009002a492c3fb8019259e08aca2b803f249a02ec16680468033492c00782512319003e001803b0cb6002400a924b001a066c00387e7219a166c0078491045617d41288455000203ac927400f80060bec349904280170024007924d0fce091487e81f50015003e0018009002a492c11587e3001e3fda005c0030012005400f4009800600ec001924b0fe60024093865b00c2006c2fa800d0336046c85d93690eaa1dfc41987e30ea21dc43a78763000e098c00e923f247a19ac00c85d92562002c7f34019800600643fb80050012007e006819b021a04846d2400b82360034098803f004600a409c800a803b000c92587f30012049c32d8061003617d4006819b023642ec9b487550efe20cc3f18f630ea21dc43a7876300321fdc329800704c60c3c3db8ba50bb21f0c00e8fe71f4e008c08d800d0017020c005401d80060384958866b0245006e00180090fe600340cd80210cb60464030801b08fa48f411a87b70276) (ReplayFast.packedGroup 1 0x609f4740800f000600040098009001a3ce479d8005036a001c01d800b092234c485d88ab0022)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34183 : (runProg 6 (evenMask 217) (s34183,get4 s34183 0) p34183).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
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
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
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
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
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
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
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
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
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
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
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
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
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
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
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
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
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
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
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
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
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
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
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
  have Z6001 := (m.poolC false [3, 34] [57] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 34] [60] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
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
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6443 := (m.poolC false [18, 51] [60] 0 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6523 := (m.poolC false [23, 46] [60] 0 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [27, 30] [57] 0 0 (by decide))
  have Z6535 := (m.poolC false [27, 30] [60] 0 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h3 h5 h15 h23 h28 h40 h63 h64 h76 h80 h82 h84 h87 h90 h93 h94 h104 h109 h117 h127
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u8 := (R u23 (R u7 Z305 7) 23)
  have u39 := (R u23 (R u7 Z316 7) 23)
  have u12 := (R u76 Z546 76)
  have u26 := (R u90 Z1288 90)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have good : Claims4 f s34183 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4140 u84 84),Z6836,(R u1 Z5 1)⟩,⟨(R u23 (R u7 Z1137 7) 23),Z5015,(R Z7648 u28 28),(R u23 (R u7 Z1137 7) 23)⟩,⟨Z2151,(R Z5482 u109 109),Z2151,Z2151⟩,⟨Z2908,(R (R (R Z5813 u63 63) u117 117) u127 127),Z2908,Z2908⟩⟩,⟨⟨Z288,(R (R (R Z4420 u63 63) u93 93) u127 127),(R Z6999 u28 28),Z288⟩,⟨Z1461,(R (R Z5123 u84 84) u117 117),Z7829,Z1461⟩,⟨Z2280,(R (R Z5563 u93 93) u109 109),Z2280,Z2280⟩,⟨(R u62 Z3181 62),Z6032,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z535,(R (R Z4618 u63 63) u127 127),(R Z7301 u80 80),Z535⟩,⟨Z1752,Z5215,Z1752,Z1752⟩,⟨(R u121 Z2535 121),(R Z5647 u117 117),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3505,Z6416,Z3505,Z3505⟩⟩,⟨⟨(R (R (R Z783 u8 8) u12 12) u15 15),Z4931,(R Z7499 u82 82),(R (R (R Z783 u8 8) u12 12) u15 15)⟩,⟨(R Z1869 u104 104),Z5300,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨Z2683,(R Z5730 u109 109),Z2683,Z2683⟩,⟨Z3782,Z6739,Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4182 u84 84),Z6854,(R u65 Z28 65)⟩,⟨Z1222,(R (R (R Z5035 u63 63) u109 109) u127 127),Z7705,Z1222⟩,⟨Z2194,(R (R Z5508 u63 63) u127 127),Z2194,Z2194⟩,⟨(R u57 Z2942 57),(R Z5843 u117 117),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4468 u63 63) u127 127),(R Z7073 u80 80),(R u71 Z326 71)⟩,⟨(R (R (R Z1601 u87 87) u93 93) u127 127),(R Z5145 u84 84),(R (R (R Z1601 u87 87) u93 93) u127 127),(R (R (R Z1601 u87 87) u93 93) u127 127)⟩,⟨Z2348,(R Z5590 u109 109),Z2348,Z2348⟩,⟨(R u126 Z3304 126),Z6136,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨(R (R u76 Z597 76) u80 80),Z4668,(R Z7358 u28 28),(R (R u76 Z597 76) u80 80)⟩,⟨(R (R Z1787 u3 3) u39 39),(R (R (R Z5234 u63 63) u93 93) u127 127),(R (R Z1787 u3 3) u39 39),(R (R Z1787 u3 3) u39 39)⟩,⟨Z2589,Z5665,Z2589,Z2589⟩,⟨Z3615,Z6484,Z3615,Z3615⟩⟩,⟨⟨Z921,Z4964,(R (R Z7529 u28 28) u82 82),Z921⟩,⟨Z1933,(R Z5424 u93 93),Z1933,Z1933⟩,⟨(R Z2715 u84 84),(R (R (R Z5749 u63 63) u117 117) u127 127),(R Z2715 u84 84),(R Z2715 u84 84)⟩,⟨Z3835,Z6762,Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4248,Z6879,(R u1 Z45 1)⟩,⟨(R u121 Z1277 121),(R Z5060 u84 84),(R Z7748 u28 28),(R u121 Z1277 121)⟩,⟨Z2226,(R Z5525 u93 93),Z2226,Z2226⟩,⟨(R u62 (R u57 Z2970 57) 62),(R (R Z5861 u63 63) u127 127),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4510 u63 63) u127 127),Z7169,(R u65 Z418 65)⟩,⟨(R (R Z1658 u80 80) u94 94),(R (R (R Z5164 u63 63) u84 84) u127 127),(R (R Z1658 u80 80) u94 94),(R (R Z1658 u80 80) u94 94)⟩,⟨(R u126 Z2394 126),(R (R Z5607 u63 63) u127 127),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3355,Z6248,Z3355,Z3355⟩⟩,⟨⟨Z654,(R Z4712 u117 117),(R (R Z7400 u80 80) u82 82),Z654⟩,⟨Z1817,(R Z5254 u117 117),Z1817,Z1817⟩,⟨Z2642,Z5693,Z2642,Z2642⟩,⟨Z3677,(R Z6548 u28 28),Z3677,Z3677⟩⟩,⟨⟨Z980,Z4981,(R Z7578 u28 28),Z980⟩,⟨(R Z1976 u104 104),(R Z5446 u109 109),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u62 Z2781 62),Z5769,(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3876,(R Z6792 u80 80),Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R (R (R Z166 u3 3) u8 8) u12 12),(R (R Z4366 u63 63) u127 127),(R (R Z6936 u28 28) u80 80),(R (R (R Z166 u3 3) u8 8) u12 12)⟩,⟨Z1379,(R Z5100 u84 84),Z7784,Z1379⟩,⟨Z2253,(R Z5542 u93 93),Z2253,Z2253⟩,⟨(R Z3092 u64 64),(R Z5972 u80 80),(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u90 (R u76 Z478 76) 90),Z4564,(R Z7249 u28 28),(R u90 (R u76 Z478 76) 90)⟩,⟨Z1714,(R (R Z5183 u84 84) u117 117),Z1714,Z1714⟩,⟨Z2461,(R Z5625 u109 109),Z2461,Z2461⟩,⟨Z3430,(R Z6340 u80 80),Z3430,Z3430⟩⟩,⟨⟨(R (R Z699 u80 80) u94 94),(R Z4912 u84 84),(R Z7457 u80 80),(R (R Z699 u80 80) u94 94)⟩,⟨(R u40 Z1836 40),(R Z5273 u117 117),(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨Z2667,Z5710,Z2667,Z2667⟩,⟨Z3732,Z6672,Z3732,Z3732⟩⟩,⟨⟨Z1080,(R Z4998 u117 117),Z7603,Z1080⟩,⟨(R u40 (R Z2056 u8 8) 40),(R Z5465 u109 109),(R u40 (R Z2056 u8 8) 40),(R u40 (R Z2056 u8 8) 40)⟩,⟨(R u23 Z2829 23),(R (R Z5788 u63 63) u127 127),(R u23 Z2829 23),(R u23 Z2829 23)⟩,⟨Z4094,Z6814,Z4094,Z4094⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4148 u84 84),(R Z6840 u28 28),(R u1 Z16 1)⟩,⟨(R u23 (R u7 Z1145 7) 23),Z5019,Z7657,(R u23 (R u7 Z1145 7) 23)⟩,⟨Z2161,(R Z5490 u117 117),Z2161,Z2161⟩,⟨Z2917,(R (R (R Z5822 u63 63) u109 109) u127 127),Z2917,Z2917⟩⟩,⟨⟨Z292,Z4432,Z7032,Z292⟩,⟨(R u62 Z1504 62),(R Z5128 u84 84),Z7838,(R u62 Z1504 62)⟩,⟨(R u76 Z2284 76),(R Z5569 u93 93),(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨(R u62 Z3193 62),Z6052,(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨(R u76 Z576 76),(R Z4632 u109 109),(R Z7316 u82 82),(R u76 Z576 76)⟩,⟨Z1756,Z5220,Z1756,Z1756⟩,⟨(R u121 Z2548 121),(R (R Z5652 u63 63) u127 127),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3547,Z6436,Z3547,Z3547⟩⟩,⟨⟨(R u1 Z825 1),Z4935,(R Z7510 u82 82),(R u1 Z825 1)⟩,⟨Z1888,Z5304,Z1888,Z1888⟩,⟨Z2689,(R Z5734 u117 117),Z2689,Z2689⟩,⟨Z3789,Z6746,Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4200 u93 93),Z6859,(R u65 Z32 65)⟩,⟨(R (R Z1229 u84 84) u87 87),Z5039,Z7732,(R (R Z1229 u84 84) u87 87)⟩,⟨Z2207,(R Z5512 u93 93),Z2207,Z2207⟩,⟨(R u121 Z2954 121),(R Z5847 u117 117),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R (R u71 Z333 71) u87 87),Z4478,Z7111,(R (R u71 Z333 71) u87 87)⟩,⟨Z1606,(R Z5150 u84 84),Z1606,Z1606⟩,⟨(R u62 Z2358 62),Z5595,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3317,Z6184,Z3317,Z3317⟩⟩,⟨⟨Z609,Z4676,Z7366,Z609⟩,⟨Z1792,Z5238,Z1792,Z1792⟩,⟨(R (R Z2610 u82 82) u122 122),(R (R Z5671 u63 63) u127 127),(R (R Z2610 u82 82) u122 122),(R (R Z2610 u82 82) u122 122)⟩,⟨Z3633,Z6497,Z3633,Z3633⟩⟩,⟨⟨(R u23 Z928 23),(R Z4968 u93 93),(R Z7537 u82 82),(R u23 Z928 23)⟩,⟨(R u40 Z1940 40),(R (R (R Z5430 u63 63) u93 93) u127 127),(R u40 Z1940 40),(R u40 Z1940 40)⟩,⟨Z2722,Z5754,Z2722,Z2722⟩,⟨Z3858,(R Z6769 u28 28),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4324,(R Z6891 u28 28),(R u65 Z66 65)⟩,⟨(R (R (R u90 (R Z1339 u82 82) 90) u94 94) u122 122),(R (R Z5069 u84 84) u117 117),(R Z7753 u28 28),(R (R (R u90 (R Z1339 u82 82) 90) u94 94) u122 122)⟩,⟨Z2237,(R Z5529 u93 93),Z2237,Z2237⟩,⟨(R u57 Z3021 57),Z5866,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u65 Z430 65),Z4528,(R Z7191 u80 80),(R u65 Z430 65)⟩,⟨(R u1 Z1668 1),(R (R (R (R Z5171 u63 63) u84 84) u109 109) u127 127),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R (R (R Z2426 u15 15) u39 39) u63 63),Z5611,(R (R (R Z2426 u15 15) u39 39) u63 63),(R (R (R Z2426 u15 15) u39 39) u63 63)⟩,⟨Z3373,Z6268,Z3373,Z3373⟩⟩,⟨⟨Z663,(R (R (R Z4720 u63 63) u117 117) u127 127),(R (R Z7413 u28 28) u80 80),Z663⟩,⟨Z1822,Z5258,Z1822,Z1822⟩,⟨Z2646,(R (R Z5697 u63 63) u127 127),Z2646,Z2646⟩,⟨Z3692,Z6572,Z3692,Z3692⟩⟩,⟨⟨Z989,Z4985,Z7585,Z989⟩,⟨(R u71 Z2021 71),Z5451,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u62 Z2789 62),(R (R Z5773 u63 63) u127 127),(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3881,(R Z6799 u82 82),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4384 u93 93),(R Z6957 u82 82),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1391,(R (R Z5104 u84 84) u93 93),Z7795,Z1391⟩,⟨(R Z2264 u12 12),(R Z5546 u93 93),(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3105,Z5988,Z3105,Z3105⟩⟩,⟨⟨(R u90 (R u76 Z482 76) 90),Z4578,Z7258,(R u90 (R u76 Z482 76) 90)⟩,⟨Z1729,(R (R Z5187 u84 84) u117 117),Z1729,Z1729⟩,⟨(R Z2477 u64 64),(R (R (R Z5631 u63 63) u109 109) u127 127),(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3446,(R (R Z6364 u28 28) u82 82),Z3446,Z3446⟩⟩,⟨⟨(R (R Z704 u80 80) u94 94),(R Z4918 u84 84),(R Z7466 u80 80),(R (R Z704 u80 80) u94 94)⟩,⟨Z1847,Z5279,Z1847,Z1847⟩,⟨Z2671,Z5714,Z2671,Z2671⟩,⟨Z3739,Z6715,Z3739,Z3739⟩⟩,⟨⟨Z1098,Z5002,Z7614,Z1098⟩,⟨(R u57 Z2095 57),(R Z5469 u117 117),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R Z2874 u87 87) u117 117),(R (R (R Z5795 u63 63) u109 109) u127 127),(R (R Z2874 u87 87) u117 117),(R (R Z2874 u87 87) u117 117)⟩,⟨(R Z4108 u117 117),Z6818,(R Z4108 u117 117),(R Z4108 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4162 u84 84),(R Z6845 u28 28),(R u65 Z20 65)⟩,⟨Z1182,Z5023,Z7669,Z1182⟩,⟨Z2177,(R Z5495 u117 117),Z2177,Z2177⟩,⟨(R Z2928 u104 104),(R (R Z5832 u109 109) u117 117),(R Z2928 u104 104),(R Z2928 u104 104)⟩⟩,⟨⟨Z296,Z4444,Z7056,Z296⟩,⟨(R u62 Z1516 62),(R Z5135 u84 84),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R u76 Z2288 76),(R (R (R Z5580 u63 63) u93 93) u127 127),(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨(R u126 Z3198 126),Z6068,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u76 Z586 76),(R (R (R Z4646 u63 63) u109 109) u127 127),(R Z7333 u28 28),(R u76 Z586 76)⟩,⟨Z1760,(R Z5225 u93 93),Z1760,Z1760⟩,⟨Z2566,Z5656,Z2566,Z2566⟩,⟨Z3579,Z6448,Z3579,Z3579⟩⟩,⟨⟨(R u65 Z853 65),Z4954,(R Z7518 u82 82),(R u65 Z853 65)⟩,⟨(R Z1920 u117 117),Z5310,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z2697,(R Z5739 u117 117),Z2697,Z2697⟩,⟨Z3805,Z6752,Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4214,Z6863,(R u1 Z37 1)⟩,⟨(R (R Z1233 u84 84) u87 87),(R (R Z5046 u63 63) u127 127),(R Z7737 u28 28),(R (R Z1233 u84 84) u87 87)⟩,⟨Z2213,(R Z5516 u93 93),Z2213,Z2213⟩,⟨(R u121 Z2958 121),(R (R Z5852 u63 63) u127 127),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R (R Z386 u80 80) u104 104),Z4490,(R Z7133 u28 28),(R (R Z386 u80 80) u104 104)⟩,⟨(R (R Z1629 u28 28) u64 64),(R Z5154 u84 84),(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨(R u62 Z2365 62),Z5599,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3327,Z6200,Z3327,Z3327⟩⟩,⟨⟨Z626,Z4688,Z7370,Z626⟩,⟨Z1799,Z5242,Z1799,Z1799⟩,⟨Z2616,Z5678,Z2616,Z2616⟩,⟨Z3645,Z6520,Z3645,Z3645⟩⟩,⟨⟨(R (R Z966 u84 84) u87 87),(R Z4972 u93 93),(R Z7550 u82 82),(R (R Z966 u84 84) u87 87)⟩,⟨Z1957,Z5434,Z1957,Z1957⟩,⟨Z2740,Z5758,Z2740,Z2740⟩,⟨Z3862,(R Z6780 u80 80),Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4336,Z6920,(R u71 (R u65 Z115 65) 71)⟩,⟨Z1358,(R (R Z5088 u84 84) u93 93),(R Z7765 u28 28),Z1358⟩,⟨Z2241,(R Z5533 u93 93),Z2241,Z2241⟩,⟨(R u57 Z3034 57),(R (R (R Z5870 u63 63) u117 117) u127 127),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z458,(R Z4540 u117 117),(R Z7208 u82 82),Z458⟩,⟨(R u65 Z1694 65),(R Z5175 u84 84),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2448 u109 109) u127 127),Z5615,(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩,⟨Z3413,Z6292,Z3413,Z3413⟩⟩,⟨⟨Z669,(R (R Z4730 u63 63) u127 127),(R (R Z7424 u28 28) u80 80),Z669⟩,⟨Z1827,Z5263,Z1827,Z1827⟩,⟨Z2658,(R Z5702 u117 117),Z2658,Z2658⟩,⟨Z3708,Z6592,Z3708,Z3708⟩⟩,⟨⟨(R u23 Z1038 23),Z4989,(R Z7590 u28 28),(R u23 Z1038 23)⟩,⟨(R u40 Z2041 40),Z5455,(R u40 Z2041 40),(R u40 Z2041 40)⟩,⟨(R u126 Z2812 126),(R (R Z5778 u63 63) u127 127),(R u126 Z2812 126),(R u126 Z2812 126)⟩,⟨(R Z4068 u93 93),(R Z6805 u82 82),(R Z4068 u93 93),(R Z4068 u93 93)⟩⟩⟩,⟨⟨⟨Z247,(R Z4398 u93 93),Z6976,Z247⟩,⟨(R u90 Z1424 90),(R (R Z5113 u84 84) u93 93),Z7801,(R u90 Z1424 90)⟩,⟨(R u76 Z2272 76),(R (R Z5551 u93 93) u109 109),(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨(R Z3119 u122 122),Z6001,(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨Z493,(R (R Z4588 u63 63) u127 127),Z7265,Z493⟩,⟨Z1739,(R (R (R Z5191 u63 63) u84 84) u127 127),Z1739,Z1739⟩,⟨(R Z2503 u80 80),Z5636,(R Z2503 u80 80),(R Z2503 u80 80)⟩,⟨Z3458,(R Z6392 u82 82),Z3458,Z3458⟩⟩,⟨⟨(R u71 Z748 71),(R Z4923 u93 93),(R Z7483 u80 80),(R u71 Z748 71)⟩,⟨Z1854,(R (R Z5288 u109 109) u117 117),Z1854,Z1854⟩,⟨Z2675,Z5718,Z2675,Z2675⟩,⟨Z3759,Z6722,Z3759,Z3759⟩⟩,⟨⟨Z1118,Z5006,Z7628,Z1118⟩,⟨(R u121 Z2117 121),(R Z5473 u109 109),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z2878,Z5799,Z2878,Z2878⟩,⟨(R (R Z4118 u63 63) u127 127),Z6826,(R (R Z4118 u63 63) u127 127),(R (R Z4118 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4172 u84 84),Z6849,(R u65 Z24 65)⟩,⟨Z1195,(R Z5029 u109 109),(R Z7693 u28 28),Z1195⟩,⟨(R Z2186 u122 122),(R (R Z5502 u63 63) u127 127),(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R u57 Z2938 57),Z5838,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u71 Z319 71),Z4460,Z7064,(R u71 Z319 71)⟩,⟨(R u23 Z1555 23),(R (R Z5140 u84 84) u109 109),(R u23 Z1555 23),(R u23 Z1555 23)⟩,⟨Z2316,(R (R (R Z5586 u63 63) u93 93) u127 127),Z2316,Z2316⟩,⟨(R u126 (R (R Z3210 u94 94) u122 122) 126),(R Z6112 u80 80),(R u126 (R (R Z3210 u94 94) u122 122) 126),(R u126 (R (R Z3210 u94 94) u122 122) 126)⟩⟩,⟨⟨(R (R u76 Z593 76) u80 80),Z4656,Z7346,(R (R u76 Z593 76) u80 80)⟩,⟨Z1764,(R Z5230 u93 93),Z1764,Z1764⟩,⟨Z2582,Z5661,Z2582,Z2582⟩,⟨Z3595,Z6464,Z3595,Z3595⟩⟩,⟨⟨Z877,(R Z4958 u109 109),(R (R Z7523 u28 28) u82 82),Z877⟩,⟨Z1924,(R Z5419 u93 93),Z1924,Z1924⟩,⟨Z2704,(R Z5743 u117 117),Z2704,Z2704⟩,⟨Z3827,Z6756,Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4240 u117 117),Z6868,(R u1 Z41 1)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R (R Z5055 u63 63) u127 127),(R Z7741 u28 28),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2221,(R (R (R Z5520 u63 63) u93 93) u127 127),Z2221,Z2221⟩,⟨(R u121 Z2962 121),(R Z5857 u117 117),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u1 Z398 1),Z4502,Z7154,(R u1 Z398 1)⟩,⟨Z1650,(R Z5160 u84 84),Z1650,Z1650⟩,⟨(R u126 Z2388 126),Z5603,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3339,(R Z6236 u80 80),Z3339,Z3339⟩⟩,⟨⟨(R (R Z650 u93 93) u109 109),Z4700,Z7384,(R (R Z650 u93 93) u109 109)⟩,⟨Z1813,(R (R Z5246 u63 63) u127 127),Z1813,Z1813⟩,⟨Z2632,(R Z5685 u109 109),Z2632,Z2632⟩,⟨Z3661,(R Z6533 u28 28),Z3661,Z3661⟩⟩,⟨⟨Z973,(R Z4977 u93 93),Z7569,Z973⟩,⟨(R Z1972 u104 104),(R (R Z5442 u63 63) u127 127),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2772,(R Z5765 u109 109),Z2772,Z2772⟩,⟨Z3868,(R Z6787 u80 80),Z3868,Z3868⟩⟩⟩,⟨⟨⟨Z141,Z4352,Z6926,Z141⟩,⟨Z1368,(R Z5096 u84 84),Z7778,Z1368⟩,⟨Z2245,(R Z5537 u93 93),Z2245,Z2245⟩,⟨(R u121 Z3058 121),Z5918,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u76 Z470 76),Z4554,(R Z7228 u28 28),(R u76 Z470 76)⟩,⟨(R u65 Z1701 65),(R (R Z5179 u84 84) u117 117),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2452 u127 127),Z5619,(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3424,(R Z6308 u80 80),Z3424,Z3424⟩⟩,⟨⟨Z683,(R (R Z4907 u84 84) u93 93),(R (R Z7444 u28 28) u80 80),Z683⟩,⟨(R u40 Z1831 40),(R (R Z5267 u63 63) u127 127),(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨Z2663,(R (R Z5706 u63 63) u127 127),Z2663,Z2663⟩,⟨Z3716,Z6632,Z3716,Z3716⟩⟩,⟨⟨(R (R (R Z1075 u87 87) u93 93) u117 117),Z4993,(R Z7595 u28 28),(R (R (R Z1075 u87 87) u93 93) u117 117)⟩,⟨(R u40 (R (R Z2052 u8 8) u39 39) 40),Z5459,(R u40 (R (R Z2052 u8 8) u39 39) 40),(R u40 (R (R Z2052 u8 8) u39 39) 40)⟩,⟨(R u126 Z2818 126),(R Z5783 u117 117),(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z4084,Z6809,Z4084,Z4084⟩⟩⟩,⟨⟨⟨(R (R Z270 u5 5) u8 8),(R Z4410 u93 93),(R Z6993 u28 28),(R (R Z270 u5 5) u8 8)⟩,⟨(R u90 (R u76 Z1432 76) 90),(R Z5118 u84 84),Z7817,(R u90 (R u76 Z1432 76) 90)⟩,⟨Z2276,(R Z5556 u93 93),Z2276,Z2276⟩,⟨Z3124,Z6016,Z3124,Z3124⟩⟩,⟨⟨(R (R Z519 u3 3) u15 15),Z4602,(R Z7295 u80 80),(R (R Z519 u3 3) u15 15)⟩,⟨Z1744,Z5210,Z1744,Z1744⟩,⟨(R u57 Z2509 57),(R (R Z5642 u63 63) u127 127),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3472,Z6408,Z3472,Z3472⟩⟩,⟨⟨Z774,Z4927,(R Z7492 u82 82),Z774⟩,⟨(R Z1865 u104 104),Z5295,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨Z2679,(R Z5725 u109 109),Z2679,Z2679⟩,⟨Z3775,Z6728,Z3775,Z3775⟩⟩,⟨⟨(R (R Z1127 u82 82) u94 94),(R (R Z5011 u63 63) u127 127),(R Z7633 u28 28),(R (R Z1127 u82 82) u94 94)⟩,⟨Z2136,Z5478,Z2136,Z2136⟩,⟨(R u40 Z2894 40),(R (R Z5806 u63 63) u127 127),(R u40 Z2894 40),(R u40 Z2894 40)⟩,⟨(R Z4132 u84 84),Z6830,(R Z4132 u84 84),(R Z4132 u84 84)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4142 u84 84),Z6837,(R u1 Z6 1)⟩,⟨(R u23 (R u7 Z1139 7) 23),Z5016,(R Z7649 u28 28),(R u23 (R u7 Z1139 7) 23)⟩,⟨Z2157,(R (R (R Z5487 u63 63) u109 109) u127 127),Z2157,Z2157⟩,⟨Z2909,(R (R Z5815 u63 63) u127 127),Z2909,Z2909⟩⟩,⟨⟨Z289,Z4424,Z7007,Z289⟩,⟨Z1469,(R Z5125 u84 84),Z7830,Z1469⟩,⟨(R u76 Z2281 76),(R (R (R (R Z5565 u63 63) u93 93) u109 109) u127 127),(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨(R u62 Z3182 62),Z6036,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨Z545,(R (R Z4620 u63 63) u127 127),(R Z7303 u80 80),Z545⟩,⟨Z1753,Z5216,Z1753,Z1753⟩,⟨(R u121 Z2541 121),(R (R (R Z5649 u63 63) u117 117) u127 127),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3528,Z6420,Z3528,Z3528⟩⟩,⟨⟨Z811,Z4932,(R Z7500 u82 82),Z811⟩,⟨(R Z1870 u104 104),Z5301,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨Z2684,(R (R (R Z5731 u63 63) u109 109) u127 127),Z2684,Z2684⟩,⟨Z3783,Z6740,Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4184 u84 84),Z6855,(R u65 Z29 65)⟩,⟨Z1223,Z5036,Z7712,Z1223⟩,⟨Z2196,(R Z5509 u93 93),Z2196,Z2196⟩,⟨(R u57 Z2943 57),Z5844,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u71 Z327 71),Z4470,(R Z7088 u82 82),(R u71 Z327 71)⟩,⟨(R (R (R Z1603 u87 87) u93 93) u127 127),(R Z5146 u84 84),(R (R (R Z1603 u87 87) u93 93) u127 127),(R (R (R Z1603 u87 87) u93 93) u127 127)⟩,⟨(R u62 Z2351 62),Z5591,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨(R u126 Z3305 126),Z6172,(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨(R (R u76 Z598 76) u80 80),(R (R Z4670 u63 63) u127 127),(R Z7359 u28 28),(R (R u76 Z598 76) u80 80)⟩,⟨(R (R Z1788 u3 3) u39 39),Z5235,(R (R Z1788 u3 3) u39 39),(R (R Z1788 u3 3) u39 39)⟩,⟨Z2598,Z5666,Z2598,Z2598⟩,⟨Z3616,Z6488,Z3616,Z3616⟩⟩,⟨⟨(R u23 Z922 23),(R (R Z4965 u63 63) u127 127),(R (R Z7530 u28 28) u82 82),(R u23 Z922 23)⟩,⟨Z1934,(R Z5425 u93 93),Z1934,Z1934⟩,⟨(R Z2716 u84 84),Z5750,(R Z2716 u84 84),(R Z2716 u84 84)⟩,⟨Z3839,(R Z6764 u80 80),Z3839,Z3839⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4252 u63 63) u127 127),Z6881,(R u65 Z62 65)⟩,⟨(R u90 Z1317 90),(R Z5062 u84 84),(R Z7750 u28 28),(R u90 Z1317 90)⟩,⟨Z2232,(R Z5526 u93 93),Z2232,Z2232⟩,⟨(R u62 (R u57 Z2971 57) 62),(R (R Z5862 u63 63) u127 127),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u65 Z424 65),Z4514,Z7175,(R u65 Z424 65)⟩,⟨Z1659,(R (R Z5165 u84 84) u109 109),Z1659,Z1659⟩,⟨(R Z2396 u109 109),Z5608,(R Z2396 u109 109),(R Z2396 u109 109)⟩,⟨Z3357,Z6252,Z3357,Z3357⟩⟩,⟨⟨Z656,(R Z4714 u117 117),(R (R (R Z7401 u28 28) u80 80) u82 82),Z656⟩,⟨Z1818,Z5255,Z1818,Z1818⟩,⟨Z2643,(R Z5694 u117 117),Z2643,Z2643⟩,⟨Z3689,(R Z6556 u28 28),Z3689,Z3689⟩⟩,⟨⟨Z982,Z4982,Z7579,Z982⟩,⟨(R u71 Z2016 71),Z5447,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u62 Z2783 62),(R Z5770 u117 117),(R u62 Z2783 62),(R u62 Z2783 62)⟩,⟨Z3877,(R Z6793 u82 82),Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),(R (R Z4368 u63 63) u127 127),(R Z6937 u80 80),(R u76 Z178 76)⟩,⟨Z1384,(R (R (R Z5101 u63 63) u84 84) u127 127),Z7785,Z1384⟩,⟨Z2254,(R (R Z5543 u93 93) u109 109),Z2254,Z2254⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z5976 u82 82),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u76 Z479 76),Z4566,(R Z7250 u28 28),(R u76 Z479 76)⟩,⟨Z1723,(R Z5184 u84 84),Z1723,Z1723⟩,⟨(R u40 Z2463 40),(R Z5626 u109 109),(R u40 Z2463 40),(R u40 Z2463 40)⟩,⟨Z3441,(R Z6352 u82 82),Z3441,Z3441⟩⟩,⟨⟨(R (R Z701 u80 80) u94 94),(R Z4914 u84 84),(R Z7458 u80 80),(R (R Z701 u80 80) u94 94)⟩,⟨(R u40 Z1837 40),Z5274,(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨Z2668,Z5711,Z2668,Z2668⟩,⟨Z3733,Z6692,Z3733,Z3733⟩⟩,⟨⟨Z1082,Z4999,Z7604,Z1082⟩,⟨Z2083,Z5466,Z2083,Z2083⟩,⟨(R u23 Z2832 23),(R Z5789 u109 109),(R u23 Z2832 23),(R u23 Z2832 23)⟩,⟨Z4096,Z6815,Z4096,Z4096⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4150 u84 84),(R Z6841 u28 28),(R u1 Z17 1)⟩,⟨(R u23 (R u7 Z1146 7) 23),(R (R Z5020 u63 63) u127 127),Z7658,(R u23 (R u7 Z1146 7) 23)⟩,⟨Z2162,Z5491,Z2162,Z2162⟩,⟨Z2922,(R (R Z5824 u109 109) u117 117),Z2922,Z2922⟩⟩,⟨⟨Z293,Z4434,Z7046,Z293⟩,⟨(R u62 Z1509 62),(R Z5131 u84 84),Z7852,(R u62 Z1509 62)⟩,⟨Z2285,(R (R (R Z5571 u63 63) u93 93) u127 127),Z2285,Z2285⟩,⟨(R (R u62 Z3194 62) u64 64),Z6056,(R (R u62 Z3194 62) u64 64),(R (R u62 Z3194 62) u64 64)⟩⟩,⟨⟨(R u76 Z580 76),(R (R Z4636 u109 109) u117 117),(R Z7322 u28 28),(R u76 Z580 76)⟩,⟨Z1757,(R (R Z5221 u63 63) u127 127),Z1757,Z1757⟩,⟨Z2560,Z5653,Z2560,Z2560⟩,⟨Z3572,Z6440,Z3572,Z3572⟩⟩,⟨⟨(R u1 Z827 1),(R (R Z4936 u63 63) u127 127),(R Z7511 u82 82),(R u1 Z827 1)⟩,⟨(R (R Z1893 u5 5) u39 39),(R (R Z5306 u63 63) u127 127),(R (R Z1893 u5 5) u39 39),(R (R Z1893 u5 5) u39 39)⟩,⟨Z2693,Z5735,Z2693,Z2693⟩,⟨Z3799,Z6747,Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4204,Z6860,(R u65 Z33 65)⟩,⟨(R (R Z1230 u84 84) u87 87),(R (R Z5041 u63 63) u127 127),(R Z7733 u28 28),(R (R Z1230 u84 84) u87 87)⟩,⟨Z2209,(R (R Z5513 u93 93) u109 109),Z2209,Z2209⟩,⟨(R u121 Z2955 121),(R (R (R Z5849 u63 63) u117 117) u127 127),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4484 u109 109),Z7114,(R u71 Z361 71)⟩,⟨Z1609,(R Z5151 u84 84),Z1609,Z1609⟩,⟨(R u62 Z2360 62),Z5596,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3319,Z6188,Z3319,Z3319⟩⟩,⟨⟨Z618,Z4682,Z7367,Z618⟩,⟨Z1793,(R Z5239 u109 109),Z1793,Z1793⟩,⟨(R (R Z2611 u82 82) u122 122),Z5673,(R (R Z2611 u82 82) u122 122),(R (R Z2611 u82 82) u122 122)⟩,⟨Z3635,Z6500,Z3635,Z3635⟩⟩,⟨⟨(R Z941 u3 3),(R Z4969 u93 93),(R Z7539 u82 82),(R Z941 u3 3)⟩,⟨Z1943,Z5431,Z1943,Z1943⟩,⟨Z2723,Z5755,Z2723,Z2723⟩,⟨Z3859,Z6770,Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4328,Z6892,(R u65 Z68 65)⟩,⟨(R (R (R u90 (R Z1340 u82 82) 90) u94 94) u122 122),(R Z5070 u84 84),(R Z7756 u28 28),(R (R (R u90 (R Z1340 u82 82) 90) u94 94) u122 122)⟩,⟨Z2238,(R Z5530 u93 93),Z2238,Z2238⟩,⟨(R u57 Z3022 57),(R (R Z5867 u63 63) u127 127),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u65 Z431 65),Z4530,(R (R Z7192 u28 28) u80 80),(R u65 Z431 65)⟩,⟨(R u1 Z1672 1),(R Z5172 u84 84),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R (R Z2427 u15 15) u39 39) u63 63),Z5612,(R (R (R Z2427 u15 15) u39 39) u63 63),(R (R (R Z2427 u15 15) u39 39) u63 63)⟩,⟨Z3375,Z6272,Z3375,Z3375⟩⟩,⟨⟨Z665,Z4724,(R Z7416 u80 80),Z665⟩,⟨(R u40 Z1823 40),Z5259,(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨Z2647,(R Z5698 u117 117),Z2647,Z2647⟩,⟨Z3696,Z6576,Z3696,Z3696⟩⟩,⟨⟨Z1023,Z4986,Z7586,Z1023⟩,⟨(R u71 Z2022 71),Z5452,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u62 Z2790 62),(R Z5775 u117 117),(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z4056,(R Z6802 u82 82),Z4056,Z4056⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4386 u93 93),(R Z6961 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1393,(R (R Z5105 u84 84) u93 93),Z7796,Z1393⟩,⟨(R Z2267 u12 12),(R (R Z5547 u93 93) u117 117),(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨Z3114,(R Z5992 u28 28),Z3114,Z3114⟩⟩,⟨⟨(R u90 Z483 90),Z4580,Z7261,(R u90 Z483 90)⟩,⟨Z1734,(R (R Z5188 u84 84) u117 117),Z1734,Z1734⟩,⟨Z2481,Z5632,Z2481,Z2481⟩,⟨Z3449,(R Z6368 u82 82),Z3449,Z3449⟩⟩,⟨⟨(R u71 Z742 71),(R Z4919 u84 84),(R Z7470 u80 80),(R u71 Z742 71)⟩,⟨Z1848,(R Z5281 u117 117),Z1848,Z1848⟩,⟨Z2672,Z5715,Z2672,Z2672⟩,⟨Z3754,(R Z6716 u80 80),Z3754,Z3754⟩⟩,⟨⟨Z1100,Z5003,Z7615,Z1100⟩,⟨(R u57 Z2099 57),Z5470,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R (R (R Z2875 u87 87) u117 117) u127 127),Z5796,(R (R (R Z2875 u87 87) u117 117) u127 127),(R (R (R Z2875 u87 87) u117 117) u127 127)⟩,⟨Z4112,(R Z6819 u28 28),Z4112,Z4112⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4166 u84 84),(R Z6846 u28 28),(R u65 Z21 65)⟩,⟨(R u23 Z1187 23),Z5024,Z7672,(R u23 Z1187 23)⟩,⟨Z2180,Z5496,Z2180,Z2180⟩,⟨(R Z2929 u104 104),(R (R (R (R Z5834 u63 63) u109 109) u117 117) u127 127),(R Z2929 u104 104),(R Z2929 u104 104)⟩⟩,⟨⟨Z297,Z4448,(R Z7058 u28 28),Z297⟩,⟨(R u62 Z1520 62),(R Z5136 u84 84),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2289,(R (R Z5581 u93 93) u117 117),Z2289,Z2289⟩,⟨(R u126 Z3201 126),Z6080,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u76 Z587 76),(R (R (R Z4648 u63 63) u109 109) u127 127),Z7334,(R u76 Z587 76)⟩,⟨Z1761,(R Z5226 u93 93),Z1761,Z1761⟩,⟨Z2572,Z5657,Z2572,Z2572⟩,⟨Z3589,Z6452,Z3589,Z3589⟩⟩,⟨⟨(R u65 Z854 65),Z4955,(R Z7520 u82 82),(R u65 Z854 65)⟩,⟨(R (R Z1921 u109 109) u117 117),(R (R Z5311 u63 63) u127 127),(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨Z2698,Z5740,Z2698,Z2698⟩,⟨Z3806,Z6753,Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4218,Z6865,(R u1 Z38 1)⟩,⟨Z1235,Z5048,(R Z7738 u28 28),Z1235⟩,⟨Z2216,(R (R Z5517 u93 93) u117 117),Z2216,Z2216⟩,⟨(R u121 Z2959 121),Z5854,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z387,Z4494,Z7138,Z387⟩,⟨(R (R Z1632 u28 28) u64 64),(R Z5155 u84 84),(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨(R u62 Z2367 62),(R Z5600 u109 109),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3333,Z6212,Z3333,Z3333⟩⟩,⟨⟨(R Z646 u93 93),(R (R Z4692 u63 63) u127 127),Z7375,(R Z646 u93 93)⟩,⟨Z1802,(R Z5243 u117 117),Z1802,Z1802⟩,⟨Z2619,(R (R Z5679 u63 63) u127 127),Z2619,Z2619⟩,⟨Z3647,Z6523,Z3647,Z3647⟩⟩,⟨⟨(R Z967 u84 84),(R Z4973 u93 93),(R Z7551 u82 82),(R Z967 u84 84)⟩,⟨Z1968,Z5436,Z1968,Z1968⟩,⟨Z2741,Z5759,Z2741,Z2741⟩,⟨Z3863,(R Z6782 u80 80),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4340 u109 109),(R Z6922 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1361,(R Z5092 u84 84),(R Z7766 u28 28),Z1361⟩,⟨Z2242,(R (R Z5534 u93 93) u109 109),Z2242,Z2242⟩,⟨(R u121 Z3046 121),(R (R (R Z5871 u63 63) u117 117) u127 127),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R (R Z461 u12 12) u26 26),Z4542,(R Z7217 u28 28),(R (R Z461 u12 12) u26 26)⟩,⟨(R u65 Z1695 65),(R Z5176 u84 84),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2449 u109 109),(R (R Z5616 u63 63) u127 127),(R Z2449 u109 109),(R Z2449 u109 109)⟩,⟨Z3415,(R (R Z6296 u80 80) u82 82),Z3415,Z3415⟩⟩,⟨⟨Z675,(R (R Z4732 u63 63) u127 127),(R (R Z7434 u28 28) u80 80),Z675⟩,⟨Z1828,(R Z5264 u117 117),Z1828,Z1828⟩,⟨Z2660,(R Z5703 u117 117),Z2660,Z2660⟩,⟨Z3710,Z6596,Z3710,Z3710⟩⟩,⟨⟨Z1041,(R (R Z4990 u63 63) u127 127),(R Z7591 u28 28),Z1041⟩,⟨(R u40 Z2042 40),(R Z5456 u109 109),(R u40 Z2042 40),(R u40 Z2042 40)⟩,⟨(R u126 Z2813 126),(R Z5779 u117 117),(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨Z4072,Z6806,Z4072,Z4072⟩⟩⟩,⟨⟨⟨Z267,(R Z4400 u93 93),Z6980,Z267⟩,⟨(R u76 Z1426 76),(R (R (R (R Z5114 u63 63) u84 84) u93 93) u127 127),Z7802,(R u76 Z1426 76)⟩,⟨Z2273,(R Z5552 u93 93),Z2273,Z2273⟩,⟨(R Z3120 u122 122),Z6003,(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R (R (R Z514 u3 3) u12 12) u15 15),Z4594,Z7274,(R (R (R Z514 u3 3) u12 12) u15 15)⟩,⟨Z1740,(R (R (R Z5192 u63 63) u84 84) u127 127),Z1740,Z1740⟩,⟨(R (R Z2504 u80 80) u104 104),(R (R Z5637 u63 63) u127 127),(R (R Z2504 u80 80) u104 104),(R (R Z2504 u80 80) u104 104)⟩,⟨Z3469,(R Z6396 u82 82),Z3469,Z3469⟩⟩,⟨⟨(R u71 Z749 71),Z4924,(R Z7489 u82 82),(R u71 Z749 71)⟩,⟨Z1858,(R (R (R Z5291 u63 63) u109 109) u127 127),Z1858,Z1858⟩,⟨Z2676,Z5719,Z2676,Z2676⟩,⟨Z3760,Z6723,Z3760,Z3760⟩⟩,⟨⟨(R (R Z1123 u82 82) u94 94),(R Z5008 u117 117),Z7630,(R (R Z1123 u82 82) u94 94)⟩,⟨(R u121 Z2119 121),Z5474,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u40 Z2884 40),Z5800,(R u40 Z2884 40),(R u40 Z2884 40)⟩,⟨(R (R Z4120 u63 63) u127 127),Z6827,(R (R Z4120 u63 63) u127 127),(R (R Z4120 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4176 u84 84) u117 117),Z6850,(R u65 Z25 65)⟩,⟨Z1197,(R Z5030 u109 109),(R Z7694 u28 28),Z1197⟩,⟨(R Z2187 u122 122),(R Z5503 u117 117),(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R u57 Z2939 57),(R Z5839 u117 117),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z320 71),Z4462,Z7067,(R u71 Z320 71)⟩,⟨(R u23 Z1558 23),(R Z5141 u84 84),(R u23 Z1558 23),(R u23 Z1558 23)⟩,⟨Z2318,Z5587,Z2318,Z2318⟩,⟨(R u126 Z3301 126),Z6120,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R (R u76 Z594 76) u80 80),(R Z4660 u117 117),(R Z7353 u28 28),(R (R u76 Z594 76) u80 80)⟩,⟨Z1765,(R (R Z5231 u93 93) u117 117),Z1765,Z1765⟩,⟨Z2584,(R (R Z5662 u63 63) u127 127),Z2584,Z2584⟩,⟨Z3596,Z6468,Z3596,Z3596⟩⟩,⟨⟨Z887,Z4959,(R (R Z7524 u28 28) u82 82),Z887⟩,⟨(R u40 Z1925 40),(R Z5420 u93 93),(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨Z2706,Z5744,Z2706,Z2706⟩,⟨Z3829,Z6757,Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4242,Z6870,(R u1 Z42 1)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R (R Z5056 u63 63) u127 127),(R Z7742 u28 28),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2222,(R Z5521 u93 93),Z2222,Z2222⟩,⟨(R u121 Z2963 121),(R Z5858 u117 117),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u1 Z402 1),Z4504,Z7155,(R u1 Z402 1)⟩,⟨(R (R Z1653 u80 80) u94 94),(R (R Z5161 u84 84) u117 117),(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,⟨(R u126 Z2390 126),(R Z5604 u117 117),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3351,(R Z6240 u82 82),Z3351,Z3351⟩⟩,⟨⟨(R (R Z651 u93 93) u109 109),Z4702,Z7392,(R (R Z651 u93 93) u109 109)⟩,⟨Z1814,Z5247,Z1814,Z1814⟩,⟨Z2635,(R (R (R Z5686 u63 63) u109 109) u127 127),Z2635,Z2635⟩,⟨Z3663,(R Z6535 u28 28),Z3663,Z3663⟩⟩,⟨⟨Z974,(R (R (R Z4978 u63 63) u93 93) u127 127),Z7571,Z974⟩,⟨(R Z1973 u104 104),Z5443,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u62 Z2774 62),(R Z5766 u109 109),(R u62 Z2774 62),(R u62 Z2774 62)⟩,⟨Z3873,(R Z6789 u80 80),Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R (R (R Z162 u3 3) u8 8) u12 12),(R Z4356 u117 117),Z6928,(R (R (R Z162 u3 3) u8 8) u12 12)⟩,⟨Z1372,(R Z5097 u84 84),Z7779,Z1372⟩,⟨Z2247,(R (R Z5538 u93 93) u117 117),Z2247,Z2247⟩,⟨(R u121 Z3059 121),Z5956,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u90 Z472 90),Z4556,(R Z7238 u28 28),(R u90 Z472 90)⟩,⟨(R u65 Z1703 65),(R Z5180 u84 84),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2453 u109 109) u127 127),Z5620,(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,⟨Z3425,(R (R Z6312 u28 28) u80 80),Z3425,Z3425⟩⟩,⟨⟨Z685,(R Z4908 u84 84),(R (R Z7445 u28 28) u80 80),Z685⟩,⟨Z1833,Z5268,Z1833,Z1833⟩,⟨Z2664,(R (R Z5707 u63 63) u127 127),Z2664,Z2664⟩,⟨Z3718,Z6644,Z3718,Z3718⟩⟩,⟨⟨Z1076,(R Z4994 u109 109),(R Z7596 u28 28),Z1076⟩,⟨(R u40 (R (R Z2053 u8 8) u39 39) 40),Z5461,(R u40 (R (R Z2053 u8 8) u39 39) 40),(R u40 (R (R Z2053 u8 8) u39 39) 40)⟩,⟨(R Z2821 u117 117),(R (R (R Z5785 u63 63) u117 117) u127 127),(R Z2821 u117 117),(R Z2821 u117 117)⟩,⟨Z4086,Z6810,Z4086,Z4086⟩⟩⟩,⟨⟨⟨(R (R Z271 u5 5) u8 8),(R Z4412 u93 93),(R Z6994 u28 28),(R (R Z271 u5 5) u8 8)⟩,⟨(R u90 Z1433 90),(R (R Z5119 u84 84) u109 109),Z7822,(R u90 Z1433 90)⟩,⟨(R u76 Z2277 76),(R (R (R Z5558 u63 63) u93 93) u127 127),(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6020,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u76 Z523 76),(R Z4608 u117 117),(R (R Z7297 u28 28) u80 80),(R u76 Z523 76)⟩,⟨Z1746,Z5211,Z1746,Z1746⟩,⟨(R u57 Z2512 57),(R Z5643 u117 117),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3475,(R Z6409 u28 28),Z3475,Z3475⟩⟩,⟨⟨(R (R (R Z779 u8 8) u12 12) u15 15),Z4928,(R Z7494 u82 82),(R (R (R Z779 u8 8) u12 12) u15 15)⟩,⟨(R Z1866 u104 104),Z5296,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨Z2680,(R Z5726 u109 109),Z2680,Z2680⟩,⟨Z3776,Z6735,Z3776,Z3776⟩⟩,⟨⟨(R (R Z1128 u82 82) u94 94),Z5012,Z7634,(R (R Z1128 u82 82) u94 94)⟩,⟨Z2141,Z5479,Z2141,Z2141⟩,⟨(R u40 Z2897 40),Z5808,(R u40 Z2897 40),(R u40 Z2897 40)⟩,⟨(R (R Z4134 u84 84) u93 93),Z6831,(R (R Z4134 u84 84) u93 93),(R (R Z4134 u84 84) u93 93)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4144 u84 84),Z6838,(R u1 Z7 1)⟩,⟨(R u23 (R u7 Z1141 7) 23),(R Z5017 u117 117),(R Z7650 u28 28),(R u23 (R u7 Z1141 7) 23)⟩,⟨Z2159,Z5488,Z2159,Z2159⟩,⟨Z2911,(R (R Z5816 u63 63) u127 127),Z2911,Z2911⟩⟩,⟨⟨Z290,Z4428,Z7014,Z290⟩,⟨Z1470,(R (R (R Z5126 u63 63) u84 84) u127 127),Z7831,Z1470⟩,⟨Z2282,(R Z5566 u93 93),Z2282,Z2282⟩,⟨(R u62 Z3191 62),Z6040,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u76 Z574 76),(R Z4624 u109 109),(R Z7306 u80 80),(R u76 Z574 76)⟩,⟨Z1754,Z5217,Z1754,Z1754⟩,⟨(R u121 Z2542 121),Z5650,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3531,Z6424,Z3531,Z3531⟩⟩,⟨⟨(R u1 Z814 1),(R Z4933 u117 117),(R Z7501 u82 82),(R u1 Z814 1)⟩,⟨Z1871,(R (R Z5302 u63 63) u127 127),Z1871,Z1871⟩,⟨Z2685,Z5732,Z2685,Z2685⟩,⟨Z3784,Z6741,Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R Z4186 u63 63) u84 84) u127 127),Z6856,(R u65 Z30 65)⟩,⟨Z1224,Z5037,Z7714,Z1224⟩,⟨Z2198,(R Z5510 u93 93),Z2198,Z2198⟩,⟨(R u57 Z2945 57),Z5845,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z329 71),Z4472,(R Z7097 u28 28),(R u71 Z329 71)⟩,⟨(R (R Z1604 u87 87) u127 127),(R (R (R Z5147 u63 63) u84 84) u127 127),(R (R Z1604 u87 87) u127 127),(R (R Z1604 u87 87) u127 127)⟩,⟨(R u62 Z2354 62),Z5592,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨(R u126 Z3306 126),(R Z6176 u80 80),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z599,(R (R Z4672 u63 63) u127 127),(R Z7361 u28 28),Z599⟩,⟨(R (R Z1790 u3 3) u39 39),Z5236,(R (R Z1790 u3 3) u39 39),(R (R Z1790 u3 3) u39 39)⟩,⟨(R Z2607 u122 122),(R Z5668 u117 117),(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3619,Z6492,Z3619,Z3619⟩⟩,⟨⟨(R u23 Z924 23),(R Z4966 u93 93),(R Z7532 u82 82),(R u23 Z924 23)⟩,⟨(R u40 Z1935 40),(R (R Z5427 u93 93) u117 117),(R u40 Z1935 40),(R u40 Z1935 40)⟩,⟨(R Z2717 u84 84),(R (R Z5751 u63 63) u127 127),(R Z2717 u84 84),(R Z2717 u84 84)⟩,⟨Z3840,Z6766,Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4316 u93 93),Z6882,(R u65 Z63 65)⟩,⟨(R (R (R u90 (R Z1336 u82 82) 90) u94 94) u122 122),(R Z5063 u84 84),(R Z7751 u28 28),(R (R (R u90 (R Z1336 u82 82) 90) u94 94) u122 122)⟩,⟨Z2233,(R Z5527 u93 93),Z2233,Z2233⟩,⟨Z3018,(R Z5863 u117 117),Z3018,Z3018⟩⟩,⟨⟨(R u65 Z427 65),Z4516,(R Z7178 u28 28),(R u65 Z427 65)⟩,⟨(R u1 Z1663 1),(R (R (R Z5168 u84 84) u109 109) u117 117),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2401,(R Z5609 u109 109),Z2401,Z2401⟩,⟨Z3359,(R Z6256 u28 28),Z3359,Z3359⟩⟩,⟨⟨Z657,(R Z4716 u117 117),(R (R Z7404 u80 80) u82 82),Z657⟩,⟨(R u40 Z1819 40),Z5256,(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨Z2644,Z5695,Z2644,Z2644⟩,⟨Z3690,(R Z6560 u28 28),Z3690,Z3690⟩⟩,⟨⟨Z983,(R Z4983 u109 109),Z7581,Z983⟩,⟨(R u71 Z2018 71),Z5448,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u62 Z2786 62),Z5771,(R u62 Z2786 62),(R u62 Z2786 62)⟩,⟨Z3878,(R Z6795 u82 82),Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u76 Z182 76),(R Z4372 u93 93),(R Z6939 u80 80),(R u76 Z182 76)⟩,⟨Z1389,(R (R Z5102 u84 84) u93 93),Z7791,Z1389⟩,⟨Z2256,(R Z5544 u93 93),Z2256,Z2256⟩,⟨(R (R Z3094 u28 28) u64 64),Z5980,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u90 (R u76 Z480 76) 90),Z4570,(R Z7255 u28 28),(R u90 (R u76 Z480 76) 90)⟩,⟨Z1724,(R Z5185 u84 84),Z1724,Z1724⟩,⟨Z2467,(R Z5627 u109 109),Z2467,Z2467⟩,⟨Z3443,(R Z6356 u82 82),Z3443,Z3443⟩⟩,⟨⟨(R (R Z702 u80 80) u94 94),(R Z4916 u84 84),(R Z7459 u80 80),(R (R Z702 u80 80) u94 94)⟩,⟨Z1842,(R (R Z5276 u63 63) u127 127),Z1842,Z1842⟩,⟨Z2669,Z5712,Z2669,Z2669⟩,⟨Z3735,Z6704,Z3735,Z3735⟩⟩,⟨⟨Z1086,Z5000,Z7605,Z1086⟩,⟨(R u57 Z2086 57),Z5467,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u23 Z2838 23),(R (R Z5792 u109 109) u117 117),(R u23 Z2838 23),(R u23 Z2838 23)⟩,⟨Z4098,Z6816,Z4098,Z4098⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),(R Z4154 u84 84),(R Z6842 u28 28),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨(R u23 (R u7 Z1148 7) 23),(R Z5021 u109 109),Z7665,(R u23 (R u7 Z1148 7) 23)⟩,⟨Z2164,Z5492,Z2164,Z2164⟩,⟨(R Z2925 u104 104),(R (R (R Z5827 u63 63) u109 109) u127 127),(R Z2925 u104 104),(R Z2925 u104 104)⟩⟩,⟨⟨Z294,(R Z4440 u109 109),Z7049,Z294⟩,⟨(R u62 Z1510 62),(R Z5132 u84 84),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u76 Z2286 76),(R (R Z5573 u93 93) u117 117),(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨(R u126 Z3195 126),Z6060,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u76 Z581 76),(R Z4640 u109 109),Z7325,(R u76 Z581 76)⟩,⟨Z1758,(R Z5222 u93 93),Z1758,Z1758⟩,⟨Z2561,Z5654,Z2561,Z2561⟩,⟨Z3574,Z6443,Z3574,Z3574⟩⟩,⟨⟨(R u65 Z849 65),(R Z4952 u93 93),(R (R Z7512 u28 28) u82 82),(R u65 Z849 65)⟩,⟨(R (R Z1894 u5 5) u39 39),(R Z5307 u117 117),(R (R Z1894 u5 5) u39 39),(R (R Z1894 u5 5) u39 39)⟩,⟨Z2694,Z5736,Z2694,Z2694⟩,⟨Z3801,(R Z6749 u80 80),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4206,Z6861,(R u65 Z34 65)⟩,⟨(R (R Z1231 u84 84) u87 87),(R Z5043 u117 117),(R Z7734 u28 28),(R (R Z1231 u84 84) u87 87)⟩,⟨Z2210,(R Z5514 u93 93),Z2210,Z2210⟩,⟨(R u121 Z2956 121),Z5850,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z363 71),Z4486,Z7121,(R u71 Z363 71)⟩,⟨Z1614,(R Z5152 u84 84),Z1614,Z1614⟩,⟨(R u62 Z2362 62),(R (R Z5597 u63 63) u127 127),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3321,Z6192,Z3321,Z3321⟩⟩,⟨⟨(R (R Z620 u5 5) u15 15),Z4684,Z7368,(R (R Z620 u5 5) u15 15)⟩,⟨Z1794,Z5240,Z1794,Z1794⟩,⟨(R (R Z2612 u82 82) u122 122),Z5674,(R (R Z2612 u82 82) u122 122),(R (R Z2612 u82 82) u122 122)⟩,⟨Z3642,Z6508,Z3642,Z3642⟩⟩,⟨⟨Z958,(R Z4970 u93 93),(R Z7548 u82 82),Z958⟩,⟨Z1949,Z5432,Z1949,Z1949⟩,⟨Z2726,Z5756,Z2726,Z2726⟩,⟨Z3860,Z6772,Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4332,(R Z6907 u28 28),(R u65 Z70 65)⟩,⟨Z1341,(R Z5071 u84 84),(R Z7757 u28 28),Z1341⟩,⟨Z2239,(R (R (R Z5531 u63 63) u93 93) u127 127),Z2239,Z2239⟩,⟨(R u57 Z3032 57),(R (R Z5868 u63 63) u127 127),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z436,Z4534,(R Z7200 u80 80),Z436⟩,⟨(R u65 Z1689 65),(R Z5173 u84 84),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2432,(R Z5613 u117 117),Z2432,Z2432⟩,⟨Z3376,Z6284,Z3376,Z3376⟩⟩,⟨⟨Z666,(R (R Z4726 u63 63) u127 127),(R Z7420 u80 80),Z666⟩,⟨(R u40 Z1824 40),Z5261,(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨Z2651,Z5700,Z2651,Z2651⟩,⟨Z3706,Z6580,Z3706,Z3706⟩⟩,⟨⟨(R u23 Z1027 23),(R Z4987 u117 117),(R Z7588 u28 28),(R u23 Z1027 23)⟩,⟨(R u71 Z2023 71),(R (R Z5453 u63 63) u127 127),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u62 Z2792 62),Z5776,(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z4064,(R Z6803 u82 82),Z4064,Z4064⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4392 u93 93) u109 109),Z6969,(R u71 (R u65 Z232 65) 71)⟩,⟨(R u90 Z1421 90),(R (R Z5106 u84 84) u93 93),Z7799,(R u90 Z1421 90)⟩,⟨Z2269,(R Z5548 u93 93),Z2269,Z2269⟩,⟨Z3117,Z5996,Z3117,Z3117⟩⟩,⟨⟨(R u90 Z485 90),Z4582,Z7262,(R u90 Z485 90)⟩,⟨Z1735,(R (R (R (R Z5189 u63 63) u84 84) u117 117) u127 127),Z1735,Z1735⟩,⟨Z2486,Z5633,Z2486,Z2486⟩,⟨Z3452,(R Z6376 u82 82),Z3452,Z3452⟩⟩,⟨⟨(R u71 Z745 71),(R (R (R Z4920 u63 63) u84 84) u127 127),(R Z7471 u80 80),(R u71 Z745 71)⟩,⟨Z1852,Z5282,Z1852,Z1852⟩,⟨Z2673,(R (R Z5716 u63 63) u127 127),Z2673,Z2673⟩,⟨Z3756,Z6718,Z3756,Z3756⟩⟩,⟨⟨Z1102,(R Z5004 u109 109),Z7616,Z1102⟩,⟨Z2105,Z5471,Z2105,Z2105⟩,⟨(R (R Z2876 u87 87) u127 127),Z5797,(R (R Z2876 u87 87) u127 127),(R (R Z2876 u87 87) u127 127)⟩,⟨Z4114,Z6822,Z4114,Z4114⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4168 u84 84),(R Z6847 u28 28),(R u65 Z22 65)⟩,⟨(R u23 Z1191 23),Z5026,(R Z7688 u28 28),(R u23 Z1191 23)⟩,⟨(R Z2183 u122 122),(R (R Z5498 u63 63) u127 127),(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R Z2930 u104 104),(R (R (R Z5836 u63 63) u109 109) u127 127),(R Z2930 u104 104),(R Z2930 u104 104)⟩⟩,⟨⟨Z298,Z4452,Z7059,Z298⟩,⟨Z1553,(R (R (R Z5137 u63 63) u84 84) u127 127),Z1553,Z1553⟩,⟨Z2302,(R (R (R (R Z5583 u63 63) u93 93) u117 117) u127 127),Z2302,Z2302⟩,⟨(R u126 Z3202 126),Z6092,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u76 Z588 76),Z4650,Z7337,(R u76 Z588 76)⟩,⟨Z1762,(R Z5228 u93 93),Z1762,Z1762⟩,⟨Z2576,(R Z5659 u117 117),Z2576,Z2576⟩,⟨Z3591,(R Z6456 u28 28),Z3591,Z3591⟩⟩,⟨⟨(R u65 Z856 65),Z4956,(R Z7521 u82 82),(R u65 Z856 65)⟩,⟨(R (R Z1922 u109 109) u117 117),(R (R Z5312 u63 63) u127 127),(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨Z2700,Z5741,Z2700,Z2700⟩,⟨Z3823,(R Z6754 u28 28),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4224 u109 109),Z6866,(R u1 Z39 1)⟩,⟨(R u57 Z1248 57),(R (R Z5050 u63 63) u127 127),(R Z7739 u28 28),(R u57 Z1248 57)⟩,⟨Z2217,(R Z5518 u93 93),Z2217,Z2217⟩,⟨(R u121 Z2960 121),Z5855,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u1 Z389 1),Z4496,Z7143,(R u1 Z389 1)⟩,⟨Z1637,(R (R (R Z5156 u63 63) u84 84) u127 127),Z1637,Z1637⟩,⟨(R u62 Z2368 62),Z5601,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3335,Z6224,Z3335,Z3335⟩⟩,⟨⟨(R Z647 u109 109),(R Z4696 u117 117),Z7380,(R Z647 u109 109)⟩,⟨Z1805,Z5244,Z1805,Z1805⟩,⟨Z2620,(R Z5681 u109 109),Z2620,Z2620⟩,⟨Z3651,Z6524,Z3651,Z3651⟩⟩,⟨⟨(R (R Z968 u84 84) u87 87),(R (R Z4975 u93 93) u117 117),(R Z7566 u82 82),(R (R Z968 u84 84) u87 87)⟩,⟨Z1969,Z5437,Z1969,Z1969⟩,⟨Z2743,(R (R Z5760 u63 63) u127 127),Z2743,Z2743⟩,⟨Z3864,(R (R Z6783 u28 28) u80 80),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4344,Z6923,(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1363 u28 28),(R Z5093 u84 84),(R Z7767 u28 28),(R Z1363 u28 28)⟩,⟨Z2243,(R Z5535 u93 93),Z2243,Z2243⟩,⟨(R u121 Z3047 121),(R (R Z5872 u63 63) u127 127),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R Z462 u12 12),Z4544,Z7218,(R Z462 u12 12)⟩,⟨(R u65 Z1698 65),(R (R (R Z5177 u63 63) u84 84) u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2450 u109 109) u127 127),(R Z5617 u109 109),(R (R Z2450 u109 109) u127 127),(R (R Z2450 u109 109) u127 127)⟩,⟨Z3417,(R Z6300 u80 80),Z3417,Z3417⟩⟩,⟨⟨Z677,(R Z4904 u84 84),(R Z7437 u80 80),Z677⟩,⟨(R u40 Z1829 40),Z5265,(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨Z2661,(R (R (R Z5704 u63 63) u117 117) u127 127),Z2661,Z2661⟩,⟨Z3712,Z6600,Z3712,Z3712⟩⟩,⟨⟨(R (R (R Z1073 u87 87) u93 93) u117 117),Z4991,(R Z7593 u28 28),(R (R (R Z1073 u87 87) u93 93) u117 117)⟩,⟨(R u40 Z2044 40),Z5457,(R u40 Z2044 40),(R u40 Z2044 40)⟩,⟨(R u126 Z2815 126),Z5780,(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z4080,Z6807,Z4080,Z4080⟩⟩⟩,⟨⟨⟨(R (R Z268 u5 5) u8 8),(R Z4402 u93 93),Z6990,(R (R Z268 u5 5) u8 8)⟩,⟨Z1427,(R Z5116 u84 84),Z7806,Z1427⟩,⟨Z2274,(R Z5553 u93 93),Z2274,Z2274⟩,⟨(R Z3121 u122 122),Z6004,(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩,⟨⟨(R (R (R Z515 u3 3) u12 12) u15 15),Z4596,Z7275,(R (R (R Z515 u3 3) u12 12) u15 15)⟩,⟨Z1741,(R Z5208 u93 93),Z1741,Z1741⟩,⟨(R (R Z2505 u80 80) u104 104),(R Z5639 u117 117),(R (R Z2505 u80 80) u104 104),(R (R Z2505 u80 80) u104 104)⟩,⟨Z3470,(R Z6400 u82 82),Z3470,Z3470⟩⟩,⟨⟨(R u71 Z751 71),Z4925,(R Z7490 u82 82),(R u71 Z751 71)⟩,⟨Z1859,Z5292,Z1859,Z1859⟩,⟨Z2677,Z5722,Z2677,Z2677⟩,⟨Z3762,Z6724,Z3762,Z3762⟩⟩,⟨⟨(R (R Z1124 u82 82) u94 94),Z5009,Z7631,(R (R Z1124 u82 82) u94 94)⟩,⟨(R u121 Z2123 121),Z5475,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2885,(R (R Z5801 u63 63) u127 127),Z2885,Z2885⟩,⟨(R Z4122 u84 84),Z6828,(R Z4122 u84 84),(R Z4122 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4178 u84 84),Z6852,(R u65 Z26 65)⟩,⟨Z1200,(R (R Z5032 u109 109) u117 117),(R Z7695 u28 28),Z1200⟩,⟨(R Z2188 u122 122),(R (R (R Z5505 u63 63) u117 117) u127 127),(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨(R u57 Z2940 57),Z5840,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z322 71),Z4464,(R Z7069 u80 80),(R u71 Z322 71)⟩,⟨(R u23 Z1564 23),(R Z5142 u84 84),(R u23 Z1564 23),(R u23 Z1564 23)⟩,⟨Z2319,Z5588,Z2319,Z2319⟩,⟨(R u126 Z3302 126),Z6124,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R (R u76 Z595 76) u80 80),Z4662,(R Z7354 u28 28),(R (R u76 Z595 76) u80 80)⟩,⟨Z1767,(R Z5232 u93 93),Z1767,Z1767⟩,⟨Z2585,Z5663,Z2585,Z2585⟩,⟨Z3613,Z6472,Z3613,Z3613⟩⟩,⟨⟨(R Z888 u26 26),Z4960,(R (R Z7525 u28 28) u82 82),(R Z888 u26 26)⟩,⟨(R u40 Z1928 40),(R Z5421 u93 93),(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨Z2709,(R Z5747 u117 117),Z2709,Z2709⟩,⟨Z3830,Z6760,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4244,Z6872,(R u1 Z43 1)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R Z5058 u84 84),(R Z7744 u28 28),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2223,(R Z5522 u93 93),Z2223,Z2223⟩,⟨(R (R u121 Z2964 121) u122 122),(R (R (R Z5859 u63 63) u117 117) u127 127),(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨(R u1 Z405 1),Z4506,Z7156,(R u1 Z405 1)⟩,⟨(R Z1654 u94 94),(R Z5162 u84 84),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R u126 Z2391 126),Z5605,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3352,Z6244,Z3352,Z3352⟩⟩,⟨⟨Z652,Z4704,Z7394,Z652⟩,⟨Z1815,Z5252,Z1815,Z1815⟩,⟨Z2637,Z5691,Z2637,Z2637⟩,⟨Z3670,(R Z6536 u28 28),Z3670,Z3670⟩⟩,⟨⟨Z976,Z4979,Z7576,Z976⟩,⟨(R Z1974 u104 104),Z5444,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u62 Z2777 62),(R (R (R Z5767 u63 63) u109 109) u127 127),(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3874,(R Z6790 u80 80),Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R (R (R Z163 u3 3) u8 8) u12 12),Z4360,Z6931,(R (R (R Z163 u3 3) u8 8) u12 12)⟩,⟨Z1373,(R (R Z5098 u84 84) u117 117),Z7780,Z1373⟩,⟨Z2248,(R Z5539 u93 93),Z2248,Z2248⟩,⟨(R u121 Z3060 121),Z5964,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z473,(R Z4560 u109 109),Z7244,Z473⟩,⟨Z1706,(R Z5181 u84 84),Z1706,Z1706⟩,⟨Z2454,Z5622,Z2454,Z2454⟩,⟨Z3427,(R Z6316 u80 80),Z3427,Z3427⟩⟩,⟨⟨Z687,(R Z4910 u84 84),(R (R Z7446 u28 28) u80 80),Z687⟩,⟨Z1834,Z5270,Z1834,Z1834⟩,⟨Z2665,Z5708,Z2665,Z2665⟩,⟨Z3725,Z6660,Z3725,Z3725⟩⟩,⟨⟨Z1077,Z4995,Z7598,Z1077⟩,⟨(R u40 (R (R Z2054 u8 8) u39 39) 40),(R (R Z5463 u63 63) u127 127),(R u40 (R (R Z2054 u8 8) u39 39) 40),(R u40 (R (R Z2054 u8 8) u39 39) 40)⟩,⟨Z2825,Z5786,Z2825,Z2825⟩,⟨(R Z4090 u109 109),Z6811,(R Z4090 u109 109),(R Z4090 u109 109)⟩⟩⟩,⟨⟨⟨Z284,(R Z4416 u93 93),(R Z6995 u28 28),Z284⟩,⟨(R u90 (R u76 Z1436 76) 90),(R Z5120 u84 84),Z7827,(R u90 (R u76 Z1436 76) 90)⟩,⟨(R u76 Z2278 76),(R (R Z5560 u93 93) u109 109),(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6024,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u76 Z526 76),Z4610,(R Z7298 u80 80),(R u76 Z526 76)⟩,⟨Z1749,Z5212,Z1749,Z1749⟩,⟨(R u57 Z2518 57),Z5644,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3489,(R Z6411 u28 28),Z3489,Z3489⟩⟩,⟨⟨(R (R (R Z780 u8 8) u12 12) u15 15),(R Z4929 u109 109),(R Z7495 u82 82),(R (R (R Z780 u8 8) u12 12) u15 15)⟩,⟨(R Z1867 u104 104),(R (R Z5297 u63 63) u127 127),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z2681,(R (R Z5728 u109 109) u117 117),Z2681,Z2681⟩,⟨Z3778,Z6737,Z3778,Z3778⟩⟩,⟨⟨(R u23 (R u7 Z1132 7) 23),(R Z5013 u109 109),Z7637,(R u23 (R u7 Z1132 7) 23)⟩,⟨Z2145,(R (R Z5480 u63 63) u127 127),Z2145,Z2145⟩,⟨(R Z2900 u64 64),(R (R Z5810 u63 63) u127 127),(R Z2900 u64 64),(R Z2900 u64 64)⟩,⟨(R (R Z4136 u84 84) u93 93),Z6832,(R (R Z4136 u84 84) u93 93),(R (R Z4136 u84 84) u93 93)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z4146 u84 84),(R Z6839 u28 28),(R u1 Z15 1)⟩,⟨(R u23 (R u7 Z1143 7) 23),Z5018,Z7656,(R u23 (R u7 Z1143 7) 23)⟩,⟨Z2160,Z5489,Z2160,Z2160⟩,⟨Z2913,(R (R Z5819 u109 109) u117 117),Z2913,Z2913⟩⟩,⟨⟨Z291,Z4430,Z7031,Z291⟩,⟨Z1472,(R Z5127 u84 84),Z7832,Z1472⟩,⟨(R u76 Z2283 76),(R (R Z5568 u93 93) u117 117),(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨(R u62 Z3192 62),(R Z6044 u80 80),(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R u76 Z575 76),(R Z4628 u109 109),(R (R Z7310 u28 28) u82 82),(R u76 Z575 76)⟩,⟨Z1755,Z5219,Z1755,Z1755⟩,⟨(R u121 Z2547 121),(R (R Z5651 u63 63) u127 127),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3534,Z6428,Z3534,Z3534⟩⟩,⟨⟨(R u1 Z823 1),Z4934,(R (R Z7502 u28 28) u82 82),(R u1 Z823 1)⟩,⟨Z1879,(R Z5303 u117 117),Z1879,Z1879⟩,⟨Z2686,Z5733,Z2686,Z2686⟩,⟨Z3786,Z6745,Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z4188 u63 63) u84 84) u127 127),Z6857,(R u65 Z31 65)⟩,⟨Z1228,(R Z5038 u117 117),Z7728,Z1228⟩,⟨Z2204,(R Z5511 u93 93),Z2204,Z2204⟩,⟨(R u57 Z2948 57),(R (R Z5846 u63 63) u127 127),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u71 Z331 71),Z4474,Z7100,(R u71 Z331 71)⟩,⟨(R (R (R Z1605 u87 87) u93 93) u127 127),(R Z5148 u84 84),(R (R (R Z1605 u87 87) u93 93) u127 127),(R (R (R Z1605 u87 87) u93 93) u127 127)⟩,⟨(R u62 Z2356 62),(R Z5594 u117 117),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨(R Z3315 u127 127),(R Z6180 u82 82),(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨Z606,Z4674,Z7364,Z606⟩,⟨(R (R Z1791 u3 3) u39 39),Z5237,(R (R Z1791 u3 3) u39 39),(R (R Z1791 u3 3) u39 39)⟩,⟨(R (R Z2608 u82 82) u122 122),Z5670,(R (R Z2608 u82 82) u122 122),(R (R Z2608 u82 82) u122 122)⟩,⟨Z3620,(R Z6496 u28 28),Z3620,Z3620⟩⟩,⟨⟨Z926,(R Z4967 u93 93),(R Z7535 u82 82),Z926⟩,⟨(R u40 Z1937 40),(R Z5428 u93 93),(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R Z2718 u84 84),(R (R Z5752 u63 63) u127 127),(R Z2718 u84 84),(R Z2718 u84 84)⟩,⟨Z3854,Z6767,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4320,Z6883,(R u65 Z65 65)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R Z5068 u84 84),(R Z7752 u28 28),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨Z2236,(R (R Z5528 u93 93) u117 117),Z2236,Z2236⟩,⟨(R u57 Z3020 57),(R (R (R Z5865 u63 63) u117 117) u127 127),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4524 u109 109),(R Z7189 u80 80),(R u65 Z428 65)⟩,⟨(R u1 Z1666 1),(R (R Z5170 u84 84) u109 109),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2402,Z5610,Z2402,Z2402⟩,⟨Z3372,Z6260,Z3372,Z3372⟩⟩,⟨⟨Z660,(R (R (R Z4718 u63 63) u117 117) u127 127),(R Z7412 u80 80),Z660⟩,⟨Z1820,(R (R Z5257 u63 63) u127 127),Z1820,Z1820⟩,⟨Z2645,Z5696,Z2645,Z2645⟩,⟨Z3691,(R Z6568 u28 28),Z3691,Z3691⟩⟩,⟨⟨Z986,Z4984,Z7584,Z986⟩,⟨(R u71 Z2019 71),(R Z5450 u117 117),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u62 Z2787 62),Z5772,(R u62 Z2787 62),(R u62 Z2787 62)⟩,⟨Z3879,(R (R Z6796 u28 28) u82 82),Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z4380 u93 93),(R (R Z6949 u28 28) u82 82),(R Z190 u84 84)⟩,⟨Z1390,(R (R Z5103 u84 84) u93 93),Z7792,Z1390⟩,⟨Z2259,(R Z5545 u93 93),Z2259,Z2259⟩,⟨(R (R Z3097 u28 28) u64 64),Z5984,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R u76 Z481 76),(R Z4576 u117 117),(R Z7256 u28 28),(R u76 Z481 76)⟩,⟨Z1726,(R (R (R Z5186 u63 63) u84 84) u127 127),Z1726,Z1726⟩,⟨(R u40 Z2472 40),(R (R Z5628 u109 109) u117 117),(R u40 Z2472 40),(R u40 Z2472 40)⟩,⟨Z3445,(R Z6360 u82 82),Z3445,Z3445⟩⟩,⟨⟨(R Z703 u94 94),(R (R Z4917 u84 84) u117 117),(R Z7461 u80 80),(R Z703 u94 94)⟩,⟨Z1846,Z5278,Z1846,Z1846⟩,⟨Z2670,(R Z5713 u117 117),Z2670,Z2670⟩,⟨Z3738,Z6708,Z3738,Z3738⟩⟩,⟨⟨Z1088,(R (R Z5001 u63 63) u127 127),Z7612,Z1088⟩,⟨(R u57 Z2089 57),Z5468,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R (R Z2873 u87 87) u117 117) u127 127),(R Z5794 u109 109),(R (R (R Z2873 u87 87) u117 117) u127 127),(R (R (R Z2873 u87 87) u117 117) u127 127)⟩,⟨Z4102,Z6817,Z4102,Z4102⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4160 u84 84) u109 109),(R Z6844 u28 28),(R u65 Z19 65)⟩,⟨(R u23 (R u7 Z1149 7) 23),Z5022,Z7667,(R u23 (R u7 Z1149 7) 23)⟩,⟨Z2173,(R (R Z5493 u63 63) u127 127),Z2173,Z2173⟩,⟨(R Z2927 u104 104),(R (R (R Z5831 u63 63) u109 109) u127 127),(R Z2927 u104 104),(R Z2927 u104 104)⟩⟩,⟨⟨Z295,Z4442,Z7050,Z295⟩,⟨(R u62 Z1515 62),(R Z5133 u84 84),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R u76 Z2287 76),(R (R (R Z5576 u63 63) u93 93) u127 127),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨(R u126 Z3197 126),(R Z6064 u28 28),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u76 Z582 76),(R Z4644 u109 109),Z7330,(R u76 Z582 76)⟩,⟨Z1759,(R Z5224 u93 93),Z1759,Z1759⟩,⟨Z2563,(R Z5655 u109 109),Z2563,Z2563⟩,⟨Z3575,Z6444,Z3575,Z3575⟩⟩,⟨⟨(R u65 Z851 65),Z4953,(R Z7515 u82 82),(R u65 Z851 65)⟩,⟨(R Z1919 u109 109),(R (R (R Z5309 u63 63) u117 117) u127 127),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨Z2695,(R (R Z5737 u63 63) u127 127),Z2695,Z2695⟩,⟨Z3803,Z6751,Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4212,Z6862,(R u1 Z36 1)⟩,⟨(R Z1232 u87 87),Z5044,(R Z7735 u28 28),(R Z1232 u87 87)⟩,⟨Z2212,(R Z5515 u93 93),Z2212,Z2212⟩,⟨(R u121 Z2957 121),(R (R Z5851 u63 63) u127 127),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z366 71),Z4488,(R Z7130 u28 28),(R u71 Z366 71)⟩,⟨(R (R Z1628 u28 28) u64 64),(R (R Z5153 u84 84) u117 117),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R u62 Z2364 62),Z5598,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3323,(R Z6196 u28 28),Z3323,Z3323⟩⟩,⟨⟨(R (R Z621 u5 5) u15 15),Z4686,Z7369,(R (R Z621 u5 5) u15 15)⟩,⟨Z1796,Z5241,Z1796,Z1796⟩,⟨Z2613,(R Z5676 u117 117),Z2613,Z2613⟩,⟨Z3644,Z6512,Z3644,Z3644⟩⟩,⟨⟨(R (R Z964 u84 84) u87 87),(R (R Z4971 u93 93) u109 109),(R Z7549 u82 82),(R (R Z964 u84 84) u87 87)⟩,⟨Z1955,Z5433,Z1955,Z1955⟩,⟨Z2735,(R Z5757 u117 117),Z2735,Z2735⟩,⟨Z3861,(R (R Z6779 u80 80) u82 82),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z4334,Z6919,(R Z87 u82 82)⟩,⟨Z1355,(R (R (R Z5072 u63 63) u84 84) u127 127),(R Z7764 u28 28),Z1355⟩,⟨Z2240,(R Z5532 u93 93),Z2240,Z2240⟩,⟨(R u57 Z3033 57),(R Z5869 u117 117),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z440,Z4536,(R (R Z7205 u28 28) u82 82),Z440⟩,⟨(R u65 Z1692 65),(R (R Z5174 u84 84) u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2434,Z5614,Z2434,Z2434⟩,⟨Z3380,Z6288,Z3380,Z3380⟩⟩,⟨⟨Z667,(R (R Z4728 u63 63) u127 127),(R Z7421 u80 80),Z667⟩,⟨(R u40 Z1825 40),Z5262,(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨Z2656,(R (R Z5701 u63 63) u127 127),Z2656,Z2656⟩,⟨Z3707,Z6588,Z3707,Z3707⟩⟩,⟨⟨Z1032,Z4988,(R Z7589 u28 28),Z1032⟩,⟨(R Z2024 u104 104),Z5454,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u126 Z2809 126),Z5777,(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨(R Z4066 u93 93),(R Z6804 u82 82),(R Z4066 u93 93),(R Z4066 u93 93)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4396 u93 93),(R Z6972 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u90 (R u76 Z1423 76) 90),(R (R (R Z5111 u84 84) u93 93) u117 117),Z7800,(R u90 (R u76 Z1423 76) 90)⟩,⟨Z2270,(R (R (R Z5550 u63 63) u93 93) u127 127),Z2270,Z2270⟩,⟨(R Z3118 u122 122),Z6000,(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨(R u90 Z486 90),(R (R Z4586 u63 63) u127 127),Z7263,(R u90 Z486 90)⟩,⟨Z1736,(R Z5190 u84 84),Z1736,Z1736⟩,⟨(R (R Z2502 u80 80) u104 104),Z5635,(R (R Z2502 u80 80) u104 104),(R (R Z2502 u80 80) u104 104)⟩,⟨Z3456,(R Z6380 u82 82),Z3456,Z3456⟩⟩,⟨⟨(R u71 Z746 71),Z4922,(R Z7472 u80 80),(R u71 Z746 71)⟩,⟨Z1853,(R (R Z5284 u63 63) u127 127),Z1853,Z1853⟩,⟨Z2674,(R Z5717 u109 109),Z2674,Z2674⟩,⟨Z3757,(R Z6721 u28 28),Z3757,Z3757⟩⟩,⟨⟨Z1105,Z5005,Z7617,Z1105⟩,⟨(R u121 Z2112 121),(R (R Z5472 u63 63) u127 127),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R (R (R Z2877 u87 87) u117 117) u127 127),(R Z5798 u117 117),(R (R (R Z2877 u87 87) u117 117) u127 127),(R (R (R Z2877 u87 87) u117 117) u127 127)⟩,⟨Z4116,Z6823,Z4116,Z4116⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4170 u84 84),Z6848,(R u65 Z23 65)⟩,⟨Z1193,(R (R Z5028 u63 63) u127 127),(R Z7690 u28 28),Z1193⟩,⟨(R Z2185 u122 122),Z5500,(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R u57 Z2933 57),(R (R (R Z5837 u63 63) u109 109) u127 127),(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4456 u117 117),Z7062,(R u71 Z318 71)⟩,⟨Z1554,(R Z5138 u84 84),Z1554,Z1554⟩,⟨Z2310,(R (R (R Z5585 u63 63) u93 93) u127 127),Z2310,Z2310⟩,⟨(R u126 Z3207 126),Z6108,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u76 Z592 76),Z4654,Z7339,(R u76 Z592 76)⟩,⟨Z1763,(R Z5229 u93 93),Z1763,Z1763⟩,⟨Z2581,Z5660,Z2581,Z2581⟩,⟨Z3593,Z6460,Z3593,Z3593⟩⟩,⟨⟨(R Z859 u82 82),Z4957,(R (R Z7522 u28 28) u82 82),(R Z859 u82 82)⟩,⟨(R (R Z1923 u109 109) u117 117),(R Z5418 u93 93),(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨Z2703,(R (R Z5742 u63 63) u127 127),Z2703,Z2703⟩,⟨Z3826,Z6755,Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4234,Z6867,(R u1 Z40 1)⟩,⟨(R u57 Z1250 57),(R (R (R Z5053 u63 63) u117 117) u127 127),(R Z7740 u28 28),(R u57 Z1250 57)⟩,⟨Z2220,(R Z5519 u93 93),Z2220,Z2220⟩,⟨(R u121 Z2961 121),(R (R Z5856 u63 63) u127 127),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4500 u117 117),Z7145,(R u1 Z392 1)⟩,⟨Z1641,(R Z5158 u84 84),Z1641,Z1641⟩,⟨(R u126 Z2386 126),Z5602,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3337,Z6228,Z3337,Z3337⟩⟩,⟨⟨(R (R Z649 u93 93) u109 109),Z4698,Z7381,(R (R Z649 u93 93) u109 109)⟩,⟨Z1808,Z5245,Z1808,Z1808⟩,⟨Z2623,(R Z5684 u109 109),Z2623,Z2623⟩,⟨Z3656,Z6528,Z3656,Z3656⟩⟩,⟨⟨Z971,(R Z4976 u93 93),(R Z7568 u28 28),Z971⟩,⟨(R Z1971 u104 104),Z5441,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2744,(R Z5761 u109 109),Z2744,Z2744⟩,⟨Z3866,(R Z6786 u80 80),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4348,Z6925,(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1364 u28 28),(R Z5095 u84 84),(R Z7768 u28 28),(R Z1364 u28 28)⟩,⟨Z2244,(R Z5536 u93 93),Z2244,Z2244⟩,⟨(R u121 Z3048 121),Z5886,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u90 (R u76 Z469 76) 90),Z4546,Z7220,(R u90 (R u76 Z469 76) 90)⟩,⟨(R u65 Z1700 65),(R Z5178 u84 84),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2451 u109 109) u127 127),Z5618,(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,⟨Z3422,(R Z6304 u80 80),Z3422,Z3422⟩⟩,⟨⟨Z678,(R Z4906 u84 84),(R Z7441 u80 80),Z678⟩,⟨(R u40 Z1830 40),Z5266,(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨Z2662,Z5705,Z2662,Z2662⟩,⟨Z3713,Z6620,Z3713,Z3713⟩⟩,⟨⟨(R (R Z1074 u93 93) u117 117),Z4992,(R Z7594 u28 28),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u40 Z2047 40),Z5458,(R u40 Z2047 40),(R u40 Z2047 40)⟩,⟨(R u126 Z2816 126),(R (R Z5782 u63 63) u127 127),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z4082,(R Z6808 u28 28),Z4082,Z4082⟩⟩⟩,⟨⟨⟨(R (R Z269 u5 5) u8 8),(R (R Z4408 u93 93) u117 117),(R Z6992 u28 28),(R (R Z269 u5 5) u8 8)⟩,⟨(R u76 Z1430 76),(R Z5117 u84 84),Z7813,(R u76 Z1430 76)⟩,⟨(R u76 Z2275 76),(R (R Z5555 u93 93) u117 117),(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R Z3123 u122 122),Z6008,(R Z3123 u122 122),(R Z3123 u122 122)⟩⟩,⟨⟨(R (R (R Z518 u3 3) u12 12) u15 15),Z4598,Z7276,(R (R (R Z518 u3 3) u12 12) u15 15)⟩,⟨Z1743,Z5209,Z1743,Z1743⟩,⟨(R (R Z2506 u80 80) u104 104),Z5640,(R (R Z2506 u80 80) u104 104),(R (R Z2506 u80 80) u104 104)⟩,⟨Z3471,Z6404,Z3471,Z3471⟩⟩,⟨⟨(R Z754 u80 80),Z4926,(R (R Z7491 u28 28) u82 82),(R Z754 u80 80)⟩,⟨Z1860,(R Z5294 u117 117),Z1860,Z1860⟩,⟨Z2678,Z5723,Z2678,Z2678⟩,⟨Z3763,Z6725,Z3763,Z3763⟩⟩,⟨⟨(R Z1126 u94 94),Z5010,Z7632,(R Z1126 u94 94)⟩,⟨(R u121 Z2125 121),Z5476,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u40 Z2888 40),Z5804,(R u40 Z2888 40),(R u40 Z2888 40)⟩,⟨(R Z4124 u84 84),(R Z6829 u28 28),(R Z4124 u84 84),(R Z4124 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4180 u84 84),Z6853,(R u65 Z27 65)⟩,⟨(R Z1208 u8 8),(R Z5033 u109 109),Z7701,(R Z1208 u8 8)⟩,⟨Z2189,(R (R Z5507 u63 63) u127 127),Z2189,Z2189⟩,⟨(R u57 Z2941 57),(R (R Z5842 u63 63) u127 127),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4466 u63 63) u127 127),(R (R Z7072 u28 28) u80 80),(R u71 Z324 71)⟩,⟨(R (R Z1600 u87 87) u93 93),(R (R Z5144 u84 84) u117 117),(R (R Z1600 u87 87) u93 93),(R (R Z1600 u87 87) u93 93)⟩,⟨Z2320,Z5589,Z2320,Z2320⟩,⟨(R u126 Z3303 126),Z6128,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u76 Z596 76),Z4666,(R Z7355 u28 28),(R u76 Z596 76)⟩,⟨Z1773,(R Z5233 u93 93),Z1773,Z1773⟩,⟨Z2586,(R Z5664 u109 109),Z2586,Z2586⟩,⟨Z3614,Z6480,Z3614,Z3614⟩⟩,⟨⟨Z917,Z4963,(R (R Z7528 u28 28) u82 82),Z917⟩,⟨Z1931,(R (R Z5423 u93 93) u109 109),Z1931,Z1931⟩,⟨(R Z2714 u84 84),(R Z5748 u117 117),(R Z2714 u84 84),(R Z2714 u84 84)⟩,⟨Z3833,Z6761,Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4246,Z6878,(R u1 Z44 1)⟩,⟨(R u121 Z1276 121),(R (R Z5059 u84 84) u93 93),(R Z7746 u28 28),(R u121 Z1276 121)⟩,⟨Z2224,(R (R Z5524 u93 93) u109 109),Z2224,Z2224⟩,⟨(R u62 (R u57 Z2966 57) 62),Z5860,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u65 Z415 65),Z4508,Z7157,(R u65 Z415 65)⟩,⟨(R (R Z1655 u80 80) u94 94),(R Z5163 u84 84),(R (R Z1655 u80 80) u94 94),(R (R Z1655 u80 80) u94 94)⟩,⟨(R u126 Z2393 126),Z5606,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3353,Z6245,Z3353,Z3353⟩⟩,⟨⟨Z653,(R (R Z4708 u63 63) u127 127),(R (R Z7398 u80 80) u82 82),Z653⟩,⟨Z1816,Z5253,Z1816,Z1816⟩,⟨Z2640,(R (R Z5692 u63 63) u127 127),Z2640,Z2640⟩,⟨Z3672,(R Z6544 u28 28),Z3672,Z3672⟩⟩,⟨⟨Z977,Z4980,Z7577,Z977⟩,⟨Z1975,Z5445,Z1975,Z1975⟩,⟨(R u62 Z2780 62),Z5768,(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3875,(R Z6791 u80 80),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u8 8),Z4364,(R Z6933 u80 80),(R (R Z164 u3 3) u8 8)⟩,⟨Z1378,(R Z5099 u84 84),Z7781,Z1378⟩,⟨Z2250,(R (R (R Z5541 u63 63) u93 93) u127 127),Z2250,Z2250⟩,⟨Z3071,Z5968,Z3071,Z3071⟩⟩,⟨⟨(R u90 Z476 90),Z4562,(R Z7248 u28 28),(R u90 Z476 90)⟩,⟨Z1712,(R (R (R Z5182 u63 63) u84 84) u127 127),Z1712,Z1712⟩,⟨(R u40 Z2459 40),(R (R Z5624 u63 63) u127 127),(R u40 Z2459 40),(R u40 Z2459 40)⟩,⟨Z3428,(R Z6328 u80 80),Z3428,Z3428⟩⟩,⟨⟨Z696,(R Z4911 u84 84),(R (R Z7449 u28 28) u80 80),Z696⟩,⟨(R u40 Z1835 40),Z5271,(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨Z2666,(R Z5709 u109 109),Z2666,Z2666⟩,⟨Z3729,Z6664,Z3729,Z3729⟩⟩,⟨⟨Z1079,Z4996,Z7601,Z1079⟩,⟨(R u40 (R (R Z2055 u8 8) u39 39) 40),Z5464,(R u40 (R (R Z2055 u8 8) u39 39) 40),(R u40 (R (R Z2055 u8 8) u39 39) 40)⟩,⟨Z2826,(R (R Z5787 u63 63) u127 127),Z2826,Z2826⟩,⟨(R Z4092 u109 109),Z6812,(R Z4092 u109 109),(R Z4092 u109 109)⟩⟩⟩,⟨⟨⟨Z287,(R (R (R Z4418 u63 63) u93 93) u127 127),(R Z6997 u28 28),Z287⟩,⟨(R u76 Z1439 76),(R Z5122 u84 84),Z7828,(R u76 Z1439 76)⟩,⟨Z2279,(R (R (R Z5562 u93 93) u109 109) u117 117),Z2279,Z2279⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6028,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u76 Z529 76),Z4614,(R Z7300 u80 80),(R u76 Z529 76)⟩,⟨Z1750,Z5213,Z1750,Z1750⟩,⟨(R u57 Z2522 57),(R (R Z5646 u63 63) u127 127),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3503,(R Z6412 u28 28),Z3503,Z3503⟩⟩,⟨⟨(R (R Z782 u8 8) u15 15),Z4930,(R Z7497 u82 82),(R (R Z782 u8 8) u15 15)⟩,⟨Z1868,(R Z5299 u117 117),Z1868,Z1868⟩,⟨Z2682,(R Z5729 u109 109),Z2682,Z2682⟩,⟨Z3780,(R Z6738 u28 28),Z3780,Z3780⟩⟩,⟨⟨(R u23 (R u7 Z1135 7) 23),Z5014,Z7641,(R u23 (R u7 Z1135 7) 23)⟩,⟨Z2147,(R Z5481 u109 109),Z2147,Z2147⟩,⟨Z2905,(R Z5811 u117 117),Z2905,Z2905⟩,⟨(R Z4138 u84 84),Z6835,(R Z4138 u84 84),(R Z4138 u84 84)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34183 ok34183)
