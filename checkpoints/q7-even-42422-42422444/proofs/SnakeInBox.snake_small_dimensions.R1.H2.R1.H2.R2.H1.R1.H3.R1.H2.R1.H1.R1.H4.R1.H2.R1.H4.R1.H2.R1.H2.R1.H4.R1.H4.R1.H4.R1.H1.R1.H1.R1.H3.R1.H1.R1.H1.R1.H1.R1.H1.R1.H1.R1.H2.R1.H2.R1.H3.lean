import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s35139 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3539321) (lf 8191327223218675843084) (lf 90117)) (node (lf 87046201075363972919820304) (lf 810733699129049116) (lf 909828291610361904) (lf 87046201075363972919820304)) (node (lf 8412634141899923931268) (lf 1116994970222805046) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 131407411962027) (lf 8412724223781565628506) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 352267) (lf 1080958476085461003) (lf 909808495569223700) (lf 352267)) (node (lf 32438747504683) (lf 131951865233436) (lf 909834882237677636) (lf 32438747504683)) (node (lf 8634058124478159274122) (lf 954865381221597242) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 2023543) (lf 5903633718300100444168) (lf 2023543) (lf 2023543))) (node (node (lf 11879456905) (lf 102263910039610) (lf 7231916395095520575514) (lf 11879456905)) (node (lf 16174686383) (lf 109962706092076) (lf 16174686383) (lf 16174686383)) (node (lf 972894631594852500) (lf 15301640256) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 3408153) (lf 792708306576998408) (lf 3408153) (lf 3408153))) (node (node (lf 85232590957989897410068490) (lf 14227767307) (lf 999887085186564128) (lf 85232590957989897410068490)) (node (lf 35738356244527) (lf 1053941275965259828) (lf 35738356244527) (lf 35738356244527)) (node (lf 1585320401457315920) (lf 9371900864724097204300) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3293511) (lf 7010456379322219577356) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1335431) (lf 3539327) (lf 7305604288900155785236) (lf 1335431)) (node (lf 15235063971) (lf 954848888547098652) (lf 909823887121399856) (lf 15235063971)) (node (lf 57729259987013) (lf 981894675969933366) (lf 57729259987013) (lf 57729259987013)) (node (lf 132507192090799) (lf 8855491123045232099428) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 112710479126669) (lf 954862086109429812) (lf 720658409120333846) (lf 112710479126669)) (node (lf 8633913990596238000266) (lf 9371972895929856196636) (lf 111057654382666) (lf 8633913990596238000266)) (node (lf 1695823) (lf 9371846811632964010042) (lf 1695823) (lf 1695823)) (node (lf 16711876792) (lf 828747002958528520) (lf 16711876792) (lf 16711876792))) (node (node (lf 7748434236364146507923) (lf 1116994971498381370) (lf 8781650062872800903194) (lf 7748434236364146507923)) (node (lf 1482805) (lf 8855392013067104190508) (lf 1482805) (lf 1482805)) (node (lf 136903762026697) (lf 1117018059967332416) (lf 136903762026697) (lf 136903762026697)) (node (lf 3227943) (lf 7969849198544423469064) (lf 3227943) (lf 3227943))) (node (node (lf 18143888236557) (lf 16107044875) (lf 792723701350400036) (lf 18143888236557)) (node (lf 35738356162593) (lf 8043699249423435006004) (lf 35738356162593) (lf 35738356162593)) (node (lf 15772459235) (lf 9150639015030982262860) (lf 15772459235) (lf 15772459235)) (node (lf 3359067) (lf 720652911562194956) (lf 3359067) (lf 3359067)))) (node (node (node (lf 4630618117) (lf 10469212171) (lf 720657311219318804) (lf 4630618117)) (node (lf 125905692565667) (lf 981870486714056732) (lf 972886383511928902) (lf 125905692565667)) (node (lf 57729796874249) (lf 1008922871206674486) (lf 57729796874249) (lf 57729796874249)) (node (lf 62129856913457) (lf 909831586185822270) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 647215) (lf 1116991672963498036) (lf 972878684648833046) (lf 647215)) (node (lf 11611185293) (lf 9150395803058917769260) (lf 11611185293) (lf 11611185293)) (node (lf 16040845519) (lf 8855464078357723643962) (lf 16040845519) (lf 16040845519)) (node (lf 3187075) (lf 8191075019440519381000) (lf 3187075) (lf 3187075))) (node (node (lf 954848892909928580) (lf 125353654517824) (lf 7010528447911373914144) (lf 954848892909928580)) (node (lf 11437260579116744491030) (lf 9150611975841031946284) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 122610245001371) (lf 8855392028460266979400) (lf 122610245001371) (lf 122610245001371)) (node (lf 3244337) (lf 8191264170624869285896) (lf 3244337) (lf 3244337))) (node (node (lf 10537312397) (lf 1117012563684425818) (lf 7231916401692590342182) (lf 10537312397)) (node (lf 15235342531) (lf 123157382692916) (lf 15235342531) (lf 15235342531)) (node (lf 15369781444) (lf 8855446078252865290324) (lf 15369781444) (lf 15369781444)) (node (lf 3424613) (lf 7010528436916257636364) (lf 3424613) (lf 3424613)))) (node (node (node (lf 188423) (lf 837764098019508268) (lf 855785094202769428) (lf 188423)) (node (lf 12416508069) (lf 8265060165114212745244) (lf 882809987549134910) (lf 12416508069)) (node (lf 58829979639883) (lf 1117012562409111606) (lf 58829979639883) (lf 58829979639883)) (node (lf 974899) (lf 630578721601978376) (lf 974899) (lf 974899))) (node (node (lf 7600842271574581133446) (lf 1105974) (lf 7305631313796454940698) (lf 7600842271574581133446)) (node (lf 16040468655) (lf 7379535393577343860780) (lf 16040468655) (lf 16040468655)) (node (lf 981901281160872082) (lf 954875276826345536) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 3293449) (lf 8191102041038283653128) (lf 3293449) (lf 3293449))) (node (node (lf 2214780937) (lf 1026930672914726923) (lf 7969849211738563002400) (lf 2214780937)) (node (lf 12550824091) (lf 1116991671687888948) (lf 12550824091) (lf 12550824091)) (node (lf 140202833862875) (lf 8634085142770878251080) (lf 140202833862875) (lf 140202833862875)) (node (lf 3473723) (lf 828743704692031500) (lf 3473723) (lf 3473723))) (node (node (lf 14966595743) (lf 1144046255204073483) (lf 792726998274670634) (lf 14966595743)) (node (lf 125907571876035) (lf 8855464075059188760628) (lf 125907571876035) (lf 125907571876035)) (node (lf 135255903748262) (lf 139652607492186) (lf 135255903748262) (lf 135255903748262)) (node (lf 3285391) (lf 972878683977744396) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 155659) (lf 3391869) (lf 828744804740546580) (lf 155659)) (node (lf 1008894837821505680) (lf 98966515908636) (lf 7305766433879904206896) (lf 1008894837821505680)) (node (lf 1630279) (lf 116553870213174) (lf 1630279) (lf 1630279)) (node (lf 130857656139946) (lf 9150612001129799385178) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 1400971) (lf 98959670804487) (lf 1071938082557263892) (lf 1400971)) (node (lf 58827831894059) (lf 8412697168098940895260) (lf 107759119499332) (lf 58827831894059)) (node (lf 42336231399437) (lf 1080966172667019322) (lf 42336231399437) (lf 42336231399437)) (node (lf 17114800375) (lf 7010438362724686807048) (lf 17114800375) (lf 17114800375))) (node (node (lf 1543675923) (lf 954865384912748602) (lf 792718203792261146) (lf 1543675923)) (node (lf 1080961229026328720) (lf 8855337969871575646252) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 53332287332425) (lf 17046683712) (lf 53332287332425) (lf 53332287332425)) (node (lf 3277083) (lf 855785093397463048) (lf 3277083) (lf 3277083))) (node (node (lf 120409073885339) (lf 1053958868151468043) (lf 7010528450110397169700) (lf 120409073885339)) (node (lf 69823350956079) (lf 7527172400960118521908) (lf 69823350956079) (lf 69823350956079)) (node (lf 1585320401054597152) (lf 131955086458956) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3457357) (lf 693631313797922828) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1597579) (lf 774704907143184412) (lf 693635713455046676) (lf 1597579)) (node (lf 12013887651) (lf 1026906483658768412) (lf 8781623053369664536624) (lf 12013887651)) (node (lf 44535120453641) (lf 1080973869248479286) (lf 44535120453641) (lf 44535120453641)) (node (lf 140203907735759) (lf 9372026978707803340900) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 6346382602072256233604) (lf 12080734260) (lf 8781370837496880168982) (lf 6346382602072256233604)) (node (lf 26941055131661) (lf 9372026939125384740892) (lf 1071975465952804952) (lf 26941055131661)) (node (lf 7449747535) (lf 116560715481146) (lf 7449747535) (lf 7449747535)) (node (lf 1720444884563640414) (lf 7453178234893030866952) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 3557007381) (lf 109960491499584) (lf 7231862355198526914592) (lf 3557007381)) (node (lf 1387172460461588500) (lf 123156845821996) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 136354476007636) (lf 1117024657037197376) (lf 136354476007636) (lf 136354476007636)) (node (lf 3162411) (lf 7453367386077380771848) (lf 3162411) (lf 3162411))) (node (node (lf 1279039888305635348) (lf 16643981323) (lf 8191210142822503530532) (lf 1279039888305635348)) (node (lf 175926222913568) (lf 8855355988668131672116) (lf 175926222913568) (lf 175926222913568)) (node (lf 1859779) (lf 119860995244116) (lf 1859779) (lf 1859779)) (node (lf 3162463) (lf 6125057699778824273932) (lf 3162463) (lf 3162463)))) (node (node (node (lf 10000343173) (lf 1026906486276390940) (lf 7305649324896429572116) (lf 10000343173)) (node (lf 15369412773) (lf 1080949679992602652) (lf 111063023288394) (lf 15369412773)) (node (lf 119310502125705) (lf 1117009263874179126) (lf 119310502125705) (lf 119310502125705)) (node (lf 1657386792662138928) (lf 5534653800828964536328) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 1302673) (lf 102263909990454) (lf 7305793441184017317910) (lf 1302673)) (node (lf 3288719399) (lf 900814488306368556) (lf 3288719399) (lf 3288719399)) (node (lf 62128917192777) (lf 9150666026733141884986) (lf 62128917192777) (lf 62128917192777)) (node (lf 3260675) (lf 7010501413119470108680) (lf 3260675) (lf 3260675))) (node (node (lf 954862087519248516) (lf 131950724382784) (lf 765699904562872352) (lf 954862087519248516)) (node (lf 11437512784544503480342) (lf 9150666019036560490540) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 122060489179290) (lf 123158724870216) (lf 122060489179290) (lf 122060489179290)) (node (lf 3391797) (lf 74773770665992) (lf 3391797) (lf 3391797))) (node (node (lf 2214846487) (lf 1080987063388209163) (lf 972878685722574886) (lf 2214846487)) (node (lf 1613893) (lf 136351522422836) (lf 1613893) (lf 1613893)) (node (lf 15369535652) (lf 8855464092651374805076) (lf 15369535652) (lf 15369535652)) (node (lf 3178857) (lf 8191120057635816423436) (lf 3178857) (lf 3178857)))) (node (node (node (lf 1237127) (lf 900814492802809900) (lf 7305766418486741418004) (lf 1237127)) (node (lf 12416508041) (lf 9371864809538799108124) (lf 891817186803892286) (lf 12416508041)) (node (lf 120410416455883) (lf 1080987063388209206) (lf 120410416455883) (lf 120410416455883)) (node (lf 13651122103079349665842) (lf 5903624711100845686792) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 3288473613) (lf 123151745204235) (lf 8191075029336124031002) (lf 3288473613)) (node (lf 12819226791) (lf 9150422824656682041388) (lf 12819226791) (lf 12819226791)) (node (lf 48933972254741) (lf 1117004865827602496) (lf 48933972254741) (lf 48933972254741)) (node (lf 3244301) (lf 7010528434717234380808) (lf 3244301) (lf 3244301))) (node (node (lf 5972959253) (lf 1117002667811340360) (lf 882793493264105504) (lf 5972959253)) (node (lf 105015911211163) (lf 102266661453876) (lf 105015911211163) (lf 105015911211163)) (node (lf 140202699612319) (lf 8634103157169387765832) (lf 140202699612319) (lf 140202699612319)) (node (lf 3350935) (lf 7453151215494289850380) (lf 3350935) (lf 3350935))) (node (node (lf 12819095703) (lf 774704902110019612) (lf 7231979454286396899370) (lf 12819095703)) (node (lf 117111747322053) (lf 9371999930721760002100) (lf 117111747322053) (lf 117111747322053)) (node (lf 66527500738633) (lf 136354475212896) (lf 66527500738633) (lf 66527500738633)) (node (lf 3457393) (lf 7453340366678639755276) (lf 3457393) (lf 3457393))))) (node (node (node (node (lf 548899) (lf 3506557) (lf 675621313334919188) (lf 548899)) (node (lf 123156108116112) (lf 8633886960198017777692) (lf 855780693203468336) (lf 123156108116112)) (node (lf 1468216364241534982) (lf 125351036977206) (lf 1468216364241534982) (lf 1468216364241534982)) (node (lf 1957999) (lf 8634103170363527299168) (lf 1957999) (lf 1957999))) (node (node (lf 42333143932933) (lf 837768490630152203) (lf 5903651740395191353366) (lf 42333143932933)) (node (lf 129204361732267) (lf 8412724189696705167388) (lf 909835981749305414) (lf 129204361732267)) (node (lf 1495237412451287052) (lf 7822320309438543102010) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 66528440295513) (lf 7969669054559328321544) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 10403094675) (lf 981886982677020730) (lf 8191210137324945391642) (lf 10403094675)) (node (lf 3557187619) (lf 112161729380396) (lf 3557187619) (lf 3557187619)) (node (lf 5973385289) (lf 1117012562409111616) (lf 5973385289) (lf 5973385289)) (node (lf 3440925) (lf 972878683709308936) (lf 3440925) (lf 3440925))) (node (node (lf 120409073868947) (lf 14630871130) (lf 765702101975515172) (lf 120409073868947)) (node (lf 140200551866543) (lf 8265042163909842763828) (lf 140200551866543) (lf 140200551866543)) (node (lf 15101313184) (lf 8412724216084984234060) (lf 15101313184) (lf 15101313184)) (node (lf 3293521) (lf 6051252709085342334988) (lf 3293521) (lf 3293521)))) (node (node (node (lf 7158066364012550996100) (lf 837755301926486044) (lf 828750302298767380) (lf 7158066364012550996100)) (node (lf 29140078338083) (lf 1144000075715231772) (lf 104465953325118) (lf 29140078338083)) (node (lf 48933703852101) (lf 13690830902) (lf 48933703852101) (lf 48933703852101)) (node (lf 16040943791) (lf 9372063014101892137072) (lf 16040943791) (lf 16040943791))) (node (node (lf 7527046286980775231620) (lf 1008905279020367883) (lf 8191102048734865047574) (lf 7527046286980775231620)) (node (lf 1351106279510458380) (lf 7379508371979579588652) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 6375989319) (lf 9150539925943575281722) (lf 6375989319) (lf 6375989319)) (node (lf 140204310388959) (lf 6125039683181291503624) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 29139004465157) (lf 116557561364544) (lf 6272640670563140157472) (lf 29139004465157)) (node (lf 12148170917) (lf 136350985551916) (lf 12148170917) (lf 12148170917)) (node (lf 1794139) (lf 112163608428616) (lf 1794139) (lf 1794139)) (node (lf 3326251) (lf 882780300735184904) (lf 3326251) (lf 3326251))) (node (node (lf 88521223397525) (lf 17046790270) (lf 882795693897973796) (lf 88521223397525)) (node (lf 5033746499) (lf 8043735278220454035508) (lf 5033746499) (lf 5033746499)) (node (lf 1876069) (lf 131955623329876) (lf 1876069) (lf 1876069)) (node (lf 3342687) (lf 7453223273088327909388) (lf 3342687) (lf 3342687)))) (node (node (node (lf 11074117765) (lf 1116978478823964700) (lf 747678907372978196) (lf 11074117765)) (node (lf 10846928735012479320070) (lf 109961632350236) (lf 118759604682840) (lf 10846928735012479320070)) (node (lf 118760746303624) (lf 15301640246) (lf 118760746303624) (lf 118760746303624)) (node (lf 16175186096) (lf 6272523563778688778248) (lf 16175186096) (lf 16175186096))) (node (node (lf 1433739) (lf 109955995058183) (lf 8191246163922941165590) (lf 1433739)) (node (lf 4228243499) (lf 981879282806997036) (lf 4228243499) (lf 4228243499)) (node (lf 101553901350691461164236816) (lf 954873077803057216) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 3416479) (lf 738665112659066888) (lf 3416479) (lf 3416479))) (node (node (lf 10256632915856606773254) (lf 918844284475113544) (lf 792721502327144480) (lf 10256632915856606773254)) (node (lf 34638576050203) (lf 98960341909556) (lf 34638576050203) (lf 34638576050203)) (node (lf 69825498701915) (lf 136352864600136) (lf 69825498701915) (lf 69825498701915)) (node (lf 3522869) (lf 1071931485487693832) (lf 3522869) (lf 3522869))) (node (node (lf 4228112411) (lf 1053967666459263076) (lf 855775195645329446) (lf 4228112411)) (node (lf 55531042054213) (lf 9150566944242804670516) (lf 55531042054213) (lf 55531042054213)) (node (lf 16577847495) (lf 9371999948313946046548) (lf 16577847495) (lf 16577847495)) (node (lf 3342697) (lf 7305703363693911605260) (lf 3342697) (lf 3342697)))) (node (node (node (lf 9740205138888510980100) (lf 11543863340) (lf 855765300040679444) (lf 9740205138888510980100)) (node (lf 12416589961) (lf 8634031075386093895708) (lf 104460584615998) (lf 12416589961)) (node (lf 129207314784459) (lf 1117018059967332406) (lf 129207314784459) (lf 129207314784459)) (node (lf 1859795) (lf 7305577260705321746440) (lf 1859795) (lf 1859795))) (node (node (lf 5435957257) (lf 128652189450294) (lf 7453232287984164061210) (lf 5435957257)) (node (lf 35737416622125) (lf 11543248940) (lf 35737416622125) (lf 35737416622125)) (node (lf 12544308434414017740820) (lf 1008922871206674496) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3211535) (lf 765686708812726280) (lf 3211535) (lf 3211535))) (node (node (lf 1261056276323008520) (lf 981896878281670732) (lf 7969885240535582031904) (lf 1261056276323008520)) (node (lf 1532077) (lf 9371783757939645825076) (lf 1532077) (lf 1532077)) (node (lf 9371954918371161129118) (lf 8855491107652069310536) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3506497) (lf 666609717644263436) (lf 3506497) (lf 3506497))) (node (node (lf 1318945) (lf 94568469331996) (lf 8191210146121038413866) (lf 1318945)) (node (lf 117111478853765) (lf 102258876825654) (lf 117111478853765) (lf 117111478853765)) (node (lf 1621361844068098120) (lf 136354743648356) (lf 1621361844068098120) (lf 1621361844068098120)) (node (lf 3391859) (lf 7305793435686459179020) (lf 3391859) (lf 3391859))))) (node (node (node (node (lf 1204357) (lf 3408255) (lf 5903651739295679725588) (lf 1204357)) (node (lf 2886000675) (lf 837755296490635292) (lf 7453376415266868084784) (lf 2886000675)) (node (lf 927851487757353094) (lf 139646432968758) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 13503584177088541343790) (lf 9371999954911015813216) (lf 13503584177088541343790) (lf 13503584177088541343790))) (node (node (lf 81000834017446539126980612) (lf 900818886352863239) (lf 828750302432985110) (lf 81000834017446539126980612)) (node (lf 129205167022243) (lf 9371954881531346681884) (lf 8191327255104513048646) (lf 129205167022243)) (node (lf 112713499443340) (lf 8412616119798322495546) (lf 112713499443340) (lf 112713499443340)) (node (lf 1693419988130267224) (lf 6051225685288554807304) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 12013723795) (lf 1080966172666970119) (lf 891797395594592282) (lf 12013723795)) (node (lf 12148170899) (lf 116559775957036) (lf 12148170899) (lf 12148170899)) (node (lf 8120967257) (lf 1117015860944044096) (lf 8120967257) (lf 8120967257)) (node (lf 3195173) (lf 7231979435594699227144) (lf 3195173) (lf 3195173))) (node (node (lf 8043618171440365453450) (lf 15301927012) (lf 7305703376888051138596) (lf 8043618171440365453450)) (node (lf 139650796044446) (lf 9150485879449511854132) (lf 139650796044446) (lf 139650796044446)) (node (lf 7181475939) (lf 8634103159368411021388) (lf 7181475939) (lf 7181475939)) (node (lf 3424597) (lf 7010483400919983849484) (lf 3424597) (lf 3424597)))) (node (node (node (lf 2483101701) (lf 918820095219302428) (lf 7453205263087864905748) (lf 2483101701)) (node (lf 10773132750418740527108) (lf 9371783744745506291740) (lf 1071961177267748926) (lf 10773132750418740527108)) (node (lf 48933166948361) (lf 1117004865827602486) (lf 48933166948361) (lf 48933166948361)) (node (lf 17114718383) (lf 855771897982861344) (lf 17114718383) (lf 17114718383))) (node (node (lf 385035) (lf 1053941278180196404) (lf 7010555464011580047382) (lf 385035)) (node (lf 11611234469) (lf 8043591158634331406380) (lf 11611234469) (lf 11611234469)) (node (lf 14966972619) (lf 131953878499386) (lf 14966972619) (lf 14966972619)) (node (lf 140204243140798) (lf 7305631303900850290696) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 117108525670533) (lf 119852807749643) (lf 7453232291282698944544) (lf 117108525670533)) (node (lf 101716973625493) (lf 8634085127377715462188) (lf 101716973625493) (lf 101716973625493)) (node (lf 1558297154224209946) (lf 116561655005256) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3457325) (lf 8191246156226359771144) (lf 3457325) (lf 3457325))) (node (node (lf 10537361549) (lf 1053962166686400523) (lf 8191264186018032074788) (lf 10537361549)) (node (lf 14161584323) (lf 8855392017465150701620) (lf 14161584323) (lf 14161584323)) (node (lf 13134604255219359170596) (lf 8855419056655101018196) (lf 13134604255219359170596) (lf 13134604255219359170596)) (node (lf 3514795) (lf 6494001588452941152268) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13221798021) (lf 810742500255236140) (lf 765693305882492948) (lf 13221798021)) (node (lf 10846928735012479320070) (lf 8633977032190565351452) (lf 7453367415764194721854) (lf 10846928735012479320070)) (node (lf 58829174317131) (lf 17046683702) (lf 58829174317131) (lf 58829174317131)) (node (lf 974965) (lf 7305541231908302716936) (lf 974965) (lf 974965))) (node (node (lf 1695879) (lf 112159514787894) (lf 999881587628425238) (lf 1695879)) (node (lf 7449600047) (lf 1080958476085542956) (lf 7449600047) (lf 7449600047)) (node (lf 14295916739) (lf 1026930672914726976) (lf 14295916739) (lf 14295916739)) (node (lf 3547567) (lf 828753600028393480) (lf 3547567) (lf 3547567))) (node (node (lf 10604437638) (lf 13422911560) (lf 972878685319921696) (lf 10604437638)) (node (lf 1414164371814563866) (lf 12080037940) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 12913288357932669026334) (lf 8634058121173113978952) (lf 12913288357932669026334) (lf 12913288357932669026334)) (node (lf 3522871) (lf 6051198665889813790732) (lf 3522871) (lf 3522871))) (node (node (lf 6375858207) (lf 1080992562758418538) (lf 8191327237512327004198) (lf 6375858207)) (node (lf 55531042021381) (lf 8855446060660679245876) (lf 55531042021381) (lf 55531042021381)) (node (lf 135255903977670) (lf 123159932829786) (lf 135255903977670) (lf 135255903977670)) (node (lf 3457387) (lf 855785093665898508) (lf 3457387) (lf 3457387)))) (node (node (node (lf 900799099506311300) (lf 1026915279751708683) (lf 882786897804951572) (lf 900799099506311300)) (node (lf 101166211170440) (lf 119857237147676) (lf 1071961172301643838) (lf 101166211170440)) (node (lf 8043708269824413548682) (lf 1117024657037197366) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 991349) (lf 8191020976244990836744) (lf 991349) (lf 991349))) (node (node (lf 9731940489) (lf 139646432886791) (lf 765696604417376282) (lf 9731940489)) (node (lf 62126769446929) (lf 1080958476085624876) (lf 62126769446929) (lf 62126769446929)) (node (lf 117112149942421) (lf 1117009263874179136) (lf 117112149942421) (lf 117112149942421)) (node (lf 3326223) (lf 828759097586614280) (lf 3326223) (lf 3326223))) (node (node (lf 50031738740763) (lf 1080976070084001868) (lf 87967910199328) (lf 50031738740763)) (node (lf 1417373) (lf 12080119860) (lf 1417373) (lf 1417373)) (node (lf 53332690018385) (lf 9372062992111659581512) (lf 53332690018385) (lf 53332690018385)) (node (lf 3162439) (lf 6493929530858903093260) (lf 3162439) (lf 3162439))) (node (node (lf 6509830173) (lf 8855211860285916020764) (lf 882798990822244394) (lf 6509830173)) (node (lf 125907840311429) (lf 981886979388424246) (lf 125907840311429) (lf 125907840311429)) (node (lf 1630363545429098538) (lf 139653681234026) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3424633) (lf 8191246158425383026700) (lf 3424633) (lf 3424633)))))) (node (node (node (node (node (lf 155653) (lf 3187075) (lf 5682272796012252938260) (lf 155653)) (node (lf 123705863954589) (lf 7379508363183486566428) (lf 972878686393663536) (lf 123705863954589)) (node (lf 8412670170696942895236) (lf 1144016568389681206) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 131407411765419) (lf 8855446081551400173658) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 614411) (lf 1080958477897957420) (lf 972858889278717972) (lf 614411)) (node (lf 32438613270563) (lf 136349911810076) (lf 909834883848290372) (lf 32438613270563)) (node (lf 1679437) (lf 12482773050) (lf 1679437) (lf 1679437)) (node (lf 8523817079) (lf 6272568599774962565128) (lf 8523817079) (lf 8523817079))) (node (node (lf 11879587985) (lf 900822189115768890) (lf 7453277323980437848090) (lf 11879587985)) (node (lf 11879686289) (lf 8043681230626878980140) (lf 11879686289) (lf 11879686289)) (node (lf 117112082825364) (lf 15704342592) (lf 117112082825364) (lf 117112082825364)) (node (lf 3490073) (lf 8191147077034557440008) (lf 3490073) (lf 3490073))) (node (node (lf 87421711769747) (lf 14228217940) (lf 6272640672762163413028) (lf 87421711769747)) (node (lf 35738356244511) (lf 1080962874132135988) (lf 35738356244511) (lf 35738356244511)) (node (lf 1585320401457315872) (lf 119860458373196) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3342663) (lf 7231817308207136849932) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1597575) (lf 1105931) (lf 7453178241490100633620) (lf 1597575)) (node (lf 11476983971) (lf 10469425180) (lf 972874282441506864) (lf 11476983971)) (node (lf 40136939708425) (lf 1008916274136809526) (lf 40136939708425) (lf 40136939708425)) (node (lf 17114734831) (lf 9150639028225121796196) (lf 17114734831) (lf 17114734831))) (node (node (lf 112711552868493) (lf 954862086377865268) (lf 7969714098252183502870) (lf 112711552868493)) (node (lf 8633913991695749628042) (lf 9150638988642703196188) (lf 118754235842640) (lf 8633913991695749628042)) (node (lf 5436465227) (lf 7822338323837052616762) (lf 5436465227) (lf 5436465227)) (node (lf 3113076) (lf 7010456377123196321800) (lf 3113076) (lf 3113076))) (node (node (lf 1220629) (lf 1144016568389681163) (lf 6125057710773940551712) (lf 1220629)) (node (lf 1387172460461703204) (lf 9150539918246993887276) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 136904298930377) (lf 1144039658134208576) (lf 136904298930377) (lf 136904298930377)) (node (lf 3260711) (lf 8191210127429340741640) (lf 3260711) (lf 3260711))) (node (node (lf 15944730714125) (lf 16107266160) (lf 855785095276511268) (lf 15944730714125)) (node (lf 175926223028272) (lf 8265060178308352278580) (lf 175926223028272) (lf 175926223028272)) (node (lf 15369789635) (lf 9371999943915899535436) (lf 15369789635) (lf 15369789635)) (node (lf 3391835) (lf 7969714092754625363980) (lf 3391835) (lf 3391835)))) (node (node (node (lf 4630683653) (lf 10470121500) (lf 6272631656766815633428) (lf 4630683653)) (node (lf 12148121765) (lf 1008892084880932892) (lf 108864000032838) (lf 12148121765)) (node (lf 57730333745161) (lf 1026937269984591926) (lf 57730333745161) (lf 57730333745161)) (node (lf 62129856716849) (lf 999903578733396030) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 81605370723245044590002182) (lf 1144013269854748683) (lf 101165136936982) (lf 81605370723245044590002182)) (node (lf 792728653582860428) (lf 9371756731943835041836) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 53331750395977) (lf 9150611983537613340730) (lf 53331750395977) (lf 53331750395977)) (node (lf 3195139) (lf 720650714149552136) (lf 3195139) (lf 3195139))) (node (node (lf 954862087519248530) (lf 128649974513675) (lf 7231889376796291186720) (lf 954862087519248530)) (node (lf 11437512784544503578662) (lf 9371972904725949218860) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 120410684874907) (lf 9150539933640156676168) (lf 120410684874907) (lf 120410684874907)) (node (lf 3260721) (lf 909801898499457032) (lf 3260721) (lf 3260721))) (node (node (lf 720662262378037388) (lf 1026943867054456843) (lf 7453277330577507614758) (lf 720662262378037388)) (node (lf 14161633475) (lf 125356405981236) (lf 14161633475) (lf 14161633475)) (node (lf 15369781412) (lf 9150593983432754987092) (lf 15369781412) (lf 15369781412)) (node (lf 3457381) (lf 7305676342096147333132) (lf 3457381) (lf 3457381)))) (node (node (node (lf 319495) (lf 94562295316491) (lf 101165002522644) (lf 319495)) (node (lf 11208532105) (lf 8412634117704157593628) (lf 891817185193279550) (lf 11208532105)) (node (lf 99739700883462732043010058) (lf 1144034160575987766) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 811091) (lf 8781280757807751200776) (lf 811091) (lf 811091))) (node (node (lf 1187857) (lf 442379) (lf 7453205266386399789082) (lf 1187857)) (node (lf 11745452199) (lf 102266124582956) (lf 11745452199) (lf 11745452199)) (node (lf 1744981) (lf 13690830912) (lf 1744981) (lf 1744981)) (node (lf 3326217) (lf 747672311913824264) (lf 3326217) (lf 3326217))) (node (node (lf 5972959255) (lf 1026930675532202056) (lf 8191210140623480274976) (lf 5972959255)) (node (lf 12550758555) (lf 1144013269854765108) (lf 12550758555) (lf 12550758555)) (node (lf 123710025195679) (lf 8855446071655795523656) (lf 123710025195679) (lf 123710025195679)) (node (lf 3506491) (lf 7010429357724455305228) (lf 3506491) (lf 3506491))) (node (node (lf 10671579287) (lf 1144050654123114616) (lf 792726999885283370) (lf 10671579287)) (node (lf 117111747289283) (lf 9150611980239078457396) (lf 117111747289283) (lf 117111747289283)) (node (lf 1108016365385072806) (lf 125359358771296) (lf 1108016365385072806) (lf 1108016365385072806)) (node (lf 3309935) (lf 101164465848332) (lf 3309935) (lf 3309935))))) (node (node (node (node (lf 286731) (lf 3416479) (lf 7010438369321756573716) (lf 286731)) (node (lf 123156108132508) (lf 8043591149838238384156) (lf 7453340386469849055280) (lf 123156108132508)) (node (lf 12027628456416746422278) (lf 524342) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 130857655943338) (lf 9150639022727563657306) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 1663115) (lf 98965106638900) (lf 8191327227616722354196) (lf 1663115)) (node (lf 58827831861283) (lf 8634058096983858167836) (lf 972885278631592004) (lf 58827831861283)) (node (lf 44535388872717) (lf 1116994970222854202) (lf 44535388872717) (lf 44535388872717)) (node (lf 2040055) (lf 7305586267904576503816) (lf 2040055) (lf 2040055))) (node (node (lf 5570207763) (lf 12483354682) (lf 972878684917268506) (lf 5570207763)) (node (lf 1466419) (lf 9150485875051465343020) (lf 1466419) (lf 1466419)) (node (lf 66526963769429) (lf 1008926169741606976) (lf 66526963769429) (lf 66526963769429)) (node (lf 3293467) (lf 891813890416492552) (lf 3293467) (lf 3293467))) (node (node (lf 102815008776339) (lf 1053958870366240852) (lf 7231889378995314442276) (lf 102815008776339)) (node (lf 69823350956063) (lf 7822320306140008218676) (lf 69823350956063) (lf 69823350956063)) (node (lf 123710025179297) (lf 136353133035596) (lf 123710025179297) (lf 123710025179297)) (node (lf 3490125) (lf 7969687071156861091852) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1335443) (lf 810733703893778460) (lf 6051252713483388846100) (lf 1335443)) (node (lf 15235113123) (lf 1053928081825644572) (lf 882809992917844030) (lf 15235113123)) (node (lf 57730333745223) (lf 1117002666804314166) (lf 57730333745223) (lf 57730333745223)) (node (lf 140203907735727) (lf 9372063007504822370404) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 7526974222789667537028) (lf 981883684142137396) (lf 6272631657866327261206) (lf 7526974222789667537028)) (node (lf 24741897609229) (lf 9372062967922403770396) (lf 24741897609229) (lf 24741897609229)) (node (lf 5302214727) (lf 8043735281518988918842) (lf 5302214727) (lf 5302214727)) (node (lf 1720444884563640382) (lf 693629114774667272) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 5704491029) (lf 112155286831115) (lf 7305649331493499338784) (lf 5704491029)) (node (lf 12416622771) (lf 125355869110316) (lf 12416622771) (lf 12416622771)) (node (lf 136354006204616) (lf 1144046255204073536) (lf 136354006204616) (lf 136354006204616)) (node (lf 3195179) (lf 882780299124572168) (lf 3195179) (lf 3195179))) (node (node (lf 1279039888305635340) (lf 16644137080) (lf 855774096133701668) (lf 1279039888305635340)) (node (lf 1597507) (lf 9150503893848021368884) (lf 1597507) (lf 1597507)) (node (lf 1859747) (lf 123159530176596) (lf 1859747) (lf 1859747)) (node (lf 3211615) (lf 6493992581253686394892) (lf 3211615) (lf 3211615)))) (node (node (node (lf 11074084997) (lf 1053928081825431563) (lf 7453223277486374420500) (lf 11074084997)) (node (lf 15369281669) (lf 1116978477548437532) (lf 118759604551760) (lf 15369281669)) (node (lf 119310502109321) (lf 1144030862041055286) (lf 119310502109321) (lf 119310502109321)) (node (lf 1657386792661942320) (lf 5682227753418909384712) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 1433745) (lf 9060220982) (lf 882787995705966614) (lf 1433745)) (node (lf 4228259887) (lf 918828887084285996) (lf 4228259887) (lf 4228259887)) (node (lf 101553310987325458780586000) (lf 9372026955618059157562) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3293443) (lf 7305649318299359805448) (lf 3293443) (lf 3293443))) (node (node (lf 1237015) (lf 136348770959424) (lf 7231916398394055458848) (lf 1237015)) (node (lf 16711622837) (lf 9372026947921477763116) (lf 16711622837) (lf 16711622837)) (node (lf 120410617757850) (lf 125357748158536) (lf 120410617757850) (lf 120410617757850)) (node (lf 3424565) (lf 8191327221019652587528) (lf 3424565) (lf 3424565))) (node (node (lf 4228128799) (lf 1117015860944044039) (lf 7231979452087373643814) (lf 4228128799)) (node (lf 55530505150531) (lf 139650057355316) (lf 55530505150531) (lf 55530505150531)) (node (lf 16040878279) (lf 9150611997831264501844) (lf 16040878279) (lf 16040878279)) (node (lf 3211625) (lf 765688909446594572) (lf 3211625) (lf 3211625)))) (node (node (node (lf 1368199) (lf 918828887084204043) (lf 855765298430066708) (lf 1368199)) (node (lf 12416589989) (lf 116558702215196) (lf 909831583702794302) (lf 12416589989)) (node (lf 129206509478091) (lf 1117015860944044086) (lf 129206509478091) (lf 129206509478091)) (node (lf 2023651) (lf 828743704423596040) (lf 2023651) (lf 2023651))) (node (node (lf 5435957261) (lf 125351036895239) (lf 720660609754202138) (lf 5435957261)) (node (lf 16040452263) (lf 9371783753541599313964) (lf 16040452263) (lf 16040452263)) (node (lf 12544308436063486623812) (lf 1144026463994478656) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 3260685) (lf 7231889363602151653384) (lf 3260685) (lf 3260685))) (node (node (lf 5972860937) (lf 1117002668079775816) (lf 882793494874718240) (lf 5972860937)) (node (lf 102816351084699) (lf 8264979113515059462196) (lf 102816351084699) (lf 102816351084699)) (node (lf 1144037465621479630) (lf 8855464086054305038408) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3375425) (lf 666609716033650700) (lf 3375425) (lf 3375425))) (node (node (lf 14966579351) (lf 7379472334386467536924) (lf 7305766430581369323562) (lf 14966579351)) (node (lf 125907840344261) (lf 9150666023434607001652) (lf 125907840344261) (lf 125907840344261)) (node (lf 66528037642313) (lf 139653010145376) (lf 66528037642313) (lf 66528037642313)) (node (lf 3482023) (lf 855760900383555596) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539325) (lf 7969669061156398088212) (lf 77978150488493595035746308)) (node (lf 1335331) (lf 8855247889082935050268) (lf 7305793455477668479024) (lf 1335331)) (node (lf 13490512067) (lf 128649974513718) (lf 13490512067) (lf 13490512067)) (node (lf 69826572574827) (lf 8855464099248444571744) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 42334217805837) (lf 837768496066019380) (lf 7010456384819777716246) (lf 42334217805837)) (node (lf 129204227498147) (lf 8634085118581622439964) (lf 972886377069412422) (lf 129204227498147)) (node (lf 1495239061920055308) (lf 109963645616186) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 13872496543863466164312) (lf 8191029983444245594120) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 12013707411) (lf 1008908580441292858) (lf 855768598575562778) (lf 12013707411)) (node (lf 3557187603) (lf 8265060173910305767468) (lf 3557187603) (lf 3557187603)) (node (lf 8120901717) (lf 1026943867054456896) (lf 8120901717) (lf 8120901717)) (node (lf 3490077) (lf 999900281473581064) (lf 3490077) (lf 3490077))) (node (node (lf 6862900449933387776138) (lf 15033491552) (lf 765702103586127908) (lf 6862900449933387776138)) (node (lf 140200551866527) (lf 8412616116499787612212) (lf 140200551866527) (lf 140200551866527)) (node (lf 123709958062240) (lf 8634085144969901506636) (lf 123709958062240) (lf 123709958062240)) (node (lf 3342673) (lf 6125039685380314759180) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1089541) (lf 85771235622940) (lf 7010483405318030360596) (lf 1089541)) (node (lf 29140078338053) (lf 837755296893321244) (lf 972881985465417790) (lf 29140078338053)) (node (lf 57729796874309) (lf 1026932871938015286) (lf 57729796874309) (lf 57729796874309)) (node (lf 140203773485263) (lf 666609718516678668) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 253969) (lf 1008905281906409524) (lf 6494019608349008805910) (lf 253969)) (node (lf 1351104630041640972) (lf 7527082324569524437036) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 7449731143) (lf 9371900854828492554298) (lf 7449731143) (lf 7449731143)) (node (lf 140203773386943) (lf 828750301493461000) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 46732801187861) (lf 1105984) (lf 828753601639006240) (lf 46732801187861)) (node (lf 12148170901) (lf 139649520484396) (lf 12148170901) (lf 12148170901)) (node (lf 52232909840411) (lf 8043699260418551283784) (lf 52232909840411) (lf 52232909840411)) (node (lf 3375405) (lf 7453376393276635529224) (lf 3375405) (lf 3375405))) (node (node (lf 88521223397517) (lf 1008926169741606919) (lf 891802891542118436) (lf 88521223397517)) (node (lf 5570650179) (lf 8265096207105371308084) (lf 5570650179) (lf 5570650179)) (node (lf 57731139264549) (lf 136353669906516) (lf 57731139264549) (lf 57731139264549)) (node (lf 3408225) (lf 738667310071709708) (lf 3408225) (lf 3408225)))) (node (node (node (lf 13221601413) (lf 1144000075715018763) (lf 6494019607249497178132) (lf 13221601413)) (node (lf 1324083581831888902) (lf 8043681221830785957916) (lf 1071975470918910040) (lf 1324083581831888902)) (node (lf 118760746287240) (lf 15704342582) (lf 118760746287240) (lf 118760746287240)) (node (lf 16175186096) (lf 6493884492663606050824) (lf 16175186096) (lf 16175186096))) (node (node (lf 1695883) (lf 109960223064118) (lf 891795196571336726) (lf 1695883)) (node (lf 7449468971) (lf 1008900880973873196) (lf 7449468971) (lf 7449468971)) (node (lf 1728595) (lf 13422362688) (lf 1728595) (lf 1728595)) (node (lf 3449251) (lf 8781388844198808289288) (lf 3449251) (lf 3449251))) (node (node (lf 86871553228934) (lf 954873081225707592) (lf 8781442900588476366880) (lf 86871553228934)) (node (lf 32439015923739) (lf 900818886352879668) (lf 32439015923739) (lf 32439015923739)) (node (lf 69825498701855) (lf 139651399532616) (lf 69825498701855) (lf 69825498701855)) (node (lf 3359031) (lf 5534689831825006821388) (lf 3359031) (lf 3359031))) (node (node (lf 6375596059) (lf 1117018061242564708) (lf 882796793409601574) (lf 6375596059)) (node (lf 55531042086981) (lf 9371927873127721943092) (lf 55531042086981) (lf 55531042086981)) (node (lf 16577847463) (lf 9150666041026793046100) (lf 16577847463) (lf 16577847463)) (node (lf 3359083) (lf 7453277316283856453644) (lf 3359083) (lf 3359083)))) (node (node (node (lf 9731907717) (lf 981879282806915083) (lf 8781505944386189901844) (lf 9731907717)) (node (lf 828759099600830600) (lf 8855392004271011168284) (lf 972881980096708670) (lf 828759099600830600)) (node (lf 129206509461699) (lf 1144039658134208566) (lf 129206509461699) (lf 129206509461699)) (node (lf 1859763) (lf 7453151213295266594824) (lf 1859763) (lf 1859763))) (node (node (lf 3288604689) (lf 131948911968267) (lf 6494019610548032061466) (lf 3288604689)) (node (lf 62126769446959) (lf 1008900880973955116) (lf 62126769446959) (lf 62126769446959)) (node (lf 12544308436063486509076) (lf 1026937269984591936) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 3244303) (lf 8191120055436793167880) (lf 3244303) (lf 3244303))) (node (node (lf 1269787) (lf 1008918476045942860) (lf 8191246169420499304480) (lf 1269787)) (node (lf 1532061) (lf 900818886352961588) (lf 1532061) (lf 1532061)) (node (lf 1144037465621381278) (lf 9150639012831959007304) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3522881) (lf 8781316788803793485836) (lf 3522881) (lf 3522881))) (node (node (lf 35736342749213) (lf 8264916049926136627228) (lf 855777394668585002) (lf 35736342749213)) (node (lf 125907571875973) (lf 900822184887795766) (lf 125907571875973) (lf 125907571875973)) (node (lf 1925227) (lf 139653278580836) (lf 1925227) (lf 1925227)) (node (lf 3252619) (lf 882782498147827724) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1335429) (lf 3441023) (lf 6272586620770541846548) (lf 1335429)) (node (lf 11208532131) (lf 85766202376220) (lf 891809488611885104) (lf 11208532131)) (node (lf 1646665) (lf 918844280247222326) (lf 1646665) (lf 1646665)) (node (lf 16175194347) (lf 9150666047623862812768) (lf 16175194347) (lf 16175194347))) (node (node (lf 81000834017453136398098442) (lf 900818890580885556) (lf 7010483406417541988374) (lf 81000834017453136398098442)) (node (lf 6862972516324592599178) (lf 8634103132980131954716) (lf 972886378143219782) (lf 6862972516324592599178)) (node (lf 13758972044) (lf 8633977048683239768122) (lf 13758972044) (lf 13758972044)) (node (lf 136905775325369) (lf 6125012661583527231496) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 14161207443) (lf 1080966172666970123) (lf 999883785980477466) (lf 14161207443)) (node (lf 12550824099) (lf 8265096202707324796972) (lf 12550824099) (lf 12550824099)) (node (lf 8120901705) (lf 1144037459110920256) (lf 8120901705) (lf 8120901705)) (node (lf 3227941) (lf 7305766411889671651336) (lf 3227941) (lf 3227941))) (node (node (lf 8043618172539877081226) (lf 15301959780) (lf 7453277329477995986980) (lf 8043618172539877081226)) (node (lf 1144019321196232862) (lf 9371846808334429126708) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 6778806339) (lf 8855464088253328293964) (lf 6778806339) (lf 6778806339)) (node (lf 3473749) (lf 7231844329804901122060) (lf 3473749) (lf 3473749)))) (node (node (node (lf 4630585349) (lf 954848891969896476) (lf 720657309608706068) (lf 4630585349)) (node (lf 10773348923200854310916) (lf 900805692213428252) (lf 909834889216999492) (lf 10773348923200854310916)) (node (lf 57729259970569) (lf 1144026463994478646) (lf 57729259970569) (lf 57729259970569)) (node (lf 9372026984762365821102) (lf 87968782614560) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 647179) (lf 1080962874132037639) (lf 792716004769005590) (lf 647179)) (node (lf 11611234445) (lf 8264952087519248678956) (lf 11611234445) (lf 11611234445)) (node (lf 16040714443) (lf 136351925076026) (lf 16040714443) (lf 16040714443)) (node (lf 140203706269886) (lf 7453205256490795139080) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 117110136348821) (lf 119856096297024) (lf 747685504442744864) (lf 117110136348821)) (node (lf 12148056213) (lf 8855446056262632734764) (lf 12148056213) (lf 12148056213)) (node (lf 1558295504352788506) (lf 8043735289215570313288) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3522861) (lf 891787499989942280) (lf 3522861) (lf 3522861))) (node (node (lf 88521223348365) (lf 1053962168901124186) (lf 90166933454884) (lf 88521223348365)) (node (lf 15235326147) (lf 9150539922645040398388) (lf 15235326147) (lf 15235326147)) (node (lf 13134604253569890156580) (lf 9150566961834990714964) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3539297) (lf 7010510422517748121612) (lf 3539297) (lf 3539297)))) (node (node (node (lf 7231862348606289805445) (lf 94561624227851) (lf 7010555462912068419604) (lf 7231862348606289805445)) (node (lf 1368227) (lf 8855337961075482624028) (lf 882809985938522174) (lf 1368227)) (node (lf 50032947060803) (lf 1008926169741606966) (lf 50032947060803) (lf 50032947060803)) (node (lf 958563) (lf 7453115184498247565320) (lf 958563) (lf 958563))) (node (node (lf 1433759) (lf 116557292929078) (lf 6272613645666841002010) (lf 1433759)) (node (lf 11879702699) (lf 1116987273641377836) (lf 11879702699) (lf 11879702699)) (node (lf 14295916691) (lf 1080973869248479296) (lf 14295916691) (lf 14295916691)) (node (lf 3383707) (lf 7010510420318724866056) (lf 3383707) (lf 3383707))) (node (node (lf 2214780949) (lf 981894679258415176) (lf 999900283084193824) (lf 2214780949)) (node (lf 1414162721943142426) (lf 981883680853508148) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 12913288357932668928030) (lf 8855419050058031251528) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3359035) (lf 6124985642184786214924) (lf 3359035) (lf 3359035))) (node (node (lf 10805829787) (lf 1117021359777448042) (lf 7010555475006696325162) (lf 10805829787)) (node (lf 97926681079912863791333380) (lf 9150593965840568942644) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 135255903977638) (lf 125358956118106) (lf 135255903977638) (lf 135255903977638)) (node (lf 3539307) (lf 882806691430170636) (lf 3539307) (lf 3539307)))) (node (node (node (lf 1138699) (lf 1026915282369413164) (lf 891794095449096212) (lf 1138699)) (node (lf 101166882275464) (lf 123155772080156) (lf 7453376426261984362564) (lf 101166882275464)) (node (lf 8634004080183119200394) (lf 1144046255204073526) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 958565) (lf 666607518621007880) (lf 958565) (lf 958565))) (node (node (lf 10805715085) (lf 139646432886795) (lf 8191120065332397817882) (lf 10805715085)) (node (lf 11215908654132681342992) (lf 1116987273641459756) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 119311307415701) (lf 1144030862041055296) (lf 119311307415701) (lf 119311307415701)) (node (lf 3227927) (lf 7010555456314998652936) (lf 3227927) (lf 3227927))) (node (node (lf 50031738707987) (lf 1117004865827602439) (lf 1071944679627030560) (lf 50031738707987)) (node (lf 102266662387868) (lf 981883680853590068) (lf 102266662387868) (lf 102266662387868)) (node (lf 53332690018337) (lf 8412670172889455689804) (lf 53332690018337) (lf 53332690018337)) (node (lf 3211591) (lf 5903651734897633214476) (lf 3211591) (lf 3211591))) (node (node (lf 35736342732817) (lf 9150359765465805717532) (lf 882798992432857130) (lf 35736342732817)) (node (lf 125908377182341) (lf 1008908577555300406) (lf 125908377182341) (lf 125908377182341)) (node (lf 1630363545428901930) (lf 136355548954736) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 3449251) (lf 891789699013197836) (lf 3449251) (lf 3449251)))))) (node (node (node (node (node (lf 286725) (lf 3219847) (lf 5903633724897170210836) (lf 286725)) (node (lf 123705863938193) (lf 7527082315773431414812) (lf 101166881767472) (lf 123705863938193)) (node (lf 8412670172895966150788) (lf 109955995140150) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 129207851638955) (lf 9150593986731289870426) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 1155211) (lf 1116987274916986924) (lf 999880487445594132) (lf 1155211)) (node (lf 58826892337187) (lf 139648446742556) (lf 972885277557784644) (lf 58826892337187)) (node (lf 44535388921925) (lf 1008908577555349562) (lf 44535388921925) (lf 44535388921925)) (node (lf 8121147447) (lf 6493929528659879837704) (lf 8121147447) (lf 8121147447))) (node (node (lf 792721505079361672) (lf 900822189384204346) (lf 792718202181648410) (lf 792721505079361672)) (node (lf 16174686381) (lf 8265042159511796252716) (lf 16174686381) (lf 16174686381)) (node (lf 118761551593620) (lf 16107044928) (lf 118761551593620) (lf 118761551593620)) (node (lf 3195163) (lf 792708308187611144) (lf 3195163) (lf 3195163))) (node (node (lf 120407194837147) (lf 1008922873824018516) (lf 6494001601647080685604) (lf 120407194837147)) (node (lf 69823350956091) (lf 1116991671687970868) (lf 69823350956091) (lf 69823350956091)) (node (lf 1585320401457250336) (lf 123158993305676) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3195211) (lf 7305604284502109274124) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1204363) (lf 131950724382727) (lf 693635711844433940) (lf 1204363)) (node (lf 12013854883) (lf 981870486713974812) (lf 96764003221552) (lf 12013854883)) (node (lf 48933703852103) (lf 1026930672914726966) (lf 48933703852103) (lf 48933703852103)) (node (lf 16175194319) (lf 9371999957110039068772) (lf 16175194319) (lf 16175194319))) (node (node (lf 112710479093893) (lf 12080701492) (lf 8191075027137100775446) (lf 112710479093893)) (node (lf 1417261) (lf 9371999917527620468764) (lf 1071975465952673872) (lf 1417261)) (node (lf 5436465223) (lf 9150503897146556252218) (lf 5436465223) (lf 5436465223)) (node (lf 2089087) (lf 7231817306008113594376) (lf 2089087) (lf 2089087))) (node (node (lf 3556941843) (lf 1144016569262653498) (lf 6272631663363885400096) (lf 3556941843)) (node (lf 1387172460461703188) (lf 9371900847131911159852) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 1117015867454554312) (lf 1117021358502264896) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3309863) (lf 855758702970912776) (lf 3309863) (lf 3309863))) (node (node (lf 18143888187405) (lf 16643981319) (lf 7231979450987862016036) (lf 18143888187405)) (node (lf 175926223028256) (lf 8412634130898297126964) (lf 175926223028256) (lf 175926223028256)) (node (lf 15369789603) (lf 9150666036628746534988) (lf 15369789603) (lf 15369789603)) (node (lf 3473755) (lf 8191075021639542636556) (lf 3473755) (lf 3473755)))) (node (node (node (lf 4630814725) (lf 981870490002604060) (lf 6493992585651732906004) (lf 4630814725)) (node (lf 15369347237) (lf 1026906483658850332) (lf 111063023091786) (lf 15369347237)) (node (lf 119310502125765) (lf 1053958868151468086) (lf 119310502125765) (lf 119310502125765)) (node (lf 62129454063665) (lf 104461457227838) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1187979) (lf 1144013270727770164) (lf 8191210135125922136086) (lf 1187979)) (node (lf 1433647) (lf 837764092583657516) (lf 1433647) (lf 1433647)) (node (lf 62127843418185) (lf 9371972912422530613306) (lf 62127843418185) (lf 62127843418185)) (node (lf 3227907) (lf 6272631650169745866760) (lf 3227907) (lf 3227907))) (node (node (lf 954862087049461892) (lf 128652189450304) (lf 7453250305681208459296) (lf 954862087049461892)) (node (lf 11437512784544503578646) (lf 9150638997438796218412) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 122060489244874) (lf 9371900862525073948744) (lf 122060489244874) (lf 122060489244874)) (node (lf 3309873) (lf 972852292208951304) (lf 3309873) (lf 3309873))) (node (node (lf 1302559) (lf 1053965465221333003) (lf 792724800862027814) (lf 1302559)) (node (lf 15235375299) (lf 128654940913716) (lf 15235375299) (lf 15235375299)) (node (lf 125909249589412) (lf 9371954912317672259668) (lf 125909249589412) (lf 125909249589412)) (node (lf 3506533) (lf 7453250294686092181516) (lf 3506533) (lf 3506533)))) (node (node (node (lf 581639) (lf 94567328645164) (lf 972878684514615316) (lf 581639)) (node (lf 12416589991) (lf 8855355975473992138780) (lf 7969885257028256448574) (lf 12416589991)) (node (lf 99740291233317385788735498) (lf 1026943867054456886) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 811059) (lf 5534689829625983565832) (lf 811059) (lf 811059))) (node (node (lf 1140957193) (lf 1138742) (lf 720660608143589402) (lf 1140957193)) (node (lf 12819226795) (lf 8412553061706957799468) (lf 12819226795) (lf 12819226795)) (node (lf 48933972369429) (lf 1026932871938015296) (lf 48933972369429) (lf 48933972369429)) (node (lf 3178765) (lf 6494019600652427411464) (lf 3178765) (lf 3178765))) (node (node (lf 5972877321) (lf 1053952273028038728) (lf 855771897110446112) (lf 5972877321)) (node (lf 105015911276715) (lf 837768491032854580) (lf 105015911276715) (lf 105015911276715)) (node (lf 140202833862863) (lf 9150593976835685220424) (lf 140202833862863) (lf 140202833862863)) (node (lf 3522875) (lf 7231790286609372577804) (lf 3522875) (lf 3522875))) (node (node (lf 12819095707) (lf 6641602571436743295004) (lf 972878685991010346) (lf 12819095707)) (node (lf 125907840311491) (lf 9371972909123995729972) (lf 125907840311491) (lf 125907840311491)) (node (lf 66528037642341) (lf 128657893703776) (lf 66528037642341) (lf 66528037642341)) (node (lf 3342703) (lf 7231979437793722482700) (lf 3342703) (lf 3342703))))) (node (node (node (node (lf 548875) (lf 3441021) (lf 7305586274501646270484) (lf 548875)) (node (lf 1008894837821505680) (lf 8264952078723155656732) (lf 7969849220534656024624) (lf 1008894837821505680)) (node (lf 12027628456416746422278) (lf 119852807749686) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 129207784521898) (lf 9150666044325327929434) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 1155085) (lf 98959670804491) (lf 999880488116797460) (lf 1155085)) (node (lf 90067113590792198824411146) (lf 8855419025868775440412) (lf 999906876395864132) (lf 90067113590792198824411146)) (node (lf 1495239061920104516) (lf 1144016568389730362) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 2089207) (lf 7453160220494521352200) (lf 2089207) (lf 2089207))) (node (node (lf 1812127763) (lf 12482723851) (lf 101165405372442) (lf 1812127763)) (node (lf 3691421747) (lf 9371846803936382615596) (lf 3691421747) (lf 3691421747)) (node (lf 6510288981) (lf 1026940568519524416) (lf 6510288981) (lf 6510288981)) (node (lf 3375389) (lf 909828288926007304) (lf 3375389) (lf 3375389))) (node (node (lf 120407194820755) (lf 1117009265149542484) (lf 7305676355290286866468) (lf 120407194820755)) (node (lf 69823216705591) (lf 109963242962996) (lf 69823216705591) (lf 69823216705591)) (node (lf 15101313240) (lf 139651667968076) (lf 15101313240) (lf 15101313240)) (node (lf 3178833) (lf 8191048000041778364428) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1597587) (lf 810733704162213916) (lf 6125039689778361270292) (lf 1597587)) (node (lf 8338730055520019054755) (lf 1080949679992520732) (lf 891817192172601406) (lf 8338730055520019054755)) (node (lf 48933166964745) (lf 1144024264971190326) (lf 48933166964745) (lf 48933166964745)) (node (lf 17114718443) (lf 9150666053121420951658) (lf 17114718443) (lf 17114718443))) (node (node (lf 7527046280383705464964) (lf 1008905279020367879) (lf 6493992586751244533782) (lf 7527046280383705464964)) (node (lf 26941055082509) (lf 810742494550982700) (lf 26941055082509) (lf 26941055082509)) (node (lf 6375989323) (lf 8265096210403906191418) (lf 6375989323) (lf 6375989323)) (node (lf 1720444884563509310) (lf 8191047997842755108872) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 3556941829) (lf 112159514787904) (lf 738678305187987488) (lf 3556941829)) (node (lf 101716973740197) (lf 128654404042796) (lf 101716973740197) (lf 101716973740197)) (node (lf 136354476007624) (lf 1144050653250650176) (lf 136354476007624) (lf 136354476007624)) (node (lf 3244331) (lf 7969876220142187741192) (lf 3244331) (lf 3244331))) (node (node (lf 1279038238836817932) (lf 17046757502) (lf 7305793448880598712356) (lf 1279038238836817932)) (node (lf 4765294659) (lf 9371864822732938641460) (lf 4765294659) (lf 4765294659)) (node (lf 15772442819) (lf 125358553464916) (lf 15772442819) (lf 15772442819)) (node (lf 3277151) (lf 7010501415318493364236) (lf 3277151) (lf 3277151)))) (node (node (node (lf 13221568645) (lf 1053928084040663068) (lf 738671708118220820) (lf 13221568645)) (node (lf 8412526040113556504708) (lf 1144000075715313692) (lf 12348883024) (lf 8412526040113556504708)) (node (lf 118760746303684) (lf 14630469686) (lf 118760746303684) (lf 118760746303684)) (node (lf 1657386792259289136) (lf 5903588682303826657288) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 1695889) (lf 4295409675) (lf 882787997316579350) (lf 1695889)) (node (lf 7449485359) (lf 954857684640120876) (lf 7449485359) (lf 7449485359)) (node (lf 101553901283135817486237712) (lf 9372062984415078187066) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 3318163) (lf 7453223270889304653832) (lf 3318163) (lf 3318163))) (node (node (lf 3691175955) (lf 139646432968715) (lf 7305703374689027883040) (lf 3691175955)) (node (lf 16644513972) (lf 9372062976718496792620) (lf 16644513972) (lf 16644513972)) (node (lf 1826911) (lf 128656283091016) (lf 1826911) (lf 1826911)) (node (lf 3473717) (lf 972852293282758664) (lf 3473717) (lf 3473717))) (node (node (lf 6375612447) (lf 1117015862219309152) (lf 7453340380972290916390) (lf 6375612447)) (node (lf 46734412161093) (lf 8412697181293080428596) (lf 46734412161093) (lf 46734412161093)) (node (lf 16040878247) (lf 9371972926716181774420) (lf 16040878247) (lf 16040878247)) (node (lf 3228009) (lf 7010555458514021908492) (lf 3228009) (lf 3228009)))) (node (node (node (lf 1630343) (lf 954857688331354156) (lf 7969849205141493235732) (lf 1630343)) (node (lf 11879620745) (lf 8043735265026314502172) (lf 909831585313407038) (lf 11879620745)) (node (lf 120410282221763) (lf 1144037459110920246) (lf 120410282221763) (lf 120410282221763)) (node (lf 2023635) (lf 7010429355525432049672) (lf 2023635) (lf 2023635))) (node (node (lf 2214731785) (lf 125351036895243) (lf 7453223280784909303834) (lf 2214731785)) (node (lf 16040583343) (lf 900814488306450476) (lf 16040583343) (lf 16040583343)) (node (lf 12544308436063486623764) (lf 14227767360) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 3293453) (lf 7305676339897124077576) (lf 3293453) (lf 3293453))) (node (node (lf 5972959241) (lf 1144024265575612488) (lf 7453376406470775062560) (lf 5972959241)) (node (lf 855786745484361882) (lf 8412553066105004310580) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1008928926708908190) (lf 9150611991234194735176) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3408193) (lf 7969660049559096819724) (lf 3408193) (lf 3408193))) (node (node (lf 14966841503) (lf 7527046286976412385308) (lf 7453340383171314171946) (lf 14966841503)) (node (lf 112713432342661) (lf 9372026952319524274228) (lf 112713432342661) (lf 112713432342661)) (node (lf 1621357445551784008) (lf 128658162139236) (lf 1621357445551784008) (lf 1621357445551784008)) (node (lf 3539313) (lf 7969849200743446724620) (lf 3539313) (lf 3539313))))) (node (node (node (node (lf 1106053) (lf 3359103) (lf 8191029990041315360788) (lf 1106053)) (node (lf 2617548835) (lf 9150395794262824747036) (lf 882802289357127728) (lf 2617548835)) (node (lf 13893181639) (lf 131948912050230) (lf 13893181639) (lf 13893181639)) (node (lf 69826438324303) (lf 9371972933313251541088) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 80999653353768227677749252) (lf 98960341893131) (lf 8191048005539336503318) (lf 80999653353768227677749252)) (node (lf 129205167038635) (lf 8855446047466539712540) (lf 999907975236288582) (lf 129205167038635)) (node (lf 112713566560397) (lf 8043681238323460374586) (lf 112713566560397) (lf 112713566560397)) (node (lf 1693419988264583272) (lf 675614717875765256) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 14161191059) (lf 1026922978950807610) (lf 882790194729222170) (lf 14161191059)) (node (lf 3959873587) (lf 8633995055385167888428) (lf 3959873587) (lf 3959873587)) (node (lf 66526963769417) (lf 1053965465221333056) (lf 66526963769417) (lf 66526963769417)) (node (lf 3522845) (lf 101164197412872) (lf 3522845) (lf 3522845))) (node (node (lf 8043492070650799079562) (lf 15033171979) (lf 7010555471708161441828) (lf 8043492070650799079562)) (node (lf 105015844126878) (lf 8633977045384704884788) (lf 105015844126878) (lf 105015844126878)) (node (lf 15101264032) (lf 8855446073854818779212) (lf 15101264032) (lf 15101264032)) (node (lf 3375445) (lf 6272613637970259607564) (lf 3375445) (lf 3375445)))) (node (node (node (lf 872488965) (lf 900805696441352220) (lf 7231844334202947633172) (lf 872488965)) (node (lf 55528894341157) (lf 7379535384781250838556) (lf 999903583229689918) (lf 55528894341157)) (node (lf 44535120437257) (lf 1053954470104891446) (lf 44535120437257) (lf 44535120437257)) (node (lf 140203773485231) (lf 765696606900404250) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 385041) (lf 1026919680415924276) (lf 7010528442413815775254) (lf 385041)) (node (lf 1351106279510409228) (lf 7822230229749414133804) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 7449862223) (lf 123157785346106) (lf 7449862223) (lf 7449862223)) (node (lf 140204243271902) (lf 7010483398720960593928) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 117108525670547) (lf 524299) (lf 7231871362397781671968) (lf 117108525670547)) (node (lf 99517816152213) (lf 8855419034664868462636) (lf 99517816152213) (lf 99517816152213)) (node (lf 1558297154224275530) (lf 8633995070778330677320) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3391789) (lf 891787498379329544) (lf 3391789) (lf 3391789))) (node (node (lf 10805813403) (lf 1008926172627337306) (lf 8191246171619522560036) (lf 10805813403)) (node (lf 13356277955) (lf 8412670159695316156468) (lf 13356277955) (lf 13356277955)) (node (lf 57731139018789) (lf 139652204838996) (lf 57731139018789) (lf 57731139018789)) (node (lf 3440993) (lf 738667311682322444) (lf 3440993) (lf 3440993)))) (node (node (node (lf 11074183301) (lf 1144000076588236828) (lf 7010528441314304147476) (lf 11074183301)) (node (lf 1324087979878400006) (lf 8265042150715703230492) (lf 122058139566174) (lf 1324087979878400006)) (node (lf 1663051) (lf 16107044918) (lf 1663051) (lf 1663051)) (node (lf 16175186096) (lf 828739306377019400) (lf 16175186096) (lf 16175186096))) (node (node (lf 1302663) (lf 109955995058187) (lf 82470352060438) (lf 1302663)) (node (lf 4228243495) (lf 1026915279751790636) (lf 4228243495) (lf 4228243495)) (node (lf 6107603027) (lf 981894675969933376) (lf 6107603027) (lf 6107603027)) (node (lf 3482023) (lf 6272640657369000624136) (lf 3482023) (lf 3482023))) (node (node (lf 86871553228934) (lf 954873081494143048) (lf 855785095008075808) (lf 86871553228934)) (node (lf 1414164371814629418) (lf 918833285130797108) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 69825364451407) (lf 8265123239698251857992) (lf 69825364451407) (lf 69825364451407)) (node (lf 3408183) (lf 5682263784414951669772) (lf 3408183) (lf 3408183))) (node (node (lf 4228112407) (lf 1144039658134208523) (lf 891803992664358950) (lf 4228112407)) (node (lf 46734412128261) (lf 8412724202890844700724) (lf 46734412128261) (lf 46734412128261)) (node (lf 16040648871) (lf 9372026969911710318676) (lf 16040648871) (lf 16040648871)) (node (lf 3391851) (lf 792710505600253964) (lf 3391851) (lf 3391851)))) (node (node (node (lf 13490004101) (lf 981879286095626284) (lf 7453367392674450538516) (lf 13490004101)) (node (lf 101166882275492) (lf 9150539909450900865052) (lf 8781623061066245931070) (lf 101166882275492)) (node (lf 129207314800843) (lf 1117021358502264886) (lf 129207314800843) (lf 129207314800843)) (node (lf 1728691) (lf 666607517010395144) (lf 1728691) (lf 1728691))) (node (node (lf 5436088337) (lf 131950724382774) (lf 7010528444612839030810) (lf 5436088337)) (node (lf 35737416605713) (lf 1026915279751872556) (lf 35737416605713) (lf 35737416605713)) (node (lf 119311307530437) (lf 1053958868151468096) (lf 119311307530437) (lf 119311307530437)) (node (lf 3260687) (lf 765686710423339016) (lf 3260687) (lf 3260687))) (node (node (lf 50029859676187) (lf 1026932874555457612) (lf 891800694129475616) (lf 50029859676187)) (node (lf 1482925) (lf 918833285130879028) (lf 1482925) (lf 1482925)) (node (lf 1144036915530023070) (lf 9150666034429723279432) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3547567) (lf 6051207673089068548108) (lf 3547567) (lf 3547567))) (node (node (lf 4362346527) (lf 8412490002516081475612) (lf 8781505956480817807402) (lf 4362346527)) (node (lf 125908377247941) (lf 954865381221548086) (lf 125908377247941) (lf 125908377247941)) (node (lf 61030076604459) (lf 131957099724906) (lf 61030076604459) (lf 61030076604459)) (node (lf 3375481) (lf 882782499758440460) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 1597573) (lf 3473791) (lf 7010456383720266088468) (lf 1597573)) (node (lf 11476967587) (lf 900805692213346332) (lf 8191246178216592326704) (lf 11476967587)) (node (lf 44535120453701) (lf 954873077803057206) (lf 44535120453701) (lf 44535120453701)) (node (lf 140203907735787) (lf 9372026976508780085344) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 86321394720901) (lf 900818890849321012) (lf 7305631311597431685142) (lf 86321394720901)) (node (lf 8633859947400709554314) (lf 8855464061865049227292) (lf 999907975907491910) (lf 8633859947400709554314)) (node (lf 112713499443340) (lf 8855337977568157040698) (lf 112713499443340) (lf 112713499443340)) (node (lf 16712122584) (lf 6272586614173472079880) (lf 16712122584) (lf 16712122584))) (node (node (lf 12013756563) (lf 1080966174479351866) (lf 84669375315994) (lf 12013756563)) (node (lf 12550824083) (lf 8412670155297269645356) (lf 12550824083) (lf 12550824083)) (node (lf 123709622493385) (lf 1053967664244621376) (lf 123709622493385) (lf 123709622493385)) (node (lf 3162407) (lf 7453340364479616499720) (lf 3162407) (lf 3162407))) (node (node (lf 1286173) (lf 15704342539) (lf 792723699739787300) (lf 1286173)) (node (lf 139650795946142) (lf 7822338320538517733428) (lf 139650795946142) (lf 139650795946142)) (node (lf 7181459523) (lf 9150611993433217990732) (lf 7181459523) (lf 7181459523)) (node (lf 3490133) (lf 7305631306099873546252) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1409392645) (lf 954848892238331932) (lf 7969714097152671875092) (lf 1409392645)) (node (lf 12148056227) (lf 954848888547180572) (lf 107764488208452) (lf 12148056227)) (node (lf 57730333810761) (lf 14227767350) (lf 57730333810761) (lf 57730333810761)) (node (lf 1974385) (lf 87968782811168) (lf 1974385) (lf 1974385))) (node (node (lf 385031) (lf 1080962874132037643) (lf 855785094336987158) (lf 385031)) (node (lf 11879686309) (lf 8412526040109193527340) (lf 11879686309) (lf 11879686309)) (node (lf 14966972615) (lf 139650460008506) (lf 14966972615) (lf 14966972615)) (node (lf 1148553160883421374) (lf 720650712538939400) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 117110136283269) (lf 123151745286155) (lf 8191102054232423186464) (lf 117110136283269)) (node (lf 828761849185206420) (lf 9150593961442522431532) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 122610245066955) (lf 8412670170690432434248) (lf 122610245066955) (lf 122610245066955)) (node (lf 3178801) (lf 8781541966586139164680) (lf 3178801) (lf 3178801))) (node (node (lf 10805813397) (lf 1080983764853276679) (lf 999889284209819684) (lf 10805813397)) (node (lf 13624729795) (lf 9371900851529957670964) (lf 13624729795) (lf 13624729795)) (node (lf 13134604255219358924836) (lf 9371927890719907987540) (lf 13134604255219358924836) (lf 13134604255219358924836)) (node (lf 3375461) (lf 7231871351402665394188) (lf 3375461) (lf 3375461)))) (node (node (node (lf 1105927) (lf 94567328563244) (lf 792714903646765076) (lf 1105927)) (node (lf 1433767) (lf 9150485866255372320796) (lf 7969876249829001691198) (lf 1433767)) (node (lf 58829040083011) (lf 1026940568519524406) (lf 58829040083011) (lf 58829040083011)) (node (lf 974947) (lf 630578719991365640) (lf 974947) (lf 974947))) (node (node (lf 1695903) (lf 116557561364534) (lf 7010483408616565243930) (lf 1695903)) (node (lf 11879702695) (lf 1144008871808253996) (lf 11879702695) (lf 11879702695)) (node (lf 14698569923) (lf 1117002666804314176) (lf 14698569923) (lf 14698569923)) (node (lf 3178761) (lf 7305658325498614562824) (lf 3178761) (lf 3178761))) (node (node (lf 1543675913) (lf 1008916276754251848) (lf 101165808025632) (lf 1543675913)) (node (lf 12819325099) (lf 1026919677798301748) (lf 12819325099) (lf 12819325099)) (node (lf 12913288357382577569822) (lf 9150566955237920948296) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3391803) (lf 6272559594774731063308) (lf 3391803) (lf 3391803))) (node (node (lf 10805829783) (lf 1144042956669141003) (lf 7231916403891613597738) (lf 10805829783)) (node (lf 112713432342723) (lf 9371954894725486215220) (lf 112713432342723) (lf 112713432342723)) (node (lf 130857051930790) (lf 131956025983066) (lf 130857051930790) (lf 130857051930790)) (node (lf 3162479) (lf 909828289194442764) (lf 3162479) (lf 3162479)))) (node (node (node (lf 106507) (lf 1053936880133685292) (lf 891794097059708948) (lf 106507)) (node (lf 101166882259080) (lf 125354795368476) (lf 891820483728162884) (lf 101166882259080)) (node (lf 8634058124478226456714) (lf 1144050653250650166) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 958549) (lf 8781316786604770230280) (lf 958549) (lf 958549))) (node (node (lf 11879456909) (lf 139647305891894) (lf 8781415875692177211418) (lf 11879456909)) (node (lf 11216124826914795126800) (lf 1144008871808335916) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 118761551708356) (lf 14630469696) (lf 118761551708356) (lf 118761551708356)) (node (lf 3277079) (lf 7305703361494888349704) (lf 3277079) (lf 3277079))) (node (node (lf 85231410240267290920763402) (lf 1117004867103031372) (lf 8191327234213792120864) (lf 85231410240267290920763402)) (node (lf 1564735) (lf 1008905279020466228) (lf 1564735) (lf 1564735)) (node (lf 53332689952801) (lf 8634031101774372962380) (lf 53332689952801) (lf 53332689952801)) (node (lf 3227975) (lf 6125012663782550487052) (lf 3227975) (lf 3227975))) (node (node (lf 53330676293661) (lf 9371720694350722990108) (lf 891806191687614506) (lf 53330676293661)) (node (lf 8412670172896167502018) (lf 1026922976333217846) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1630361895557480490) (lf 139654083887216) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3473785) (lf 972854491232206860) (lf 3473785) (lf 3473785)))))) (node (node (node (node (node (lf 548869) (lf 3375485) (lf 6272568606372032331796) (lf 548869)) (node (lf 88521290514576) (lf 7822230220953321111580) (lf 7231979457584931782704) (lf 88521290514576)) (node (lf 8412670172896167501956) (lf 112155286831158) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 130857656139978) (lf 8855464095949909688410) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 1269899) (lf 1144008871808172043) (lf 81370840432660) (lf 1269899)) (node (lf 58827831877675) (lf 8265123215508996046876) (lf 999906875724660804) (lf 58827831877675)) (node (lf 44535388921869) (lf 1026922976333267002) (lf 44535388921869) (lf 44535388921869)) (node (lf 8523800631) (lf 828744803935240200) (lf 8523800631) (lf 8523800631))) (node (node (lf 1204243) (lf 918836587893719098) (lf 8191147086930162090010) (lf 1204243)) (node (lf 16174686353) (lf 8412616112101741101100) (lf 16174686353) (lf 16174686353)) (node (lf 1777753) (lf 16643981376) (lf 1777753) (lf 1777753)) (node (lf 3244315) (lf 8781442887394336833544) (lf 3244315) (lf 3244315))) (node (node (lf 120407060603027) (lf 1026937272601968724) (lf 6494019616045590200356) (lf 120407060603027)) (node (lf 69823350956087) (lf 1144013269854847028) (lf 69823350956087) (lf 69823350956087)) (node (lf 12986944728738332016672) (lf 125358016593996) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3342667) (lf 7453178237092054122508) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1335435) (lf 136348770959367) (lf 7969687075554907602964) (lf 1335435)) (node (lf 15235080355) (lf 1008892084880850972) (lf 972874283515314224) (lf 15235080355)) (node (lf 57729796874311) (lf 1053952271081603126) (lf 57729796874311) (lf 57729796874311)) (node (lf 16175194287) (lf 9150666049822886068324) (lf 16175194287) (lf 16175194287))) (node (node (lf 112711552835717) (lf 12080021515) (lf 720658410730946582) (lf 112711552835717)) (node (lf 26941055131685) (lf 9150666010240467468316) (lf 122052770775120) (lf 26941055131685)) (node (lf 6376005711) (lf 9371864826031473524794) (lf 6376005711) (lf 6376005711)) (node (lf 69826438225983) (lf 7305604282303086018568) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 29139004465171) (lf 109960223064128) (lf 828752502127362080) (lf 29139004465171)) (node (lf 11363716796102272647188) (lf 119858310889516) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 123159866671304) (lf 1144042956669141056) (lf 123159866671304) (lf 123159866671304)) (node (lf 3326247) (lf 7305793433487435923464) (lf 3326247) (lf 3326247))) (node (node (lf 10477894764999764770828) (lf 16644104312) (lf 7969849213937586257956) (lf 10477894764999764770828)) (node (lf 1441187619047604256) (lf 8633995059783214399540) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1925347) (lf 9372062994310682837068) (lf 1925347) (lf 1925347)) (node (lf 3490139) (lf 720652913172807692) (lf 3490139) (lf 3490139)))) (node (node (node (lf 9463472261) (lf 1008892087766876188) (lf 7231862348601457147924) (lf 9463472261)) (node (lf 12148056197) (lf 1053928081825726492) (lf 972888582535184458) (lf 12148056197)) (node (lf 110514274869385) (lf 1080980466318344246) (lf 110514274869385) (lf 110514274869385)) (node (lf 1657386792662138960) (lf 5460866824533992112136) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 1187975) (lf 102258474139659) (lf 855766399552307222) (lf 1187975)) (node (lf 3288719403) (lf 94562295398444) (lf 3288719403) (lf 3288719403)) (node (lf 62128917192781) (lf 9150639005135377612858) (lf 62128917192781) (lf 62128917192781)) (node (lf 3252619) (lf 6493992579054663139336) (lf 3252619) (lf 3252619))) (node (node (lf 7822230220957683957892) (lf 131948912050187) (lf 765699902952259616) (lf 7822230220957683957892)) (node (lf 11437512780695877238806) (lf 9371999926323713490988) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 122060489244826) (lf 119860189937736) (lf 122060489244826) (lf 122060489244826)) (node (lf 3375413) (lf 999873890375827464) (lf 3375413) (lf 3375413))) (node (node (lf 2214846491) (lf 1053965467436007520) (lf 909828290939273254) (lf 2214846491)) (node (lf 8338874188302428700867) (lf 131953475846196) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 125909249589412) (lf 8634103163766457532500) (lf 125909249589412) (lf 125909249589412)) (node (lf 3539301) (lf 765688907835981836) (lf 3539301) (lf 3539301)))) (node (node (node (lf 1122439) (lf 900814488306286603) (lf 999900282278887444) (lf 1122439)) (node (lf 11879637129) (lf 9150503880653881835548) (lf 8191246185913173721150) (lf 11879637129)) (node (lf 113813212455107) (lf 1053965465221333046) (lf 113813212455107) (lf 113813212455107)) (node (lf 679987) (lf 5682263782215928414216) (lf 679987) (lf 679987))) (node (node (lf 2214731789) (lf 123154362794038) (lf 7969714100451206758426) (lf 2214731789)) (node (lf 16040452267) (lf 8855274919476792344620) (lf 16040452267) (lf 16040452267)) (node (lf 46734814781461) (lf 1053954470104891456) (lf 46734814781461) (lf 46734814781461)) (node (lf 3195149) (lf 828755799051681800) (lf 3195149) (lf 3195149))) (node (node (lf 2214764553) (lf 1080973871060746312) (lf 7305793446681575456800) (lf 2214764553)) (node (lf 105015911276699) (lf 7379535397975390371892) (lf 105015911276699) (lf 105015911276699)) (node (lf 140202833862815) (lf 9371954905720602493000) (lf 140202833862815) (lf 140202833862815)) (node (lf 3244351) (lf 7305577262904345001996) (lf 3244351) (lf 3244351))) (node (node (lf 14966579355) (lf 774704901438930972) (lf 101166479114282) (lf 14966579355)) (node (lf 125908377182403) (lf 9150639001836842729524) (lf 125908377182403) (lf 125908377182403)) (node (lf 62129454227529) (lf 131956428636256) (lf 62129454227529) (lf 62129454227529)) (node (lf 3408241) (lf 7305766414088694906892) (lf 3408241) (lf 3408241))))) (node (node (node (node (lf 286739) (lf 3473789) (lf 7453160227091591118868) (lf 286739)) (node (lf 123156108132496) (lf 8412526031313100505116) (lf 8191210149419573297200) (lf 123156108132496)) (node (lf 1468216364308684806) (lf 123151745286198) (lf 1468216364308684806) (lf 1468216364308684806)) (node (lf 1071985919098699946) (lf 9372063002007264231514) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 42333143965709) (lf 98965375074356) (lf 1071938082557460500) (lf 42333143965709)) (node (lf 90068884478223274941366282) (lf 9150566931048665137180) (lf 1071964470836527172) (lf 90068884478223274941366282)) (node (lf 1495239061920104460) (lf 7527172404258653405242) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 2039929) (lf 675614716265152520) (lf 2039929) (lf 2039929))) (node (node (lf 10134659219) (lf 12483387450) (lf 7453340374375221149722) (lf 10134659219)) (node (lf 3959857203) (lf 7822338316140471222316) (lf 3959857203) (lf 3959857203)) (node (lf 66526426865737) (lf 1080983764853276736) (lf 66526426865737) (lf 66526426865737)) (node (lf 3391773) (lf 101164197216264) (lf 3391773) (lf 3391773))) (node (node (lf 120409073901723) (lf 14630838362) (lf 7453250307880231714852) (lf 120409073901723)) (node (lf 96114251522628260181950494) (lf 8043681235024925491252) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 123709958062240) (lf 9150566957436944203852) (lf 123709958062240) (lf 123709958062240)) (node (lf 3244369) (lf 693631315408535564) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1597603) (lf 85771235541020) (lf 6272613642368306118676) (lf 1597603)) (node (lf 1351717) (lf 1116978477548355612) (lf 909831590682116158) (lf 1351717)) (node (lf 57729259986953) (lf 954875276826345526) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040943823) (lf 9372063010803357253738) (lf 16040943823) (lf 16040943823))) (node (node (lf 7527046286980976582794) (lf 1008905281637974068) (lf 828753600967917590) (lf 7527046286980976582794)) (node (lf 1351106279510458404) (lf 810742495222071340) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 7449731147) (lf 8855392020763685584954) (lf 7449731147) (lf 7449731147)) (node (lf 1720444884026638398) (lf 693629116385280008) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 5704687637) (lf 116557292929088) (lf 738678306798600224) (lf 5704687637)) (node (lf 101716973740181) (lf 131952938975276) (lf 101716973740181) (lf 101716973740181)) (node (lf 1117015867454554312) (lf 7822338331533634011208) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3309867) (lf 8191237149027105013768) (lf 3309867) (lf 3309867))) (node (node (lf 1279039888305586188) (lf 17046683659) (lf 882795692287361060) (lf 1279039888305586188)) (node (lf 5033730115) (lf 116560312827956) (lf 5033730115) (lf 5033730115)) (node (lf 15772442787) (lf 128657088397396) (lf 15772442787) (lf 15772442787)) (node (lf 3318163) (lf 7305649320498383061004) (lf 3318163) (lf 3318163)))) (node (node (node (lf 10000375941) (lf 1080949681804935196) (lf 8191093040436098662420) (lf 10000375941)) (node (lf 1368103) (lf 7822320292945868685340) (lf 999917876880851032) (lf 1368103)) (node (lf 110514207752328) (lf 15033172022) (lf 110514207752328) (lf 110514207752328)) (node (lf 1974510) (lf 6051162634893771505672) (lf 1974510) (lf 1974510))) (node (node (lf 1302667) (lf 9328656438) (lf 891795194960723990) (lf 1302667)) (node (lf 3154468903) (lf 11543167020) (lf 3154468903) (lf 3154468903)) (node (lf 101553901350691461298454544) (lf 918844280247222336) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 3326211) (lf 8191093033839028895752) (lf 3326211) (lf 3326211))) (node (node (lf 3691241495) (lf 139647305891904) (lf 792721500716531744) (lf 3691241495)) (node (lf 1531963) (lf 837768490630168628) (lf 1531963) (lf 1531963)) (node (lf 53332690034767) (lf 131954818023496) (lf 53332690034767) (lf 53332690034767)) (node (lf 3506485) (lf 999873891047030792) (lf 3506485) (lf 3506485))) (node (node (lf 2080595991) (lf 1144037459110920203) (lf 7969849215037097885734) (lf 2080595991)) (node (lf 55530505183301) (lf 8855419039062914973748) (lf 55530505183301) (lf 55530505183301)) (node (lf 15235342503) (lf 9150639019429028773972) (lf 15235342503) (lf 15235342503)) (node (lf 3309929) (lf 7231916387398939181068) (lf 3309929) (lf 3309929)))) (node (node (node (lf 1122313) (lf 11543085067) (lf 8191210134026410508308) (lf 1122313)) (node (lf 12416491657) (lf 8412670146501176623132) (lf 972881979022901310) (lf 12416491657)) (node (lf 129206375243971) (lf 1053967664244621366) (lf 129206375243971) (lf 129206375243971)) (node (lf 2023603) (lf 7231790284410349322248) (lf 2023603) (lf 2023603))) (node (node (lf 3288473609) (lf 125353654517814) (lf 7231871359099246788634) (lf 3288473609)) (node (lf 1450033) (lf 954857684640202796) (lf 1450033) (lf 1450033)) (node (lf 102762974708232082422267924) (lf 981901273039798336) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 3162383) (lf 7453250292487068925960) (lf 3162383) (lf 3162383))) (node (node (lf 1261056276323024916) (lf 13691347020) (lf 891800692518862880) (lf 1261056276323024916)) (node (lf 1532085) (lf 9150422829054728552500) (lf 1532085) (lf 1532085)) (node (lf 1144037465621479582) (lf 9371972920119112007752) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3440961) (lf 8191020978444014092300) (lf 3440961) (lf 3440961))) (node (node (lf 8191210140627843104918) (lf 7822194192156302082076) (lf 855777393057972266) (lf 8191210140627843104918)) (node (lf 125908377215173) (lf 9372062981116543303732) (lf 125908377215173) (lf 125908377215173)) (node (lf 1621361843598295112) (lf 131956697071716) (lf 1621361843598295112) (lf 1621361843598295112)) (node (lf 3359091) (lf 855760901994168332) (lf 3359091) (lf 3359091))))) (node (node (node (node (lf 1138821) (lf 3383707) (lf 675621314945531924) (lf 1138821)) (node (lf 2885984291) (lf 9371756723147742019612) (lf 882802290967740464) (lf 2885984291)) (node (lf 13893165251) (lf 136347495432246) (lf 13893165251) (lf 13893165251)) (node (lf 13503521126143666798638) (lf 9150639026026098540640) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 81000833945388945089052676) (lf 98965375156276) (lf 6125039690877872898070) (lf 81000833945388945089052676)) (node (lf 129204361715875) (lf 9150593952646429409308) (lf 108858631127110) (lf 129204361715875)) (node (lf 13758972100) (lf 8265042167208377647162) (lf 13758972100) (lf 13758972100)) (node (lf 1693419988264583256) (lf 5903651732698609958920) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 10403111059) (lf 1053944576715079738) (lf 882790196339834906) (lf 10403111059)) (node (lf 12148170915) (lf 9150503889449974857772) (lf 12148170915) (lf 12148170915)) (node (lf 6510288969) (lf 1080987063388209216) (lf 6510288969) (lf 6510288969)) (node (lf 3277089) (lf 1071957875511640072) (lf 3277089) (lf 3277089))) (node (node (lf 8043618172539944263818) (lf 15033524320) (lf 7231916400593078714404) (lf 8043618172539944263818)) (node (lf 139650796044462) (lf 8855337974269622157364) (lf 139650796044462) (lf 139650796044462)) (node (lf 1859683) (lf 9150593979034708475980) (lf 1859683) (lf 1859683)) (node (lf 3391829) (lf 6493974566855176880140) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1409359877) (lf 900805696709787676) (lf 7305631310497920057364) (lf 1409359877)) (node (lf 55528894275589) (lf 9150422815860589019164) (lf 104465953521726) (lf 55528894275589)) (node (lf 57730333745221) (lf 1080976068271767606) (lf 57730333745221) (lf 57730333745221)) (node (lf 17114718415) (lf 101165808132128) (lf 17114718415) (lf 17114718415))) (node (node (lf 647185) (lf 1053941275965161483) (lf 7453250300183650320406) (lf 647185)) (node (lf 97318390292645) (lf 98967589650476) (lf 97318390292645) (lf 97318390292645)) (node (lf 13893198023) (lf 125356808634426) (lf 13893198023) (lf 13893198023)) (node (lf 140204243271870) (lf 7231844327605877866504) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 117110136283283) (lf 1138752) (lf 7305658338692754096160) (lf 117110136283283)) (node (lf 12416622741) (lf 8412724198492798189612) (lf 12416622741) (lf 12416622741)) (node (lf 1558297154224275482) (lf 9150503904843137646664) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3440941) (lf 7969885227341442498568) (lf 3440941) (lf 3440941))) (node (node (lf 86322065875085) (lf 1026940571136852058) (lf 891802893152731172) (lf 86322065875085)) (node (lf 13624713411) (lf 8634031088580233429044) (lf 13624713411) (lf 13624713411)) (node (lf 13134604255219359170628) (lf 8634058127770183745620) (lf 13134604255219359170628) (lf 13134604255219359170628)) (node (lf 3490145) (lf 6272640659568023879692) (lf 3490145) (lf 3490145)))) (node (node (node (lf 13221666949) (lf 810742494416699403) (lf 7453250299084138692628) (lf 13221666949)) (node (lf 1324087980348203014) (lf 8412616103305648078876) (lf 7305793463174249873470) (lf 1324087980348203014)) (node (lf 50033081294923) (lf 16643981366) (lf 50033081294923) (lf 50033081294923)) (node (lf 1974448) (lf 7010393326728413020168) (lf 1974448) (lf 1974448))) (node (node (lf 1433735) (lf 109960491499574) (lf 8191327228716233981974) (lf 1433735)) (node (lf 7449468967) (lf 1053936877918666796) (lf 7449468967) (lf 7449468967)) (node (lf 14698586323) (lf 1008916274136809536) (lf 14698586323) (lf 14698586323)) (node (lf 3514795) (lf 6494001586253917896712) (lf 3514795) (lf 3514795))) (node (node (lf 10134634630) (lf 13422878792) (lf 882806692772347936) (lf 10134634630)) (node (lf 1414164371814629402) (lf 954862082686631988) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 12913153249393756454942) (lf 8412697192288196706376) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3424567) (lf 5903624713299868942348) (lf 3424567) (lf 3424567))) (node (node (lf 6375596055) (lf 1080992560946429963) (lf 91266445082662) (lf 6375596055)) (node (lf 55530505150469) (lf 8634085131775761973300) (lf 55530505150469) (lf 55530505150469)) (node (lf 16577519783) (lf 9372062998708729348180) (lf 16577519783) (lf 16577519783)) (node (lf 3441003) (lf 792710507210866700) (lf 3441003) (lf 3441003)))) (node (node (node (lf 13490069641) (lf 1008900880973791243) (lf 882786896194338836) (lf 13490069641)) (node (lf 96768164659336) (lf 9371900838335818137628) (lf 999903577860980798) (lf 96768164659336)) (node (lf 129207314768067) (lf 1144042956669141046) (lf 129207314768067) (lf 129207314768067)) (node (lf 135255098540210) (lf 7969660047360073564168) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 5436219409) (lf 136348770959414) (lf 7453250302382673575962) (lf 5436219409)) (node (lf 62126769446957) (lf 1053936877918748716) (lf 62126769446957) (lf 62126769446957)) (node (lf 119311307530389) (lf 1080980466318344256) (lf 119311307530389) (lf 119311307530389)) (node (lf 3293455) (lf 8781415865796572561416) (lf 3293455) (lf 3293455))) (node (node (lf 50031738724379) (lf 1053954472319729740) (lf 909815091028377632) (lf 50031738724379)) (node (lf 1482909) (lf 954862082686713908) (lf 1482909) (lf 1482909)) (node (lf 1843297) (lf 9372026963314640552008) (lf 1843297) (lf 1843297)) (node (lf 3195205) (lf 6272568601973985820684) (lf 3195205) (lf 3195205))) (node (node (lf 4362346525) (lf 8633850931400998748188) (lf 7305793452179133595690) (lf 4362346525)) (node (lf 117111747289221) (lf 12482723894) (lf 117111747289221) (lf 117111747289221)) (node (lf 1630363545429098570) (lf 136355146301546) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3408249) (lf 891789697402585100) (lf 3408249) (lf 3408249))))) (node (node (node (node (lf 1204359) (lf 3506559) (lf 7231817312605183361044) (lf 1204359)) (node (lf 12013838499) (lf 918820090991263772) (lf 891809490222497840) (lf 12013838499)) (node (lf 48933166964805) (lf 13422362678) (lf 48933166964805) (lf 48933166964805)) (node (lf 132507192090831) (lf 9372063005305799114848) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 112709673787525) (lf 918833289358835764) (lf 7453205264187376533526) (lf 112709673787525)) (node (lf 8633913991695816810634) (lf 9150611967044938924060) (lf 8781650087062056714310) (lf 8633913991695816810634)) (node (lf 13758922892) (lf 9150485882748046737466) (lf 13758922892) (lf 13758922892)) (node (lf 16712122552) (lf 6493947543058389352456) (lf 16712122552) (lf 16712122552))) (node (node (lf 14161240211) (lf 1116994970222804999) (lf 1071941381092147226) (lf 14161240211)) (node (lf 837768498751226002) (lf 8634031084182186917932) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 136904298930389) (lf 1080989262411497536) (lf 136904298930389) (lf 136904298930389)) (node (lf 3211559) (lf 855758701360300040) (lf 3211559) (lf 3211559))) (node (node (lf 18143888236565) (lf 16107233392) (lf 8191147092427720228900) (lf 18143888236565)) (node (lf 1144019321196232862) (lf 112162266251316) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 1876195) (lf 9371972922318135263308) (lf 1876195) (lf 1876195)) (node (lf 3539285) (lf 7453205258689818394636) (lf 3539285) (lf 3539285)))) (node (node (node (lf 2483134469) (lf 10470088732) (lf 8191075026037589147668) (lf 2483134469)) (node (lf 15369281699) (lf 10469507100) (lf 108863999836230) (lf 15369281699)) (node (lf 48933703852041) (lf 981901273039798326) (lf 48933703852041) (lf 48933703852041)) (node (lf 62129856913489) (lf 855780694075883568) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 647199) (lf 1080962875944468532) (lf 909828289865531414) (lf 647199)) (node (lf 97318390243469) (lf 8633886968994110799916) (lf 97318390243469) (lf 97318390243469)) (node (lf 16040714439) (lf 9371954898024021098554) (lf 16040714439) (lf 16040714439)) (node (lf 3162371) (lf 7969714090555602108424) (lf 3162371) (lf 3162371))) (node (node (lf 810733704834072708) (lf 125351036977163) (lf 747685506053357600) (lf 810733704834072708)) (node (lf 34638307581975) (lf 9371954890327439704108) (lf 34638307581975) (lf 34638307581975)) (node (lf 122610245066907) (lf 8634031099575349706824) (lf 122610245066907) (lf 122610245066907)) (node (lf 3211569) (lf 909801896888844296) (lf 3211569) (lf 3211569))) (node (node (lf 10805813389) (lf 1080983766665396314) (lf 6494019617145101828134) (lf 10805813389)) (node (lf 14161600707) (lf 119858847760436) (lf 14161600707) (lf 14161600707)) (node (lf 125909316706469) (lf 8412724220483030745172) (lf 125909316706469) (lf 125909316706469)) (node (lf 3391845) (lf 6494019602851450667020) (lf 3391845) (lf 3391845)))) (node (node (node (lf 73735) (lf 837764092583575563) (lf 792714905257377812) (lf 73735)) (node (lf 11879637157) (lf 7822338307344378200092) (lf 8191237178713918963774) (lf 11879637157)) (node (lf 58829979623499) (lf 1080983764853276726) (lf 58829979623499) (lf 58829979623499)) (node (lf 974931) (lf 8190984947447971807240) (lf 974931) (lf 974931))) (node (node (lf 1695919) (lf 442375) (lf 7231844337501482516506) (lf 1695919)) (node (lf 12819243183) (lf 837764092986343468) (lf 12819243183) (lf 12819243183)) (node (lf 14698569875) (lf 1144024264971190336) (lf 14698569875) (lf 14698569875)) (node (lf 3227913) (lf 7453232278088559411208) (lf 3227913) (lf 3227913))) (node (node (lf 5972877333) (lf 1026930672914726919) (lf 7453340377673756033056) (lf 5972877333)) (node (lf 12819325083) (lf 1080962874132054068) (lf 12819325083) (lf 12819325083)) (node (lf 123710025195727) (lf 8412724213885960978504) (lf 123710025195727) (lf 123710025195727)) (node (lf 3440955) (lf 6493920523659648335884) (lf 3440955) (lf 3440955))) (node (node (lf 12819112095) (lf 1117024658312331376) (lf 7305703380186586021930) (lf 12819112095)) (node (lf 117111478853827) (lf 8634103146174271488052) (lf 117111478853827) (lf 117111478853827)) (node (lf 135255098441894) (lf 136354072559706) (lf 135255098441894) (lf 135255098441894)) (node (lf 3244399) (lf 101164465651724) (lf 3244399) (lf 3244399)))) (node (node (node (lf 221195) (lf 1080958476085460999) (lf 909808493958610964) (lf 221195)) (node (lf 1400875) (lf 128653330300956) (lf 891820485338775620) (lf 1400875)) (node (lf 8634058123378647646346) (lf 900822184887844922) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 958517) (lf 5682272789415183171592) (lf 958517) (lf 958517))) (node (node (lf 10805715081) (lf 102258876825611) (lf 7010555466210603302938) (lf 10805715081)) (node (lf 11216124835161333678096) (lf 7822320301741961707564) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 118761551708308) (lf 15033172032) (lf 118761551708308) (lf 118761551708308)) (node (lf 3293463) (lf 7453277314084833198088) (lf 3293463) (lf 3293463))) (node (node (lf 85232590831888008332066826) (lf 14228185172) (lf 972865487422292000) (lf 85232590831888008332066826)) (node (lf 35738356244535) (lf 1026919677798383668) (lf 35738356244535) (lf 35738356244535)) (node (lf 53332287299617) (lf 9150539935839179931724) (lf 53332287299617) (lf 53332287299617)) (node (lf 3260743) (lf 6272586616372495335436) (lf 3260743) (lf 3260743))) (node (node (lf 6510092321) (lf 810733698457960476) (lf 855785096081817648) (lf 6510092321)) (node (lf 7822338331541218279556) (lf 1080966172666970166) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 131407411962059) (lf 139654620758136) (lf 131407411962059) (lf 131407411962059)) (node (lf 3506553) (lf 76972793921548) (lf 3506553) (lf 3506553)))))))
set_option maxRecDepth 524288 in
private def p35139 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x162c390c1e10ae50e3e30e86ba84a30b540e8835104a20e3c39087f30ecd471e33686b8a17f471c19f90be8f0f1da43c353f980fa03a4156803f01294fde088803082a707740a9538b83ba0382968c42727151bd604492d084a7018c12940c38dea030a9fac063067e4dd2392c72501314fce50c838714654fc618080e0a7df1de436e47ed8fda4fb63ba877307514fae382877aa6eb4dd406153e9859e09429f3c77b0f0b20143c253e581120b6c070447d811611f2377c05f01861bbc40186dd00e200149b04481811612029f1c06b05ba03829efc1d100fe4f7a9f0c4c10ae94f7e086833f26ed4f5e9eb8480a7bb03bc25586c6881b128c02f83b108194f6e02f840d885210329ecc78d09994f5e01180e0a7ab03f432b46f98df2030a9e9c0c30dde200c36e8070a7a317d423246c7885e017c36353cf86a64b4a9e6c6ef01854f2e56f8afd071a2b1a9b0d36104a51fc640587f10cd14bce02a92f2932b15f44ca53c987420bfa9e3c57d099d4dd69ba8256a6d7004c061936b0d851cbe3d7872ea78b0b8431d53c380d207ac0aa47838ed21e0a392c72501851bc637880c2a6db0d44061936d02f94b8e06184cf25c61bba9e0c2e10c9d4efe9dc83a8851b0d4414653bd81020a3299ec67926794eee1c283a2a72320643aec80b0eb91bb639787af0dd90afe04280fd057e4e429dcc7f90edd4ede9da8bb7025628429dac129025e29c29d9c69510131a8c3fb880b10114e7633f939ca67b1a0c34a47a390161e8a3add33d0eb51fe63fd87f88def1bdc061479790161e5a9d8c67f02b60c929d7c30f06494eb61d1876b8ed61d6a9d5c30f064719fc19152b1a5621a8a9d4c315071a0d5a0ddc0fb03754e9e33c830f06ae1d6c40b87f50d294e96177827a8d9b03e4366535d8192033c9ae53a380d207a40a953a181fe081a9cec30f27391ca64018728a73f1fcc39046df8fe61b7a9bbc06101864ddc0a8539d8646089c1ab539b902e1d6a9ccc72b26f20bf29cbc04926051b9e40286e68e7b1cf417e52d38cd21a8c96987eea72b205435653538cf24d4a9c9d2f90b714e4602880a8a70b02040318219270a0a3c38f938f900a1caa9bad3750e414e360319384a6e7071c0d0877d8186025c392c6ef10061b9238ec0e9055a0bf2366c085008e02a2360c71d0e4a1b0436686dd0f024dca379c6f301851b1e06186ef0de61b0436386dd0efa4dce9b98070a717030c20686f327131fcc3be53878e4a1ebc3c053858432094a9c1c1e9270301a40ac537f876210429bec0e1004a05529bdc6e726f3201439f46fb8fe61bea9bbc6fb26eb1fcc37947458d9a1d129b9c007081906ee04281bb26b91c263f08708a6d34da438e537190061c72382c8050e091de64018778a6df030c9b6c70526d720143784197810e065a37ec6fd0fc21c8a9b4c8030db94d7e044935ea5eb022c97a53678d9a1c929b2c5990bee1b6e36d87d2a6c720643eac80b0fa94d8639280c30d9a1bda9afc2e5053d094610c82508e7b030c39e88030ddd4d7602780a88fd3192436ac6d50fd14d6e40a86aa8337021c0cd5359897a15d2960c68325810e6625e858c872f0e6406d8396a667188c35b475987d213f236cc6d90eb1089e999875a844b08941138676a6af4d142c053558a421a729a9c81525b54d46050849ea69f0f2424f534d82ee06a296dc6830d591b46368880925b54d2e3fb874990161d22369c7f90da61dbc1d1534985de0e8a9a3c0df0ae5205640a86db8db6201e40386a2a68b4ca43d95343843e00c23b5c6db0ed51b5e3db86d70ee20e929a0c6870d594cfe0ff83a4a67b1b6c3b583a4a6771dac3a9c8170ea51e663cc86d3101b203435153398f2e202c3d9533783fa0e923a5c74b074a1b4c3b75335902a4cce40b8746a6630c94110c6a304421d2a997c1fd265b0e94995c76d26531b4440486a28d2f19e434b53278ff61e623d0c7a1102e1c32992c6890d6d4c8e08f811d0ced1c0e36b8702a643205c3d0531f8e224c763fd874aa63708ac173829ca6330b9414d531785c60a7298ac3f5092d4c4e28f869c8f6b1fe43fd87b4a6231a1c1c38342a61f006401683fe8573087415c829aa5c30ef4970530d811612dc1de8480a6174c2c7a284271e6d4c2e9828f4908563cd2984c2fd0e3a200c39e5307819203342b65305887a109479d441980da1062981c06701fe01e2980c77f25ff1f8437e52fd81a6036401852fb8cf616f497cc6a30f8208863fd880c843f087c1108676a5ef01b425b8418a5eb12e424052f3867204fa978c68b0d394bbe327865705c24bb626080e0a5d707842b652e98aa21612973c0ff00ce112c03c47a990061ea2108c0c701aa0832105c2110192082a350c5230d414b960818308a5c7200c3c652e1811612dc23c456f849217222b5c56f01ba15aa96fc6a307462024405876ca5632034369874b10121b443fb92b0a5bb1a1428c8696a5b719e435152d988be4b5e29a92d58d461e84969c817100d4b46173829ea59f088c14d52cd88be17ea965c6790d2a16e4964c7f70f7f202c3df52c7855e4b1635187390fd6203a961c45f0a754b0634a92bf8d564af63fa92bb902e205295cc11f03294ade33c86850d2d4ad626c84db00614ace33c92b18d2e198419152af862a0dfc1aa52ad983e145462752ab85ee0aba349c6790d25) (ReplayFast.packedGroup 6 0x1702a7cc67f100d53de33885c0a9eb0e14351876506b153ce26b8758a9e3135c27e54ef8e2a06b2a76c67d29d71e6427647d78b6e1f043eb54e98f3213caa73c3270cca16ea203c67f0d9d0ff61fe801d080d5396029849529c70edc1ff54e18d3a19ac2e154df861a53763a88322a9b7135c27f54d9a6c21242a6bc6d10fee52e2a6ac7970f7e16dc33184eaa9a7135c28154d1870a0d62a67c07d0102526aa66c3ef0a09527e341949ea9970c341c38344a9931b3c3ec85fca98f08fc01847338fa61ccaa62c3f50b8d1d7e3af931d275d530e283858ca983168430354bf879213f2a5ec1890a8d52ee2d28030a9731a0c34b54b78ff213b432f8696a96b07fc2c454b38cba16daa56d4ad064952c609c8502a95f16942d18030a95b198434b54aba69e13aaa54c4d70a89529ea5185908c5718ac07054a5a7720e92a51c20504060382a50c103040d527e2838696a93b07c42c8549b85ee0ac2a4cc7390ec1525e09981aca92b0fbc27e549386fa0e92386d39b0e19524614a8608a91f1c54351548d8b42170aa45c67f100e0c3c9cd835aa913202434954878c3a193aa42c30f06b5520e10e829ca903020c03e848ea8ef020c0409476a8ff1a04a3ec8090d2d123e263848ea8f701fc03e947983fa06aaa3bc5990bf914ee26a853aa8eb018c3c0938926ce1bcc0058252a8e7021407d80e0a8e30ed422284188157014c055511188fa12041db849ea12b42540e79470a12b425484981d7222142560ea81d103b24252a38c1d303a243127eac0f101ca03bc7ea546f876210bca36c40b27df4fbc03852b9897a076c95c853f040a15b2980c0610fd64c040a8546b807603bca34c43b00e1519e2d386068e4b03a424480410e49054e08b8152a57314fc95c54658b4e18eaa31c63f0c2d518633b821f0062168c126545f8222076c0d88192a8bb064c0cb811f0a894e6615382172731516e0ef820ea85750ac31d54018b5e5002a2cc5310ad9515e2e585d10ced50de0e99436a8ab0f041df8676a6db0204168936ca8a74da412950bfa17e48baa28c3730729513e977858ca89b135429a544b84420c9aa24d33b0745511e31986b4a88b16842e0538b80d24e2a8afc1d1038e457aa21c0db040d51060f68394a87f0d440e8817ca5db07b4976543d8c7650ee2d3860ca873187c07054378962204aa1ac155005a1062a19d375080550c61298011081550be16486410c2d4bb617692eca85b1684306542b8b4e177aa14c3b5284f12f420c5425861e0d52a11c3230e9250863b683a2a83f4e6c403541d876a1062a0dc02f08015066003840aa6130b24320930904a54f663dc93d8a82f00ac12654158d660e72a09c19d027d504606480cb07294f7e9ef8394a81f0884191540d8d6615d2a05c21f0499502636f8070a2db12948b653df85da1ad29eec0df07294f6e1f48496a7330b1c9cc828e8f1b1e3426553d180a203ec16093cd837e02a29e4c6b305da0e729e3c1bf040d4e9e97c85baa70f4c8429a538586864ca43aa537f8ee60e929bac3bb077219da9b9c7530e8d4d863c587eea60b1c8c97f8150902f095c9c3840a8e4b01f4392481380c64d82408c06326e9203e34293a681cf039c9b9480b81064f72360c0650d8109460318250851b02041464805894e4f1a401c2cb27911fee04193d08fe70b549ef47eb895a4dfa3f2c4a527b51f8e16793848fc310fc982407180be01c22ddc67b0b7505f603f817c813301f404c428f81020a3a0bfc07f02fd060603f8180812b01f404a440b80ca102a208c0650821103e032840e84ab018c12a425980c6096212bc06304ad0546030815088c7020c231409780fa025a04dc07d01351f76263848c864f19fc19343258cfe0c92194c67f065113be33e84ee89e719f427944f18cfa13c2276c67d09d9119604184648d2b19e434a46998cf21a62275c67d09d516f633d85bc8b6f19ec2db45b98cf616e23abc7fb0ead1f063fd87c08e6b202c39a470f90161c3a362c7f30d891f363f987cc8e371fcc38d47b990064f3235fc8030d7d1dd640187dc8ee71dd43b947658eea1d923a8c7750ea11cee3ba873a8e2b1dd438a47b78f721eda3d3c7b90f4d1e763dc879c8f171ee43c547138f721c4a3ecc7eb0fb11e263f587888f871fac3e14669902e19a23e9c8170fa51da63b487e48fa31da43e847b18ed21ec23c9c7690f251ebe3d787e28f9f1ebc3e747ad8fc21eb238bc7e10e2d1b0e40286c28eef20143bb4719900a1c62351c8130d451fbe40886a28d9f203c35146698fde19a2009c6cf00251b2e36580128d931b2400946c58d8a004a361c6c300251afe35f8012a7d3018c9f453af8cfe4ebaa03c1df274150163459354a637022498d531781124c5a98cc08926310ae604482b888f3022c23c40b1810a02c2056c085015911ee045847a88ff022c23f42a381120a8a14dc08905350a76044829c853f022414f52cf81124b3a150c089054101e603380788157021405540a9810a02a2057c085015d05560348154a573021c95c4195810e06520c9c087032506660438198a5ef0ef497b52e7809a4b9aa01ce730346396aa00c5ad00614ffe087815780d2055a9fec2b30e9a1ce63f5873882a701a40a953fba7f606840cf8f68a7f73e7c0d19038a6f30b2c07983a105f5056603481dd02b11cae9bc872a8ecf)) (q (ReplayFast.packedGroup 6 0x45ce03490d100ce3aca89ec01f002a43660a0837702894346868816102ce4022868d03102ba4262858d30504b14056747815b1ce9261606a80c7041e26140338f47202a01b40b0918122e610bc4ab502d81aa031c107501580da01a486c90d1214a10bcb0549858b0e036406a80c70a4215ccad48985041e44f24c2c0d501b215cc4c280d700d2007c00a839d1142580c8588167205a4052b01c06900ce3a4c19f8f22a27b01a40338ec1214a42c606a80c7003e00540ae8161041e40fc816c34b0289261606a80c700d601a40338ee121620584107913c925f0e1c9a088e78746232e3b988208b0f581c2c348a191ce07fc46545878b0e0354063820f0f77019c75e45878a0e56ac1a586892c065834816806b00ce22844c288db125e161c18687b30f761d243b98323075208bc1778276a05b007c00a814501aa031c107806d00d6229409785e1200b19f40358069207e401481686b320660cfcad288e6ac1b007c00a95ab0696580c0a280692c11582e4ae81ff124d58260b081672021580e2909602ac0f264c0ff8932ac0b01b403586230bc1580e06a80c7041e5814b018956ac0b01a486a816122f1580e06a80c7041e01b4034842f219e05848b75601aaca4ebaaffc06d00d657f62cf85deabf7180c30285d8abf30b2440955f78d82094aafac6710cea08b220fc3ad083e102aaf9c21528130b5c12944cb899650243c755f1808e03e403c55ef8b4e183a385c0dd019a083a375c62f0b4e176229fc3b708f105f629f819a80070d4415486eb02fa000c00795108dd71c2c384872f0dd60a340028094abdb14cc0c05511858e5442af5c1cf021a0542af4c06103ae1bdaaf3c3c50ced579608d8154abc707540a85583ab06185aaf0d4a50d31577e25d85ff078a11ea3b1c68518a914de29b8762abbb1f4c3a355db88aa17da41dc83b025204bc537483b941e04ac5da482babb620ac097883aabb704ac09488a0a6fb01a49be45378f4e14daaecc6890d39575e31195d58d1a1ad2a73c5210eb113be1e894e709de198c33385bb2b1e0c92a73c79b0f3e1f0c3a894e6aba70f44ae8c5990b6d55a632f86612ad1573e1e785e90b6d57360ef950c8f4b15443d286630cbe17dc9b186a88f4b15443d29360ab971a0c34944e78cc6139c2dd55c988e21272ae3c59f0b8157163c587c4a9c7170c2e0805929c5570e04984938d9e1e2424947d78b321f5c2fb53618aa214d23eed3610fb95706050849aab7f0f841f98030ab7b0e1c1d255bb80a602c2a1dc08b011250eaadcc67f232956de2cc85b929bb53743e355b587d61262a29d45300e116162a68584ab6719e428a947ca6671a3499955b18d020df435b49978cfa0c541c6953a8c8f131432349919322265c2a889b0ab5f022c0438548ab5b0b3c3dc55ab8d121a7aad4c68b0d3d569e1d8936aa6af131c9ab55a5a68a160aad1c3d30b6d568633c947cab3f186c328559d8d2e54f43fb559b8492170aaccc6790a1651f2acbc3252b2b1d444008696ab27147427e55918b72563e3e1874cab1b0914161558b861a04a41925589861a0c92ac3c4af2b0b1864ac1c7af0ded560633c86a288b74c749d5445788ae116c9b554efa9de1a8aabfc2ab054e3f328cac22127553eb67d682a9232955f6045957b810a126aabcc5990b7155de04580870ac2152280dc089203655dc0d081a3205d55de80d808501123d740cf8f94a96f19e428587ef101a1e74a5b5575a31242ac19f9182aae7135427655638116021cab148a3aae604ac09488a2aae720b4097883caae3400c7a981a1200955be143845f231d55b62cc828708be17f2ab5c4d50a1a04bcab4c4ed2acf0c94ab2c7510f3d558e26b854aaac30b0c442555f8d9e1b54323435b850e0d6c2fc87d90ec11fa63f486ceaabb1b3c3e185b6a037021404480871efe436c0d2901aaab71f642fc5559871a253aaaac03528df12aca3746db8db617e2aa2c085010e3e667cc9544aa871a14aaa4f99aa8640cc0d18f98aa8b551486e5557a5aa14daaa3c7512a8d55561a286970db22002aa9c30f266155461bf932caa9f00940678154aa9b142ca8f554b834a067c7c447998f3213aaaa4c61d0ca5522633c9488aa8f200434a5545a03a06947c05543833e06847b1554183463e8aa9fc053015954f633f9328aa770a1c403939b06a954e6114822b0ced4f9e04082c70ded119625583b108224f9c23246bf80c6085435f50f1810612b43dc50efa1e21224877553785aa07643795535890a122c7f45533820654c60ef80e0aa5f040c0f080e0aa5b0b6c15b952b843a0a6aa94c04b00f1549e2cc85baaa4b0164a195523890e12147b255218cf2547e40492b6aa3b0bdc96f551b8daa1ff2a8cd4a5256d545e7b681651ea5545607d8f6aa7df12942148349a7de103a1a0c3410cc20d22a89c2a727794e662fa9398aa230aa4a8847318ed21cc2a88c0950dda4ef2a87c1cf021a05f2a86c08905ca0382a85c109021a3d52a84c11d0335541e02c80308e57085c15593bc85f70b1c17d872b27790a3e1638217054e0a3aa82c4b308154dee9bd82fcaa07190c17f550183c653fe08b8154903f07941b482e507291e963d3881f0f4a1f6430985f70cba1aa28fad31d0edd1856143861323e915562aa86150d51052608881928287052400c8142a9fb184c35554fb87d6) (q (ReplayFast.packedGroup 6 0x13ca69847eacbb130417380e0acb712f4a384581898e1602a67c4070e72533ab2cd48f0355595e11a82b2acab0f4ca6c56538a3a1632b28c1892745593e34f869d0bb6176425e947104c21712b26c73b0cfe1a8ab21c66d0d3958f61b6837126354f3607d93ccabef19cc2ef554181de3b0676095f6a1cf0f4ca934f8b9f165504873561d8852589a985c59f0bb14a4e949930a8fc34a4c7a487e11e994a4eb1e929282fb047c0be5615887e15fc2675613842a0b5412c560f966e0f4c58d53a389ae151a0a4c1e702914c5e33b937525c716ac018509784464c5a1edc045086616d41ed4eb1897215042b84e61822e4e8a2d6c5ad08de181a3ddc2cb01ee1914971471b80a602a2360c07f021a073c9b5442b861a4b4a01ec06900ce00f421596131d1d156e374871b047510ae2ad803d00d210a421790d4807b58540ae803d2c85017626a84ea807b00f421586c12c2a017420d815d1d6239843dd4f37836a126c77ac54709011eee06a80c71dea1eea758c023002a100caff869b0a55398634d806b00ce147caff89992c3a179c4cf902d26723ac44709097067e3ad202ec15b2c2900f6b0a815b007a156c02e855b084e10a40338f371cc156b638f825280bb10a4b07403d807a156c214964c807b58542ad86c1085600f4214851f2b5a583a01ec03d00b956b606a80c71deb081c771c3770699017620d8429004600541ff964d090603ac03e8427094a035c06a80c700d6019c02e80212c1e3b8c2c5960b03ae081c0ce837906e6025c14d86e52b5a3bd2b26d02d2c1d4d169a2858885730d7415c53e7a77a1cbc9f34f8b834a067c7c553c78f6e1dc22add615278e156ab25c2f70751589eb13843508764a5ab24c26b0b854f1e0368069278e1104b23c15d219d4f1e036806902ba434a79bc0d5018e4f1a411c15b1d15156e033806d00d23a2cb0a8f0b0ab6056c75c47b181020864361455ba05a019c03680691d160424b248f370aee162c79a8f3903ae591c41189a70ab63bf479d85e9133209acb0d455b80ce01b40348e8b03ae129c0358edd01ae035402e82c901ee4ddc37c833f0f623c6c2ad86a507395926033806d00d2057c745564780ce01b479a858b1e72129c0358edd0836035c06a80c700ba008c00a80210a3e590c1ff8483040e06740df837306f2396414d807d007a03ac04b8eed2b5a1b92b22c66d09fd585e33885029d6f3adc75e841d1d715856b0b96152c8701b403396431e4e3cd42198f3aac87019cb21961f1e61590e210841d2c3958de2198f34ac3f109cb0f562d803e005409f5617ac6e10ec21a962d2c2d58ee1568098ac6f58b4b0a806d2c4f589c93e562d885e10a421192892c2b10acb169614ac5339942179016ac2b58dcb14961500ce39d2b1bd62900ce10a42138e7aac5301b403396292c4158ae10a8258ac5358b4215534b850e4aba3cfc79f0ea20ca2360c06726961b04b158f0e8d834d2c21486c0a697019c0368f0b2c5248fa216c69526960c92215c06d00ce58ec3f0842b2c6e3cd2215c42b085a3d22b1dd6432c7658dab21c06d00ce4c2c7a656418432204ab1fc2cf0e5558f6216963b885e10a49515639859e4e32b1bc06d25251cfe38c873eac6b0b2410a82ad01321ba4b19d39f04a558c61ca8f1aac5f18b435b562d89f644f2b15c42f249958a62209242ab2b56549d75627888249fab12d167085245a2b11c66106494a6e3a49588a5274a4c21f844125354a4e9498443252d5886738907b088241f2b0fc4211e5558760338f48ac37167c2e140e780fe039ab0cc4232511585e0369296ac2b10bc84345e18e920ca22eec5e10cd61772b08c443085a490ab06c42f24a1581e0068410a1c3581c87081a31f39581e0d2819f1f09581634186a8ac0711c4303546d842a57e299cc68d2c094a66341947ca153202434c509781ae03541ce50058fee3a5e3a483229c9b39347348e470342399a726d0051c9a068c74b5005834a067c725401380261e0c20848db81aa031c107917291431d2c9d746c180da019c78584271e29161e450858702ba0584b0892990a0e01b4033895713261484227897f0792160c99c84f28b0f2284b0880d5018e083c2c3960701e2036406a806d00d601a4852909d212e15cc25286c11d82236c1294ec180220014a3648db85ae0b5485486b32135228606a80c7041e01a403388a12c0e3a02450c0d5018e083c036806b00ce228449989932c0e580c7589305067e583475a48a1ac220354063820f2532141c06c806d00d6019c00f801511423b0498285730d3e0d2c44588d30a42178446d8145025e4012b08c0d5018e083c2c396112c0e583ab09c06d00d2019c74a84271d1558460368069088210a4869816122e9583e03680671d86109c75c517380d2019c8b9414d829e05349b5560b8852109c7a75299ac16161cb07961100da019c7a5842925315846982869cac1f508c4ab560bac16508e036806708a145f618694228b0f45f498285870d3958369e485e0ac17264c28b8956a60b036406a9304a2fb264c8be89332c070354063806703fe083c76054658bbe51942f0517d932624cc8be80d5018e01a40ff820f214945f62c3893313260354063820f03fe05948be53058d1215ca4c2cf1102c63a1a2c3c0d901aa161c2b98984a2e743448b98e6b00d2019c8c0c15b1d0d) (ReplayFast.packedGroup 6 0x27d453f4b158cfa1fbc406879d0f8216ec33184eb0a0e4bc24fad74313e92c4e285959c93eb59f41b98abf162a1154b2a89f50cfa4ca440c900508aa59cc5898aa1148a2a7cb8e847b0d160f142ec8a292e8f1844b705673a00a11545338a632e3a4d9423d8611078a5b024fac67d08aa5cec4fa565586e659ccb2a5745846a5b961868322ace759cc5898a7cace719f440687c10d461d4453182352e8e51f42749526acab0dccb9e89f4962b40144f28b151b335b2423d84bb29dd2c5622a8a11140a283c589c3d30cfa1fbc40696730f161f0424882ab21cd2afeba1967d16262afc099867d08aa2cb458a80931bda19f4b2a4b15962a3662af3c3c32bcd583e11a9692957f1154ba18abe96275d0c58954efac361774a4ec25f0ca9367e117961a96275274b3e8b12974f134c0b9854696272c4c6cf81332c1e024c5d394eeac1f19f43f7879d0d461d44ba397211b39367e099867d0fde1e74351875108aa5cf4b908b409627115458981330cfa1a8c3a887ef0f3a5d1c3c5871508aa367c341960f012653bc0d7817303e2151c2c884d32dca13b2b07c67d0d461d44b0797449b3f04cc6cf8093092206bc1e981f10b2252dc70a4d9f9b3e5d1e11a8328ae8b04cca5b8329046a3642589d7450d062c4cb07d4c32b392c4eb0794b71625583e33e87ef0f3a1a8c3a88133296e0c94b07972aae8b19f4b9d8b42a93b5274ba1d6c92e3d5d0634f82650ca15276b3e949d2e7f1154b9ec67d2e775c949b2549d8cfa2dfc5d28abd01261a8c38a949d174f05cc5d3549da8f206aca4e8bd4a9bf537c3514c3585de195a58acb15186a08d4a25c30d28955ce625d80e0accf024cb334abf8cfa2afa5d3c54707865c7a55fcabf17be2e9c1e994d981265362b2ccabf174e024cb2c53ed861a4fb2b9bd32f17655cd6308973385de1942b98c38726595b2e1c396caae5f04ccb96c7ef04420c943ce972b8cce13c2b94d29917d15c9e17783a6ae4b1844327547d8cfa1a8c3f7932928fa1d443ce87f70cbe1a0c34c92b309d616d455057238f3a13cab90d2f10a0e59dab8fc47b2e3b12ec32753ed845e0c8a3edd3ed0fb55c6e26f81910a8d5c66a4781a8aceb59d427857179c560e1c63855698cfe55a2b4ac67f026655a6ab4947ca6ff17a4b4a5005877a12dc23d4dbd97c659e45f349b9a6fe20824c4cc3f070e36f24aec03d12b922de2cc939290970c3480247a180fe01f44dc88b7109626243d0853aae2b4ebc192830d17f917862f08696ae27022c95a84fd09fe0edc09a8030ae2317942f48b96add7022cb758030ae1f07e4522570d81ba0e729fbc08b09fa13fc1db93f6ae1714b427f57098bca179c6b95707803a5bae1db96eaae0b00741db9700a9630fdca5857038d065672a5fc507297d5c0628196ff822204fab7ec2070b215bee33c867b17c5517ea2f858eadf30fa4b7781110a0558d60749634adef07f4b7ac37f2a315bce01e896c92d300f44b44927807a249ab78c3872a31259601e8964addf0fa4b7556ed82465a22b75c13f0a055ba61fb849eadcf00ac01682a301be1202b6bc0db01ba5b5a9e3d3c707515b962858de2adbb008cb6e56e385de0ea29dfd3bf0d2d5b8634383870d555b7e016801d02895b7606c8480adb704ccaa9567bacf65092113c2272849554e33f9552adb312ec17396d6ad930f14b6456b184565ac2b6bc2a3005e1202b6ac50f1a995b4e1c395892da34cd435556cf87d6571ab66c66709d95b2e3a59588ad930edc2e056c78bca42a2b11d329101a1fdc98e96230d295b164ff850b256d5b0e2cf96c0a6c307f40d752d5a5aa4d82b60c68b0bb15afe98e83288bc317843fb536189aa4d82949c3050ca91f8694987e0ad7b07f4b5dd58923ea0ea29ecc0f727b11e863d09496ad7312ec32956b781b6083a3dac5890f6a1a62a42d485044e4eaab5ac38519715ace291858ca96f04cca5b56b1843a170aa55c67d0fde1e74a5556af87da127ab56c7d9103a1aaab55c3eb089d5aa63328324ad4f14ac2c656a5954e04cc6e956a3a63a0c92b50c6790cfa2eeab4fc59103b6081ab4ec1db01c15a6e99487f726795a663088650ad2f19f40999692a73b0e149ce5695a6521fdcae5489b807a226ab49c22106515a4612285c8ad1f09142e1568d8fee1a4a3cfc79f09e5254e01e8952ad17179cae9568983fa06a2b43c5091719088e11182e305455a1634486b8ad0707f469456818a12142c6a8567f83b60832b3ec3050cad59ee9c886aaacf319ecb39567789da59d63338324ace71664a6454ef8cfa04cca77567185ce18eab37c6830d0a2d8ab36c1fd2cb159ae284850b173159a60fe9344899703c426540038596000ab0ac679291d4db60e8936caaff03c4b0a551181d254427d6d57f1f59540e07b9502aa6f018ca9b53ef81e24fba980c1d72601518e2599462ac7b19ccb1e563b807e58ea3d8c0630f61587e217961e8f4b184c3d255ed83a657b20a8c1d702a154ce16f9532851b0b44146480581ea2012401c0f310051fee25787fa8fd701943f552c18cf24b02758c1e71d614f261c39340a63707b49e452dd8cf24b720bec1e702f90ae617282b88c03180498d52cf85c64b3ab33d2c50565599614e82e705b61952b31c47d08f6135c1db8502acbf597c05680b1019a594423e566180fe0204a42565f803a)))) (q (q (ReplayFast.packedGroup 6 0x4f32a25c67d08aa5ceca2554bb8cde19cc2ec544b8e662f0ca07d6c92e3a12029e0c7390fb20ad4b9a85f6a76b0c3433f940ea38f19fc406931d238e310a277c51109dd4d8eab384f2a38f0c3441d83249ba31f3c3c047c5ae461f126e6c67d2e5935ee0c78393238e151a67ac26b0cad1cceaeb873299e7141caec4b258d761ad4336835f0a8d2b5e07087db860e195a399c7330fb60dcc53549f58cca17da399c7330fb6022cb3e89f52e362b5c2368953163a067432b82bf2896127a58ec5c90b860fe4a5d4aef8d0656ca399c7db13ea59f422a8b1d0b222bbc0f8819d19e61ccc5928cf527824ed4b658c4499eb04a4b658c42964b07c409496cb15991cce6e88b251b9a08d4094958f0e6533ce5db8bbd176a16643278b570c2217dc9b196e0963b1f6c4fa967d08aa2c74577cb7719ea33cc9e08aee963b35ec33f8b1d163e371c11a86a30ea25a7a58ec67f163a1b3c3e196ab046a1ccab55c6a30ee636fc0fe975a963b5cec58e4d7b9af62edab4fd6e51889563eac78328ab335b8c32a54ab8c221a8c3b995a50d4e5c9c32a53c18cfe08d4b6248afa782195a3edd4ab0fb622bc1b99598ad0f07fc9a255998cfa1a8c3a88a232a9b367cb7254c78a162952a55d67d13ea1f6c1b9808b2e362b5c45794c70b1a1644a3094aaa98f59f44fa83731422022cb8d8ad7140619f422a8a0d0a121fbc367879d0fb2571c1e484eb0cc6366256bc37315ad22be4fa88af0b2216343ed819d28c2022cb3e971b15ae52ae295969f0cae151c33686712c921a7aa30c1030cad2e9e2cb822f0b8522be3ed88af174e04cc605830d0cfa1a8c3a88d9f064d2e9e45781332cfa27d4045971b0fb6067456b94ab174e313c34383872b125b4c3a486110eda4d269a48650974f04ccb3e89f501165c6c0ce8ad708aa07f4b658acf174e518428385090d3a19bcba98c26974f5a040fe8ba6a95704cc33e94ab0d461d44ac48c6ca95751842848d52a8c307f40998ba78cfa1a8c3f787150f3a06a45d384ec915f59f44fa946101165c6c3ed819d15ae19f423694ab17b622bc3f7879d2c364bc434595c70a0e0f241fc84eb0062134c10f54abad0e2f140ce867d08aa1b3c3ec864f0cae18442fb86632c360afca555461a8c204cc045967d13ea5c6c3ed819d15ae52dcab494c38a1e3522a30c08b13ea5c6c3ed846d2a9a2c54457961b0496531a56bc3eb093e170436686732d5601b456b544b87f2531a58ac6832b312b5e1f5849f0b821724338866b00a251823edcad713ea59f43ed8b1506e6530cbae8a0113d208d452384550b32512aa61c58d0a0e115453e94c3142227dc55182352d6629649da84eea98716442cc94c28f3319f43cc547d861a28a258ac7db15ae27d4b3e947d2eba2c54b9f975d86e62912a3ec7db15ae27d4b3e947d2eba2c561b9867d142227dc5518235162a1a8c1e4873b0cae127c177808d05695d761b98a9aa8fb2b5cb9f947cad8b1b3c3e18732a8fb0dcc33e8a9115421a8c3b98a2903fe56f23edcad72d8a1f6cbae858d06e6141ca3e575d86e65d72425c84b256d5d76549850b28f91f6eb628ad713ea59f43ed8373148a166422a89e9046a512ea258732aeab0c1c07047dbad8a2b5c22a97550b1a164428381f106e65d742cc87daaebb2a84341869710021dccbadcc3507515d561b9947d0a1629eab62cad72d8a0dcc50856c5ad8a5cfc5bf56c595ae5b142c685910a0e07c41b98a172de227faba7c80d0ff24adc1b989fead8b19f440687f906e65b14506554d8cfa2d8caa68bdca98707c43edc64f0cae184417787da8e671664a9383c9093e193c32b808d0c220bbc2fb87330569512e3de87d31b312b5eb3e974f298604cc33e8ad71a3a2bdc11a944b18252b5e099975515ae5d6611a9696aeaf19f41104ad7968e2b5cb6581f103fa164459c57559c4a31bcb6581f103fa16447085721846a04cc194879f0e9e0f24389849f011a06baa61d74f0cfa1154a61973b026619f4406931d264e5624b908c70aea719f43518715101a4c740998329064a1994a64827f05560a9ca4b92df02e60df41b654c3ae9e04cc33e94c3101a4c743fc93272ea30ca419286670cc213c42da8694a9875d3c09994c3296e378aba7cbc52e7e11545bf973d0cfa2f945ae932910325c94b7053f1860e4fc2ba6c3c9172217a4ae849f5abae27d2ba5c6890d695d26b9992deab8b1244ae285baa987530cab45673846a2b3a6ccd7250bed35f63448abf8a461a723edc7db0bed27d61b989f5157e29dc50390051afa36645374d7d88aa29c433f86a30db240149b286110bba093c51e967314412afeba1967d13ea2afc58f8d7d01262edc6e382350cfe1a8c39d8c3505695956341959d0a0e113255fd74313ea59f455f4d8180a202c255fc455200a2afc6bd867f1b0219fc22a932910325cec8028dcb19e65c7423d83c52d825d1c6214d7b976a19ecb9d4abf8cf22afc6c086832e9219e43f7878b0d461d4439d8d7b01261244b2a83c90cf24ca43fb959d0d2a141c21b844d1a7935ee6bd823506460c3461757498cf21a8c36c8b1d26ca18442ee8aef049e2b34b39c30d26213606351873b1b022c946e680932cab08d49b2973505692afe33c8ab5173a2ed4049859926ca1fbc40686110f161f0424895cf07922e2c32a85dd04ce113a4fac373157e) (ReplayFast.packedGroup 6 0x547c63952b3861a565a94cc5072b4136f633c97489b2f1a0c11a85e095df365c3768aef06e6503c53e4aef95de365e22a86792e752bbe3768aef08fe00b40ce83c3003a00bcb6e96eb064d2bbe1b895d7064e06746cb930d281e37cc57783e92ca92bbe3418dbd15de352a6decd5f0a3656726cbc5912ace364606e96ec97c74b243494b75812651e2398c5a5047e170a376c6ed064e2c343984b25ab3a203433096a2961b0fd4ae34731ae861bb6193965106e2135c2a3818f0e622c3433f8b2516ea1bb44fd8235101a4c74b728a2e940b4bdc2ee46ed9a0e1154b2884d70a8e063c41a848302e60d3c3768b3d046a19fc26b880d263a1f0450246ed8cfe20343f793652cf21f0438982d328f25a24091813109fe140c28383c92cd2549c07582350e561bb404c4b75964a1664193965106e2135cb8d8547031e1cc4586867f08aa5c1c5ba8a67152e292c4fd8235101a1b3c3e093c12a4e0f2424584fd0a0e5a1a5bac32709ae5944b8d8547031e5c1c592859906e21cc4586845516ea33a468c8afb012608d4ae283c92cbe140c105813f03f22f8a5bac32709ae5944b8d8547031e5c1c592859906e21cc4586845516ea2cf46cb8235012657141e4965f0a06082c09f81f717c71ccc7c84b7589ae151c0b992d4964b1cc46f84b0d82e611545608b0d106b20d42c84b0d942a2f8c5c296fb17b620343f78dbd03fa1f0438981a90356048c15585030792549a550c0932cd92816a9396c5065120d6a3082068e630dc41938731140a2c34193965109ae151ca55867908aa20d4406931d0ff21f045508b752cf2141c13f84fd07920fdca9393f7045e0c6c12d85ab04592a8652b8aa10a0e14542c68a90961b135cb28854729562c346c8867909ae115440693650f821844592929909fa0f24ae895270bd208d457652998cf2141c95995b30bd24a6466f52b38cf22bf49bf8aec9b23336433c84d70a8e05cc3f787131b224cdc6894d918cf21454aeb92991a452c3633c84d70a8e05cc22a880d0fde4c743fc87c10e2636449b28611164a2c3428384fd29b60f2409195d12a4e5a240d485e9046a07c42c98b04961b5c0c9598699046a17a45864d918cf21fbc38984d70a8e05cc6c893378b2207c409481a89b2319e426b854702e64cdc09184ff0a0e575c6c853378fde1c4c406931d035a5a241948325166e199415594c89b2319e4994876d0fde1c4cb81959d1686385432e81fd28f2532415483a8940b0c9cb2883710e625c6c5028679101a1fe498e8a7d16ea141c99b4b75ae064acc11a95d713f92a86b8195d7154128161b8873108aa0c9c26b854702e65944b8d818f2e0e28145ba867926ca18446c886790a0e52fca3f86b4a97f19e428392991a112dd633c8ce515ea12463f780930e261e2c2484a058cf20c9cb8d965108aa20343f79329263a1fe4389878b0eda28149b2861116ea4cdc28392b3256e08d4569533789ae364627e94db00ae04fa5bac1fd2b31281626b854702e611545028d912da62cda502c4d70a8e05cc99b81fd28f25a241be83a9024613fcb31850709765c0c95986bb055a2d0a398c679064e135c2a396510e62283c2cc880d0ff21f04aeb8a170d062814a558a030bd21a4ca5f85b6940b0c9cb2884550cf24d94308880d0f8216645028b752b9e280a5bad0050bba19e432a82672b1e5d3a398c371064e594426b8547031e5c6c1a7873116ea2de2a55c3e92df2527e2818ba3809e127a5bac67909ae151c0c7965108aa20343fc87c116ea2f0c9b28611164a2e8c32994a10b212e8e26b8bdd293e13f43ac974c96eb19e43f78713101a1f043fc84d70a8e05cc22a81fd2d12048c27f85030a0e0f241f492b716ba4d94ae88611295617a45928b9a8e6319e40b9863d08aa5c1c40687ef0f821c4c3c58ba316ea07f4a3c96892d66048c9b2967909fe140cb3182d30a0e0f2425094ab2a4e1864398872a96eb2dd4b698aaeae0f5bb4b83847aaddb0334b7e4ba395762e8cb69c093092312440d696c58792048c28156b3974a024c55e5591ab220ca241ac015007a5be441a52d58cfe1fbc38981292d11371e09194da976f141c38996ed29b52c7e26b96cb2de2048c28384fe8e67135c02c80550a050c9e399940f064e4b545db8dc706e22c7c11a93b518895aae1c392dead5319bc2ef544b8a2a4dfa369c6d30d294b56399940f25aa512cb07c4552c1d5a7e1c3917cac1f19fcb9d54d58caa17741338450a8970c9c6d652d5975e0c9eaeb8326a08f19f49944a8ba5f25742193c73328961ccc823832708aa53541b9867d15264b5454554d586e62a9269ac3d307a234d2a25c3712d3d413e09784ec883f1d4420f504987a61e62823c3270e660dc4a07969f08aa0dccb9e867d15222a8496a8a889c4b01642014d1d89aa1e62596c3d329a91e8611a92b0883f198419143d9825e55a2193c733281e0674a2584550e661e841b88bc502663894b8e8481005e00b400e824d028e5c7424083b7075604cc986969f1a3a2cb433e8235101a41348249047209e4c7499384a700ca0f64193866706260c4427686c30ef6107a68ecd1d1c2231bc0fe96ca9c4b19f4712960f168d5a7eb548590a8975a7ca2556a9ae3a559e240956722215a7e099867d08aa2034403931d0fa6193c30896a90bed56ce11a88b6ab1f141c2285567803a)) (q (ReplayFast.packedGroup 6 0x1e82a6ed4dd2a4d5e9e33d82352f462032bd2c54d2b495e8e3e0931d06520c8c09186652eea140abd0c3c90a094ff618693fcaf3f1a14626579d847a091c018579ba81e2d2abccc39d05da0ba42ee57978e6a1db2bcac68518a1547e33c951f18a11cee39d92aaaf2719742dc48b78cf64ca440388b70fce1f4c32482a71b254f9e16393e6af23549c2748328af1f188c3275687898e5a1abc6c1ff265955963438deaa70f559427847bda70e1ef2bc5c0c30f5a155a277c12f09dd239e17b88e6af1319eca8e57878a4257629ebc08b27ad5e16186812f06495e0e33e9394af032f143098bc6aeff15349ca577d898e4d12b66c50d025e203437693272d995dee1be951caef304bcb495777a6521db4b255775879216eabb9d3c9266a5b92bb8c68716b14ff611a93fcaedf048c376576d8cf64ca2b56c55119f955e6b568d938b3217e23e3c2351b260aca39dd5790e761f1abb5c46d06355da6610974d1a7556de11a95b6a9274ca4ad2876d29251fb63f6864c97d30bdca8e932906fa1f9c5f49324aecf0b9c992555b8d9e1664aad5765a67e5d8e8fa8324aec34c942609684aebf12e42b652f9a5f2549abaec4bb2bce1202ba9c02f09c1524e2a694932d095d3e606974d825e52aaba1c2352e8556ce33d95b2ae930d2cad557438cfa4be4873573f898a12323cfc12f0f3d5cf60979362a57f4afc34b4d438a2e350ab27c59f2c9d5cee308854d2e955cb608d8156ae531a3435b572788aa125ab91c2490b895c7e33c969a8fd30bdc3f4571d83fe5692b80d61b2e021a7ab86c54d06fa5a12b83c5272bb15c1630996e0ae0301642cf83ff076a09842ef56f985ee1922b76c3f30b895bae09786ecadd303342b956dd897211eab69c25b0bbd512e10e944aad97144c1ec56c58a9a1ae2b5fc1ff07515ace00d802f07fd5a8e0268276ad03092c2e454c38a16530a9fed3fd0645371628685111ac935166e285151a8931ae6358509185559ae1868685068533c6b408cf097b759ac5cc8bdb0a122eeab35d6a32cd614545c556a39722143c5d956818a2a3342b3fcc410a1e308ab36d66d2d0214646d9566d9b56530c6f4565f807a255ab2cc4c709922e2223ec47d2cab12e425d974aaca35684b0ac68516b1583e2ef85d904ba18eaae8c5171719573e2648b8cab8b2f2c2a88bbeab3314645e04bd9972217ac5ec50a98cf242a2975c4c125d5563e3c5848ca97f146c6a454ab861a1bb218dc31b063a00c2a3fc6851815518617b83a2a8970b6c14e532b8d0a313a965c4c10d6d4b0e06f856ca003201c99092c29ffb0edc23d4fa38d06565a74bc6132c091e9622f87a49c43098434f4e198a2e5a1a354c8150d51384628385049bf319b427a869c9b47239c3554d998bbe176c6cbc4bf0831364eb5f87369ac3184c2fb865d0d553496342959c99cf07f4633cb75035d2fa6308864897bf08bc2e24bd78b3e17125dbc68d262d2e5699583a8970300c418d9316968f0ab41944af7876e11fa54dca9b0bca17ac6b44a9b9c4217a46b84a7f8d0637e2508c2f7046a45f24fbd33d106b4b2c3fb86651d2d1fd633094dc86c3013c0544327864e3664193836109ae151c0c796511069124611a94de86c30c9c1b884d70fea151c0b9965106c21154ba18491170228445eb8bdf03fa19ecb2c44918cfe135c2a3817309222d1c54d89f7046a4ed451547f586c22f143fa832709ae151cb28836128c229fc26b854706be5a141b8817315ee2d1e33f87ef0e2604a40fc81a895ef345470c8e11167208d463383872dca45f43a382ef25762a86b4c96e08feb0c9c26b854702e659441b087f517ce2e045088bd72bae19e43f78bb72e511fd6aeb8371064e0d84b2884d70a8e05cc3fa867f08aa124457b8da1154634945508b4495ef1154193836109ae59442a381730fea19fc2488b470a0e536c0918a7f16ea5a240d68ce701262bda5bac67f291d2d1e22a832706c2135cb28854702e61fd433f849117d20edcadd847b019a59fc5a3970315492d1e26b854702e62d1c6738af7012652fc7fe90010afa3e8a5a3d703172a58545ba8b4697d3140c091970328fd12466c98a9309222ce25cad7031b451fd6aeb87f4963f14b427e496587ea17023fac361064e135cb28854729565c6c58687f506e225945f48bdf17ce5beca258b9492cb37e44b28df70a2a35324b2d7031c462d14a078c748feb135ca5589651a2a386470b8bd71c222a4c6b085e90fea140c27e81230a0e365a3fac6830d2a1fd43a992bb138a11b404583f70062084c633830d163e5b849e4931103e607ec25a82d71025365e1b88d96a8ff349c7178aa503fa58540d44d979c2e2f5c7088d9716710d861b08d99064d4cc62a88dda9b335b741b9971d090200bc016801d07865baa1b0c32709ae151c1b096512e0a5c7a376c67f26610d8619384d70a8e1bb41b094e72e3659440458d990d1651fc1fb889b262d559e33d8a8aa93f0e1c5114d998cfe0c9c26b85470dda0d8422a86cf0fb21a2c33b85971b3151fea4f9700a8f304a40fb96caa8c3135c1fa85c90e665c02577c2670bb91bb657786ed1791503e11a93b4a7ef16ac33b46edac1e1bb29e0c04f01fa02a29bfc5511bd11bb657786ed281e37c299bc0a52dd12bbe57786ed0cf21154a07973b17854b5606f970c964b19e459252c98cf2) (q (ReplayFast.packedGroup 6 0x1cc4180802316ca0f94aaa811f023a045c0c18025079205cc2e1822f0a5e2b5c5e986810ced2b5e2b5873105420d341cb91e524664304927925301020b440ea86771b2e189c2e986252482472407084b10432038c40943018e62008c5b2837307ca55540c185c3004a601c235830115ad5556018983b2a7f021c04280c5019e5fba9ebc30f070a1d2a256c4ad26d9369e336866f02412f4e5e9980096cb0fe4b40430186021bee310865481f31c1c37d95ea80470de401140ad81f202b24a7c5a307ce170223ac5c90b86168c1ff422781ca5552011c65700460dcc18382272b8e586c2cf83e707f654fc117823f04da097c1358475129e366433684ff037a16524a7d82d1b3219b427f895d026a359cb8992fd08321f84b3f94bf12d511d6b0d826b04be09b411f822f060e571ca9f802307f60f9c2cf822706020bbc1b9850709ea13ec2968d990cde1a041cb983f03e2080c0da858b27020484327981725fa4f5c23a8da7277e5bcc4a794a288eb07c4c2193bf08ea2d941878b78b08725a44d594a28c3f146c4ac4475a9721fdc40087490ee60c8c1d48b78844f0c04183802306e616842e085c307ce0feca9f822f047e187cc0384d708ea610c44d8927007a5bcc1138902b087558c6b390a301c213ecbf5818703c2070ac20c5070b29008e01195c6b07f070ca8090d0b043033c2b95801b0166002011c0230cad538e2e986768b7f15342c74525870a4b7a011c3070a4a0dccc10961b049616fc136825f04d60ffca71802900460ed4c1f8507289f1654101944eb07f54fcc16852b2cff494492091e51fc23c4492391c9095610bc07282cf1d81149632b82ef060e54fcb0d822f049616fc136826b2cfe0ffca7183b50a4a3f84928924724823c4492580eb2aa959fe5ed85091a8a5a7c6354c63869a09e24aec89b124e25a401e896d11a625741c39773061a212c2bd874a97a71a5c3fb879717a6212c6314c6bacfe31aac1ec4d709b6066ab5bc0cb2d6d60ee02b8144b037606c69656d1870a5b449d55839850e0aba8c0cced0a1e334a868d0d11d66460473555ddabba17e2c1bc3f5093d4e7615383a2a0270f9c26c85029d7f186c3044227870a089c9ce93ab04fe05cc3a386090a8e4aec308854d0d5d187ec03861f1d7e0874809519b8b42586c30d98070c12463e9678a049f633ec48cd82a9231d60d67d691db1f820ab48c450a38116428ab5cd6c92d721202c19c387070a2b125b2cb6510962fc2c18c37f16c560be33c8b94afd7061cbf5582d85b60a7ac15c2db05c21822c10d821291960a600d982785b60a6a8d1d1ff1fb20ab48d15825843a0a82c11cf1120ca057486058218b42538cc03580d83ca066abe7cddf2f9e37da851c3b7006132b68518c970a1e32b2851c50b3019404e06f829a9cef3a4481e8e7702c2404a30fc5a10c12183430f8ebfad9211e2748cebf1d22059c8514ebf82b6057475f4c6398c601746254b6f96de2b02c0fc3c308f1600e9bf8ddeacff59fc28a98028e971d2c19157bd81925ef2b50c67f2d41602ec058b4cb03b1a1ca65581b999a0dfc63e5819870a0e92c03c5a12982183410e980684a30cfc1285253a466493c3539252b02f15142a3847b030e4bf29b9d6e526e6532ac0ac1850a8d604e33795ff0635600e60e8c230a1630aabfbc03927dd42fe14382269c1f5fdcc014da798fa38bc6d38e0f08be42fac08c38519252f4e5de805d17a5603e187953aa97f1464a5f580d8a2a32425f3ccf9070a32c21cdc0cb01920e6a5b7cb6f050e2f9ac05ce2f050e333294ed29d2c164a9ac04c42708823c2ac03c60d0c420a6ac02c317063200c2b6ad6d51a854afe34192beb007322c1c68c169b8b130c2c44d439b8a350c6e157fd870a1ab49c88358afcb5f946834d67a56a00c409a84fe9a8b5ff46b38d44b0033334a428beeafff0e141c38bf698d731ac6244cf18a162fd2284ccf119ba33e42848d1899e333c4287850b19ad5ff66bc8dd70a12387a6b3c50f0a16359abfdc38519515fe61c28354990332041c68c08afef0e1c1c28c00afeb1d5c40d57f38226045433b57c38d065f0a113d3ab070a089abf8c30f061a2feabf7c20f03855fb62d0968eafd7137c2a357e996a20e345b257e79752130c5cb57e58a2633b2bf1c4dd08f55a6e33d969aab2308d4ac851119b6614446a844678936444423392f49633144c58c56d59632143c5804dafadaa36babf0cda90a1e351abd1c3d115155dae11a97a30e6e0abaa58c67529620624bb557df83e216524fbc23513ed5f7606580c907395dae33a95632ed6152abedc2030b215f6603c8272afaf032c16f82e904f55f562c685950aca528abe9cbeb0bce2e62be8c5990bed4f5e25d93d684f709eca948274af9f117c6c55755abae188c99985650caa0e44baa5793901a52243e09792af9b0e1c1d157cb8cf65b1abe4c67b04415f1634383872f895f1e2a6858caf8b184c17b8da2af871a1c62b57c191961aaa4dcc38713725b82bdfc68b157d5ef60668574af770e1ca8e57b98c264d6abdac3d32f695ede3448ddeaf6b0f4469957b389aa2c62bb7c30d2ede3492bd8c12309fd5ebe33d95a4aedf141cbb784fe8feb1fd42dc57ad8ce25eae26c8d98a5c716a497157918cf608d4406931d0f825e42b69c5ab2da55ea61f18502aa4f048cbd047a18cf6) (ReplayFast.packedGroup 6 0x50fc11d859b07965572c35c111022a151ac34c61b28cd619e16a8256b0cb11b41e3481785aa205ac31c4b31d8161861438c8f08be3252c2fc2ab09122c42c2ec0e500e1207617382a2902b20743ec85f71ac2196c40a481d903a1b3c32c86aaa75b4abc1bf93acb0b70f3c2db48cb919656f2b5ac5e51515437e68296b51bf93e0e7c181a3033e3e6a7c1cf83034a437a81ad85b1ecd409e7b69027034240f280fd01f034240d2c2dd03703424082814d0411ee20684814551b834a068c875464daa3619323a1c9d3110a08d44604717909221ec155901a8ab700fc156855b287d080610087170e8526164c2816d02c24302c2cc02b027d615e0148400b0ab5fcc09f5853aa720a6a789c5331e25614679c85331e65613e843842920f9613625c853ea02f058480b584b8a620652c24d5392631611e0e59092b08b5684c21c685183d60fe0c9971380325c4ac0bc31506ad60060f38192afdf07ac9c05003a0060584733579380b200c41f393d2aec7020403f8f7e85f7085c15382faae2700b420056fb805e00b418f9374ade7056c7b056d9809a01e42258594adab01240a256c581fe083ab5cd38102ae032400c8078abe757cc39387d10bd95a26a3a840b2ce30034b27c011102558b60ff81f9147d2a6654c8d1b03f2293254cc1ff03ee2a62ad6c3c50a96151c2e29595876e5b72aadc7b12b595506238854aa97b15842a3531f8a26568241ad31f26991fd641a865d0fe920d641a8694a927188c2ec5413894613329e9c05904994ef64578394a6e7179433d9792878b19c42a3854b078a5b7258dc5190a262c6a3d5cb191661155e2ab817f0e0a1eaa982d76d0fed4ace2d385daa5374ad427e529988ee1512119c2332755476602c90a2a1af576428394929f6309fc1558fb0a11719ecaad502d8d0e4dca3c3c2c92a811b260ed819281370ec425580650106073c37c86f10f0e4e3c3738463277a05dc04d40bd875e01143644013818202f405c80129f47017c9e943db890a0f6a7a5c3b10815263e14f829b0456181a4abc6032ce1242e2d0860891b708bca6f483f8c3a182206bc0d7134e229447089930a32349206bc8a5007a255c06b852112fe04bca5588e081af576406b482b86fa5b122c3c24d04ed03662d3949081af035c06c89ad0d064a6206cc9a7114a035c2c3812f01b225fa2c3c993135a2294470830d12664accbb2421182ba059c85240d98a42597a06bc211135a161ca5c87f70f2e1a0c06b80d901aa15cc063806900ce2294415898f29b625fc73b812f04125654276819d09a620fa415c06900ce435c7a5815d2115161eb2782118422264c06b89a70b0e263ca6d850d12fd084606b806900ce40b473b40d7935a007c00a814501b203542b9899301ae263c2c388a5134e2384108812325b64a6c40c421191c214648ec40d781b203542b980d70b0e135c09188a5134e084441f964f061e3e8a108c01f002a504a06bc0d901aa15cc09180d7003e005445282112826135c41f830f1f461a744d342119326036406a8573024624cc2bd84d70a8e05cc108830f107e2dd4b44421192060c9441f874f0e265a2206bd6b90d12161c4c7866d260a035c2a38173297a264c47088db0af624cc4d6890b27521d743b6981881af5ae434480d701aa0e742c3898f11b6264c2bd8507042258b4a6d89ad10564acc81956b991b6593c4d348db91b61a2c4d3568186fe566a41fc83f297a242a959c933070e238246dc68f069a236c3408123114a4acc470567f88aa181ab27c51913254766035806923b20cfc86b563b82665622acdc30f06ad565e28c862a931f264c4d68551131d561e1f785c0aaab04cc376551baa361a52a97c15b0749540e0ae815b1d8519a61878668a9d30c541bf8342a9cb0f2422754c387de571aa52c2cd2a05513e30196d8a87f03a4b1d536f8cfe5bea215c67f08550536030814c88af020c22b52538106561a925c68b2c9d2d1e994880d0eda4c745a383a8a40719f4a7451e5825653aa8e4c057261e05028cdc6890d6a0bb4b42510b848a586a7f0c04900f136be34686390d6d351612e85da9a8704cc9d74cad8ace1642635d34d17a74c7c9d74ad7a94a1a524b6c30f0c5704a4acb46298c5218aa4aec2e12a5d249e2b0859092075d8cc0c45e38b3e566a284c0cb019a18ea256c0db01ba18ea08bc609259e178a011c37706f2008c1b986570c9e0bbc30895c7095a0fd408b44ad924e25a401e896d12061a0c1c28da2822f008c08b957d0cae0c1c295944e822f008c5b28731022e0fd44a785c90b8208bc3388503026a0c044ae803086030214045849c822f008c5b2852f022e007c0338069018e03540a2820f12a625a4a618e76822f045cae34183810e022c2a541178b3e1cc40118b6506e60f94aaa811709be061c2a584710542008c3988b6507ca555426f81870a965394bf5854d0b8608bc083819d25ee14bc1a6839703062f6c2848d452ee631aa0c1d24b221647947f092412466129403f81d1287e0b44075806526dd045e2e1822f06e60c040c183730e620c0415081170b86008c5b283e52aaa041c297819d0ad60d341cb910b23ca493c919943f0e0e4e7cb1c91c904be098cb5c92031e22491c02f80ef09590c061b9919a822f170c11783730602045c0c1cbdb0a1235146a196d51b5e42fc656411786e6))))) (q (q (q (ReplayFast.packedGroup 6 0xa3447b894b070e0d340458f1d076212ac0448ee9010a395c19084110ef61e0438c93672c723b6c13082651d923eb401f821704710b4e00981f593c623dc4a583871e11004e1468e5900264ccc16981f513a6276c4ef85e713a60c844a5858706e22484032808b010a01ec044808711ee0c34aa7837f1cae3c747518e891dd212ac1d8810d0516102c3bd86c3008200fca6e45879296277c06880c5002e009c1848885049a1d0c17b8ec683eb56ac19093330d1a034406780c5010a009400b802702aa07d41b98371040e04fc184824d0b0e217440b8fad2a8a20a240bc58710ba022c04382d111ae3aa473f81d5102d235e2c3885d05a2022c04281d1102e396c77f94030005205e2c3885d00ca01ec25583b10de64e2420584271cc63c020fac0cf004a0554190808b00f6022404388d704ca09ac48788171d3a3bbc77481f51daa3b140e884ab042a0b5440948178116021404388171cae3c747518e891db63b241d8810d059e086401f955a902f022c04383511d363aa473f84ab07620cfc47788f50bce205a46bc065011601ec043858710ba235c77d8eff1d3e0b440e884ab07621bcc9c4841091af161c42e80cf004a05540628085002e021c73188d72f7e501410781450386228c7328e671cd2391c73681cf13ed235e4b3890511ae24a4322837f1e3d398e01480170836109c73193130806587a731c0cf018a0214043820f1e3e39747558ebd03a227de0d0800290bb0194045807b0112021c74e8eef1dd23b9425583b103a20b2c37993890816109c77842d3a6660b4cad5834b11510b4e4e989db1182277c2f3894b010e0dbc49080650116021403d808911ee553c1bf8e571e3a3a8c7448ee909560ec408682870516102c442877b04861b0c01f8ec88027396400995ab13b6022c0448ee71e1a0b4c2fa8f1685a7004c0458f0d010e3a84ad586b32b5e3c4c4e04013851a398c75d86a500ca034406780c5004a02240438e8100260e5442e834f04c209940aa8edd0d660dcc10382d31d3a3b9477b89f7059a3b7a169c2171d323b4c76389f705a63b7e32092529dbb003c0438ecb042e3a647428ece9d9702240438e9d1de63a163f593eb2bd93a0642e82650b0f02142c38e5301ee39722c3c0e901d63c020fac085011239440758ef080273aec1d884ab00ca033c04280250112021c0fa8e9d1ca2004c35985dd1dee09847628265007e05547728e83059a1b02009c0891d7607d40438e9d010a39441d884ab00ca033c01295d70b0e0984762803f02aa004c74141f59d760ec425581f510bb1774311858781a2033c0628017004e0d2c1ca83710612161a0fac06501a2033c04280250112021c130839504ca055416181f51d3e394c7638e85007e004e08680130d8107d604281f505520a9c72741f5819e00940aa834f018a219442e93e706e607d40a782071d013aee06880cf018a022c04280891cb63bbc7658edd04c23b34132803f042e0aac1ca82c31dfe0d3c432951103ee0dcc1038eba9dbb02240458eef010e3aa403d8edf0bba0b3c10c86b3286e3d02765c08b010a396c0758f3e9cc73964146808b010a01ec044808713a6276c2cc8e630c221acc31189df0bce3b2c7548e5b1dde17dc7a087d503a612c43f38edd1dbe0b3c10c881301d203ac3254edd81160214044826104ca3ec4ab04ecb9cb2276c73186b32b5e270404284ab0762102c3bd87810dce4d9c765963908be3b742998e5f1dc209841328ecf287e3c0a76ec085010e3a6c725826104ca3a64a1f8e9e9d97022c04480871d3a3bcc2998edc9cc7021404485dd04c2099416188851d96398c2fa8efd9ca23b141568ee49cc7398c78382ad1da53b2e04580850112396c7d88eee9cb31a342d39874851b0a340438ea701123bb406880c51e663b2c3468e590d66188c78d89df06a224841b8894b0612221417b8efc9d973ccc7658183282b034c06785749e7b0d4478d4ecb81a2033c33686751cb250540438ea701123bb478d836d1d953cce0438ea70116614276ec54913813b2e1a889209cb30224776808b1e663cf42ec85f50b4e276a146c68b0d3e0d2cc5080871d4e022477680d1019e005c0138edd043258e438f938f1cb23b2c12682a506e20a34b184e5981123bb410c80871d4e021472c80d1019e0aacb1f828d069e58c2c50c0891dda021413282611dfa0b0c76582a710e161462a498511381627e15f8656b13b00bc016831eac2f0fd4b0b94c4a7ef1a349fb589b805a1374c00c54b30021512c4cc089011650b2120c5a504825312be0c3852f826062c4bc313024e0c92c4ac0ff2a51573eae78bc6b12704ac50455478d0a551cb7258918cca0c8ac47c215311b0b2412944cb894e132ac45c21d23b12b5e3428ad6b11329d40978a14b10f257432758858b4e1822c41c5a70c5a1822c40c67b27651cee143873a87870f0c29e8480b0ff5fcc018587d8a7a15b2c3dc62d0b4e1a342ed58798a9605242a25877846a1fd2c3ac62d0bb1506e00d941ab0e7013c058524ba4965d2ac38c3f509f92576260895cb0df18b4ba5586d880a147420050a5839e071c0e990a49d17017c7454ebf86220c92745c06100ca3a2a4fbc1cf038e3a02056c68313ed011e02380ac8f7b13542cc83d30b6e117c3de459b871a0c541aa43cb8b4e3afa003c2ad0022001c38f86e70e32) (ReplayFast.packedGroup 6 0x209e00980d3005226acbdf84188e8719ec9b246c18cfa5472108c0850112021c7bd83511f29004e108801305030d2cad440e581ca556446740e591920dfc47e401384220dbc00980850112248447b828106ea22143a1894b06fe0a0c4ed828701ca3f02141c08b011257ba072c03501ca022c04491ed28de47aa140c01304220dbc1ba954f11ee248402f80d1018a022c0428089010e22143a1894b06fe209c4ef830905ee43fc8ed92091f9a482c85c8283050212ac1d880e5006a1b02413c61101120f2c31189db13c60a1c2cd93912dc11eb68aa816121791d3e0ae90608423004c4d582110e9e0dcc067802502aa031400b8087027e081c03788d702ba059c848474f926e033c0128155042203440628017010e0e543a7813f040e20f445187ad104e23240ae9092904f005c012813f118a24944138854907b022c042807b010e23647aa9023203a408480c80e5006a0b440e5842f09563e8a3a7c0d1019e0e5449b8025010a005c043874f0386048c0a287ad1079235e801901891930e141c388c8842303440678085004a005c04382110e9e070c1b98123028a0e543d68937107b26c448788e511521a1c9d7882f0e8e05843a994ca8f5b57643d696848e9f1d3c978482f861e240a3a7c029002e033c062820f0a3e148cabe83ff12b2089e21796268423033c062820701a6034406780c5044e228c9be95630e9e14843d6808b02ba059c108909f213a14cc4a8474f80de05ac7484227802e009409f80d1019e089caec874f10aa20cc0aa882f073a0e1c46b474f819e02140128087204e05940aa9570844f005c012813f01160214043874f01224fec49b808503ee089c7ab474f802e009409f882d106623bc4188507019e0094044808702aa20bc46c830d064a1d1c3a787530f3a259c1be838706da215433a968503061eb442295731079259e037808b12ce03b40b08341201e4034b1482cf09563b024b3c08b010a40dc7ab8227207123be1a780d1019e00940aa839511dd2546217895a91df23641a888d691b302248178161200d235e8198161201521760fb81292055209e06780c50112021c0ce81f70252081c80c902f06a240ca3d6c0d3019e558c28f856c851b12acad341f583fa2e5204dc911050e26ea047c2871222117c48340138026023c04d826d2c35026e2cf968f0136586c12f87ac8137034406283092c364ccc135885d03e902468709034811f024400980d1019e026c3d6808f051a0e744a588652b5609840bf47ad81a2033cafe868d07390a362cf82630b85026e009859f01220df406880cf073a0e54346836f0bb2177c311808f013609a4ad588c113be221433f951c8137004c04880d1019e0e742cf868d0bb2188c2ef808f072a0dbc1be809b2b560984438817f810a0224061cefd0186393c1538e5281870aa41558ec68137021404488f71182277c44282f71dca394c155917c8123004cc4c808b010a01ec04480870f5a236441388f713b6252c146954f1242235c1bf8ea31dd2395c78e8efb1d120a24143828b01d212ac1d881cf021a026c061936b08be1c24048817e851b6264042808906e20a34442961b04c23b9c72a82a91df1236642e801291af02240438eed1e7a3a9a42ec59f0d16177c710961a8f5b1eb44d5481784de170a3f5c2690bbd1eb606280172b5209bc03c94e108961722047c08501125632009c013011e26aa3a1c0d1019e0e5238bc66f2bed0a362ee8089010e0db4b1e96a8811f56a404782710cad023e06780c50116021401280170112021c04786892bb256ac03c827104de0d2c55f852108960b0cb6296d50932070c4518587051a15744bc892d12e6236441c889f0c8a5af22c3c085010e070c045904b20ea16d438b8f688abb0214a91828c88cb02140448f5d1eb2118e1538f5e85a73d642da8f64851b022c042849901120a32047c68b0d3e09a4047428da09a41647b5985f20ed053618282c281d7022c044860c811f034c06894648027023c00980cf2f31023e009828d0116021403d8089010e0b4caa78465029a42540478e491d063a4c74682d109620ec4747806501d64b420a6d54f08ca034c06794152ac615740a685730112022c77780851ca200a400b97bf0806118c775414da82a558c04580850052005c04383511c963aa40a697bf08063a94231c4992c3e118a2aed41501a6033c2b99563011600a400b8089010e5efc201854b0cea587c1b68904811f56a4aa78465010a00940448087011e397c7568ef306a20b442ae877b271e1c14395950f1d9e06740d192f31cf115760458f41076212ac208408f83aa1a2c0458029002e022404384b1011e3aa4777835105a21574208840f075a106c79484032ac64c4c4c8455d8116022477780851cb612c4032807b0ef64e249c786f30e5603a4766826b1dfd023e04280870fd61dec382855d011e392c1a8810d2bd915763f5877f0f5a4bfc25881d50112021c74e810d0a6657ac765838d0ab9023e3f5938909620754032807b010e0b4404786f301d63aaa232c08b010a01ec04480871cae3c747518ee908ca3a240478f2288cb022c78e80851cae1a2c0148017029a5efc98984032c3e3c6424c8463891225420a6c0d33041023e0e7810d076212ac29993010fd611943bd87050f0a57b40bf846305120a2c047809102990b4e169801313c6)) (q (ReplayFast.packedGroup 6 0x22c044836f06ea05fc30f883110722134414828708be4514232884703fe20ca232c08901160dd44149899109a0dbc4188287002619e4062801708ca01e441b8eef0fde110421d958e8c3f0dbc092808b010e187c588887d10c2117c0bb90e303ee219230fc36f024a022c042861f0f42024c412891708be3e7c0fb8900904b0494042808702ee0a1c7bd81f712891e86483828712ed187e1b78089010e161c483817721b607dc496458781160214044808701263f147bf845f02ee245a0bfc36f010a0224422897110ea024c04d8f9503ee24ea047d8992afa05340928025002e05041a9836f06ea023c42288750136406a047c125029a55f400b802502820d4c1b780cf01160224047883110722134414845f050e415c8a2815b02aa42da047c36f024a0214043901b02fe023c4c58977122e21f4095809302ee3d52047c36f011e235a1a9c8ab105a227c45c845f02fd08462948f8b204d05360a68129002608441a98017004a0c840ce813f024a05fc5929563024a004cabe8519308226d42c3845f12e5161e04483cb138d05fe0458085010e4fec2c390e3034a3e1a0a6c013024a05344218373010a021c0e181230a0e14642ca955312250536009814d0cf2367c958414d842204940428087029a05fc0e143838a3a16520bfc12302fd05360098679010a022442487a1256220a4117814c86a70c8400b8025028a187c0928085010e070c45180130cf20d4c1c193290fde1bb440687f70f3a0c3498e975111b9187e00981250642005c0128145010a021c0e188a30cf21fbc376880d0f3a199c186931d065208bc2e483c909e223721a9c013024a0d4a2c3c08b010a021c9fd902286a70c8400b8025028a021404381c311462c92108c01306a608445928129108515c60948b2488cb0fbca7b959286a7004c1a985708707144c4c343538026268c2f28321004a005c108813f1336141ca66861e84630fd41804211824a021404381c302460dcc00986790d461bb43a8830f0652367c428417f964a004a092c4651346049410880130bca17ac4cd835312b6167c2e083c907ea22cc4aa412d802622fc2f285eb116a5b3c44e412588ca22a40f88013024a22fc2f288b50b3e5a3c42c889705ee233a092c17f08ca08440f88013019e031410388e502460dcc1bc81250bca17ac09688f1128224a409788d9126104b6091858710d204bc46c886c824b19e40458085011220944a489bf12f22474441982f025a04948ca82f105ea4cb415382ad04620e0c22b8fc491cb119410881f111de217448188f711ca1bb418688f491cb004c33c88e511f9240e00989bf0bca26da47bc8f708be23f4a1d89d891fb004c2f2943b13a123de00989790bca25d2477c01308ca08440f888ef11ee23f449689790b3e5a3c4788b1091fb6264009845f128a2764c17859f05ee5a3c43e48f7802624ec4df859f2d1e21d4478c2f7305d23bec4c88ef0dda0c3447848ef88ca268c00984651152031434780d1011623bc2cf968f06120d3490048ef802619e432086cf0dda1f644fa48e58d9e1bb4c1787d90cca19042fb48d98a3a533246bc45f1621232e341935a91831464a6b4465915208440f88013019e0314044957d1182081c32b82ef08ca0de41b988cf305e24b41e588ca919f19e45ca88969197022c044982f127625044328901128a08d4ab74465802e009c23248c58a3a13fa460d57d019e0314103837906e66264454821103e2004c33c88c10eda25bcbad893b12022514432889708be0a1c8ca8ba72991230636880129167144c68e48a9819e031443dc377040d21c632f95a090bb004c4a085e5129121563b195a090a3004c48a85e51239209ea47934c8b0f004c44185e510f515c62898982842305fcabb95af0a9a07c44d888e5126e082646593c882ff033c062820e8027209c009817f13820824108455daac6009400b90d884232734ab1898d0a1a033c0628025002e252c10781ff21b2021404381c3207a04ac4284209aac614a20bfc01302fe21441bb8013104e05fc104892110a227340428087118219fc187855d03860de40918885129607fcbb28b470421157606780c5104e083a104c37310a105fe2988013104e273406980cf018a02140128017010e06740fc82090b0e276c0bf89e30ae215447d290e9034605dc2ae903e8b0f004c41389cd03f2033c062819d04120224043858721b621541b78921050e0dd44424855833a009400b8087118204fc09490188b0f27340fc80cf018a067410485870a62034c01280170a6605dc490836f118204fc094856d207d161e0ce808b010a009400b808721c605dc9fd855d92420dbc09f4465860a09321a9c08b010a56d20bfc62d0505004e00980d3005205fc20c420d888210ec83b417f850250140bf8827126e033c062820f002e00940a28085010e070c451820d121e0c3c459882d03fa406c1a99018841b22a406780c5041e02140438017004a05140e188a30dd905fe0bf837110e105fe1b78013104e034c06780c5011602140128017004e021c152817f0b964bc42909471041e051424c81c31146170412685870aba25d44968839113e08d442e417f854a0dbc413801301a2033c0628373041a193c18482a501a6033c0128017004e4bc4a02844928e2051c0aa88a32b8e09340bf846511b220f615582a92089) (q (ReplayFast.packedGroup 6 0x20416886f2816f02dc05f84a50946129c2548f671ed23dbc7b9808b12ba13447af4955816e02fca8a8103094a129c2548f5f1ece3dbc2688f7292a34dd4a83494b83c2162cb624949838a07240e38f5329fe3d524a2c4271ee1054e10a82c9094a03dc26084bb1ede3da404181531eae0734afc41538106129403289171e964e2437981d703a63d4c0a98f549167075c0e988b31ea5250607f95151c8e245c01c893b81e201c2488c9251eda4b9c7b283ad1ee6232431f8f5f04da2442492c93b124a245c252840e92773dcc4648930924b004c07f891700ce12943c0938926ce1e3c49d892d1ebe2494494493ba7121e3c48b84a509823dbc2bc892912633d7c496c2711ec124a607b8645099d24962bc8f6f03c2038416282e705d63d749c68f5a923b23247b849178852109420e8e471eda4b9c7b2491585460dc414e4913854e0bf2488cf6505a61084a828dd10bd9243e25c83c292130204b2049079eba207c7aa43bd816658e43938769120e17d41de8f68920f50bc481c4a91ed5240632082c911fa020403f800b1eba3d54984825306d20b941528727053e1da42f9861691fb0b24409946d04323d643c8c2b91eb913361378f60877b02fc7b588c91ece0ef426688fd1ec513360ec81d11ede15047aa43bd877a12dc32092e10902120c2f984cd285e1ebc3c848fd838a23f47aa81cf27023d4a47ec5411ede075c7308f5291bb3dac16488e50dde129425484a71ece3dcc7b784d11eae05847a981eb11b92396000800b28a513460f084bd00da17547ad8f710592004c26880e11ed603fc723844111ee3da447292f691ef020c25186ee91cb3dc407f8e470baa3d6c0f088f71ec623747a988e5067e3d94c33936928d523de07f84bd0d661d9c472845289a33dc42ea8f5b05920b9c31c86311eba020410c963910261c9c3c984d11ed623d625188efa5ee3da2268c1e1097a106c2b985771ed6191425184d11ed2120c80248e5acb60edc0f084b911ba545c7238447083123760aa95e50232515a46bc1551ea5233e352857291932324a528427059a190c07b84a500ca38cc467840b0f024e243e787af0f1e17b42f894630c32133cbb6880710321f4ca3b86f30716154c96d48cf8c860b3407b8427094a0194006840f0f024e243e787af0f1e1bcc2f88619099e0e2c2a993529193109c25287412712103a45cc8b9117f09847b048b9afee3d6245ac4a51ed522cea808f54840318fc7b541cba6f20e840e582009157144c28c8dbe91530c54a9d48a398e6348c1bf8cc4913f227c608838d190d227e1c3838517f9225e9e5983315ba0dfc575489390fa20dc28685131c3d223e8ac8eb302ca4262441ce0f303521f6707887d070a20e41c38cf090fb32042858875981e21b61c68c8490cb219415582a71ef121967ba82a92159218667c8a4b02662e1242ec85d13de04bc4f2485d825204ac55a4859aa4641da428c85120fe12247b54851891612147b4484f9f7e0b447e6484d80b210120a3c057028d21262429412908f0edc20148458d16186c9594843825e04ac50b4839870a0e1c5fd4193823a064a41bcc4b19660dfc67d4833997a31641bf8d08906307dc4dc482d83fe4f1c2c148298cae20960808587809a01e22aec61b0c9d0d4e214841d1e61084611f948c82ff3d1c2179294829b04ccb9586ec825b19e496f41258c8a1232072c31506fe54ea04dc6710cda524a047c4c70b11004e0428087024a05340729899011e004c2c388ab117215740e1882d0b3e406cb47828710b1004e047801306de24441bb883104222402009c08f029a049400988ab1126558c1b9817e811f053401280170a62026c2c38893011e0dcc09f409b8a62026c2c3808f824a021404381c301ca6264047814d025a0d4a3d0c2870c3f0bdc9d645878bc6039204dc08f029a026c2c388bf06ee213a2c3c09b01ca05340098025002e17ac86c8587298622722c3c13b106e0924232c3ef17ad026e091834f01ca009400b819d02ee04fc0a082310a626264009846501360dd443244658cf207dcb8c40e5811e03941b788510026266c2f28465109e19e442e932903ee1db41d2837f11e911961bb80e5811e053400988bf0bca22d2047c08f06ee023c0a680130cf20de442c83731126225c23288b9050e201c9cd92af111d023e092814d0026023cab180e502ff20b445188970aba1a3c0fb834d20610396092808f0aba004c1b7817f01ca210a108c013024a0dbc072c55d2ac61a3c06880cf010a021c1ca9545119203944848211124903962ae80d1019e0e54aa295630d1e0214043837f01ca2374108d5770a2608420bfc83320360dbc480808906ea21941e582871289026e4a2893b125a161c480408faafa023c0bf846501360dd41b780130cf21b3c3ec8865128a24ec49689412ada240204dc1252afa023c0bf846506de004c33c808b010e0dd4412809b162221f443a861f10c1026e04d8089010e25c448387a102ee07dc86d409b810a021c049809b1052245c0fb81771ef5026e0428089013607dc7ca48298126022c042845f03ee3e7a412c8451062212441c884d1052166422f82872991187e0bb81f708be438a2c3c2870b0d119604483ca82ff55f40a68125004a005c044813f07960d4a047d57d029a049401280173132023c09f8352811f023cc4c957d024a) (ReplayFast.packedGroup 6 0x54c13496f31ead154e16785d51ee60ef61de82ce85a30b3c1688f73077b0b342a942fd9ede57b47b442d185fa12fc7b384bb1ed20ec42608f6f1ed60b3c0608107005a006400f80251ee2109c205877b0e0a0b441a7831b2bda0f6c08f8f5485a30bf431b82c5005600241518f5d05a20e7c7b142fd859e0b1400f80250056002407083bd05463d7417e896e877b009400f82cf005a006418d83bd07b71734a7143bd805a009400f801906360d3c16781070012137c08f84811eaa3da42ea8f67077a3a14a068f6e877b0dc484b836c859f3d6c16a82cf1ec63d741ae8f5b00120b1416a83951ec50b4e16b82530e4e1e4c3b482d2804300ac00488d70042096c7ad4021877a009c010800907b602040418f5d1ed20b6c25b86fd92b60384377ce470953040c37f43db85ae12a4078821310250ef6013802103ae07240ea8f6f1eae3d8c25e9532875717543f28f66838b054c7ab844902db0b24079821504a61c7c9b3877702da3dbc25395e9010623ba0b6c4bf25ee596c20c8f691eca0eac1ed8f70801305b47238009083624b40e28f6682db00247b5892d1ece037421f8435077900267b58009094e3dbc0b689111c8d05b67b5800909463da44968f6702da3db40f4c44925ed05b67b58009094e3dbc0f58f5303c2003e0b18f568013003c7ab86ef1c8e05b47b181e900123d4a0e2c0dd01921dfa004c0091ed603c44968f670dfa3d6c0e280c902c65bcc7b684492a5209c47ac946d1ebd05b63778e47125a3d9c06e80c902da11243bfc419003a01e20f1c1631ed900267b580f10dfa3d6c03f80b91eaa078c0f28f5300123d8a377c00f1eae1bbc03f8f5503c62492377cf6b01e21bf47ad81c50f761bba007cf6b01e21bf47ad81c5001e076c0ef8e471eaa3d8c03f82d50ddd03c607880f50efd1eee16a87bb1ec524b637e8f5b125a3d4c0f48f6305aa3dac0ee8f5701ea25e47238983885212947604979925a3d4cb5c8f6b094a24b47a981e31eaa01fc0e286fd1eb6018c0ee8f5701ea07a47b182d50de64e244b3c41b081d24b67b589671eae03d425286fd1eb6018c0e289791ec607947aa807f125a1bcc9c48945081d24b637e8f5b05923d7c4b38f5702c224b24bccf6b12ce3d5c25280f50dfa3d6c16a800892cf3dac25286fd1eb6003c0ed81df1c8e3d547b180f10fe524b64968e4692970cfcb0947bb83be07a43dd492582c23d4a48ed5390545244e2d386030bb524460f581e10f773d4c37fc1611ead1bf60e286fd1eae054c0ed81e103be391c7aa8f6f1ec601fc7b0826504c23dc47af8f5901de0b2c01c8f6b08821bfa37ec6fd038a05847a98f6103d2078c0f582651ec63d547b78f711ebe01fc4888f6b00be110425387ba922305847a981eb1ede15f47b5484981e603bc3bfcf5702a6391a1e1c2cd07851cfea388f668dff129c7d1416d9eda05b472381c502a63d5c0b18f531ec2078c134827104de3d547ad8f5f1eb201fc16a821501e6204a0b6cf6d2a2e05b40ee8f568dfb054472345539ebe118e1328f608787190417f43bd9eda51c47b243ad80da004c070950d05d20b7c7ae8f5b1ebe020410c80ef2bf20ef42208f6a85a70b5c25084bd096e18647b78f6b1ed2110407888f70aa6133a133c60907850956133891d1ebd054e007815184d23d82007cf7101fe3d6c48886fd1eda4b9c0078f6708921bfc98195291eba00cc7ac82d30432118a007c6fd1eda252c7b792e71eca24447ad8f71002603fc21083ad0962102c3c0938926ce1e3cb1c8f5d05ce003c7a9938b09763dac7b4892d1ebe03dc3228848801f3d6c7b886fd1eda4b9c7b28421075a252c7b784b108161e049b396391eba1dfc97f8911001e0cfc7b08f6304de09c40ef8f5902a63d7a007c255001e054237ecf6b12ce24447ad8f71002603fc03389251ece12fc37f8f5d059e086439f80e12716077c0ed8f531ec63d5419f86fc8e7f24447ad8f7105c23d7c07b8645099a08641678f651eb20b4c02282a712261cfc11d4463ac721c7c38c8f61047609c423149119222259e9738f6d009a3dc407f8079088e3dac4928f6692233dc47ad8f731eca25e44888f6d086e13344b349119ee625e47b28f711eb624444b384331ed524467b880ff2a5211247b589111ecd25e67b886411261259e7ac82d32be51bfe25f80ff00ce0224ae682e71ec603849c582d503c2076c7a98f6f067e542c0a886ff26ce58ac4b3415385ce022407f80671ed6054c07042e385c63d7404082dd1ebe0bac7b98061058a037c06d80f70952190c37c86f10ed21c1430b86190bea1a943538f691ede15d429885411eaa542c1a8818080130754030833f00121bcc9bb939f001e0962004c009001642c237ec2590dfa57aa4a4c64327b10bf604085d51ece01947b880e3019a032406580c505fa391c07f895b1ed63d5c7af84a50c8a0b1c15389490e790bf62ea8f671ee2038c01c842f00e21b844bc87451ebe0b1c15382fd0c8a3daa4bccf6b12f212942548f670baa3dca4bccf6b007225e49f78f6692f3040c7ab8f6b019a00e47b88441127608bc36e86e10dc64dc43e7879312f23d6c2ea8f731ee2110431f85ed2afe0b4ca388f6c92f3085c167825292ef4da4038497582c2235a4b9c7790baa3d9c207842f1ee125be7b082611eb1259e2668f5892b7019c08080e089a3)))) (q (q (ReplayFast.packedGroup 6 0x3d4a010c0211ebd0716214893a804300847b840f192ea3d5a010c00f1c8e0084035806d0aa63d6c7b3842f1ec209ac7ac8215007201c436e877926e2094c060840e804307147b98013001e391c00480211eb6177416b821927ca03847ae855305be0204b1c8f63273e03c41688f5303aa0cfc48187ba81e3003c723843b08863d947b6965b120654dc7b74021838a3dcc009800927c600847b3825f1eb2154c16240218942004425e8417082a3dac7b780f10066008497e40f1801e391c7b584410c7e03c449d86e10dc61f3c3c985f1099e1a3c2bb85790a5a3db2162c00f1c8e10bc01c84a10691086616b800f1c8e12842a981e91ece12f425b8f6b1ede3da431f844111ee0b4c0e981d904323d547b18f5d06d254b410a8f5883d310bc76041c58026003c723800905c23dac07080f1094212fc25d84c11ece3da47b7840d01061e049c4936728de00e47ac825f1eb654dcb1c87911ec5003e498800f1ed5054619f88d6801f05440088009001e235a0a9c2c9094a109c494878f27124e7ca18400f859221247b881531eae07240078f67094a109cb44400f858a054c7ab81c90592018c7b88645109207a40078f6d089223d437b874510063d8c7b0890104de3dcc0e28f5883d30b247b880bb001607a47b6843d125258cc3c741e9810607a47b442c582a63d5c00485770afa3dbc162808300fe3da47aa84b90a8215b2162c1531eae072426681531eae15fc7b6857d1ede15dc4248f59042a0b147b3965b097a112420c852705bb0efc28142c5894a57e212ac44100be020c16684a112923e8ca918033076a4bf2059c011001202ca100c84911b905b62d085c6823b073487840b382aa545a008c0b31ece22d47b5855300223d6c0598f6705a23d4c162811d1eae07240b6411d81663d9c0088f5b122e009400f811d1ee608047b7895d1ebe054c3c38e46823b3dac0598f6700223d6c2a982d11ea60b140b681c91eae054c3bb401180223d5408f811d05ba3dac12a8e47016622e47b342dd87b63dca12ac0b304aa3d9a100c2011eb60b447a981d701663d9c16284631ebe3d84424826904c20b747238f59007201c43718fa30f06581a16ec2691ee210bc72342018aa6080215cc603103908061688f5303ae02cc7b382c502db51d4b388410802302cc7b382d11ea60184162807f039e05b47ad82fd1ebe21240088f6f09621be43c183bc802302cc7b388b500223dcc15c8f630d66009417e8f5f0402007c004884905ba03841688f53039e01fc03082c5020e1bc4382839f069e060429897bc85730bf415c8f5e85fb00447b982d11ea6007c012800905c2154c37e82dd80223dcc1688f53039e01fc0598f6700c20b1425084bb0df23da47b587830762251420542b9909205b47ad82d11ea61fcc05988b51ecd080642480111ee605b47ad82d11ea6073c0598f67058a041c016800901be0bb41738f631eba0cfc1a887070402060425884ab0a623dbc7b484810c6a15d2008c55301663d9c259816d1eb60b447a981cf00fe018416286f70df24d9c3c19409002210420b6c16d1ee108061688f5300fe073c08382c526ed05b60598f67116a154c1688f53039e01fc0598f67058a3d8413486c71c8d02ce1688f5300c20b14059816d05723d6c2ea8f731ee20b747aa807f039e154c37b87450f5e08047b184631ebe19041e183870c3108061688f5300c205b415c8f5b05ba3d540e782c500fe154c37b87af0de21c147b885d51ee609742eb8107005a006400f8025001208043b4834f06360b3c26f81810c32185c3bf85f3261a1a942ba82fc8ed30e7c35286b50c3212f43b480e101c61be216ec11d023e0b3a15cc0b305a23d4c0a782d11ea602cc19f8f63058a05b47b580f112123d7440f8f5500fe204c10a82b91eb105460a88f5a83c73dac2538f6e82db0b7472381531eae0b447a981e302c65bcc7b6827104d209bc4818f5f1eb63d647b5816d1ee50b7625080b305a23d4c00f8025001205844818f571ee617547ad833f1ec60bb44aa80e081670b447a982c5020e02cc25084bd096e3dbc7b48f6b03ae020c0789376816700b40598418801f054c00740b388360b447a98009125a3d8c48880b3017e075c0e481cf1ede3d5c7aa8153023a047c72387e51eb60b74a2b9515075b0eb47b942dd85ba3d7c162800928ae095c7b987270c861e4c3b484cf0c3215dc46747e585d21f92488c92d1ec6106c1688f53058a007c01281e31c8e545c0b094711eae3d947b58f712a6600ec07880b7122124b620d82d11ea60b1400f81d503c6391ca8b816128e23d5c7b28f6b1ee202dc01d80f105ba24463dd8f5f1eb619142ea8fa30caa23ca3ddc8e51021078e0a9844903c63d5a16ec2d11ea60184162891105ba0b7c16d8f5b1ec63d740ea80810f76154c379491185a23d4c00f802500121bf2477c4411ee11f96012801f001203841688f5303ae07240e78f6f1eae3d5495c811d059d1eee9cf93e88eff12f425b8f6f0a663da2383c707273e08643bdc33f04b10eb61d68f708eef245cc318e468d631ac433b455381e23daa1ded64f08210b460049380859f173c2eb8676858b0b3c1de8f73058a3d4c08c811b07b50b1601282c5003e002416883bd1ee60b3c31780e11ee2154c7b380c10eee391c2178161081e3d847ab878304c21b8c4a08f588eef) (q (ReplayFast.packedGroup 6 0xab415491252aea0e8460342fb82a62c4415682a92311054e245848924d5025e04b82a92c721c7c9cf86e70e82054c9fc93792349054e8b4815322cd025e8fc815323ed01060318041242a484c90391dd220212949b640418082482c881922122be486416a8433094a5a22020c04100fa0ebc24480970dd21b949cf86bf2c72461a001c003238646148e0985f237d000e17d8b110006472c24491cc85f70ab4154918280072c440e590ef226207440014251801a09448e2913f03964742128c2510dfe44648db917524d20bec8fe4251a21242ec908825123c51bfe03182c90dfe4594853914921d6075400146ff839646ac93092712226011424584a501cd0a3637f87070e7e0a347f78fd7001a072c7d3473f9f263df47d48fbb1f720bec7db47079f5e3f447c28fe71f3a0bec7e1428d80c61c1c7df884f1f2e3eac7bc8fd3042e01140e4828c8e0f054c7d98fa11f123fac17d8fc68dff3fcc7de8ff11fea054c7e746fd8d1a1ae237bd3df0d711bce8918f93055644c2377cc9703fe31fa1a8c37f071a337a17dc0f307420d4417d428d81060a3236fd17709123e82363c31902ad1886c0286768c335ffc60545c7ab9e2f022dec37f255e1dac1d340bf817e17a45f1457f805e0a6c15082e70b59154e2d78020899f179496044cd8c3a1ada254c37f03ee2b5a253d6e5266a5b82231c61b01b1103e3109438881b0fdc281440b8b3e5bb21e1c1f726590ef60fb95e0875b197ca7543aba46e479c1a8910c873f0b0c1b8944f09350da61db8480869300b400e813e85ff0bfc095812f14250bfe539812917710bf65a48b3d098e2c5a12cc25905c7144c28c8daa85a7022c03582eb2e710b4616882a90556465c245919c85a30b4415691dd09164782168d18b09164642006c00d1fae3ed41538fca858b2a9c0948bea84b337a42868db284ab15446f3421983ce5d7a0b5c1e70335057ec11815f201205ac743415f82ca057c7354201930a223a0f1c30d0c5507161f4850482a31844485414fa91a56b2078c2870b350306a5c838710024afc3b98611269102fe2f485bc816f4e046d3402188e21832008c4a703b21ee2007c2ed2a61003600691e305564682006c2ad0552464a004c42f20f500061688f53001e391c37f80010042040c7af82cd1ee60b247ad80c1001e391c078802102063d7c0048f6700020b247ad894112dd002600082cd1ee60b242ea8f5a800300840638001001202dca8a4009801e0024082802080130b447a98021001e1bba000c00d1eb600041688f530042032c0078e47001205847b08f5704c23d64bee839500220dbc1a680bf2e963d9c4a080f192e61b7205fc011000200347ad80211ec25f741a685d52e950046000802105a23d4c0078e4702c23d5c0658009072a545c2c58373041500360088f59042a02fc36e937104b2000401080e3001e391c02f814f001a1ee205fc0111eb2003c723803905a23d4c01080cd2a2e05847ab951503c6071439f8f6480230b447a98021018e003c723801102c23d5ca8a80bf0dba078c7b280f10e4e4d9c3c181510102020c7ae988b1ed105460078e4700420b447a981611eae54540f18f652a2e038caf48f6f2cb63d9c2149419038903c601082d11ea6003c72381611eae545405f86dd03c63d9402c8253001e391c0f18f650042031c06280110426001401881c5076a3d9a05fc001001e391c01080e300be4dc400687b9029e4fa43c8400d810201fc483400185a23d4c010800f1c8e00042548f5e8003008407182d11ea63d8c0ea8001001a4fd47ad400d85a23d4c7b181d5001e391c02f802101c600043dc86dd001a3d9405f803300723d6410d8021018e03140078e47002200c485183b51ed23d9c4058f70817f0b447a98f6303aa003c723805f0042038c00087b90dba004400489751eae02fca8a40019ec60b447a98021018e0044040808300163d747b480011eb208748ec8f65001a1b749b8877b117e3d6a006c021001e391c008800903c65454078400185de003c1178277004205447ab9515001e391c006800105de0b447a980e302ca3dc4322844100e21b7437087790eea1d143e783ab05fe17c47b986550c325bc44794151801e391c1688924817f003c723802101c623bc03840b38a1633b2010c2551ece008405984bd11663dba059c2551ece003c723802105a23d4c0ea8f63017e00240e78f55010e01b40eb8f6f25da0eb2010cf6b017e008410c8f5b0592003c723884901663d9401d843511ca3e8a059c0bf04aa3d9c01082191eb60b240078e471092017c1da80b30de6020c7b488e508364bda059c2551ece02cc20c80bf04aa3d9c01082191eb6212425b8f690106054447e8f628167003c7238f6b0dbe078c7b282551ece111405941e3807610d449d4151817e008410c8f5b05922124008800902a2204205fc00f1c8e0b44a8b81e304aa3d9cb2d8f651ed6003c72380bf004208647ad84350401053e0088009029e235a12acf6b004208647ad82c9001e391c4248982843308647b582e91ec6004400481551ea6075417142199ed601ac0048f71002603840078e471ee20084424801100120b147b385d5097a12dc7b98f6f1ed2096c0aa821904a90b16250800f1c8e11040108645001223247b984c109763dbc7b4840d27121e3c49488050aee083c7ab421983ae) (ReplayFast.packedGroup 6 0x147406b40c7818e080489e9172818f0354063887a8403597c06a80c700d2019c100820f040e147409d815e8403597cad4893300d2019c100851d134e01a44c981ff2132019c100850700d61ee4470833f2a313b2e9d296ba9d93147c06b4ec787de51121b5c67706d6614a70dcd650bce386a1a9c3531e92586494b4ec59ad254ec5834ec18c0e1834173985286a758741a98f3a9d775fbc9c196849d674bdca604ead8d3a19ac2e24ea98cda1484a4a4ea7a4f249b42fa91f29d47058478a4ea19d42068c0d0903a9d4300040cf8fa09d3f18fc32292289d3b33242f38c9e95372a6c71197091c592e96043969c820f041c5da83cd1749283e5018a130bce283a74dd5c517813a6604980009d273fdc948848924f93a4603e80831f0d14f629e84b9303d04762be811c902b184c40a4e8f8cf619f46e54e8d8a3a1412744d2b50a053a1e33b8e8589be13740184e8398f234a41bf8cc893b319c44ec4e818d6e15d2325c4c70c961844aec974b0a0e15342c04e7f8b2a07842c64e679c3a38c45f694b71ba9398e66d8a5b03fa358a0e7c1cf1e0a190c7a441cf8c7e190478041c7838e073c0e481d521b9071e73181c703a2426a731d84721211d3e3a78f0897a7064426f81208f1b0224b2e4367842a094a08ec4a301ea04743c6419383ca0d9c0c949c797a6271c51c4e61a56e4af4b704e5fa51e47ec2fa92829cb7019c024987e9caf01342024e55987a144c62b483d907a0002729d2a50c82488a4aec6b712ba1ae2728c657093603f47244295852a242a727d4bf1aa2145c6f44e4b8cde19cc2ed4e4989361c6c24b4e4786f22a0a719c0cd01ba081a714c4bb0a7d388628e95930a0a383e26d813e814f136c05345afb0e219c4a624293852616bc1164dd186fe1e463c883a49b7f1d242c14a938d3a141c5494d7b82ee1d6e1bf875b13a1348e33c962287d70faca224ca1b022328268fc50b2ae53456a8d8fa7033e3e3a67dc01730ad33c60948a3a90574ca42c1c7b30eda07fc99f882b0b0528d60948a348f6b17ac3da4cdf86fe0c54a8c815b2a85331625d847893a705dc4e94cc182c60e92659c1df0ded321e04282c294ef0e149964843908629dc0948bbc804b009409f4bfb84fe62120d4c177026606a25f5c63128cd14de0bb84d50a6e605a5f1c30d2aa92d3e5a78a1902662fd25e9d3f3138f271c5e98a4c863f089418f82ce97a70e3450d4bb9883601c25d3ca9f0bce2a9a592c1f10b7d20d69d781f710692c761d2876d0ede1d243fc94ac95d717ac8544a93ac0255ca51ed889025604a45dd49f7870e0e145a749f5b0622dc24f2c129105d276609092e28fc747443f191f293a7507c9d449d186fe605a4e6d7112fa5271e1c2837f1461270609488b30cce1bb24dfc30f2dd526ee8209503214d26de4db914f0c8245ea4dbc6450c7e454a4dad23123fe190c91c482f83ee20ba4d8c471093506a65e981a8913f04cc44f49a39a3e330447e8e28814f029c09f499b83ca1bda4c8d06122aa056c85e4901920234540fb8a92931b386cb418aa693175fc41924987947607fc52a4983abbe1512451c19f3031227e0fe882e8d93227c4514593870a566a0a4c1490d92164a4bcc38d268125d6342868318b123f60ff88fc8ef70b543bd4353884e0d4a4b9c46d313525be01a985c92af12ec4ab495580fa5d8a4a4c67f2561251634585da928303bca37493190164442496c5691af50b761da82dc92534bdc24d49258cf219fc5e842198a82086248bc0552685244602983b7092a1002484c54125e9241e173860329050256074937b012907660ec86a72b09240e09c813525c524060fc81ff148d23f6c0c93b90efd23de982869291eb539c336935491df1d5c1a148e58d16586c13095fc91bb07fc86b48d78792114a467c5192b41046e28f84fe821f043c08d84fe919305dcaab48bfa5ee125a45cc1f7303122d6345859f2c3638846cc48b38cfa4792447c67b07851eb63b294e90fc64aba361c0fd08cd08e633d932c835304cc0d4412787fa100c029849a80c71eb47844007842a018c156803f00fa1c7c00386e70e321b0c9fc82390626049c376486581264b1415a484f8c5a519a424c67b0cfa34f2409c47130f2137c0a08057009e5722408c5131b69202e28d88058a2634e2401d8870cad20060de820a8fe713ec36f46bf8d7e21947bb47e5b13a51523ddc05709f64c3c0a247b9a26642bc0b08ed88f5f0dfcbc6470d82ee07dc1bf934d0e1a605a3c9c12929551e4699d83428f1f1a1435ec6792765161630886430b0a1af23c3c67f0d9e1a8c3e18751312216e23c0c0210ce255023bfc51929711de633f97788eef19fcb6647758a2a52e23b5c1c306e660f23b4d4010c19174e2e983db044a0c7a3a2c44b07f91cfe2f385e51af11c1e094812f14791bfe34685650c6e1ad21b4c4b906d11b7e02b96df08051afe046886521560ab485942fba8aa1062168c01b00560502146c2e9288109460659442822700ac01796b3163a100a083cb93012f2e241e98b8a8083015ca194003af7e1a2c2bb95f1272e012403c869f2626032c06680e302024ffc13782690696050cb6f96d5033a16446cc84190056041c08981110b4e167c2ee9433093e577c98d865706f2245428486a5051a09440018041012e0bec1688b110396122c36f42d185a2))) (q (ReplayFast.packedGroup 6 0x7d202ec05d2e0e06a202ecd4f0352017442486890ac21ae41be853b19a60f0c528453b8d12158435c837d06f2326c669448da8ba15221eac8710f3106a66a78d4b1aa217941ea4179965a5a3208ec2a3103a0b9435b405daf1e017208bc5a7022d039628988b280bb05e4424805d1a7632446a08d3d19a25d245c580e5149e0de457f82f7046a14dc60e40e582ee201c9cd9681183901760bc868910920174aec95ab0a0e0394ba481a91ab604745cb41a990925d240d4848d19aa2e3c187955514a630841bc837f2f0a2c0c3a482f728411236aec85070d1212341bc853b023a2dca29dcd1d0b6a56e4558951d06fe2d4a246c4d52bb2141c68e85b52b72283c2a78b5283531a246ab8b93023b04bc54940e5992a13543f7879d0696413c5b3405d82f20174424896101ca06a408e8d571ab633545c7848d160514de1bf917c891b08d43f486cf2b6618442468d58823b04746b58b090b3a2e5a08ec4d50a6e120c2dc811d0a7516e65768b730b3b08d43c3453b97d22ac4ba684d516a6167473095b308aa213c613453799b22c1c5c98e610fd20c3c40384550c224e6c992837d1d8a347ca1241a9909203941bc81a9171e5b6c52941a986f22124072853719b62e5c0d48a5a8a6f2124072837909aa14dc29d854f82ee201c464939b134d14eeba68a028a6f120c424854f023b05dc26a86cf100e232436a93212736153429d974b2d0a18441be955f0c92566c1ac82c716e6226408e932c835307dc0d440e586ea03946ad8cd5160630841bf951c81cb2b842dc8cdb161230a41bf80e51ae20ddc52d85370a9a61ba2dcc5b909aa201c9cd8a8b0b7213541bb880727360c544f58a3b0fd239843de92af0c22115452c8d1f84fe182a64dd51d160116e626a86cf100e1f0c36a939b193605dc464854d2e965a14308837d0c920d5c1ac86650b720a9c5644c9b86ee2872570cd6b19b22fa45834a8b82ee23244d3d70d302d258664e8c7f12c22d9c09786a30ea256245f9496186ea2fa4570495f97265d3461247dd9932179464e47bd8b3222dca9d92d30c2256c2325c05327991676564854f86f228720bcc1791a71123639c87c3255616e413f85970c1105e60bc8d571ab635742f2817b8f1e30820bccc9302f221246a5854f15360a2c3518765091a4ca43fb85e502f630a22a7c84902f2324c1ea8cdd1ae61a8c3b2848d98560c541bf89d12a7605dc7238b0a87ab1e3c60f417b8a264ada0bcc84902f605e46ad8d5d0bca5e7cbf0948886ab30a42f28c2a8517336c2f28cdc82f321240bc428984fe620a0bdcd5702f3213c22a84d51daa4b5a047ce4b0bba12f417d405daf1e023c02e8d331a5e1354424880d264e5764ad585070696413c5c4405d811e05e402e8d3b2f6a5764ad585070696480c0978b8e80bb05e4047817b1a72117c1e984d52bb2141c02e879b0f2a1f6499097d12e7614d20bdc179160a023c69f8d35134d05e6582808f091a212469e8d691aae117c26a8d6b12c2257c40386cf0fde400496c939b0fa61e2436a87b702ee05e40bd854d14ae5d2c30883551db217dc14582891abe16743ee854f091e192c1ea80e926d512364248c9b1932324464a8c9d08be0f4c24683d308be1ef4b9d87d6811f34c469c8b051092324c0478d1f1ab635c46ba859908be13541e9879915164004b3c8691279d347e4248b051926023c1e98d1f1aba5ad46ac4d1f90922c14649808f07a6347c54d845f091b1b3c3a187890919347e1e98a8b1ae61b3c3e18ed2891b18fc246408f9ad235b46b58d5708be135480086cf101a1fbc96c817302ee1e2499387b70a9a295c76c8d5f0a16347c047848f024607c404681c29db300544b1868d2baa1bfc35c82ed294d3b562a6815e9da7568c32e86bc9d9b306cba68b889d9700acba94ec98cda607c29e94469cc31fa4b9d92d6960b213c4d6d2e11cb1269e6798d1c8c6718ccba5499f8b4e18b430749998d1a58ba4c9d28d25062616299911687f300542d084710c1a0a644c28e8507f251124c2c4710b4218341b19540813f027c24d497fb05603f418449699abe308c5088b0492a700547429299006124ce2b086710cd615142ff888a91a7234c33b48e18a3e2292469c015280122962b0858c913718b406c488b8ac21ad243dc3d319a10e461c886350d6d1efe2c5974a8f7318b472c86d7a5ee519a0a8c27f02a1138ebf7950127450f6636b858886ab1a3437e86b506fa18441aa86650bf1057e31695d481af1794c3b40d5884645ba035d3130a3e5912033c22f291900f633a8502802b035400a806700d625a41a5889b1d92254c01e974d11a501b61868687070e5b8440c881b13721d243ab93b1068901ae00a806b01ae0d2c03389a680d7019c06a8523134d019e06a850700ce4ce40af406780d601b4283893307b21a342ef85972bfe019c4cc43d980d601b42ee861111c239844d640678a0e597c4cf85e50d321fdc3df806d00ce1794a7285b682bf057c4d64201849252320afc06b00da177430889331cc2238206ad4232cbd031e1bf939d255d01a6b72801f8ea2560200ad5a9018e03544d3806900ce005400f84e3028a057c283820107b2222a100c06900ce005400f84e3028a057c28392b70fee1d24bc288a481ab25fc063965f00d2019c06a815f130a048c47088a5126601ac0338eca81ab) (q (ReplayFast.packedGroup 6 0x384202eccd3021257646a7805d0a9e0a2c6a5936f26522e343b683ab03ee592c1b88b0a8a9f0dbc02eccd30212576402e453786fe153a1aacb6717e628d4a55409d8fd213fa02ec09d02120d5429b867b12d214dc084809d06aa01745288d4f0bca19ecb6386bd101a4ca432e865f0d021f043d985b7192635241e481f503fa4cbca78837d1a8e161446485792abd14de084809d06aa35ac6b68d5f0a3214da1aacd4f00ba0d5404e8d4b14a219ec403939b0b5a327c6ae817713a230aa2d6c67b100e4e6c2f286bd0cbe1984bcf8c9302ee23241ab854d06fa1bf229bca5712d635b42dc8d5e875717940948d2286ab135ca6d94bd0ac2517a084ccd300ba04246a583550a3e141c29b83ab0cf6203498e836f1846562c5c8453780ba0d5428f809d0b5a352a1aac50706aa352c283867b0a6d16f63468b030ced16e60fe86792b0259a43b986450751042608495ab10910eae0fe83aa8b5b141c52a8987075719ecbd7970d26590d5642a8d74851702745284109813a0174084851f1a96334c33d86ef05160d2c3d7428b943a16e46114109813a141c08483ab0fba0a2c6b68cd914ae357cb7b8c24851719ec1aa828b12d20dfc64843ab8212027428383ab0cf642a44b443ab9932336452b8d5f184a0dfc0fe83aa8213042404e834d06ea1ef43ee86ff0b5a1e8454d83550516353c2f28a5d161607dc14382f70b7916b631685ac8f7b027428388f68b030484206803082130274283805d0f7a147c6a5867b0fde1edc1a5882b0a9a04244b187af193a323c2c08c968f5f1ebc1bf8b069057334cb42868906fa20ac58387ae92c7258c6144b07861e201c99686ed2736261c0cf959a905720ac64b49cd83da4b0c1ca496999ba359452e8969265d1ef6583809d0a0e27343ee87bd0cf60d54145837f17d23246a8c85e51cc527364b5867b13992c1e02e851f1093141c04e88f70fba1ef46a8867b10911ef66b68cd9184a19e41bf87bc91ef25ac33d88f719ba29744b483c291ef610c47b496ba15235b22d6c5ad083239624b4cc9f19ba0dfc615448592d225ac24384851fb525ae91d848b1fb925a67ef9245091248f244ed80d0336159c35c48698d724bac35b482d8d124c4a04ec373013914deb638d50813b334c6a78d4b10d20ddc04e889d06f25764283867b0f5e25a42a68b0105ee08d429b882d184525a633d87af2d0a0df4bc6896892c7308cb438c1a8f5f2e443d78b52913b19ec377cc970dde435a434c09d0d124c4c02e410999b6333c9ab8cd6813b0274009896b12c60ddc44e837910d1027604e810906ee4dbc5838c911c9e0a2c2a68c9b2e3a386a64dc5e51ac607fcbd28d629923357c66c936f03fe357c6b685192f491e8664c87a11ad12fa66ba8e1b2d0e34da583c09d1c9e42a46a849cda15233746ba8d372d0e35924acc25b2be9245e31686f48f4335ac66c8c250f422c1a084c377013a01741a6868d122e19c433a84d709b61364727852d02ae4304669810902721ad63f4825b1b31042604e8e4f0a5a493c346906502121ad43168d972eba4904923925126021f7466f8d50922f01744ac8135027202741bb89cd0062089448b834d163f09e44828274939b5bec58f4959813a5c2c02e482584f2209413a4905820201e23eec7dd193d0eae6b68cd915ae309204ec05d1a960ddc64885650ac2159c04e8123026a04e44ac8be9075627343468daf12061adc1bc80e10c2218b454d89050bbe0bec97b830b2b820c943a687d91b265f44c308b00920b096c3f485d28ed7627417d43ab80ba0ddc04e895917d232442b3813502aa15941a692372186334c6d7887122ba0e84902895b1d450276346837717d20d341d58daf01390eae043808900260eac482409d97d21adc1bb805d19220d341bc85670ac2159443880e10c5a326c33884db09b21dac6cc809d04b600c264dc0e109fe140cb7d965b06d25b4c9e98c950ba60064ae0986c992b09d44ad827897d33b8c6488567051a0e540658be890d361dc4344c918dfa5f6c1bb834d2fae0e525f4c2df04f52ede2f28d4e94a7575c2b38a5280bb017469c4015802a3a223c6c0150f192e9600a8ba4972700547434b81802a3a124ecc01513b1245e00a891692bb00544ae4903802a240a401c01510052cb600a93f08ed300543b44113802a044a584c015294d2c0e00a92e28c430054310440f802a103a4a8c01512a12bb600a91d8801f00540074ae1802a52ba549c0152f252a2e00a929a8c5300543144a5b802a428a52cc0151acd294e00a975494770054c024a0f802a52c24f5c0152f390c6e00a831a938300545db49a7802a2e024b0c015262d257e00a95be92670054ae648b3802a5432450c0152a65226600a947290e30054a51483f802a4bba070c01501c100c600a80308fd3005495a405d80ba1fa441f405d80ba20fc44c88b306e2228443886890d3a141c5808b8d03ee5c82459c899114220fc4388ecd07a604ac344869d0a0e480a450c05d06e6294244cd749107d21c641f974912bd212699487f7256e307a41fc849107e21c452e8b9912622702438d6cb171921261b9805c907f0dbc02e47e9ae922dccba68c048f7b0f0c52b4787802a5f52324c561297a5f8c2a4405daf1e01721c7c61d0ac2222c499838f0cda20fc40f94bc8b7307f486b454f83ee04a4450453b85ee) (ReplayFast.packedGroup 6 0x116622c8685263d116622c848f13fe28a451589e72f222522247c4590cf2123c1e484d1178a4be45ae44d1ad2a141c2858b67189d123e098849f0d9a114c283969516b1116633c845915aa2ab44f385b52e5d116622c89ff046a28a222cd78f026211641e485b5269e2d7463986cd0d065674283845288b319e422c8bc516ba166440387d3193d116633c972e86ab19e45288b9e850b0fa49ed94f31a6d06b6269976e831719ac4c141318262442c415413182620ddc22c4131831604c40d6868f0bc61cfa0d6c1ad091e062c009880b02621a3c39f98430b3e56842838d3507f60f9cc0982850d1a351c33b825b0fd10a160c58b01031604c433c828516e62e5cbdd8b9a835b123c0c5880b02621a3c39f98430cf2201c35195a10ea61d442838d35035a1a346a3824f06aa2e34a748cf1275d06b6405818b0d1e04c439f81ad308656842838d3509a2123e0c5880b02621a3c39f8b0d0cf22b246148c05143a306c17b8d9f10c906b60c5880b0d1e04c439f8b0d0cf21fbc389878b091e309c5648c29143a306c0d68c2289a319e40c58131100e4aec1428bc5172e2e6cbe38e96850b202c0c5868f02621cfc1f383fb0b3e0a12247c18b101604c433c86a30ea2123c347873f161a167c33c8bd707920fec1f3828517b22e5cb2c8a0288b319e435187511a3a11640c5848f845e307222cc18b10161a3c098873f0b3e2f5c1fd83e7171a0a1635a976e835b024c263848f2b86115422f83c91842534c26b854b024605cc0d641319056586c124818b101620ac586961b045e571c1e4868f2f1e008c61a8679184e2b2446888d5180a28746168b5318364ca434186a32b865364b33886510321d4407b845d08b217d414286ab0652625c1c584d102621b1261ac6790d461d4460ed6e51719294661a88649057307441585070d22062c02e8679183e334c2c78a509a3b062c60f4cd1900e4aec9e483870af64cb260ed4bf1057062c41541938ac2064a0c5c51b0bd6062c42a46b5802619b435a4849af7a16420c9c1930d71062e0c5910b03160dc4bc785e90d920c1432886110a364afc9644227844e587cb1b8f268c4f6024787842f247d062e40588492c363074327862729060924009894f2b8e0fecbc7868f0046586c327862506f6604c69c8cd10192062c1b6931b001e1642668c013199d3076424961b04922124405859f12ca307428a978f0d1e571c1e4802316524ab453d8bc11abe361260ed78f0ddd2e2e6088c6518e623f45fe42e98d1a188c99995d70ace023c1748a530729163e1c3858e95ff3044514932f18c9212628d95210bd23142405c80b2216202c2f18d1d1ac62e2c60e830d10923504668952115fe1bb40b488f09acb146cad04d63909234742f58db09abf19e4ae1843d1a49347668e880b0492202c5eb83c90a260f5268ec5131a3a357c5c64d1d9ac621242f5850f1a39358e2878d5f97b6202a6add7eb1a712f6e4a4822f17b53566b7d83fe9a3b54845af4bdb9ab22f5a464c7470ea64c42424c8490a0e1a3c5b3966c9093202cb0d824910165e3cb0d8849045e3472424c80b0bc6202cb0d822f0d1e5e3c0118d5b0a1e23248c088491aa52326287868f11925a5c5ed4d5b9016571c6acc3c907a9202e405805d0bd617a46f7978f1017202c37748498a0e19e44248c1e9aaf0f346cd4849870e21225b9cb730bd62e0a4c1c6710ac2260c4454d49819a0c221f2c3e50b81351e2cf95fd076a366269ec3ef0a3a34d60098d351a7a13f269fc51d2b2634d469ec4d909b634e269dc12f0a26178269cc731049600c269bd30d089934d62e2867109f934cea6b8d089713037426096fc9563158c2c84a0395622e24ae18a029a5f10bc2138e749a3f004c4af8ae10b813476a6b8cdf92922ef2059c0b319fd336e0fe8dc499b35b741934cd78cf24cb264fc64f193e3942667cb2d0cad32862898dac993f1844aed4c9d9bc64cc49ca498f931e182a64dd4d3307e4e8a64cc4d730f1325e3f48676992720ec11a885c99230324b744c8f89ae19da63fc3f108a6012428248f7827a23da612c57303ce152a5f9c671120613fa5f4c12903ee40c25dbc127092d1b0e361865697235f7c1d24b6780262c1e2c688030b29295e02c96a294a3146c6a94a4f8aea164251ac513175d27464388594939b141c4a449878a3237aa4b5c455295125a609583ac833304440cc49638a32379a47bc137006120169d591f527751ef631c863701c1149617b85248f5f07dcb9847a185de5f321a8cd5106a2307c3d08805192619e43de87af1a8d0d461a88a50900b2014c22458fa65a07c42c748c9a98e293a424d32d03e216fe2df93529057548402e94d718590d4660f8c9300ba0d443d08cd31a9654841bb8379171a0c5458082351055163ebbf858e905740b40b1874a8f7b201c1c692bb27364d042a687bd302d1f76104875b0a9a1ef60b993a28f5f19e44e9473f8e7e2edc6a5473fae3e0174616873f0f1d1e8602e8d528e7f01746b7873f1aed16b6317863101c10d462d6835118091bbe4ba95a086a316b41a88c7e8b7318bc37584b728cd16b6650837f302230b22c2d539054115e6aeb89cd26650a2eb2d85dc80bb352c145805d19a619ec0fb932d06fa4cca2a7c1ff2de90a2e60f828b14a2352c1bc8b8d0757503c580428b86ee2942084c3c90246)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x29aa2c4c1430d6a162488581312d9e102c05885130f2630bc56681291d311ad62c485711a4a2f6c51046918022142c249440b8496102a2c4c6910bca20ec2c486910beb17946504589aad20044a9083068a17144c6d842e385c658542fa42e38a1604c417183ef0b3e171411789cd1a69142e2c485e514fa142c2c485e50a321e4c632450b8b1217942b886f885c7142c17196508a171ad436280b38166142c61e46c58ae2288a2c4c011178e1624362478580222f1a3bfc5e517851c160088c548df3349451446c5802215c46928a2c8d6b1a3c12c8d248d23004462a8bc705fe52aa334c793150116fe2f284d08b1300444b1457b83f21622268c5191bc5124e008885488bb004c33696d30fd110561868bfe86ab42f40b28f08860f311c2f28c4285630fa424f41ef872e082c0f74011acfa0042142d3311bc507d69d596e517f90766228845308261012059c513188101a618e8bd2802300440348373013501a6098801100d2004c0ec851d016507660088377026201a437780112986261c1b985070d2219e435188070ea256640ec93af2b72048ca6d84ff09a619a42d986c91939076665b8bf7281e2b8a0d0c3f107be28ea078c563165901a600980690d6a0044034813100261bbc28380b3915e2744312841529a901a6008837301360b8c03495c72c360f24117824929ae0f5466f406980d2535cad095210cbe31cc61d9049189501a600881310d1e5e3c12c96cf2a420dcc1588b8b00d2312c6368c0318ee2b7428583d5050e0f24b93967880d319e440392bb0d1e1a0ca6b887d025a5cd435540118022178cbc780688137575c99981ed277901a603480110cf2026c52689fd14622a94403939b26960dbc51c409b813601a4008867929ae4ca440385070eda4e6c0598b9106de271a059c011148e27a450d80f106de28ca04dc069150a02cc034867926521db43fb881901361dfc51340b380d219e450d8a4326521fdc96e406980d2004405981a10dde0dbc283867926521db44198b908343004403480b30cf2535c28393290eda2e441b797fe816701a4699850716cd01a6008836f00d1026e3d08aa080d319e4034809b26521db43fb881903420bbc5508a99265a0dfc96e8cbe813701a431e867926521db404d81d90166146463641d983ee0e92059c5191071026e059809a83435f341d183a906fe07f465f40b38cf25684a6b866114fe23ec63988f915ba300c63682f105ea0a1ca9d81fd2b4a422c057c4b503b1026e33c94d703ea31b2034c1310cf24ca43fb8819013602bc3428355101601a2057cc191182303a04dc0b30cf21b3c39c880727364ca440c87f705de0c1c04d86852b42141c14280af034209941aa806926821aac2a686110bba4014a5496ad19fd06861cb867904160d5403493411fb245542bd81a1275232121aad2dd10da346a059c2b10d0a02ccad042b19832303c58a8c08813730445638bf11826166414394c90562115404993db180d01a66468c1915fa22a469340118262026cb67978f2b8e0f24b0d822f083618f42d885ed0f921f2c3c28069178a004433c8355142e2804a90973119a20e1c28381f10b7e28321aac13101365b3cbc795c70792586c117841b0c7a16c42f687c90f961e140348bc5002219e4994876d0cae0bbc1aa8bcb2f9a2aba008c67916aa27fc4468889155a2d8c049868309264ca4a6c88652cce03dc40c845f08ba1fec163960500221aaa034c09b2c3608bc33c806929be288a034c1310136586c11796cf298601a411786790cae0bbcb4b8acd10ca30ba04dc09b0d8a2804268862326660df46de46c58136004c268862326661ad41be86c51b7a2df2362c679265e2de2268c13109a2026c5ac86792652206400986c50706200cb2946c58d0a568433c86c515862abc6688aba8d8b2f1433c86a30eca1b145ee8b7d01e24f245b5854d064e52a474d46c58d0a568433c8bcb19a22de22fad5992b41026e04d8a7d013617d4a0789f08beb288c04dc793013515561868685035719e43518751064616cc0d692d281371344098801303564ccc35a837d013619e457f81310cf24ca43b697a7158e1b141d2409ba666575c0f6809b09ae116620a856c8357134422c863d0262106c33c93290fde1a8c2fa876d10321c4c3a885ed18e630cc56a8c6f11da23ac60887cb0fa21a0cc4b80930e0a20ac1d49819265a06ac17882f5071606042aa86f8905707c40fe838318c917d62fa8ace8d8b07c40fe838315a517d626886790d461d4436787c3046a252419483230a0e048c33297a10b75134633c80130bea134450386c526660df435a973716ed1b165ab8679177a1a8c3b98b7729ae0e1c2838b910d89202eb4c86aa89a317d42688a2114de503c4f744d18bea471c2fa84d10cf21a8c3a881290651134611a84d1159917d628996510bea116433c880b29be11642fa84d11017287c5148a2b2e86279a2facbe30be91ad699995d703da294c9de45f5826619e4994880d0fee4c74993975118a11166098978f08b20fa49ed8285093e1474366844f082a4c34a6984d726ba013cb77857330d51166bc7867908b217d434295a10a0e2d9c35a86c5977a2ddc6688bb28d6b19e4bc78459101a4c742fa96e52f1e11642fa84d1861a13422facb5718965c0c341850716ce233c62044d199261bb2247c5072a41) (ReplayFast.packedGroup 6 0x29fc7904b7d8cf64e4a5bbc3cb30d2186c8c74b73a45a109c9184b6b805a2bfa5b3c0db01920c225a9c47719312d1ebe1932910322d16a7e8df6961338ac3098e22960f16b42ee4aff88ee600257ec46f0c191136970844c954b2a947154af3b00637fa564cb491c5a332463c8dd3132e38c2563d0cd083a434a3a7c74f21792b0e6ab8dc895770f3c1e88b0e955f2d042f38b48955b3a746614aa5953e382466189d318e1294e5298c74954313ec8e44a7fa4de10d492e4a458a663d0a4ddd179085245d2221c9bb086f059c80b4431886229142218437087a3caa211caa114fe108c21a92629543496c78c842924ad2a165428e9490b3144428d8a748873214442c907488632914550843908623d22550cf31087e4a2214fc02d080500de01b8b44845b037c14f822c948b29145508433086a3d32550cf4508764a8a54cd5031d292a1686a8435219929fe78d841d1e3d291e5218a4694a738bc7118aa3198e382c33d89d294a34bdc1134a4da5ee365c3074a4994b61832239c5ad04ba519c23980e0948f4904b068f1085cf0b9c14d4a45a5164a142208f2c9467015c20147c5a8e2189a1a9c02d003a050215bc2b7289500de59187c5168100d601b80350001089e1138352839f073c7a84a31946237ea313c6271465290eb088f0f084a3c2a51cc215000e623216dc2db2552489c32192a294673c549268429248528c62f38df094534e0cbf786b88f8b0f443e295d293a337a40fc8a828cc70a1c59145b78cfa1b3c3e183d10b6e198c3cc48df8b2a39fca50441187de34fa1d8d13722720ec42084241ac2e08c41fa9013093e014400a8241015203342409314916f594c2268e7f26b1023eaeb8623011d228e2c988a3275d21ee0dd8594904f08bc3fa47a792ea1a52392c0112e3d1b0e1e7887a8d23167c34846b58ac2575232fc3f529a5123e361883e82eb05d435a8c5287530fa44e841758d6a0f543478e5514520f5435a801102ea302c28c851b0a0e19e45118c1f189e07dc46c83ef024653c462688271a462fdc1b78b5882eb28a41ea86b50022302c28c851b1446307c62781f718a2237c2838679091e1af499487ef265a0f2432f89750eda1c4c3d3837d29e23a342c6972907524ccc62681230a9a18441658c552aae14d423081af116e05d43924a2987aa1ad43478e5507aa141c35a851b06ee28a40088c1f16b253340918d2294530f541bb86b50a0e00445ac848f2a4e348a513c1f915e528760fb89c0942f4bd41934a03827204d457049fd9cfe081a4f8c251113107769c097ef03ba16424e8d593092e243cb2948eb83ee23aa4e6cb2f269632e24e0ca4903fe2a5247cc8f903ee5c3c68946f9aaee1be2089c68f0e7d009e013811284cf12e413341938cde064a2d1c2df25c90f962d183e4930f01fc74849838cf23a3a32cc4d92f51155e33f8b46875b19641d641d383a6155a4b4c03f2c69078e34281e28227006c08941cb81e6072a05ec083017923e652281ff152123ae0ff8a0c91af144c65448d584b608b2468d2691e4a108c93041938cea064ca5e481d903a1772460c66d2f55222606e8c9a8f971a343e5487d89f22702436d57d160d215633a84db09b227ac19e482b8926564a405d0a90d1e1e3c72a47fb87a20f3c65147eb87da016e052805a87bb0f741f686208f972c0c64b47a1847a091c19c809c8f1719d4bd4831711ee103451d40e58cf24ca43fb95cb2912197c3428c4b01ca28c23c3c64324e11e162b089270eff32cc35c47058fd6113a35ac0110f1d17d685486bd0a324caa2dfc51d07d253cc2268453261a1b3424c449387e20f7c47b87e91189123e33c880d0d7a1f0432e86850b6e314222ecb0302610f5600890a885c7104c22642db9d3e394a098c25b04ea09e411682db00ee0c22092d7f529f9004622e813100220b8c1ea81251a7a123a22ec2e3026204940088d3d08b90f56098812500220b8c69e83d508bb1a3c72a42e3824a0b8c22e80110166123e33c93290fee1a5cb0a8bdb187911761718125002202cc1eac59f2e460f241ea8c3c85c70044a618130802300442f2812518a106b633c8969263d049634295a10022123c2df81310926123c34280110bca19e49948819024a0b8c6f681ad1be653f41c38d00824b004433c81310926123c3f7878b26521db42f2837708ba37b40928a7d1be61ebc68041258a3a22942c685670b2a07c4103812500ee235a092c5e51b0e376c680845f024a0ea20d6c0130a3a2fcc34681ad1a8a1e1a22ec51d0eb253cc1f48c7f08ba4c3424b44dd8b52104c1ee84dd30c9124e24795210bea0042247c493091e04c2348c68d1725124e249868f04b25482247c3ef091e34d2334c68d0d69124e09880110d0a34f4ad0850722161a3c58c97e52fbe23c20d6c51d002618e43c340118022124c0088c550d220044382866906ee1d8c6fa8def178e16640d6842a8e0b04c469e86908df31584362c6ff2baa18e4584466980222a040088c5500220b8c33c8d0503ee4cb41bf836f1971043e08781568b131d8c2c4449392c6124a2c4c8cf18d10b8e09882e30cd2162469e9615263e2eba334c5890efe1e142c4c6690bca162417181310a3a31fc3478679002634f471086a30ea23144bb796e508ba1fa4117844704b6318a334c0110cd21c1235ac6390bb5162635a85890a26)) (q (ReplayFast.packedGroup 6 0x664227807708e62c1a0c6d43319060ff205fc353146500de1b78281006e178c1a84037817e05d4140837506ee0dbc01b822f0492091c0c68983062a108c1e4840312e63214529442386de0dd414080bf006e08bc124818d062a108c24b4315930605d461a8c93062910fe3088c2088470dbc1cb80bf050205d44418331a5ee2bf20c6c037048e08f419d836f06ea2bdc14080bf01a2215400a84ff031a6254a9482630b221424145418d86de0a0405f8037067605d44418397031a138c3a7418d86de0ddc57b8281017e0dd40688037067608f41248247066221540c6801508465c4c24d8e4927a22122211c33b10aa13fc2838247047a00541e48249045e0dbc0ab8b90831b00540ba8883072e0edc52d88890202138c2c0818d121216449d0874e82030edc1b48d91090103460ba80d101a6185201bc28106de02fc0ba888306ea0e5c1bb961b0202260c01b83c9084610fc19e867506160c64c008a53154a559c6198aac887f0ff41e4898306ee0dbc519897314a62a94518956688470edc201804d04e74bdc2958931172d00deb0d82810202260c1b780bf02ea220c1ba837704e600dc19e867506160c64c008a53154a1b3c41b87c32f465a2c6038aa6806f09ccb0d82810202260c1b780bf02ea220c1ba839706ee00dc366849d186a49647f286a30eca31b4243925a806f0a041ba836f06ee048cb0d8497186a09f478c925b278260b4220843f18e600da139c27306de0ddc1ba8281017e586c08086cd08460cf4185898302ea220c1cb849f186a401492b925b062a20dc5ed84250b6d108e1ba837704e61b340808af7017e4e5c24f859106a65b72139c28106de02fc0ba8883072e4bdc2114101817e2bdc140837706de04041398485009a12a419e867506326004981884900f112a627d84a8890b0dbc0ba8883072e1214287c33d0632055c3a7448586de05d4441839727fe13ec1aa4273ac36022c1db848509f609cc254d3970b291216045833d0f162222139c4fb11ee39fc2ca825b294209ca080c0bf05020404242803d807a0cf2242c36f06ea0ddc091813d193205d424b80b109090406140836f017e05d4441839701164bdc2118101077b2154281410182ea220c1cb813d00f2142408089b51bf503961fe80e506a102fe10080bf06de0a041bb8351022e0e5c2958bb2822f271c386812b0a1d03961cb80e50a5624c492e40e5986a045c561851b0bd6039208bc3cf0ff60f442f4851b077a33842548a5e817f2bdca1d85a705020dbc1cb837506ee0d4450f885509fe140c28383c9022e08bc11e83310cee1a0405f8b1f15da4bdc488971308d611c4527952b0c120f6c5b987e2980f19ec2f48e9d0bce38c463c89d31c19293e06d8251149d1f8e2f9879b18221f8a58fc5a717d654ac3064117943e50ec42a850306de169c1ba833d0cde0c5c18c8ec102ae296c97b804d022e09f431892e521a1287e19d813d06de0dd41998c9b04b62c7a1deca1f18720ef46034c9b8b4e50ec3f48c970c124b3c14d982701965f6264bc3db163d324e33d92fb190a2a6a646ccc3050e2d02642d2f90629320e201866b0afd02fe36480bf11053206834906b085239b263bd3c1093d2bde1408c7691132bdcaca88892cc531de1b7852d1c9e276a636cc6d194930461368c1098eb30d49154c73a3d246941558fe49843220c18a8c270e8638ba4f1c61900c5133e2858ca1099e20424efcc211105276e1cb86192465248637788828c2b18ec30a48858026022c044839713b6220c753461581120e5c4ed88851242278c4ef88830c2931b66748c39162e4d2c6d04bdd8e161d9a331cdcf0cc632c257ecafd17b6495c219926295fb49a45ee9270932f3fbc938848b24c11e666618e2b18e22d044cb8dca89cf1b3c90187990f86139a2bfc57f15f9304e2948c12906732fc68d837f18d9186630c883291df1a1c35588ef1035186630c838d2ffe320a0bfc17f0882582c79c4c539b86374c2638d7e8f373c94938842924d11a4e6e986131bad143e36488830e1a143c2f483d109e61e6c3ce87c30ffe52cc3494c35986a314c6e54c6fa34e49742da9272862b05d44418314986754ec557450f9106143c38646ad95e615ac8f8980b2f861ab218accc318e2388c18a8c3298c71834173860698a70f341e88d9c986b0f3c1e88d7e932f265c7114c33998654ec5a04837906e2c8a4fec9fd0b290e9e0ba8883130637fc99497c3272a309c3b6854d0c2219542c882ef03e20e9c6834c2d82ea2d1699488191bfe37ecbe18b44985337fc613d7c326b5308e3648883183a3086bf28e55070e204260ed37321bd0d561aa923298370944972827c83df082c0f74c199a5a387c9978aaa936f26dc63c97311a5107be33d88f91c7106669ff81990ad607ba609c259246520ae3f4882a982347cc90882a91fdd2c1e9ff8397033215ac0f78b0702ea220c579923498130e5c1058c0582ea220c0314bf3819602a25f8c56b072e05d44418af3246e390c92f91a90b6a2a925eec41d24c12f6e213842124b52f662f485eb1bdd2f4e39f8cdd18560e1c6bc4bb3926248ca41bcdcf2a7632c2386c8372ff63202242c4850e1a299a5cdc175072e220cbe7922e972f49bc790842924c92e461cb8b9111061d3a5c8c975017e2bac6f7470d994a30e46c7870d19d12e2e06f8d4894ff) (q (ReplayFast.packedGroup 6 0xb4205fc27d06de00dc1a583090a5600dc1a580bf022e0e5c198810e84fb0dd401b834b061202fc1b785a704fa0ff42bf81270a564bdc3f0433190b214446eb8c4919f232c46e7868703ee1a4cbe04309806e0d2c4ba873f17b21af217ec3b52cb6364420c42e389fe1f84336867507320bea168c5030cda13642dc8419044d0afe97b945728cd09f6295843084eb12f46c842739612389a100cbd31aea35b466e9789161507be33d9730817f260c5e98a5d07863372058c377006e0d2c058826906de02fc19b852d033313fc098c66d2f5902fe1058351072e59b4297811722c249cc47c80bf026102c61bb80b082cf110c54c8e7a817f17ac2f489a31c2502c601b834b017e082c19b852d016105060a08a9b155a2abc14390552282056c85a41419e4a10dc8b241318bce2632087d26f1e42110493940bf806e0d2c1b783772cda14bc1a883970416045c53f8f2122c202fc0b3906c816313fc72784db02ae39da031c847093500f622590d0806f00dc01e836f0aba043c14085e3074d00f60878281006e0dd41b7803d079202c40318175026208bc12489830f32321470b8dcf0a1a139a098c37706de0e5c01b80b100c605d414088830416050419e40b1807a0a04087803706ea0ddc1b7805706a60b442f187db080a04c44c18e490c9e05d422a843e807b0ddc1058281021e00dc1b7839706ea15bc4c1803d00c605d444187991322203435195010f821d940cc833d045e091c0588657057e127a058c175016231b47cc8aa321ce29d20ccc37704160dbc1cb8281006e00f4031817511060506363899080c70dd41b7861b079604c4329952d062e0cf201ec10f050200dc2b7803d06ea0ddc1b7833b05a204c403186cd00ea050424f811506a60b8c5f8406382ea220c105839727fe018a098c61b0796609c329410f807a0a0401b836f072e0ddca61855d02ea220c08781ef18325c94613410f8cae147446f403d850200dc1b7839706ea0ddc5bb8175110600f408781990fb6161c09841998492091c1fe8403076e3942098c2812c360d441fe82731ca1043e1b78375006e0a045bb803d02ea220c1cb856f06a215bc1408c750662125a01ec28106de0dd401b8b7702ea220c1cb803d026220a41b782810a1e092432783510332043c1aa41998c4a1f1201ec28106de0dd401b8b7702ea220c1cb856f06a206641de803d0052031400988851b2e54a4468419986660cec09e93ff0fb601e41aa84f7192e193a098c375006e0dbc5bb817505020ddc199833b00ae04dc27c8825192e096c442803114b60f8c64c8b9a806f0ddc01b819905fa0c24350837506de04c410082750676092422e42758d4205d4441839704f209f412e92e50b225fbc031420185fa04c41bb803703320c24350836f040209d419d845c861301dc22589fc84eb08042d3943b05fa04c401b819906de0dd41bb8275067a19d433783191d820f741db8e5704fa306c5b3815521a109d610085a728760dd41bb836f0666015c1a982d10282101408a881318c611ac527829b0c120f6c13a8b67192904c601b86a103320dd41b783df061203440d084930b5604c2184c3df2876169c0d08493026308f409842fd8502066417e83c906120dbc1cb8c1286130ddc1b789c70e1a220c449812b09e61e743ff83ad0d2d0bf60cc803706de0e5c1ba837707de0bf40ba888303de1a8c60c8765168e38b469489cd18f10bf61ba8199006e0fa41ef837704160dbca1d85a7034204c419d8b1f10aa13fc22590d109c64e0406e853e82630cf409888f683330a040cc42e3b0d65b74c3c41998ade0dbc1ba82e302ea03444418199077a0f1a0ccc36f05c605d4441837501a200dc2b7819906660cec1e3851d06110b8e0cc80370ade0dbc1cb83752876169c17e83bd08a601dc21182e3045e308c24292330f565f94830922b23fe13a417b850b1ba512161b7803704c6141c22485dd0c2211ca171c375006e15bc0cc837708a61b342d38077084650ec17e83bd06de0b8c3088619072e11cc8d187aa88e718644c186ef1851114ea1d803703320bf41de856f06ea0dbc229845d845e308c0ee83970e9d0bf62d3943b06ea0ddc1b78333067604c417e845300ea01dc0a0842305c604541ed827488a7169c13c92cf0c12175422742fd827a20aa171c4230c124b3c13a41998ade0dd41b7819905c605d40688883077a2b244c186a30eca2d1c0ba8b4d02ea38bc6668d2d269631f2171c36f006e066417e82e3045e14142b7839704b248cc3648c1d11050b8e2d3943b067a114c33a866f00ea0b8c31042fda876066417e823d048e005429442fd833200f42944199806e15bc1ba836f06660cec0cc817501a2220c17e8309078f260c5a24309827a04dc22e831485fb0dbc0cc817511060dd401b856f06760e5c1bb83c713061e6499486a310321d9418486cd05a2127c91882a118da0bf462983d318e50c260ba8883072e09f413c982d16ce097463b8309089e40143568c9109190f1e1b7819902ea220c1ba80d1006e15bc19d8333072e0ddc09e813709ee082c9ff81ef160604c447b8413078e115460492372462308460c86110c7e2bbc4c689b683330cec199803706ea0dbca1d85a70262066418a825913b5108ec158308862b04f454541998a520dd419d80370666169c098943b06ee0dbc47b841316a6) (ReplayFast.packedGroup 6 0x2c412382430d1a28a42df83a70cb20f1c6cc81670026276218ad5d72666159c9de4101806e1a343c2828b06ea586c1d680370d1a065c2028375045a0d54514828b020226ac19b850509fa0c5433888d4866f0fdc19b813710f90cde27f89d911aa1fa2080c337080a040401b86ff06ea08b432c8481092d040601b868d032e0dd41168a2926ea13ec08084f527ee55ec2c04405851600dcb0d837507c71bfc346827506a61584324899b0df90ef6222849e86a7341c1de835287870f0c68343ad93060cce68383ad06650cf66f88dfb0cf60cf468340c5818a01e21efc67b274d0f766468e2287b713242628a60877b0ef46fd4333a65a0ccc74143d99f06407c0004093ac12405203bc20b1a0e2a0c03b8b3101263e9c7cd85b51f210f1e2c5877e87870cf46fd43bd8cf60ccc1d6c1f715050e9e4fe80c50f410e662b3839486ab1bd49af86b686a72a7c0fb8e09153e330c6bd8c708697077c35c433d80ee0cce351932d0ee6592c574837f15b50cc61f894d2832f065c0f281e70d710cb62b49814863352340ba4309907a410a17ec3cd07a2298a15fc2bf01d50b8e01884770ed10b6ea43817483b307fc0ec42d18cba2df215fc67103050a2e1b7803704fb05d413ac68d0c5a169c2ed862d0d1a057c14686b684e7135c09d98788343135c5b59563006e1a342d38c8f062e23dca6981a12e1508e6650951e845b1a34316811683b307dc4f940b184c261ea01bc5e3006d01de0ff81f7152d00de01b836f00ee0d2c116888280ef01dcb3e822d006e0d2c6ff8377047200dc1a5822d016231c44478a2e816308e401b834b06de08b403b855d016209cc55189fb03b22a7a139c1f7074a1d6c3b681770eba411c2cd86630fba377a058ccc30cf602c211cc0370696341c116c077040315740ba41d98cf622a20e9c67919a10666419883910e9063608681d2828307fc11c4131b09e39ea06aceb72c4a10d406a410f83fe0f6203bc5e300ed034608795a080af015c5d140b78446207203bc37500ee00dc1a5836f016e00dc1a58175110619ec61640b782ea09cc0688e27168231c47158d2111ce5b8203bc37700ed02c651b83c3191501de1ba8077016204c4283803706de09f41a581410c2202da0a0c5a70282176c2ee866d088a140a098c037069609f403b836f0c3204c43088199040104c62d3813102834b3c3044131ac8a176a08bc5a70c124b3c2ed40b78c321bbc100407780ee0dbc01b834b0c2211cc4c189df031901de1b78037069609f42d380b1050601dc28380b7026209ac13085dd0bb6104c22289eb310a1a046c08397045e308c4c1827f2a56036c9c08da702e656846ff81170d4609d49ad87650c820d6466441318b4e1824058836f00ee00dc1a585a70a524b3c2ee85db08921a0413b82ef30564b942c8854d0c32260c09840b78b4e182496785dd088a112424f897f04ee091c5f9952a80ef02dc03b80b1006e091c13781d880ef02dc05885a706de00dc1a58609259e177420d814100ee09c422389fd04b20e5c16d89210459050696782773052076205bc28306de09f42d3857f2c06519c304827f259e244c2ee81412a5627ac06d8197016d050605880370696050414586cd088e127a145c27716ce60ac97293811ced09d635192df0eca0d64645422da4ea49cc8d391cf18de57ca100c2011c562d3471897891a590806613867b1be106664ba867926b61af46f985e51a120f0c554418d899e30a20a0c3971306277c72a97e502820f0c541414191ae142c07284cf0f0e4eb2098d2df272a3422087c96309a217942fa40e59942179428540bf82c2431a058c377006e0d2c05880bf04e209bc134810f01ca013403c80ff0a121644145859481cb00dc05f826f04fa0dbc1a580b104e209a408781751106050407281310a050506af8849e822f265c938921124f2190c6d2410f86ea169c19b836f021e19d433783170632392c3189853022e013452441178b4e3664014801d15fe01e400a97bd2d4d043e1b795f1021e01340c68079033203fc27a85912f7a2dac4d88400821f169c08788c10a05043e1a883970a56045c4989273241a3fb48d38bd9055a2aba05fc377017d0346b8b8d20817f0dd408780b1017e0c2401b834b040209d4068836f072e220c17182bf04d60984c12822d0f36177419884ad0a12138c1038140857f02fc13a803701620d2c184810f040203441b7839711060b8c116879b15362ab45578287057e088c8f784411dd10afe13b85dd0a122e249e2422dacb63644a3840d1806e0d2c19c832f027a04dc27d84f90fc20ed41b780d1160623dc167822d083109d601b834b0612043c10080b1017e089c13e82dd04ea106213ec337006d08066ba8a5d19ba35e46158d730c2620c2087c375021e169c05880bf061200dc1a5820106de0e5c441827d05c60afc3378319065a0bf40ab85df0f36320413292cf00262abc3c595bb01871afc0ae80c2857f02fc087803701620d2c18485a7040209f417184f506de220c1cb82bf0f362e9c168824704d609842ee86312a560cc45b5802108010cc65d38aaf11060e5c6038e27154a348417b8e3e85a3169c16882770bba108cc1592e50c5e03f42c88f992f7a1504a1e8957304e00acc0042d18b4e4b3c1ed860884fb0cbc27d84f9057e1f82087c0bf006e0d2c1b78351066e)))) (q (q (ReplayFast.packedGroup 6 0x3054a07837115f104b61b88e5081634f54724402182ea09d4096828905a21a1408485e502ea17cc05883070b4e008429b85e51996246448d81f2804319ec6448d2b13a60e3468796030042184413f967a825b0a2416881750162521c183861b0b4e0f2c32a960304fe0bbc19a93ad197a0e1c0964335a81e0cd4684867b13a633f219ac30515bd0b4608482d116b10c1e08485e502ea157454042d182ea09d42f28a230402305463d89e517fd0a2608481d38bca08045e341098f1e10dcc3b82d103a60a241b8833530ee0424566428982ea226c4f341d3882a0b440e98437060e0eb40ba81091a4604cc5a78c3f02ee0a24a45441585a202c40ba8471109d0eb6691848d2f96048c27483c90a0e1414510430786a628b4aaa8109188d0b46bb687f70f4d074eb3e82db31021a0c34281d32cdd06ee1f496530a3a564c7468595121e06ec24c421b86fa26620e9d87715b902c62d88101016106ae28e83ac816302c40d585e51b12157400841ab85a22e7c058c0b10356053411787f50bca19e4215822f02ea61a44a485070cf24ed436786a30f861d4419183290cca048c2dd83c9255a02cca6d844c835705340588201045e1fd42f481130cf20c1c36786a30f861d4424940b1835602c40e98458816310540ba81ab0bca05342f982012e22284c5af88bd117607cc1838bed0a3a61ec0588c7f0436093220ac14d082a08bc33c880d263a5b94605445d8cf210ae406931d2dca315220ac1ab0bca00442ae8b82871f505c09f4353861e1052168c827029906ae0a6822f05a105360808319029a10ac0ba81ab0cf2378c53e8c5103fa5cc46f9932f305e0dfc1778cb706e2552459588f11bdd06ae215845d0356127418c814d2f2a05d433c8df318a20d4c6f780b113325dec5954353861a0e3c30e83532b3a52acaaa8507024613fc6d6449d863205345e141ab8632053421581ab18a111760a6831914f90d4e338835288570c640a68d008533115413f860c83f70f4c2784109a15212340848d228163226c05841ab8d0a568428386790b1d05360fd8101040205340d585e51b2a30dc5d48a650d0a091e186959683570a640a6c1fb040204041238459085611742aa81750632179422c81ab061a1a14347814d281e12745f181fd1cce2c84c3d889b049e3744657449d962629ca0d5c6850bca2a545f181ab1b8111762f285888857179468242478f1e080418c81fb091a0f3c08983d307925c7c0ba8c0b0856348c0918c59144612740fe85a70c5a1174a69824688bb311c059845c893b3104a698b04890b5e3c68441d382ea04045ac81d32f1e10b60808bca83a718f42f994d716f2074c50688ad116207ca215c10116b107ee10081fb085617946c4442b83f6040421598770f1e2b2c1b882432e3e10b2215c1fb02021e3c5aa41fb8202121418c85e50ec60c1c215849d03560c642f481130a3a17940ba8c1503f631ea24ec3190bd2044c2f287630cf24ca4406880703561db498e87c12736305451688a317fe0dc456c823509270ca419181230cca5dd4746442b863217a4089851d0bca05d42f98a1316be2e0c45e88bb03e62fb40fdc9990b2a0df40f88cd683e719e4b98838725be07cc0fd833926a60b3425a9582860f17943b181750cf22f1c0a696cb060e3754186899930f60df41279384829b179433c94d7101a4c74993814d19ee0c1ca3c8a72829b0f4cb3a814d09ca28b421585b32dc9090e1b88242890b040418c848d07920f3c08984851d1a048c6918436890b1214246c67931021974aae448587a61af43428c3c83570c340d5442d975a30ec6758a69194e1a14186837f15ae203c0cf842c88e711cc5ea4477a90e004209ec13d30ee5662068c76301a111ce548958b18c9117633c977c88b317945e3445382022f1a221d3050d3110fe0808437ac2a1af2218cb19194261dc51a43f9b1320fe2133c67104cd0c7e7549354806f00dc18f44238cb21602202c1010ba50f8e080940a815f0b6405743c7ab5e254a0a4c11102910b4616886bc831b12d40c643c38d2a61dcb3743ada9e222da1d3d89d2bcd011e02381c2873312ec43843638c8e5cfc308967e86a73b24303433d8ce2280c28143398cf2232a19bc51b1a610cd60998d22866704cc9c3963a86571bfc316868d109e222c29f4317acde1af214cc78f1861048614c8363024200c20d6c51303590c56a4680108523242ca60829b01be14fa145d4570503089c227805c84e72b845c942498c5a242a123c68d2baa1adc2ec81ed08b10476a9c811c847b08f45354243816205d2120c67313b108f626a8a788343197c120413d8a322ca209bd445002104061b7803681374c6435b403d8bce16da01bc281006e0ddc1ba978f051608f401e8db30cfa0f0a03bc641307100f61bb83750136090c11e803d0486135c34681a10b0a0a2cab185e3047a37c409b813d04e6040418b83351476296c4b98d8b30e601da01ec20b29b6534c29684e300790686121823d0341090e01b823d0af20ddc14585e306ea0d4a11ec377006e178c1ba828b062a37c433d833282032c0c34687cb0cee08f44ac40b18c5a62140af972905220e6204dc377065600dc04d80b10516040412182490679040614580b12c360dd419e40b1806e1a343c2828b006e0c54080824904860f8c3468197075a00dc19c826104de) (ReplayFast.packedGroup 6 0x510435b445bb072116c39b45b78eda5b8a2d9c101176916aeb678022841f13c4107458f845e0c522c4c2f72d3d14261c285088b0322cc3c68e808adf07dc2ab8c6681e303c435142e383220b8a29ec67f0db6199437644df945e04cc624447f89f660ea23cc2c9055a01f403284a50e7a13144b4445d88ba11e456390d488f3108421390ca88bb434c86784332191113633d845c888713c4a28820a869b13d420140c381860c262218308816b006cc2c407184ca106c49d913b04d644b410a8071016a45e408082530e4e1f442f8868f0699107e26f841f085e109c75e441fa2de110475c43b38a6215aa1d5d249090e3f8a14dc29b0b850ea6a6092e126150d4633c86a3083e1af21a3c30d070e5d921a1c12f0a1a160c157c7490f2e59da0d4c12903f231aa0b2c2872bba4eba092c2450631042e0928d4b021601746a9867b0c22334c99488192dc2307a092c16522162c040928d4f183e16c4085861102022e3466981a90bde5be43f387492a9906a68858b01024a353c0b28d5119a6307cb0d87d10dc61f249b882f702022e3411796e52d3e1d346a987392b564aac15a826f04c209acb1c896f1dad059660f867902020c6446d8b8c824b586c1178c1f0216188c6a9861102022e342538cd28217042c0b28d4f30d24bdca7781250216169c0808b8d1a96307c1a89491075505960928d5102022e340d48b0102ca035c6a5416582022e340928d51183e0c340b287f70e920c8c131c22f06310596085890b024a35440d48101171a2c04a608c1f25ee4c2c3468d53061a610c13f933d29720c54502822f04c2098c12783230e9a1d1c39c8753055e0d1c32081651e2d06a6885863d024a06a211bc5a730d24bdcb6041258216169c36b96c0821704045c6810b1aa200440929547183d04960858d51002208bc18c805d1aa64cf43fb81012a7a2e32085cd4d02022e3433f8cd30752354c2268d4b0b320d0c6a7861308f208dc60f830d0d0e0e1cb8281252af22064b1c87490faa1fc438f95892fa20ecc08587b088f30ea46a98cd302022e342538c1e868711346a583a91aa604045c69293160208d41a1444d8752354c669868b02022e342cf910b0bb62c0460f824f061a4c443aa87492dca08bc11a961b1a950d0e60f8cd32e665a7a092c687024a0d0a1d4d24b00b90bae75996c2852719b4149869c85a746f48da8ecf237225048cf42938cda4c4c385829309b2135c33a867109ea14846cc82fb0bb20bac16983a90c761a7c1328656875313c402e96c5044d0b4e3858d990416127c23c860d06f20dcc9674293ac8613d4ae340c5802e0312133c51d07d21d642ca83a9038a127c33a858d1cfe015c24b81bd06f603ec16082bb0fd2099c1698292829f61342c640f18ee61d443b288a281cb022cb6480e508fe11e406680dd0899039632b814f01e203942b78eb12d92022c6ad83050a7a14fe080837a8a7b053c07880e50ade3ac4b64808b2e3634e226fc9bb1d8512b631384ac829f170caef864e81e3137c2e196c9011603c40a744dfad9219c42d096dd0a8d053e2a384df1a7103c62a0853d029e193caef82bd120e022c2b785c1076e016407881eb0972200c136826b13c512e618d836c81e312e40458b2c81cb022c32b864f115e12ecaef85c10b8614fc02c80f10a8203942c840f181e2151c11f8b808aff54b43284579896207a22b7d4872d9211ecb6e84bb0d7515564e081f9143a345a29bc9030a05054e0a995351fd514be10e852f0a160fb40288499120e193a297d4fb0b425992142c2851be5143e080834c85370dcc10e829b2a5a1becc12450b843a040412645098cfe184c40a9329100e20649cd86af0a66164a280d42d17d654aa27cc76b083113de33f969289e714740e241e981de0b240f4421f9d96087a278c1df03c25a12274d325051a5d2a273c441084e3c6a14fc019053d1396b21850089ab0b7c99244cfa0763af40ae90a0895b337452e8be9173112a633f980e88570fbc19e85c087b30f64048841d1d424394750954b20490f6e52a83db152909ee065827a83771474b2981bb1cfe10ac2ba449d8e622d941f2803082ff05fc94e42ab8556477a249c54d2fd63a6a235c1f714f5117633e867f1769116652d849a889b103c327410581460412221c001107a0ab482942dd86920b7221bc1772b3510c61a48658885703342358e48866314740e28057022504e609c8330882b08d439d43c787a22e72183c5ad0bb5023624b849f08aa023496b8b25035d04f60448c8682271d6470781c4814f0fa43ac81c5014e127a072c10317490346100802106f203943478101069a04f428380d1004216c499b8307022616540df8205093601e497b8a42860f0084072813d0a0e0fa40e281c1093d0a2605296ae81cb04f42d880e5027a04042d88430827b00841bc817500420dcc11686ee81a3040409e85e50b62034209ec02106f204f422141f3afd60f1a084c7e911a50086080802106e20a2420a8175021208040f985e530f6093c59797450e8e1d4c168c21b2cd507ce0848201004205d42f982d1082a0c1c1b885e52f361794215940f10fe22040f9442ba81e27e2183c41505a204242f28201060e05d220ac109040217940108b59075a0dc456c43ad8bca0cd611a845c860f17cc45e8a13117607cc5f642d18212080401085e51706)) (q (ReplayFast.packedGroup 6 0xc34b7093c9276a4c4425a81cd28d9027e04f948c85b31b543c487c330b60f3c2cb8362856b057486a42998d165d04422428b8d1616e432c41d18d16351c2e241518d2a1fdc3fe87350daa4aac0a896f8834b599c14c94d88347201c35487d30a9a25ac2fb4193ac9a08d417b82b50cfe088419481a52eed010e11a8599061e0a1c9d5948529ba1d343a380430e721f649cd9657307217e42fe942501d2068c24482d9095e07443be418b950a05740bfd087086a41e209fc3cf0bd21232067d7f12e790266345869f25e2571c4728445076a22d2004c5610d1a1bf400480cf274500262b0815f02ea00241b8868d0f0900260bf813f09061be404c800902021ad431c8561114a1bfcabb8577031624b40708927113203fc51e852b20ce39ac831841b006a132a0c5c6f90a7d05fe004850e827f1bfc2b0815f0c921bf434680cf83ca0d7a04cc6f90132167c080868d0326323c0a140998ac261ac08088a50d6a11fc37c8193027e050c02484d70515002637f95770d1a2294291892705da064c17d86b50c720e6c07080ff1132158437e83ab11c2057c1b78ebb2b56040404c818b0c9219dc2ef881f0a86098416180c310ba00045808131019e2c4424380091ce9026645285610d6a057c47085232aee1bfc31c839b01c20eac493868d05da226407f819305f60dbc3c28ebb02025b4cb8d80e30d4a15dc2418371093a0a7402e822702fe50cca92803301310f8600683091076179c17f40998a62030c42e80010262026437287a907c2075c2ac43e1a022110473243ab8206249a1cdc4f115610d7e1af86f686df23842df433b836627c2193c70714010b8e193837905c50c9e290810117921484406931d1506562c62b430596ea155c9b041af8aae06ba171c5210202203498e8b310a42315c5e485211356562cba28a83085637c215fc67f0fdd0af6241814c856f014450b429187de04da139c2e7052109b63459312846f186c11b425fab92135ca6981b72a81060e2f5971e810b0fbc46c851d00aa0452011c023010a16442ca865704da586cae3818304be596c33695fc84db008c04285910abe2ac46674229969e0ca20f5c1331b99051e1e6810a819f420483f84411ce502c6217810a8047008c0428590804702142ae87310046195cb3e96652f1e586cae397bf081609b413583e10162033c0f381ed03d612e460240b18452034c2ba4023804602142ca40238046051c28f86508047195c32784c10aba008c2b380b11659008e3988657060a5994327810127c2008c0f381ed2c36571c12f965b06f61c5c1b64229af7a20fa0a3c085028e249c65685912afa15742474147810a16542c881470c9e56a42608658828f16ac0a3961a831f137c5b04147810a1644abe855d313e126c24f8467076e242455880510cae20fc15e839b06f605d4441833b1f322a0a042c0850c9e22bc0a3862510e1051e0c786572c36092c2ae82b72cfa040404281030c9e22bc0a3837b1c662e94007963d097217041f0894f0a5502160c786570b16586cabe95af04d6004c0458085010e49549269249221a0eac2998970831f051cb0d855d0b1a200c32b80850116004cabe826b02ea25f41d5924c828f051c32b96492b51051eb0d866b19ea1a7a096c39702161864273409f8afe242a044c0dd0192036c0f08ba51de901c607e827680a30dcc038836f06e20144238809f07f2142c297824d0e66063a028c147025a243c038837106de0224126890908d209cc11483e300a2016424f4273843a59920c7ce25092d051e1b8836f064e3942044c0892b5e5c6c24e408986e201c411f96650112243c72840b182ea26aa044c3e500e2092c0c1831b093a0644044407186e201c41fc85c316ca19c4339866b0b4a59940c1827303225c6c044c54b06da11a40a34071811201c404fc471057e1e042a9860b05c6063c04f840e80e302c4044836f08d20c9c2a0807104530c9c045866f06da051e0f68cce80e302241b783270a820dcc2368469011611541b88803199e07b41b684b902ea19cc18e865700e20fb41fb8147009a366420c82650d3e12b2038c5630c9e00cc18581eb093e1b349e094d30452113c2ea8279083618440ba863d02ce17c43e886e30ae624049db80711cd115ce2b987430dda2f0a2b9c743107508a63398d9904ca4342044c371016211c4b32822b045211a40448663121e1a042b98563199d1a06358864e8ae70dc41b980b108e211b4331890f0a9a5994015801b08d209fc32b864f0c2215cc1b7953902ea1a0434596ef089a1b3c35487d91c5e364c715457385de08ac1b8909704fe15cc1b883730a9a006c06480a906de366424f81750d021a2c013936f0d522d345f7976b1c55198e1b783268163126c1b8837301610cf69ff972d0a0508c64b283f504620cf20ddc51d29e606ea32fc4331cdd1976095812916ad139e3cd84e724c610bc78f40578a3a015c0e2432b865651120dbc04f022206dc09f46598b3e1704a3888e4849b00bc00e824c8ca31a2cb8095c6817f3c9405f91648c8f0e1c6d142ed90e2158444582ed0d7114366d6850d1bc518c644191548c5f10d408546218882042a30ecc250ad5185630186f4890314c424045f5855a0b3432080948bc7111497b45d39c520a4227ec30d1192562208ac143027e045427e45bf8202050a2ddc6892e96) (q (ReplayFast.packedGroup 6 0x94c66083408433003c04f8755041208644f0810130f62f1c12782d0843308242d3800f126a14ac23183cb2f1e221c0dc821913aa008c14d842b139e214c388947a841305d4007409f8da2003e49a8209013e003c03fc10110ad003e04f800f041201fc03e81f70252069c388931d2b16216a04fc101114e003c0fb809f00fe01f409481a70e221c4c98e87712b160ca447483ab2d7d086603e808127f9027e04f800f00fe01f404081f702520b7c3e381a70e224c74ac588f3004623b2104c07f01020dd4104948b114d08261b8890c83730404461409f8202229a007c841135214bc0074083825e0d1a03dc12f1b55003e1b9807b001e01fc041807d072e24d404f8923118e0e1c0dc409f801e01ec49a839700fe020c03e809f11f60dfc0dcd10f03723fa204fc00f00f624d41cb8083070a390403f808129e901ee03f807b0a9a027c10488ff119a4ea49c889788413040404f807b0a9a01fc040820911221504446420986f201ec2a6809f043208ac65a88c703fe0822115c07f01025ff4a428687045e08d4b0d88ec843301fc040855310bd027e007807b1d62273c491894d00fe01f41cb88fb06fe3e040df81ff21b901ee03e808100f6027c10c81b91f9108661bc886f121a086404f800f06f201fc03e808106b21d8439c87d904560a341e589c528ee0acc6cf89c284570de4007809f04320b942a8807f01020d643b087d90f121ce43b283a104560f1425c8939128e11c4a40892a897301fc04083590ec21ce403e949b13410f1603e808113ae526c4a143a187962674115c083010208aa172c07f010601f4040894d110e248c1ac87610eca1ce43ec949b13c20f2c4ee822b8bfa196c3514219801e157a04fc07b06f2027c2ab85430d16161204fc3790c0a1854967894480f70de410c861506f20864967807b054208ac4a2407b84320de403f807d0c0a01ec7c691212236193c4bf91070c86268203dc2190c0a0de403f807d00f63e2488f864f134225fc2ac910480f708643028379001e0b94146809f138619ec03d42e585ca193c4d042e58afa131c17282df129a24ac2a8960312710b9643588872c06154443942df80fa020429f428d80fe01f4040828c843301fc04090fb043243e2146c93d139e32d443b89c929a25264a4d4219810201fc71a800f00f6255403f80810afa06fc86d407b80fe020449e89cf29ea32d2007c37900f601fc040868905ca595410c828d2d0a5d2c16f90fb2822003c86d899521f10b7e3018354851b086417283790d121584146932505be020403f90f512aa040426685ff037e25fc86d90f3074223fca45889485bf04041d3895500f60b7c2b496dd01421ef216fd75d313a4bd2146c07f010208641bc82e50ac225542b190f90d6643f40f6837d1c6a5954344810100f615b414683c50142038425c82df21e6190c44089d7117a0d4ca9d891a851b0a344a2456385ca0de42b086b331091586b2a868906aa180c99281ed30fa612210cc2e504325a148cd81e507290b961bc85610372158c1bc868900fe020c04090f706aa0b944c7808300fe020487b8379122d158e1bc85610d12040403f808301024c942b190f7221e0d541738601099a08740df897f21da438c88183a110c6225411a96b1127d158e1bc81b90ac31a24041807d01023f144c383550ac25a14992817d0c023b022b0c07d010602047e2881f130d157e49a89af070a24322acc641223911f6004847c8aaf5b5cb73819a8a5f040429788a68aa7216c2a0c6872ff914be1b98541130214bc1b9890c8a5f14bc091806a8a83229c097852f121914fea4d97972c9514be3af96608a57040448688a700fe0204a4543ad875a51fc4678cfe892304045bc43c386e600821d6c02106e600840e983ad06f22b8a1d6c3ad189e5db43fb851911fa1a5cbe58c592f1e1d8a1d6c1750be6074c33c86852eda1a8c3aa87ac85b7179422941d383a60b6c0809305078608042f28dfc83a70404b4d85e503a6080424841d383a65a6a16dc2db30ee0044a4383ac8923503c62a42db82020b6c00885e5290e2f1a16dd0a90a3204045e0867905b661dc2f2849118d1009600b8024899f262c5e040938126133a285c50f041645744e8802111f114061cb863089cf1824662860c89bf0c8c5e04119ae5a046433b44d58a2e13242bd44cb8cba288409789fe85bb0b7420c44c19142257203cc079009a140a111c2c3044609da1a5c567069632b225cc62901c21adc16f865285c30b8426a44af89e25b120ecc1d9144e27a2256c4ad094645b2256d16f095645da24ec05907c50f7e33d86a307be1d44c48448f825e37321facec702e9067eacd819f275d0cee7ea80f701d239720d9c2c7042e544a0d0c33b036638ca02ac3f5034216bc02a811488f7595423d448d8a020c62236c80d08d34c743fc96e50b1e1a5221ac679085f2034215c319263a4fb208ac1150a09103e4a78a588817167c0e842f990760f3c1e88a5f02522e72176d32910321db44068757070e5aac1d282f905d90ee6a9e85828533186c14c433b83b60cea15bc2b719b10d361dc834c82af002444e41198232055a090c31b02410fe614f8a48806f175c01b43f7820238821d5c2ad19cd0e6e33e90d686df1cd4485827f25550d8e342969f070e08bc18a86d286bf19fc4068dcd263a0f245ef832885db) (ReplayFast.packedGroup 6 0x1c0c0b7855b03aa03640d34165af3e34340a5c2630bc103e6080806f17a25e7c28d83f70d2d036607c8180817701bc547979f0202146cace8a0a80df29e420f81b900de3134a3c80d880df01bc0b28cfc80df06e4110851f07e604040a185071b5202ec380816f02e2052c0378c4d061a4d8c1e4843b0315088608082210132107c2208a0b17822f340fe867b007a3784b988b5a8883107c110809908821a9401e868900ba2a247008c5d0a2e36fcac5444194f231346f09479083f303452081010f262dea110c2211a1634440ba83cb02022dec52094b719da3b1c18c810b045e14544258c0c844308846ec43f7924a2022110cddf079608840ba94871bc216841fb8ec702161dd43ff87b712ca145453c8cdb1b050fde1108175290e378434183f7083e2c4c536441fa90e040449294b713124cba1fbc1750202282c0fe892504422d6ca4397311bc108866ee8cfd02022efc1fb822114f219fc0fe84411bc20174264841f1bbe33cc9a244418cfe07f41418a7717f108861fb810117822a1c33f81290442133a1fbc3f708821e4c0dc444187ee04045ad8c0d18b6317c33f844088b705d46ef44418a760dc4568441f899214543da43f7944a04045058a41151a0a0c54681011416290433f8a8700ba132470c43f3825204bc53642918bd60a421e5c0211bb50a46148810a83f30f440fc43c78132376a1e2c61926b5015e02b8339804234020c1c1830215015e19c802100ae37ca123c10117c9015e0ba884f1cb2090c01092f700ae29f408086851786091c6f140578012015c97043398d0a19e49d9817502020ce41e282ef2b3d0f1631e83870be60084342892f0c8e5f343b787f90eae4adc1e282d72cd62f0a1e2c4b50c2e1f7c3e6851b0bd90ce633c96ab070e0ce40108101153a51e45e3405787d2015c1fb43ab900a1904b6843398c820ce21d4cb430bca2d2a1acc67b05e71a8c3a893290eaa56241c3981d02b64cb216fc12909ed079e0f38bc0850719fc0054131826234bcb104007800e0bccb154249943604cc5a842438d1a090c0ba862d2982092497b930a8493092431682832c365b3cae3821d07520fcc16f895e8487090c1d683588497092c18c409b86e6090c1d6809b06b35e541ac409b8d1a049418c823f07560b9c04d43ab849205d2121c27d06e605d4121810106f6620c1ae8998874351140ba433395962acc587833313d90e6e1718528856b0ad47a44375820235621acc8ab2b410d1e96586b88687570407043418e164e2a195c30d18150c76151810a81cb0e5c072980685db39f473686a71cf10b96b7093c9096a0e1c18687730ea21b641d183a52dca4c4407981cd05290b7e13a831d0d210b4609782b38dda199ca7642af9782385c59e845b1969033e6d580cf17810a8e0498167083e110421388231ce1002e00582ec815f002c057429b80165e2a14ac00b28d90a3600586f08457002c365421b80161cf210cc9d103b2074c47c41e7acb25f9a04bc5650b01023e04b83cf078d00f6352803d03ce017420d95a904ca023a0f3c6a50cae00f20f2c1e503ce5a12047c689011d082648e8ecb054505960fb8a78807b00f40808bcf00ba05946dc83d118be0c340fcc5112e7900f60b28da900ba144401e4165837205940fc8ddd00ba179c6f086891bb233f4626830d043208240ae886906fa5d9210cc05d099237843448a2921a907e60b28de11bba01742f381f9095e082602e8dd919fa13240ff917883f3059402e8ddd0bce37642648f4882cb20b46f040d9abb2378202ecde102ca036402e8e0d1a9e35f4701868902022f3c6879787068636e202ecde102ca03640fc805d1bbe1a249aa8abf19fa3764080844d11b907e6080802303f235745c78cd51aaa19fc46e41f9af6e07e468880231c0a04045e88925068636ec232958705c608bc33897b109ed07e6011810126aa07e45bd8bc1176207fc1cd41f98cfe008c9aa81f91b56237467741f980461a7428380bb2e9e160c6ec40d99bba11dc06c417b979e2cd4c3b8e0682cb05ec0b2812502f605940fc82431bc107e61d68dda82cb37840b28dde82f737840b28ddf1bc206e4593817b03f218b40ba41f981ae05d40fc8d0d18ba0bdcc3d824f04365124b3541f982ea1684a6094fb135905ee0bd87b9002106e60808bbe82cb05940dc8cfd02022efc3448abf1b521a241a18dd8837305940809769171d0596bc3810a81b35e7c35e40bb825e0aba05cc2a9055a463204fc41b12ed00ee01d9468810310ec085407f97825fc426f407d954e2a8c3098aaa80ef07e471b95a4808701dc0b2400f8086002e04f87f70412003c295800b01721a1495b86950bd601f4040807f1136219c76396cf06562c6a03fc07f010201f410497ed110d01fe00789350172027c3fb86850d2a020418a822f00fa002c295881904120e1cb7086110c820a548be807e810301f4005800f126a02e404f87f70d0a1a542f2852b1032082443c889b01b25d1c4ea407d8016003c49a80b9013e1fdc34286950bca1db410482f72f9a0e8c1be807d1332275203ec00f126a027c3b680b900160bdc1d1837d2f9a01f4040949b0e6e08242158999037102e6005852b126a04044468371299e216a005c8e3013e206449a8219070e5b8404f87f7126a003c95b876d0eaa08242f9800b017602e430b87df273e))))) (q (q (q (ReplayFast.packedGroup 6 0x1e5c2768667064a124202eca3f067201a467f851900b901a651f805d0a360c64085810101090176080857116f1013e47a804e80ab59cc628404fad9e013c04e810100de00f402a805d009e01a46f4404f89e60ac4027851d00ba0404089405d80aa0fa402e83770602099a02ec23107d20174282850700aa04541d68de31a0232dc2a78c50822b04049b783e900ba0e6c282405d8462017404ec3ad00ed017609d812300aa017203bc4d12a3d017665d9553179101561b9805500ba0dc40dd405d80de01542b5805d15e6143c4e8820b22b501760ba8055075a0fa4037944512ea00f414284d100ba1fdc3a487a3020211cc24b84550a6a199c5e1959714f901561b8807700aa05d403783e9067a143c10582b10d9a43441b0930702bd01de1f4851d09e6127c1b8887a80ab01dc02a83e9288a37c202ac077020237c402a850f13a2082c71b82e280ef040419881010cf60fa41cd81c517460452037c09d00de01dc26b83e929a6558c09c8135141e16f2037c06f2d9e02740ba81010d1a13741f494d30246135cab18077027204d41968903006216f411283790616176c30887bd0142126422a813f064a2f2209fc1750e9a1f6409097d107ba17ea090c1751bed01de037817529e6040428e850707d2534c287820b056237a40db93a30a9a01dc541409d87d2534cb67809d024204fc3998101071d04fe1f4809d00de0484a79851d2d9e05d42878219041637c48ab91270b6a142a090d4f30a3a01bc04e81750a1e274410583710a010366862916302c23c8a04ec3e929a60704158406f87d2040412f406997922a0c0d48cba80972f240948a82808716649d7874d0e720c3c11a80432b6d011e085851b02f500560d380d9002a012c023810100de0314af89895013a091411f87e9306e05d42d0944500d200242ca84e7027e5ae4550812080d3005403780d92a5262540ba94452be260dc0808047013a031469c824506f616542c88aa12fde01a4bde413f8b42063200ac06f0202011c04e801507f6059204ec349202500560b1804702020dec03780d902de05d4c4c85a1027e1a3c287801509ce138c0348d38802b62642d08015043a1fa404e81ad270204820d6c10b01ba1f1200ac01529a60874273413f808e1a3c287806f020205d42d0985502ca042c27d813f148d069ea5f817b814e03641178101021625245758bc682df2c34037413f8832174425b94c0808f01bc0ba868f008e511439883fb07ce62642968a58808f1a3c287816300de05d4c4c813f01b204040b283e707f605bc5498a59026a0dcc023890b2a5a54ac967827a808f168408582e71b2e50b427384bb0012061c0f98767008e189a0b7c21100dd05961d0806e82c70494037413f846201ba06cc31900dd029e085851b07aa01bca4698690c365274502407fa7760a9cbfc406f80de042c09f806f01a2042c2f48337215101be62886851aca042a02ed4b91be500f667e8101177e017401e806f0aee01fc0b180a701b1058e03f805d01b201fc03781ff007a01741868687070e058c3c8822f049e376c18f840a80ff01bc0ff81a7007a08d49eb816302c901be02e83c700fe01bc0b7805d034e08d401e97bf021613bc6dc8589187d01be0b781a7046a00f402e806f2f7e0a6408584ef06e632ac85f8db682df09b402e407f834e00f411a832100de06741b98cb500fe0c3c3a392bb0ea64e6c0b78c5a82c70c341c3874a81e7145c085403d81e601746f0803d1bb503ce04c805c814f029c1c3867f2f19029e1c389b31b565e1409787470e9213f495d876d2dc24f241d183a505ae073425a80f30535026e11785c880bb377c0ba855d08b6377c080809b014e343c70389bd179e06e459a817b03a608d42f4857718be0174b4f84a7205a5dcc17882f503ae12d414d40a79bbe029cb8f8163014e377c080805d035a2dec0dc8ab905ee5e7c32684c501a22e820dcc37900dd06b66ef8163014e61dc0d3c06f06f22c9a0b1c09b1bb5029e6ef809b0bca31740808bcd1a1a17ac141805c813704046ef86790136029c5bd409b82c6317c0b18ddf00de069c0d6822f0372026c14883511bbd06e60d6822f02c6069c6f081b905ee20140b2c16517f106e66ef812515a106b618c8dde834f04045ad41639bbe092cc4c806f024a040434281631bc2017404d8319045e08fc0d385eb02a2551c55c41a780de377c18c822f179e212c283840e82c7377c0808387034e2f3c215876f074a098c81681631095069e1c38ddf0d0a049408081a706c62ae4a30864706321db4308822f06dd069e6ef812502020bdc55c842b0632206c11796e10c82551a0c6c4e704e60a5ca95418b8b420c64a7d848d288a08fc2e94181846a0f7a0b8c3c9079e06ac085416f8d0e0e344bc93a90d5606341a2416586e601ba0a5c5a1285a139c1db944481f34f2459283a481770f4408540a7885e3032037c221020201bc085805d0d4a02ec07c80a7029a02141e540f982ca0fcc07c80bb2f3e05bc5448a6d0a26052a0b7c165083e02ec037805d2d9651e461f41658176040450581ad176103e601080ba814f06ec28e80a681b3026462e40bb80de042c11097bf00de01740808a8f1a222f44a3c8c6080df01bc6ef80bb01f204a4bcf851b004205940fb85e1163a4efc34b81e312da18ac11787f70ffe0c4418982bd0e1e) (ReplayFast.packedGroup 6 0x148c085805d2be256ac1378071004e162c0318009010a057c0508b11084e3fc4243927b1cb211f2050d5ab04de57c40858ff5236249fc07a95ab04d23aec8e9845d039211e2042c433157610747fd91b7243e122c2ad821504d24752038c071010a10cc20e8ffb236e0ab490f408582be044c2138ff5055a46c2038c071010a108490a91af055a3fca042d22523760ab47ff40719fee486c15691b280c7018c8b79179084245a2031c06322d6109c8b34063886610748ba405dabb2148c004851f00ba018c344805306e60dd2031c05d0012576429181010f76147c98780270b1604140e1405dabb2009c291851f00124c3c9e1965b0b16018c1dd83fd00ba205cad5406382160ffc026807080bb01c4085400980c2018c065805d010a1c6c24d808500ba018c013806100121a24080836907220dea02ec05d010b5764291810b092e127c97b95f1044d017602e81c100c6032caec8523004e162cb6c965b02163aec151405dabb2009c2c5810106e6018c28f852300121a2424d8467076e18d4054805d0109018eaec851f0a4655f4013858b0aca159c00486890202038403180a126a20dcc24d8467076e02a40e180852a1205f42d08676815328cc23f85a12fe5018eaec81010a3e02a4291957d004e159c2b280e11d76018a039c143021601cc068883b05fe179c0b340638b16042c031807314a2125a039c1432cb60a8a031d5f100e6018c24f40a9abb2009c2c585230216147c00495c72cb656ac75d80712be209bca46846680e304040a182a2804f0264aeb95ab23365d2c34486b92bb2148c085851f00c2040403887f307fa55f42c8834b0b464b9c04e82610baa009c09886ff30de1b1414e885d11320f8204eca5704ee0d341f140718d1201c42c883730efd01c6aec974b0a46042c0308101013a1b341138d970baa0074126807101510276aec851f0202050cad5974b0c22466c34486b90a46042c0308009007a04f497b8d97027261bc24c802f005a09341c9829d032a027408a80d104e20f8209ec6890d720a04a038590822b04040a1885d2f66045421c8abb066504e625f84f8822b04046d68abd2e9a2b52089d1ad055a3fc2082c0090d1207940ab83730329018603095d8812f3a942998f2880c3018404b826f2b55027641d82f905fe4edc2f387d7130a4a3204bc523012e1bfc089409780c20b0403080090d12147c10f85230216025c113805987fa016414f8458812f0914030c0610606576403080970aca16441bc8e32812f148c085851f012e005c01480c5083255f41ff8226812f0b8434480e1098232b2030c0090d1202741618061012e16348cd851f020a18cc1b88208820b04f404e86890586018404b86b9022a24cc65640978012159c04b4061813a00246be95d9020a03fc2c88139093e5764004809d1afa041407f859102725a4407f85910a9a147c6be810b019a0a940048689020215dc1b88379032e028c0a183d9047a1a240cb850701c603240658ebb072a11740e38afd00c229ac01e82fd09d61e54990944d027e128c0af81cb059645ac322821a82bf485c2139212827f48540e59168827301cc28f813908ea1d1209cd10b0936119c2378402820b576428f8d7d019a02741618009221604ec09c83fd020a0e7c3df413b8d12028c17d836504ee175499241399afa046e113810a822b03844599766813b5764291809d0a3e442c37f810b2be20ff4113811386e2028a068c0d1041a197c73a40d182fe39ea056c83b05fe0be49db85e71cbd028e344810109f10276aec813d06e20de4051809d09e2081a04ec5232be209dc2748cad0f7902160e1816b02fa046c14f405dae96159499281ed121622cc1ae941080a30174682848500220174682810116f2011c680805119fe5efcb3e810b15e208d4277826d19d9014602e8d0518161a1c352810116f202140238d010cf61a8c3a8974515e24a4c30883c50d520144b56408580ba341404284910022011c680805d1a0a338c345809d0532340c11a832b29b902761e983cf19da4d54085406f80ba34140378085acfa2bc2037c0471a02004411a868b25e25efc989850719da1b0c3cf405d82022de40238d0100ba042c2f3806f0b3a2bc2037c05d021601bc67f80471a0219ec3f787b706f2135451f406f80220174085810116f2011c6808c0b061a09b40fc8cec80bb0044bdf8cff00ba338c0278ced02021ddc5bc405d8022017467f97bf0216011c68083cf0bce19ec037405d808e340433d805d0216179c1e7806faace340c04286ce80bb017468480471a0204045bc80112bb2148404e405d8922011c680867b0d9e01746818085021601bc04ecced07a6123a042c5e705b101be0238d012eda1ecc26380110a42021460594ab0246536c01e816925d1017633d85990c261e9401e8c0b0d0e5d340d18cec808f0264008cd0700223404080804716f10046a3f868f01a20044671805d19da5f940bc405d8d1e01740374047808e51fc0ba8319045e3b1c69d8cec80df341c03782011a0901be68385e50d3201bc3fb405d80ba04045bc837915e2146c085893702ea146467f84111a02004405680d71a12521c68240858a4219fc9ab95d918163424a558dc72d59004600885e50aba3412037c1012a7a2de2034c0090079017651f868f00ba5f941218d0929721fdc3a48ced0256)) (q (ReplayFast.packedGroup 6 0x1084085421f8a22042a10ec4c9021508662f3810a842314c4270419b8a62066a01ec5470079083e2a4803c841b152c01e420988e200f20c2c185007906460c8803c8313062401e4201ad6e0d020fcc009095d07d601f85f483e7002410741ed85de0cea0f2d6b7088505c6bc7817083970afc38980288173072c05c8fc3054e3f4205cc0b90555078e90590ff0a66483a0eac3cf0215035606a810a83a70adc24d41d1ae2625420a2cfe10a06149a038c30900e1005e00b81452a7d07363448101074e11ea0e5d18d1f5e0aa48cc41c98252554a0b7c16b046a05ba0e3c4c3021507166d58ced265e007a0c3c1870079070e0fe8304802300446f8404b8022012a0e0c011055d063e008818e80fb004403e41bd80222dba0ddc0112d4906e60088a3c836f004472341af80220b120d6c01110c106ae0088be6835300449bf41a7802217ba0d2c0111395068e00889a4832f00446d94195802237ea0c6c01118ad062e0088cba830700446f4417f80222f220bec011191505ee0088d1882f300446944175802230e20b7c011162d05ae0088baa82d300446c54165802233a20b1c01112f505860088a6682bf004454b415780222a9a0a8c01113f5053e0088b84829b00445b0414b80222eea09fc0110be104f60088c1682770044624413780222c8a098c011169104960088b3c822b004457d411380222d32084c0111a5904160088e3081fb004466640f9802237fa07ac0111bad03960088ca481c3004466440d780223002068c01119610306008891e816700445f740ad80222b6a053c01118f102860088a4a80ef004451b406f80222aaa031c011166101860088ac080bb004450a405780222a0a010c011145d007e0088a74802b0044bc08bee8023007c010805700220fd400a405780ae3142023d7eb007900be26b803c803f004400a8379003e008403b81750022013c0179487014100be1b9801102ea0084080801f009e00bc0238b6d178e017413a824680bb00840808abd0cf21492023c011003e14741b9805d008e00f202ec0110042135ca6d81232ede554c5fe40478022013c00f802106e605d434786790a62203498e850f2e2a07d4091822f118a3a34bca866d0ce219d426d84d907e21af42738013259e0424b69844704f100be080802116fe01bc672401f87ea0046008812500b9004602e802f00ba202c18a822f0022252400f80b2805f018c34180110cf211b200fc0632e3e017403080230022007c62a8315045e5d5cb72401f80ba0c5411780a70b42018c34180610022040433c85eb02160fac017801f029609fc023880d06be4b1c23482f70491011e18a822f086a5a5c4f3401f803e00bc02e824b0e6217ac0858d1f00c60184008971b0a9a0c5411786832d2e5e0ca4f8046803f00bc02e8315045e0044080801e805f0174053806300c200bc1b980d70a9a1a0cbc197ff008d029e392806380ba018c18c822f12920042031c2431021018602e824300c2004421a8c4a80c30184676401f803e0342030c72529ae01742d086830046004433c806100c6042c18c83eb288a08bc1e48c47159a30bc0a881a5075628841b98bf480c71a0c02e8c4706322b342f580ac80c3141c008868308d20e1c3b7881b01f101760108238802303040928011014e053411780630b42017434181010cf21af4ad081370792144c03040a780c6017408080a707d6060c5e340638e4a0172017c1250bd6042c1b9818a802303040808063178e1a3c5ac802f0021035e12581f3047e0c62060c10100422f0a031c2430042018c01182470b6604045bf8b5d0a260302031c2430042018c2d9824702022c545e04063824a018a068d6e5275608a2063d6e527562b12053d6cf014d018e0ba85a1290e029ca7d8062815b08bc0a840738a6e19da010c02106f201ca042c545007901ce0398201010a035c19a40a9a74600f2042c20105b610fa039c0a9040216c404280ad0bca0ea40398ad8815b02a435e86830d0a2b72054c3c304f902860d5851d0706594c73f81bd29b613fc0a7867127c2181a042c02105b60ddc18b407386b2503c57c4063a91a0dcc0724061973a281c0d28ab480bb090c216402f848605d433c8bcb070e5474bf68ab6805307dc09481ae804f4ca435195b90eda1d940634009abb2148c085805d005e089c02e95d9004e148ca1383c10b820184aec85230a3e009c004805d005e018c2b2942702025b7c01482e90146042c06892f7049a09dc09d85d5133e0dcc0564063805e017401395d90a46042c11380630052509a031c2e1004e159c2b280e101fa00bc02e95d90b16148c085851f0202089ca139435005a0f04b6f8105038656ac174826504d60744039402f804e15942b395d90a46031401782e112b500be03195d90a4656ac13780c52be2017400480270b16042c28f806102024bdca138bd704d20ba4017802d07825b7cc3d81050cd2070c14e83e110ba01c621c8b1080c7576429195ab04de57c402e80090216147c030807100c6021455d80a1244a46ec7ff80a90ab609a410a91d68153017400495d90a46042c28f83cd091236b4950944508f9028600495d90a3e0184291810b1576017458884211d260f3423e816d1b59021603195d90a46042c02e95f12b5609bc0388061251202145eb8b2a810b179c59786230ca9018eaec851f00c2) (q (ReplayFast.packedGroup 6 0xd640bf406f86e2062c028805d070a01440a0801080d301a40228619020201bc0bf4077a5ee08fa037c04b009e00440b481d50022060413f4069820205fc008806906e2013c0ba81d5030101a6022837100a20044089835901590086010805080bb011407c404f84ce09ec02e804e80cf186413c405d808a0dc4008805d00a1013e080806304f6004402780a1029e08d416f404f8022013c090859904f619ec02b88070fa6327c033404f808a01a4027811280d3013c08a817f04f60544a3c80ac809f05fc13d8015009e004411a855d0b3a13dc10c81ae80bb015c0e480fd06b2035a010c101008a01a40ab802100b901a6008867b00cf07dc35187730e2a592c0148bc68097014402b888f002101160228015001e013cbc78101002201440bf818b032a0864025822d00c61054090404b831604040bf83790096554a022c10106e606340bf804b2955009e07c89790319008e11e8209030a0d0a00fc0db268d0056011801508a6007c0138023002a06ecaa9837101c1007e0118027002a055c2298131039605e200ac2670642009c00a81ad0551005600a82670ef2007a00ac267045e01140928067002901160db826706e2005400f8045026619fc3f7879d0d461d44aaa8d432cea199c07283c903f605b2022c2670cfe039c3518751003e04cc3f7879d0e2a0054aaa82b32cea011433385070792023414d404586e2009c09a401f80d208bc0228267004e007c00a8371026e064c142406984ce4ed409d404584ce0c84013801f0cfe0344aa9880d0d464c743b2818f06fe067caa84015820205fc03480510046009c03f801504ce19f409086a30eca1d44994881900de01dc309804480ef350c07e40458cfa1a8c3a8813306521b3c3ec871500ee0e141c480c12aaa07acc4b8ebf0a7a199402285f7075e02f411587090e5e1cac33094972bda1aa203bc67d26b61984aaa406f824201bc03b807d070a164c28488150d5e05cc22a810e802b009c02b810106e20054008817f0326018a00ac02700fe008c00a867d2652206407c96e10319005608081210c260054059859f06bd01fe09080f5014e0dc403f8136814f03440808ced004e007cb5080f10295026e104849a804f0dcc013407f81ea33b4be2813a804f039c30c80230136099c1bc807f020a009c05341058046099c04d80e706f2063430c807f0cfe0a0c082811280ff19fc0bc813d00fe0422013c1310cfe009a073c06904cd026e133802301c201a40be80d7050603f203fc687100e4d6c9cd86110c26166c5fd8120804704040bf814d0202026c01195b92d42201c9cd953d0eda0c3cbc780f900fe018a04dc2ab0136065c0f580568047026c247978f06e2008c08096a101ea06ac1bc81c48047053408096a12f1e039c07a814b004604dc1b880d106f20582011c0e70202052c011801101360602073c10101ce05fa0a6c101029e33b4073c48f01370144133809b06f2039c04d4125802208d403140e780c60dcc1e480e7045e08d42e4801081cf56e40c5409b829a058c09283c900c6040404d817f01ce015a092c163004600441e9814d020206e4092802300220acc27b850710da05ba092c0230022017432b976d03ee16da04dc1011782057c09297592d2e026c0084163829a0404b508137003e052c35187150051053608096a12f1e0dc40bf814d01ea03440b0c0f1003d05361b8818b020205fcaa9810102fe04cc0db41358306062c02b819701f2227c028411f823e0842073c133038501a6080814d037201a41b8805700a215bc0314069820205340dc80e700d204d40688ced106a007a0a6c19706e604d64df818a81cf065c09782590565003e00782a504e6099ca9e876d2aa6093402881ff2c9609fa007d78f032a003c13a812104e604040c1910b00224dbc073806908be201c3a193210c2257542a6853902ee06da073c379020205ac13981c902c1010e2818073026a52ec01b8e4a801f09d40908273069e0404021817b024a003c17b80111b3e0702021c063029a01a40908273050e19fc203953d291612a435187390fb21db41be875100864b342fd816302ca11841c0949b2c9608cc073414d8202053c139834f037a018430f814c80871844b94400f97820694092800f008509d6139834f04e909ce139805705570dcc0c542a5af1e0652139c26704e61e4c05681cb027909ce152810104e50aa6a55813c854b0de412642a3a8b20d1c1d9403d841a5b7401e4175864205d40b793b48537082424b402180de008414180a082db05b4008410f8a9a083a079c0f3021d056e86a87f3210e0ad40ad92e722f1076e0ed984a85334474953853325410a5e73a9087016241ea148cf3f0a663d1a13dc18d002209fc133823504f65b92142d48d002109fe1bc806284fb062410741118222612a082c10502121864a8e427baf92004213cc021086e035a139c18d295605fa133c10102fd02ce059813300dd098e7a78a451d5d097e12f916f22f202c475e425f84be08a411c8ec284bf3ae43109174849b0404025424ba10e417c321908e849341ecb238f34848f0f9c1f788b4848b3c8c0589266832306444d3424391f208642aa41a9835203e211fc02f010908f6104820e834f106c0d3413f883604fa085c41d021508e6213810a8463109408542298852042a113c43d02150896219810a8443) (ReplayFast.packedGroup 6 0x4960308039024a03f4098412580be05b4083812507ca04d20b6c061007204c6385813082d7017c2d3830680f71544249807d00f5035e67682f7172a19fc06b8e3e82d3547455b401597820054ba68c0e802b2f0433e816902d6005459d416b82d63874bc291f52b7905aeb25876d0e925e120b4cc692eee2b4a0b2c24b008a05740e74045808a3a520b1c637097a57520b0c00902c1038e07180351b55058615186fc82bf0144b16846a82af4bdca38815180ba083a005c151098e11345cf8d8d00161ddc617400b801601420a8cbc71bfa315422682f300a1053e42184cb070e0c9c0958cec811b02346da414dafba516a0a5c0dd3095036e06d89f5170d05261ed81c7043a2992054c0a91401050602f96d280831b7c1978040827f12f433a82fa827b1c3405d86c880cf019c943400f839a003a09dc8dd001d0026004800e8147028c00740998132003a09bc1f9001d04d645a800e8263196400741258ca2003a090c293001d04660f9800e822b16ec0074113846e003a087c1e5001d0436175800e821313c400740038006003a083d313001d041655f800e81fb5efc00740f9aec2003a07acdf9001d03beaec800e81db501400740e38a46003a070c69d001d02be34d800e80bf1a2c007403b8d12003a01ac521001d007e28f800e802709546fe40059be615446f14001a10e003c01d8061000a41ec009826f0002111c826844909ca41dc75685b50a1a420a009c00520f600ec73a8013010200d2009c00f0026417473a80ef00be001483d80610d1600e4222907728d61b7437093710f9e069c09f85b50c82413484482610b96414408c82c9311a58e480882570426416419f906b263642140eb90f120fe241c1b882b8800b004c82e8409003e001414b401f801e102401d801320ba0184134826f0002414482682c906ce1c9c3c187d1034e04fc2da863d0c8241dc844844b2bb2259c34584a1096250ac00f90848077003c01d97bf00030184134905104de413410a801320ba0b2484395f10002027ec47806b807e0ab438f939f0e321d0411d82190e3900ee00780090026417473a805f01de00e42919087052e020483b83b52cb650746cb908525aa42248358641015d00e6978800e8027003c978800f00c2004c03582711cea421c07a8523052e020497b9077076a049a009c06104ca4144135904d00261b749b8821500724e0c83582d504a500e6030826520a209ac82680130dba4dc410a827120221dec83580930206516a009c01300c209c473a826b209a00e48438bb900760a5c01ad077283a037438593810125004e030908700260994828826b209a09c473a80e301da40ec070870b2d6e516c5d2901120d6409419f894b021a1c8c97f95e2800b003c228852101ea018434d9087089e41ec73a82ef01de00148288277059215e40f49085096612acbf7908920fe404498d83b720d6213419f849504ae00d404f4005a10e41ec00280ef00c20984826803917721b7439480f904b604fca37864120fe422407e9059057257ec1b8909681fb1d0c14740f9834e421a07ac0f520ba16c48438e7501f20a5c0d3800581de01843e487d126e21b8c5dc800500726234826826120a103e60078e7500c203d482e80ef210e1a6c07c808125ee41dc83f8d47221617541458261212e422482690590c824e6207cc0f520ba16c48438e75088a41dca3586e10f9e069a07ac00f210e018434580f501f209c473a80811a8e41da07cc26500c103d6030800f0d16099413595fd17ae111497840f1812e29ba073c097144103961c38b5881c3040c10040db93ee5fa206bcced070e2d5a068c591010a030497b9262818349c411080b124b64b9c78f40bd812e281a056c1ff00a101dea148076815302a45e5800f00a207dc0568009041602f4007940500122f0406081e71c76435a060c00f00122f045868be10cf6435a05ec00f00122f04028820b280a57440fb821d296a1ecc71d932881675e1c00740ad81525e3c5e540a9801e09b40078bc100a207f404c80a7978607bc5ac40a1989604045de830d10861bb2016d41d25ee106400e83bf260600b40424097987a003c6768101175e51e4ac58db50e921a2400495d91b56141c2c1408f9b625e3c6da408d99da36c461e8283175d01fe68a902880fb0c3c1868c0280f755ac6da406f811e041a034c07b1781018e123800e80c356a4007402da5ee106402e802d03b5017602e806100c6019c04082911d55019e94085332229018e3108225012d01860308621044a3cba030cf4701024a1a02ec263132618bc14c405783120832027c37106e60762025c70d138e225c0958308808b434c11490d4804f06c410540218dee0a8c9ee9458802b2b4c1418b3e802332d45e08a7b13ca37aa007c10100a205fc008800f0cfe53e435192bb01f20b940c64011802a2c3413d805100ba012c1c4838b00c2004433d86a30ea2009c0278045002a068c0b4806300ae0084080817f046a625c0c0886506460f5c0b882f50cce0c440d4845725ad0186133805100220de402e8359008a0dc433d86a30eca019c013c0272cfa018c0088015005e5e9c133402780a20174013827b004204c40808061050602b2013c07d00de060c008867b100e4aec1bc801500d200bc28e88c5008a0dc40a480a90a9a009a03ec05100ba00441b880d70202)))) (q (q (ReplayFast.packedGroup 6 0x161c04980bf01b218842be8eb4808705140024033806615f412292768067498c93880b11e3d007e90891ab23a23fbc7228a38802300440cc8003003d0046001810100a2007c6f58bc1008601446f58c4f2aca03b40808bc11bce004401986ab29fa18446f2810d06f2378c5088b28803f007c2ca4045801a0762021d67d00be041c04c8043189e01540ff93d717ee0dcc16f8a22808719fc1794041812e29c201bc147043e5cf2019c30d1032206c41087490eae1dcc192952f303900b60208060804f09a40304023815e018200ec27100c1006e1378060803309840304017812e27ba00ac05f28c9002e227811a8007049401c805f0202000c1058e330012041c082858b028600b40a0800b25ce0ff414f80150b4e17642ef8611049e005c04d849b076e084433b830b0002132c0a788ef108500060008019047218847384019803239ea00bc64b00a60aec1fc40158072000c128820b0012005c02f8107020a049400583fd2afa0a7c9738e330b1600b40a081dd0036195cb07801500a62c0a00ac0590029006e030805f0072000c1058107024a041400583fd1c66162c01682650206177c10386710b5202245db40158012040432b863b002a0dc411140159d16050c14e8015029e0c240008b3305da188400cc22920f9005e0ef839c802b050cc1a885d20e641bc82d8001201641c425a863f059a075c0f6821a8017018402f80390006082c0828e330b1600b40a08101020e050c092844d0012094403a811b04d209c4137940701fe17742ef8717174a50ac2d3891506da59f4025800a80070de4001400b8016004e00982250442498a009d25b0472495a005d1d11fde46ac51c9210800b004c00282250c5e3c92002cf1f010249c2001c03900be0014082858b0016005c00181b502a1004e92d8f190c424982001c061002e00140048373072e004c0058203007207742c5805f020a041c08081252be2000c134827104de4c0c24c801b003200741508d990ce202140cd90950046264c03380710472005427c84a1004e036c097870c804f078c8e58fe5234a03a414a4023872e04f40a998351621005e030800500120dcc1cb8013001600e42c5805f020a041c09292f70282046c05b95f104d209c413793030bba177c00e84bb0ce2120400b813d01a2042c1129268802f00241cb8015002e08e406891f9235e48541538896802f0e5c006889724c100561cb80b9112e495a009c0610072017c00281050b16002c00a82050406041c2d385ad02d6004c2ec826904ba4bdc438860f04fa105c02e811f06d50056043808b018a0542009c5a70202017c2d6816b0bb24b3c3f28a4c8017017c0028107024a0414004803907fa4b9c1b981bf125204b2002c00b00721c2c092805f0a4e00140098075002a009c9cb805a802b048428140138e162f740f081370502516405192f7027e015a002c039001600dc29380170e163ff427a800503c251640da820c800b00e4385800b006e149c27a80171ffa008c0ce805f010a005403080390e165adc9739471024a5c4c7fe8cfb2836149c27d815900be18ecb0794bb0bba2c0c0e882650066014c0218005002608640b2404385a6010c0228f4f02ba4232021c0431ff248740fa929e808708e40588f46804700e4005870b2f1e0dcc39080230072149c385810100be01d427c811b01fe04840a24037801600e438580372f1e1c840218075093d010e01c870b006e5e3c39083730016149c00b810100be5bec27a81bf1e6d00de01c837302b2002c29380170e165adc080812500be00dc09b811902120de41aa8115014603ec0819411004218440a08281013a00bc9e983c909f617342029323041a1154021852709f605640618b2f0a4e13ec0ac8101043a056c124821901822bd4572837f15a9010e0618b3916762cdc10c87d6806f002c01c83730a4e005c38596b700be18ec3908037060201d4023802f008501d60d095f100b7055c08d4047820212641d38480806f00e4385800b06e6008e97394710259005e005870b2d6e15742d3837906e608b4030810100be13e42ec942b04d204b200ac109021e0582007d74d189d002e1bc8061007200d438596b7024a141c02f81f100160dcc07180cf0e4200dc00a80170b4e03ac08b8023100206fc1de942b001e09a413087ea801f169c0758101089a05040078030806f018401c815900be195c0df8289093655f440081b504ca127c2f182410bbd005e0308039020200d41b9870b0e4205340718125089a5adc283805f03e24b9431d80152652569440c8047002e01d4b0785db088a1124130825b006e00c4269805b024653b4046407582021a8c3a888070fa64e6c3388b03014a0fb403a844f0932173c22a8ef504ee05cc117807b02620d4c03e877901ae031a098c8070fa604045e280db178e35849968b8680f704041918bc501b62f1c6b0835716e1011e080807b008d033e005803906e604040928035089a141c02f81f1026e046408486f701f615341de8101089e0f24ad280ce81c70184080805f0b525bec2098704801f01ecad2400b8202049401c8035089a5adc283805f03e220041b981bf01c6002c08481150c5a1bdc007854d2b4a033c03488511b09038e0808125007200d422681f10cae0bbc5ca80508017040401a844d0a0e002c00ac101002a038a005c00b2689) (q (ReplayFast.packedGroup 6 0x2400382b319d9002600380090042003c6d5401180a2001c0808009175e19f409d8bc0801b001c0068009020201a40288007020200445d7400d800e04bc67680090202003403440118cfa04ea003c0ed020200c400380dd05ba0044018805f020e03b40174011800e032400a80ed002201e2003c0ed0032031402f80ed0022005401285030032161c06595f1003a00cc586800706e212742068101006210c400d8003134e0c6c01586770b4e0a7400f803b006a009c8958239225900d601d801b004a2c3400880150a06017c0038371093a03b400c95f1003a04040188431081a269c015831b0cee169c2c380cb053a007c0198003229e08e48a64027803600945868011002a140c02f800706e2127407680192be200740808031086210344d3802b063619dc2d3858701960a7400f848300060d3c01386e90e5a50fc0d98f94804f00cc00d8025161a004400a850300be001c1b8849d01da0064af8801d020200c4218840d134e00ac18d86770b4e161c065829d003e000c01a93810846064424084ad004e4e249cf988f076100ee0038011002a0094206805f01da040401884310a060c6c4d3802b0032006c5868371093a57c400e86770b4e161c065829d003e009c001912f22a23e9c71e8a39227d00660198011002a0094281805f161a001c1b8849d003600c408380ed0006097c47c80190486076411a91bb236e08a476840358066004400a80250a06017c586800706e2127420680ed020200c4218801b0006034c06f80cd0dd62e2c4d385870e3600ac12f829d003d00ce0088015004a140c02f8b0d000e0dc420680e101da040401884310036507406980cd17160c6c2c382cf0139009600a80ed00be00440038503004a50741da80d30066351c1fd831b059d00ce0768011002a140c012941d019a161c01880ab00ee006c001971302aa612c04980150062017c08380ed000605240b386211c99009600880150a06018c00880150a0603b4001971319f6055418e805f002201344b080270e2d007e018805f020e03b412180448037006c00f80ed0132004400a85032e26055401881010006195c327801d0c4a0b7418e401f81da044c0188101000e10c40e9401b802a00c4008800706e2140c9ea871a802b00c402f80e1020213ec00a96ff0092002c00a80ed020200c41a492f70832509c11f80dd02210056076810100be038401880b5004a0d2427d8123020e0044ae3801f05ba00cc00e8fe12be2009c72d86570196127c00a987b0b2e00f400d803100be041c076800711f2013c00c82432b2100ce02f81070062038427d800301da040400f82dd00650066018805f0202041c00c401f81da03347f0801e8037006c01a401f81da0404018805f01c20d2427d810700164bdc0b1942700ba007a00dc01b2be2000c01d912d229e3e8489d82c9042a027a01dc01b2be2000c113822504723e748b391712256453401f82ad09f619140138091012a0b2489b4035803657c4001917922ea45448978fa721d60194118810b094a03dc8bf916b09f6161c013807f01925ae489f93f928b20b2437390a5051900be0018046803323ac054401180620064017866d020e00441d980e1006a136c07a867500164bdc17d814b02a100c61b98006803319b40708035004e5eb2008c66d0ce2006400880270bbd006633680e1006a19d40b182fa802319b4070803501ea046a003c011007604040188007298613e4afe801900c62f5a010c03b0771003633f813a800f00440598011020200240068bc1015a04040068b6900a2004408080092f1e00342e38021004e006caf8813700862d745af867b04321fb47d3913f000e44ba021c01102020024bc7800d0b8e2f041bf80f28043004402a803b1452008408c811b01c213ec18e403181be03741ca80f880430044080803b019a13e408d80110076008427d80e08043004401d8101019a13e45148056801b014c0218011020200ecb7d8059009a1004001867f2f1e002451480ef2be2006c06289050b0e0154013850709ea13ec06494110f725b4c0258d990bba047401080310846165c30882c3030e05cc006824300b6018418486f30d7e60d4094833f14310186595821915cd016ebc782c3001200ec02d8b2b04322cec1dc8af880b70c3c18486f30d7e60d41ad8129067e28aa02cc011007628a4021805500a603bc27d805780060c72029c0430022014c14080558022058c05140538022040400180430cfe002401d801d2be2006c062802730f6012cbd68073023a014c006c2c3001a07647d3913f22a228e48974053802200ec080802730f6010cbd6811d018a012c039801b2be20074001978f00120154121822522763e848a7912d00a6451a02ac011007604040218027009661ec062801b2be20074001978f001201cc08e8243226a450c894914b1f36014eb1c82c7042e01aa025c673313a3662023c15f04bd010e05980108067057c06a401f805e4bdc11f84bd25ee1872008c00301da00e40088577003e0ecc648802f0066161c0a240338072008c00f812d02021f94a13401f8072008c1cb801f0ce213d426c8619000a009c6cc401f8086186401c802300220e5c019801d2be2006c013801f0bba004c01385870196033432b942a806700cc12f40438072008c08080110aee0e5c27c80cd01ba4e0430c804309f6) (ReplayFast.packedGroup 4 0x24bc7800516c602640288001178207fc226955116e100160008099004100060038099004a004400280bd00020054c498007240602f2000c007000a050c01480092f1e0094028864f0cae394430881dd003a4bdc18e800103e2210c4dc84ca800b001c004978f01320094009957d0c9e21b432b8373115e008c00e80db072e0014b7d8139024e0e6400f401386e6001c0048099004a0054bc7839707fa036c008925d004649843278139002500a6b3e8008804f0024bc78bcb000e0264226805116b21ebc504402581320024bc780fd179600860288bc103fe029a00fc0070016164414f802d00374f0c18e400d800e0282004c101000e003400d812f0012023200dcb5900122f2c00d838700a1006e003800d178e01445d7867d025628241bc81688023001c10f8bae801b001c080800d175e19f4080800d001200445e2801b17965dc4bdc8bc680372f2c072805080230044004801b020200341bc97ed000e11349948b6917960144504876d1171006e1b880108033001c6d64015800e01ba008c10100a200345ac8007002a00440068387175e1b0455b4015801a00245e5401188a60036028800d2956554c008837317ed00465ba8a2300522b3a006c379001a52ac1b88bf7105e288a007c00718790036a558c59001303bc283800d0022))) (q (ReplayFast.packedGroup 3 0xb42001c003001218f400380090aba0004028867f001a59f41b9800b05e608d400990bf0009002e000867f05e6002a006c051000219fc179800c800f001c0474015800e36aa009c007188900360038c428017001c5664005800e2fd2001c007001600040018097017607aa001c0090016000c02880010aba003405d8004801b001cbc7800d14be010407381d5061a01b4a6e8611046a4a4c00b400b800e000c00080f10016298ca3e80368017001c07880010266087c15940038012001c00180390026195c2c8801d02860054005829f00350056b2d88be8027001c2938038802302646284005891e00060138373000e) (q (ReplayFast.packedGroup 2 0xbcc00740038016000c080800101fa00e428382d10029001e00180092f1e03f40038dea801704043bb8000800f040400080090c7a1ddc00340058202026400180092f1e03f400080051c2a1ddc00c400580a20004002800b01060042005c003013203f46f1400581320062001c1010132000400180390a0e) (ReplayFast.packedGroup 0 0x1810100a2001c00080050cf6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35139 : (runProg 6 (evenMask 217) (s35139,get4 s35139 0) p35139).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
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
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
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
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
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
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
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
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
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
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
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
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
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
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3962 := (m.poolC true [55] [2, 4] 0 1 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4241 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4253 := (m.poolC true [25, 26] [2] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4265 := (m.poolC true [25, 35] [2] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4333 := (m.poolC true [26, 42] [2] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4345 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4365 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4637 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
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
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 27] [57] 0 0 (by decide))
  have Z6313 := (m.poolC false [15, 30] [57] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6341 := (m.poolC false [15, 51] [57] 0 0 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6589 := (m.poolC false [30, 46] [57] 0 0 (by decide))
  have Z6593 := (m.poolC false [30, 51] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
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
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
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
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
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
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h30 h43 h46 h54 h61 h64 h76 h84 h91 h94 h96 h104 h107 h110 h115 h116 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u51 := (R u115 Z2613 115)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have good : Claims4 f s35139 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3864,Z7031,(R u1 Z4 1)⟩,⟨Z782,(R Z4939 u96 96),(R Z7691 u28 28),Z782⟩,⟨Z1761,(R Z5429 u91 91),Z1761,Z1761⟩,⟨Z2758,Z5817,Z2758,Z2758⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4243,(R Z7161 u116 116),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1025,(R (R Z5026 u43 43) u107 107),(R Z7803 u104 104),Z1025⟩,⟨Z1923,(R Z5511 u96 96),Z1923,Z1923⟩,⟨Z3018,Z6749,Z3018,Z3018⟩⟩,⟨⟨(R u71 Z366 71),(R Z4372 u96 96),Z7345,(R u71 Z366 71)⟩,⟨(R u84 Z1215 84),(R (R Z5249 u43 43) u107 107),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R Z2186 u122 122),(R (R (R Z5619 u43 43) u96 96) u107 107),(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z3433,(R Z6834 u104 104),Z3433,Z3433⟩⟩,⟨⟨Z625,(R (R Z4555 u43 43) u107 107),(R Z7486 u116 116),Z625⟩,⟨Z1555,(R Z5348 u96 96),Z1555,Z1555⟩,⟨(R (R Z2475 u46 46) u64 64),Z5716,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3649,Z6923,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3886,Z7061,(R u65 Z26 65)⟩,⟨(R u65 Z847 65),(R Z4956 u91 91),(R Z7718 u104 104),(R u65 Z847 65)⟩,⟨Z1821,(R Z5446 u91 91),Z1821,Z1821⟩,⟨Z2855,Z5857,Z2855,Z2855⟩⟩,⟨⟨Z288,Z4274,(R Z7197 u104 104),Z288⟩,⟨Z1074,Z5046,(R (R Z7835 u104 104) u116 116),Z1074⟩,⟨Z1977,Z5531,Z1977,Z1977⟩,⟨(R (R (R Z3123 u116 116) u122 122) u128 128),(R Z6769 u28 28),(R (R (R Z3123 u116 116) u122 122) u128 128),(R (R (R Z3123 u116 116) u122 122) u128 128)⟩⟩,⟨⟨Z436,Z4416,Z7396,Z436⟩,⟨Z1288,Z5274,Z1288,Z1288⟩,⟨Z2282,(R Z5641 u96 96),Z2282,Z2282⟩,⟨Z3501,Z6852,Z3501,Z3501⟩⟩,⟨⟨Z654,(R (R Z4611 u43 43) u107 107),(R Z7520 u116 116),Z654⟩,⟨Z1614,Z5365,Z1614,Z1614⟩,⟨(R u121 Z2538 121),Z5748,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3733,(R Z6941 u104 104),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4087 u43 43) u107 107),(R Z7080 u116 116),(R u1 Z42 1)⟩,⟨Z897,(R Z4983 u96 96),(R Z7750 u28 28),Z897⟩,⟨Z1837,(R Z5466 u91 91),Z1837,Z1837⟩,⟨Z2885,Z6577,Z2885,Z2885⟩⟩,⟨⟨(R u7 Z316 7),Z4308,(R Z7253 u28 28),(R u7 Z316 7)⟩,⟨(R u94 Z1119 94),Z5206,(R u94 Z1119 94),(R u94 Z1119 94)⟩,⟨(R u71 Z2023 71),Z5574,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3318,Z6790,Z3318,Z3318⟩⟩,⟨⟨(R Z488 u76 76),(R Z4448 u96 96),Z7425,(R Z488 u76 76)⟩,⟨(R Z1362 u28 28),Z5301,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2336,Z5669,Z2336,Z2336⟩,⟨Z3547,Z6871,Z3547,Z3547⟩⟩,⟨⟨(R u94 Z695 94),Z4644,Z7580,(R u94 Z695 94)⟩,⟨(R u65 Z1701 65),(R (R Z5383 u43 43) u107 107),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R (R Z2607 u116 116) u118 118) u122 122),Z5771,(R (R (R Z2607 u116 116) u118 118) u122 122),(R (R (R Z2607 u116 116) u118 118) u122 122)⟩,⟨Z3778,Z6973,Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4200,(R Z7128 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z998 84),Z5005,(R Z7774 u116 116),(R u84 Z998 84)⟩,⟨Z1885,(R Z5486 u91 91),Z1885,Z1885⟩,⟨(R u57 Z2941 57),(R Z6729 u116 116),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z333 71),(R (R (R Z4334 u43 43) u91 91) u107 107),Z7300,(R u71 Z333 71)⟩,⟨(R u71 Z1165 71),Z5223,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2131 u107 107),(R Z5598 u96 96),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3357,Z6815,Z3357,Z3357⟩⟩,⟨⟨(R u12 Z551 12),Z4491,Z7457,(R u12 Z551 12)⟩,⟨(R u94 Z1479 94),(R Z5325 u91 91),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨Z2430,Z5689,Z2430,Z2430⟩,⟨Z3594,(R Z6891 u28 28),Z3594,Z3594⟩⟩,⟨⟨(R u71 Z740 71),Z4727,(R Z7638 u104 104),(R u71 Z740 71)⟩,⟨Z1741,Z5405,Z1741,Z1741⟩,⟨(R (R u115 Z2664 115) u116 116),(R (R Z5795 u43 43) u107 107),(R (R u115 Z2664 115) u116 116),(R (R u115 Z2664 115) u116 116)⟩,⟨Z3823,(R Z6997 u28 28),Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3874,(R Z7043 u28 28),(R u1 Z12 1)⟩,⟨(R Z806 u76 76),(R (R Z4943 u43 43) u107 107),Z7698,(R Z806 u76 76)⟩,⟨Z1765,(R (R Z5433 u91 91) u96 96),Z1765,Z1765⟩,⟨(R (R Z2767 u118 118) u125 125),Z5826,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4253 u91 91),(R Z7166 u104 104),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1038,Z5030,(R (R Z7810 u104 104) u116 116),Z1038⟩,⟨Z1931,(R Z5518 u96 96),Z1931,Z1931⟩,⟨(R u121 Z3045 121),Z6755,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u1 Z389 1),Z4384,(R Z7351 u116 116),(R u1 Z389 1)⟩,⟨(R Z1232 u96 96),Z5255,(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2253,(R (R (R Z5624 u43 43) u96 96) u107 107),Z2253,Z2253⟩,⟨Z3446,(R Z6839 u28 28),Z3446,Z3446⟩⟩,⟨⟨Z635,Z4575,Z7503,Z635⟩,⟨Z1562,Z5352,Z1562,Z1562⟩,⟨(R (R Z2480 u46 46) u64 64),(R (R Z5722 u43 43) u107 107),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3675,(R Z6927 u104 104),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4056,(R Z7066 u116 116),(R u65 Z30 65)⟩,⟨(R u65 Z854 65),(R Z4960 u91 91),Z7729,(R u65 Z854 65)⟩,⟨Z1825,(R Z5451 u91 91),Z1825,Z1825⟩,⟨Z2859,Z5861,Z2859,Z2859⟩⟩,⟨⟨Z294,(R (R Z4280 u43 43) u107 107),Z7201,Z294⟩,⟨Z1079,Z5055,(R Z7851 u116 116),Z1079⟩,⟨(R u7 Z1987 7),(R (R Z5542 u43 43) u107 107),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R Z3232 u61 61) u64 64),Z6773,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u12 Z452 12),(R Z4424 u96 96),Z7403,(R u12 Z452 12)⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R Z5278 u43 43) u107 107),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R (R Z2291 u76 76) u107 107),(R Z5650 u96 96),(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,⟨Z3517,Z6857,Z3517,Z3517⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z4615 u43 43) u107 107),Z7536,(R (R Z675 u30 30) u46 46)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5370,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u121 (R u115 Z2547 115) 121),(R (R Z5753 u43 43) u107 107),(R u121 (R u115 Z2547 115) 121),(R u121 (R u115 Z2547 115) 121)⟩,⟨Z3750,Z6946,Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4100,Z7088,(R u65 Z63 65)⟩,⟨(R u84 Z905 84),(R Z4988 u96 96),(R (R Z7757 u28 28) u116 116),(R u84 Z905 84)⟩,⟨Z1853,(R Z5471 u91 91),Z1853,Z1853⟩,⟨(R (R Z2900 u54 54) u64 64),Z6714,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4316 u91 91),Z7265,(R u71 Z320 71)⟩,⟨(R u7 Z1135 7),(R Z5210 u91 91),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2047,Z5584,Z2047,Z2047⟩,⟨Z3323,Z6797,Z3323,Z3323⟩⟩,⟨⟨(R Z492 u76 76),(R Z4460 u96 96),(R Z7432 u116 116),(R Z492 u76 76)⟩,⟨(R Z1366 u28 28),Z5310,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R (R Z2345 u110 110) u125 125),(R (R Z5673 u43 43) u107 107),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3564,(R (R Z6876 u104 104) u116 116),Z3564,Z3564⟩⟩,⟨⟨(R u7 Z710 7),Z4663,(R Z7593 u28 28),(R u7 Z710 7)⟩,⟨Z1712,(R (R Z5388 u43 43) u107 107),Z1712,Z1712⟩,⟨(R (R (R Z2612 u116 116) u118 118) u122 122),Z5776,(R (R (R Z2612 u116 116) u118 118) u122 122),(R (R (R Z2612 u116 116) u118 118) u122 122)⟩,⟨Z3793,Z6979,Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4208,Z7138,(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z1004 84),Z5011,(R Z7780 u116 116),(R u84 Z1004 84)⟩,⟨Z1899,(R Z5491 u91 91),Z1899,Z1899⟩,⟨(R (R u57 Z2948 57) u61 61),Z6733,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4343 u91 91),Z7304,(R u7 Z337 7)⟩,⟨(R u71 Z1172 71),Z5233,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2151,(R Z5606 u96 96),Z2151,Z2151⟩,⟨Z3375,Z6820,Z3375,Z3375⟩⟩,⟨⟨(R u12 Z559 12),Z4506,(R Z7463 u104 104),(R u12 Z559 12)⟩,⟨Z1487,(R (R Z5331 u43 43) u107 107),Z1487,Z1487⟩,⟨Z2443,Z5694,Z2443,Z2443⟩,⟨Z3613,Z6895,Z3613,Z3613⟩⟩,⟨⟨(R u71 Z748 71),(R Z4924 u96 96),Z7652,(R u71 Z748 71)⟩,⟨Z1749,Z5414,Z1749,Z1749⟩,⟨Z2680,(R (R Z5800 u43 43) u107 107),Z2680,Z2680⟩,⟨Z3829,Z7003,Z3829,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3878,(R Z7048 u104 104),(R u1 Z17 1)⟩,⟨(R (R Z810 u76 76) u96 96),Z4948,(R Z7703 u116 116),(R (R Z810 u76 76) u96 96)⟩,⟨(R (R Z1791 u43 43) u51 51),(R (R Z5437 u91 91) u96 96),(R (R Z1791 u43 43) u51 51),(R (R Z1791 u43 43) u51 51)⟩,⟨Z2825,Z5839,Z2825,Z2825⟩⟩,⟨⟨Z265,Z4259,Z7173,Z265⟩,⟨Z1053,Z5036,(R Z7818 u104 104),Z1053⟩,⟨(R (R Z1949 u46 46) u54 54),Z5522,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z3079,Z6760,Z3079,Z3079⟩⟩,⟨⟨(R u65 Z418 65),Z4392,Z7367,(R u65 Z418 65)⟩,⟨(R u57 Z1244 57),(R (R Z5259 u43 43) u107 107),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u12 Z2257 12),(R Z5630 u96 96),(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3454,(R Z6844 u28 28),Z3454,Z3454⟩⟩,⟨⟨Z644,(R (R Z4592 u43 43) u107 107),(R Z7507 u104 104),Z644⟩,⟨Z1594,Z5356,Z1594,Z1594⟩,⟨(R (R (R Z2504 u104 104) u110 110) u128 128),Z5732,(R (R (R Z2504 u104 104) u110 110) u128 128),(R (R (R Z2504 u104 104) u110 110) u128 128)⟩,⟨Z3694,Z6932,Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4068,(R Z7072 u28 28),(R u65 Z34 65)⟩,⟨Z869,(R Z4965 u91 91),(R (R Z7736 u28 28) u104 104),Z869⟩,⟨Z1829,(R (R (R Z5455 u43 43) u91 91) u107 107),Z1829,Z1829⟩,⟨(R u115 Z2864 115),Z5872,(R u115 Z2864 115),(R u115 Z2864 115)⟩⟩,⟨⟨Z298,Z4287,Z7224,Z298⟩,⟨(R (R Z1100 u30 30) u54 54),Z5196,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u7 Z1995 7),Z5549,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3254,Z6780,Z3254,Z3254⟩⟩,⟨⟨Z457,(R Z4432 u96 96),Z7411,Z457⟩,⟨(R u94 Z1319 94),(R (R Z5283 u43 43) u107 107),(R u94 Z1319 94),(R u94 Z1319 94)⟩,⟨Z2295,(R (R Z5654 u43 43) u107 107),Z2295,Z2295⟩,⟨Z3525,(R Z6861 u116 116),Z3525,Z3525⟩⟩,⟨⟨Z679,(R (R Z4620 u43 43) u107 107),(R Z7544 u116 116),Z679⟩,⟨(R u1 Z1672 1),Z5374,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2560,(R (R Z5758 u43 43) u107 107),Z2560,Z2560⟩,⟨Z3757,Z6953,Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4116,(R Z7102 u104 104),(R u65 Z67 65)⟩,⟨(R Z938 u20 20),(R (R Z4993 u43 43) u107 107),(R (R Z7764 u28 28) u116 116),(R Z938 u20 20)⟩,⟨(R (R Z1869 u104 104) u116 116),(R (R (R Z5475 u43 43) u91 91) u107 107),(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨(R (R (R Z2926 u116 116) u118 118) u128 128),Z6719,(R (R (R Z2926 u116 116) u118 118) u128 128),(R (R (R Z2926 u116 116) u118 118) u128 128)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4321 u91 91),Z7275,(R u71 Z325 71)⟩,⟨(R u7 Z1143 7),(R Z5214 u91 91),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2056,(R Z5588 u96 96),Z2056,Z2056⟩,⟨Z3331,(R Z6804 u116 116),Z3331,Z3331⟩⟩,⟨⟨(R Z519 u43 43),Z4472,(R Z7442 u116 116),(R Z519 u43 43)⟩,⟨Z1461,(R (R Z5314 u91 91) u96 96),Z1461,Z1461⟩,⟨Z2404,(R (R Z5678 u43 43) u107 107),Z2404,Z2404⟩,⟨Z3570,(R Z6883 u116 116),Z3570,Z3570⟩⟩,⟨⟨(R u7 Z719 7),Z4680,(R Z7603 u116 116),(R u7 Z719 7)⟩,⟨Z1726,Z5395,Z1726,Z1726⟩,⟨(R u115 Z2656 115),Z5785,(R u115 Z2656 115),(R u115 Z2656 115)⟩,⟨Z3800,Z6985,Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z4220 u43 43) u107 107),(R Z7143 u116 116),(R Z164 u20 20)⟩,⟨(R u84 Z1013 84),Z5017,(R (R Z7789 u104 104) u116 116),(R u84 Z1013 84)⟩,⟨Z1905,(R Z5497 u91 91),Z1905,Z1905⟩,⟨(R u121 Z2961 121),Z6741,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4356 u91 91),Z7326,(R u7 Z341 7)⟩,⟨Z1184,(R (R (R Z5238 u43 43) u96 96) u107 107),Z1184,Z1184⟩,⟨(R Z2161 u46 46),(R Z5610 u96 96),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3384,(R Z6824 u104 104),Z3384,Z3384⟩⟩,⟨⟨(R (R u12 Z572 12) u28 28),Z4524,Z7470,(R (R u12 Z572 12) u28 28)⟩,⟨(R u126 (R u94 Z1535 94) 126),Z5339,(R u126 (R u94 Z1535 94) 126),(R u126 (R u94 Z1535 94) 126)⟩,⟨Z2451,Z5702,Z2451,Z2451⟩,⟨Z3618,(R Z6899 u116 116),Z3618,Z3618⟩⟩,⟨⟨Z758,(R (R Z4928 u43 43) u107 107),Z7657,Z758⟩,⟨Z1753,(R (R Z5418 u91 91) u96 96),Z1753,Z1753⟩,⟨(R (R Z2691 u20 20) u51 51),(R (R Z5805 u43 43) u107 107),(R (R Z2691 u20 20) u51 51),(R (R Z2691 u20 20) u51 51)⟩,⟨Z3835,Z7009,Z3835,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3882,Z7053,(R u65 Z21 65)⟩,⟨(R u1 Z823 1),(R Z4952 u91 91),Z7712,(R u1 Z823 1)⟩,⟨(R Z1813 u107 107),(R (R Z5442 u91 91) u96 96),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R Z2850 u51 51),Z5849,(R Z2850 u51 51),(R Z2850 u51 51)⟩⟩,⟨⟨Z270,Z4265,(R Z7192 u28 28),Z270⟩,⟨Z1067,Z5041,Z7827,Z1067⟩,⟨(R (R Z1972 u104 104) u110 110),Z5526,(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,⟨(R (R Z3097 u28 28) u64 64),Z6765,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R u65 Z427 65),Z4409,(R Z7381 u116 116),(R u65 Z427 65)⟩,⟨(R u121 Z1271 121),(R (R Z5268 u43 43) u107 107),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u12 Z2261 12),(R Z5636 u96 96),(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3489,Z6848,Z3489,Z3489⟩⟩,⟨⟨Z650,(R (R Z4598 u43 43) u107 107),Z7515,Z650⟩,⟨(R (R Z1602 u91 91) u96 96),Z5361,(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨(R u57 Z2512 57),Z5739,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3710,Z6937,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4080,Z7076,(R u1 Z38 1)⟩,⟨(R Z885 u20 20),Z4978,(R Z7740 u28 28),(R Z885 u20 20)⟩,⟨Z1833,(R Z5462 u91 91),Z1833,Z1833⟩,⟨(R u115 Z2869 115),Z6313,(R u115 Z2869 115),(R u115 Z2869 115)⟩⟩,⟨⟨(R u7 Z309 7),Z4300,Z7239,(R u7 Z309 7)⟩,⟨(R u94 Z1107 94),Z5200,(R u94 Z1107 94),(R u94 Z1107 94)⟩,⟨(R u71 Z2018 71),(R (R Z5556 u43 43) u107 107),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R Z3260 u125 125) u128 128),Z6786,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨Z484,(R Z4439 u96 96),Z7417,Z484⟩,⟨Z1328,Z5294,Z1328,Z1328⟩,⟨(R (R Z2319 u46 46) u61 61),(R (R Z5663 u43 43) u107 107),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3531,Z6866,Z3531,Z3531⟩⟩,⟨⟨(R u94 Z686 94),Z4635,Z7554,(R u94 Z686 94)⟩,⟨(R u65 Z1694 65),Z5379,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2582 u54 54),Z5765,(R Z2582 u54 54),(R Z2582 u54 54)⟩,⟨Z3763,Z6960,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4192,(R Z7113 u104 104),(R u65 Z71 65)⟩,⟨(R Z943 u51 51),Z4998,Z7770,(R Z943 u51 51)⟩,⟨Z1874,(R (R (R Z5480 u43 43) u91 91) u107 107),Z1874,Z1874⟩,⟨(R u57 Z2933 57),Z6724,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4328 u91 91),(R Z7290 u116 116),(R u71 Z329 71)⟩,⟨(R u7 Z1149 7),(R Z5219 u91 91),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2117 121),(R Z5592 u96 96),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3339,(R Z6808 u28 28),Z3339,Z3339⟩⟩,⟨⟨(R (R (R Z544 u76 76) u91 91) u107 107),(R (R Z4480 u43 43) u107 107),(R Z7449 u28 28),(R (R (R Z544 u76 76) u91 91) u107 107)⟩,⟨(R (R Z1471 u30 30) u61 61),(R (R (R Z5318 u43 43) u91 91) u107 107),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R Z2424 u43 43),Z5683,(R Z2424 u43 43),(R Z2424 u43 43)⟩,⟨Z3579,Z6887,Z3579,Z3579⟩⟩,⟨⟨(R u7 Z725 7),Z4712,Z7627,(R u7 Z725 7)⟩,⟨Z1732,Z5400,Z1732,Z1732⟩,⟨(R (R u115 Z2660 115) u116 116),(R (R Z5789 u43 43) u107 107),(R (R u115 Z2660 115) u116 116),(R (R u115 Z2660 115) u116 116)⟩,⟨Z3806,(R Z6992 u28 28),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),Z4231,(R Z7150 u116 116),(R Z189 u76 76)⟩,⟨(R (R u84 Z1020 84) u116 116),(R (R Z5021 u43 43) u107 107),(R Z7796 u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1919,(R Z5506 u91 91),Z1919,Z1919⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6745,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4365 u91 91),(R Z7338 u104 104),(R u71 Z361 71)⟩,⟨Z1202,(R Z5244 u96 96),Z1202,Z1202⟩,⟨Z2171,(R Z5615 u96 96),Z2171,Z2171⟩,⟨Z3390,(R Z6829 u28 28),Z3390,Z3390⟩⟩,⟨⟨Z615,Z4544,(R (R Z7481 u104 104) u116 116),Z615⟩,⟨(R u126 (R u94 Z1546 94) 126),(R (R (R Z5343 u43 43) u96 96) u107 107),(R u126 (R u94 Z1546 94) 126),(R u126 (R u94 Z1546 94) 126)⟩,⟨Z2459,Z5707,Z2459,Z2459⟩,⟨Z3642,Z6906,Z3642,Z3642⟩⟩,⟨⟨(R u12 Z771 12),Z4934,(R Z7662 u104 104),(R u12 Z771 12)⟩,⟨Z1757,(R Z5423 u91 91),Z1757,Z1757⟩,⟨(R (R Z2741 u54 54) u61 61),(R (R Z5813 u43 43) u107 107),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3860,Z7019,Z3860,Z3860⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3866,Z7037,(R u1 Z5 1)⟩,⟨Z788,Z4940,(R Z7693 u28 28),Z788⟩,⟨Z1762,(R Z5430 u91 91),Z1762,Z1762⟩,⟨Z2761,Z5820,Z2761,Z2761⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4244,(R Z7163 u104 104),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1028,(R (R Z5027 u43 43) u107 107),(R Z7806 u116 116),Z1028⟩,⟨Z1924,(R (R (R Z5512 u43 43) u96 96) u107 107),Z1924,Z1924⟩,⟨(R u57 Z3019 57),Z6752,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 Z368 71),Z4374,Z7347,(R u71 Z368 71)⟩,⟨(R u84 Z1220 84),Z5250,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R (R Z2187 u110 110) u122 122),(R (R (R Z5621 u43 43) u96 96) u107 107),(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨Z3437,Z6836,Z3437,Z3437⟩⟩,⟨⟨Z626,(R (R Z4556 u43 43) u107 107),Z7489,Z626⟩,⟨Z1556,(R Z5349 u96 96),Z1556,Z1556⟩,⟨(R (R Z2477 u46 46) u64 64),(R (R Z5717 u43 43) u107 107),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3651,Z6924,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z3939 u43 43) u107 107),Z7062,(R u65 Z27 65)⟩,⟨(R u65 Z849 65),(R (R (R Z4957 u43 43) u91 91) u107 107),(R Z7723 u104 104),(R u65 Z849 65)⟩,⟨Z1822,(R Z5447 u91 91),Z1822,Z1822⟩,⟨(R u115 Z2856 115),Z5858,(R u115 Z2856 115),(R u115 Z2856 115)⟩⟩,⟨⟨Z289,Z4276,Z7198,Z289⟩,⟨Z1075,Z5052,(R (R Z7844 u104 104) u116 116),Z1075⟩,⟨(R u7 Z1981 7),Z5532,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),Z6770,(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64)⟩⟩,⟨⟨Z440,Z4419,Z7398,Z440⟩,⟨(R (R Z1310 u28 28) u30 30),Z5275,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2285,(R Z5642 u96 96),Z2285,Z2285⟩,⟨Z3503,Z6853,Z3503,Z3503⟩⟩,⟨⟨Z657,(R (R Z4612 u43 43) u107 107),(R Z7522 u28 28),Z657⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5366,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2541 121),Z5749,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3735,Z6942,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4088 u43 43) u107 107),Z7083,(R u1 Z44 1)⟩,⟨(R u84 Z901 84),(R Z4984 u96 96),(R (R Z7752 u28 28) u116 116),(R u84 Z901 84)⟩,⟨Z1838,(R Z5467 u91 91),Z1838,Z1838⟩,⟨Z2888,Z6589,Z2888,Z2888⟩⟩,⟨⟨(R u7 Z317 7),Z4311,(R (R Z7255 u28 28) u116 116),(R u7 Z317 7)⟩,⟨(R Z1125 u118 118),Z5207,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z2041,Z5575,Z2041,Z2041⟩,⟨Z3319,(R Z6791 u116 116),Z3319,Z3319⟩⟩,⟨⟨(R Z489 u76 76),(R Z4455 u96 96),Z7426,(R Z489 u76 76)⟩,⟨(R Z1363 u28 28),Z5302,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2339,Z5670,Z2339,Z2339⟩,⟨Z3548,(R Z6872 u116 116),Z3548,Z3548⟩⟩,⟨⟨(R Z700 u110 110),Z4651,Z7582,(R Z700 u110 110)⟩,⟨(R u65 Z1703 65),(R (R Z5384 u43 43) u107 107),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R (R Z2608 u116 116) u118 118) u122 122),Z5772,(R (R (R Z2608 u116 116) u118 118) u122 122),(R (R (R Z2608 u116 116) u118 118) u122 122)⟩,⟨Z3780,Z6975,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4203 u96 96),(R (R Z7132 u28 28) u104 104),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z999 84),Z5006,(R Z7777 u104 104),(R u84 Z999 84)⟩,⟨Z1893,(R Z5487 u91 91),Z1893,Z1893⟩,⟨(R u57 Z2945 57),Z6730,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z334,(R (R (R Z4335 u43 43) u91 91) u107 107),Z7301,Z334⟩,⟨(R u71 Z1167 71),(R (R Z5226 u43 43) u107 107),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2136,(R (R (R Z5599 u43 43) u96 96) u107 107),Z2136,Z2136⟩,⟨Z3359,(R Z6816 u116 116),Z3359,Z3359⟩⟩,⟨⟨(R u12 Z553 12),Z4492,Z7458,(R u12 Z553 12)⟩,⟨(R u94 Z1481 94),(R Z5326 u91 91),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨Z2431,Z5690,Z2431,Z2431⟩,⟨Z3595,Z6892,Z3595,Z3595⟩⟩,⟨⟨(R u71 Z742 71),Z4732,(R Z7641 u116 116),(R u71 Z742 71)⟩,⟨Z1743,Z5406,Z1743,Z1743⟩,⟨(R u115 Z2665 115),(R (R Z5796 u43 43) u107 107),(R u115 Z2665 115),(R u115 Z2665 115)⟩,⟨Z3824,(R (R Z6999 u28 28) u116 116),Z3824,Z3824⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3875,Z7044,(R u1 Z13 1)⟩,⟨(R (R Z807 u76 76) u96 96),Z4944,Z7699,(R (R Z807 u76 76) u96 96)⟩,⟨(R Z1787 u43 43),(R (R (R (R Z5434 u43 43) u91 91) u96 96) u107 107),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R (R Z2769 u118 118) u125 125),Z5833,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4254 u91 91),Z7167,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1041,Z5032,(R Z7813 u116 116),Z1041⟩,⟨Z1937,(R Z5519 u96 96),Z1937,Z1937⟩,⟨(R u121 (R u115 Z3046 115) 121),Z6757,(R u121 (R u115 Z3046 115) 121),(R u121 (R u115 Z3046 115) 121)⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z4386 u43 43) u107 107),(R Z7358 u28 28),(R u1 Z396 1)⟩,⟨Z1235,Z5256,Z1235,Z1235⟩,⟨Z2254,(R Z5625 u96 96),Z2254,Z2254⟩,⟨Z3447,(R Z6841 u28 28),Z3447,Z3447⟩⟩,⟨⟨Z637,Z4576,Z7504,Z637⟩,⟨Z1563,Z5353,Z1563,Z1563⟩,⟨Z2487,(R (R Z5723 u43 43) u107 107),Z2487,Z2487⟩,⟨Z3677,Z6928,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4058,Z7068,(R u65 Z31 65)⟩,⟨(R u65 Z856 65),(R Z4962 u91 91),(R Z7733 u28 28),(R u65 Z856 65)⟩,⟨Z1826,(R Z5452 u91 91),Z1826,Z1826⟩,⟨Z2860,Z5862,Z2860,Z2860⟩⟩,⟨⟨Z295,Z4284,Z7203,Z295⟩,⟨Z1082,Z5056,Z1082,Z1082⟩,⟨(R u7 Z1990 7),Z5543,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z6774 u104 104),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u12 Z453 12),(R Z4427 u96 96),Z7404,(R u12 Z453 12)⟩,⟨(R u94 Z1315 94),(R (R Z5279 u43 43) u107 107),(R u94 Z1315 94),(R u94 Z1315 94)⟩,⟨(R (R Z2292 u76 76) u107 107),(R Z5651 u96 96),(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,⟨Z3519,(R Z6858 u104 104),Z3519,Z3519⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z4616 u43 43) u107 107),(R Z7537 u116 116),(R (R Z676 u30 30) u46 46)⟩,⟨Z1659,Z5371,Z1659,Z1659⟩,⟨(R u121 (R u115 Z2548 115) 121),(R (R Z5754 u43 43) u107 107),(R u121 (R u115 Z2548 115) 121),(R u121 (R u115 Z2548 115) 121)⟩,⟨Z3752,Z6948,Z3752,Z3752⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4107,Z7089,(R u65 Z64 65)⟩,⟨(R u84 Z906 84),(R Z4989 u96 96),(R (R Z7759 u28 28) u104 104),(R u84 Z906 84)⟩,⟨Z1859,(R Z5472 u91 91),Z1859,Z1859⟩,⟨(R (R Z2902 u54 54) u64 64),Z6715,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4318 u91 91) u96 96),(R Z7267 u104 104),(R u71 Z321 71)⟩,⟨(R u7 Z1137 7),(R Z5211 u91 91),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2052,Z5585,Z2052,Z2052⟩,⟨Z3325,Z6799,Z3325,Z3325⟩⟩,⟨⟨Z493,(R Z4464 u96 96),Z7436,Z493⟩,⟨(R u84 Z1435 84),Z5311,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R (R Z2346 u110 110) u125 125),(R (R Z5674 u43 43) u107 107),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3566,Z6878,Z3566,Z3566⟩⟩,⟨⟨(R u7 Z713 7),Z4665,Z7597,(R u7 Z713 7)⟩,⟨Z1718,(R (R Z5389 u43 43) u107 107),Z1718,Z1718⟩,⟨(R u115 Z2651 115),Z5777,(R u115 Z2651 115),(R u115 Z2651 115)⟩,⟨Z3794,(R Z6980 u116 116),Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4211,(R Z7140 u104 104),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z1007 84),(R (R Z5012 u43 43) u107 107),(R Z7782 u104 104),(R u84 Z1007 84)⟩,⟨Z1900,(R Z5492 u91 91),Z1900,Z1900⟩,⟨(R u121 Z2955 121),(R Z6738 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4345 u91 91),(R Z7305 u116 116),(R u7 Z338 7)⟩,⟨(R u71 Z1174 71),Z5234,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2157 u46 46),(R Z5607 u96 96),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z3376,Z6821,Z3376,Z3376⟩⟩,⟨⟨(R u12 Z561 12),Z4508,(R Z7466 u116 116),(R u12 Z561 12)⟩,⟨Z1490,Z5333,Z1490,Z1490⟩,⟨(R Z2448 u107 107),Z5695,(R Z2448 u107 107),(R Z2448 u107 107)⟩,⟨Z3614,(R Z6896 u104 104),Z3614,Z3614⟩⟩,⟨⟨(R u71 Z749 71),Z4925,Z7653,(R u71 Z749 71)⟩,⟨Z1750,Z5415,Z1750,Z1750⟩,⟨Z2683,(R (R Z5801 u43 43) u107 107),Z2683,Z2683⟩,⟨Z3830,(R Z7004 u104 104),Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3879,Z7049,(R u1 Z18 1)⟩,⟨Z811,Z4949,Z7705,Z811⟩,⟨(R u115 Z1794 115),(R (R Z5439 u91 91) u96 96),(R u115 Z1794 115),(R u115 Z1794 115)⟩,⟨Z2827,Z5840,Z2827,Z2827⟩⟩,⟨⟨Z267,Z4260,Z7179,Z267⟩,⟨Z1056,Z5038,(R Z7823 u104 104),Z1056⟩,⟨(R (R Z1950 u46 46) u54 54),(R (R Z5523 u43 43) u107 107),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R Z3092 u64 64),Z6761,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u65 Z421 65),Z4396,(R Z7368 u116 116),(R u65 Z421 65)⟩,⟨(R u57 Z1245 57),Z5261,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u12 Z2258 12),(R Z5632 u96 96),(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3456,(R Z6845 u28 28),Z3456,Z3456⟩⟩,⟨⟨Z646,(R (R Z4594 u43 43) u107 107),(R Z7510 u116 116),Z646⟩,⟨Z1595,Z5357,Z1595,Z1595⟩,⟨(R (R Z2505 u104 104) u128 128),Z5734,(R (R Z2505 u104 104) u128 128),(R (R Z2505 u104 104) u128 128)⟩,⟨Z3696,Z6933,Z3696,Z3696⟩⟩⟩,⟨⟨⟨Z35,(R Z4072 u96 96),Z7073,Z35⟩,⟨Z881,(R Z4966 u96 96),(R Z7737 u28 28),Z881⟩,⟨Z1830,(R Z5458 u91 91),Z1830,Z1830⟩,⟨Z2865,Z6029,Z2865,Z2865⟩⟩,⟨⟨(R u7 Z304 7),Z4288,Z7227,(R u7 Z304 7)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5197,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u7 Z1996 7),Z5550,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3257,(R Z6783 u28 28),Z3257,Z3257⟩⟩,⟨⟨Z459,(R (R (R Z4434 u43 43) u96 96) u107 107),(R Z7413 u28 28),Z459⟩,⟨(R u94 Z1320 94),(R (R Z5284 u43 43) u107 107),(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨Z2310,Z5655,Z2310,Z2310⟩,⟨Z3527,Z6863,Z3527,Z3527⟩⟩,⟨⟨Z680,Z4621,(R Z7547 u104 104),Z680⟩,⟨(R u1 Z1677 1),Z5375,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2564,(R (R Z5759 u43 43) u107 107),Z2564,Z2564⟩,⟨Z3759,(R Z6954 u104 104),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4119,Z7107,(R u65 Z68 65)⟩,⟨(R (R Z940 u20 20) u51 51),Z4994,(R Z7765 u28 28),(R (R Z940 u20 20) u51 51)⟩,⟨(R (R Z1870 u104 104) u116 116),(R (R (R Z5477 u43 43) u91 91) u107 107),(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨(R (R (R Z2928 u104 104) u118 118) u128 128),Z6720,(R (R (R Z2928 u104 104) u118 118) u128 128),(R (R (R Z2928 u104 104) u118 118) u128 128)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4322 u91 91),(R Z7276 u116 116),(R u71 Z326 71)⟩,⟨(R u7 Z1145 7),(R Z5215 u91 91),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2083,(R (R (R Z5589 u43 43) u96 96) u107 107),Z2083,Z2083⟩,⟨Z3333,Z6805,Z3333,Z3333⟩⟩,⟨⟨(R (R Z540 u76 76) u91 91),Z4474,Z7443,(R (R Z540 u76 76) u91 91)⟩,⟨Z1464,(R Z5315 u91 91),Z1464,Z1464⟩,⟨Z2411,(R (R Z5679 u43 43) u107 107),Z2411,Z2411⟩,⟨Z3572,Z6884,Z3572,Z3572⟩⟩,⟨⟨(R u7 Z720 7),Z4688,(R Z7610 u116 116),(R u7 Z720 7)⟩,⟨Z1729,Z5396,Z1729,Z1729⟩,⟨(R u115 Z2657 115),Z5786,(R u115 Z2657 115),(R u115 Z2657 115)⟩,⟨Z3801,Z6986,Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4223,Z7144,(R u84 Z179 84)⟩,⟨(R u84 Z1017 84),Z5018,(R Z7792 u116 116),(R u84 Z1017 84)⟩,⟨Z1909,(R Z5498 u91 91),Z1909,Z1909⟩,⟨(R u121 Z2962 121),Z6742,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4359 u91 91),Z7332,(R u7 Z342 7)⟩,⟨Z1191,(R Z5240 u96 96),Z1191,Z1191⟩,⟨(R Z2162 u46 46),(R Z5611 u96 96),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨Z3385,Z6826,Z3385,Z3385⟩⟩,⟨⟨Z599,Z4528,Z7471,Z599⟩,⟨(R u126 (R u94 Z1536 94) 126),(R Z5340 u96 96),(R u126 (R u94 Z1536 94) 126),(R u126 (R u94 Z1536 94) 126)⟩,⟨(R Z2452 u107 107),Z5703,(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3619,Z6900,Z3619,Z3619⟩⟩,⟨⟨Z761,Z4930,(R Z7658 u116 116),Z761⟩,⟨Z1754,(R Z5419 u91 91),Z1754,Z1754⟩,⟨Z2719,(R (R Z5806 u43 43) u107 107),Z2719,Z2719⟩,⟨Z3854,(R Z7011 u104 104),Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3883,Z7056,(R u65 Z22 65)⟩,⟨(R u65 Z840 65),(R (R Z4953 u91 91) u96 96),(R Z7713 u104 104),(R u65 Z840 65)⟩,⟨Z1818,(R Z5443 u91 91),Z1818,Z1818⟩,⟨(R u115 Z2852 115),Z5850,(R u115 Z2852 115),(R u115 Z2852 115)⟩⟩,⟨⟨Z271,Z4266,Z7193,Z271⟩,⟨Z1070,Z5043,(R Z7828 u116 116),Z1070⟩,⟨(R (R (R Z1974 u104 104) u110 110) u118 118),Z5528,(R (R (R Z1974 u104 104) u110 110) u118 118),(R (R (R Z1974 u104 104) u110 110) u118 118)⟩,⟨Z3107,Z6766,Z3107,Z3107⟩⟩,⟨⟨(R u65 Z428 65),Z4411,(R Z7389 u104 104),(R u65 Z428 65)⟩,⟨(R u121 Z1279 121),Z5270,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u12 Z2262 12),(R Z5637 u96 96),(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3491,Z6849,Z3491,Z3491⟩⟩,⟨⟨Z651,(R (R Z4600 u43 43) u107 107),Z7516,Z651⟩,⟨(R Z1603 u96 96),Z5362,(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨(R u57 Z2515 57),Z5740,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3712,Z6938,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4082,(R Z7077 u104 104),(R u1 Z39 1)⟩,⟨(R Z887 u20 20),(R Z4979 u96 96),(R Z7742 u28 28),(R Z887 u20 20)⟩,⟨Z1834,(R Z5463 u91 91),Z1834,Z1834⟩,⟨Z2875,(R Z6329 u104 104),Z2875,Z2875⟩⟩,⟨⟨(R u7 Z310 7),Z4301,(R Z7246 u116 116),(R u7 Z310 7)⟩,⟨(R u94 Z1110 94),Z5201,(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨(R u71 Z2019 71),(R (R Z5557 u43 43) u107 107),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R Z3261 u125 125) u128 128),Z6787,(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨Z485,(R Z4440 u96 96),(R Z7418 u104 104),Z485⟩,⟨(R u94 Z1331 94),Z5295,(R u94 Z1331 94),(R u94 Z1331 94)⟩,⟨(R (R Z2320 u46 46) u61 61),Z5664,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3534,(R Z6867 u116 116),Z3534,Z3534⟩⟩,⟨⟨Z689,Z4636,(R (R Z7559 u104 104) u116 116),Z689⟩,⟨(R u65 Z1695 65),Z5380,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2585 u54 54),Z5766,(R Z2585 u54 54),(R Z2585 u54 54)⟩,⟨Z3764,Z6962,Z3764,Z3764⟩⟩⟩,⟨⟨⟨Z87,(R Z4195 u91 91),Z7119,Z87⟩,⟨(R u115 (R u84 Z947 84) 115),Z4999,(R Z7771 u104 104),(R u115 (R u84 Z947 84) 115)⟩,⟨Z1876,(R Z5481 u91 91),Z1876,Z1876⟩,⟨(R u57 Z2935 57),Z6725,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4330 u91 91),Z7295,(R u71 Z330 71)⟩,⟨(R u71 Z1158 71),(R Z5220 u91 91),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 Z2119 121),(R Z5595 u96 96),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3341,Z6809,Z3341,Z3341⟩⟩,⟨⟨(R u12 Z547 12),Z4484,(R Z7450 u28 28),(R u12 Z547 12)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5319 u91 91),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R Z2426 u43 43),Z5684,(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3589,Z6888,Z3589,Z3589⟩⟩,⟨⟨(R u71 Z733 71),Z4716,Z7634,(R u71 Z733 71)⟩,⟨Z1735,Z5401,Z1735,Z1735⟩,⟨(R (R u115 Z2661 115) u116 116),(R (R Z5790 u43 43) u107 107),(R (R u115 Z2661 115) u116 116),(R (R u115 Z2661 115) u116 116)⟩,⟨Z3809,(R Z6993 u28 28),Z3809,Z3809⟩⟩⟩,⟨⟨⟨Z194,Z4232,(R Z7153 u104 104),Z194⟩,⟨(R (R u84 Z1021 84) u116 116),(R (R Z5022 u43 43) u107 107),Z7797,(R (R u84 Z1021 84) u116 116)⟩,⟨Z1920,(R Z5507 u91 91),Z1920,Z1920⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z6746 u116 116),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4367 u91 91),Z7340,(R u71 Z362 71)⟩,⟨(R Z1203 u20 20),(R Z5245 u96 96),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2177,(R Z5616 u96 96),Z2177,Z2177⟩,⟨Z3425,Z6830,Z3425,Z3425⟩⟩,⟨⟨Z618,Z4545,(R Z7482 u104 104),Z618⟩,⟨(R (R u94 Z1547 94) u96 96),(R Z5344 u96 96),(R (R u94 Z1547 94) u96 96),(R (R u94 Z1547 94) u96 96)⟩,⟨Z2461,Z5711,Z2461,Z2461⟩,⟨Z3644,Z6917,Z3644,Z3644⟩⟩,⟨⟨Z772,Z4935,(R Z7665 u116 116),Z772⟩,⟨Z1758,(R Z5424 u91 91),Z1758,Z1758⟩,⟨(R (R Z2743 u54 54) u61 61),(R (R Z5814 u43 43) u107 107),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z3861,(R Z7020 u116 116),Z3861,Z3861⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3868,Z7038,(R u1 Z6 1)⟩,⟨Z799,Z4941,(R (R Z7695 u28 28) u116 116),Z799⟩,⟨Z1763,(R (R Z5431 u91 91) u96 96),Z1763,Z1763⟩,⟨Z2764,Z5821,Z2764,Z2764⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4248,(R Z7164 u104 104),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1030,(R (R Z5028 u43 43) u107 107),(R Z7808 u104 104),Z1030⟩,⟨Z1925,(R Z5514 u96 96),Z1925,Z1925⟩,⟨(R u57 Z3022 57),Z6753,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R Z386 u104 104),Z4376,(R Z7348 u104 104),(R Z386 u104 104)⟩,⟨(R u84 Z1221 84),Z5251,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R (R Z2188 u110 110) u122 122),(R (R (R Z5622 u43 43) u96 96) u107 107),(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,⟨Z3443,(R Z6837 u116 116),Z3443,Z3443⟩⟩,⟨⟨Z629,Z4562,Z7490,Z629⟩,⟨Z1557,(R Z5350 u96 96),Z1557,Z1557⟩,⟨(R (R Z2478 u46 46) u64 64),(R (R Z5718 u43 43) u107 107),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3663,Z6925,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3962,(R Z7063 u104 104),(R u65 Z28 65)⟩,⟨(R u65 Z851 65),(R Z4958 u91 91),(R (R Z7725 u104 104) u116 116),(R u65 Z851 65)⟩,⟨Z1823,(R Z5448 u91 91),Z1823,Z1823⟩,⟨(R u115 Z2857 115),Z5859,(R u115 Z2857 115),(R u115 Z2857 115)⟩⟩,⟨⟨Z291,(R (R Z4278 u43 43) u107 107),Z7199,Z291⟩,⟨Z1076,Z5053,(R Z7845 u104 104),Z1076⟩,⟨(R u7 Z1984 7),Z5540,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3211,Z6771,Z3211,Z3211⟩⟩,⟨⟨(R u12 Z443 12),Z4420,Z7399,(R u12 Z443 12)⟩,⟨(R (R Z1311 u28 28) u30 30),Z5276,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R Z2289 u107 107),(R Z5648 u96 96),(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨Z3505,(R Z6854 u116 116),Z3505,Z3505⟩⟩,⟨⟨Z663,(R (R Z4613 u43 43) u107 107),Z7531,Z663⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5367,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2542 121),Z5750,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3738,Z6943,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4092,Z7084,(R u1 Z45 1)⟩,⟨(R u84 Z903 84),(R Z4985 u96 96),(R (R Z7754 u28 28) u104 104),(R u84 Z903 84)⟩,⟨Z1846,(R Z5469 u91 91),Z1846,Z1846⟩,⟨Z2897,(R Z6593 u116 116),Z2897,Z2897⟩⟩,⟨⟨(R u71 Z318 71),Z4312,Z7262,(R u71 Z318 71)⟩,⟨Z1129,(R Z5208 u91 91),Z1129,Z1129⟩,⟨Z2042,Z5576,Z2042,Z2042⟩,⟨Z3321,Z6794,Z3321,Z3321⟩⟩,⟨⟨(R Z490 u76 76),(R Z4456 u96 96),Z7428,(R Z490 u76 76)⟩,⟨(R Z1364 u28 28),Z5308,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R Z2342 u110 110) u125 125),Z5671,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3550,(R Z6874 u104 104),Z3550,Z3550⟩⟩,⟨⟨Z705,Z4659,(R Z7586 u116 116),Z705⟩,⟨(R u65 Z1704 65),(R (R Z5386 u43 43) u107 107),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2610 u116 116) u122 122),Z5773,(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,⟨Z3782,Z6976,Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4204 u96 96),(R Z7133 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z1001 84),Z5009,Z7778,(R u84 Z1001 84)⟩,⟨Z1897,(R Z5488 u91 91),Z1897,Z1897⟩,⟨(R u57 Z2946 57),Z6731,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z335 7),(R (R (R Z4336 u43 43) u91 91) u107 107),(R Z7302 u104 104),(R u7 Z335 7)⟩,⟨(R u71 Z1169 71),Z5229,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2140,(R Z5602 u96 96),Z2140,Z2140⟩,⟨Z3372,Z6818,Z3372,Z3372⟩⟩,⟨⟨(R u12 Z555 12),Z4498,(R Z7459 u116 116),(R u12 Z555 12)⟩,⟨Z1484,(R Z5327 u96 96),Z1484,Z1484⟩,⟨Z2435,Z5691,Z2435,Z2435⟩,⟨Z3596,Z6893,Z3596,Z3596⟩⟩,⟨⟨(R u71 Z745 71),Z4921,(R Z7648 u28 28),(R u71 Z745 71)⟩,⟨Z1744,Z5407,Z1744,Z1744⟩,⟨Z2677,(R (R Z5798 u43 43) u107 107),Z2677,Z2677⟩,⟨Z3825,Z7001,Z3825,Z3825⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3876,Z7046,(R u1 Z14 1)⟩,⟨(R Z808 u96 96),Z4945,Z7701,(R Z808 u96 96)⟩,⟨(R Z1788 u51 51),(R (R Z5435 u91 91) u96 96),(R Z1788 u51 51),(R Z1788 u51 51)⟩,⟨(R (R Z2770 u118 118) u125 125),Z5835,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨Z247,(R Z4255 u91 91),(R Z7170 u116 116),Z247⟩,⟨Z1044,Z5033,(R Z7815 u116 116),Z1044⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z5520 u96 96),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u121 (R u115 Z3055 115) 121),Z6758,(R u121 (R u115 Z3055 115) 121),(R u121 (R u115 Z3055 115) 121)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4387 u43 43) u107 107),(R (R Z7360 u28 28) u116 116),(R u1 Z398 1)⟩,⟨(R u57 Z1239 57),Z5257,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u12 Z2255 12),(R Z5626 u96 96),(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3451,(R Z6842 u28 28),Z3451,Z3451⟩⟩,⟨⟨Z638,Z4584,Z7505,Z638⟩,⟨Z1566,(R (R Z5354 u43 43) u107 107),Z1566,Z1566⟩,⟨(R (R (R Z2501 u104 104) u110 110) u128 128),(R (R Z5724 u43 43) u107 107),(R (R (R Z2501 u104 104) u110 110) u128 128),(R (R (R Z2501 u104 104) u110 110) u128 128)⟩,⟨Z3689,Z6929,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4060,Z7069,(R u65 Z32 65)⟩,⟨Z859,(R Z4963 u91 91),(R Z7734 u28 28),Z859⟩,⟨Z1827,(R Z5453 u91 91),Z1827,Z1827⟩,⟨(R u115 Z2862 115),Z5869,(R u115 Z2862 115),(R u115 Z2862 115)⟩⟩,⟨⟨Z296,Z4285,Z7204,Z296⟩,⟨Z1088,(R Z5193 u91 91),Z1088,Z1088⟩,⟨(R u7 Z1992 7),Z5544,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R Z3234 u61 61) u64 64),Z6776,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u12 Z454 12),(R Z4428 u96 96),(R Z7406 u104 104),(R u12 Z454 12)⟩,⟨Z1316,(R (R Z5281 u43 43) u107 107),Z1316,Z1316⟩,⟨(R (R Z2293 u76 76) u107 107),(R Z5652 u96 96),(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,⟨Z3521,Z6859,Z3521,Z3521⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z4618 u43 43) u107 107),Z7539,(R (R Z677 u30 30) u46 46)⟩,⟨(R u1 Z1663 1),Z5372,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2550 121),(R (R Z5755 u43 43) u107 107),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3754,Z6950,Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4108,(R Z7090 u104 104),(R u65 Z65 65)⟩,⟨Z915,(R Z4990 u96 96),(R (R (R Z7761 u28 28) u104 104) u116 116),Z915⟩,⟨(R (R Z1865 u104 104) u116 116),(R (R (R Z5473 u43 43) u91 91) u107 107),(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨(R (R Z2904 u54 54) u64 64),Z6716,(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4319 u91 91) u96 96),(R Z7270 u116 116),(R u71 Z322 71)⟩,⟨(R u7 Z1139 7),(R Z5212 u91 91),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2053,Z5586,Z2053,Z2053⟩,⟨Z3326,Z6800,Z3326,Z3326⟩⟩,⟨⟨(R u12 Z496 12),(R Z4467 u96 96),Z7437,(R u12 Z496 12)⟩,⟨(R (R (R Z1443 u76 76) u91 91) u96 96),Z5312,(R (R (R Z1443 u76 76) u91 91) u96 96),(R (R (R Z1443 u76 76) u91 91) u96 96)⟩,⟨Z2401,(R (R Z5676 u43 43) u107 107),Z2401,Z2401⟩,⟨Z3568,(R Z6879 u116 116),Z3568,Z3568⟩⟩,⟨⟨(R u7 Z714 7),Z4668,Z7599,(R u7 Z714 7)⟩,⟨Z1723,Z5391,Z1723,Z1723⟩,⟨(R u115 Z2652 115),Z5778,(R u115 Z2652 115),(R u115 Z2652 115)⟩,⟨Z3795,Z6983,Z3795,Z3795⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4216,Z7141,(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z1008 84),Z5013,(R Z7785 u116 116),(R u84 Z1008 84)⟩,⟨Z1902,(R Z5493 u91 91),Z1902,Z1902⟩,⟨(R u121 Z2956 121),Z6739,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4347 u91 91),Z7314,(R u7 Z339 7)⟩,⟨(R u71 Z1175 71),(R Z5235 u96 96),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2159 u46 46),(R (R (R Z5608 u43 43) u96 96) u107 107),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3378,Z6822,Z3378,Z3378⟩⟩,⟨⟨(R u12 Z564 12),Z4510,Z7468,(R u12 Z564 12)⟩,⟨(R Z1499 u125 125),Z5334,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R Z2449 u107 107),Z5696,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3615,Z6897,Z3615,Z3615⟩⟩,⟨⟨(R u71 Z751 71),Z4926,Z7654,(R u71 Z751 71)⟩,⟨Z1751,Z5416,Z1751,Z1751⟩,⟨(R (R Z2689 u20 20) u51 51),(R (R Z5803 u43 43) u107 107),(R (R Z2689 u20 20) u51 51),(R (R Z2689 u20 20) u51 51)⟩,⟨Z3832,Z7005,Z3832,Z3832⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3880,Z7050,(R u65 Z19 65)⟩,⟨(R u1 Z814 1),Z4950,(R Z7707 u104 104),(R u1 Z814 1)⟩,⟨(R u115 Z1797 115),(R (R Z5440 u91 91) u96 96),(R u115 Z1797 115),(R u115 Z1797 115)⟩,⟨Z2839,Z5842,Z2839,Z2839⟩⟩,⟨⟨Z268,(R Z4263 u96 96),Z7185,Z268⟩,⟨Z1058,Z5039,(R Z7824 u104 104),Z1058⟩,⟨Z1957,Z5524,Z1957,Z1957⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z6762 u116 116),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u65 Z422 65),Z4400,(R Z7372 u104 104),(R u65 Z422 65)⟩,⟨(R u57 Z1248 57),Z5264,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2259,(R Z5634 u96 96),Z2259,Z2259⟩,⟨Z3458,(R (R Z6846 u28 28) u116 116),Z3458,Z3458⟩⟩,⟨⟨Z647,(R (R Z4595 u43 43) u107 107),Z7513,Z647⟩,⟨(R (R Z1600 u91 91) u96 96),Z5359,(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨(R (R (R Z2506 u104 104) u110 110) u128 128),Z5735,(R (R (R Z2506 u104 104) u110 110) u128 128),(R (R (R Z2506 u104 104) u110 110) u128 128)⟩,⟨Z3707,Z6934,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4074,Z7074,(R u1 Z36 1)⟩,⟨Z882,Z4967,(R Z7738 u28 28),Z882⟩,⟨Z1831,(R Z5460 u91 91),Z1831,Z1831⟩,⟨Z2866,Z6245,Z2866,Z2866⟩⟩,⟨⟨(R u7 Z305 7),Z4292,Z7229,(R u7 Z305 7)⟩,⟨(R (R Z1102 u30 30) u54 54),Z5198,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u7 Z1997 7),(R (R Z5552 u43 43) u107 107),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R Z3258 u125 125) u128 128),Z6784,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨Z473,(R (R (R Z4435 u43 43) u96 96) u107 107),Z7415,Z473⟩,⟨Z1322,Z5289,Z1322,Z1322⟩,⟨(R (R Z2316 u46 46) u61 61),Z5659,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3528,(R Z6864 u104 104),Z3528,Z3528⟩⟩,⟨⟨(R u94 Z681 94),Z4624,Z7549,(R u94 Z681 94)⟩,⟨(R u65 Z1689 65),Z5376,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2576,(R (R Z5760 u43 43) u107 107),Z2576,Z2576⟩,⟨Z3760,(R Z6957 u116 116),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4120,Z7109,(R u65 Z69 65)⟩,⟨(R (R Z941 u20 20) u51 51),Z4995,(R (R Z7766 u28 28) u116 116),(R (R Z941 u20 20) u51 51)⟩,⟨Z1871,(R (R (R Z5478 u43 43) u91 91) u107 107),Z1871,Z1871⟩,⟨(R (R (R Z2929 u104 104) u116 116) u128 128),(R Z6721 u28 28),(R (R (R Z2929 u104 104) u116 116) u128 128),(R (R (R Z2929 u104 104) u116 116) u128 128)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4323 u91 91),(R (R Z7285 u104 104) u116 116),(R u71 Z327 71)⟩,⟨(R u7 Z1146 7),(R Z5216 u91 91),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u57 Z2089 57),(R Z5590 u96 96),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3335,Z6806,Z3335,Z3335⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),Z4476,(R Z7444 u28 28),(R (R Z541 u76 76) u107 107)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5316 u91 91),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2415,Z5680,Z2415,Z2415⟩,⟨Z3574,Z6885,Z3574,Z3574⟩⟩,⟨⟨(R u7 Z722 7),Z4691,(R Z7616 u116 116),(R u7 Z722 7)⟩,⟨Z1730,Z5397,Z1730,Z1730⟩,⟨(R u115 Z2658 115),Z5787,(R u115 Z2658 115),(R u115 Z2658 115)⟩,⟨Z3803,(R Z6987 u104 104),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4224,Z7146,(R u84 Z183 84)⟩,⟨(R (R u84 Z1018 84) u116 116),Z5019,Z7793,(R (R u84 Z1018 84) u116 116)⟩,⟨Z1911,(R Z5504 u91 91),Z1911,Z1911⟩,⟨(R u121 Z2963 121),(R Z6743 u104 104),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4360 u91 91),Z7334,(R u7 Z343 7)⟩,⟨Z1196,(R Z5241 u96 96),Z1196,Z1196⟩,⟨Z2164,(R Z5613 u96 96),Z2164,Z2164⟩,⟨Z3386,(R Z6827 u116 116),Z3386,Z3386⟩⟩,⟨⟨Z603,Z4532,(R Z7472 u116 116),Z603⟩,⟨(R u126 (R u94 Z1544 94) 126),(R Z5341 u96 96),(R u126 (R u94 Z1544 94) 126),(R u126 (R u94 Z1544 94) 126)⟩,⟨(R Z2453 u107 107),Z5705,(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3620,Z6903,Z3620,Z3620⟩⟩,⟨⟨(R u12 Z764 12),Z4931,Z7659,(R u12 Z764 12)⟩,⟨Z1755,(R Z5421 u91 91),Z1755,Z1755⟩,⟨Z2735,(R (R Z5811 u43 43) u107 107),Z2735,Z2735⟩,⟨Z3858,(R Z7014 u116 116),Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3884,Z7059,(R u65 Z23 65)⟩,⟨(R u65 Z843 65),(R Z4954 u91 91),Z7715,(R u65 Z843 65)⟩,⟨Z1819,(R Z5444 u91 91),Z1819,Z1819⟩,⟨Z2853,Z5851,Z2853,Z2853⟩⟩,⟨⟨Z284,Z4268,Z7195,Z284⟩,⟨Z1072,Z5044,(R Z7830 u116 116),Z1072⟩,⟨(R (R Z1975 u110 110) u118 118),Z5529,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨(R (R (R Z3118 u116 116) u122 122) u128 128),Z6767,(R (R (R Z3118 u116 116) u122 122) u128 128),(R (R (R Z3118 u116 116) u122 122) u128 128)⟩⟩,⟨⟨(R u65 Z430 65),Z4412,(R (R Z7390 u104 104) u116 116),(R u65 Z430 65)⟩,⟨(R u121 Z1280 121),Z5271,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2279,(R Z5639 u96 96),Z2279,Z2279⟩,⟨Z3498,Z6850,Z3498,Z3498⟩⟩,⟨⟨Z652,(R (R Z4607 u43 43) u107 107),(R Z7517 u104 104),Z652⟩,⟨(R (R Z1604 u91 91) u96 96),Z5363,(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨(R u57 Z2524 57),Z5741,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3713,Z6939,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4084,Z7078,(R u1 Z40 1)⟩,⟨(R u84 Z892 84),(R Z4981 u96 96),(R (R Z7743 u28 28) u104 104),(R u84 Z892 84)⟩,⟨Z1835,(R (R (R Z5464 u43 43) u91 91) u107 107),Z1835,Z1835⟩,⟨Z2878,(R Z6341 u116 116),Z2878,Z2878⟩⟩,⟨⟨(R u7 Z312 7),Z4303,(R Z7248 u28 28),(R u7 Z312 7)⟩,⟨(R u94 Z1113 94),Z5202,(R u94 Z1113 94),(R u94 Z1113 94)⟩,⟨(R u71 Z2021 71),(R (R Z5558 u43 43) u107 107),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R Z3263 u125 125),(R Z6788 u104 104),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨Z486,(R Z4443 u96 96),Z7420,Z486⟩,⟨(R Z1338 u122 122),Z5296,(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨Z2332,Z5666,Z2332,Z2332⟩,⟨Z3545,Z6868,Z3545,Z3545⟩⟩,⟨⟨(R u94 Z690 94),Z4637,(R Z7564 u116 116),(R u94 Z690 94)⟩,⟨(R u65 Z1698 65),Z5381,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2586 u54 54),Z5767,(R Z2586 u54 54),(R Z2586 u54 54)⟩,⟨Z3775,Z6963,Z3775,Z3775⟩⟩⟩,⟨⟨⟨Z88,(R Z4196 u91 91),(R Z7123 u104 104),Z88⟩,⟨(R u115 (R u84 Z950 84) 115),Z5000,Z7772,(R u115 (R u84 Z950 84) 115)⟩,⟨Z1877,(R Z5482 u91 91),Z1877,Z1877⟩,⟨(R u57 Z2939 57),(R Z6726 u104 104),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4332 u91 91),Z7298,(R u71 Z331 71)⟩,⟨(R u71 Z1161 71),(R Z5221 u91 91),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 Z2126 121),(R Z5596 u96 96),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3351,Z6811,Z3351,Z3351⟩⟩,⟨⟨(R u12 Z548 12),Z4486,(R (R Z7451 u28 28) u116 116),(R u12 Z548 12)⟩,⟨(R u94 Z1475 94),(R Z5321 u91 91),(R u94 Z1475 94),(R u94 Z1475 94)⟩,⟨(R Z2427 u43 43),Z5685,(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3591,Z6889,Z3591,Z3591⟩⟩,⟨⟨(R u71 Z736 71),Z4719,Z7635,(R u71 Z736 71)⟩,⟨Z1739,Z5402,Z1739,Z1739⟩,⟨(R (R u115 Z2662 115) u116 116),(R (R Z5793 u43 43) u107 107),(R (R u115 Z2662 115) u116 116),(R (R u115 Z2662 115) u116 116)⟩,⟨Z3818,(R Z6995 u28 28),Z3818,Z3818⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4240,(R Z7156 u116 116),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R u84 Z1022 84) u116 116),(R (R Z5023 u43 43) u107 107),(R Z7798 u104 104),(R (R u84 Z1022 84) u116 116)⟩,⟨Z1921,(R Z5508 u91 91),Z1921,Z1921⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6747,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4368 u91 91),Z7342,(R u71 Z363 71)⟩,⟨(R Z1205 u20 20),(R Z5246 u96 96),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R (R Z2183 u110 110) u122 122),(R (R (R Z5617 u43 43) u96 96) u107 107),(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,⟨Z3427,Z6832,Z3427,Z3427⟩⟩,⟨⟨Z620,Z4548,Z7483,Z620⟩,⟨Z1553,(R Z5345 u96 96),Z1553,Z1553⟩,⟨Z2463,Z5713,Z2463,Z2463⟩,⟨Z3645,Z6919,Z3645,Z3645⟩⟩,⟨⟨Z774,Z4936,(R Z7671 u116 116),Z774⟩,⟨Z1759,(R Z5425 u91 91),Z1759,Z1759⟩,⟨(R (R Z2744 u54 54) u61 61),(R (R Z5815 u43 43) u107 107),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3862,(R Z7027 u104 104),Z3862,Z3862⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3873,Z7041,(R u1 Z7 1)⟩,⟨(R (R Z805 u76 76) u96 96),Z4942,Z7697,(R (R Z805 u76 76) u96 96)⟩,⟨Z1764,(R (R Z5432 u91 91) u96 96),Z1764,Z1764⟩,⟨(R (R Z2766 u118 118) u125 125),Z5825,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4251,(R (R Z7165 u104 104) u116 116),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1032,Z5029,(R Z7809 u104 104),Z1032⟩,⟨Z1928,(R Z5515 u96 96),Z1928,Z1928⟩,⟨(R u57 Z3031 57),(R Z6754 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z387,Z4380,Z7350,Z387⟩,⟨(R u84 Z1227 84),Z5252,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2242,(R (R (R Z5623 u43 43) u96 96) u107 107),Z2242,Z2242⟩,⟨Z3445,Z6838,Z3445,Z3445⟩⟩,⟨⟨Z632,Z4568,Z7501,Z632⟩,⟨Z1560,(R Z5351 u96 96),Z1560,Z1560⟩,⟨(R Z2479 u64 64),(R (R Z5719 u43 43) u107 107),(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3670,Z6926,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3966,Z7064,(R u65 Z29 65)⟩,⟨(R u65 Z853 65),(R Z4959 u91 91),(R Z7728 u116 116),(R u65 Z853 65)⟩,⟨Z1824,(R Z5450 u91 91),Z1824,Z1824⟩,⟨(R u115 Z2858 115),Z5860,(R u115 Z2858 115),(R u115 Z2858 115)⟩⟩,⟨⟨Z292,(R (R Z4279 u43 43) u107 107),(R Z7200 u116 116),Z292⟩,⟨Z1077,Z5054,(R (R Z7846 u104 104) u116 116),Z1077⟩,⟨(R u7 Z1986 7),Z5541,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3231,Z6772,Z3231,Z3231⟩⟩,⟨⟨Z446,(R Z4422 u96 96),(R Z7401 u28 28),Z446⟩,⟨(R Z1312 u28 28),(R (R Z5277 u43 43) u107 107),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R (R Z2290 u76 76) u107 107),(R Z5649 u96 96),(R (R Z2290 u76 76) u107 107),(R (R Z2290 u76 76) u107 107)⟩,⟨Z3506,Z6856,Z3506,Z3506⟩⟩,⟨⟨(R Z673 u30 30),(R (R Z4614 u43 43) u107 107),Z7535,(R Z673 u30 30)⟩,⟨(R (R Z1630 u30 30) u64 64),Z5369,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R u121 (R u115 Z2544 115) 121),Z5752,(R u121 (R u115 Z2544 115) 121),(R u121 (R u115 Z2544 115) 121)⟩,⟨Z3739,(R Z6944 u116 116),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4096,Z7087,(R u65 Z62 65)⟩,⟨(R u84 Z904 84),(R Z4987 u96 96),(R Z7755 u28 28),(R u84 Z904 84)⟩,⟨Z1848,(R Z5470 u91 91),Z1848,Z1848⟩,⟨(R (R Z2899 u54 54) u64 64),Z6713,(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4315 u91 91),(R Z7263 u116 116),(R u71 Z319 71)⟩,⟨(R u7 Z1132 7),(R (R Z5209 u91 91) u96 96),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2044,Z5582,Z2044,Z2044⟩,⟨Z3322,Z6795,Z3322,Z3322⟩⟩,⟨⟨Z491,(R Z4459 u96 96),(R Z7429 u104 104),Z491⟩,⟨(R Z1365 u28 28),Z5309,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R (R Z2344 u110 110) u125 125),(R (R Z5672 u43 43) u107 107),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3563,(R Z6875 u104 104),Z3563,Z3563⟩⟩,⟨⟨(R u7 Z707 7),Z4660,(R Z7591 u28 28),(R u7 Z707 7)⟩,⟨Z1706,(R (R Z5387 u43 43) u107 107),Z1706,Z1706⟩,⟨(R (R Z2611 u118 118) u122 122),Z5775,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,⟨Z3783,(R Z6977 u104 104),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4207,(R Z7134 u28 28),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z1002 84),Z5010,Z7779,(R u84 Z1002 84)⟩,⟨Z1898,(R Z5490 u91 91),Z1898,Z1898⟩,⟨(R u57 Z2947 57),Z6732,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4342 u91 91),Z7303,(R u7 Z336 7)⟩,⟨(R u71 Z1171 71),Z5232,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2145,(R Z5604 u96 96),Z2145,Z2145⟩,⟨Z3373,(R Z6819 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R u12 Z557 12),Z4504,Z7461,(R u12 Z557 12)⟩,⟨Z1485,Z5328,Z1485,Z1485⟩,⟨Z2437,Z5692,Z2437,Z2437⟩,⟨Z3609,Z6894,Z3609,Z3609⟩⟩,⟨⟨(R u71 Z746 71),(R Z4922 u91 91),(R (R Z7650 u28 28) u116 116),(R u71 Z746 71)⟩,⟨Z1746,Z5413,Z1746,Z1746⟩,⟨Z2678,(R (R Z5799 u43 43) u107 107),Z2678,Z2678⟩,⟨Z3827,Z7002,Z3827,Z3827⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3877,Z7047,(R u1 Z15 1)⟩,⟨(R (R Z809 u76 76) u96 96),Z4946,Z7702,(R (R Z809 u76 76) u96 96)⟩,⟨(R (R Z1790 u43 43) u51 51),(R (R Z5436 u91 91) u96 96),(R (R Z1790 u43 43) u51 51),(R (R Z1790 u43 43) u51 51)⟩,⟨(R Z2771 u125 125),Z5837,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨Z262,(R Z4256 u91 91),(R Z7172 u116 116),Z262⟩,⟨Z1046,Z5034,(R Z7817 u116 116),Z1046⟩,⟨(R (R Z1948 u46 46) u54 54),Z5521,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z3071,(R Z6759 u104 104),Z3071,Z3071⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4388 u43 43) u107 107),Z7364,(R u65 Z415 65)⟩,⟨(R u57 Z1242 57),Z5258,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2256,(R Z5629 u96 96),Z2256,Z2256⟩,⟨Z3452,(R (R Z6843 u28 28) u104 104),Z3452,Z3452⟩⟩,⟨⟨Z641,(R (R Z4590 u43 43) u107 107),Z7506,Z641⟩,⟨Z1579,Z5355,Z1579,Z1579⟩,⟨(R (R Z2503 u110 110) u128 128),Z5730,(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,⟨Z3691,(R Z6930 u116 116),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4064 u91 91),Z7070,(R u65 Z33 65)⟩,⟨Z864,(R Z4964 u91 91),(R Z7735 u28 28),Z864⟩,⟨Z1828,(R Z5454 u91 91),Z1828,Z1828⟩,⟨(R u115 Z2863 115),Z5871,(R u115 Z2863 115),(R u115 Z2863 115)⟩⟩,⟨⟨Z297,Z4286,(R Z7217 u28 28),Z297⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5195 u96 96),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u7 Z1993 7),Z5548,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R Z3235 u61 61) u64 64),(R Z6777 u116 116),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R u12 Z456 12),(R Z4430 u96 96),(R Z7409 u116 116),(R u12 Z456 12)⟩,⟨Z1317,(R (R Z5282 u43 43) u107 107),Z1317,Z1317⟩,⟨(R Z2294 u76 76),Z5653,(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3524,Z6860,Z3524,Z3524⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R Z4619 u43 43) u107 107),(R Z7541 u104 104),(R (R Z678 u30 30) u46 46)⟩,⟨(R u1 Z1666 1),(R (R Z5373 u43 43) u107 107),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2551 121),(R (R Z5757 u43 43) u107 107),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3756,Z6952,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4112,Z7092,(R u65 Z66 65)⟩,⟨Z917,Z4992,(R Z7763 u28 28),Z917⟩,⟨(R (R Z1867 u104 104) u116 116),(R (R (R Z5474 u43 43) u91 91) u107 107),(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨(R (R (R (R Z2925 u104 104) u116 116) u118 118) u128 128),Z6717,(R (R (R (R Z2925 u104 104) u116 116) u118 118) u128 128),(R (R (R (R Z2925 u104 104) u116 116) u118 118) u128 128)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4320 u91 91) u96 96),(R Z7273 u104 104),(R u71 Z324 71)⟩,⟨(R u7 Z1141 7),(R (R (R Z5213 u43 43) u91 91) u107 107),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2055,(R Z5587 u96 96),Z2055,Z2055⟩,⟨Z3327,Z6803,Z3327,Z3327⟩⟩,⟨⟨(R u12 Z499 12),(R Z4468 u96 96),(R Z7439 u104 104),(R u12 Z499 12)⟩,⟨Z1447,(R Z5313 u91 91),Z1447,Z1447⟩,⟨Z2403,(R (R Z5677 u43 43) u107 107),Z2403,Z2403⟩,⟨Z3569,(R Z6881 u116 116),Z3569,Z3569⟩⟩,⟨⟨(R u7 Z716 7),Z4671,Z7601,(R u7 Z716 7)⟩,⟨Z1724,Z5394,Z1724,Z1724⟩,⟨(R u115 Z2655 115),Z5784,(R u115 Z2655 115),(R u115 Z2655 115)⟩,⟨Z3799,Z6984,Z3799,Z3799⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4219 u43 43) u107 107),Z7142,Z141⟩,⟨(R u84 Z1010 84),Z5015,(R Z7787 u104 104),(R u84 Z1010 84)⟩,⟨Z1903,(R Z5495 u91 91),Z1903,Z1903⟩,⟨(R u121 Z2957 121),Z6740,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4348 u91 91),Z7324,(R u7 Z340 7)⟩,⟨Z1182,(R Z5237 u96 96),Z1182,Z1182⟩,⟨Z2160,(R Z5609 u96 96),Z2160,Z2160⟩,⟨Z3382,Z6823,Z3382,Z3382⟩⟩,⟨⟨(R (R u12 Z569 12) u28 28),(R (R Z4520 u43 43) u107 107),(R Z7469 u104 104),(R (R u12 Z569 12) u28 28)⟩,⟨(R u126 (R u94 Z1533 94) 126),Z5338,(R u126 (R u94 Z1533 94) 126),(R u126 (R u94 Z1533 94) 126)⟩,⟨(R Z2450 u107 107),Z5697,(R Z2450 u107 107),(R Z2450 u107 107)⟩,⟨Z3616,Z6898,Z3616,Z3616⟩⟩,⟨⟨Z754,Z4927,(R Z7655 u104 104),Z754⟩,⟨Z1752,Z5417,Z1752,Z1752⟩,⟨(R (R Z2690 u20 20) u51 51),(R (R Z5804 u43 43) u107 107),(R (R Z2690 u20 20) u51 51),(R (R Z2690 u20 20) u51 51)⟩,⟨Z3833,(R Z7007 u116 116),Z3833,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3881,(R Z7051 u116 116),(R u65 Z20 65)⟩,⟨(R u1 Z817 1),Z4951,(R Z7710 u116 116),(R u1 Z817 1)⟩,⟨(R u115 Z1803 115),(R (R Z5441 u91 91) u96 96),(R u115 Z1803 115),(R u115 Z1803 115)⟩,⟨(R Z2848 u51 51),Z5848,(R Z2848 u51 51),(R Z2848 u51 51)⟩⟩,⟨⟨Z269,(R Z4264 u96 96),Z7189,Z269⟩,⟨Z1062,Z5040,(R (R Z7825 u104 104) u116 116),Z1062⟩,⟨(R (R (R Z1971 u104 104) u110 110) u118 118),Z5525,(R (R (R Z1971 u104 104) u110 110) u118 118),(R (R (R Z1971 u104 104) u110 110) u118 118)⟩,⟨(R (R Z3094 u28 28) u64 64),Z6764,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u65 Z424 65),Z4408,(R Z7375 u116 116),(R u65 Z424 65)⟩,⟨(R u121 Z1270 121),Z5266,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u12 Z2260 12),(R Z5635 u96 96),(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3472,(R Z6847 u28 28),Z3472,Z3472⟩⟩,⟨⟨Z649,(R (R Z4596 u43 43) u107 107),Z7514,Z649⟩,⟨(R (R Z1601 u91 91) u96 96),Z5360,(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨Z2507,Z5736,Z2507,Z2507⟩,⟨Z3708,Z6935,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4076,Z7075,(R u1 Z37 1)⟩,⟨Z884,Z4977,(R (R Z7739 u28 28) u116 116),Z884⟩,⟨Z1832,(R Z5461 u91 91),Z1832,Z1832⟩,⟨(R u115 Z2868 115),(R Z6309 u28 28),(R u115 Z2868 115),(R u115 Z2868 115)⟩⟩,⟨⟨(R u7 Z306 7),Z4299,Z7232,(R u7 Z306 7)⟩,⟨Z1103,(R (R Z5199 u43 43) u107 107),Z1103,Z1103⟩,⟨(R u71 Z2016 71),(R (R Z5553 u43 43) u107 107),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R Z3259 u125 125) u128 128),Z6785,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨Z476,(R (R (R Z4436 u43 43) u96 96) u107 107),Z7416,Z476⟩,⟨(R u94 Z1326 94),Z5292,(R u94 Z1326 94),(R u94 Z1326 94)⟩,⟨(R (R Z2318 u46 46) u61 61),Z5661,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3530,Z6865,Z3530,Z3530⟩⟩,⟨⟨Z683,Z4628,(R Z7550 u116 116),Z683⟩,⟨(R u65 Z1692 65),Z5378,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2581 u54 54),Z5764,(R Z2581 u54 54),(R Z2581 u54 54)⟩,⟨Z3762,Z6959,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4191,Z7112,(R u65 Z70 65)⟩,⟨(R (R Z942 u20 20) u51 51),Z4996,Z7769,(R (R Z942 u20 20) u51 51)⟩,⟨Z1873,(R (R (R Z5479 u43 43) u91 91) u107 107),Z1873,Z1873⟩,⟨(R (R (R (R Z2930 u104 104) u116 116) u118 118) u128 128),Z6722,(R (R (R (R Z2930 u104 104) u116 116) u118 118) u128 128),(R (R (R (R Z2930 u104 104) u116 116) u118 118) u128 128)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4324 u91 91),Z7287,(R u71 Z328 71)⟩,⟨(R u7 Z1148 7),(R Z5218 u91 91),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2115 121),(R Z5591 u96 96),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3337,Z6807,Z3337,Z3337⟩⟩,⟨⟨(R (R (R Z543 u76 76) u91 91) u107 107),(R (R Z4478 u43 43) u107 107),(R Z7445 u28 28),(R (R (R Z543 u76 76) u91 91) u107 107)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5317 u91 91),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R Z2423 u43 43),Z5681,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3575,Z6886,Z3575,Z3575⟩⟩,⟨⟨(R u7 Z723 7),Z4711,(R (R Z7625 u104 104) u116 116),(R u7 Z723 7)⟩,⟨Z1731,Z5399,Z1731,Z1731⟩,⟨(R u115 Z2659 115),Z5788,(R u115 Z2659 115),(R u115 Z2659 115)⟩,⟨Z3805,(R Z6990 u116 116),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4227,(R Z7147 u104 104),(R u84 Z186 84)⟩,⟨(R (R u84 Z1019 84) u116 116),Z5020,(R Z7794 u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1914,(R Z5505 u91 91),Z1914,Z1914⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z6744,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4364 u91 91),Z7337,(R u7 Z344 7)⟩,⟨Z1197,(R Z5243 u96 96),Z1197,Z1197⟩,⟨Z2166,(R Z5614 u96 96),Z2166,Z2166⟩,⟨Z3388,Z6828,Z3388,Z3388⟩⟩,⟨⟨Z609,Z4540,(R Z7474 u104 104),Z609⟩,⟨(R u126 (R u94 Z1545 94) 126),(R Z5342 u96 96),(R u126 (R u94 Z1545 94) 126),(R u126 (R u94 Z1545 94) 126)⟩,⟨Z2454,Z5706,Z2454,Z2454⟩,⟨Z3633,Z6905,Z3633,Z3633⟩⟩,⟨⟨(R u12 Z770 12),Z4933,Z7660,(R u12 Z770 12)⟩,⟨Z1756,(R (R (R Z5422 u43 43) u91 91) u107 107),Z1756,Z1756⟩,⟨(R (R Z2740 u54 54) u61 61),(R (R Z5812 u43 43) u107 107),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3859,(R Z7017 u104 104),Z3859,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3885,Z7060,(R u65 Z25 65)⟩,⟨(R u65 Z845 65),(R Z4955 u91 91),(R Z7716 u116 116),(R u65 Z845 65)⟩,⟨Z1820,(R (R (R Z5445 u43 43) u91 91) u107 107),Z1820,Z1820⟩,⟨Z2854,Z5852,Z2854,Z2854⟩⟩,⟨⟨Z286,Z4272,Z7196,Z286⟩,⟨Z1073,Z5045,Z7831,Z1073⟩,⟨(R (R (R Z1976 u104 104) u110 110) u118 118),Z5530,(R (R (R Z1976 u104 104) u110 110) u118 118),(R (R (R Z1976 u104 104) u110 110) u118 118)⟩,⟨(R (R (R Z3119 u116 116) u122 122) u128 128),Z6768,(R (R (R Z3119 u116 116) u122 122) u128 128),(R (R (R Z3119 u116 116) u122 122) u128 128)⟩⟩,⟨⟨(R u65 Z431 65),Z4413,(R Z7391 u104 104),(R u65 Z431 65)⟩,⟨(R Z1282 u91 91),Z5273,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2280,(R Z5640 u96 96),Z2280,Z2280⟩,⟨Z3500,(R Z6851 u104 104),Z3500,Z3500⟩⟩,⟨⟨Z653,(R (R Z4610 u43 43) u107 107),Z7519,Z653⟩,⟨(R Z1605 u91 91),(R (R Z5364 u43 43) u107 107),(R Z1605 u91 91),(R Z1605 u91 91)⟩,⟨(R u121 (R u115 Z2535 115) 121),Z5742,(R u121 (R u115 Z2535 115) 121),(R u121 (R u115 Z2535 115) 121)⟩,⟨Z3715,Z6940,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4086 u43 43) u107 107),Z7079,(R u1 Z41 1)⟩,⟨(R u84 Z894 84),(R (R (R Z4982 u43 43) u96 96) u107 107),(R (R Z7749 u28 28) u104 104),(R u84 Z894 84)⟩,⟨Z1836,(R Z5465 u91 91),Z1836,Z1836⟩,⟨Z2884,Z6497,Z2884,Z2884⟩⟩,⟨⟨(R u7 Z315 7),Z4304,(R Z7251 u28 28),(R u7 Z315 7)⟩,⟨Z1114,Z5204,Z1114,Z1114⟩,⟨(R u71 Z2022 71),Z5571,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3317,Z6789,Z3317,Z3317⟩⟩,⟨⟨(R Z487 u76 76),(R Z4447 u96 96),(R Z7421 u116 116),(R Z487 u76 76)⟩,⟨Z1358,Z5297,Z1358,Z1358⟩,⟨Z2334,Z5668,Z2334,Z2334⟩,⟨Z3546,(R Z6869 u104 104),Z3546,Z3546⟩⟩,⟨⟨(R u94 Z692 94),Z4640,Z7567,(R u94 Z692 94)⟩,⟨(R u65 Z1700 65),(R (R Z5382 u43 43) u107 107),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2596,Z5768,Z2596,Z2596⟩,⟨Z3776,Z6971,Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4199,(R Z7126 u116 116),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z997 84),Z5002,Z7773,(R u84 Z997 84)⟩,⟨Z1879,(R Z5485 u91 91),Z1879,Z1879⟩,⟨(R u57 Z2940 57),Z6728,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z332 71),(R (R (R Z4333 u43 43) u91 91) u107 107),Z7299,(R u71 Z332 71)⟩,⟨(R u71 Z1163 71),(R Z5222 u96 96),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 Z2128 121),(R Z5597 u96 96),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3353,Z6812,Z3353,Z3353⟩⟩,⟨⟨(R u12 Z550 12),Z4489,Z7455,(R u12 Z550 12)⟩,⟨(R u94 Z1476 94),(R Z5324 u91 91),(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨Z2429,Z5687,Z2429,Z2429⟩,⟨Z3593,Z6890,Z3593,Z3593⟩⟩,⟨⟨(R u71 Z739 71),Z4724,Z7636,(R u71 Z739 71)⟩,⟨Z1740,Z5404,Z1740,Z1740⟩,⟨(R (R u115 Z2663 115) u116 116),(R (R Z5794 u43 43) u107 107),(R (R u115 Z2663 115) u116 116),(R (R u115 Z2663 115) u116 116)⟩,⟨Z3821,(R (R Z6996 u28 28) u104 104),Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4241,(R Z7158 u104 104),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1023,(R (R Z5025 u43 43) u107 107),(R Z7801 u116 116),Z1023⟩,⟨Z1922,(R Z5509 u96 96),Z1922,Z1922⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6748,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4371 u96 96),Z7344,(R u71 Z365 71)⟩,⟨(R Z1207 u20 20),Z5248,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R (R Z2185 u110 110) u122 122),(R (R (R Z5618 u43 43) u96 96) u107 107),(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,⟨Z3428,Z6833,Z3428,Z3428⟩⟩,⟨⟨Z621,(R (R Z4554 u43 43) u107 107),(R Z7484 u116 116),Z621⟩,⟨Z1554,(R Z5346 u96 96),Z1554,Z1554⟩,⟨Z2472,Z5715,Z2472,Z2472⟩,⟨Z3647,Z6920,Z3647,Z3647⟩⟩,⟨⟨(R u12 Z777 12),(R Z4937 u91 91),(R Z7688 u28 28),(R u12 Z777 12)⟩,⟨Z1760,(R Z5428 u91 91),Z1760,Z1760⟩,⟨Z2757,(R (R Z5816 u43 43) u107 107),Z2757,Z2757⟩,⟨Z3863,(R (R Z7029 u104 104) u116 116),Z3863,Z3863⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35139 ok35139)
