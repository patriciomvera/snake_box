import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1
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
private def s20282 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 116553870213164) (lf 90117) (lf 90117)) (node (lf 90067113590792198824411146) (lf 7674521149379438624776) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1540295950055653398) (lf 8781559997477323096102) (lf 1540295950055653398) (lf 1540295950055653398)) (lf 3359031)) (node (node (lf 1400971) (lf 125351036977210) (lf 1400971) (lf 1400971)) (node (lf 34638576050203) (lf 5682263784414951669772) (lf 34638576050203) (lf 34638576050203)) (node (lf 1876069) (lf 1071978764487688286) (lf 1876069) (lf 1876069)) (lf 3359083)) (node (node (lf 14161240211) (lf 8855464086054305038408) (lf 14161240211) (lf 14161240211)) (node (lf 6912794691) (lf 7305604288900155785236) (lf 6912794691) (lf 6912794691)) (lf 140203907735727) (lf 116557292929078)) (node (node (lf 4362346525) (lf 1117015860944126048) (lf 4362346525) (lf 4362346525)) (node (lf 7449747535) (lf 1071939182069088278) (lf 7449747535) (lf 7449747535)) (lf 16712122552) (lf 1035951068658057312))) (node (node (node (lf 1204363) (lf 1080989262411497516) (lf 1204363) (lf 1204363)) (node (lf 7449485359) (lf 720650714149552136) (lf 7449485359) (lf 7449485359)) (node (lf 1558295504352788506) (lf 8191210149419573297200) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3522881)) (node (node (lf 81605370723245044590002182) (lf 123152416636986) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 17047216286) (lf 5903633720499123699724) (lf 17047216286) (lf 17047216286)) (lf 56631493189671) (lf 3506547)) (node (node (lf 1543675913) (lf 8855392030659290234956) (lf 1543675913) (lf 1543675913)) (node (lf 44535120453641) (lf 8191246162823429537812) (lf 44535120453641) (lf 44535120453641)) (lf 1657386792661942320) (lf 123154631229498)) (node (node (lf 3422871587) (lf 1117019159479009382) (lf 3422871587) (lf 3422871587)) (node (lf 16040845519) (lf 7010510433512864399392) (lf 16040845519) (lf 16040845519)) (lf 3187075) (lf 1117019160754192486))) (node (node (node (lf 9463472261) (lf 125351036977206) (lf 9463472261) (lf 9463472261)) (node (lf 16040583343) (lf 7305676339897124077576) (lf 16040583343) (lf 16040583343)) (node (lf 105785658228184424664121374) (lf 114361558171728) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3178833)) (node (node (lf 1187857) (lf 1117002666804314176) (lf 1187857) (lf 1187857)) (node (lf 14161600707) (lf 828750301761896460) (lf 14161600707) (lf 14161600707)) (lf 62129454243941) (lf 3473789)) (node (node (lf 119857170497674) (lf 9150593983432754987092) (lf 119857170497674) (lf 119857170497674)) (node (lf 936859236700815496) (lf 6272631657866327261206) (lf 936859236700815496) (lf 936859236700815496)) (lf 13651122103079349665842) (lf 136348770959424)) (node (node (lf 1876133) (lf 999903578733396030) (lf 1876133) (lf 1876133)) (node (lf 132506252353737) (lf 7674728328156437577760) (lf 132506252353737) (lf 132506252353737)) (lf 3195149) (lf 4295442460))) (node (node (node (lf 1368199) (lf 123152416636982) (lf 1368199) (lf 1368199)) (node (lf 1466533) (lf 8191210127429340741640) (lf 1466533) (lf 1466533)) (node (lf 193520556703776) (lf 7674737355146901635140) (lf 193520556703776) (lf 193520556703776)) (lf 3490139)) (node (node (lf 11879456905) (lf 1117019159478976576) (lf 11879456905) (lf 11879456905)) (node (lf 117111747322053) (lf 909828289194442764) (lf 117111747322053) (lf 117111747322053)) (lf 1630363545429098538) (lf 123154362794012)) (node (node (lf 6375596059) (lf 8486511200076538052698) (lf 6375596059) (lf 6375596059)) (node (lf 44535388921869) (lf 909828289865531414) (lf 44535388921869) (lf 44535388921869)) (lf 8523800679) (lf 1008922873824018516)) (node (node (lf 12416589991) (lf 828743704423596040) (lf 12416589991) (lf 12416589991)) (node (lf 14295916739) (lf 8191210142822503530532) (lf 14295916739) (lf 14295916739)) (lf 3277089) (lf 1026943867054456860)))) (node (node (node (node (lf 548875) (lf 1117002666804314156) (lf 548875) (lf 548875)) (node (lf 95668988559498) (lf 5903651732698609958920) (lf 95668988559498) (lf 95668988559498)) (node (lf 16711950549) (lf 7010555475006696325162) (lf 16711950549) (lf 16711950549)) (lf 3359035)) (node (node (lf 42333143932933) (lf 1080973869248479290) (lf 42333143932933) (lf 42333143932933)) (node (lf 1414162721943142426) (lf 6272559594774731063308) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 107598678058756990325784612) (lf 3162479)) (node (node (lf 5704491029) (lf 8855473093253559795784) (lf 5704491029) (lf 5704491029)) (node (lf 127007486189767) (lf 828750302298767380) (lf 127007486189767) (lf 127007486189767)) (lf 1144046262788341934) (lf 126453166161974)) (node (node (lf 6510092321) (lf 9372063005305799114848) (lf 6510092321) (lf 6510092321)) (node (lf 6375989319) (lf 6493974574551758274586) (lf 6375989319) (lf 6375989319)) (lf 1720444884563640414) (lf 1080987065200279648))) (node (node (node (lf 1597587) (lf 136347495776300) (lf 1597587) (lf 1597587)) (node (lf 4228243495) (lf 738665112659066888) (lf 4228243495) (lf 4228243495)) (node (lf 122060489244826) (lf 882809992917844030) (lf 122060489244826) (lf 122060489244826)) (lf 3162439)) (node (node (lf 1433745) (lf 1117018059967332410) (lf 1433745) (lf 1433745)) (node (lf 175926223028272) (lf 828744804203675660) (lf 175926223028272) (lf 175926223028272)) (lf 131407143526599) (lf 3408249)) (node (node (lf 153933775552520) (lf 8486529206778466173004) (lf 153933775552520) (lf 153933775552520)) (node (lf 57729259970569) (lf 6272586621870053474326) (lf 57729259970569) (lf 57729259970569)) (lf 16175186096) (lf 139647305891898)) (node (node (lf 11476983971) (lf 1144050653250650218) (lf 11476983971) (lf 11476983971)) (node (lf 62128917192781) (lf 7674638256163890004000) (lf 62128917192781) (lf 62128917192781)) (lf 3416479) (lf 1117024658043895920))) (node (node (node (lf 10000375941) (lf 1080973869248479286) (lf 10000375941) (lf 10000375941)) (node (lf 11216124826914795126800) (lf 7010555456314998652936) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 140202833862815) (lf 7674728344649111994430) (lf 140202833862815) (lf 140202833862815)) (lf 3391829)) (node (node (lf 5435957261) (lf 1035944469373550656) (lf 5435957261) (lf 5435957261)) (node (lf 1613893) (lf 7674566187574735667212) (lf 1613893) (lf 1613893)) (lf 62129454243913) (lf 3383707)) (node (node (lf 15944730714125) (lf 9150611997831264501844) (lf 15944730714125) (lf 15944730714125)) (node (lf 99740291233317385855918090) (lf 828753600967917590) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 1859795) (lf 1008916276754251848)) (node (node (lf 56628540203047) (lf 5534653800828964536328) (lf 56628540203047) (lf 56628540203047)) (node (lf 8855446076609906966728) (lf 8191246169420499304480) (lf 8855446076609906966728) (lf 8855446076609906966728)) (lf 3244303) (lf 125351036977180))) (node (node (node (lf 4899086345) (lf 125351439925302) (lf 4899086345) (lf 4899086345)) (node (lf 1515669) (lf 7674728314962298044424) (lf 1515669) (lf 1515669)) (node (lf 15101206689) (lf 936856481612562500) (lf 15101206689) (lf 15101206689)) (lf 3408225)) (node (node (lf 14027202705) (lf 1144050653250650176) (lf 14027202705) (lf 14027202705)) (node (lf 125907571875973) (lf 855760901994168332) (lf 125907571875973) (lf 125907571875973)) (lf 69826572574827) (lf 9328574508)) (node (node (lf 10805829787) (lf 9371972930014716657754) (lf 10805829787) (lf 10805829787)) (node (lf 1495239061920055308) (lf 7305766419586253045782) (lf 1495239061920055308) (lf 1495239061920055308)) (lf 7986798647) (lf 1080980467862077524)) (node (node (lf 11879620745) (lf 666607518621007880) (lf 11879620745) (lf 11879620745)) (node (lf 1531287650685304900) (lf 8781415882289246978086) (lf 1531287650685304900) (lf 1531287650685304900)) (lf 3227943) (lf 1144037459110920220)))) (node (node (node (node (lf 1106053) (lf 1026937269984591916) (lf 1106053) (lf 1106053)) (node (lf 26941055131661) (lf 7305604282303086018568) (lf 26941055131661) (lf 26941055131661)) (node (lf 16644833492) (lf 7453340383171314171946) (lf 16644833492) (lf 16644833492)) (lf 3506491)) (node (node (lf 81000834017453136398098442) (lf 1035940071326974010) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 69823350956091) (lf 7231790286609372577804) (lf 69823350956091) (lf 69823350956091)) (lf 15369781412) (lf 3342703)) (node (node (lf 116558232961156) (lf 1117002666804592712) (lf 116558232961156) (lf 116558232961156)) (node (lf 1035937878814244998) (lf 7674566191972782178324) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 1144045712428351662) (lf 139647037456438)) (node (node (lf 15033704606) (lf 9371981942711529554020) (lf 15033704606) (lf 15033704606)) (node (lf 14027448519) (lf 7305631313796454940698) (lf 14027448519) (lf 14027448519)) (lf 140204310388959) (lf 125353654567012))) (node (node (node (lf 872488965) (lf 112155286782006) (lf 872488965) (lf 872488965)) (node (lf 11879702695) (lf 7010510420318724866056) (lf 11879702695) (lf 11879702695)) (node (lf 1826911) (lf 999903583229689918) (lf 1826911) (lf 1826911)) (lf 3490121)) (node (node (lf 1695883) (lf 136347495776314) (lf 1695883) (lf 1695883)) (node (lf 1597507) (lf 6272586616372495335436) (lf 1597507) (lf 1597507)) (lf 135805726941351) (lf 3506553)) (node (node (lf 85231410240267290920763402) (lf 1035940071595622476) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 13490512069) (lf 6125039690877872898070) (lf 13490512069) (lf 13490512069)) (lf 958563) (lf 119855827861568)) (node (node (lf 15235113123) (lf 720652914045222924) (lf 15235113123) (lf 15235113123)) (node (lf 101553901350691461298454544) (lf 891813892027105312) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 3547567) (lf 1144050654123114616))) (node (node (node (lf 13221798021) (lf 1035940071326974006) (lf 13221798021) (lf 13221798021)) (node (lf 131953275027600) (lf 891813890416492552) (lf 131953275027600) (lf 131953275027600)) (node (lf 1144037465621479582) (lf 7674737351848366751806) (lf 1144037465621479582) (lf 1144037465621479582)) (lf 3359063)) (node (node (lf 3288604689) (lf 1117012562409111616) (lf 3288604689) (lf 3288604689)) (node (lf 55531042054213) (lf 738667311682322444) (lf 55531042054213) (lf 55531042054213)) (lf 66527500738633) (lf 9059926027)) (node (node (lf 1279039888305586188) (lf 9371981933915436531796) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 120410416439491) (lf 828755799991205910) (lf 120410416439491) (lf 120410416439491)) (lf 991349) (lf 1117002667811340360)) (node (node (lf 88859811120685952352403462) (lf 6272523563778688778248) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8855446076609906933904) (lf 7010510435711887654948) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 3490073) (lf 139646432968732))) (node (node (node (lf 900799099506311300) (lf 1117019159478976566) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 34638307680295) (lf 7674737322161552801800) (lf 34638307680295) (lf 34638307680295)) (node (lf 7181475939) (lf 8191291226307494019142) (lf 7181475939) (lf 7181475939)) (lf 3391845)) (node (node (lf 10134659219) (lf 954873079279550536) (lf 10134659219) (lf 10134659219)) (node (lf 125908377182341) (lf 828744804740546580) (lf 125908377182341) (lf 125908377182341)) (lf 110621361578709332567834670) (lf 126453166161964)) (node (node (lf 10671579287) (lf 9372026973210245202010) (lf 10671579287) (lf 10671579287)) (node (lf 936861435992506508) (lf 8191237156723686408214) (lf 936861435992506508) (lf 936861435992506508)) (lf 17114783975) (lf 1008926172358901850)) (node (node (lf 101166882275492) (lf 6124994647185017716744) (lf 101166882275492) (lf 101166882275492)) (node (lf 14295916741) (lf 101166210678822) (lf 14295916741) (lf 14295916741)) (lf 3195179) (lf 1144040757645852700)))) (node (node (node (node (lf 1597573) (lf 1117012562409111596) (lf 1597573) (lf 1597573)) (node (lf 1433647) (lf 828750301493461000) (lf 1433647) (lf 1433647)) (node (lf 52232909840411) (lf 8781505956480817807402) (lf 52232909840411) (lf 52232909840411)) (lf 3375425)) (node (node (lf 112159649513604) (lf 1080980466318344250) (lf 112159649513604) (lf 112159649513604)) (node (lf 96111964126363120197550110) (lf 8191020978444014092300) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 1892455) (lf 3539313)) (node (node (lf 86871553228934) (lf 9372062992111659581512) (lf 86871553228934) (lf 86871553228934)) (node (lf 44535120453701) (lf 792714905257377812) (lf 44535120453701) (lf 44535120453701)) (lf 62129856716849) (lf 109960223064122)) (node (node (lf 1335331) (lf 9150666049822886068324) (lf 1335331) (lf 1335331)) (node (lf 14966972619) (lf 7305766421785276301338) (lf 14966972619) (lf 14966972619)) (lf 140204243271870) (lf 126450951569419))) (node (node (node (lf 1409392645) (lf 136347495383094) (lf 1409392645) (lf 1409392645)) (node (lf 12819226795) (lf 8191102041038283653128) (lf 12819226795) (lf 12819226795)) (node (lf 8523620447) (lf 936856486981271620) (lf 8523620447) (lf 8523620447)) (lf 3293515)) (node (node (lf 1433759) (lf 1008916274136809536) (lf 1433759) (lf 1433759)) (node (lf 13624713411) (lf 7305604284502109274124) (lf 13624713411) (lf 13624713411)) (lf 1108016365720846502) (lf 3375485)) (node (node (lf 120407194820755) (lf 9150666036628746534988) (lf 120407194820755) (lf 120407194820755)) (node (lf 14027399365) (lf 7305631311597431685142) (lf 14027399365) (lf 14027399365)) (lf 974899) (lf 126453166161984)) (node (node (lf 10773348923200854310916) (lf 87968782811168) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 123709085556937) (lf 7305766425083811184672) (lf 123709085556937) (lf 123709085556937)) (lf 3227913) (lf 4295409692))) (node (node (node (lf 319495) (lf 1080980466318344246) (lf 319495) (lf 319495)) (node (lf 1466531) (lf 7231979435594699227144) (lf 1466531) (lf 1466531)) (node (lf 1843297) (lf 936853183077679166) (lf 1843297) (lf 1843297)) (lf 3359067)) (node (node (lf 10805715085) (lf 1144037459110920256) (lf 10805715085) (lf 10805715085)) (node (lf 125907571876035) (lf 7010555458514021908492) (lf 125907571876035) (lf 125907571876035)) (lf 13282196226605860044872) (lf 9060139036)) (node (node (lf 4228128799) (lf 9150666041026793046100) (lf 4228128799) (lf 4228128799)) (node (lf 981896882577490058) (lf 7010555464011580047382) (lf 981896882577490058) (lf 981896882577490058)) (lf 8523817079) (lf 1035940073810214988)) (node (node (lf 1035923583015338118) (lf 5534689829625983565832) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 6107603027) (lf 792723701350400036) (lf 6107603027) (lf 6107603027)) (lf 3375389) (lf 1117002666804314140))) (node (node (node (lf 352267) (lf 1144050653250650166) (lf 352267) (lf 352267)) (node (lf 11437512784544503578662) (lf 8191264170624869285896) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 15369789603) (lf 1071965570348154950) (lf 15369789603) (lf 15369789603)) (lf 3408231)) (node (node (lf 10403111059) (lf 8412724213885960978504) (lf 10403111059) (lf 10403111059)) (node (lf 8412670170696942895236) (lf 675621314945531924) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 140203907735783) (lf 9328607286)) (node (node (lf 14966579351) (lf 9371972933313251541088) (lf 14966579351) (lf 14966579351)) (node (lf 1695823) (lf 891795196571336726) (lf 1695823) (lf 1695823)) (lf 1693419988264583272) (lf 1080983766665396314)) (node (node (lf 101166882259080) (lf 7010438362724686807048) (lf 101166882259080) (lf 101166882259080)) (node (lf 117112082825364) (lf 8191210143922015158310) (lf 117112082825364) (lf 117112082825364)) (lf 3211569) (lf 1144046255204073500))))) (node (node (node (node (node (lf 286725) (lf 136347495432236) (lf 286725) (lf 286725)) (node (lf 90068884478223274941366282) (lf 8191029983444245594120) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1540295949250248726) (lf 8191291208715307974694) (lf 1540295949250248726) (lf 1540295949250248726)) (lf 3408183)) (node (node (lf 1663115) (lf 126450682822714) (lf 1663115) (lf 1663115)) (node (lf 32439015923739) (lf 5903624713299868942348) (lf 32439015923739) (lf 32439015923739)) (lf 57731139018789) (lf 3391851)) (node (node (lf 7748434236364146507923) (lf 9150611991234194735176) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 6912860231) (lf 6051252713483388846100) (lf 6912860231) (lf 6912860231)) (lf 140203773452495) (lf 119855827861558)) (node (node (lf 6509830173) (lf 1144037459111002208) (lf 6509830173) (lf 6509830173)) (node (lf 5302214727) (lf 6051252716781923729434) (lf 5302214727) (lf 5302214727)) (lf 3113076) (lf 1035951068926492768))) (node (node (node (lf 1335435) (lf 1117018059967332396) (lf 1335435) (lf 1335435)) (node (lf 3154468903) (lf 6125057697579801018376) (lf 3154468903) (lf 3154468903)) (node (lf 122610245066907) (lf 855780693203468336) (lf 122610245066907) (lf 122610245066907)) (lf 3547567)) (node (node (lf 1187979) (lf 1080987063388209210) (lf 1187979) (lf 1187979)) (node (lf 139650795946142) (lf 6051207673089068548108) (lf 139650795946142) (lf 139650795946142)) (lf 61029808136231) (lf 3539315)) (node (node (lf 2214780937) (lf 9150539935839179931724) (lf 2214780937) (lf 2214780937)) (node (lf 57729259986953) (lf 891794097059708948) (lf 57729259986953) (lf 57729259986953)) (lf 1657386792259289136) (lf 126450682773515)) (node (node (lf 6644097059) (lf 9150666050922397696102) (lf 6644097059) (lf 6644097059)) (node (lf 1712209) (lf 8191102054232423186464) (lf 1712209) (lf 1712209)) (lf 3195139) (lf 1144040758518464614))) (node (node (node (lf 10000343173) (lf 126450682822710) (lf 10000343173) (lf 10000343173)) (node (lf 1450033) (lf 7453250292487068925960) (lf 1450033) (lf 1450033)) (node (lf 123710025195727) (lf 122058139566174) (lf 123710025195727) (lf 123710025195727)) (lf 3244369)) (node (node (lf 1140957193) (lf 1144024264971190336) (lf 1140957193) (lf 1140957193)) (node (lf 15235342531) (lf 7010483400919983849484) (lf 15235342531) (lf 15235342531)) (lf 66527500755045) (lf 3506557)) (node (node (lf 981871590588432522) (lf 8486529211176512684116) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 1663051) (lf 6493992586751244533782) (lf 1663051) (lf 1663051)) (lf 2023651) (lf 139647037456448)) (node (node (lf 15369281669) (lf 1071961172771455038) (lf 15369281669) (lf 15369281669)) (node (lf 123709085524113) (lf 8191237162221244547104) (lf 123709085524113) (lf 123709085524113)) (lf 3293453) (lf 131948912001052))) (node (node (node (lf 1630343) (lf 1080987063388209206) (lf 1630343) (lf 1630343)) (node (lf 1466517) (lf 855758702970912776) (lf 1466517) (lf 1466517)) (node (lf 15101321425) (lf 8191246189211708604484) (lf 15101321425) (lf 15101321425)) (lf 3277151)) (node (node (lf 14026940553) (lf 1144040757645852736) (lf 14026940553) (lf 14026940553)) (node (lf 125907840344261) (lf 936849886958714892) (lf 125907840344261) (lf 125907840344261)) (lf 1630361895557480490) (lf 126452897726492)) (node (node (lf 4228112407) (lf 8855446081551400173658) (lf 4228112407) (lf 4228112407)) (node (lf 42336231399437) (lf 936849887629803542) (lf 42336231399437) (lf 42336231399437)) (lf 1040503) (lf 1026937272333533268)) (node (node (lf 11879637129) (lf 7305577260705321746440) (lf 11879637129) (lf 11879637129)) (node (lf 14295916691) (lf 7010528451209908797478) (lf 14295916691) (lf 14295916691)) (lf 3195173) (lf 123152416636956)))) (node (node (node (node (lf 286739) (lf 1026932871938015276) (lf 286739) (lf 286739)) (node (lf 11678343306) (lf 6125012661583527231496) (lf 11678343306) (lf 11678343306)) (node (lf 16711852233) (lf 792726999885283370) (lf 16711852233) (lf 16711852233)) (lf 3391803)) (node (node (lf 42334217805837) (lf 1117002666804314170) (lf 42334217805837) (lf 42334217805837)) (node (lf 1564735) (lf 6493920523659648335884) (lf 1564735) (lf 1564735)) (lf 13134604253569890156580) (lf 3244399)) (node (node (lf 5704425477) (lf 9150620998433449492552) (lf 5704425477) (lf 5704425477)) (node (lf 127007486173379) (lf 7010483405318030360596) (lf 127007486173379) (lf 127007486173379)) (lf 1080995317645164718) (lf 131948911968267)) (node (node (lf 87046201075363972919820304) (lf 1035953265735155812) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 7449731143) (lf 828750302701420570) (lf 7449731143) (lf 7449731143)) (lf 1720444884563640382) (lf 1117015861950873696))) (node (node (node (lf 1597603) (lf 1117024657037197356) (lf 1597603) (lf 1597603)) (node (lf 7449468967) (lf 6272640657369000624136) (lf 7449468967) (lf 7449468967)) (node (lf 122060489179290) (lf 891817192172601406) (lf 122060489179290) (lf 122060489179290)) (lf 3211591)) (node (node (lf 1695889) (lf 1144039658134208570) (lf 1695889) (lf 1695889)) (node (lf 175926223028256) (lf 675616916899020812) (lf 175926223028256) (lf 175926223028256)) (lf 131407143526567) (lf 3424633)) (node (node (lf 1269787) (lf 1026932872340865100) (lf 1269787) (lf 1269787)) (node (lf 57729796874249) (lf 7010456384819777716246) (lf 57729796874249) (lf 57729796874249)) (lf 132507124760752) (lf 109960223064128)) (node (node (lf 12013854883) (lf 9372063014101892137072) (lf 12013854883) (lf 12013854883)) (node (lf 62128917192777) (lf 792721502327144480) (lf 62128917192777) (lf 62128917192777)) (lf 3449251) (lf 1117024658312331376))) (node (node (node (lf 11074117765) (lf 1117002666804314166) (lf 11074117765) (lf 11074117765)) (node (lf 11216124835161333678096) (lf 792708308187611144) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 140202699612319) (lf 8191237178713918963774) (lf 140202699612319) (lf 140202699612319)) (lf 3424597)) (node (node (lf 2214731785) (lf 1080980466318344256) (lf 2214731785) (lf 2214731785)) (node (lf 55530505150531) (lf 8191075021639542636556) (lf 55530505150531) (lf 55530505150531)) (lf 66527500755017) (lf 3408255)) (node (node (lf 18143888187405) (lf 9371972926716181774420) (lf 18143888187405) (lf 18143888187405)) (node (lf 99740291233317385788735498) (lf 7010510428015306260502) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 1859763) (lf 1026930675263766600)) (node (node (lf 10846928735012479320070) (lf 5682227753418909384712) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 8265082710607389065360) (lf 891800694129475616) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 3260687) (lf 7114063900))) (node (node (node (lf 9740205138888510980100) (lf 1080989262411497526) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 12416491669) (lf 8191237149027105013768) (lf 12416491669) (lf 12416491669)) (node (lf 123709957996704) (lf 999906876395864132) (lf 123709957996704) (lf 123709957996704)) (lf 3490145)) (node (node (lf 1204243) (lf 8486421118188385828936) (lf 1204243) (lf 1204243)) (node (lf 125908377247941) (lf 8781505939988143390732) (lf 125908377247941) (lf 125908377247941)) (lf 62129856929871) (lf 9328607276)) (node (node (lf 10805829783) (lf 9150621008329054142554) (lf 10805829783) (lf 10805829783)) (node (lf 114912724082885) (lf 8191210135125922136086) (lf 114912724082885) (lf 114912724082885)) (lf 974903) (lf 1117009264881107028)) (node (node (lf 12416491657) (lf 5682272789415183171592) (lf 12416491657) (lf 12416491657)) (node (lf 1531287650685304852) (lf 7010555472807673069606) (lf 1531287650685304852) (lf 1531287650685304852)) (lf 3309863) (lf 1117018059967332380)))) (node (node (node (node (lf 1138821) (lf 1080980466318344236) (lf 1138821) (lf 1138821)) (node (lf 24741897609229) (lf 7453178234893030866952) (lf 24741897609229) (lf 24741897609229)) (node (lf 16644735176) (lf 7674701312056231444522) (lf 16644735176) (lf 16644735176)) (lf 3522875)) (node (node (lf 79174300680324) (lf 1117004865827602490) (lf 79174300680324) (lf 79174300680324)) (node (lf 69823350956087) (lf 7305577262904345001996) (lf 69823350956087) (lf 69823350956087)) (lf 125909249589412) (lf 3408241)) (node (node (lf 3691175955) (lf 1144024264971468872) (lf 3691175955) (lf 3691175955)) (node (lf 1035941177416278150) (lf 720657311219318804) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 1974385) (lf 139647305891894)) (node (node (lf 123156108132496) (lf 1080989262411546724) (lf 123156108132496) (lf 123156108132496)) (node (lf 14966989007) (lf 7674566195271317061658) (lf 14966989007) (lf 14966989007)) (lf 140204310388927) (lf 1117018060974129252))) (node (node (node (lf 1409359877) (lf 116553870164022) (lf 1409359877) (lf 1409359877)) (node (lf 12819243183) (lf 7305658325498614562824) (lf 12819243183) (lf 12819243183)) (node (lf 6510338139) (lf 104465953521726) (lf 6510338139) (lf 6510338139)) (lf 3162443)) (node (node (lf 1302663) (lf 1117024657037197370) (lf 1302663) (lf 1302663)) (node (lf 4765294659) (lf 828747003226963980) (lf 4765294659) (lf 4765294659)) (lf 131407143297191) (lf 3539321)) (node (node (lf 85232590831888008332066826) (lf 9150621000632472748108) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 14027399367) (lf 828750302432985110) (lf 14027399367) (lf 14027399367)) (lf 958515) (lf 123154362794048)) (node (node (lf 8338730055520019054755) (lf 765694407877148694) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 101553901350691461164236816) (lf 999900283084193824) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (lf 3383707) (lf 131948911886364))) (node (node (node (lf 1105927) (lf 1117004865827602486) (lf 1105927) (lf 1105927)) (node (lf 1466419) (lf 936849886690279432) (lf 1466419) (lf 1466419)) (node (lf 9371954918371161129118) (lf 8191246185913173721150) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3408215)) (node (node (lf 5436088337) (lf 1026943867054456896) (lf 5436088337) (lf 5436088337)) (node (lf 55531042086981) (lf 7010510422517748121612) (lf 55531042086981) (lf 55531042086981)) (lf 66528037642313) (lf 116557292929035)) (node (node (lf 1302559) (lf 1080980466318524500) (lf 1302559) (lf 1302559)) (node (lf 8043708269824413548682) (lf 7010528442413815775254) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 958565) (lf 1117002668079775816)) (node (node (lf 11745419427) (lf 7010393326728413020168) (lf 11745419427) (lf 11745419427)) (node (lf 8855446076609772716176) (lf 7010528450110397169700) (lf 8855446076609772716176) (lf 8855446076609772716176)) (lf 3195163) (lf 918844280247222300))) (node (node (node (lf 1138699) (lf 1144040757645852726) (lf 1138699) (lf 1138699)) (node (lf 30239992635415) (lf 8191246156226359771144) (lf 30239992635415) (lf 30239992635415)) (node (lf 7181492323) (lf 936857581124190278) (lf 7181492323) (lf 7181492323)) (lf 3424613)) (node (node (lf 10403094675) (lf 8855392028460266979400) (lf 10403094675) (lf 10403094675)) (node (lf 8412670172896167502018) (lf 7305586274501646270484) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 110620845065368920025317422) (lf 136348502523948)) (node (node (lf 12819095707) (lf 9372063002007264231514) (lf 12819095707) (lf 12819095707)) (node (lf 114362968260748) (lf 882787997316579350) (lf 114362968260748) (lf 114362968260748)) (lf 139654621749478) (lf 1026940571136852058)) (node (node (lf 96768164659336) (lf 6272568599774962565128) (lf 96768164659336) (lf 96768164659336)) (node (lf 14295916693) (lf 7231979452087373643814) (lf 14295916693) (lf 14295916693)) (lf 3309867) (lf 131948912394268)))) (node (node (node (node (lf 1204359) (lf 1026943867054456876) (lf 1204359) (lf 1204359)) (node (lf 3288719403) (lf 7305631303900850290696) (lf 3288719403) (lf 3288719403)) (node (lf 50033349713947) (lf 8781541985277836836906) (lf 50033349713947) (lf 50033349713947)) (lf 3408193)) (node (node (lf 253969) (lf 1117009263874179130) (lf 253969) (lf 253969)) (node (lf 96114251527134608588390430) (lf 666609717644263436) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (lf 61029942616135) (lf 3359091)) (node (node (lf 10134634630) (lf 8412670172889455689804) (lf 10134634630) (lf 10134634630)) (node (lf 57729259987013) (lf 855785094202769428) (lf 57729259987013) (lf 57729259987013)) (lf 62129454063665) (lf 109960491499578)) (node (node (lf 2617548835) (lf 9372026978707803340900) (lf 2617548835) (lf 2617548835)) (node (lf 16040714443) (lf 8191210137324945391642) (lf 16040714443) (lf 16040714443)) (lf 140204243140798) (lf 126453166194790))) (node (node (node (lf 2483134469) (lf 109955995140150) (lf 2483134469) (lf 2483134469)) (node (lf 16040452267) (lf 8781397851398063046664) (lf 16040452267) (lf 16040452267)) (node (lf 6510338079) (lf 936857586492899398) (lf 6510338079) (lf 6510338079)) (lf 3342667)) (node (node (lf 1695903) (lf 1026930672914726976) (lf 1695903) (lf 1695903)) (node (lf 14161584323) (lf 6051252709085342334988) (lf 14161584323) (lf 14161584323)) (lf 1071983720075411622) (lf 3391869)) (node (node (lf 86871821664394) (lf 9372062994310682837068) (lf 86871821664394) (lf 86871821664394)) (node (lf 114912455598217) (lf 8191075027137100775446) (lf 114912455598217) (lf 114912455598217)) (lf 811091) (lf 9060565056)) (node (node (lf 1351843) (lf 855777395541000234) (lf 1351843) (lf 1351843)) (node (lf 132505178579145) (lf 7674701306558673305632) (lf 132505178579145) (lf 132505178579145)) (lf 3293449) (lf 131948911968284))) (node (node (node (lf 581639) (lf 1117009263874179126) (lf 581639) (lf 581639)) (node (lf 1466515) (lf 7305766411889671651336) (lf 1466515) (lf 1466515)) (node (lf 53332689952801) (lf 999903577860980798) (lf 53332689952801) (lf 53332689952801)) (lf 3391835)) (node (node (lf 11879456909) (lf 125351439925312) (lf 11879456909) (lf 11879456909)) (node (lf 117111747289283) (lf 792710507210866700) (lf 117111747289283) (lf 117111747289283)) (lf 61030076604459) (lf 9060220956)) (node (node (lf 6375612447) (lf 9372026969911710318676) (lf 6375612447) (lf 6375612447)) (node (lf 981897982089117834) (lf 792716004769005590) (lf 981897982089117834) (lf 981897982089117834)) (lf 8121147495) (lf 1080976070084001868)) (node (node (lf 11879637157) (lf 5682263782215928414216) (lf 11879637157) (lf 11879637157)) (node (lf 745555) (lf 855785095276511268) (lf 745555) (lf 745555)) (lf 3440925) (lf 1117004865827602460))) (node (node (node (lf 614411) (lf 109955995140154) (lf 614411) (lf 614411)) (node (lf 11437512784544503578646) (lf 936823496263729160) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 15504007363) (lf 8781650089261079969866) (lf 15504007363) (lf 15504007363)) (lf 3457383)) (node (node (lf 12013723795) (lf 9150593976835685220424) (lf 12013723795) (lf 12013723795)) (node (lf 8412670172895966150788) (lf 6051225691885624573972) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 132507192058063) (lf 9060220982)) (node (node (lf 14966841503) (lf 1035951066711900256) (lf 14966841503) (lf 14966841503)) (node (lf 5436465227) (lf 8781541974282720559126) (lf 5436465227) (lf 5436465227)) (lf 206716307161204) (lf 1117012563684425818)) (node (node (lf 58827831877675) (lf 7231799291609604079624) (lf 58827831877675) (lf 58827831877675)) (node (lf 6376022087) (lf 7453376409769309945894) (lf 6376022087) (lf 6376022087)) (lf 3244337) (lf 1144050653250650140))))) (node (node (node (node (node (lf 548869) (lf 1026930672914726956) (lf 548869) (lf 548869)) (node (lf 90068884532267569981440010) (lf 675614717875765256) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1540295950055555094) (lf 999890383721447462) (lf 1540295950055555094) (lf 1540295950055555094)) (lf 3424567)) (node (node (lf 1155085) (lf 136347495432250) (lf 1155085) (lf 1155085)) (node (lf 1414164371814629418) (lf 6051198665889813790732) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 13134604255219359170628) (lf 3457387)) (node (node (lf 1220629) (lf 9371972920119112007752) (lf 1220629) (lf 1220629)) (node (lf 98531217785703672605851654) (lf 6125039689778361270292) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 140203773452463) (lf 123154362794038)) (node (node (lf 53330676293661) (lf 9150666047623862812768) (lf 53330676293661) (lf 53330676293661)) (node (lf 6375989323) (lf 6125039693076896153626) (lf 6375989323) (lf 6375989323)) (lf 2089087) (lf 123154362876000))) (node (node (node (lf 1597579) (lf 1117019159478976556) (lf 1597579) (lf 1597579)) (node (lf 4228243499) (lf 7305649318299359805448) (lf 4228243499) (lf 4228243499)) (node (lf 122610245001371) (lf 891809490222497840) (lf 122610245001371) (lf 122610245001371)) (lf 3178821)) (node (node (lf 1187975) (lf 1144037459110920250) (lf 1187975) (lf 1187975)) (node (lf 139650795946142) (lf 6272568601973985820684) (lf 139650795946142) (lf 139650795946142)) (lf 108203214782563847118798918) (lf 3252619)) (node (node (lf 2214764553) (lf 9150566957436944203852) (lf 2214764553) (lf 2214764553)) (node (lf 57729796874309) (lf 936830093333495828) (lf 57729796874309) (lf 57729796874309)) (lf 132507191877809) (lf 126453166161978)) (node (node (lf 11208532131) (lf 9372063008604333998182) (lf 11208532131) (lf 11208532131)) (node (lf 53331750395977) (lf 7010528447911373914144) (lf 53331750395977) (lf 53331750395977)) (lf 3252619) (lf 131950724382826))) (node (node (node (lf 11074084997) (lf 136347495432246) (lf 11074084997) (lf 11074084997)) (node (lf 62126769446957) (lf 8191120055436793167880) (lf 62126769446957) (lf 62126769446957)) (node (lf 140202833862875) (lf 130854232637544) (lf 140202833862875) (lf 140202833862875)) (lf 3342673)) (node (node (lf 2214731789) (lf 1117004865827602496) (lf 2214731789) (lf 2214731789)) (node (lf 15235375299) (lf 7231844329804901122060) (lf 15235375299) (lf 15235375299)) (lf 57731273498697) (lf 3539325)) (node (node (lf 18143888236565) (lf 1026937270387376212) (lf 18143888236565) (lf 18143888236565)) (node (lf 58829979623499) (lf 828752501456273430) (lf 58829979623499) (lf 58829979623499)) (lf 2023635) (lf 139647305891904)) (node (node (lf 1368103) (lf 999910175803162698) (lf 1368103) (lf 1368103)) (node (lf 132505178546321) (lf 882793494874718240) (lf 132505178546321) (lf 132505178546321)) (lf 3162383) (lf 136347495383068))) (node (node (node (lf 1122313) (lf 1144037459110920246) (lf 1122313) (lf 1122313)) (node (lf 12013838485) (lf 8781505937789120135176) (lf 12013838485) (lf 12013838485)) (node (lf 15101321377) (lf 891820485338775620) (lf 15101321377) (lf 15101321377)) (lf 3318163)) (node (node (lf 11879587985) (lf 136347495776320) (lf 11879587985) (lf 11879587985)) (node (lf 125908377215173) (lf 7231979437793722482700) (lf 125908377215173) (lf 125908377215173)) (lf 1957999) (lf 136348502523932)) (node (node (lf 6375596055) (lf 9150593986731289870426) (lf 6375596055) (lf 6375596055)) (node (lf 44535388872717) (lf 999900282413105174) (lf 44535388872717) (lf 44535388872717)) (lf 8523800631) (lf 1035944471588290644)) (node (node (lf 12416508041) (lf 7674512142180183867400) (lf 12416508041) (lf 12416508041)) (node (lf 14698569923) (lf 7305676356389798494246) (lf 14698569923) (lf 14698569923)) (lf 3162407) (lf 1080987063388209180)))) (node (node (node (node (lf 548899) (lf 1035940071326973996) (lf 548899) (lf 548899)) (node (lf 11476942986) (lf 7010456377123196321800) (lf 11476942986) (lf 11476942986)) (node (lf 16711950537) (lf 7231979454286396899370) (lf 16711950537) (lf 16711950537)) (lf 3440955)) (node (node (lf 80999653353768227677749252) (lf 1144024264971190330) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 35738356244535) (lf 828743704692031500) (lf 35738356244535) (lf 35738356244535)) (lf 13134604255219358924836) (lf 3285391)) (node (node (lf 14295408787) (lf 9371981927318366765128) (lf 14295408787) (lf 14295408787)) (node (lf 927851487757353094) (lf 7231844334202947633172) (lf 927851487757353094) (lf 927851487757353094)) (lf 1144046262788145326) (lf 136348502523958)) (node (node (lf 10805821584) (lf 8855473108646722584676) (lf 10805821584) (lf 10805821584)) (node (lf 7449862223) (lf 7010483408616565243930) (lf 7449862223) (lf 7449862223)) (lf 1720444884563509310) (lf 1117015862219309152))) (node (node (node (lf 7158066364012550996100) (lf 1144050653250650156) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 7449600047) (lf 6494001586253917896712) (lf 7449600047) (lf 7449600047)) (node (lf 120410617757850) (lf 909831590682116158) (lf 120410617757850) (lf 120410617757850)) (lf 3227975)) (node (node (lf 1302667) (lf 1117019159478976570) (lf 1302667) (lf 1302667)) (node (lf 1441187619047604256) (lf 6051225687487578062860) (lf 1441187619047604256) (lf 1441187619047604256)) (lf 127008828350631) (lf 3449251)) (node (node (lf 50031738724379) (lf 9150611993433217990732) (lf 50031738724379) (lf 50031738724379)) (node (lf 12101532526851584983048) (lf 8191048005539336503318) (lf 12101532526851584983048) (lf 12101532526851584983048)) (lf 132507124760752) (lf 112159246352448)) (node (node (lf 15235080355) (lf 675614718748180488) (lf 15235080355) (lf 15235080355)) (node (lf 101553310987325458780586000) (lf 8781442900588476366880) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 3482023) (lf 1144046256076603504))) (node (node (node (lf 13221601413) (lf 1144024264971190326) (lf 13221601413) (lf 13221601413)) (node (lf 16174686383) (lf 855785093397463048) (lf 16174686383) (lf 16174686383)) (node (lf 1144037465621479630) (lf 882809987549134910) (lf 1144037465621479630) (lf 1144037465621479630)) (lf 3473749)) (node (node (lf 3288473609) (lf 1117009263874179136) (lf 3288473609) (lf 3288473609)) (node (lf 46734412161093) (lf 720652913172807692) (lf 46734412161093) (lf 46734412161093)) (lf 66528037642341) (lf 3506559)) (node (node (lf 1279039888305635348) (lf 1035944469642133588) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 120410416455883) (lf 8191102048734865047574) (lf 120410416455883) (lf 120410416455883)) (lf 1728691) (lf 1035937874518523976)) (node (node (lf 10847144907794593103878) (lf 5903588682303826657288) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 8855378520966094717072) (lf 8781587015776552484896) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 3293455) (lf 131948912050204))) (node (node (node (lf 13490004101) (lf 1117018059967332406) (lf 13490004101) (lf 13490004101)) (node (lf 1351829) (lf 882780300735184904) (lf 1351829) (lf 1351829)) (node (lf 1859683) (lf 909835983359918150) (lf 1859683) (lf 1859683)) (lf 3514795)) (node (node (lf 1543675923) (lf 8855355999663247949896) (lf 1543675923) (lf 1543675923)) (node (lf 117111747289221) (lf 6124994653782087483412) (lf 117111747289221) (lf 117111747289221)) (lf 69826572574823) (lf 9328656428)) (node (node (lf 12819112095) (lf 9371981937213971415130) (lf 12819112095) (lf 12819112095)) (node (lf 114912724033677) (lf 7305793441184017317910) (lf 114912724033677) (lf 114912724033677)) (lf 17114800375) (lf 1117009265149542484)) (node (node (lf 12416589961) (lf 5903633718300100444168) (lf 12416589961) (lf 12416589961)) (node (lf 12544308434414017740820) (lf 855785095410728998) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 3326247) (lf 126450951569436)))) (node (node (node (node (lf 1204357) (lf 1117009263874179116) (lf 1204357) (lf 1204357)) (node (lf 26941055082509) (lf 8191047997842755108872) (lf 26941055082509) (lf 26941055082509)) (node (lf 16644833480) (lf 8191210146121038413866) (lf 16644833480) (lf 16644833480)) (lf 3309887)) (node (node (lf 918813498284261508) (lf 1144026463994478650) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 69823350956063) (lf 7453151215494289850380) (lf 69823350956063) (lf 69823350956063)) (lf 125909249589412) (lf 3457393)) (node (node (lf 450583) (lf 9150666034429723279432) (lf 450583) (lf 450583)) (node (lf 1035941177349128326) (lf 7010528441314304147476) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 62129856913489) (lf 9060220986)) (node (node (lf 123156108132496) (lf 1117018059967381604) (lf 123156108132496) (lf 123156108132496)) (node (lf 16040730831) (lf 7010510430214329516058) (lf 16040730831) (lf 16040730831)) (lf 140203773386943) (lf 1117018061242564708))) (node (node (node (lf 2483101701) (lf 125351036928054) (lf 2483101701) (lf 2483101701)) (node (lf 16040468655) (lf 7453232278088559411208) (lf 16040468655) (lf 16040468655)) (node (lf 69825498701915) (lf 1071961177267748926) (lf 69825498701915) (lf 69825498701915)) (lf 3195211)) (node (node (lf 1433735) (lf 1144050653250650170) (lf 1433735) (lf 1433735)) (node (lf 5033746499) (lf 7010456379322219577356) (lf 5033746499) (lf 5033746499)) (lf 135805189808295) (lf 3187075)) (node (node (lf 85232590957989897477251082) (lf 9371981929517390020684) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 114912455614601) (lf 7010483406417541988374) (lf 114912455614601) (lf 114912455614601)) (lf 974947) (lf 125353386082368)) (node (node (lf 1351717) (lf 909809595953266710) (lf 1351717) (lf 1351717)) (node (lf 123709085573321) (lf 101165808025632) (lf 123709085573321) (lf 123709085573321)) (lf 3178761) (lf 136347495268380))) (node (node (node (lf 73735) (lf 1144026463994478646) (lf 73735) (lf 73735)) (node (lf 3959873587) (lf 999900281473581064) (lf 3959873587) (lf 3959873587)) (node (lf 1144037465621381278) (lf 891817186803892286) (lf 1144037465621381278) (lf 1144037465621381278)) (lf 3424599)) (node (node (lf 5436219409) (lf 123152416636992) (lf 5436219409) (lf 5436219409)) (node (lf 97926681079912863791333380) (lf 7010528436916257636364) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 13282196226605860044900) (lf 123154362793995)) (node (node (lf 2214846491) (lf 1117009263874359380) (lf 2214846491) (lf 2214846491)) (node (lf 927853687049044106) (lf 7453250300183650320406) (lf 927853687049044106) (lf 927853687049044106)) (lf 958549) (lf 1144024265575612488)) (node (node (lf 15503515811) (lf 7305541231908302716936) (lf 15503515811) (lf 15503515811)) (node (lf 1728595) (lf 765702103586127908) (lf 1728595) (lf 1728595)) (lf 3244315) (lf 954873077803057180))) (node (node (node (lf 106507) (lf 136347495776310) (lf 106507) (lf 106507)) (node (lf 34638307581975) (lf 891787499989942280) (lf 34638307581975) (lf 34638307581975)) (node (lf 15504023779) (lf 999907975907491910) (lf 15504023779) (lf 15504023779)) (lf 3457381)) (node (node (lf 12013707411) (lf 9150539933640156676168) (lf 12013707411) (lf 12013707411)) (node (lf 7822338331541218279556) (lf 7674521155976508391444) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 110621361578709332567638062) (lf 136348770959404)) (node (node (lf 14966579355) (lf 1026943867457142880) (lf 14966579355) (lf 14966579355)) (node (lf 112713499443340) (lf 7674737329858134196246) (lf 112713499443340) (lf 112713499443340)) (lf 2039929) (lf 1035947770391609434)) (node (node (lf 101166211170440) (lf 6493929528659879837704) (lf 101166211170440) (lf 101166211170440)) (node (lf 117112149942421) (lf 7305766428382346068006) (lf 117112149942421) (lf 117112149942421)) (lf 3457325) (lf 136347495776284)))) (node (node (node (node (lf 1335431) (lf 1080987063388209196) (lf 1335431) (lf 1335431)) (node (lf 3288719399) (lf 7674566185375712411656) (lf 3288719399) (lf 3288719399)) (node (lf 1558297154224275530) (lf 855785096081817648) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3440961)) (node (node (lf 647185) (lf 1144030862041055290) (lf 647185) (lf 647185)) (node (lf 12819218590) (lf 8781316788803793485836) (lf 12819218590) (lf 12819218590)) (lf 61029942616103) (lf 3391859)) (node (node (lf 10604437638) (lf 8486457149184428113996) (lf 10604437638) (lf 10604437638)) (node (lf 40136939708425) (lf 8191210134026410508308) (lf 40136939708425) (lf 40136939708425)) (lf 1657386792662138960) (lf 119856096297018)) (node (node (lf 2885984291) (lf 9372063007504822370404) (lf 2885984291) (lf 2885984291)) (node (lf 14966972615) (lf 6272640670563140157472) (lf 14966972615) (lf 14966972615)) (lf 140203706269886) (lf 1080990363735162982))) (node (node (node (lf 4630618117) (lf 112155286831158) (lf 4630618117) (lf 4630618117)) (node (lf 12819226791) (lf 7010528434717234380808) (lf 12819226791) (lf 12819226791)) (node (lf 69825498701855) (lf 108864000032838) (lf 69825498701855) (lf 69825498701855)) (lf 3457357)) (node (node (lf 1695919) (lf 109958276907072) (lf 1695919) (lf 1695919)) (node (lf 15235326147) (lf 6125039685380314759180) (lf 15235326147) (lf 15235326147)) (lf 1108012517094375590) (lf 3416479)) (node (node (lf 981871590588432522) (lf 9150566961834990714964) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 13490495625) (lf 720658410730946582) (lf 13490495625) (lf 13490495625)) (lf 811059) (lf 131950455947328)) (node (node (lf 15369281699) (lf 855780694075883568) (lf 15369281699) (lf 15369281699)) (node (lf 132506252353741) (lf 855771897110446112) (lf 132506252353741) (lf 132506252353741)) (lf 3326217) (lf 136347495350300))) (node (node (node (lf 1122439) (lf 1144030862041055286) (lf 1122439) (lf 1122439)) (node (lf 1515699) (lf 7453340364479616499720) (lf 1515699) (lf 1515699)) (node (lf 193520556818512) (lf 8781650082664010203198) (lf 193520556818512) (lf 193520556818512)) (lf 3440987)) (node (node (lf 14026940557) (lf 1117018059967332416) (lf 14026940557) (lf 14026940557)) (node (lf 125907840311491) (lf 855785093665898508) (lf 125907840311491) (lf 125907840311491)) (lf 58830516477995) (lf 109960223064092)) (node (node (lf 2080595991) (lf 9372062998708729348180) (lf 2080595991) (lf 2080595991)) (node (lf 1679437) (lf 855785094336987158) (lf 1679437) (lf 1679437)) (lf 991351) (lf 1117004867103031372)) (node (node (lf 12416508069) (lf 5903624711100845686792) (lf 12416508069) (lf 12416508069)) (node (lf 679955) (lf 7231979450987862016036) (lf 679955) (lf 679955)) (lf 3490077) (lf 1117009263874179100))) (node (node (node (lf 1155211) (lf 112155286831162) (lf 1155211) (lf 1155211)) (node (lf 11437512784544503480342) (lf 999873891047030792) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 15504007331) (lf 1071967769371410506) (lf 15504007331) (lf 15504007331)) (lf 3309929)) (node (node (lf 14161207443) (lf 8486529204579442917448) (lf 14161207443) (lf 14161207443)) (node (lf 8412670172896167501956) (lf 6125012668180596998164) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 132507192058031) (lf 9328656438)) (node (node (lf 1318945) (lf 9371981940512506298464) (lf 1318945) (lf 1318945)) (node (lf 5436465223) (lf 936831192845123606) (lf 5436465223) (lf 5436465223)) (lf 206716307144808) (lf 1026943869403299936)) (node (node (lf 58827831894059) (lf 7305586267904576503816) (lf 58827831894059) (lf 58827831894059)) (node (lf 7986733127) (lf 8191246172719034187814) (lf 7986733127) (lf 7986733127)) (lf 3309873) (lf 136347495350316))))) (node (node (node (node (node (lf 286731) (lf 1080973869248479276) (lf 286731) (lf 286731)) (node (lf 95668988559498) (lf 8781325793804024987656) (lf 95668988559498) (lf 95668988559498)) (node (lf 15101239497) (lf 8781650069469870669862) (lf 15101239497) (lf 15101239497)) (lf 3522871)) (node (node (lf 24740957921293) (lf 1026930672914726970) (lf 24740957921293) (lf 24740957921293)) (node (lf 1414164371814629402) (lf 6124985642184786214924) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 13134604255219359170596) (lf 3539307)) (node (node (lf 5704425491) (lf 1035937872572366920) (lf 5704425491) (lf 5704425491)) (node (lf 127007083520195) (lf 6493974571253223391252) (lf 127007083520195) (lf 127007083520195)) (lf 1144046262788341966) (lf 126452897726518)) (node (node (lf 4362346513) (lf 9372026976508780085344) (lf 4362346513) (lf 4362346513)) (node (lf 7449731147) (lf 6272613645666841002010) (lf 7449731147) (lf 7449731147)) (lf 69826438225983) (lf 1080987064931844192))) (node (node (node (lf 1335443) (lf 1144040757645852716) (lf 1335443) (lf 1335443)) (node (lf 7449468971) (lf 8191093033839028895752) (lf 7449468971) (lf 7449468971)) (node (lf 122060489244874) (lf 936845486496284720) (lf 122060489244874) (lf 122060489244874)) (lf 3195205)) (node (node (lf 1302673) (lf 1080989262411497530) (lf 1302673) (lf 1302673)) (node (lf 35738356162593) (lf 6493929530858903093260) (lf 35738356162593) (lf 35738356162593)) (lf 108203214755541699262988326) (lf 3375481)) (node (node (lf 153933775552532) (lf 9150593979034708475980) (lf 153933775552532) (lf 153933775552532)) (node (lf 44535120437257) (lf 999880488116797460) (lf 44535120437257) (lf 44535120437257)) (lf 16175186128) (lf 136348770959418)) (node (node (lf 11476967587) (lf 1117024657037197418) (lf 11476967587) (lf 11476967587)) (node (lf 62127843418185) (lf 7010555469509138186272) (lf 62127843418185) (lf 62127843418185)) (lf 3318163) (lf 136348770959466))) (node (node (node (lf 13221568645) (lf 1026930672914726966) (lf 13221568645) (lf 13221568645)) (node (lf 11215908654132681342992) (lf 765686710423339016) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 140202833862863) (lf 7305793463174249873470) (lf 140202833862863) (lf 140202833862863)) (lf 3375445)) (node (node (lf 3288473613) (lf 1144026463994478656) (lf 3288473613) (lf 3288473613)) (node (lf 8338874188302428700867) (lf 7305631306099873546252) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 66528037642343) (lf 3359103)) (node (node (lf 18143888236557) (lf 8855464092651374805076) (lf 18143888236557) (lf 18143888236557)) (node (lf 99739700883462732043010058) (lf 738672809240461334) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 2023603) (lf 918844284475113544)) (node (node (lf 56628540137507) (lf 5460866824533992112136) (lf 56628540137507) (lf 56628540137507)) (node (lf 132506252353681) (lf 7674737335355692335136) (lf 132506252353681) (lf 132506252353681)) (lf 3211535) (lf 139646432919580))) (node (node (node (lf 4899020805) (lf 1035953265466703926) (lf 4899020805) (lf 4899020805)) (node (lf 1515685) (lf 7305793433487435923464) (lf 1515685) (lf 1515685)) (node (lf 123710025113761) (lf 8191291225207982391364) (lf 123710025113761) (lf 123710025113761)) (lf 3375457)) (node (node (lf 14027071633) (lf 1117024657037197376) (lf 14027071633) (lf 14027071633)) (node (lf 117111478853765) (lf 8191210129628363997196) (lf 117111478853765) (lf 117111478853765)) (lf 62129856929895) (lf 136348770959388)) (node (node (lf 6375858207) (lf 9150612001129799385178) (lf 6375858207) (lf 6375858207)) (node (lf 1495239061920104516) (lf 101165136936982) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 974951) (lf 116557293109332)) (node (node (lf 12416589989) (lf 8191020976244990836744) (lf 12416589989) (lf 12416589989)) (node (lf 14698569875) (lf 7453250308979743342630) (lf 14698569875) (lf 14698569875)) (lf 3211559) (lf 1117015860944044060)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1117004865827602476) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 26941055131685) (lf 7231817306008113594376) (lf 26941055131685) (lf 26941055131685)) (node (lf 15034122440) (lf 7305766430581369323562) (lf 15034122440) (lf 15034122440)) (lf 3473723)) (node (node (lf 81000833945388945089052676) (lf 1026932871938015290) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 35738356244511) (lf 7010429357724455305228) (lf 35738356244511) (lf 35738356244511)) (lf 15369781444) (lf 3309935)) (node (node (lf 14295408773) (lf 1080973869248757832) (lf 14295408773) (lf 14295408773)) (node (lf 8486430125394151096454) (lf 7305631310497920057364) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 9372026984762097385646) (lf 136348770959414)) (node (node (lf 123156108132496) (lf 9150621013826612281444) (lf 123156108132496) (lf 123156108132496)) (node (lf 14027448523) (lf 7231844337501482516506) (lf 14027448523) (lf 14027448523)) (lf 1720444884026638398) (lf 1144037459715145824))) (node (node (node (lf 1089541) (lf 109955995090998) (lf 1089541) (lf 1089541)) (node (lf 11879702699) (lf 828753600028393480) (lf 11879702699) (lf 11879702699)) (node (lf 999919527894007962) (lf 936853188446388286) (lf 999919527894007962) (lf 999919527894007962)) (lf 3293511)) (node (node (lf 1433739) (lf 1144040757645852730) (lf 1433739) (lf 1433739)) (node (lf 175926222913568) (lf 6125012663782550487052) (lf 175926222913568) (lf 175926222913568)) (lf 135805726941383) (lf 3473785)) (node (node (lf 50031738740763) (lf 9371972922318135263308) (lf 50031738740763) (lf 50031738740763)) (node (lf 114912455614661) (lf 693636812966674454) (lf 114912455614661) (lf 114912455614661)) (lf 16174940336) (lf 116557292929088)) (node (node (lf 12013887651) (lf 666609718516678668) (lf 12013887651) (lf 12013887651)) (node (lf 101553901283135817486237712) (lf 855785095008075808) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 3514795) (lf 1144050653854679160))) (node (node (node (lf 13221666949) (lf 1026932871938015286) (lf 13221666949) (lf 13221666949)) (node (lf 16174686353) (lf 882806691161735176) (lf 16174686353) (lf 16174686353)) (node (lf 1008928926708908190) (lf 8781532989073698357310) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3490133)) (node (node (lf 5435957257) (lf 1144030862041055296) (lf 5435957257) (lf 5435957257)) (node (lf 55530505183301) (lf 7010501415318493364236) (lf 55530505183301) (lf 55530505183301)) (lf 62129454227529) (lf 3539327)) (node (node (lf 1279039888305635340) (lf 9150621005030519259220) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 120410282221763) (lf 6494019608349008805910) (lf 120410282221763) (lf 120410282221763)) (lf 135255098540210) (lf 1080973870792310856)) (node (node (lf 10847144912193109417990) (lf 6124949611188743929864) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 8855446076609906966672) (lf 999887085186564128) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 3326223) (lf 136347495432220))) (node (node (node (lf 13490069641) (lf 1144039658134208566) (lf 13490069641) (lf 13490069641)) (node (lf 101167016476820) (lf 7453376393276635529224) (lf 101167016476820) (lf 101167016476820)) (node (lf 6913040483) (lf 8781560015069509140550) (lf 6913040483) (lf 6913040483)) (lf 3375461)) (node (node (lf 1812127763) (lf 9150503904843137646664) (lf 1812127763) (lf 1812127763)) (node (lf 125907840311429) (lf 6493929535256949604372) (lf 125907840311429) (lf 125907840311429)) (lf 69826438324327) (lf 119856096297004)) (node (node (lf 14966595743) (lf 9150666044325327929434) (lf 14966595743) (lf 14966595743)) (node (lf 114362968260804) (lf 7674728322658879438870) (lf 114362968260804) (lf 114362968260804)) (lf 16712130791) (lf 1144030862645379156)) (node (node (lf 828759099600830600) (lf 6051207670890045292552) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 1531287650685190164) (lf 909828290939273254) (lf 1531287650685190164) (lf 1531287650685190164)) (lf 3162411) (lf 1117019159478976540)))) (node (node (node (node (lf 1335429) (lf 1144030862041055276) (lf 1335429) (lf 1335429)) (node (lf 1351104630041640972) (lf 6125039683181291503624) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 1794139) (lf 855777394668585002) (lf 1794139) (lf 1794139)) (lf 3350935)) (node (node (lf 112159850864778) (lf 1026937269984591930) (lf 112159850864778) (lf 112159850864778)) (node (lf 69823216705591) (lf 7674512144379207122956) (lf 69823216705591) (lf 69823216705591)) (lf 15369535652) (lf 3482023)) (node (node (lf 86871553228934) (lf 9372026963314640552008) (lf 86871553228934) (lf 86871553228934)) (node (lf 1646665) (lf 828759098391920660) (lf 1646665) (lf 1646665)) (lf 62129856913457) (lf 9328656442)) (node (node (lf 15033704592) (lf 1144039658134257764) (lf 15033704592) (lf 15033704592)) (node (lf 13893198023) (lf 7010555466210603302938) (lf 13893198023) (lf 13893198023)) (lf 140204243271902) (lf 1144039659006836836))) (node (node (node (lf 4630585349) (lf 126450682773558) (lf 4630585349) (lf 4630585349)) (node (lf 11745452199) (lf 7674593206973476683784) (lf 11745452199) (lf 11745452199)) (node (lf 6510338127) (lf 909834889216999492) (lf 6510338127) (lf 6510338127)) (lf 3260747)) (node (node (lf 1695879) (lf 981894675969933376) (lf 1695879) (lf 1695879)) (node (lf 13356277955) (lf 7231817308207136849932) (lf 13356277955) (lf 13356277955)) (lf 1108016365720846534) (lf 3219847)) (node (node (lf 85232590957989897410068490) (lf 1117004865827848268) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 13490512009) (lf 7231844335302459260950) (lf 13490512009) (lf 13490512009)) (lf 974931) (lf 126452897726528)) (node (node (lf 55528357404677) (lf 855771897982861344) (lf 55528357404677) (lf 55528357404677)) (node (lf 132505178595529) (lf 7231979448788838760480) (lf 132505178595529) (lf 132505178595529)) (lf 3211529) (lf 3892756508))) (node (node (node (lf 188423) (lf 1035944469373550646) (lf 188423) (lf 188423)) (node (lf 3691405347) (lf 101164197412872) (lf 3691405347) (lf 3691405347)) (node (lf 1144036915530023070) (lf 909831585313407038) (lf 1144036915530023070) (lf 1144036915530023070)) (lf 3490135)) (node (node (lf 9731940489) (lf 1117015860944044096) (lf 9731940489) (lf 9731940489)) (node (lf 117111478853827) (lf 765688909446594572) (lf 117111478853827) (lf 117111478853827)) (lf 13282160193960349040712) (lf 136348770959367)) (node (node (lf 2214846487) (lf 1144030862041235540) (lf 2214846487) (lf 2214846487)) (node (lf 981897982156300426) (lf 765694407004733462) (lf 981897982156300426) (lf 981897982156300426)) (lf 2023543) (lf 1026932874555457612)) (node (node (lf 15503581351) (lf 8190984947447971807240) (lf 15503581351) (lf 15503581351)) (node (lf 696403) (lf 7010555471708161441828) (lf 696403) (lf 696403)) (lf 3277083) (lf 1026930672914726940))) (node (node (node (lf 221195) (lf 1117024657037197366) (lf 221195) (lf 221195)) (node (lf 11437260579116744491030) (lf 8781541966586139164680) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 15369789635) (lf 8781650087062056714310) (lf 15369789635) (lf 15369789635)) (lf 3506533)) (node (node (lf 14161191059) (lf 9150566955237920948296) (lf 14161191059) (lf 14161191059)) (node (lf 8412634141899923931268) (lf 8191029990041315360788) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 110621361578709332299202606) (lf 9060171830)) (node (node (lf 12819095703) (lf 9150612004428334268512) (lf 12819095703) (lf 12819095703)) (node (lf 114362968211596) (lf 8191246163922941165590) (lf 114362968211596) (lf 114362968211596)) (lf 1693419988264583272) (lf 119856096428122)) (node (node (lf 101166882275464) (lf 828744803935240200) (lf 101166882275464) (lf 101166882275464)) (node (lf 14295802005) (lf 7453340380972290916390) (lf 14295802005) (lf 14295802005)) (lf 3178801) (lf 1117024657037197340)))) (node (node (node (node (lf 1597575) (lf 1117015860944044076) (lf 1597575) (lf 1597575)) (node (lf 4228259887) (lf 8191075019440519381000) (lf 4228259887) (lf 4228259887)) (node (lf 1558297154224275482) (lf 7453340386469849055280) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3473729)) (node (node (lf 647199) (lf 1026943867054456890) (lf 647199) (lf 647199)) (node (lf 17047216302) (lf 5682272791614206427148) (lf 17047216302) (lf 17047216302)) (lf 57731273252903) (lf 3424627)) (node (node (lf 2214780949) (lf 954875278302806092) (lf 2214780949) (lf 2214780949)) (node (lf 57729796874311) (lf 7674737328758622568468) (lf 57729796874311) (lf 57729796874311)) (lf 1657386792662138928) (lf 123154362794042)) (node (node (lf 2886000675) (lf 1080990361923174502) (lf 2886000675) (lf 2886000675)) (node (lf 16040714439) (lf 828753601639006240) (lf 16040714439) (lf 16040714439)) (lf 3162371) (lf 1117019160485757030))) (node (node (node (lf 4630814725) (lf 116553870213174) (lf 4630814725) (lf 4630814725)) (node (lf 16040452263) (lf 7231889363602151653384) (lf 16040452263) (lf 16040452263)) (node (lf 8523604059) (lf 936859785516154954) (lf 8523604059) (lf 8523604059)) (lf 3490125)) (node (node (lf 7600842271574581133446) (lf 1080973869248479296) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 13624729795) (lf 6493974566855176880140) (lf 13624729795) (lf 13624729795)) (lf 1108016365720617126) (lf 3441021)) (node (node (lf 119857371897994) (lf 8412724220483030745172) (lf 119857371897994) (lf 119857371897994)) (node (lf 14027399305) (lf 8781370837496880168982) (lf 14027399305) (lf 14027399305)) (lf 679987) (lf 136348502523968)) (node (node (lf 1351813) (lf 936853183950094398) (lf 1351813) (lf 1351813)) (node (lf 123709085556881) (lf 7305793446681575456800) (lf 123709085556881) (lf 123709085556881)) (lf 3178765) (lf 139646432886812))) (node (node (node (lf 1237127) (lf 1026943867054456886) (lf 1237127) (lf 1237127)) (node (lf 12416606373) (lf 7674701293364533772296) (lf 12416606373) (lf 12416606373)) (node (lf 193520556818464) (lf 1071961172301643838) (lf 193520556818464) (lf 193520556818464)) (lf 3473755)) (node (node (lf 10805715081) (lf 1144039658134208576) (lf 10805715081) (lf 10805715081)) (node (lf 125908377182403) (lf 882806691430170636) (lf 125908377182403) (lf 125908377182403)) (lf 1630363545429098570) (lf 116557292929052)) (node (node (lf 4228112411) (lf 8412724223781565628506) (lf 4228112411) (lf 4228112411)) (node (lf 44535388921925) (lf 891813891356016662) (lf 44535388921925) (lf 44535388921925)) (lf 8121147447) (lf 981901276059746388)) (node (node (lf 11208532105) (lf 6493920521460625080328) (lf 11208532105) (lf 11208532105)) (node (lf 14698586323) (lf 7305766427282834440228) (lf 14698586323) (lf 14698586323)) (lf 3522845) (lf 1117012562409111580))) (node (node (node (lf 1269899) (lf 116553870213178) (lf 1269899) (lf 1269899)) (node (lf 2039993) (lf 5534689831825006821388) (lf 2039993) (lf 2039993)) (node (lf 1035953273856082082) (lf 999913473465630800) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3342697)) (node (node (lf 12013756563) (lf 1026930673317609544) (lf 12013756563) (lf 12013756563)) (node (lf 6912811079) (lf 7010456383720266088468) (lf 6912811079) (lf 6912811079)) (lf 140203907735759) (lf 109960223064118)) (node (node (lf 4362346527) (lf 1080987063388291168) (lf 4362346527) (lf 4362346527)) (node (lf 6376005711) (lf 999881587628425238) (lf 6376005711) (lf 6376005711)) (lf 16712130745) (lf 1026943869671735392)) (node (node (lf 58827831861283) (lf 7453160220494521352200) (lf 58827831861283) (lf 58827831861283)) (node (lf 6375923735) (lf 909818391173873702) (lf 6375923735) (lf 6375923735)) (lf 3326257) (lf 136347495383084))))))
set_option maxRecDepth 524288 in
private def p20282 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1a5c33a45a38d92168a340c6c90d01185e30b86908cff185c33f46458c2e1912332c6650d1d19f6332867c8cc71a3433145e18d1a1782007c6b7001d189e35b86268bc71adc2f145838d8a160a351c6c30b051a8636085828a831a8c2a0469b8d4215022d1c69b0a81003e2d1800e8b3f167c0074d4d80b235321e9c08107a5081e0408206998f02046634ca981ce32a21a9c08306a5026603e8098878701841e1435581060d521acc08306b1076603081d884130204104420b8102082a106c08104190c3e031830e80e30174038409580fa0252049c07d0125025e03e80968233017c08c413d80fe04f209dc07f0275050603f81408623018c188431380c60c4a65ac2bf1969065e0238196990f018464345ef8bde080a078c0f10237017c08d45f9843e034415382468be317e42f84cad88ce32b26b1c46907a135860b78465031d357e2328190862b018c18a4d5d86660f425f7c46502de115230ac6650c292d865f7827516c118ee30b863a99df0eec1b74cc199de07ec6604d5b80520bea6acc16b017d343e18f8d0e9933020464c433b808e0cea34ac5630c0d028605085190d29106e20d8c9a839b01640e645cb8b9602826abc0e9072202fa6aac0e90f830e4c05f47b78f6e0a4c3e04d53849a02fa6a8c519075d353e31485b48d331a643118621055d0d2e15a834a8c5b18b40504d4d844633ba31ac6b70c69352e040822f017d0d5e04183568b8b015405085c50d6a16d403580030d790d6e041835a9a93018411880be9a8f03341c18d389a870dec02a82b51a85351602a8d4386420c126a0c0cd0712127c69c4d3f8c820eba2e7c5cf014134f605085c50d6a16d4035434b89b60d2a69dc45b194934e619185a580aa1692679c5c501411a5634a824a8d7b33cc0e6469d8d7a1a742a04d378b7217ea69ac2a7049534ce22d83b08c5b18b40e74cfd801e028467e85a28be719942f94d31846a1432697c2350a21171e2e380a099ff0a040508cff0261329605083b1194a1712696c2350a4d34ae30e82ae84030a04100441f87b610cc20f4d0580f2080265fc551197d3386365860b8d7a182a2e1c5f30cca170a355c07d01b6341230ec6ab0c3915e62bc86bb8b061aa435e86ba8b5f16bc3274cbf8ab215e232dc6bd0cb5182667086088d571ab435545cd8b9a0282324c6bd0c9117be2f78cbf048d34a615486198c321822693c56308721632692c255052e0a1a691c43f103134861ca80be8b4f035c2d3411780be05dc08b4d1f81be063268ec6b50bdd1a960cf84a303a117a635285e88b731a942dc4d1b8d92182268cc0e708d2065268bc5f10bf2092268ac0431979170635b85c099db33b41244c9b8a82160c64d869a9a271b1c2c64d11991a19ba67cc54119f219ba685ccb7090d341602580929a071adc2f8462d9a0a17a22f5c0591a1517960aa81470142023c2e286b50b7d169e03e8041012516862f285eb0b42169c2da862f1a0517262e480a08b4b02842e285c90b4216942da862d1a07340c0354d0f81420c142e48d0d8d4a18b2685c19f039934260bb811d80be04722fcc6b70bf1341e041838f017d341635285c88bfb169c2fe4d03800a0c122ebc68d0bad3306660824699f733ec2f24d018d6a17922e9c6b70ba518a635a862899ff174c67ec6b70b8d04fe03f813e99f71ad42da4cf98d921a6a678c08119e132ce0418cb299ef169c2f545b388e2137c2d9868099eb1b2c341c6bd0d0533ce2f580a10b4e1732678c239041533be0cf81ca99db028434ac5f70d6a17122d6c5ad0d29324e2b086078d8e162a0a1c07f02850a862ac8c92853f0a8405c829e8b6313e42cc41ad8b62181a0d5c1ab035a153a2d7c5af0d6133ae0c1845e99d31b1c64f414d825a053264fc5590b1916a62d486bb193d339e2aa83d707d51b1e36385b38b661ae635c858299cb33643344cdf99be117a30cc5b30c31338e2b2858c99c316cc30c82aa8c971864300c6c90c0116ae32585ab0d7f1afc2c14cdf8c921af43344cdd830a336e155861b19b316a435d85828af715442bd4cd7822a09ea34fc69f0a81176e2ed8cd58d5a192a32cc6590d9217622e8c5af0ba11846330866d0c21334e32386c90cb1334632386518d921942667c027005211fa666c56b022a1002103c239040d0f4e11b820887930f2405583d2999715541eb83e89993005401482f4998f069c1034cc581060e5c15f835a99870924660c5e5197f1ad42fb430d80c60c3265ec05d01be01c265dc0b1016e00b265cc553091a32de2c186730d5a1afa65ac063072e0c32659c39906b532c602e80e7067e01c2657c3a1017d32b61c98cab82de113a0cbc0df00ba0cf40384191832e029c0c84ca988ce0e4c1e84ca781ca0942652c6b50c81328e0e0849688a30e44031832f056e0c3a226c4510176113219ac05d07220cd4187433b80ba038c19d80709943160c15486bb0d7a186a64fc5510b0532761a2841d0b06196464dc6c90d71326611d820a992f15442bc8487192b1aa4338c6bd0ce117d62c185f50d2e1b021e1c4b3190d0ed61da83c3017d324e2bc8c918b16323e3538c8d8d921b1a645c5510aba15ea09ec101027932262a8855f0af531761f083e30059314e12a828d05092fe662e8c5309462fe2643c1a9046e0762642c43307b610722bbc5510aed320e1d383ab124d) (ReplayFast.packedGroup 6 0x6ca711c19b1c4308ac0e64e1f875a351e6a386429c3b0e7c1874e1b817602ac0ca435385720d4a70cc419026d385e02b81650b99074611181d09c2b03f408c4e1387360b141aa4b2d965a0dca32cc6a90ce212120a7c659029d383e0458e0e9c2313e467ac5710b2d18fe2ad85768c7b11c4242453582da36ea174c43505d214ec29b84df19ea1622174c4350a6a0ba220ec475091d0d9e262846f090a0d9c31f867686d31a8431e836885d310d420e42d985b20ba40164e0f82a2176c1f64d5b802a356a706c2930555382e0268098985b30b40354e098c8e19442004b2983f604545944e078212339a2d8c5710b6138162aa8255052e06c2701c56d0b0138062b785809bff04545b2445f99ca117a2d5c5ab19cd2e3608a8b8c9bfb0a5c60c4dfb8d36193c1f44df989ca162a6fbc5511beb33643548c8a9be707042484d978aa2365a6f8c51f09ca16625ebcb03028e2a12150c551052e0a8256cc213041e2b62567cacf04222f5a6f7c08300fa0ef41b94ded88e2121a6f5c08300fe11142154cd7810601fc6f54be78ad6335a5aac1fb068a30445aa827517cd37ae1ef842c9bd31a842d6851c8e8b07ec14484e10c1f1a1430747138d4219d424246fd8e8a1c4c14886fc8e8b0a3414b87449b170e0c6c54ddf80fa01fc55acb0b15692e362af8de89617377c58581491585182e3058602956b2ad45c64de79bce09ea6f4c27b0af6379e0d686b29bcb0f441b94de3804202b408c45af8b5e0faa6f0c5ab07d12bfe2a88578956b2bfc0a58ab49bbf05140a38a8e9bbb10d438e4c8589de324a0d8c1fb0d72346c14241af835e06c42a7465b990a10cc32d866908bd376e03c821b0b990f3e07483ce8b3f01640cd859e9bb301ec1c2866c9baf08a40b385c89bab031c06889cc9ba715842c54dd181ca05b405f4dcf81ca05bc05f4dcd873e0c4a6e5c22f198d372602280709b8f134426689089b8b131c26584c31201325664a85769b8711c42454dc186c20d7c5484ca18aa21aec644453d848a328229cc51f0b5a1aba13ec53d1911036607380d9152d09de13b853904f936fe26d8cc08263057407781309b7b136c27a4dbb810208e405f40ed81da03bc5404db9801e16da6dbca0709b627fa6dac051005936ce0ce82131a0917c610d82470be23412101c21b033a083c1014db18716126c1824daf8a32092a6d2c1710cc303e408c465f872e369229ac6610d9a197c34284e909be14d42c44c1983f613a460c4dad991a16226d5c46f090d36a6079813a9b4f13a42c54da5857e0c3a1f7c5ab07d50bf62d583ee85e70bcc00c82fc9b47037404a4da18b521aa43434d9f8a760fa26cec3d70c920fa26cdc3df07f11e6617584948e47335430646878ab215ea30ec47908ee00b22ecc3df084d14f630e82aa8a6703940c645319a361762271c79900ee01ec03c853d0a6214cc27186870c261c8a29ec79900ee01ec03c85830d72184c34084e30a7a1c8e14487228bbf177c2c14d9980f601e46ca4d978d7615ea6cac47109c5364e1ec84209b2301643178d0d19ee172400381cc9b1f01ec1c3866c9b1b0adc198830c96d7013404a4b2d86ae0d6c15c837696572cac0ae8b6a96572cb4595816517352cb60b1815f02ce2cb26bbc0e71aed2dae0b0815f16d5362e15a83231a9f0c146a7806a827b05a409e47c182de039c3e04d89806e0334194806a8533087c15385cd0c2a0a62211c2350a4a0e54285413d884604f26c3c0ab015214326c2c515093613ca6c1c13b027e04042134cc1841e06746604d818b6a01aa257c417089d12a625484af0a9d1b0e1ed86c3080535fe119825085870b0c160854e99ff01e41128cfe985b33ec0e64b6196c230b26bec5430b0135ee0b6829c9ab3017c6ac4d79817206326bbc467032535d60bd829c9aab08cc0bd8d54995f05ec6574d73843a127428b84f2995f09046574d71873a0c4a6b5c3911ad535be1c8830c9adb346c35c4d6b856e0c326b4c02b05ed330e10e849d0a2e330c0e64d3f8cda34fa6b3c595054935166a2829c9acb0adc18a4d5789320c526a3c5b900d5351612085969a83127c69ac2b3060934ce1208d17873e02fa679c3bb0a5d330610d8d1704051b2602580d901251b162ca824105451b0e32b869a8bdf01e4107819d0bdd0af631082aa85770af415d854e8d8319ac22e46bd862e105235bc059198117be10d85ee8d6b016435e462d80b218b22f2c0c50bc91ab603d8d468d4b08746a045a180b61682100c07904011a7e1bf8d328d2f087c69a434b80f60d2a348c05b0d491a3e0318d568d1b0df46a2406b80aa01aa244c5530911122e2a9848a826301dc09841cb80b2072a101c079040504ce03b8132826f01dc09b430580b60c12046c075011904d603b813483a301640e841cf80b2073a1a3c07b068d0d2603d8348811f01d4047409180ea02421f7c55507dd0fb62aa83ec87d715541f5420580f208122bec5510af90fa62aa83e8891b154c24644858aa61212243c553090d1a26356869e8cab1ab432a46058d5a1812339c6ad0ce519b635a8cf28b3f1ad42cf46338d6a1a22311c6b50c65188631186208c27188c30945df8c46177a335c66d0cd5198633686608caf19b432b464f8cda193a31fc66d0c7d18c633686308bbb19b42ee46858d2e1a1233dc6970cf518f634b863c8ceb)) (q (ReplayFast.packedGroup 6 0x199c4fb832116de2bda333c05d097e04840828b6316de199c5294a1b80220db46d149e3897e278c50d8b6f0242018c02f8b6c96e309141574b6f88d22dda576caed064e0ca46394b3b82422de250dc4bf1436041459d89e296db2dd41958b78969b018c02f8b78967f02d4059829c963f029400880929437278c09284be811f052c047400f80f2067c007408f818a023a4f1c05d00c612fc02f89fd023e286c4ecc0b3014a06323d4c54907f1195e5638a6d063229ea25fc7a913b2018c02e84bf0cae294225fc7a900c6017425f826913c52b1e18f8cd0897f12fc4ec87a907fe017c02e89fb149f0c6c50247a9963e0ca45638b3f0f5211a452747a9963e0ca456380630f522ddc5e547a9963e0ca456387a8967f2c7c1948327158e018c6394b1f958e27640318b1f15db2bb46304b1f80c62764563805f16da2c7c0918b90963f018c4ec8ac700be2db42348b3e95e71abc2be4ac786460c7425f89d900be0ffc5b949d9958e27624f2c05f00ba056c0b289ec93b301744f284bf00be0ffc4ec832315f12796031805d15e62b1c58f89e513c52c9e0fd8c52964313b41498dd295e72c9c563806300ba11a402f89e316422bca59ac0b30036050a593cac700c6017c579805d13c62ddc590c123161d29a60cf86b48bd7088c2f54a4f80c62f2c3d4c05f00c6048c5bc46bd8f52091439f44bf8d7a12fc031805d149e29a42318a7314fa0c6c5638a6a94d312fc5278b2114d22c9c18c805d158e29b2593c4bf149e2c84534805d14f529a602e831f06362b1c5344b21949e12fc031805d14e22c841928ac714cd2c86527805d00c629d2527c6bd149e0c74194832700c62c842318c749643018c02f8c7116ea11945e34a4f897e293c35e4aed86563192563c3f71699293e00d8011149e0fdc0884a4f80c6017c527832118c62db42328b3e949f293c6338b6f08ca048c5e04a4f88c611a45b881231785195e52b831b149d12fe031805d0cae278c25f8b1f13cb0cac59144bf8cae337c0318b21062e02dc05980a51646118c2d0878b07a2132c25f87808caf337c18b80b7014a195c1908323164a2c9c23183d1158e2bb43c0465780ba279c18b8b3500ba195a0d0c1a30342168a32bc4630cae279266fc4590d79334618d8a68990311d42484c078dca061439f4bfd80ee17925dfc6350bcd2e465bb8bbe95db2bb45bb8b12958f02dc05984bf93ba115225dc4bf0a8612ea55ccab9172205245634ab98296051455c4b3f82462efa59dc06300be38dc59c4b358b421052504c19b1c511af62d086bc93bb15c471849db941227744e3814713b5282659a89cd0292282259ac14b028a272a333c06300ba294418f8a568caf018c02e89e9063e278a2d0cc070b42045432b840b0dfd195e2d081150cae048409186670746018c02e840f06820b24382870107ae337c1f645a18cae301c05980a5032a199c1d1806300ba2cfc2d08e39024a102c1a08e2f059215ac1eb8e0907d9168606780b70166018c030805f16762cf459c8b3108aa0df424f85a117662cd40e64bb3801a000c6a74b3f8cce195c0678c07016602940ca80b700c6018402f8e3f16762cf459c8b3108aa0df424f85a1039e2cd61158229167e165459a4657980e02cc05281950cce0e8c031805f00ba320450189ed176638e420583411c5e0b241eb8e3f00be0174502806313fa01844f8849f016602dc5018455135a15ac5fe8401097a12fc32b846d0b2a1a6c13889f89903045405980a5032a017471f8a1f176631fe13f8580980f02cc05281950cce301c6028c77022a38fa63bc06300be0174502831f13f9301e031805f06560c845bc812317953016031805d14420c7c50d4b6380be01745b14c038ac6344a5fec7070eca0f5c08a8cd0979f0c8418f8a7c979334dc1244bb3816e02cc2b684548ccf02dc0598e3d08aa199a5b1caf116c6278402f805d1747047c4fb4b6380be2bc402e8a18969b006c008811095e32d34091812515e12d36584812116652bde0908b628ccf199c5a68b7715ee09a43664af795ee018c0918bcf17920c8c08a86fe969b017c5bb8b4d16ca2dfe0918bb296ef02cc0528194969b017452a4af780c6017c5bf8b7716760c8c71c46cd80be017450186cd143d199e13f86668d9b047c4f346678cce02cc71e80b708aa2d34031806100ba380457b86cd180614940fb4af7816602dc22a805f15ed199e0598e3d016e115402f8bfd0cce380457bcdff0e0d199e71e80b3016e1154205805d014a017c00d80110cce280c0ca8b3b024a044457b46678afe38f405980b708aa2ff408a8666969b02cc052806100be017451c8b4d024606545d14bfd816e02d403180610932143c6018c0517fa126c6034c03980631d424e8c769807127c2518c808d9b018c0308c7f18e2127c601466780c6018438287110e0e158c25f845d09ca36b433346c18b1a1b043664e438552390631086ce9c7f1c140c486fa9c7b09fc7014e3b836a090c0f94aed80c6018402f8123024a2bb4579849f15f138e63a481890e552bd6091812515e938de0908b0e9c6b0454719cb31167a127c59c4e3180c6018427c84be978f048c5e34e2f8ec206243974cd1880233441f44bb180c6017c02e8b5f14a2048c5d84e2d80c60184715c475097938a610e86b49c4f16840e6464b8c960aaa712c5490a9a) (ReplayFast.packedGroup 6 0xb4c47744a589ce129273ec3b908253906720858a9cf70a4c15e8cd29cf302ac22b4e7785261b1c6314e4f8d8e334a477c2d111dd147e26084e70a3d11ee2a483e11c9d09ee23d827a99df0b8467745af85b60fe2243c5af090d36560dd81bf00592bce1dd83768d3313e470885291aaa149a2d7c67515e515f62d7857c8a3f154c66c86b91b2a1a4c340851f041e1a621e2c24f078a14b26fac5531be923b616982d111d939d61228e428d1315ac3444b7387522dca739c55319b11a6623884e08a471a642914dab996e370a68bc0631a2d19562628daa883f0f6c2198655083d39c629781e9068139be16183149cdb154c6ca4e1f891e124419c8e1e992332442bd461f8b5a187a735c0bb079533361ed8433199939a62748cd29ccf151c2c04e65848a147a731c3d50859398605584549cbf0e641aa4e5d89fe0edc2934e5b8862166a17ac01700560bd20e1c1c3092d32164ae8955190a253a6f2c07d0106028c0588de49cb30f5c6f04c7b88e6139c27046f3897a12dc0eb850c886b10d4277834518f51af635e86f29b0b36141ba4e57817a113a72ac2b906a90ba61a282e89ca707742c04e518d8e1622727c4bd097219761cf830c892711d424946558cba19546664e4d85720d62725ce4b099a134c47f4e4b932613444874e49822a2a8271bc5531c6d391e0f184ba88fb11f42a74e458092036c0494e3f86ee169c1a041bd88f206f4248463d992a18f21f4c2d307d138e62aa8cd89c6f32dc31e4151811605426d1cd2d1b4538c62a3854b096d38be1ff8a989c4f19f431742fd8aaa0bf2710c4390b11387e0f3852e9c33093c2974d2d9a5a14ba697c5271a5e14ba6f0c5551bc1382604281509bff0ef42354d53849e354a6fcc3bb0a4d375e27285268097012c04c4d9f8d461afc32786731b3e122a6eacdf90a4d37461e08526842f022c10b4dc78526336a162c2c508fd37164ce829310d936be1698cca9b5b0afc1cb83549b470e6c28842bd857a1b3a6cac4711a15364e2b1843f1a2536161ad838f06ed35de0c187c89a9f133426789109a7f06342354d37851a09f2695c0110ea11cae008872a99ff0a4c13e46118c220a22672c6851b29337e695857a99a71594149858a99a30ef42934cc78c9e19da31fc4c70c7d3296266851e98eb11d463a45df8bbe0542389c46f09821c4a63bc56109da162263ac56f096d242627484ef12110fa61ec8d9319a60fa2638c0d51a7d129617f84a498d70b4466545098a12243a2d5c5550b55319e1de852e98cb0eec171834098c713b46e94c6182d202fa36ec0110db930161d58b72979f0ccc25d4185830a239a5e5c16903252f1e670858a9787033c70f4bb382be33fa56cc4c301892b3e56c8ace86cf0b3c1b34b7781aa36ba5bac0591bad2dbe1c58d848bc30e8c2f0400f80b2003a563c323158d0ba627482e896db058470c4b358986371a58fc2331ba1080611282008d3f034c34f469781a21a5a1a5c38306951a46113869095ef03346ea4a4f898236aa362c17b0d8928760b78d768beb08e466342178bea085a50dc35706aa0f7c15c83f8940f128c32b49ef815202ac104802b06a927961ce8d8c93c7157457f49ad8a9612f2485c0cd0cad199e06e80968bf3083c2fc4659873608ec28546579766389a0e8c19f03a1188e1698dc28bcb133c26484d3131d17861908aec8b7f142448684e71225142627684e9120d141e26084cf099a242a25fc9031b8a23f21fec19b0452072a1fdc3df08510f4e0ba8da884f711f4016411783520f4a01fc03f064a120c16a40f981f2045a12bc1a503b1068e28380bd0a11062e10f80d50a363292026c04d012503162ad846f0cb215da047c4a31c41004600889e300be0174047831d149d023e0628b7700be017400889e3097e0c5c05b80b5014a0184029801d031627c44f68af713f6068c50083cb14360d741b589c913fe00e41c182b5011e16fc3118347082e2cd44f585e5044628720d1c01118ed062e02f832106462df4191805f16de062a062c01113c612fc32b80c5064611a402f818b824a2cf2062c05f00ba004458f8b6d1392017c02e80110cae11a42318a0313ca27b422c84bf018a052c502805d0022017c03089f113c6127c1c480b5014a062c4f7819b14121ad44fa822b04a21494503418b80ba004402f806113e2278c24f8389135a199c02981e713ea087471483fd07f6172c3168257034615042f081ad03160a9c13d465780be0174008865718ee280257bc0b500be017400e8079143b08244f9465793c6004402f832106462df2008c9e30cae0c741908323002231a44f18317143a195c4f18323063a00442318af68caf278c18b8657143b2f1c20a46578022278c02e865708c60ffc535831b14f915fe1ec83e880232dd433389e3097e2f0c18b812100222f2c082857e8d9b10a41ad457f8166029420a818d00ba287423183ff0d99004600f801105f22f3c716857f08252f3e030805d179e301424f8a3716de285a602c76502121b8a5e7c05d14f62dbc5104bcb88122f1e1ff85a09787047c25f4bc18b12323c2bd4b75897e047c5ba4b918bce07325bacb7513c60c845bb8c0496eb278c190805d180a11941ff8bce96e7339423044af88c612ba5b6c07500f202d402e801d163e08244e84af787fe31aa333c4bf020a2d8c02e89e300be))) (q (q (ReplayFast.packedGroup 6 0x29de140872694df0204520808314de29dc26d87a698db15bc63f4c6998d231d413f8c6c98eb01f44ea808314de1e5426284c10ea61eac3d38c7514ce0d041b183bb0eb931d6041807d18ea0eec1b94c75804a004c3ae82fb068a335c3bd4c6f804a004c1e08def012a0d02539c42b14e61dea636ce03016202bc011851103b228ce53b849d146531a60568021023227f408a870898030204520808314de29dc26d87a718ea1e6a5ffc2eb0f521e6223ec57108f9242e01483e5088710b44858426869b0d34221842685570a4472082aa8ce319c46ea4bfb81be37225f9c42519552f7e67c848496d718a4312436d86da2daa5e4c02506291406280852897872dec29340a181aa02825e0cbf116ce09d461945798aa615e21e9c42d07a6109a5c8c0171ad12e3e024809896f70e8475744a58992129204ac2fb080e0bda020c04101292be614b825505092ace5bd8af9156503ce07980f708512e2e1de836e96ff020411d8eb096f7052c5594aaf829605145574b799856127c5f648e38452073a441c49f0ee1210e4718883052e210a503c38b140d2d960d1850b0742166a5afc39106252d36629828d1a512c961678484961f2c145ff8c6d094631f2582cb0517f6126c6004b05893e12746374ab7956e05240a28ac4956f2adc0a58b8e96032c045494afd95fa2a1a580cb0f028e2c0257ecafd028e2c12559cac1028a2aca57cc14917152bbe01282f693eb0dac4fa4a7394e610645374ab1964a0c845914a5582462be2197c32f1ad5288605380bb079927d61c78e5493bf04ec3c5c0150f150a1e12a8286921705d409d47e982f20472247c48f13ea277a3c7c07900ee2ac2050c221014117c60ce820f0be117be5458a850bde2a223c5c02905ed1e1e3c3849f17be120c623478797a2120c5f94785823a046c053801500e11e061cb82bf06291df624e8e230bda19fc26b47719b220c14004800d0d691d863b088d903061f423b0c18903021fa23a4c2b91cbd003e0078b908e671114214471f819a2f2403543af86f60eba382c27f038235f424846e198c6344452746d580a23a72343cd9d0d0d1a0e251849d1879174610e890a8b8305a409d4091856a0e0c02d807b02ba173c2e3863b1a0617041a38d05025a02422cfc0d51aa115b602a8d3c8a3b0d7c01f44a1810208dc05f448f824a048c577448980c201740fa4405819a01aa201cdf70e7d0f76093873f0b4215b421c874287ab2d945bf8a5485430c746344271822a1c320e3c4390e21049e5af81268253048408f8a20824f1c140308063024e1e0425d84e50ec21e2c2ae857b0d4e323409441278ec21e2c2ae857b0d4e19443548649024e00443a486e100c6017c02e84c3098e127424f877d0f0e2dec201840518ca123c1ea83db0862384c0e34129825215c43c78cd30e6504a6030812700c612ec27287610f1615742bd86a90d061a9c3708e2d097a1df42a484cd0f0a1e1c7408bc102520d0c21883db038f109c3b8412980c2018c25d84e5191a1d843c585511c5a12f43be846d099a168c3c3827113ba162c3c741278e0a049c12a871e824f0a843c08b4d06021b842508705038e1d84208878b0aba15dc35885d10d5219c400887490aa2017c34e83d507ba147409484890196049c08283f906722df2244c0110daa017c029859f1b7200dc244877d03822d1a094c0110e921b54031805d00a60e8c094859f1b7200dc244877d05ca0d022cfc0350b3e360228ec05f00ba2812094c0cf01a604a2150c7610f1615742bb86af0b5a1aa43418671016e02d4031806100be017415084bb16f2281428e85710a1914763b0878b05421e1c030801100c612ec2728e2d097a1df42368785090e121428e8e81006a0df45e146e180c2017c05980a50e6606543708181166136e66dc806a8ec309fc5af806100be1d845a44b5f822a1c123b0c705022a09fc031805f16ce2d7c24f8e010f01123e24782c905ca332c3b04d9d9b3a1aa2150c06300c212ec4ee84e50f1e1c14150871e9d73018c03084ba9783018c03084bb13ba13945e0878e883b0b9420e4b7784422dda14cc15905311ade0fe86b68d7738f435d4eb787ae0fbe2aa810907dd33260278cc90221176e0c085da9d6b010c03846998d3216c2759c48f037a0b62758c0e71a411aee6fb88748c7f154435d863e8bb70f6408483eb0bb60532757c2351b9d3ab6222846a9be711d46f94eab817202ec2864ea980fa020c1ba4ea7849a13f429640d78a8a151c081409581ae02524fac125023e27d2752c2f103853a8e6d289e09d3702b422a4ba38962153a50cce9b11d127865788a19174627825e9cacf18122b5410a8bd29d3b020c74e4ea1845e082a735c0a71cd53a7e0d3820c9d3b0ae40164965887e10e44b24e79814e39e274bce9710593a6e45a828d10f10aae14882aa9d1b397c2164de78ab2379c3434e899d123a32417c291105d3a6607e854e9d2f26a40fd88b49d2b0c7c1958a509d27096412d802c9d2328141ff8a74992315646484bc18ab22f02747c23f03b13a36442829710893a2e45884ef115933866698ce10b1520fe43f8297107d3a261498ce1852220e22c7c291050a33842c740f581ea03dc2a74e878522318a742c3e506a93a0e08a87fc97870d7c5e14e8188e2137a73fc4c5134537562ac86cb1ba92b661648ad891df) (ReplayFast.packedGroup 6 0x2c0588bc880731ec438780af015a1d04151829319a6270c363400b884602bc056802303b20a7400587270e2e1c9413f8e030e5207f45bc400b8846002c3a080390e71002e21180af004607646f1800b015a01fc14e80c300721c3c12a828d0266021c09a8073093e04545b441358016019405680a300fa07041358795098213143d5875318de065458586e6810f1c3c2b480af015a0a74211802303b2378c0058065010601fc0fa8b6103821e542a9846f08361dec7318c9a807302bc056829d004607640588083010201fc13f8e030dfa04cc2c0813508ae1444587803917f2106404386ee818702bc056829d0846002c384828d01861bc40fd879a884731b421140c380fa020406144238932002c03e80810e4e1c3c37a8a730e820a343d381fb01872b5401880c3010602046088d8b181d0dc65d7812316b907fe0908b1a83fb0a4414986f882672e6424f8b9481df0c8c57640c9960e2afc0a48b88818f2f5c57d408995762e0c0a48b0280e70154041807d00e6020403f8be3172a2b4c5fb8b4b17ea2f440ce80c3006203bc19182b51b71021e38e81fb0eed00e601c849d09362f9201ccc1b093e2fa2007c1491579002e005800f0072021c0f48c80810f02bc056829d015e028c1288c810b62079c0438d108073003c00580af00fa020401181d9018e29cc01c813303ce032404481fd03fe084c37486eb085e1bb20ffca25093e288a0feca41093e28aa064ca7301021c9438487390f361bc40fd828d147900e6539800b001e031c05880af0a22032401c8c008267002c00780c7015e008c0ec8e030f4228bc24f8a50818f02bc01181d903da1c1438787270f4229cc3a0828d16f1024655c8b008113275424f89ce801f29cc005808300fa01cc040807f001e108c36b870f0f4e1d046f1872706e20a345068a3d13a6297452489f903fa07ec0ff80c707060ad40ae80ef0122172c67e83450bae0224099442f86e20a3424f8a30819302bc0588511004607640648a3288471c140054039807203243cd4371810201fc5208a771421032624f80c8810f11d42b784bd1ca63202007c705015e008c00781d903be3202007c6f50e821e9c387808108461e8423a84bb097a378c39384e50ae2095414681fb0f62303c5a983ff0b1d002e05780230016021c387800f0f4207641b88a7308471d04089807d01022de40f5842286e3021c00787a1015e008c0ec80ad0e1e07b43a08113053a2de2089c28d0e4d003e05680210232021c387808300fa12645398371048607a40f181ed16c21d04393828d169a30ac5ae8add17da2f6c15a8113001d0dc6043879514e60dc43d5870f00fa020437a87270e820a341228c09183a07ac567437181021c3c03e85b10e821ec4149837103c6077c211cbd30de90dc62a984bb09ca393a1a3c5471359021e04380b1015e028c009807104fe38f42c0856f067e144429340879c7a021a174ca8509062a4209ac08300fe15142164087810601fc63f8545010e10b463a408798fe020c2a2807f085e15bc0518013010e10340384087810e068c09a82e90eae13043ad42e981060ba43d687890f4a10d43bc42e989821e5c3bf879105d21dca09ac79d0f061e6c3d1877505d21d62043c08300fa0dcc19f8de48017002c53780870192127c3cd80af015a0a9401c4131852e344a064c0af01621444057802303b2020c51a80810261021e057802303b2020c0408087019228d4098c1311476126c3cd40c9815a008424f87090232020c040879b022a36dc4f94087810e127c71e87a0810f008405680af00460764043811913e1021e057802303b2020c51a838300fa273c03f8a0b010228ac02d80b1015a01cc077815d07fe28e42ca8a31044a0a04043844f082e04dc2eb85cb018e03245168423146d021e2318465146e285c0648147176500e66f180af0046076405880810a2200e40438131093e1c243d182970e4904c651584db1475021e51e84db14c900e6057802303b2020c52e89ff146a2c1413a8708801733e400580af015a0a92005ccf9093229bc02d808300fa01cc0128013010201fc63e8de314c204c4595803913d627244f98a0313fe10641128389056a0dc4500800b068e0d741b189fb06720bda005c22508320a0431c86370c7617cc2eb85cf16da04d4043800b04010dc602d80c91a1d04c66f18a61016202b463a8cd7026218ac22a80810106290c03e89d1004a004c20682f908c60dc451f462b98ea335c041807d004a004c03f82811396284c694840d05f2118c507837186e22b1c3a3413198ea02c4056845519ae0094009840d05f2118c563871a807338046f18a61093201f4040807f07fe275c50a8a450502089401c862b1a06174c6d98131144e052413589e68073020c53c82b5070601fc50a807d13ae016c05680a3004a004c1828317063629ac17b82f906ba10241fb89e7007206545fe8a1e94c334f44fc83ff14c134f60418a5d00fa274c01280131a52103420482f908c62b1c52c83710e8f0d8c3a34d2981623a6a688c7b10e1e1d041498a4c99f329cc67c400f8446067c01d800e99f338f463ec7a70e821c9c040870f051a28f4634c1fb0de929ce05780ad053929be6348c6d14de29ca63ac0b1015a115a53bc28114b529be05780ad14de359c03f8a110102290453b8a5a94e701fc508808314e5)) (q (ReplayFast.packedGroup 6 0x16de28b824a8a6b05b42db42278176029c05989c7044e08b45448a8f0a6a16de0bb84d78dda2a0a0aacd8d152103e6031800b017e36ec10c823d04662a245438a8b00f2067c0aa81cd019a38a42f680f90c2e0cac6b98a9709b61c5c54a443d84560de41ce8391072e13dc54c8a97152a0cac0678709087a0ec226ac39f06290c1654882b309ad078e0f187411515092602280d583ca2a32022c04501aa092454940d58eda2a640cb8a91008a2a1c54d800b01be017424f831b05660e24182862f1a1a33dc32185eb151208ec26a8a7f02d63564758839b152e2a543a98a8b01aa146c1d744d58eda38ba022c197153a171c5488a9b150e12740228a8505d216dc7118317064a17b454b867f08d213542ba8414808b2a6c06f80451b9232c419b8a970eb22a4a2e3ca9b0a2e1d5a2dbca8505d21df2258c31706520c3c15b8a9084930cdc65e80190cb90556005849f093a2a4c6998a9c81db08dc544807904622a2c11f8a9d00ae086405e80b901aa0e0428c85cf0b8e185c2e984f309ee136c2c28587152a2a6422b8417084a2a040768281026d03ee28c8c7080b701e42598a9300b62a6c06080ab014e02a405180fb138e038c06f8775152e2a0c545837d0a36086c107866119d903ee0ce81b509662a4c54d8499018202ac01a832300d6362c2da85b70b762a5407d85e30bfa2a2c10d820f03720924174851b05722a5c1b5835481f703a454b80fb06fa0e0454984b3153903ee0728a830182029c03c8155044e2a7425584b101f61bb60918a7e81f7046407d8e9882ab0154091866d14fe05543764783824610ea3bfc3ff08751dee1bf8d3a8ef32a340ee8a848eef057c542477580ba038405f409d813a027c1be837b06fe0e045498a9515322a74041878116f60ecc5454773857636d23b6c0df1ac119860a9815702aa29fc3308a808ebb127c54d416182ca05843768a7e8eb7033c0354759832e2a441598a9d000a145454581e909ad1d5e545875383da2a323a3c0d50a360ec23a0c00515351ce6107824889af126c54882e9063636c471384d68e4b32d4549471d80f229a238dc0d504560c8450344f180162a6a07cc09b093a17ac2f6861709e2136c54a80f9198913c61458517093a08746b984f1071a161454c817b0e36067c544823905451c6e28b849d043a26bc0e685ed0cfe33a426c470f893a17d403c8cf1151117d610e86b51412067c54284dd8bea2a220adc49d0d16137207cc15301f20e8c38b80d9150605540ad870e8e2f0e5c031849d1b762a240cf85eb1986340410785b5150a36b41b58a911b12271c0afc1eb151903e654b8005152633140af80f9151d057e0b3815f0e1f2a642128a8081f3054c07c8a8102ba047453f40f9884a2a640b280f914fd167e54b8499043a1a2c2e2837d07020dfc5498a9d15320ecc541812314fe05e42cf468b8002001c61643b382de0e740318a9b00160ecc34580be8e1301ec1bd85c48d172a6c06f89c709662a1c24c816f0d162a3c2cf8a7f13ca09d454888e319f63622345c39d0a0b16545f743b3953612cc543821d093208ec28284fd151201e40cf85eb0d6a17b432283b319522a5c340c37b0bff32d454a43b382de0e7418b845508b2119c54b851b06f60ecc54a835d1b59167e08c8e1501f612a221dc11914fd0ad62c28454800b0ad45bb849b063e088428c80d506fa016c4d78005060a18bc686867d0cca190c26b84d916de13dc1d88e730d721b2c3408d990b920a5421e8c9e800b002428c822101aa126c18f837d00b626bc00286430d1617241d884f70876158c14a8d12800b003400285190442035415a824909360c7c2dc85e900d607344e38a8703be2a14107811715110ad624d831f0442146406a837d0bf617dc2ff8d0d0c6619146d884f70b3e0ec415882b508720d7454a8e5f15311bc6545822101aa0c845038a870de21be60ee8a8c8de32a2c54d849b0642146406a8a85006a01ac2dd867d1bee1362377c15302391bb66d28a808dd7093c29780e303f11ba612a81b08daf210c457828d10e518e643788df051a22aa31bc63710820a5c440463785260a4441a462b90860a4c14888368baf095c0fc45b39d1228622d4c5a90426083c55345a9954608445a1458f956a163c5598b088b1f0a9c5598b168a23033c6a383af86be0eba26ec22b0b8911d61138dbc88bf2adc586443581fe04ea217c0e31d69108e149882e8837217444e828d119d0fae0c08e7a85d70384023807084e70c8418c8a6c83fb09440fb418f84aa0a340d841358aa2117a099c1fb022709145a6407387b204241f5403985d63aa2005c0390d52322c00540398b52002e01c800b00e61dec66b841080e7002c373800b0f4e002c01c878d030602b4051818f010201fc0398b8718d21c9a039c12d0e4d002e00580b1004a31b418a4039801602c40128039081a0c3201cc00b0162009401c8113007201cc27c84e51bde1d743d387b1016202b4041856302661dec22b834507b610fc4e28c9c8267020c03f8cd708561db421885551ca1044e29383c10619030e2a985b2807301cc00580ad004204643d387ab016202bc06187b10a1a13a401c40c38e821c3c2b585711bd61dec53985990966044c3d58741015e028c041808100fe1bd4128824516b230245cb8c1f17d626f413984dd0835021e2aa853c80e7) (q (ReplayFast.packedGroup 6 0x29fc0148045087a2a3c20c809b013e05940ab815d15322a0c540824901fe04044e3813d150e0c5415a84a901b203e607c8a9c856b0d4c545805b0052011418a84990952073c54e85ed0a32191430b83b109ee116415a4419887a2a3c18b819914fe016c014801b00420cdc18a89c70932048c6c6833315062a4454b8a9b163e00dc067809d083110f618b819914fe016c014801b02c60c5424c8337138e048c6c6833315062a4454b8a9b013a00dc067835308330ff45458a870a3612cc2b6852d0e150ff6345862c86a7066453f805700b600a41fe8231046608bc5438a8f1512058c03c83530b92033c54b833306190ff60cc8a7f00360084022817083170cac54d413d833229fc014816502ae057454c8a83150204f407f818a875b1984543418b83160c521a9c5e91aae074219ac5d50bd2067c174c275039503e607c8a9a85632a5424c87808447006c01080450182033c05f8395152d06e624e8a9a8333011408e418b895a12d42a74179952e036407180d19506048c4e3405b81a2016c54e82210cfd016e0688219004e076402d85030432009c0228209151208941528a8e80b7034410c801b0042009c02280bf04122a2410d8a8b02f2016c3bc4179849e142a0bbc1d901a712ac5d140d1950e088c5448219004e0822011c49d045607342f686450c2e10f200ec027008a10ec24c801d03aa2a1a00ec0d10046007402280d300f201ec5448a95045e0e5c0b8c775017e271c0aac0e50719034e1158381019e066435a40d1804600740b2815702c62a645418a8f073a2c7a066c49909661a34549403f843a092454180d1073e055c02c8337019a1264187865f1ae20ac415b8a9515322a446ec8dc10c4a00fc54d40cd843a03440cd81cd0bce33dc31380cd15320dfc70b807b0bfd03361cf8cb513ca0c3454a8a910562147454d4065846a3482022c0d3008a019454b80cd152602ec1938154808b019454b804506fe2a640b884d7138d05c60328a97008a0dec54a80cd152605be19b8cb4808b0114069c9c7019a2a4c05d80a7066e0c3400c8070808b011454180d300ee2a040b886ec81a7019454b80cf02de062c543815302f21712022c065152e033c0b7818b150e054c022816902da271c5408a8f00ee08a42e240cf819e034c2e3416f89320334549816f138e0cdc0668a9301760c4a0b7c499019a2a4c0a980bb037205dc187865f056e2a54548807b02dd06e60c58a8702f308a429a8a8e82ef12640668a9302a60cc454880370ada01ec2d2416f806e15b2066c18b150e033453f8177151e08a40328a9702d62a0c069816f138e0c841be865709462a740328a97019a29fc0b58a8301a60df40b88a8100ee054c0c58a8700b205dc54782290cda19040bc8a9908b605bc4e38321075a0d743bd85130b96198c05d80b90932143c2c28441082e106454a856d06a600dc548416f819a29fc3c28065152e0df40668a7f02e22a0403b815303162a1c02c816b1506034c0bb8a8f0452172468681b8819b019454b837d03162a1c02c815302de2a0c06983ff153205ec0ba8a8f150208a413a80770b9234342f48123138e03340dcc317067a2a6c6a08a90819b062c54380a71b9203320b7c16f1c5d01960dc8a8b00ca1d4c4e341b980ca271c19f80a703162a1c10e8a9b00ca271c05c833b00e237241748017003200bc542819b066a07342f385e30372083c1e8c20915110cd624c849f066a2a4a066c3fd1509019654d85b701962a0c0b58a7f02de2a641ff8a93019a2a2c05d80a700ca2a7419984690a4a0f422dbc5f703162a1c0a987091526127c1918771045216dc547470983162a1c2fb81530eb22a5403d833300ca2a7429a8a8f0e1229fc32e802902351c2611482750c5a12646e6415b8456056a2fbc4d715320e2454983850ed9135e0bc816f09ad16963c08a948317054c0c58a83049205a40b7816d138e2a0454c8a8f00ca01dc54e8a8d03c2077454d8a8b150a033410f80350bee089e195822683171c240a9812300ca032c53f8a9d151a05dc0b8817903ba07845478a8115322a6c5428a8b043e01dc01a85a5031617de54b85f715260c8c1c4856c8bef12cc1998b5e83170154195837f031516960918a7f151a0774542803502e22a0403b81e1151605dc547821f153605e454c8065153a032c0a980bb014e116422d8a970bee17e434b8a890a26321c1e183d109322a4c18b83890b4917de02a81530bf617dc2dc8dd91b1201ac54a8a91062e0dac735471781a203342e3ca830492271a2dbc17702f638bc53f4587844216da116c32b019e089e1bf856c80cb1df454d81530176029c0328a87045612741138a7f02462a0c0b4816f02da2a0454c8a8f00ee161c13a81cf0c5a17b40678617152e0ffc27b84691526144c6ae42278456054c0b58a8301961c5c0ad406580aa01940a9822d044e14d453f8a8f02e205ac5408a8300ee032c3368a8d0bee171a3bec38b07020e1c5498a970edb2a543acc33319691c5e18b832306520cac5498a911ad62a5a116c22d02da2a0c091870981aa271a116c0d5138e08b403b8a8102d20e360918a82845b271c547822d02a6048c5468a8303c207740b78a8b15362a1454c80cd0a2e00d41c685871c2e15b4332832306520cac27b8a9315222a5c24c84508cff2a2c330c1e11519171e0f08a8b054e) (ReplayFast.packedGroup 6 0x2c022868f152e0cac28a80cf0eb616ec2de867d0c8a13641d8857508b2105206ac0d5075905be01f89c7006a006c0228d8b152a0e643bf8a9881ab008454e803f138e011411580231a962a2404d85eb1a0216d406a8a930716057a06ac03f138e12c401f89c700d600dc6b28a90804708ac005803f138e011405e837901aa057c549868f152e1454011819f1512372c0cd8a8482bf0c8c32b40d5807e026a010c00b007e271c0228021046a2a5c05f80cf06f20e7c1cd83a115262a5454c8d4300f618bc6868cf71b1600d454281db150e2dd42f584dd151d016601682b7057e2a4454a8325075d00fe3ab815f153605bc54e800b00ba00fc54b80e3008a01641c880bf150a035454d851704321c5c1248a83093a066c0e68cc30bd2083c2fd8a890d2e08e4547416f9536002c02e803f152e038c0228059072202fc38b824304922a0c00d823f047609045438a89151e0a9c0af8a850bde17c435b815784ea10ea02cc03f152e038c54d800b04922a0c02e8045152601640ab8a9d072a02fc11f823b04822a1c5448a8f0bd617a42fd85f90eed055e549803f152e2a6c28b815f06760c1202cc0e31536002c02e8045093e126c5438a9d047e348201fc0d50036011421d821d0e2e2a6c1248a8302ae00fc549837d063e220a01fc2491506055c10e80591536146c38b816f066e1a042e685fd0d2e2a3c546870f03d62a7401f8a8482df01ec0b78a9482870b041fc413d86fa0c6469a4137953a0e841408a9882032a2c28d8717073e0e5c54e8a9503b206940d48a851b7e2a2207dc32b00aa01ec110837901f615b46e0802f056e32ea047c9e503162a443c08037152a2a6c3308a8b0a361442006cd010c52023c0068db081af0e8c38b859e8137271c03bc0cb1506033c54b80451a3101960a18a8080b7011403084a1151216ec2fe85b50c66015400580bf1a9208fc11e8a8b153a2a3c38b8517070e363c2c3829508e9015e0b186ef14fd00860748064803700a404d8a9300ee2a0400d837907120e0c0e78a988037040454382991532026c54980450036033c38b8137152e2a2c05e8463027a08d4117844f153a2a2425181d1177e05da00dc09b1526066453f8101150e0a6454c80771502006c010805702ae058c5418a8f0492119415289c7153a016c3e08a970e362a2c70d8dce80b711940548bca80af04045438057151e026c549875d02022a1c02d80270e3a081c544405781362a4c0cc8a7f02022a1c13a805701ae1d7402d81010c5a2a1a0b8c39902e1015e14c8a9900ee2a0401480bd00ae01ec0e7ca9502e310941ad405782022a1c0cc8a7f00ae016c2e485e902e22a7411d8d4d151105c604d8a9300b6128c0e7410185322a640808237151208fc54e807900b608c45458717033229fc02b823d151e058c2e7863b02ee173430a80bd008a05c454182a702c6115c2c28115053505de03b8a8101362a4c20b842506962a520b8c101046e2a2403c805b04622a2c38b819914fe015c11e8a8f02c6173c31d823f153a02f414c8a9900ee2a0404d8a9308ca088c6558a95082e0d2a080c0771502040407f802702ee05c40f189c701362a4c33086f082ef05dc54e41e38136078c54942a587421412111c39917e505c614c8a99033229fc00d8021008a2a5c1c98352826f006c01080450182033c05f8393152d035e013807907a101de04d8a93033229fc7178077153a035c547859502e22a2c09b80450549035e0b88a8b01ae2a1c0cc8a7f04ea088a0b8c077153a066453f801b0042011411a817100ee2a740cc8a7f01362a4c1d08e2e8533026c549828183320ffc53f4223826e1c5c013828104460f42140c09b1526066453f801b0042011420241378e2e01dc54e80d7150e066453f815d01362a4c02d80eb005202f4120823b151e2a2413a8281066a088c09b8383082e0d6c54a407781ae2a1c0cc8a7f02ba026c549805b09460e2c14c844115161c5c03b8275056a2a3a220c299017a026c54980d7150e066453f815d01d60114117823315122a3c140827507fe1a4403b8a990bce033c2e98a97095e04da14cc299033229fc08a807781362a4c1c5819914fe057402d807701ae2a1c251862c8533026c549819914fe006c01080450182033c05f8a97072638ba06bc02701ae0a6438b8a8b083308c40ec429981ae0a640cc8a7f02ba01dc04d8a9300b6106454e8a8d03ca2a6c4e3849b1a7110f6231844e8833035c0138e8e8533026c549802707163a3c54e40d781ae2a6a111c09b1526066453f807707fe2a6402b82810532357c54140d78256026c549819914fe006c010804501ae08fc111840586f20df41a9c179017d088e0cc809b0256035c11f82230932066453f815d00ee026c549805b151a079469c89c681af035c71884b70a92040a15ac23304722a2c54487170e39035606a8a8683972a3c6dd8a88827b066453f801b004201146aa80e9151e352413a8a868137066453f8115033229fc02b805b0052026c1bc839d072e0e441cf8a99152a2a5c54e816500f6033c2e78645027a0c4418b833115222a6c28a83ae827b026c1ce8a99033229fc1bc816507222a5c067805b072e2a5403d80570b9e19142e68665073e2a74055801509320c2403889c715360cac28a83b1087213da04dc02901360c32001c4050006072a04dc3170332))))) (q (q (q (ReplayFast.packedGroup 6 0x19c0108d651525001e0cc8a7f151e058c01f89c700aa001406080010cda16d40048a91000e00bc01a8a85034a001405480a5014600fc4e3801b03b212640168e9d056e2a5454986ad1535001e0cc8a7f151e058c01f89c700aa001406080010cda16d400d80450f062a0c00f80d880032a3c0cc8a7f000a029400d807900f6001c5448a9500022a140d386d5152200242da8d0105d21be45434009800a00fc4e3801b008a015c06c801c8003090c01f81b503e600140118a8301b2039c01f89c700f22a2400480010486030464384991536146c195806b0b6a16ec31486330bfa19f4066824b09b22a7429684f719fe1c2a011c03f138e0664376401f807e271c00280c1031601aa006c19914fe05e4002c01f15260014006839d02c22a62006c01f152600fc4e38005033229fc0b18a8f004601140ae8a8100fe018c0b28a99195e03e2002c051152e008c00f8a93001a0014543821d007e271c38b8059152200dc193856d0d1601ec158405980b62a240408023003e2a4c031800d000a2a1c10e803f138e1c5c02a8045056e01642e4807b152a0e5c05f823b153a019424c868b062e32d2032c005150e06e42714059803e2a4c02c830d00b2008c00f8a93001a00145438717072e2a5403d8311093201dc2fa8a8e80b7014454b8023003e2a4c0068005150e087401f89c70e2e01540228079033e1c746ed85c9093217cc33285b900ae2a4415b80590cbe38741878a95153a02f426d85190142081427a8291053a2a3a02cc03f138e014454b85b900ae2a4400f83311525015e01b83270eb50146011801f1526018c0068005150e087401f89c70e2e0154022839100a22a6c00580bf04762a2403c80570b921c742dc84991b121144548405780a2007c54980630722011454d800b017e090402b8a8e80a3016400f8a93011e014454a8a9d003e2a4c1c8804500c6016404d805b1b762a2426d8005150e067c011800d043a006c2f585e70bda340c31a8617040a13cc28983cd06ba0d2420b812f00c9026e0288a9500f6007c54983910046018c0068005150e087438b804501361c7403b81ca8137007c5498059011f12645af4077804600340028a87043a1c5c00d804502ae18b202dca8f072201140b3815915322a0c6b88ca908ce16c422a4059803e0ccc5494051803e2a4c3c08005179e007c3924023833229fc1bc801f1526018c01f89c7008a1df454e802315320dfc1c28a97152a0ccc683865f024613f46b18a8280471df454e819914fe027c00f8a93001a1c5c01f89e51522008c54b833301a20ecc6e64023807e271c04f801f152600340028a8706f60c9c54a80d70f01007e00d80450046027c08c801e804700fc4e3800d0e2e0014543821d0eba057c54d401f801a0014543821d007e271c38b8a7f003e126454d815f07122a640688023143a2a5a00fca7f001a0014543821d0e2e007c54e84a30716138c08a862c803f29fc0118a97001a0014543821d007e271c121804515360e5424f832309c61ab43528a9515320344233801f151217ac68085b51b122a4419c836b0795007e5bf8659003e1d346798e5e804700340028a87043a00fc4e3871706420df43ae8656800b0034121803f138e001411f8a9d00a22a5c01186f11525008e02c8005047e2a740068051152e08f454782371512086438b803f138e2a6c195805b03ae2a1432f802280b3001411f8a9d001a014454b8519070208dc5448079047a2a3c10c80af00c21c5c01f89c70036011418b805b150a06943a08a931536016454c808f0932046453f816301d9016601f89c700aa006c0b382270cda00bc320805880b701e402a8035041e067403585b50b7634742fe82031a0a01dc123828f09d619b2028c005046e2a2411f8a9d001a1c5c01f89c71536145c37c8a85198201dc26d85fb152a16e44fa8d891521008e0d2800d007e271c0028237151208fc54e8219017a02bc030801b152a136c02d8d891522014401682b715260c8c24d81d7120d00160308045000a2a5c6838a950136008c549409b800a2a5c03080450722026a011c005152e0184022802315320e4c04dc4f1017d008e0028a9700c22a6c006803f138e011400580bf072a2a7424d822102c21ab2002c061001a090c0228a9b001602fc01181011526001409b4023807e271c54d800d0e2e006c022809b152612cc1ce8397153a2a6454a81d50232008c07d409b89320de401f89c70656003428d8045000a2a741d0839b15322a546a18d0d0c861d1c34f8459032a2a0a03bc21b0e71008e0b28a7e801b0034545402186421d6a006c00d153500763c18a82801b0eb4006800b008a127424f8a9d152608d468b400d807e271c00e805f00c2018c53f8077150e2a4c19180210e0e09d45478a8d03ce2a1401a806b0b6a00340118a9c80430074010806300c212ec549805f14fe008e3628e2e804300fc4e38061150e018c549807700360114547822902be0df43c18a971a322a0a00ec021153a002c01f89c7008a035400e8a87097608ac0118d4b017e2a2404d823300f217ac54785e9019e066453f816304ea1df41fe40cf807e271c1948a9113ca1df45ba8a98803b03540108a9d001600fc4e380451a92007454981db150a01dc0b7401d86f208c4005801b008a1a3c1858309152e033c017801d1975033e01f89c70462) (ReplayFast.packedGroup 6 0x34ac4ec86dd0302040459986ff038f09d413e415d852604da0a6cd370e31031e00e80b501660294030805f00ba380c15180c7081a049c2d081c7032a0624080813704ea2cca063c0b50166380c151801d1c06018c03080110dfe1d54149815d0b0215bc5bc874c816f27b418e8b38803b02dc00e80b5014a018402e81fc816f05340da872b018e1cdc0a6806100c612ec39d89dd0e8602dc00e805d03ee070429286fb0e6a0d0423882c90e2a122c14b8670829b007424440c7818e0074030805d03ea0a94031806102990a9605b84c30549031e37d80b7003a018402e80c7098607d4152c1c10e69031e00e80b50166018c02f82a50546165406342a5803a0576030805f178102de395873f003a10341ee8580803b1cac00e8743016e1cf44ee8737054a159c0ae81270556101c39f872f0aee1aa43248e070db5057600e8743016e1cf44ee873702ba1cac031805d05621cd423782b315b20d02159c2b10e6a02dc39e8c8b0d6219ac2ae82a5003a1d0c030805d0746325c22e81b5086207cc2928b3f0b390ac63958c8b0d5219241598ca2854b02dc39e801d0e861cac4ee87370562049c152840b0e7e130c39a82b585ca328a158c0b70e7a00743a189dd0e6e1cac031805d07820aac1a0873f09861cd46328e1f0a4e0acc396854908da384c272864d0e761a1426f83450e62111421342a582ba11642ba8410816f02dc0aec27f0e7d02de31f8737003a1d0c2b880b700c6018402e84bb1c5612f4272873508da157464b8e3b02b902de0318061099a38ac39a401d854a0074155873f0ab215ec3538c8d05620074155873f056a1cdc00e85130b0a02dc05a850d1d710ad62898585016e02d402f849909da131c28782b507fe2e0215ac06318f10ace16482e519961cba158cc770b12139475c8736803b1cf4152801d05571034395401d8e560f04031805d0e7e101c1a0801d0e5d0a9609384390b42100a150c5530e25064e0c98a7b054231ca14dc13b18bd064e2f0819314e9051e62f8c5709b6305a063cc43187a0ffc5b340898112031a0a2c1450292051c58841458002051456442999166133c445414b9c9626546a789a6827b01fc63040898112052c0a28aac807b0d9401e8319056604f45b582d4852b0d141f4428f8aa615544a4428598ba0fe2140c3e707ca00b2139c87711ce0a34459424d878e14aa125c2ff012109267488a7c83ff07fc526424782e610d210fc8eb123a0b444944205843e08143e34241887e25e211ecc89191e334a0a6cc450d062fc209dc14d027508ee1de852f06e6036c0264239857a318a11bc5470a9612e2026c373009a0dba119c46b046302ac05d818c845713142378b248453158c2c642278f8a0a343de4225825a0a3430482068447108c446401380262bba10ac12d042905b60b680a08443377c373421f8f6e081610287d1052e1ee210ec7eb099e1fda10dc4d313c508664db8cda842b35b46924207851a0a1a102c291051a1efa101ce390cd2155416683a505fa11840a5836883c72c4c0948b3c83a307445d485171799074628d85151759073e6178c1d0a3230d20e6c56109de0aaa0e5c1730141070e58d8baf023e2d720dcc78b07f1059e0b388d503021f8a0c2c985030a1fda0d4ce13084d069e31b863881ff03fc0a041a5852e349a0cdc96512e506662b18e2083270c7c139418b869e242a002c0e9000905e619f842e80eb01d43c740dd81ba0db20bbc5551bf5050e15b814282df175c0fb4167830606243e5416588721b020b1c28d02bd04c621c813082c3156c6cb415f84aa2f9a0abc15718d5057629c857682b3154c0284157998e12120aac2d307ae0424707414d829a268c27789a6829b13a427689a0827726944d584e7135104de1b88a4c825f10441e0841282332f0c2974085810a16a45524101973e2d240918a2e81f708f40ec40f9825a0604146814d0a620a1a076c12d050d039e47688f3059e2482072c3d70af9036623785670a81035e2b884470a06165a06ac2e3092d01161cc804481a304ec0a08175084d021604285a9168208545a740cf85860c32066c017004e0442060c23d1ae902fe0548d78817b15c42cd40a19a8a166a04fc22504522e7204ec28d052e230a04dc0a3015a064a047c1fb18f501ee270860f050901e65668363178901de12d811a80d70a346298619055901964b289888007000c2f2806509a2132c4c640658bca01944cc4067874e148a032c4810bca39fa006c00d09a2325202dc24d0a01016675981bd0c3a0b640e1405785da0fe2028c18119b5011615c835a807f07cc0da8486806f20ac40f83a9101d001e0038adb15a2083c56b403588722582017c963087225c2011c9b10bbd008614b8255022a379a00fc1fb15f10076164868680370ce41fc400d89a21232004c0dd0125001e0038c0b04262f62003c21504222f52002c2350a4a0942001c4bf166a141c48a4001833229fc01f89c7071a000400280e51516087c5478221153a066453f800315260ffc1528a988007000410d8a8904422a7410e83c3150d000600280a50002000c04e80d88007066453f803f01a1000600080050152011414e4001833229fc002803f138e00040aa8a8a80030014060803f138e01540cc8a7f151e058c00085c90bd219b42da80ab00122a440038a8704ea18b4001800d0932)) (q (ReplayFast.packedGroup 6 0xd621f8034856f0eec17082b719dd0c260fc81f704ae08fc29442e785ce0b5c0ce430583023832181c1fb17490ba604582e8843f0b3410f40618a860182123c445048d0c0673c846a848f091c2cd40ef81de2b1c533832514e10bf674a8a53064630ea175c43312d10ba6084800083b714a40ed82e88217095408542e98a4e0cbc25d41a99c0a229a030c549088a06a403042e3878e14ba16cc47708f204c216ac0bb074234fa160c00b092e124417881c6857f114470e85268083382c020809701320d041e2801909a90af666883bd1b4608ea15bc7811c7d0aae663848a848309044af428987f60e6413e42879b36277c1fd427d87be0f4a111c17f0a9d081e0538e60835f0f7c2a7417b87ca0f9c1aa85c1085504c60878130829f1e041a04131821a00b2095c1811b8d01ae0a7806b11f6014c48185531232222c4258565026101ae0a7890300d6014c48c88c11116154c42587d9042a05ec47b812b11e905ee2a982970aca371c35f8d1302fa33542188dff11de332a0a7cca100a63684426412b8d720a5c6468d1b19c610c4143812b07f502760a7883b029e027443d414f84460a34211884c821707ec0854135835e0832011c08b0045014e71e8052826738440bd85b082170d141ed812d0c221082083c9e50975032e1a2865a80a7014c06588fb1182222c140884a819737d402980cb108d02960a7842080a7041c09a810b04fa222c052880900a6212a065c8bb120623e444381891a6d014e103855304aa11642c288bd08e2032c0fd874507b60a2427288b70c1a014c30281330b3909f63ec8df50fad04ce145815e820304b420f40a5825604b405288f6818f2d942cc40b3830209f2052c3df0e6501ae06381010266052c05980a504aa0a3415584cd0fb220240c081fb048a01aa159c10300ae00b2158c36b055f09a41fc42ab971a24520bdc17b1cae0a72152ca2108d5031e0638553055623043ec82a500a10aae2ae8578854b222c460828d10950a8e6bd859c852b2aa45a2821316a10a16142829506c20d7c56f4295986e0d94570428595c630fc1b18c38840f0a3410382838c16057a140c28d031209f6325815e8267221c09988fe84f707547124133920222ec4238133100909d60fa827503e109de0fa82eb03e109d60708070820304044454123976a295c0918b6684e302ec28540db81b6025a008c011050904f6008813c847b0044140411980220462100c0111aa507f6008827a839300443b941c78022187202cc01100b106860088e9c833b00447494199802236520cac011163d061e00883b4805b0044016417f802231720bbc4450e663a14215416185a61f4a0aec64704aa168a0adc4710c9e09542b5869a82af095423881fb00f505366c1842a826b37d4083412780221a6453985b0821738f420941079bee240a039c12d00e61c8c14340cb84aa11c40fd80cb0511040644384cd1111032e344860c818f278c48140b39092133442540a5917e1334460408d846e12ec1ce80ce80c711c41a283d905a60a546d781770c9a0a0c672403b829200ea030c4450b2d017e5b8861f1cc901763f48da507f5014e45c8445118500ee01d8213033a02342e18200807f11cc252401d85a211bc0ab4011818e032c008827f0dc90046065803f0dc6004405980a5031a018c030805f19161a9c029801d1c6a1b62029c0cb19161aa4324801119ce1b7a00ec01d02fe061c36f83d70ace1554368806300c2017c02e80530216041c092811f13fa27c436c8303060206840e48cfc8197004405980a5031a007401f806300c2017c0c08eb70eca38cc08a8700802302cc052818d019600fc008801d00c6018402f805d0816101c09381010e0e1e7c2af811503122cc44f68b3919be04d421b85d08203032c2038127081602cc052818d00c6018402f81610e1a301c71a40cb818e004400e827f0dfe1d4436e8181029902d62a683f8807f031c01f80b504fe34aa05ac0c704fe00fc05a8df30f2502d60638e730c361b2c05a827f024e0184031803f0976139400e818903320abc3d789dd0d7902d601f840d080e1dac1eb83ef0dc900fe008806300c2017464586af0b5a12ec27280b502021d544ee85710e9e38b425e874b08da32942668243007d02d605a8b3f0ae238b44ee80cb080e049c72d801d031204d2065cc8b0d4e194435486490aba15d4031805d0822166c2188463088a0d04164815b0ec61d9c065876882b70f5c2bf8401022a1c0a05ac06100c612ec272801d016a056c11e82910ded056e6508710816b018403184bb09ca007464586b30c421a9c32886010aba126400880b50166017c02e8c9105461c4408a8be713f209dc5b4853f08020e242e882a88203018403184bb09ca004400e823d0dfd032e266863c818f07f4063801d016a02cc02f805d032a276413881c701961dbc38082a302b9032e3808c890d5e16b413a8bb1071210c4369805f00c201740808317082211ac1ff83a3078227dc599876916ce032c0bf86a502b6148213ac05f00ba322435386510abe0f542088445022a1d7c1ed840084e3031c0ca876b038f27645b181050b5506560fe80b3014a071c2038194838f07f4063801d00be101c0938189166609c402f812703122ccc02e8bb100c204040e3855d0af61ac433586d907fe33aa0fec0c7003a018402f805d0022) (q (ReplayFast.packedGroup 6 0x2522155c1a7070e0c5c1eb846f05560fb2230c8a511b20a344324235846a09421b2c36510b90d8e2a98362886316ac1c341f7897600140fb4425899613444a1437f91fa24041bf88471cee22ea1d4c94112b20ea4491441b94c631641908c54803b069c1c3809d062e10ac00e43b38d8e0eca14dc00305350d461a88431129106c66fb85b303610e861d08952876722a44cc88dd133a3a1c4c74387883620fc148829310650d8e2aa89bb07662512101c2590831039e0d182f30aa61a843428203032610045758c4f1d0239b41b180e7098223aa101c5530d7e19cc212865508e21fb44bd8387040624c21c8c555072226fa20cc1f9083207d2225cdf7027626944708cd310e108a6032844d182a08a474b41b1915221b44ca8255036100ce17983c919063124609803306a20ecc218c2cd05a224b21a8c2cf05a2248a156ce05132906c645481b11045090e22588148293019422689c117362c7457381490ff6364c3ef422186fa110c1a88a1a8137026c110417d88c233642b18d130d2a186c21884e50a5a11ac121817d055a1f3c75b88cc874b118423385631b4e0e943fa446792b23adc3fb446192ba3adc3fd445b8322116a0aac7f1104e24d40aa8950805f1134017445d91d2262466e87fa83a3074443b8dc711cd060e0c1818111ad116e2a9837b136d116666c8eb70c062264465816310b1115e1bd8bae8423305c611821115d10cd60d383350b6500860c8802088ab113414f8df70b66019461989c118962f84241819a87ab0a7c66b83d486330c646264453863e0c6c6244451832630d2227c11510ed05be05c842302dd112e4aa81b11135111e0d18df70b6604ec61a4285850a086e21c87da80430a7c6fb8446801b0a7c00685b303fd00362ae800d04360082223c5b3026d0f566f180b1015a0644229813707aa1bf43908ddd0e5111066f189e0887f0a7c0c8837b0352069c2108bbc884b154c21284cf0d42039c33a848a886f10dc0d3443b826e048e21581228873224c429892501f2231221bc42b197100be619802f186110d604e81a7062e10ac2378424886702a40ec442d853e064404e813688570c5c26281a6884b154c68544238172029c1284421974e146c5dd441f8fba226c40a8923127a0edc045812d153d0f661ec882a882f158c66c86cb1b4e300c21c8980806b26742748994805f00d4017440590521fd44ca895502aa24da1ecc93912b21fdc0aa8998869f095403dc1fb09de01ea175c5530aaa251a120c4e7069d066e1ec899c806b066c01a84c108720baa01ac035086625b20cdc19b098209020cdc03512f901960328433033504063fb887711662614080896e880720ac4d388b310ee256470289aa880323fc483890f0dc2244a1ffc88f109e24ac4058e05125d07fe0ff8b5c835306a441043fd90be227c4ba881b1bfa25e20d4c1a910d50e9e1d3890e8353266c4a381a913250fa641184cf10550f9e14c88a887b31fac4b388a9042a21b2193c3f71991078e0f18125824a295218ec3e707b20c741938c5087cf312452c8321188d0f965148a4b041e291a1f1c36f0cbe03ba094c1291409021608a80848043229c4cd802110d50f7623480ee87b3296c18c8a5e87a315cc0e443cd9a4620b21ccc8190ffa1ffc40f81010f69064e0c983988797164c2b943b1809e0be2019c955059a24da00cc02900320442018c033006200020c9c5bf076103be0778192875b0c8459d8b2285fb0bf41d64295905621dc08a8294878f02ac03843ad94ae31041908c3c805f0eb401743c58a960b1a1e1c11510d90ede08a885a876b34243f4859a8767225c0fd88108763242448b43af83f62052017c987087e00ba1d6c433005d0e9e48b88f3109222247028806874b3adc4aa43a1929a1b844ab42ef8d723234602886112f62284177898287371554350867505a2121429d8de087331424489439797160d6c65982311bfd0e4e1ef8393057210b2170c2e11b3508fe11f859885df0a5c63142dd84b6096424a82dd05de00b21c9c3df1d1a0fea1c1c18107050e4648d83a9127d0e3616f819c8717216442b88331d0e21721c4c99313162c844cb4387929a247c11588f0811f200446588c9011e21fa104c11b023a009c05c820881ab070406a4385823a1fa40b5846a8083199c02042d982d2080201cc79900720b645ff43838f9a06243f2403f90d6219c01f886886f70dec0c08d7711a5091e2a3824687030ef41bb437f80a62412147c551051d0df61f085ae80ab01546dc40d98aa6036201fc567007d0dee3e481890fc10d5662a8a63063a3132144c27d06aa02ec6d48288848f15341238732850f02ec14342238ae2088a1bcc54d07c60f840cc826e836707f40d942e185c210521b0c36110b10dc63e187f30f761ecc00f87f886db20744bf8863130e007c451422383fa088a117c54d0b5e08ba1b4c3df088a1ccc0e5859a845f09640988057033907c62a88cd90d5232fc57f85370abe21741f787be83ab1114756816d82da166a037c1d503e207d40d9822f00de09421b2c957113a233c593881686c3254c4ad8813003e22621afc25102dd0d7630183db0d390d4e0148354869f13a44c8434b8a8a1524379434985ca125a19ac4c3062d0cce5268baf024a2c6a18bc62b0dad0c3e1db84ff0a590c2e22585d8801f2bf4557800f1709) (ReplayFast.packedGroup 6 0xddc0888431005e03960798e5f07a5038e2d9829f028e04740b58332806737dc2d9800d194600cc203828f01c3336436583a480670a7c0198446815737dc2d98c8519b2160c1d786cb0c26374c01b406f870e0cd407285b28067328c0198df7016216cc0d48403051e160c3098417006f37dc4168df7135222d44748b2710f100ce6fb85b3001a328c136829f00de0a3c1568cd90b061b2c30980330b4e0cfc0668377185e0834161803707520b4c10940339bee16cc14f81f903ea3a8421181d701d2094405580331b5a08a4103814c80df37dc2d980b1001a328c1368263053e043c08683f3032203c422d81fd00de04c418382c70686008419f8c33185e030c22e84e50a2a391c0c281d080670d041e781f8801b00cc04e800d053e0882019c00d01c209b40e081bf03be00cc17982f900520ae41fa829f023607fc2d3833b06e500ce00680e10382077c01983f5053e090418c80e3042909066b88b5f04660c4a10ac00d01c2070401981df07ea06fc14f83190012118c0b38da5023603f408e84290052361451040e381c637220efc0e1038200340198409039f068c6fb829f078d03860e783910066073c0708705081205e600c83b081c3073c1c88033039e102410a85a702f2345407081de842b003401981cf0812033420c41df9a2a010c235811100e203dc1e98e78839f003414f844682e30bc41c6400d98da00346f9806a81071394061400d98da104c04181bf037609b40198c6d016200440068bfb1b92077c19d810788d6361c083400d806631b4041826d1bee16cc14f800d08d20cca006cc6d010609b46fb85b3053e003402e81fe801b00cc63680b1010609b40dd81c1037e09841bc8171002200343c58373009a1b24180400d84da06fc0dd8011059207040da811b001905c60088df70b660a7c4fa82b903420a1c022805d056604e40b8846b1a3e07fa022c2b913ea0114119835a816337dc05780b108e5020e6368083082503861bb846b0032397a041c03318da038404181cf008e0fdc137854d04b6110c65e833b060201c20e7cdf70b660a7c1fb819384de096c08d81fe810732041fb808304de08bc14340e1806631b407080b5021e09f40c980711a2a11da05ac0b504dd064e6fb85b3053e041408780f104fa059c6fb836f01320a12070c03318da37dc2d9829f010632d40c980e103530de41fc40e18f0a169c6fb85b3053e043c242842f00e2361c4f780e1039e0a520c9c31d071e059c6d2811b0fd203f401486cc82cf11a409b416581d207e2073c55309a20a6426789ab10ee08544b74067925a1fac4cc882311ba0604122806681a3034414b829310f903464188291107900fe069827480670a7c12181b504da06ec0e081bf00663794106816518da03440738363007e059c6cf808e807f0a7c1b181a303520dfc3508cd90cf61b2c61a8241007e0e2446d416781ce1a8466c808f0cea1b2c1688581074e064c2ab8a4f0b162432068c37d00220c4416480d102cd08860d1845082cf0a7c0c88457053e116c35086750916370c237899f02ce0bbc2004165848607040dd820d1bee06d414f806b0b6605941b18403055a1a8426782210cea37b41b04165848607040dd80331bca06fc13681b500220b246fb85b300d608844cc899d12ee158c1d581648443154c65c8149029506c645481fb104505266d581b081cf02740d3838705a210da068c205013a069c18b842b0caa19dc0c8863105fe0cb45788da5023a024405380928067090c0df81c1037609b40da829f0792012c1068033034610d406882f305d6039c0d4837f07fa0d941d583ff059a3122068c243036a070413681bb037e012c019843501a2004c17b878b02fe088414f802e81a3068c6fb83f9002215142c08466806708346fb829f18da01ac2d98033013605fc008828705ee1e2c06882210291090e1938de505b609bc2a582dd05b609bc12983271bca08bc12181a30a8e37dc14f801d0b020a6a121cdf718da3204035828f08060ab42d984cf0736090a1fac1a70856120216dc40f078a0c9c14f8039021e064407882db090e04da16dc5a7085e01c42428373014e02ac10382db07ea36a43664487813a03c40c88122890b169c217837689030e6c1c343c78b660a6a1e2cc6d082903a6722825101d20dda193c4150722103c20a8c6d03460a7c24084510902105463683c9053e0c9c1e3802b07890f1e1938481021e105463683c9053e0c6420c83c70625120620a8705013a31b421581a7062e043c17f8e730cf2159c23784a7038a09d21c8ce6704dd0bae2a9839105d50f161888318850f39343a48287143500ce019840285870f14449409587820b0c1a082bb01290b0e1618cbb1cdd02de05b8b3688ef10bc1804213981a2f741098ae4879b21140428802818716cc0d88695018626a2108c211079a316a23acd87046911ce2868466828f0a7c0ff40818016020c040829f0f4e16cc0a3446781020a7c3d386f50e4e1ec43d585b31831114e498880d112221447028934878b2314429880f164e24da1d7c8ad104a26844d28e0510e10e8674588b4871725541d7889a86cb225c4a58945183220421b0c2d112a9023e1d086a119b2160c34286cb0c26023c1b083651cd20e2a192c54d07890c6618c8453188e0c94628431998aa0c6462c42ad915226744368823055a)))) (q (q (ReplayFast.packedGroup 6 0x35bc1a58395096d00f604080c31bee003413f80d301ca0fdc14f85b301d2079c0ee8e9f01ce106c25d80c51d56361c02e818d007903a6072800d010209fc6fb80d3053e16cc073841b02960f9c1f481fb01d2045c609832b147903a60f984bb1b0e0b5469840e793ca08cc6c640e5801a09fc6fb80d30102030c07780e302860c341ce823281c709a400640d3922a1f6446089191096244427483ea81a30844062c21d07d216cc14f80e71332066c46e82451379030e006827f082502ae0f98005097501ce45987f710ee2564039896e813b25244b388a90fd6176c46e4035806a266204dc54508f5020e0f1812913d10206006827f082900f6012814b07ce0fa40fd8b15174a047c5a9402594c604945de40219b9a2d7c293401d9d5206a2006c00d004a0084037803d003a0eec6798527049e02aa00ec01d004200940068083081e00cc04080c481070034010806f007a0074012829f06fa020c2048033057e064418480c50d56027404d40ab9b46013204ec205013a0c5c0918da50495020e00e800d004201bc01e82ed06fa009420a8def0ae60de40ce808280df0704248854b04dd00f601e801d0042030c6ad806f081a064408d8095867a2782037c01d0186356c006803d00420094037833d018a06ec0df82610ae60252037c0c3051e00746ad800d004a01bc19d852709ca02aa037c191003a00840128441018a06ec03740c5840609ba061c03d003a0cf4012803d081600842b98407003a0b5c1ea82e706f2020e137854f037611fa01ec01d004a0034019803d05e60bd40e08418807b0034012801d0066008401e878b0106102408d819113c1020e00e800d004a00f40098033172210643c5806f84c20f4201ec1c11d4a00f2027cdf70b6500be0e4826e803b0084012800d003a013c2c0854704de01bc19f802e80df149c0378e70805f0a7c010800d003a009403b804f081a00bc2c08ca30a8e09bc0da8083013706441994083840a0e1c0d3810905560b4c0688461112a215414088c680ef0eec6798377049e169c3558093002e1062027c29f004a00840068ca3003a00bc02784111ba20f0403783411ce201b41378c33001606746d1832480df0e7c697404f840a0e1c084806e805f0074205804e803b00346518021004a00bc2c085450a8e0fe4137840f0482007403f8077077a0ddc3558c6680ef0a7c025807680ff37240f482e280ef30cc03b8c2900fe07fc6d2838508d22ad203fc7d502c21f5a03bc07714b20c8c623407786520c6c52d402f801a0094027840f00d600bc1de83770b4e0f8a017c06b005e0a7c03b8c2906a21094265821e80ef01ac017829f189a01ac0f88350805f10ac1c381a705a200ba027c021053e06a46fb807f00fa028c05685b30dce063455a4021804209b40278025029a0fdc010404f8042013c1368025001a00f41fb8178807f2e4420c403d837a1bac0388418805f0c5c2d980c5034d0086136800d092e0084017803d081a01da01ec26d001a00f402186eb00e100f61368021019a009420c402f8042033400c826d001a125c012829f081e10642d3806d022211fc07a8557066e0cfc2938d2d06ee13940ec80e91866116c617802f0f0e181c3b08154805f06441bd8bb715862e845dc849f00790086136800d004a043c0108407081215cc375827500e210641f981aa80430434136800d092e00bc08d840b004100be006826d0dd60644087810d092e009414f8071023610ec2164025801a009401f802f18da37cc03bcdf7051e16cc1e0817c807f00bc636803f059237dc03b81b503820a3c15681491b3e255203bc29f010637dc63685b3032201dc1374083807e31b40178025001a09b402780191be61bac17d828f077601346fc8df70686020a01fc19118da00bc012800d053e328c147803f1bee16cc15681c30d7e160c6d286730c26026c13781b5037e030c1dd8cf30d560dda061cdf701320b0c55a87f50c461f7204dc191053e31b401f8df70b6601de03b81c2807f00bc636800d19460094136803f0b4e01b40888af301ee00640728454807f37dc2d98191053e03c409b402f804a31b4006829f083a37dc2d9840708b600bc22e869509ca0ce4293402f98da37dc2d9829f005e0034012841d18da09b40788021804237dc14f85b308b6115413e8343067e375c0614025804a00fa040c1c1037e0bcc17c82b9047500fe6368412804b31b40068df70b660a7c01283f7006631b40c981c104c2076c03584fb07e2363406981f705f900961e28c6d001a37dc2d9829f194601ac01f81a9016a0094051800b010219746e48354807f098c136810f01e21bac038816707e600fc2934033808e0cec70c8070805f026c0d4400d801a0a7c019840d088e00340178033067a10346fb814704da038a0a3c40d1bee16cc058829f03ea07e40eb8423194e061c23587e9026d00ce017800d006631b419e8147081631b4136814d819a023e19e841880671044017800d053e0b946fb85b308b633642c1845d0d96184c20b836d10ee0694459402f801a0a7c6518033081a31b4205802f036a09b4074845b028e169c19f81e906ee10fc04786a10b06367c16984530cea184c527845906e1051e0c8816f023a2782074c2051d6e0e1a017c00d194600cc20585810a8e15142068c6d053e09bc0828019019a10642d3806d067e) (ReplayFast.packedGroup 6 0x286c2a283f908d2065c232801317221e2c297819503b20504070803b00d3131445689a112d621c44998b55104900ee01a841b049201a40908b4715562d5c01d8b2e80b309a402c40618302031a02cc1c1012e124423c801f00b607642a183b504fe039c24884970822150c2a5854900c201ec08180ef01f2020c0058059082503e619e803281df05b42248cad031a028c08c40e78922150c2a58549092e3a941a48033082a07cc030824f00f6040c0e382c1015a0634041409784d237dc13f8017012e039c07a80ef051e03dc0c080b281ef1ed43fa87ef0a3e1faa077c7f703020f62073c27f012e104400f80e7012e005c07740f590061f3c46282e9119903be00f81c1092e0b246fb827f0922150c030807b1cb2107a073c7e91a1204742ce80b904e1025e134809681bb1fac46e886d12ce03e445440d38aa602cc73981810c06031e3de81630f89025e00f80c7012e034c06dcd9b088a101c07340d384fe031c04b80d3080e000a069c01f012e031c6fb827f01a603a42038052812f031c13f8df70322025c6cd841500ba0cf4041809981a2036c023409784fe37dc00b8097020209fc6fb809901b7154c26080c311c1026646e837b01b9025e0c88097015624e441587f7030a022c56640978322154c1bd89b8802f012c06d85a7012e02640f980a9002e0762040c08119b202cc1458693054e37c2069c27f1bee038c46e40c7803e070424b80d30a8e031c0b840d38382125c17282f105be007c13f81bd092215242a183b5082a01840698103005a031e0578a73018d032e47288c5004a235c06588d081d3154c2c186a10c2619d41618b25045611c44d0403d91ce237401e88e081cf0a1c2ec40858f7a02143da40e5993233c42cc40e38fd6060406e40e1925a259c454886d132a2d5441140dd92ce1fac454822510d9011e02388dc81a704fc0b481750549031606288b2810314f40408cda815733640558653108a234466688d68157160c66c86210ca602ac3fe8819199a207a068c8b311ce031643b82811309030e02880b2810f1fdc459808711cd01ce13980728167160c66d862116e21ffc14687fc8163200c3ff87fd0f6a03e440c40ab80a22dc2023c04712ed026e41282a11045021e43b80f912dd01ee09f817302ea166a036ce5d040101961dd8cf3049e0132027c48502c900de1ef81af006e0b141e9403799ae06bc6cd8ccf0391007e006827f003e00dc0e08df70b66124423681bd1be6125c14f820d009e0af4705806500da20b43fd8e971276022c56a406d80da01ec3de887510e206040e6407b810e095405987f500f61fba043c7fd01661ed2036c8390f8a0e841f540659bee16cc40188e111ca2114474834f1109013e006827f006e06f41068df70b660a7c0c8804f043201460c481810fcd013e0c8880311ca22140128302806f003401b827f009d00de01b800d04fe37dc028886d02b21ef2028c037001a09fc6fb805101661fd43da80650fd50146454855300a100de006827f1bee211444288e9050600da032c5530dd1017e14087fe808f21b414088a8806b2ac44f4402583061f3a00fc00d04fe37dc01289a711ce26ac45988771056007c306860502c50096012800d04fe011c02f82b5006a37dc09d85b300da021c03282451c86318a02fcdf7001a09fc01281c1008e16cc24982e5006a01b402f8563010e39d467040878ffa20542b285550c0d017e2748829010e2552023c00d04fe026c6fb85b3006a01b40328c630d9e188402f82a909920914023409b9be60092036cdf711ca211401b84e90aca2f1a032cdf710e2112c41282931ce9017e42583050fb1011e41287b509da011a012c00d04fe00946fb81a302760a7c2d989c300be268c64989aa80bf00946fb800d04fe04ec14f85b30346019402f8df70b6604ec0d1829f13861b1c22540659bee16cc09d81a3053e270c1d9405f8982317a023c04700be1ff2023c293008d017e0c0805e807b239428f8802804b00341338024806f37dc47288451006007c44240359bee20b445a89ab11d221e474b8112804b003413f8df70b660a7c01a8553007a01b40f081e5022e00dc203819104d201941ef82e11b36017400d8e0b004a0f34061818519b501960328399089a3054610820f17c100de0e28036810306043da40379bee16cc01a85530806020466c85830c061b2c309803701360fbc3fa87b50f7a1f3c59387c4813714dc29f8da704f221d2036c00d04fe00d401e806d0136003413f8df70b6607cc23a84bb066203143d480aa80db003413f8035007a01b404dc337097613946fb85b3006a154c04d406d801a09fc058806d1bee16cc0f98ea108ea12ec0628307021a043c0d98130818b154c6fb80e080db08dc1a38d87060e08d40ce806d03e500d66fb803501ca2664411886d133a237473a8cd28187108406184210a36123a04dc09b0d2a21e2061caf514bd01463e28051110902ae25c84bb0a8a0cc41fc409b99b21a54301815f116902064ae87dd10b604ac466403d801a09fc01e81ce808f060411c403d801a020401e81e50136011c19d807101be041a04dc00d007a038c13f81e50826026c1fc403d807a031406e89f5001a09fc6fb80d30186020419784630bb20a7c2d982670156078408b80d0818b00f400680c3018a0aba072cdc511b903162a2854907c2)) (q (ReplayFast.packedGroup 6 0x37dc0018407001d000e0008415000611141ef85d9069a00141588eac800b02fc28582a28007000420a8241001a000c0298df70012001c04380b1048a09a458c81ed006a0efc23180051afe1672003cdf7001a014c00480070001002646e884511c2221446885530ad211bc08a82ff04aa1b0a003c007134622cc4cc887712de11bc0b1856b04aa154c1ae4007820a000c00381ed084614cc08e8082800f1054120800300a6001c2a280e30aa60202003c10507f2015c164809b048a001c3c28cbd16b6047c5d5400783e6321c12283e5000e30941908009184d0036000803901aa104a005c7cf02122332000c00b0002003200ac8dd132a22a4436818f104500460d88994800338f40008411002200040c88df701e2041420a8015008200dc0108028802b37dc0008013882a0ad4007c00f007900060088001001611146f580f3002600640cc8042802711140058289080e043c1fd802b1b5202e40ec826d04e9004671e8001002610446fb800b07be335c6cd801105920e4c20a81b5037607040df806300360b5c016852f027201b2009c00b0002091c00a8deb04de3ab40dd81c1037e036c11e84130e660cfc7514001802600040058e031bee04140658b8f004602c2009c001002638f46fb805b01ce3adc04c401380160004701800b032237dc02d802901ce014401d808b0022012c560401184de096405a808f0829003e02380d3018900060058e031bee00440378001020a027402d80b10436009c04b40019bee01bc008800100e6104c020800e8003016c04b828f01ee1a8c000818102121774704401180220414037840700a637dc204805b0162037410d82cf002606d4034866f0cee18042ee80c703020542009cdf700220414037800b0812019c06e840700a6086c16780b101e2016c5c7810f002e03940098d1507ee01c402c824f0109004e20484070026014a00bc40700a61024009842f1a2a01c4235824f0b220932009c10504360374203801704620d5c01f8469050900462038df70016102402d805f009600442a380ff076a00cc4f081e91b9202a4053829d0386163c113401180be06fc0dd806f00161024033807f00260fe4008854500661102009c00b00fe06ec6fb878b002600bc08d89e11c9a0b2474f81b5017e11a412b8527079603842a9807480bf002c13780b50a8e096402f4067881201bc6fb840700a6000c074806680f309bc05a854704b2023c02fc05f04ed01be052800b00de00641ac81051bee1c1402d80f100f21a8c35c864f1a3602441eb83ed0592328a052c1c1001601bc1fb84968087033422280f30222010c20c402181ce008401d409f99b602cc139409990b6226c1408940812f216c49e894f1292226c04883db04aa184c06c409190b6255440a8b271135022667388cc80f3155449e8955076e248c1a289b480eb32dc034c48b1b8611bc4d04063808e026465c405f83b203ec11f400b84d2002a01bc19110061f3c4228037118901660c08ac5166e022c741405580762312018c1910062200c3e78845006f00940458e488063039c028802901162b345628483157500a63fe805f103d009e1eb82d307da191c30080c70302383a011c21b0322039c010c0510045005e2a982cf002e1ef43fa87ef0f8a1f7c2b48471098a09541ed8bde802f060404583f71589002e6fb827f00b2025c00b801f0016003c2088015025e3ab200ac445046205ec0bb842706a61702007c0010fea003c3ee400181ea06040008405127a2054491889b07b60d14096808b0149003e00087bd0fde1f6c3f587c50fbe15a4031400182120004058808b0871002e6fb827f00b2025c28980170042064402385530016369410487e91a12047408d80fd1bc60fec03a80b90176054c013802901d6016c0ec831500a200ec073800f01222ad404f8015036a07ac0f389db019200c457b86bf0ce600dc16782cb0e3e01540cf8216806f12346e1849f1341005600a802707f637dc0238191011200443c5833d00360e644ed808b036e2b34564822d1595002e6fb827f00b200840238191012e005c00f8079037606fc0f581e704be020c005817f00d200dc20a830f0036286c29685910bb101a60c8805b00a200ec03480e680f309fc00f80791b36335c20a83390a5e39741008a1b061501e66fb827f00b6039c01d80510322007c03c83f90a8a01ec1cc808901162b342418ac480f337dc13f805b01ce00ec028819100f21052073c7bd0f8a0a043f34079867a01a61cc808b000227340908aa08077249c449828110a5008602c8021023603f420381b8804337dc13f8059003e036c02d8017004206ec0df81eb080e014c034808300160044120878b028200ea034c01f00b2025c06d8df704fe016c01081eb080e014c74f825f03ba079c0dd823114360c4c1ee80130f1601e40e484690a5a164c03480e080f307ac00f805308d2119401a824902420eb45be405b90061f3c42288c5110a234408588e48043016404b801f04fe37dc010403b81ce0604048831f0646276c19d8145172500ce232816c8043005c02d84070416014c010803b006601e4073c7ef098a1faa03cc40700a6060403c83f90a8a01ec048831b08bd01e607c878b0282024419189da8067005c04181ed006614bc00380850746203c4128823030201e41b3403b8042014c105823101de) (q (ReplayFast.packedGroup 5 0x1e000801f0ae20ed40038df3080e01ac1b4807b1bee039400580030022154c2c18613001e133c00682c9003a041405880090f9e211444288d111ca04b45944015800207f42b882230a9e06ec13d401180220f0c4d98014801b154c2c18e37035a239445881630d75001e6fb8001003e0014005800c800b37cc000400384ba000400f8127000637dc00281c104d6011c2a9801300320b8400340059bee000c00f8001000a011c2a980170036062c01080078d7e001c66a802680430f7c1708cd708fa04c200dcdf70006001400cc0d1008e154c00388c511ae00945b940179bee000c0028013808e005c0684003803e000400582670005002e2b88e110b6213e422480c1053a02341e08ea68007000400f85710026000c1b48e7d03a9000e6fb800500320a3c001809d07ae00244228885001623940ad8088803309a40098019003e00042b8803301ae101c067800500d637dc1da837d06b60dd41b785a70746118c05e8cf50516139401180e300420874267801a8047200c46e8845110a055c472402181c6154c6f487f70037113c0c080b68033007c000857100f60ed406b82bb07ee01141f8847d056601f40568373087a0282009cdf70002007c002800d81ae15c4006844502ee072c05e400d801a016a002cc810003000413f8e03003d000e44d885b119a20544ac838b0225000600f8003082200140018001056e1052001c005000600041de8def0026006c0ea8ead0826151411880188037104c03b804500c9004e002800300020ef46f78013088a3ab41fd80bf046205a409e820101be0c22009c001002609b41fb8381072e00ac01040139bde0ef4117801d04de06ec01180a7008a0132007c7f7116609cc43b80ed12dd001600284111bee004c002cdf700360004002800e804f002c04440218b4e391402481ef0866024a002c003000200840dd8407004e00a40c5844507be04c42ec834d07f20dac0028eac804f00840dd80010006009c014826d00470de411780228053028c0578dc906bd009e0538dc902dd008e1be811d027e0aca010c003080e01e4087827500020fdc242804f03a6106200dc00101aa070401c84128007099c00140178aa602aa006c0e30aa60022001c00d000600046fb8411001e33441de8def09fe005c0ea8ead0826151400cccf305b21cca00bc3bd165a104c2d38065008a053a007c00f088a104c1dc8ead04620012007c28f013a002442288e1110a23341eb800b011215a4237815c8013027c35c860100c1001e04f80c30705000e001800104d20adc20a8cd1077a001c2228ead07f605a42998c66800f13fc15b841506fa0d6c11d4003801a) (ReplayFast.packedGroup 2 0x231b400f8003000e1042001c0030012001c005800907be00042b881351bee335c0028007008e043408780f104fa005412c8265033a06840c58055171e00c2005c1911b36105402e80948013007c0038001026637dc00380050025001e000801f1bee002c6f98007051e1a8c3278009004d))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20282 : (runProg 6 (evenMask 217) (s20282,get4 s20282 0) p20282).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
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
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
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
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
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
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5961 := (m.poolC false [3, 10] [57] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6185 := (m.poolC false [10, 20] [57] 0 0 (by decide))
  have Z6209 := (m.poolC false [10, 36] [57] 0 0 (by decide))
  have Z6313 := (m.poolC false [15, 30] [57] 0 0 (by decide))
  have Z6341 := (m.poolC false [15, 51] [57] 0 0 (by decide))
  have Z6457 := (m.poolC false [20, 30] [57] 0 0 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6581 := (m.poolC false [30, 39] [57] 0 0 (by decide))
  have Z6589 := (m.poolC false [30, 46] [57] 0 0 (by decide))
  have Z6597 := (m.poolC false [30, 54] [57] 0 0 (by decide))
  have Z6661 := (m.poolC false [36, 46] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h30 h43 h46 h54 h61 h64 h76 h84 h90 h91 h94 h107 h108 h110 h116 h117 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u44 := (R u108 Z2242 108)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u93 := (R u126 (R u94 (R u90 Z1533 90) 94) 126)
  have u96 := (R u126 (R u94 (R u90 Z1539 90) 94) 126)
  have u86 := (R u126 (R u94 (R u90 Z1544 90) 94) 126)
  have u78 := (R u126 (R u94 (R u90 Z1545 90) 94) 126)
  have good : Claims4 f s20282 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z5237 u86 86) u96 96),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1044,Z6759,Z1044,Z1044⟩,⟨(R (R u43 Z2212 43) u44 44),Z7622,(R (R u43 Z2212 43) u44 44),(R (R u43 Z2212 43) u44 44)⟩,Z3572⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z5515 u93 93) u96 96),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1461,Z6885,Z1461,Z1461⟩,⟨Z2560,(R Z7852 u116 116),Z2560,Z2560⟩,Z3801⟩,⟨⟨(R u65 Z431 65),Z5695,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u43 Z1779 43),Z7061,(R u43 Z1779 43),(R u43 Z1779 43)⟩,Z2860,(R Z4330 u91 91)⟩,⟨⟨(R u12 Z770 12),(R Z5848 u117 117),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨(R u7 Z1987 7),(R Z7292 u116 116),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R (R (R Z3119 u116 116) u122 122) u128 128),Z4654⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z5300 u86 86),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u7 Z1139 7),(R Z6791 u116 116),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R Z2320 u46 46) u61 61),Z7702,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3619⟩,⟨⟨(R u7 Z317 7),(R (R Z5568 u93 93) u117 117),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R (R Z1602 u91 91) u93 93) u96 96),Z6902,(R (R (R Z1602 u91 91) u93 93) u96 96),(R (R (R Z1602 u91 91) u93 93) u96 96)⟩,Z2629,Z3840⟩,⟨⟨(R u12 Z548 12),Z5714,(R u12 Z548 12),(R u12 Z548 12)⟩,⟨Z1825,Z7155,Z1825,Z1825⟩,(R (R Z2902 u54 54) u64 64),(R Z4396 u93 93)⟩,⟨⟨(R u1 Z825 1),(R Z5864 u117 117),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u71 Z2023 71),Z7414,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3318,Z4704⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5437 u91 91) u96 96),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u71 Z1175 71),Z6822,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2425,(R (R Z7761 u28 28) u116 116),Z2425,Z2425⟩,Z3689⟩,⟨⟨Z334,(R Z5596 u96 96),Z334,Z334⟩,⟨(R u65 Z1700 65),(R Z6936 u28 28),(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2667,Z3877⟩,⟨⟨(R (R Z650 u78 78) u93 93),Z5772,(R (R Z650 u78 78) u93 93),(R (R Z650 u78 78) u93 93)⟩,⟨(R Z1867 u116 116),Z7203,(R Z1867 u116 116),(R Z1867 u116 116)⟩,(R (R u57 Z2948 57) u61 61),(R Z4464 u96 96)⟩,⟨⟨(R u90 (R u84 Z905 84) 90),Z6589,(R u90 (R u84 Z905 84) 90),(R u90 (R u84 Z905 84) 90)⟩,⟨Z2073,Z7463,Z2073,Z2073⟩,Z3373,(R (R (R Z4966 u78 78) u93 93) u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z5490 u91 91) u117 117),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u94 (R u90 Z1319 90) 94),Z6853,(R u94 (R u90 Z1319 90) 94),(R u94 (R u90 Z1319 90) 94)⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),Z7798,(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,Z3739⟩,⟨⟨(R u71 Z366 71),(R Z5645 u96 96),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1749,(R Z6995 u28 28),Z1749,Z1749⟩,(R (R Z2741 u54 54) u61 61),(R Z4094 u78 78)⟩,⟨⟨(R u7 Z720 7),Z5818,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1928,(R Z7251 u28 28),Z1928,Z1928⟩,(R u57 Z3029 57),Z4562⟩,⟨⟨(R u84 Z1001 84),(R Z6738 u28 28),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u121 Z2117 121),Z7536,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3472,(R Z5036 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z5256 u86 86),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R Z1072 u86 86) u117 117),Z6764,(R (R Z1072 u86 86) u117 117),(R (R Z1072 u86 86) u117 117)⟩,⟨(R u108 Z2280 108),Z7634,(R u108 Z2280 108),(R u108 Z2280 108)⟩,Z3589⟩,⟨⟨Z265,(R Z5529 u93 93),Z265,Z265⟩,⟨(R (R Z1472 u30 30) u61 61),Z6889,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,Z2584,Z3818⟩,⟨⟨(R u12 Z453 12),Z5699,(R u12 Z453 12),(R u12 Z453 12)⟩,⟨Z1797,(R Z7072 u28 28),Z1797,Z1797⟩,(R Z2873 u117 117),(R Z4352 u91 91)⟩,⟨⟨(R u12 Z777 12),Z5852,(R u12 Z777 12),(R u12 Z777 12)⟩,⟨(R u7 Z1995 7),Z7296,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R (R Z3232 u61 61) u64 64),Z4664⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z5308 u86 86) u117 117),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u7 Z1146 7),(R Z6804 u116 116),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z7733 u28 28),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3642⟩,⟨⟨(R u71 Z321 71),(R Z5575 u93 93),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z6907 u28 28),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,Z2651,Z3859⟩,⟨⟨(R (R (R u12 Z571 12) u28 28) u44 44),Z5738,(R (R (R u12 Z571 12) u28 28) u44 44),(R (R (R u12 Z571 12) u28 28) u44 44)⟩,⟨Z1834,Z7176,Z1834,Z1834⟩,(R (R (R Z2926 u116 116) u118 118) u128 128),(R Z4420 u93 93)⟩,⟨⟨(R u65 Z849 65),(R Z5871 u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z2044,Z7439,Z2044,Z2044⟩,Z3331,Z4722⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5451 u91 91),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1205 u20 20),Z6830,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2437,Z7771,Z2437,Z2437⟩,Z3708⟩,⟨⟨(R u7 Z338 7),(R Z5612 u96 96),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1712,Z6941,Z1712,Z1712⟩,Z2672,Z3881⟩,⟨⟨Z657,Z5777,Z657,Z657⟩,⟨Z1895,(R Z7217 u28 28),Z1895,Z1895⟩,(R u121 Z2961 121),Z4486⟩,⟨⟨Z935,Z6714,Z935,Z935⟩,⟨Z2077,Z7471,Z2077,Z2077⟩,Z3385,(R (R Z4985 u78 78) u96 96)⟩⟩,⟨⟨⟨(R u12 Z159 12),(R (R Z5495 u91 91) u117 117),(R u12 Z159 12),(R u12 Z159 12)⟩,⟨(R u94 (R u90 Z1326 90) 94),Z6858,(R u94 (R u90 Z1326 90) 94),(R u94 (R u90 Z1326 90) 94)⟩,⟨(R u108 Z2498 108),(R Z7810 u116 116),(R u108 Z2498 108),(R u108 Z2498 108)⟩,Z3759⟩,⟨⟨(R u71 Z370 71),(R Z5652 u96 96),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1754,(R Z7007 u116 116),Z1754,Z1754⟩,Z2827,(R (R Z4196 u86 86) u91 91)⟩,⟨⟨(R u71 Z733 71),Z5827,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R (R Z1950 u46 46) u54 54),Z7258,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,(R u57 Z3033 57),Z4578⟩,⟨⟨(R u84 Z1008 84),(R Z6746 u116 116),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R (R Z2157 u44 44) u46 46),Z7577,(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,Z3501,(R Z5041 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5271 u86 86),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1079,Z6772,Z1079,Z1079⟩,⟨(R u108 (R (R Z2291 u76 76) u107 107) 108),Z7654,(R u108 (R (R Z2291 u76 76) u107 107) 108),(R u108 (R (R Z2291 u76 76) u107 107) 108)⟩,Z3595⟩,⟨⟨Z271,(R Z5537 u93 93),Z271,Z271⟩,⟨Z1557,Z6893,Z1557,Z1557⟩,(R (R (R Z2608 u116 116) u118 118) u122 122),Z3825⟩,⟨⟨(R (R Z488 u76 76) u78 78),(R Z5703 u117 117),(R (R Z488 u76 76) u78 78),(R (R Z488 u76 76) u78 78)⟩,⟨(R Z1815 u107 107),Z7077,(R Z1815 u107 107),(R Z1815 u107 107)⟩,(R Z2877 u117 117),(R Z4366 u91 91)⟩,⟨⟨(R (R (R Z807 u76 76) u78 78) u96 96),Z5856,(R (R (R Z807 u76 76) u78 78) u96 96),(R (R (R Z807 u76 76) u78 78) u96 96)⟩,⟨(R u71 Z2010 71),Z7300,(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3254,(R Z4680 u117 117)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5420 u91 91) u93 93),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u71 Z1161 71),Z6809,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2401,(R Z7738 u28 28),Z2401,Z2401⟩,Z3658⟩,⟨⟨(R u71 Z326 71),(R (R Z5582 u93 93) u117 117),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1659,Z6920,Z1659,Z1659⟩,Z2657,Z3863⟩,⟨⟨Z620,(R Z5743 u117 117),Z620,Z620⟩,⟨(R u108 Z1846 108),Z7189,(R u108 Z1846 108),(R u108 Z1846 108)⟩,(R u57 Z2935 57),(R Z4438 u96 96)⟩,⟨⟨(R u65 Z856 65),Z6041,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z2055,(R Z7446 u28 28),Z2055,Z2055⟩,Z3339,Z4732⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5459 u91 91),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z1232 u86 86) u96 96),(R Z6841 u28 28),(R (R Z1232 u86 86) u96 96),(R (R Z1232 u86 86) u96 96)⟩,⟨(R Z2450 u107 107),Z7777,(R Z2450 u107 107),(R Z2450 u107 107)⟩,Z3716⟩,⟨⟨(R u7 Z342 7),(R Z5630 u96 96),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1726,(R Z6957 u116 116),Z1726,Z1726⟩,Z2680,(R Z3899 u78 78)⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z5782,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1908,(R Z7228 u28 28),Z1908,Z1908⟩,(R u62 (R u57 Z2966 57) 62),Z4506⟩,⟨⟨Z943,Z6719,Z943,Z943⟩,⟨Z2081,Z7492,Z2081,Z2081⟩,Z3437,(R (R Z4990 u78 78) u96 96)⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z5501 u91 91),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1352,Z6864,Z1352,Z1352⟩,⟨(R u57 Z2512 57),Z7824,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3776⟩,⟨⟨(R u65 Z415 65),(R Z5668 u117 117),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1758,(R Z7043 u28 28),Z1758,Z1758⟩,Z2847,(R Z4236 u86 86)⟩,⟨⟨(R u71 Z742 71),Z5836,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1972 u110 110),Z7269,(R Z1972 u110 110),(R Z1972 u110 110)⟩,(R u121 Z3055 121),Z4622⟩,⟨⟨(R (R u84 Z1018 84) u116 116),Z6751,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R u108 Z2164 108),(R (R Z7595 u28 28) u116 116),(R u108 Z2164 108),(R u108 Z2164 108)⟩,Z3519,(R Z5050 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5290 u86 86),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1129,(R Z6783 u28 28),Z1129,Z1129⟩,⟨Z2310,Z7659,Z2310,Z2310⟩,Z3614⟩,⟨⟨(R (R Z298 u78 78) u86 86),(R Z5548 u93 93),(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨Z1574,Z6898,Z1574,Z1574⟩,Z2613,Z3832⟩,⟨⟨(R (R Z541 u76 76) u107 107),Z5707,(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨Z1819,(R Z7126 u116 116),Z1819,Z1819⟩,Z2888,(R Z4374 u93 93)⟩,⟨⟨Z811,Z5860,Z811,Z811⟩,⟨(R u71 Z2018 71),Z7363,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R (R Z3259 u125 125) u128 128),(R Z4695 u117 117)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5429 u91 91) u93 93),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u71 Z1169 71),Z6815,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u43 Z2407 43),(R Z7743 u28 28),(R u43 Z2407 43),(R u43 Z2407 43)⟩,Z3668⟩,⟨⟨(R u71 Z330 71),(R Z5591 u96 96),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u65 Z1692 65),Z6925,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R Z2661 u116 116),Z3873⟩,⟨⟨Z638,Z5750,Z638,Z638⟩,⟨(R u108 Z1855 108),Z7195,(R u108 Z1855 108),(R u108 Z1855 108)⟩,(R u57 Z2941 57),(R Z4452 u96 96)⟩,⟨⟨(R Z887 u20 20),(R Z6341 u116 116),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z2067,Z7454,Z2067,Z2067⟩,Z3353,(R (R (R Z4953 u78 78) u91 91) u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5470 u91 91),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u121 (R u90 Z1270 90) 121),Z6848,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2454,(R Z7789 u116 116),Z2454,Z2454⟩,Z3733⟩,⟨⟨(R u71 Z362 71),(R Z5637 u96 96),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1741,Z6983,Z1741,Z1741⟩,(R Z2691 u20 20),(R (R Z4062 u78 78) u91 91)⟩,⟨⟨(R u7 Z713 7),Z5786,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1922 u117 117),Z7239,(R Z1922 u117 117),(R Z1922 u117 117)⟩,(R u57 Z3019 57),Z4536⟩,⟨⟨(R Z969 u91 91),Z6731,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u57 Z2089 57),(R Z7520 u116 116),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3451,(R Z5000 u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5508 u91 91),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1363 u28 28),Z6871,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u121 Z2542 121),(R Z7832 u116 116),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3786⟩,⟨⟨(R u65 Z424 65),Z5687,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1762,(R Z7051 u116 116),Z1762,Z1762⟩,Z2856,(R (R Z4316 u91 91) u93 93)⟩,⟨⟨(R u71 Z749 71),Z5842,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1977,(R Z7276 u116 116),Z1977,Z1977⟩,(R (R Z3093 u28 28) u64 64),Z4640⟩,⟨⟨(R (R u84 Z1022 84) u116 116),Z6755,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R (R Z2187 u110 110) u122 122),Z7602,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,Z3546,(R Z5055 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z5245 u86 86) u96 96),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1046,Z6761,Z1046,Z1046⟩,⟨(R (R u43 Z2213 43) u44 44),Z7624,(R (R u43 Z2213 43) u44 44),(R (R u43 Z2213 43) u44 44)⟩,Z3574⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z5516 u93 93) u96 96),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1464,Z6886,Z1464,Z1464⟩,Z2576,Z3803⟩,⟨⟨Z436,Z5696,Z436,Z436⟩,⟨(R u43 Z1782 43),Z7068,(R u43 Z1782 43),(R u43 Z1782 43)⟩,Z2868,(R Z4338 u91 91)⟩,⟨⟨(R u12 Z771 12),(R Z5849 u117 117),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨(R u7 Z1990 7),Z7293,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),Z4656⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z5301 u86 86),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u7 Z1141 7),Z6793,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2334,(R Z7703 u116 116),Z2334,Z2334⟩,Z3620⟩,⟨⟨(R u71 Z318 71),(R Z5569 u93 93),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R Z1604 u91 91) u96 96),Z6903,(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,Z2632,Z3841⟩,⟨⟨(R u12 Z551 12),Z5715,(R u12 Z551 12),(R u12 Z551 12)⟩,⟨Z1828,(R Z7156 u116 116),Z1828,Z1828⟩,(R (R Z2904 u54 54) u64 64),(R Z4403 u93 93)⟩,⟨⟨(R u1 Z827 1),Z5866,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z2030,Z7420,Z2030,Z2030⟩,Z3319,Z4708⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5438 u91 91) u96 96),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1182,Z6823,Z1182,Z1182⟩,⟨Z2429,(R (R Z7766 u28 28) u116 116),Z2429,Z2429⟩,Z3691⟩,⟨⟨(R u7 Z335 7),(R Z5597 u96 96),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u65 Z1701 65),Z6937,(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2668,Z3878⟩,⟨⟨(R Z651 u93 93),Z5774,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1871,Z7204,Z1871,Z1871⟩,(R u121 Z2955 121),(R Z4466 u96 96)⟩,⟨⟨(R u84 Z906 84),Z6597,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z2074,Z7465,Z2074,Z2074⟩,Z3378,(R (R Z4976 u78 78) u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z5491 u91 91),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u94 (R u90 Z1320 90) 94),(R Z6854 u116 116),(R u94 (R u90 Z1320 90) 94),(R u94 (R u90 Z1320 90) 94)⟩,⟨(R u108 Z2485 108),Z7800,(R u108 Z2485 108),(R u108 Z2485 108)⟩,Z3754⟩,⟨⟨(R u71 Z367 71),(R Z5646 u96 96),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1750,(R Z6996 u28 28),Z1750,Z1750⟩,(R (R Z2744 u54 54) u61 61),(R Z4102 u78 78)⟩,⟨⟨(R u7 Z722 7),Z5820,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1931,(R Z7252 u28 28),Z1931,Z1931⟩,(R u57 (R u43 Z3030 43) 57),Z4566⟩,⟨⟨(R u84 Z1002 84),Z6741,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u121 Z2119 121),Z7569,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3489,(R (R Z5038 u78 78) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z5262 u86 86),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R (R Z1073 u86 86) u93 93) u117 117),Z6766,(R (R (R Z1073 u86 86) u93 93) u117 117),(R (R (R Z1073 u86 86) u93 93) u117 117)⟩,⟨(R u108 Z2282 108),(R Z7641 u116 116),(R u108 Z2282 108),(R u108 Z2282 108)⟩,Z3591⟩,⟨⟨Z267,(R Z5530 u93 93),Z267,Z267⟩,⟨Z1553,Z6890,Z1553,Z1553⟩,(R Z2585 u54 54),Z3821⟩,⟨⟨(R u12 Z455 12),Z5700,(R u12 Z455 12),(R u12 Z455 12)⟩,⟨Z1803,Z7073,Z1803,Z1803⟩,(R Z2874 u117 117),(R Z4359 u91 91)⟩,⟨⟨Z782,(R Z5853 u117 117),Z782,Z782⟩,⟨(R u7 Z1996 7),(R Z7297 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R (R Z3233 u61 61) u64 64),Z4666⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z5310 u86 86),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u7 Z1148 7),Z6806,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z7734 u28 28),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3644⟩,⟨⟨(R u71 Z322 71),(R Z5576 u93 93),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z6915 u116 116),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,Z2652,Z3860⟩,⟨⟨Z599,(R Z5739 u117 117),Z599,Z599⟩,⟨Z1837,Z7179,Z1837,Z1837⟩,(R (R Z2928 u118 118) u128 128),(R Z4422 u96 96)⟩,⟨⟨(R u65 Z851 65),Z5872,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z2047,(R Z7442 u116 116),Z2047,Z2047⟩,Z3333,Z4724⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5452 u91 91),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1207 u20 20),(R Z6837 u116 116),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2443,Z7773,Z2443,Z2443⟩,Z3710⟩,⟨⟨(R u7 Z339 7),(R Z5614 u96 96),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1718,Z6943,Z1718,Z1718⟩,Z2674,Z3882⟩,⟨⟨Z663,Z5778,Z663,Z663⟩,⟨Z1897,Z7218,Z1897,Z1897⟩,(R u121 Z2962 121),Z4490⟩,⟨⟨(R Z938 u20 20),Z6715,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z2078,(R Z7472 u116 116),Z2078,Z2078⟩,Z3386,(R (R (R Z4987 u78 78) u96 96) u117 117)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z5496 u91 91),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u90 Z1328 90),Z6860,(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R (R Z2504 u110 110) u128 128),(R Z7815 u116 116),(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,Z3762⟩,⟨⟨Z387,Z5658,Z387,Z387⟩,⟨Z1755,Z7008,Z1755,Z1755⟩,Z2828,(R (R Z4200 u86 86) u93 93)⟩,⟨⟨(R u71 Z736 71),Z5830,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1951,Z7262,Z1951,Z1951⟩,(R u57 (R u43 Z3034 43) 57),Z4582⟩,⟨⟨(R u84 Z1010 84),Z6748,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R (R Z2159 u44 44) u46 46),Z7579,(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,Z3505,(R Z5045 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5274 u86 86),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1082,Z6773,Z1082,Z1082⟩,⟨(R u108 (R (R Z2292 u76 76) u107 107) 108),Z7655,(R u108 (R (R Z2292 u76 76) u107 107) 108),(R u108 (R (R Z2292 u76 76) u107 107) 108)⟩,Z3596⟩,⟨⟨(R (R Z294 u78 78) u86 86),(R Z5540 u93 93),(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨Z1560,Z6894,Z1560,Z1560⟩,(R (R Z2610 u116 116) u122 122),Z3827⟩,⟨⟨(R u12 Z496 12),(R Z5704 u117 117),(R u12 Z496 12),(R u12 Z496 12)⟩,⟨(R Z1816 u107 107),(R Z7080 u116 116),(R Z1816 u107 107),(R Z1816 u107 107)⟩,Z2878,(R Z4368 u91 91)⟩,⟨⟨(R (R Z808 u78 78) u96 96),(R Z5857 u117 117),(R (R Z808 u78 78) u96 96),(R (R Z808 u78 78) u96 96)⟩,⟨(R u71 Z2012 71),Z7302,(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3255,Z4686⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5421 u91 91) u93 93),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u71 Z1163 71),Z6811,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u43 Z2402 43),(R (R Z7739 u28 28) u116 116),(R u43 Z2402 43),(R u43 Z2402 43)⟩,Z3661⟩,⟨⟨(R u71 Z327 71),(R Z5584 u93 93),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u1 Z1663 1),(R Z6922 u28 28),(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2658,Z3864⟩,⟨⟨Z621,Z5745,Z621,Z621⟩,⟨(R u108 Z1849 108),(R Z7192 u28 28),(R u108 Z1849 108),(R u108 Z1849 108)⟩,(R u57 Z2937 57),(R Z4442 u96 96)⟩,⟨⟨Z859,Z6185,Z859,Z859⟩,⟨Z2056,(R Z7450 u28 28),Z2056,Z2056⟩,Z3341,(R (R Z4934 u78 78) u86 86)⟩⟩,⟨⟨⟨Z88,(R Z5462 u91 91),Z88,Z88⟩,⟨Z1235,(R Z6843 u28 28),Z1235,Z1235⟩,⟨Z2451,Z7779,Z2451,Z2451⟩,Z3718⟩,⟨⟨(R u7 Z343 7),(R Z5632 u96 96),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1729,Z6962,Z1729,Z1729⟩,Z2683,Z3935⟩,⟨⟨Z705,(R Z5783 u117 117),Z705,Z705⟩,⟨Z1919,Z7229,Z1919,Z1919⟩,(R u62 (R u57 Z2970 57) 62),Z4508⟩,⟨⟨(R u84 Z944 84),Z6722,(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z2082,Z7503,Z2082,Z2082⟩,Z3443,(R Z4991 u78 78)⟩⟩,⟨⟨⟨Z194,(R Z5502 u91 91),Z194,Z194⟩,⟨Z1355,Z6866,Z1355,Z1355⟩,⟨(R u57 Z2518 57),(R Z7825 u116 116),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3778⟩,⟨⟨(R u65 Z418 65),Z5669,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1759,Z7046,Z1759,Z1759⟩,Z2848,(R Z4246 u86 86)⟩,⟨⟨(R u71 Z745 71),Z5837,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R Z1974 u110 110) u118 118),(R Z7270 u116 116),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,(R (R Z3069 u91 91) u107 107),Z4628⟩,⟨⟨(R (R u84 Z1019 84) u116 116),Z6752,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R u108 Z2166 108),Z7597,(R u108 Z2166 108),(R u108 Z2166 108)⟩,Z3524,(R (R Z5051 u78 78) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5292 u86 86),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u7 Z1132 7),Z6786,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2313,Z7672,Z2313,Z2313⟩,Z3615⟩,⟨⟨(R u7 Z304 7),(R Z5549 u93 93),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1578,(R Z6899 u116 116),Z1578,Z1578⟩,Z2619,Z3833⟩,⟨⟨(R (R (R Z543 u76 76) u91 91) u107 107),Z5711,(R (R (R Z543 u76 76) u91 91) u107 107),(R (R (R Z543 u76 76) u91 91) u107 107)⟩,⟨Z1821,(R Z7128 u28 28),Z1821,Z1821⟩,Z2897,(R Z4376 u93 93)⟩,⟨⟨(R u1 Z814 1),Z5861,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u71 Z2019 71),Z7367,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R (R Z3260 u125 125) u128 128),(R Z4696 u117 117)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5431 u91 91) u96 96),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u71 Z1171 71),Z6817,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u43 Z2408 43),(R Z7749 u28 28),(R u43 Z2408 43),(R u43 Z2408 43)⟩,Z3670⟩,⟨⟨(R u71 Z331 71),(R Z5592 u96 96),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u65 Z1694 65),Z6932,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R Z2662 u116 116),Z3874⟩,⟨⟨(R (R Z646 u78 78) u93 93),Z5752,(R (R Z646 u78 78) u93 93),(R (R Z646 u78 78) u93 93)⟩,⟨Z1857,Z7199,Z1857,Z1857⟩,(R u57 Z2945 57),(R (R Z4454 u96 96) u117 117)⟩,⟨⟨(R u90 (R u84 Z892 84) 90),Z6457,(R u90 (R u84 Z892 84) 90),(R u90 (R u84 Z892 84) 90)⟩,⟨Z2068,Z7456,Z2068,Z2068⟩,Z3357,(R (R Z4963 u78 78) u91 91)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5471 u91 91),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u121 (R u90 Z1271 90) 121),Z6849,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2463,(R Z7794 u116 116),Z2463,Z2463⟩,Z3735⟩,⟨⟨(R u71 Z363 71),(R (R Z5639 u96 96) u117 117),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1743,(R Z6990 u116 116),Z1743,Z1743⟩,Z2735,(R (R Z4070 u78 78) u96 96)⟩,⟨⟨(R u7 Z714 7),Z5787,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1923 u117 117),(R Z7246 u116 116),(R Z1923 u117 117),(R Z1923 u117 117)⟩,(R u57 Z3020 57),Z4544⟩,⟨⟨(R u84 Z997 84),Z6732,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u57 (R u43 Z2095 43) 57),(R Z7522 u28 28),(R u57 (R u43 Z2095 43) 57),(R u57 (R u43 Z2095 43) 57)⟩,Z3454,(R Z5010 u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z5509 u93 93) u96 96),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1364 u28 28),(R Z6876 u116 116),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u121 Z2547 121),Z7841,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3789⟩,⟨⟨(R u65 Z427 65),Z5691,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1763,Z7054,Z1763,Z1763⟩,Z2857,(R (R Z4318 u91 91) u96 96)⟩,⟨⟨(R u71 Z751 71),(R Z5843 u117 117),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u7 Z1981 7),Z7277,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R (R (R Z3094 u28 28) u44 44) u64 64),Z4644⟩,⟨⟨Z1032,Z6756,Z1032,Z1032⟩,⟨(R u43 Z2200 43),Z7612,(R u43 Z2200 43),(R u43 Z2200 43)⟩,Z3547,(R Z5056 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z5252 u86 86),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1049,(R Z6762 u116 116),Z1049,Z1049⟩,⟨(R (R u43 Z2214 43) u44 44),(R Z7630 u116 116),(R (R u43 Z2214 43) u44 44),(R (R u43 Z2214 43) u44 44)⟩,Z3575⟩,⟨⟨Z247,(R (R Z5519 u93 93) u96 96),Z247,Z247⟩,⟨(R (R Z1469 u30 30) u61 61),Z6887,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,(R Z2581 u54 54),Z3806⟩,⟨⟨Z440,Z5697,Z440,Z440⟩,⟨Z1788,Z7069,Z1788,Z1788⟩,Z2869,(R Z4342 u91 91)⟩,⟨⟨Z774,Z5850,Z774,Z774⟩,⟨(R u7 Z1992 7),Z7294,(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3211,(R Z4658 u117 117)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z5305 u86 86),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u7 Z1143 7),Z6799,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2336,(R Z7716 u116 116),Z2336,Z2336⟩,Z3632⟩,⟨⟨(R u71 Z319 71),(R Z5571 u93 93),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R Z1605 u91 91) u93 93),Z6905,(R (R Z1605 u91 91) u93 93),(R (R Z1605 u91 91) u93 93)⟩,Z2634,Z3854⟩,⟨⟨(R u12 Z557 12),Z5730,(R u12 Z557 12),(R u12 Z557 12)⟩,⟨Z1830,(R Z7165 u116 116),Z1830,Z1830⟩,Z2914,(R Z4404 u93 93)⟩,⟨⟨(R u65 Z840 65),Z5868,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z2041,Z7425,Z2041,Z2041⟩,Z3322,(R Z4712 u117 117)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5441 u91 91) u96 96),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1197,Z6826,Z1197,Z1197⟩,⟨Z2430,(R (R Z7768 u28 28) u116 116),Z2430,Z2430⟩,Z3696⟩,⟨⟨(R u7 Z336 7),(R Z5606 u96 96),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u65 Z1704 65),Z6938,(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2669,Z3879⟩,⟨⟨Z653,(R Z5775 u117 117),Z653,Z653⟩,⟨Z1879,(R Z7205 u28 28),Z1879,Z1879⟩,(R u121 Z2956 121),(R Z4468 u96 96)⟩,⟨⟨Z917,Z6661,Z917,Z917⟩,⟨Z2075,(R Z7466 u116 116),Z2075,Z2075⟩,Z3382,(R (R Z4977 u78 78) u93 93)⟩⟩,⟨⟨⟨Z141,(R Z5493 u91 91),Z141,Z141⟩,⟨(R u90 Z1322 90),Z6855,(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R u108 Z2487 108),(R Z7801 u116 116),(R u108 Z2487 108),(R u108 Z2487 108)⟩,Z3756⟩,⟨⟨(R u71 Z368 71),(R (R Z5648 u96 96) u117 117),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1752,Z7001,Z1752,Z1752⟩,Z2825,(R Z4114 u78 78)⟩,⟨⟨(R u7 Z723 7),Z5821,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1937,(R Z7254 u28 28),Z1937,Z1937⟩,(R u57 Z3031 57),Z4570⟩,⟨⟨(R u84 Z1004 84),Z6743,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u121 Z2126 121),Z7571,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3498,(R Z5039 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z5263 u86 86),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R (R Z1074 u86 86) u93 93) u117 117),Z6770,(R (R (R Z1074 u86 86) u93 93) u117 117),(R (R (R Z1074 u86 86) u93 93) u117 117)⟩,⟨(R u108 Z2285 108),Z7652,(R u108 Z2285 108),(R u108 Z2285 108)⟩,Z3593⟩,⟨⟨Z268,(R Z5531 u93 93),Z268,Z268⟩,⟨Z1554,(R Z6891 u28 28),Z1554,Z1554⟩,(R Z2586 u54 54),Z3823⟩,⟨⟨(R u90 Z476 90),Z5701,(R u90 Z476 90),(R u90 Z476 90)⟩,⟨(R Z1813 u107 107),Z7074,(R Z1813 u107 107),(R Z1813 u107 107)⟩,(R Z2875 u117 117),(R Z4362 u91 91)⟩,⟨⟨(R (R (R Z805 u76 76) u78 78) u96 96),Z5854,(R (R (R Z805 u76 76) u78 78) u96 96),(R (R (R Z805 u76 76) u78 78) u96 96)⟩,⟨(R u7 Z1997 7),Z7298,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R (R Z3234 u61 61) u64 64),Z4668⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5312 u86 86),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u7 Z1149 7),Z6807,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z7735 u28 28),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3645⟩,⟨⟨(R u71 Z324 71),(R Z5579 u93 93),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R Z1630 u30 30) u64 64),Z6918,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,Z2655,Z3861⟩,⟨⟨Z609,Z5741,Z609,Z609⟩,⟨(R Z1842 u44 44),Z7185,(R Z1842 u44 44),(R Z1842 u44 44)⟩,(R (R Z2929 u116 116) u128 128),(R Z4426 u96 96)⟩,⟨⟨(R u65 Z853 65),Z5961,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z2052,Z7443,Z2052,Z2052⟩,Z3335,Z4728⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5453 u91 91),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z1215 84),(R Z6839 u28 28),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R Z2448 u107 107),(R Z7774 u116 116),(R Z2448 u107 107),(R Z2448 u107 107)⟩,Z3712⟩,⟨⟨(R u7 Z340 7),(R Z5615 u96 96),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1723,(R Z6944 u116 116),Z1723,Z1723⟩,Z2677,Z3885⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z5779 u117 117),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1899,Z7224,Z1899,Z1899⟩,(R u121 Z2963 121),Z4494⟩,⟨⟨(R Z940 u20 20),Z6716,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2079,Z7482,Z2079,Z2079⟩,Z3388,(R (R Z4988 u78 78) u96 96)⟩⟩,⟨⟨⟨(R u84 Z183 84),(R Z5497 u91 91),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u94 (R u90 Z1331 90) 94),(R Z6861 u116 116),(R u94 (R u90 Z1331 90) 94),(R u94 (R u90 Z1331 90) 94)⟩,⟨Z2507,(R Z7821 u116 116),Z2507,Z2507⟩,Z3763⟩,⟨⟨(R u1 Z389 1),Z5660,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1756,Z7040,Z1756,Z1756⟩,Z2830,(R (R Z4204 u86 86) u96 96)⟩,⟨⟨(R u71 Z739 71),Z5831,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1963,Z7265,Z1963,Z1963⟩,(R u121 Z3045 121),Z4584⟩,⟨⟨(R u84 Z1013 84),Z6749,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R Z2161 u46 46),(R Z7588 u28 28),(R Z2161 u46 46),(R Z2161 u46 46)⟩,Z3506,(R (R Z5047 u78 78) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5275 u86 86),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1088,Z6776,Z1088,Z1088⟩,⟨(R u108 (R (R Z2293 u76 76) u107 107) 108),Z7657,(R u108 (R (R Z2293 u76 76) u107 107) 108),(R u108 (R (R Z2293 u76 76) u107 107) 108)⟩,Z3611⟩,⟨⟨(R Z295 u78 78),(R Z5541 u93 93),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1563,Z6895,Z1563,Z1563⟩,(R (R Z2611 u118 118) u122 122),Z3829⟩,⟨⟨(R u43 (R u12 Z503 12) 43),Z5705,(R u43 (R u12 Z503 12) 43),(R u43 (R u12 Z503 12) 43)⟩,⟨(R Z1817 u107 107),Z7109,(R Z1817 u107 107),(R Z1817 u107 107)⟩,Z2884,(R (R Z4370 u93 93) u96 96)⟩,⟨⟨(R (R Z809 u76 76) u96 96),(R Z5858 u117 117),(R (R Z809 u76 76) u96 96),(R (R Z809 u76 76) u96 96)⟩,⟨(R u71 Z2013 71),Z7323,(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3257,Z4688⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5425 u91 91) u93 93),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u71 Z1165 71),Z6812,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2404,(R Z7740 u28 28),Z2404,Z2404⟩,Z3663⟩,⟨⟨(R u71 Z328 71),(R Z5586 u93 93),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u1 Z1672 1),Z6923,(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2659,Z3866⟩,⟨⟨Z623,Z5746,Z623,Z623⟩,⟨Z1851,Z7193,Z1851,Z1851⟩,(R u57 Z2939 57),(R Z4446 u96 96)⟩,⟨⟨Z864,Z6209,Z864,Z864⟩,⟨Z2061,(R (R Z7451 u28 28) u116 116),Z2061,Z2061⟩,Z3351,(R (R Z4935 u78 78) u86 86)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5463 u91 91),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u57 Z1248 57),(R Z6845 u28 28),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2452 u107 107),(R Z7780 u116 116),(R Z2452 u107 107),(R Z2452 u107 107)⟩,Z3719⟩,⟨⟨(R u7 Z344 7),(R (R Z5634 u96 96) u117 117),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1735,Z6973,Z1735,Z1735⟩,(R Z2688 u20 20),Z3947⟩,⟨⟨(R u7 Z707 7),(R Z5784 u117 117),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1920 u117 117),Z7232,(R Z1920 u117 117),(R Z1920 u117 117)⟩,(R u62 (R u57 Z2971 57) 62),Z4510⟩,⟨⟨(R u84 Z947 84),Z6724,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z2083,(R Z7510 u116 116),Z2083,Z2083⟩,Z3445,(R Z4992 u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z5504 u91 91) u117 117),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1358,(R Z6867 u116 116),Z1358,Z1358⟩,⟨(R u121 Z2535 121),(R Z7830 u116 116),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3780⟩,⟨⟨(R u65 Z421 65),Z5670,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1760,Z7048,Z1760,Z1760⟩,Z2849,(R Z4248 u86 86)⟩,⟨⟨(R u71 Z746 71),(R Z5839 u117 117),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R Z1975 u110 110) u118 118),Z7273,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,Z3071,Z4632⟩,⟨⟨(R (R u84 Z1020 84) u116 116),Z6753,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z2171,Z7598,Z2171,Z2171⟩,Z3531,(R (R Z5052 u78 78) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5295 u86 86),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u7 Z1135 7),Z6788,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z7688 u28 28),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3616⟩,⟨⟨(R u7 Z306 7),(R Z5550 u93 93),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R (R Z1600 u91 91) u93 93) u96 96),Z6900,(R (R (R Z1600 u91 91) u93 93) u96 96),(R (R (R Z1600 u91 91) u93 93) u96 96)⟩,Z2620,Z3835⟩,⟨⟨(R (R (R Z544 u76 76) u91 91) u107 107),Z5712,(R (R (R Z544 u76 76) u91 91) u107 107),(R (R (R Z544 u76 76) u91 91) u107 107)⟩,⟨Z1822,Z7142,Z1822,Z1822⟩,(R (R Z2899 u54 54) u64 64),(R Z4392 u93 93)⟩,⟨⟨(R u1 Z817 1),Z5862,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u71 Z2021 71),Z7411,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R (R Z3261 u125 125) u128 128),Z4700⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5432 u91 91) u96 96),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u71 Z1172 71),Z6820,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2411,(R (R Z7752 u28 28) u116 116),Z2411,Z2411⟩,Z3675⟩,⟨⟨(R u71 Z332 71),(R (R Z5594 u96 96) u117 117),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u65 Z1695 65),Z6933,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R Z2663 u116 116),Z3875⟩,⟨⟨(R Z647 u78 78),Z5766,(R Z647 u78 78),(R Z647 u78 78)⟩,⟨(R u108 Z1859 108),(R Z7200 u116 116),(R u108 Z1859 108),(R u108 Z1859 108)⟩,(R u57 Z2946 57),(R Z4458 u96 96)⟩,⟨⟨(R u84 Z894 84),Z6497,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z2070,(R Z7459 u116 116),Z2070,Z2070⟩,Z3359,(R (R Z4964 u78 78) u91 91)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z5472 u91 91),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u94 (R u90 Z1315 90) 94),Z6850,(R u94 (R u90 Z1315 90) 94),(R u94 (R u90 Z1315 90) 94)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z7795,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,Z3737⟩,⟨⟨(R u71 Z364 71),(R Z5641 u96 96),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1744,(R Z6992 u28 28),Z1744,Z1744⟩,Z2738,(R Z4074 u78 78)⟩,⟨⟨(R u7 Z716 7),Z5788,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1924,(R Z7248 u28 28),Z1924,Z1924⟩,(R u57 (R u43 Z3021 43) 57),Z4548⟩,⟨⟨(R u84 Z998 84),Z6733,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u57 (R u43 Z2099 43) 57),Z7531,(R u57 (R u43 Z2099 43) 57),(R u57 (R u43 Z2099 43) 57)⟩,Z3456,(R Z5019 u78 78)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z5510 u93 93) u96 96),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1366 u28 28),(R Z6881 u116 116),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u121 Z2548 121),(R Z7842 u116 116),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3799⟩,⟨⟨(R u65 Z428 65),Z5693,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1764,Z7055,Z1764,Z1764⟩,Z2858,(R (R Z4320 u91 91) u96 96)⟩,⟨⟨Z758,Z5846,Z758,Z758⟩,⟨(R u7 Z1984 7),(R Z7285 u116 116),(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R (R (R Z3097 u28 28) u44 44) u64 64),Z4650⟩,⟨⟨Z1038,Z6757,Z1038,Z1038⟩,⟨(R u43 Z2206 43),Z7615,(R u43 Z2206 43),(R u43 Z2206 43)⟩,Z3550,(R (R Z5220 u86 86) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R Z5255 u86 86),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R Z1070 u86 86) u93 93),Z6763,(R (R Z1070 u86 86) u93 93),(R (R Z1070 u86 86) u93 93)⟩,⟨(R u108 Z2279 108),Z7631,(R u108 Z2279 108),(R u108 Z2279 108)⟩,Z3579⟩,⟨⟨Z261,(R Z5526 u93 93),Z261,Z261⟩,⟨(R (R Z1470 u30 30) u61 61),Z6888,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,(R Z2582 u54 54),Z3809⟩,⟨⟨(R u12 Z444 12),(R Z5698 u117 117),(R u12 Z444 12),(R u12 Z444 12)⟩,⟨Z1794,Z7071,Z1794,Z1794⟩,(R Z2872 u117 117),(R Z4350 u91 91)⟩,⟨⟨(R u12 Z775 12),Z5851,(R u12 Z775 12),(R u12 Z775 12)⟩,⟨(R u7 Z1993 7),Z7295,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3231,Z4662⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z5306 u86 86),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u7 Z1145 7),Z6803,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z7725 u116 116),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3633⟩,⟨⟨(R u71 Z320 71),(R Z5574 u93 93),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1614,Z6906,Z1614,Z1614⟩,Z2637,Z3858⟩,⟨⟨(R (R (R u12 Z569 12) u28 28) u44 44),Z5736,(R (R (R u12 Z569 12) u28 28) u44 44),(R (R (R u12 Z569 12) u28 28) u44 44)⟩,⟨Z1831,(R Z7170 u116 116),Z1831,Z1831⟩,(R (R (R Z2925 u116 116) u118 118) u128 128),(R Z4416 u93 93)⟩,⟨⟨(R u65 Z843 65),(R Z5869 u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z2042,Z7435,Z2042,Z2042⟩,Z3326,(R Z4716 u117 117)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5448 u91 91),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1203 u20 20),(R Z6827 u116 116),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2435,Z7769,Z2435,Z2435⟩,Z3707⟩,⟨⟨(R u7 Z337 7),(R Z5607 u96 96),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1706,Z6939,Z1706,Z1706⟩,Z2671,Z3880⟩,⟨⟨Z654,Z5776,Z654,Z654⟩,⟨Z1893,(R Z7213 u116 116),Z1893,Z1893⟩,(R u121 Z2957 121),Z4472⟩,⟨⟨Z932,Z6713,Z932,Z932⟩,⟨Z2076,Z7469,Z2076,Z2076⟩,Z3384,(R (R Z4978 u78 78) u93 93)⟩⟩,⟨⟨⟨(R u12 Z156 12),(R Z5494 u91 91),(R u12 Z156 12),(R u12 Z156 12)⟩,⟨(R u94 (R u90 Z1325 90) 94),Z6856,(R u94 (R u90 Z1325 90) 94),(R u94 (R u90 Z1325 90) 94)⟩,⟨Z2489,Z7809,Z2489,Z2489⟩,Z3758⟩,⟨⟨(R u71 Z369 71),(R Z5650 u96 96),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1753,Z7006,Z1753,Z1753⟩,Z2826,(R Z4116 u78 78)⟩,⟨⟨(R u7 Z725 7),Z5826,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R Z1945 u46 46) u54 54),(R (R Z7255 u28 28) u116 116),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,(R u57 (R u43 Z3032 43) 57),(R Z4574 u117 117)⟩,⟨⟨(R u84 Z1007 84),Z6745,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u121 Z2128 121),Z7572,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3500,(R Z5040 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5266 u86 86),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1077,Z6771,Z1077,Z1077⟩,⟨(R u108 (R (R Z2290 u76 76) u107 107) 108),Z7653,(R u108 (R (R Z2290 u76 76) u107 107) 108),(R u108 (R (R Z2290 u76 76) u107 107) 108)⟩,Z3594⟩,⟨⟨Z269,(R Z5536 u93 93),Z269,Z269⟩,⟨Z1556,Z6892,Z1556,Z1556⟩,(R (R (R Z2607 u116 116) u118 118) u122 122),Z3824⟩,⟨⟨(R u90 Z486 90),(R Z5702 u117 117),(R u90 Z486 90),(R u90 Z486 90)⟩,⟨Z1814,Z7075,Z1814,Z1814⟩,Z2876,(R Z4364 u91 91)⟩,⟨⟨(R (R Z806 u76 76) u78 78),Z5855,(R (R Z806 u76 76) u78 78),(R (R Z806 u76 76) u78 78)⟩,⟨(R u71 Z2007 71),Z7299,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R (R Z3235 u61 61) u64 64),Z4670⟩⟩,⟨⟨⟨Z35,(R (R Z5419 u91 91) u93 93),Z35,Z35⟩,⟨(R u71 Z1158 71),(R Z6808 u28 28),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2347 u125 125),(R Z7736 u28 28),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3649⟩,⟨⟨(R u71 Z325 71),(R Z5580 u93 93),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6919,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,Z2656,Z3862⟩,⟨⟨Z615,Z5742,Z615,Z615⟩,⟨Z1845,(R Z7186 u116 116),Z1845,Z1845⟩,(R (R (R Z2930 u116 116) u118 118) u128 128),(R Z4430 u96 96)⟩,⟨⟨(R u65 Z854 65),Z6029,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z2053,(R Z7444 u28 28),Z2053,Z2053⟩,Z3337,Z4730⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5458 u91 91),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z1227 84),(R Z6840 u28 28),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R Z2449 u107 107),Z7775,(R Z2449 u107 107),(R Z2449 u107 107)⟩,Z3713⟩,⟨⟨(R u7 Z341 7),(R Z5616 u96 96),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1724,Z6950,Z1724,Z1724⟩,Z2678,Z3886⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z5781,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1902,Z7227,Z1902,Z1902⟩,(R (R (R u121 Z2964 121) u122 122) u125 125),Z4502⟩,⟨⟨(R Z942 u20 20),Z6718,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z2080,(R Z7486 u116 116),Z2080,Z2080⟩,Z3390,(R (R Z4989 u78 78) u96 96)⟩⟩,⟨⟨⟨(R u84 Z186 84),(R Z5498 u91 91),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R (R u90 Z1338 90) u122 122),Z6863,(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨(R u57 Z2509 57),Z7822,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3775⟩,⟨⟨(R u1 Z398 1),Z5661,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1757,Z7042,Z1757,Z1757⟩,Z2836,(R Z4224 u86 86)⟩,⟨⟨(R u71 Z740 71),Z5835,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R (R Z1971 u110 110) u118 118),Z7267,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,(R u121 Z3046 121),Z4586⟩,⟨⟨(R u84 Z1017 84),Z6750,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R (R Z2162 u44 44) u46 46),(R Z7591 u28 28),(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,Z3517,(R Z5049 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5276 u86 86),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z1101 u30 30) u54 54),Z6780,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z2295,(R Z7658 u116 116),Z2295,Z2295⟩,Z3613⟩,⟨⟨(R (R Z297 u78 78) u86 86),(R Z5545 u93 93),(R (R Z297 u78 78) u86 86),(R (R Z297 u78 78) u86 86)⟩,⟨Z1566,Z6896,Z1566,Z1566⟩,(R (R (R Z2612 u116 116) u118 118) u122 122),Z3830⟩,⟨⟨(R (R Z540 u76 76) u91 91),Z5706,(R (R Z540 u76 76) u91 91),(R (R Z540 u76 76) u91 91)⟩,⟨Z1818,(R Z7118 u28 28),Z1818,Z1818⟩,Z2885,(R (R Z4372 u93 93) u96 96)⟩,⟨⟨(R (R (R Z810 u76 76) u78 78) u96 96),(R Z5859 u117 117),(R (R (R Z810 u76 76) u78 78) u96 96),(R (R (R Z810 u76 76) u78 78) u96 96)⟩,⟨(R u71 Z2016 71),Z7344,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R (R Z3258 u125 125) u128 128),Z4692⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5426 u91 91) u93 93),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u71 Z1167 71),Z6813,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u43 Z2406 43),(R Z7742 u28 28),(R u43 Z2406 43),(R u43 Z2406 43)⟩,Z3666⟩,⟨⟨(R u71 Z329 71),(R Z5590 u96 96),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u65 Z1689 65),Z6924,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R Z2660 u116 116),Z3868⟩,⟨⟨Z625,(R Z5748 u117 117),Z625,Z625⟩,⟨(R u108 Z1853 108),Z7194,(R u108 Z1853 108),(R u108 Z1853 108)⟩,(R u57 Z2940 57),(R Z4450 u96 96)⟩,⟨⟨Z883,Z6313,Z883,Z883⟩,⟨Z2062,Z7453,Z2062,Z2062⟩,Z3352,(R (R (R Z4952 u78 78) u91 91) u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5468 u91 91),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u57 Z1250 57),(R (R Z6846 u28 28) u116 116),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R Z2453 u107 107),(R Z7785 u116 116),(R Z2453 u107 107),(R Z2453 u107 107)⟩,Z3722⟩,⟨⟨(R u71 Z361 71),(R Z5636 u96 96),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1740,(R Z6980 u116 116),Z1740,Z1740⟩,(R Z2689 u20 20),Z3966⟩,⟨⟨(R u7 Z710 7),(R Z5785 u117 117),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1921 u117 117),(R Z7236 u116 116),(R Z1921 u117 117),(R Z1921 u117 117)⟩,Z3018,Z4532⟩,⟨⟨(R u84 Z950 84),Z6728,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u57 (R u43 Z2086 43) 57),Z7513,(R u57 (R u43 Z2086 43) 57),(R u57 (R u43 Z2086 43) 57)⟩,Z3446,(R Z4996 u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5506 u91 91),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1362 u28 28),Z6868,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u121 Z2541 121),Z7831,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3782⟩,⟨⟨(R u65 Z422 65),Z5685,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1761,Z7050,Z1761,Z1761⟩,Z2850,(R (R Z4314 u91 91) u93 93)⟩,⟨⟨(R u71 Z748 71),Z5841,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R (R Z1976 u110 110) u118 118),Z7275,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,(R (R Z3092 u44 44) u64 64),(R Z4636 u117 117)⟩,⟨⟨(R (R u84 Z1021 84) u116 116),(R Z6754 u28 28),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R u108 Z2177 108),Z7599,(R u108 Z2177 108),(R u108 Z2177 108)⟩,Z3545,(R Z5054 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5296 u86 86),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u7 Z1137 7),Z6790,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R Z2318 u46 46) u61 61),Z7699,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3617⟩,⟨⟨(R u7 Z315 7),(R Z5566 u93 93),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R (R Z1601 u91 91) u93 93) u96 96),Z6901,(R (R (R Z1601 u91 91) u93 93) u96 96),(R (R (R Z1601 u91 91) u93 93) u96 96)⟩,Z2623,Z3837⟩,⟨⟨(R u12 Z547 12),(R Z5713 u117 117),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨Z1824,Z7153,Z1824,Z1824⟩,(R (R Z2900 u54 54) u64 64),(R Z4394 u93 93)⟩,⟨⟨(R u1 Z823 1),(R Z5863 u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u71 Z2022 71),(R Z7413 u28 28),(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3317,Z4702⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5433 u91 91) u96 96),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u71 Z1174 71),Z6821,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u43 Z2413 43),(R Z7754 u28 28),(R u43 Z2413 43),(R u43 Z2413 43)⟩,Z3677⟩,⟨⟨(R u71 Z333 71),(R Z5595 u96 96),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u65 Z1698 65),Z6935,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R Z2664 u116 116),Z3876⟩,⟨⟨(R (R Z649 u78 78) u93 93),Z5768,(R (R Z649 u78 78) u93 93),(R (R Z649 u78 78) u93 93)⟩,⟨(R u108 Z1862 108),Z7201,(R u108 Z1862 108),(R u108 Z1862 108)⟩,(R u57 Z2947 57),(R Z4462 u96 96)⟩,⟨⟨(R u90 (R u84 Z904 84) 90),Z6581,(R u90 (R u84 Z904 84) 90),(R u90 (R u84 Z904 84) 90)⟩,⟨Z2071,Z7461,Z2071,Z2071⟩,Z3372,(R (R Z4965 u78 78) u91 91)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z5488 u91 91),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u90 Z1316 90),Z6851,(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),(R Z7796 u116 116),(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,Z3738⟩,⟨⟨(R u71 Z365 71),(R Z5642 u96 96),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1746,(R Z6993 u28 28),Z1746,Z1746⟩,(R (R Z2740 u54 54) u61 61),(R Z4082 u78 78)⟩,⟨⟨(R u7 Z719 7),Z5817,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1925,(R Z7250 u28 28),Z1925,Z1925⟩,(R u57 Z3022 57),Z4558⟩,⟨⟨(R u84 Z999 84),Z6737,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u121 Z2115 121),Z7532,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3458,(R Z5034 u78 78)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z5511 u93 93) u96 96),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u90 (R u84 Z1435 84) 90),Z6884,(R u90 (R u84 Z1435 84) 90),(R u90 (R u84 Z1435 84) 90)⟩,⟨(R Z2556 u117 117),(R Z7846 u116 116),(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3800⟩,⟨⟨(R u65 Z430 65),(R Z5694 u117 117),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u43 Z1773 43),Z7059,(R u43 Z1773 43),(R u43 Z1773 43)⟩,Z2859,(R Z4322 u91 91)⟩,⟨⟨(R u12 Z764 12),(R Z5847 u117 117),(R u12 Z764 12),(R u12 Z764 12)⟩,⟨(R u7 Z1986 7),(R Z7290 u116 116),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u108 Z3107 108),Z4652⟩,⟨⟨Z1041,Z6758,Z1041,Z1041⟩,⟨(R u43 Z2207 43),(R Z7621 u116 116),(R u43 Z2207 43),(R u43 Z2207 43)⟩,Z3551,(R (R Z5233 u86 86) u93 93)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20282 ok20282)
