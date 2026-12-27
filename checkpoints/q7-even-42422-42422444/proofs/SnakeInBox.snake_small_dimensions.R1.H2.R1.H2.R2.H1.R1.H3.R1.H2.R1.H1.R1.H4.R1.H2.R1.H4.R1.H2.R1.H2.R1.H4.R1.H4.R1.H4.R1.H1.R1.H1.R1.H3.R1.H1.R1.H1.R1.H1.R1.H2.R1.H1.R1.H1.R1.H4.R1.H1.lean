import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1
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
private def s32654 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1008900880973791243) (lf 57349) (lf 57349)) (node (lf 29140078338053) (lf 837768492509249588) (lf 29140078338053) (lf 29140078338053)) (node (lf 1613893) (lf 134699302060040) (lf 1613893) (lf 1613893)) (node (lf 57181383442500) (lf 7305604288900155785236) (lf 57181383442500) (lf 57181383442500))) (node (node (lf 221195) (lf 1116998269764829248) (lf 221195) (lf 221195)) (node (lf 26391299309604) (lf 9150503897146556252218) (lf 26391299309604) (lf 26391299309604)) (node (lf 57729796874249) (lf 134703463465030) (lf 57729796874249) (lf 57729796874249)) (node (lf 16175194319) (lf 909828290133966874) (lf 16175194319) (lf 16175194319))) (node (node (lf 792721505079361672) (lf 123152416636939) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 132503030833297) (lf 8265096218100487585864) (lf 132503030833297) (lf 132503030833297)) (node (lf 62128917192777) (lf 7305604282303086018568) (lf 62128917192777) (lf 62128917192777)) (node (lf 3227907) (lf 909828291207708714) (lf 3227907) (lf 3227907))) (node (node (lf 18143888236557) (lf 123151745466396) (lf 18143888236557) (lf 18143888236557)) (node (lf 105015911276699) (lf 8855464092651374805076) (lf 105015911276699) (lf 105015911276699)) (node (lf 1117015867454554312) (lf 6272559594774731063308) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 3211591))) (node (node (node (lf 1138823) (lf 954862086377865268) (lf 1138823) (lf 1138823)) (node (lf 125905692565637) (lf 9150485879449511854132) (lf 125905692565637) (lf 125905692565637)) (node (lf 125908377182403) (lf 1103478675661520916) (lf 125908377182403) (lf 125908377182403)) (node (lf 61029942616103) (lf 7305658332095684329492) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 774698310208405636) (lf 1080973870792310856) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 6936768500368374268044) (lf 1116994970223198266) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 58829979639883) (lf 134704670638160) (lf 58829979639883) (lf 58829979639883)) (node (lf 132507124990128) (lf 972878685319921696) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 29139004465171) (lf 131950724382826) (lf 29139004465171) (lf 29139004465171)) (node (lf 12550824083) (lf 981894677043822664) (lf 12550824083) (lf 12550824083)) (node (lf 1744981) (lf 8191102041038283653128) (lf 1744981) (lf 1744981)) (node (lf 3162383) (lf 7305793455477668479024) (lf 3162383) (lf 3162383))) (node (node (lf 6375596055) (lf 1117024657037197340) (lf 6375596055) (lf 6375596055)) (node (lf 35738356244527) (lf 1035953265466703958) (lf 35738356244527) (lf 35738356244527)) (node (lf 122060489244826) (lf 828747003226963980) (lf 122060489244826) (lf 122060489244826)) (lf 3228009))) (node (node (node (lf 1409392645) (lf 864793392365174842) (lf 1409392645) (lf 1409392645)) (node (lf 12416589991) (lf 1008905279020646452) (lf 12416589991) (lf 12416589991)) (node (lf 1630279) (lf 134700241584150) (lf 1630279) (lf 1630279)) (node (lf 57731273498697) (lf 855765300040679444) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 1187979) (lf 116557561380948) (lf 1187979) (lf 1187979)) (node (lf 7449600047) (lf 8043735284817523802176) (lf 7449600047) (lf 7449600047)) (node (lf 43985633099788) (lf 630578719991365640) (lf 43985633099788) (lf 43985633099788)) (node (lf 1728691) (lf 972878685588357156) (lf 1728691) (lf 1728691))) (node (node (lf 10256777031044682629126) (lf 1026919677798285340) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 12416606375) (lf 1117002666804592712) (lf 12416606375) (lf 12416606375)) (node (lf 52232775721031) (lf 891813890416492552) (lf 52232775721031) (lf 52232775721031)) (node (lf 3326235) (lf 1071965575314260038) (lf 3326235) (lf 3326235))) (node (node (lf 6509830173) (lf 8486403088396713525292) (lf 6509830173) (lf 6509830173)) (node (lf 35738356162593) (lf 1117012562409242714) (lf 35738356162593) (lf 35738356162593)) (node (lf 15101321375) (lf 6494019602851450667020) (lf 15101321375) (lf 15101321375)) (lf 102263909990428))) (node (node (node (lf 1105927) (lf 900825487650652224) (lf 1105927) (lf 1105927)) (node (lf 58827831877675) (lf 9150620987438333214772) (lf 58827831877675) (lf 58827831877675)) (node (lf 57729259987013) (lf 134702523793446) (lf 57729259987013) (lf 57729259987013)) (node (lf 16175177957) (lf 882787995705966614) (lf 16175177957) (lf 16175177957))) (node (node (lf 1140957193) (lf 131950455947350) (lf 1140957193) (lf 1140957193)) (node (lf 62126769446929) (lf 9150611986836148224064) (lf 62126769446929) (lf 62126769446929)) (node (lf 5302214727) (lf 7010438362724686807048) (lf 5302214727) (lf 5302214727)) (node (lf 16712106168) (lf 972878685722574886) (lf 16712106168) (lf 16712106168))) (node (node (lf 50029859676187) (lf 1026930672914726940) (lf 50029859676187) (lf 50029859676187)) (node (lf 2039993) (lf 1117004865827848268) (lf 2039993) (lf 2039993)) (node (lf 5973401673) (lf 891787498379329544) (lf 5973401673) (lf 5973401673)) (node (lf 3244331) (lf 107759119499332) (lf 3244331) (lf 3244331))) (node (node (lf 1335331) (lf 1008900880974135340) (lf 1335331) (lf 1335331)) (node (lf 869299194036617376) (lf 9150666050922397696102) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 123709958062240) (lf 972878683977744396) (lf 123709958062240) (lf 123709958062240)) (lf 136347495137291)))) (node (node (node (node (lf 548869) (lf 94565113888779) (lf 548869) (lf 548869)) (node (lf 10773348927598900822020) (lf 8043645206227906461748) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 55531042054213) (lf 1103475376589717516) (lf 55531042054213) (lf 55531042054213)) (node (lf 130307497681093) (lf 693635713455046676) (lf 130307497681093) (lf 130307497681093))) (node (node (lf 1269899) (lf 954873081494143048) (lf 1269899) (lf 1269899)) (node (lf 97318390292645) (lf 1008908577555529786) (lf 97318390292645) (lf 97318390292645)) (node (lf 119310502125705) (lf 16443179112) (lf 119310502125705) (lf 119310502125705)) (node (lf 1080995317645164718) (lf 7453376403172240179226) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 1812127763) (lf 1117015862219309152) (lf 1812127763) (lf 1812127763)) (node (lf 132504104607889) (lf 8855392028460266979400) (lf 132504104607889) (lf 132504104607889)) (node (lf 101553901350691461298454544) (lf 7305631303900850290696) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 3350935) (lf 7453376411968333201450) (lf 3350935) (lf 3350935))) (node (node (lf 17594132414476) (lf 131948912230428) (lf 17594132414476) (lf 17594132414476)) (node (lf 855787295844221082) (lf 1117009263874359380) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 136354476007624) (lf 7231790286609372577804) (lf 136354476007624) (lf 136354476007624)) (lf 3342663))) (node (node (node (lf 1204363) (lf 1026919677798285323) (lf 1204363) (lf 1204363)) (node (lf 1324114368157466630) (lf 8486421107193269551156) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 125908377215173) (lf 1103490770289606676) (lf 125908377215173) (lf 125908377215173)) (node (lf 131407143526599) (lf 7453250299084138692628) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 918828891447050372) (lf 1117002668079775816) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 8707709974640019669132) (lf 900825484362317888) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 120410282221763) (lf 1103512765085892696) (lf 120410282221763) (lf 120410282221763)) (node (lf 974947) (lf 891800694129475616) (lf 974947) (lf 974947))) (node (node (lf 5704687637) (lf 1117024658043895920) (lf 5704687637) (lf 5704687637)) (node (lf 29140413874196) (lf 8486511190180933402696) (lf 29140413874196) (lf 29140413874196)) (node (lf 46734747664404) (lf 7010528434717234380808) (lf 46734747664404) (lf 46734747664404)) (node (lf 3293455) (lf 8781560002974881234992) (lf 3293455) (lf 3293455))) (node (node (lf 12819112095) (lf 8486313016404165951532) (lf 12819112095) (lf 12819112095)) (node (lf 1432179320012783646) (lf 126450951569494) (lf 1432179320012783646) (lf 1432179320012783646)) (node (lf 1826911) (lf 8781343810401557757964) (lf 1826911) (lf 1826911)) (lf 3244399))) (node (node (node (lf 4630814725) (lf 954865384912748602) (lf 4630814725) (lf 4630814725)) (node (lf 11879620745) (lf 1080962874132316212) (lf 11879620745) (lf 11879620745)) (node (lf 98531217821735768226848774) (lf 134702523744288) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 66528037642341) (lf 909808493958610964) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1695889) (lf 1080980468130512980) (lf 1695889) (lf 1695889)) (node (lf 16040468655) (lf 1026926274868330560) (lf 16040468655) (lf 16040468655)) (node (lf 112713566560397) (lf 5534689829625983565832) (lf 112713566560397) (lf 112713566560397)) (node (lf 2007253) (lf 6494019617145101828134) (lf 2007253) (lf 2007253))) (node (node (lf 1543675913) (lf 1116991671687872540) (lf 1543675913) (lf 1543675913)) (node (lf 12819259559) (lf 8855392030659290234956) (lf 12819259559) (lf 12819259559)) (node (lf 47834326425623) (lf 999900281473581064) (lf 47834326425623) (lf 47834326425623)) (node (lf 3293473) (lf 12348883024) (lf 3293473) (lf 3293473))) (node (node (lf 4362346513) (lf 7822338316140471222316) (lf 4362346513) (lf 4362346513)) (node (lf 35738289045536) (lf 8855464099248444571744) (lf 35738289045536) (lf 35738289045536)) (node (lf 1843297) (lf 7453250294686092181516) (lf 1843297) (lf 1843297)) (lf 109960491499548))) (node (node (node (lf 581639) (lf 954868683179196480) (lf 581639) (lf 581639)) (node (lf 102816082665643) (lf 864793388808405050) (lf 102816082665643) (lf 102816082665643)) (node (lf 44535120453641) (lf 134701315325990) (lf 44535120453641) (lf 44535120453641)) (node (lf 15906676909) (lf 6272613645666841002010) (lf 15906676909) (lf 15906676909))) (node (node (lf 2214731785) (lf 1008926172627337306) (lf 2214731785) (lf 2214731785)) (node (lf 11216124835161333661712) (lf 9150666030031676768320) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 7449731143) (lf 675614716265152520) (lf 7449731143) (lf 7449731143)) (node (lf 2007229) (lf 7305793449980110340134) (lf 2007229) (lf 2007229))) (node (node (lf 85232590831888008332066826) (lf 1117002666804314140) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1531963) (lf 1026937269984608340) (lf 1531963) (lf 1531963)) (node (lf 6510288981) (lf 8781541966586139164680) (lf 6510288981) (lf 6510288981)) (node (lf 3244337) (lf 972886377069412422) (lf 3244337) (lf 3244337))) (node (node (lf 6644080675) (lf 8486484153190006341676) (lf 6644080675) (lf 6644080675)) (node (lf 5033730115) (lf 1103464381204840456) (lf 5033730115) (lf 5033730115)) (node (lf 7181475939) (lf 7453376395475658784780) (lf 7181475939) (lf 7181475939)) (lf 837764098019508268)))) (node (node (node (node (lf 286739) (lf 1116987273641295879) (lf 286739) (lf 286739)) (node (lf 125905692565667) (lf 7527172400960118521908) (lf 125905692565667) (lf 125905692565667)) (node (lf 97926090784102505085681668) (lf 1103490769752735756) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1099008066820260036) (lf 7453205263087864905748) (lf 1099008066820260036) (lf 1099008066820260036))) (node (node (lf 42334217805837) (lf 1008916276754251848) (lf 42334217805837) (lf 42334217805837)) (node (lf 95119232770189) (lf 1116994970223034426) (lf 95119232770189) (lf 95119232770189)) (node (lf 972888033719779464) (lf 134703328395332) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 62129856716849) (lf 828753601639006240) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 14161191059) (lf 1080989264223535204) (lf 14161191059) (lf 14161191059)) (node (lf 3557187603) (lf 1026930672914841672) (lf 3557187603) (lf 3557187603)) (node (lf 6107603027) (lf 6272631650169745866760) (lf 6107603027) (lf 6107603027)) (node (lf 3293449) (lf 909820588586516522) (lf 3293449) (lf 3293449))) (node (node (lf 2214846491) (lf 1117012562409111580) (lf 2214846491) (lf 2214846491)) (node (lf 12953559227) (lf 1035947767908483158) (lf 12953559227) (lf 12953559227)) (node (lf 51683154083866) (lf 7969660049559096819724) (lf 51683154083866) (lf 51683154083866)) (lf 3211601))) (node (node (node (lf 1597587) (lf 98965375500340) (lf 1597587) (lf 1597587)) (node (lf 1433767) (lf 8043735278220454035508) (lf 1433767) (lf 1433767)) (node (lf 125907840311429) (lf 1103512760522489876) (lf 125907840311429) (lf 125907840311429)) (node (lf 130857387704518) (lf 792714905257377812) (lf 130857387704518) (lf 130857387704518))) (node (node (lf 647185) (lf 1026932871938015243) (lf 647185) (lf 647185)) (node (lf 3288719399) (lf 8486403099391829803072) (lf 3288719399) (lf 3288719399)) (node (lf 981896882577490058) (lf 5682227753418909384712) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 811059) (lf 828755800930730020) (lf 811059) (lf 811059))) (node (node (lf 98966046916740) (lf 94563771711516) (lf 98966046916740) (lf 98966046916740)) (node (lf 101716973625493) (lf 8486529204579442917448) (lf 101716973625493) (lf 101716973625493)) (node (lf 117112149942421) (lf 8191120055436793167880) (lf 117112149942421) (lf 117112149942421)) (node (lf 3277079) (lf 972881985465417790) (lf 3277079) (lf 3277079))) (node (node (lf 14966579355) (lf 7379562415175108132908) (lf 14966579355) (lf 14966579355)) (node (lf 12953575599) (lf 136347495776342) (lf 12953575599) (lf 12953575599)) (node (lf 105784551419033653416149022) (lf 7453205258689818394636) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3252619))) (node (node (node (lf 13221568645) (lf 1026922978950807610) (lf 13221568645) (lf 13221568645)) (node (lf 96768164659336) (lf 9150566944242804670516) (lf 96768164659336) (lf 96768164659336)) (node (lf 927851487757353094) (lf 1103500666699710496) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 13282160193960349040712) (lf 828750302432985110) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 1302663) (lf 119856096297046) (lf 1302663) (lf 1302663)) (node (lf 12819226791) (lf 1116998268757917760) (lf 12819226791) (lf 12819226791)) (node (lf 129756131049612) (lf 666607517010395144) (lf 129756131049612) (lf 129756131049612)) (node (lf 7986798679) (lf 8781415882289246978086) (lf 7986798679) (lf 7986798679))) (node (node (lf 5972877321) (lf 981890277923356700) (lf 5972877321) (lf 5972877321)) (node (lf 104465954128022) (lf 1035940071327055948) (lf 104465954128022) (lf 104465954128022)) (node (lf 53332287348821) (lf 7453340364479616499720) (lf 53332287348821) (lf 53332287348821)) (node (lf 3162407) (lf 122058139566174) (lf 3162407) (lf 3162407))) (node (node (lf 123708011454623) (lf 8486421102795223040044) (lf 123708011454623) (lf 123708011454623)) (node (lf 106115691389089) (lf 1117015860944126048) (lf 106115691389089) (lf 106115691389089)) (node (lf 53332622901328) (lf 765688909446594572) (lf 53332622901328) (lf 53332622901328)) (lf 119856096296988))) (node (node (node (lf 1630343) (lf 1026926274868150283) (lf 1630343) (lf 1630343)) (node (lf 837765199746654346) (lf 900822185827434554) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 48933703852101) (lf 134702523875376) (lf 48933703852101) (lf 48933703852101)) (node (lf 62129856929895) (lf 828753601236353050) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 5436088337) (lf 1035947767908483083) (lf 5436088337) (lf 5436088337)) (node (lf 12953460911) (lf 8265060189303468556360) (lf 12953460911) (lf 12953460911)) (node (lf 14966972615) (lf 5903651732698609958920) (lf 14966972615) (lf 14966972615)) (node (lf 1949918) (lf 828759099868315690) (lf 1949918) (lf 1949918))) (node (node (lf 120407194820755) (lf 981901273039798300) (lf 120407194820755) (lf 120407194820755)) (node (lf 34088820293674) (lf 1117009263874195540) (lf 34088820293674) (lf 34088820293674)) (node (lf 66526963769417) (lf 74773770665992) (lf 66526963769417) (lf 66526963769417)) (node (lf 3277119) (lf 1071965570348154950) (lf 3277119) (lf 3277119))) (node (node (lf 12013838499) (lf 9150593961442522431532) (lf 12013838499) (lf 12013838499)) (node (lf 14161584323) (lf 1103478674856214536) (lf 14161584323) (lf 14161584323)) (node (lf 15369789603) (lf 828744804740546580) (lf 15369789603) (lf 15369789603)) (lf 900814492802809900)))) (node (node (node (node (lf 1138821) (lf 864790093561856052) (lf 1138821) (lf 1138821)) (node (lf 12148056197) (lf 8265042163909842763828) (lf 12148056197) (lf 12148056197)) (node (lf 112713432342723) (lf 1103464382010146836) (lf 112713432342723) (lf 112713432342723)) (node (lf 1099008066820014244) (lf 6272631656766815633428) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 81000834017453136398098442) (lf 1035937874518523976) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 97318390243469) (lf 9150593969139103825978) (lf 97318390243469) (lf 97318390243469)) (node (lf 50033081294923) (lf 1103500669249847366) (lf 50033081294923) (lf 50033081294923)) (node (lf 62129789599792) (lf 7453250305681208459296) (lf 62129789599792) (lf 62129789599792))) (node (node (lf 12013756563) (lf 126453166194790) (lf 12013756563) (lf 12013756563)) (node (lf 1532083) (lf 1117002666804428872) (lf 1532083) (lf 1532083)) (node (lf 14295916691) (lf 6272640657369000624136) (lf 14295916691) (lf 14295916691)) (node (lf 3244301) (lf 972878686393663536) (lf 3244301) (lf 3244301))) (node (node (lf 2080595991) (lf 1080989262411497500) (lf 2080595991) (lf 2080595991)) (node (lf 12953559213) (lf 1026943867054456918) (lf 12953559213) (lf 12953559213)) (node (lf 122610245066907) (lf 5903633720499123699724) (lf 122610245066907) (lf 122610245066907)) (lf 3342673))) (node (node (node (lf 872488965) (lf 1116991672695062580) (lf 872488965) (lf 872488965)) (node (lf 15503581351) (lf 954862084163272756) (lf 15503581351) (lf 15503581351)) (node (lf 8412634141899923931268) (lf 1103489670912180246) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 130857387475110) (lf 101165002522644) (lf 130857387475110) (lf 130857387475110))) (node (node (lf 385055) (lf 1080976070084001868) (lf 385055) (lf 385055)) (node (lf 4228243499) (lf 8043699256020504772672) (lf 4228243499) (lf 4228243499)) (node (lf 44535388921869) (lf 6493884492663606050824) (lf 44535388921869) (lf 44535388921869)) (node (lf 2007251) (lf 765702103586127908) (lf 2007251) (lf 2007251))) (node (node (lf 954862087049461892) (lf 900818886352863260) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 9002839869819446395028) (lf 1035937872572366920) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9002984002601856041108) (lf 7305703361494888349704) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3195163) (lf 909835988728627270) (lf 3195163) (lf 3195163))) (node (node (lf 1318945) (lf 7822320301741961707564) (lf 1318945) (lf 1318945)) (node (lf 12819325087) (lf 9150593986731289870426) (lf 12819325087) (lf 12819325087)) (node (lf 123710025195727) (lf 7969732107153134878732) (lf 123710025195727) (lf 123710025195727)) (lf 9060401163))) (node (node (node (lf 11074183301) (lf 1080966174479351866) (lf 11074183301) (lf 11074183301)) (node (lf 1400875) (lf 8855464075059188760628) (lf 1400875) (lf 1400875)) (node (lf 1035941177349128326) (lf 1103478676735262756) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 60480320979018) (lf 8781442895090918227990) (lf 60480320979018) (lf 60480320979018))) (node (node (lf 1695903) (lf 126452897726550) (lf 1695903) (lf 1695903)) (node (lf 35737416622125) (lf 8855419045659984740416) (lf 35737416622125) (lf 35737416622125)) (node (lf 5436465227) (lf 5682272789415183171592) (lf 5436465227) (lf 5436465227)) (node (lf 8121139304) (lf 882806693175001126) (lf 8121139304) (lf 8121139304))) (node (node (lf 5972959241) (lf 954873077803057180) (lf 5972959241) (lf 5972959241)) (node (lf 12953526453) (lf 9150593979034708475980) (lf 12953526453) (lf 12953526453)) (node (lf 53332287348809) (lf 7969876220142187741192) (lf 53332287348809) (lf 53332287348809)) (node (lf 3309863) (lf 8191246189211708604484) (lf 3309863) (lf 3309863))) (node (node (lf 123158188531870) (lf 8486457131592242069548) (lf 123158188531870) (lf 123158188531870)) (node (lf 106115288670369) (lf 1080989262411546724) (lf 106115288670369) (lf 106115288670369)) (node (lf 123710025179297) (lf 792710507210866700) (lf 123710025179297) (lf 123710025179297)) (lf 126453166161948))) (node (node (node (lf 13490069641) (lf 105562176831552) (lf 13490069641) (lf 13490069641)) (node (lf 26941055131685) (lf 8486403096093294919738) (lf 26941055131685) (lf 26941055131685)) (node (lf 48933166948361) (lf 134701986414640) (lf 48933166948361) (lf 48933166948361)) (node (lf 13503521126143666798638) (lf 7453250302382673575962) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 11879456909) (lf 1117012562409111559) (lf 11879456909) (lf 11879456909)) (node (lf 11879686289) (lf 8855355999663247949896) (lf 11879686289) (lf 11879686289)) (node (lf 62128917192783) (lf 6493947543058389352456) (lf 62128917192783) (lf 62128917192783)) (node (lf 15973728446) (lf 7969786166841337839658) (lf 15973728446) (lf 15973728446))) (node (node (lf 981871590588432522) (lf 116555346771996) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 105016045559979) (lf 8486511196778003169364) (lf 105016045559979) (lf 105016045559979)) (node (lf 123709622493385) (lf 5682263784414951669772) (lf 123709622493385) (lf 123709622493385)) (node (lf 3195205) (lf 1071975465952673872) (lf 3195205) (lf 3195205))) (node (node (lf 15235113123) (lf 9150620983040286703660) (lf 15235113123) (lf 15235113123)) (node (lf 15235342531) (lf 1103490769484300296) (lf 15235342531) (lf 15235342531)) (node (lf 1876069) (lf 675621314945531924) (lf 1876069) (lf 1876069)) (lf 954857688331354156))))) (node (node (node (node (node (lf 90117) (lf 1008900883859898412) (lf 90117) (lf 90117)) (node (lf 55528894341157) (lf 8486340042399976734772) (lf 55528894341157) (lf 55528894341157)) (node (lf 55530505150531) (lf 1103512759717183496) (lf 55530505150531) (lf 55530505150531)) (node (lf 57181383442468) (lf 7453178241490100633620) (lf 57181383442468) (lf 57181383442468))) (node (node (lf 352267) (lf 1116998268757737483) (lf 352267) (lf 352267)) (node (lf 26391299309580) (lf 8265096210403906191418) (lf 26391299309580) (lf 26391299309580)) (node (lf 57730333745161) (lf 134703731900490) (lf 57730333745161) (lf 57730333745161)) (node (lf 16175194287) (lf 101165405175834) (lf 16175194287) (lf 16175194287))) (node (node (lf 1204243) (lf 123154631311456) (lf 1204243) (lf 1204243)) (node (lf 12953460881) (lf 8412670170690432434248) (lf 12953460881) (lf 12953460881)) (node (lf 101553310987325458780586000) (lf 7453178234893030866952) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3252619) (lf 101166479114282) (lf 3252619) (lf 3252619))) (node (node (lf 15944730714125) (lf 125351037157404) (lf 15944730714125) (lf 15944730714125)) (node (lf 105015911211163) (lf 9150611997831264501844) (lf 105015911211163) (lf 105015911211163)) (node (lf 123159866671304) (lf 6493920523659648335884) (lf 123159866671304) (lf 123159866671304)) (lf 3227975))) (node (node (node (lf 1204359) (lf 98961818288135) (lf 1204359) (lf 1204359)) (node (lf 8412526040113556504708) (lf 7822338320538517733428) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 117111747322053) (lf 134702523645972) (lf 117111747322053) (lf 117111747322053)) (node (lf 57731273252903) (lf 6494019607249497178132) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 918813498284261508) (lf 1117002666804314119) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 8707709976289488486564) (lf 9150666026733141884986) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 99739700883462732043010058) (lf 16442523728) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 132507124990128) (lf 101165808025632) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 46732801122323) (lf 136347495776267) (lf 46732801122323) (lf 46732801122323)) (node (lf 1482805) (lf 8855419050058031251528) (lf 1482805) (lf 1482805)) (node (lf 48933972254741) (lf 747672311913824264) (lf 48933972254741) (lf 48933972254741)) (node (lf 3211535) (lf 882802289357127728) (lf 3211535) (lf 3211535))) (node (node (lf 6375858207) (lf 7379508371979579588652) (lf 6375858207) (lf 6375858207)) (node (lf 35738356244511) (lf 125351439925334) (lf 35738356244511) (lf 35738356244511)) (node (lf 122060489179290) (lf 7305604284502109274124) (lf 122060489179290) (lf 122060489179290)) (lf 3309929))) (node (node (node (lf 2483134469) (lf 900822189384204346) (lf 2483134469) (lf 2483134469)) (node (lf 11879637129) (lf 1026919677798563892) (lf 11879637129) (lf 11879637129)) (node (lf 56630687899719) (lf 1103512760656707606) (lf 56630687899719) (lf 56630687899719)) (node (lf 66528037642343) (lf 891794095449096212) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1187975) (lf 1026937272601968724) (lf 1187975) (lf 1187975)) (node (lf 11879702699) (lf 8486457142587358347328) (lf 11879702699) (lf 11879702699)) (node (lf 42336164282380) (lf 8190984947447971807240) (lf 42336164282380) (lf 42336164282380)) (node (lf 134155586912434) (lf 101166076461092) (lf 134155586912434) (lf 134155586912434))) (node (node (lf 10671546515) (lf 1035926877187244060) (lf 10671546515) (lf 10671546515)) (node (lf 12819308711) (lf 9150666034429723279432) (lf 12819308711) (lf 12819308711)) (node (lf 65427317923927) (lf 909828288926007304) (lf 65427317923927) (lf 65427317923927)) (node (lf 3178785) (lf 111063023091786) (lf 3178785) (lf 3178785))) (node (node (lf 35736342732817) (lf 900814490588217388) (lf 35736342732817) (lf 35736342732817)) (node (lf 35738289045536) (lf 9150666044325327929434) (lf 35738289045536) (lf 35738289045536)) (node (lf 14967070927) (lf 828755799320117260) (lf 14967070927) (lf 14967070927)) (lf 105562176487452))) (node (node (node (lf 73735) (lf 918839886160166976) (lf 73735) (lf 73735)) (node (lf 90067113590792198824411146) (lf 1116991671688314932) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 40136939708425) (lf 1103490771497566246) (lf 40136939708425) (lf 40136939708425)) (node (lf 16175177933) (lf 891795194960723990) (lf 16175177933) (lf 16175177933))) (node (node (lf 2214731789) (lf 131950724382806) (lf 2214731789) (lf 2214731789)) (node (lf 11215908654132681342992) (lf 1035933474525855808) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 6375989323) (lf 7231799291609604079624) (lf 6375989323) (lf 6375989323)) (node (lf 136905573990584) (lf 999900283486847014) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 50029725442067) (lf 1035937872303685660) (lf 50029725442067) (lf 50029725442067)) (node (lf 12953526453) (lf 9150666036628746534988) (lf 12953526453) (lf 12953526453)) (node (lf 8120901719) (lf 7969885227341442498568) (lf 8120901719) (lf 8120901719)) (node (lf 3309867) (lf 972885278631592004) (lf 3309867) (lf 3309867))) (node (node (lf 2617548835) (lf 1026915279752052780) (lf 2617548835) (lf 2617548835)) (node (lf 869298094524989600) (lf 1117024657037197418) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 15101264032) (lf 101164465848332) (lf 15101264032) (lf 15101264032)) (lf 136348770959388)))) (node (node (node (node (lf 155659) (lf 94567328989228) (lf 155659) (lf 155659)) (node (lf 11611185315) (lf 8412580087702768582708) (lf 11611185315) (lf 11611185315)) (node (lf 55531042086981) (lf 1103478675124649996) (lf 55531042086981) (lf 55531042086981)) (node (lf 130307497681061) (lf 8781343814799604269076) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 1400971) (lf 109960223178824) (lf 1400971) (lf 1400971)) (node (lf 103915728511147) (lf 1026922976333447226) (lf 103915728511147) (lf 103915728511147)) (node (lf 119310502109321) (lf 134706147819630) (lf 119310502109321) (lf 119310502109321)) (node (lf 1974385) (lf 891797395594592282) (lf 1974385) (lf 1974385))) (node (node (lf 10134659219) (lf 1035953267949748324) (lf 10134659219) (lf 10134659219)) (node (lf 8855301943827497320592) (lf 9150539933640156676168) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 101553901350691461164236816) (lf 720650712538939400) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 3178761) (lf 891806190077001770) (lf 3178761) (lf 3178761))) (node (node (lf 15944663597068) (lf 136347495612444) (lf 15944663597068) (lf 15944663597068)) (node (lf 855787295844155546) (lf 9150666041026793046100) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 1794139) (lf 7305577262904345001996) (lf 1794139) (lf 1794139)) (lf 3162443))) (node (node (node (lf 1335435) (lf 1026919680415924276) (lf 1335435) (lf 1335435)) (node (lf 1324114368627269638) (lf 8855355988668131672116) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 117111478853765) (lf 134700107169812) (lf 117111478853765) (lf 117111478853765)) (node (lf 131407143526567) (lf 765693305882492948) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 139275) (lf 112159246434380) (lf 139275) (lf 139275)) (node (lf 8707709976289488437388) (lf 8043681241621995257920) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8043708269824413548682) (lf 134705073422430) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 974931) (lf 7969903254934091546656) (lf 974931) (lf 974931))) (node (node (lf 46732801187861) (lf 1117024658312331376) (lf 46732801187861) (lf 46732801187861)) (node (lf 3557064724) (lf 1008916274808094792) (lf 3557064724) (lf 3557064724)) (node (lf 48384216432660) (lf 7305676339897124077576) (lf 48384216432660) (lf 48384216432660)) (node (lf 3326223) (lf 972874282441506864) (lf 3326223) (lf 3326223))) (node (node (lf 14966595743) (lf 9150395803058917769260) (lf 14966595743) (lf 14966595743)) (node (lf 12953575611) (lf 1080990361923141718) (lf 12953575611) (lf 12953575611)) (node (lf 53332690034775) (lf 6272613637970259607564) (lf 53332690034775) (lf 53332690034775)) (lf 3285391))) (node (node (node (lf 9463472261) (lf 102263641784378) (lf 9463472261) (lf 9463472261)) (node (lf 12416491657) (lf 1116991671688151092) (lf 12416491657) (lf 12416491657)) (node (lf 98531217821735768159698950) (lf 1103489671583268896) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 62129454227529) (lf 999880487445594132) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 1302667) (lf 1117009264881107028) (lf 1302667) (lf 1302667)) (node (lf 11745452199) (lf 1035933474257289280) (lf 11745452199) (lf 11745452199)) (node (lf 130305886822541) (lf 5682263782215928414216) (lf 130305886822541) (lf 130305886822541)) (node (lf 2007221) (lf 828755801064947750) (lf 2007221) (lf 2007221))) (node (node (lf 5972877333) (lf 900822184887795740) (lf 5972877333) (lf 5972877333)) (node (lf 12819259543) (lf 9150539935839179931724) (lf 12819259543) (lf 12819259543)) (node (lf 52232641372183) (lf 101164197412872) (lf 52232641372183) (lf 52232641372183)) (node (lf 3178789) (lf 130854232637520) (lf 3178789) (lf 3178789))) (node (node (lf 6510092321) (lf 918828887755554860) (lf 6510092321) (lf 6510092321)) (node (lf 4362469408) (lf 9150612004428334268512) (lf 4362469408) (lf 4362469408)) (node (lf 53332690018385) (lf 765688907835981836) (lf 53332690018385) (lf 53332690018385)) (lf 112159514787868))) (node (node (node (lf 1122439) (lf 105562176667712) (lf 1122439) (lf 1122439)) (node (lf 102815948431523) (lf 9150449853951027707962) (lf 102815948431523) (lf 102815948431523)) (node (lf 57730333745223) (lf 1103512761730449446) (lf 57730333745223) (lf 57730333745223)) (node (lf 15906480301) (lf 828750302701420570) (lf 15906480301) (lf 15906480301))) (node (node (lf 3288473609) (lf 1026940568519524359) (lf 3288473609) (lf 3288473609)) (node (lf 11879702701) (lf 7822338331533634011208) (lf 11879702701) (lf 11879702701)) (node (lf 13893198023) (lf 7969669054559328321544) (lf 13893198023) (lf 13893198023)) (node (lf 1941693) (lf 882796791798988838) (lf 1941693) (lf 1941693))) (node (node (lf 85232590957989897477251082) (lf 954875276826345500) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 34638576115739) (lf 1035944469373567060) (lf 34638576115739) (lf 34638576115739)) (node (lf 66526426865737) (lf 909801898499457032) (lf 66526426865737) (lf 66526426865737)) (node (lf 3309873) (lf 999907975236288582) (lf 3309873) (lf 3309873))) (node (node (lf 2886000675) (lf 9150566939844758159404) (lf 2886000675) (lf 2886000675)) (node (lf 5033746499) (lf 1103472077786349576) (lf 5033746499) (lf 5033746499)) (node (lf 7181492323) (lf 909804095912099852) (lf 7181492323) (lf 7181492323)) (lf 864785695515344940)))) (node (node (node (node (lf 548899) (lf 1116987274648551468) (lf 548899) (lf 548899)) (node (lf 12148121765) (lf 7822320306140008218676) (lf 12148121765) (lf 12148121765)) (node (lf 97926681079912863791333380) (lf 134699570298892) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1099008066820260004) (lf 7969714097152671875092) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 80999653353768227677749252) (lf 1026930675263766600) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 130303739125925) (lf 8412697184591615311930) (lf 130303739125925) (lf 130303739125925)) (node (lf 118760746303624) (lf 1103500669115629636) (lf 118760746303624) (lf 118760746303624)) (node (lf 62129454063665) (lf 6494019613846566944800) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10403111059) (lf 1117018059967332363) (lf 10403111059) (lf 10403111059)) (node (lf 1482931) (lf 1035937872303800392) (lf 1482931) (lf 1482931)) (node (lf 6107619411) (lf 6493992579054663139336) (lf 6107619411) (lf 6107619411)) (node (lf 3326217) (lf 8191264189316566958122) (lf 3326217) (lf 3326217))) (node (node (lf 2214846487) (lf 1026943867054456860) (lf 2214846487) (lf 2214846487)) (node (lf 12685107381) (lf 119853881704534) (lf 12685107381) (lf 12685107381)) (node (lf 51683154018330) (lf 8191020978444014092300) (lf 51683154018330) (lf 51683154018330)) (lf 3244369))) (node (node (node (lf 1597603) (lf 1080962874132037643) (lf 1597603) (lf 1597603)) (node (lf 15503581351) (lf 8265096207105371308084) (lf 15503581351) (lf 15503581351)) (node (lf 125908377182341) (lf 1103472078725873686) (lf 125908377182341) (lf 125908377182341)) (node (lf 130857387704486) (lf 855785094202769428) (lf 130857387704486) (lf 130857387704486))) (node (node (lf 253963) (lf 112157300195339) (lf 253963) (lf 253963)) (node (lf 4228259887) (lf 900825485704495168) (lf 4228259887) (lf 4228259887)) (node (lf 981897982089117834) (lf 5903588682303826657288) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 679987) (lf 7305676355290286866468) (lf 679987) (lf 679987))) (node (node (lf 116558232961156) (lf 981879282806915100) (lf 116558232961156) (lf 116558232961156)) (node (lf 103915996881045) (lf 1026930673317609544) (lf 103915996881045) (lf 103915996881045)) (node (lf 119311307415701) (lf 765686710423339016) (lf 119311307415701) (lf 119311307415701)) (node (lf 3293463) (lf 104465953521726) (lf 3293463) (lf 3293463))) (node (node (lf 12819095703) (lf 864785692227010604) (lf 12819095703) (lf 12819095703)) (node (lf 12819325087) (lf 1117024657037197398) (lf 12819325087) (lf 12819325087)) (node (lf 12913153249393756454942) (lf 7969714092754625363980) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3187075))) (node (node (node (lf 10000375941) (lf 1035930175722176523) (lf 10000375941) (lf 10000375941)) (node (lf 101166211170440) (lf 8412724202890844700724) (lf 101166211170440) (lf 101166211170440)) (node (lf 8486430125394151096454) (lf 134700912672800) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 13282196226605860044872) (lf 7969714098252183502870) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 1433735) (lf 123154362794070) (lf 1433735) (lf 1433735)) (node (lf 16040452263) (lf 8265123235300205346880) (lf 16040452263) (lf 16040452263)) (node (lf 1062962225558880396) (lf 7969660047360073564168) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2039929) (lf 828759099599880230) (lf 2039929) (lf 2039929))) (node (node (lf 2214764553) (lf 1035933474257109020) (lf 2214764553) (lf 2214764553)) (node (lf 101167016493206) (lf 1080976068271849548) (lf 101167016493206) (lf 101167016493206)) (node (lf 48934106603593) (lf 855758701360300040) (lf 48934106603593) (lf 48934106603593)) (node (lf 3211559) (lf 130854232637544) (lf 3211559) (lf 3211559))) (node (node (lf 123708011454609) (lf 8855355984270085161004) (lf 123708011454609) (lf 123708011454609)) (node (lf 106115691323553) (lf 9150666047623862812768) (lf 106115691323553) (lf 106115691323553)) (node (lf 53332622901280) (lf 7453277316283856453644) (lf 53332622901280) (lf 53332622901280)) (lf 123154631229468))) (node (node (node (lf 1122313) (lf 1026926277485690944) (lf 1122313) (lf 1122313)) (node (lf 837764100167843978) (lf 8043681238323460374586) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 57729796874309) (lf 1103490772168654896) (lf 57729796874309) (lf 57729796874309)) (node (lf 62129856929871) (lf 6494019610548032061466) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 5436219409) (lf 1035947770391609434) (lf 5436219409) (lf 5436219409)) (node (lf 16174686383) (lf 8412634141893413404744) (lf 16174686383) (lf 16174686383)) (node (lf 16040714439) (lf 6051225685288554807304) (lf 16040714439) (lf 16040714439)) (node (lf 1949886) (lf 7010555475006696325162) (lf 1949886) (lf 1949886))) (node (node (lf 120409073901723) (lf 1008922871206674460) (lf 120409073901723) (lf 120409073901723)) (node (lf 34088820293658) (lf 8855419056655101018196) (lf 34088820293658) (lf 34088820293658)) (node (lf 6510288969) (lf 972852293282758664) (lf 6510288969) (lf 6510288969)) (node (lf 3309887) (lf 972888576092667978) (lf 3309887) (lf 3309887))) (node (node (lf 15235063971) (lf 8486529189186280128556) (lf 15235063971) (lf 15235063971)) (node (lf 15235326147) (lf 134702523547656) (lf 15235326147) (lf 15235326147)) (node (lf 15504007363) (lf 7305586274501646270484) (lf 15504007363) (lf 15504007363)) (lf 918828891043889196)))) (node (node (node (node (lf 1204357) (lf 900818890849321012) (lf 1204357) (lf 1204357)) (node (lf 15369412773) (lf 8412616116499787612212) (lf 15369412773) (lf 15369412773)) (node (lf 117111478853827) (lf 1103469879568367636) (lf 117111478853827) (lf 117111478853827)) (node (lf 1892455) (lf 6493992585651732906004) (lf 1892455) (lf 1892455))) (node (node (lf 112709673787525) (lf 1035937874786959432) (lf 112709673787525) (lf 112709673787525)) (node (lf 130304007577741) (lf 8855464078357723643962) (lf 130304007577741) (lf 130304007577741)) (node (lf 50032947060803) (lf 134703462809670) (lf 50032947060803) (lf 50032947060803)) (node (lf 62129386946608) (lf 7969759139746015428640) (lf 62129386946608) (lf 62129386946608))) (node (node (lf 14161240211) (lf 1080990363735162982) (lf 14161240211) (lf 14161240211)) (node (lf 1466531) (lf 8265123239698251857992) (lf 1466531) (lf 1466531)) (node (lf 14698569923) (lf 828753600028393480) (lf 14698569923) (lf 14698569923)) (node (lf 3260685) (lf 101166881767472) (lf 3260685) (lf 3260685))) (node (node (lf 4228112411) (lf 1117018059967332380) (lf 4228112411) (lf 4228112411)) (node (lf 12685058221) (lf 1035951066443415638) (lf 12685058221) (lf 12685058221)) (node (lf 122610245001371) (lf 5903651734897633214476) (lf 122610245001371) (lf 122610245001371)) (lf 3277151))) (node (node (node (lf 1409359877) (lf 1116991671687872523) (lf 1409359877) (lf 1409359877)) (node (lf 11879637157) (lf 8855392017465150701620) (lf 11879637157) (lf 11879637157)) (node (lf 8412670170696942895236) (lf 1103490770423824406) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1071983720075411622) (lf 972878684514615316) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 647199) (lf 1117004865827602439) (lf 647199) (lf 647199)) (node (lf 7449468971) (lf 8486421113790339317824) (lf 7449468971) (lf 7449468971)) (node (lf 42336231399437) (lf 828739306377019400) (lf 42336231399437) (lf 42336231399437)) (node (lf 2007219) (lf 7453277329477995986980) (lf 2007219) (lf 2007219))) (node (node (lf 116560313360516) (lf 918833285130780700) (lf 116560313360516) (lf 116560313360516)) (node (lf 9002857884217955877012) (lf 8855473093253559795784) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1098995421161226388) (lf 792708306576998408) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3244315) (lf 108863999836230) (lf 3244315) (lf 3244315))) (node (node (lf 35736342749213) (lf 900814489246040108) (lf 35736342749213) (lf 35736342749213)) (node (lf 1564847) (lf 1026940568922259546) (lf 1564847) (lf 1564847)) (node (lf 15101321435) (lf 738667311682322444) (lf 15101321435) (lf 15101321435)) (lf 136348770959367))) (node (node (node (lf 13221666949) (lf 1116994971229945914) (lf 13221666949) (lf 13221666949)) (node (lf 32438747504683) (lf 9150611980239078457396) (lf 32438747504683) (lf 32438747504683)) (node (lf 1646665) (lf 134702523777060) (lf 1646665) (lf 1646665)) (node (lf 60480320978986) (lf 972878684648833046) (lf 60480320978986) (lf 60480320978986))) (node (node (lf 1695919) (lf 126450683002891) (lf 1695919) (lf 1695919)) (node (lf 62126769446959) (lf 9150566950839874437184) (lf 62126769446959) (lf 62126769446959)) (node (lf 5436465223) (lf 6272568599774962565128) (lf 5436465223) (lf 5436465223)) (node (lf 8121139288) (lf 891813892429758502) (lf 8121139288) (lf 8121139288))) (node (node (lf 48379988181000) (lf 109956934729756) (lf 48379988181000) (lf 48379988181000)) (node (lf 1515701) (lf 8855464088253328293964) (lf 1515701) (lf 1515701)) (node (lf 66526963769431) (lf 8191237149027105013768) (lf 66526963769431) (lf 66526963769431)) (node (lf 3326247) (lf 891820485338775620) (lf 3326247) (lf 3326247))) (node (node (lf 1008911880453079184) (lf 8855392013067104190508) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 869299194305118384) (lf 1117018059967381604) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 15101313240) (lf 8781442889593360089100) (lf 15101313240) (lf 15101313240)) (lf 7113768971))) (node (node (node (lf 900799099506311300) (lf 105562445267008) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 26941055131661) (lf 900822187169611834) (lf 26941055131661) (lf 26941055131661)) (node (lf 57729259970569) (lf 1103512762401538096) (lf 57729259970569) (lf 57729259970569)) (node (lf 13503521126143398363182) (lf 765696604417376282) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 10805715081) (lf 1117012563684425818) (lf 10805715081) (lf 10805715081)) (node (lf 16174686381) (lf 9150503904843137646664) (lf 16174686381) (lf 16174686381)) (node (lf 53331750395977) (lf 828747002958528520) (lf 53331750395977) (lf 53331750395977)) (node (lf 3162371) (lf 792726999885283370) (lf 3162371) (lf 3162371))) (node (node (lf 981886983952621706) (lf 1080980466318344220) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 105016045559963) (lf 8855446078252865290324) (lf 105016045559963) (lf 105016045559963)) (node (lf 136904298930389) (lf 5903624713299868942348) (lf 136904298930389) (lf 136904298930389)) (node (lf 3227973) (lf 1071975465952804952) (lf 3227973) (lf 3227973))) (node (node (lf 8338730055520019054755) (lf 1116987273641803820) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14161633475) (lf 1103492968507588616) (lf 14161633475) (lf 14161633475)) (node (lf 57731139264581) (lf 5903651739295679725588) (lf 57731139264581) (lf 57731139264581)) (lf 94567328825388))))) (node (node (node (node (node (lf 155653) (lf 1026915279751708683) (lf 155653) (lf 155653)) (node (lf 55528894275589) (lf 9150422829054728552500) (lf 55528894275589) (lf 55528894275589)) (node (lf 46734412161093) (lf 1103463281961631756) (lf 46734412161093) (lf 46734412161093)) (node (lf 55531914428452) (lf 693635711844433940) (lf 55531914428452) (lf 55531914428452))) (node (node (lf 614411) (lf 1116998270033264704) (lf 614411) (lf 614411)) (node (lf 24741830492172) (lf 9150539925943575281722) (lf 24741830492172) (lf 24741830492172)) (node (lf 119310502125765) (lf 16443179088) (lf 119310502125765) (lf 119310502125765)) (node (lf 16040911055) (lf 101165405372442) (lf 16040911055) (lf 16040911055))) (node (node (lf 1543675923) (lf 1117015860944044039) (lf 1543675923) (lf 1543675923)) (node (lf 16174817457) (lf 8486457146985404858440) (lf 16174817457) (lf 16174817457)) (node (lf 101553901283135817486237712) (lf 693629114774667272) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 3318163) (lf 7305793452179133595690) (lf 3318163) (lf 3318163))) (node (node (lf 18143888187405) (lf 126450683002908) (lf 18143888187405) (lf 18143888187405)) (node (lf 102816351084699) (lf 8855473099850629562452) (lf 102816351084699) (lf 102816351084699)) (node (lf 136354476007636) (lf 828743704692031500) (lf 136354476007636) (lf 136354476007636)) (lf 3260743))) (node (node (node (lf 1335431) (lf 98965106901044) (lf 1335431) (lf 1335431)) (node (lf 1324083581831888902) (lf 918833285802065972) (lf 1324083581831888902) (lf 1324083581831888902)) (node (lf 125907840344261) (lf 1103486372243030036) (lf 125907840344261) (lf 125907840344261)) (node (lf 61029808136231) (lf 828755799856988180) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 7527046280383705464964) (lf 1117002667811340360) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 8707655931444491223180) (lf 7527172407557188288576) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 113813212455107) (lf 134706147213392) (lf 113813212455107) (lf 113813212455107)) (node (lf 16175186096) (lf 7969876233336327274528) (lf 16175186096) (lf 16175186096))) (node (node (lf 3557007381) (lf 136348770959466) (lf 3557007381) (lf 3557007381)) (node (lf 3557179428) (lf 9150566955237920948296) (lf 3557179428) (lf 3557179428)) (node (lf 48384216547396) (lf 6494019600652427411464) (lf 48384216547396) (lf 48384216547396)) (node (lf 3244303) (lf 891809488611885104) (lf 3244303) (lf 3244303))) (node (node (lf 10805829787) (lf 7822230229749414133804) (lf 10805829787) (lf 10805829787)) (node (lf 11732417495893935505438) (lf 1080989262411497558) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 120410617757850) (lf 7453178237092054122508) (lf 120410617757850) (lf 120410617757850)) (lf 3342697))) (node (node (node (lf 4630618117) (lf 918836583665713163) (lf 4630618117) (lf 4630618117)) (node (lf 12416508041) (lf 1035926877187522612) (lf 12416508041) (lf 12416508041)) (node (lf 98530627489893313900199942) (lf 134700510019610) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 62129454243913) (lf 8191246162823429537812) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 1302673) (lf 116555346771979) (lf 1302673) (lf 1302673)) (node (lf 11879702695) (lf 9150539929242110165056) (lf 11879702695) (lf 11879702695)) (node (lf 43985633050636) (lf 630578721601978376) (lf 43985633050636) (lf 43985633050636)) (node (lf 2040053) (lf 909817290051633188) (lf 2040053) (lf 2040053))) (node (node (lf 86871553228934) (lf 98963160465436) (lf 86871553228934) (lf 86871553228934)) (node (lf 12819308695) (lf 954875276960628812) (lf 12819308695) (lf 12819308695)) (node (lf 52232775720983) (lf 101164197216264) (lf 52232775720983) (lf 52232775720983)) (node (lf 3211553) (lf 111063023288394) (lf 3211553) (lf 3211553))) (node (node (lf 53328528777233) (lf 8855337969871575646252) (lf 53328528777233) (lf 53328528777233)) (node (lf 4362584112) (lf 8486529217773582450784) (lf 4362584112) (lf 4362584112)) (node (lf 14967070879) (lf 7231889365801174908940) (lf 14967070879) (lf 14967070879)) (lf 105562444922908))) (node (node (node (lf 188423) (lf 918839882200645643) (lf 188423) (lf 188423)) (node (lf 90068884478223274941366282) (lf 9150666023434607001652) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 48933703852103) (lf 134701315129382) (lf 48933703852103) (lf 48933703852103)) (node (lf 16175177901) (lf 891795196571336726) (lf 16175177901) (lf 16175177901))) (node (node (lf 3288473613) (lf 136348502523990) (lf 3288473613) (lf 3288473613)) (node (lf 11216124826914795126800) (lf 9150620994035402981440) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 7449731147) (lf 7305586267904576503816) (lf 7449731147) (lf 7449731147)) (node (lf 136905573990584) (lf 101166210678822) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 50031738724379) (lf 109958276907036) (lf 50031738724379) (lf 50031738724379)) (node (lf 16711622837) (lf 981901273039814740) (lf 16711622837) (lf 16711622837)) (node (lf 53332287332425) (lf 8191246156226359771144) (lf 53332287332425) (lf 53332287332425)) (node (lf 3178801) (lf 909835981749305414) (lf 3178801) (lf 3178801))) (node (node (lf 2885984291) (lf 1080958476085805100) (lf 2885984291) (lf 2885984291)) (node (lf 1597507) (lf 1103458883646619656) (lf 1597507) (lf 1597507)) (node (lf 1859683) (lf 7453340366678639755276) (lf 1859683) (lf 1859683)) (lf 810742494416699403)))) (node (node (node (node (lf 286731) (lf 1080958476085461003) (lf 286731) (lf 286731)) (node (lf 12148056227) (lf 8486367063997741006900) (lf 12148056227) (lf 12148056227)) (node (lf 46734412128261) (lf 134702523580428) (lf 46734412128261) (lf 46734412128261)) (node (lf 125909316706469) (lf 6272613642368306118676) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 1663115) (lf 109960491614280) (lf 1663115) (lf 1663115)) (node (lf 97318390292621) (lf 1035930175722405946) (lf 97318390292621) (lf 97318390292621)) (node (lf 118760746303684) (lf 134702925938750) (lf 118760746303684) (lf 118760746303684)) (node (lf 62129856913489) (lf 909811792493494298) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 10403094675) (lf 125351439925259) (lf 10403094675) (lf 10403094675)) (node (lf 1466419) (lf 981894675970048072) (lf 1466419) (lf 1466419)) (node (lf 1728595) (lf 7969714090555602108424) (lf 1728595) (lf 1728595)) (node (lf 3211529) (lf 891806191687614506) (lf 3211529) (lf 3211529))) (node (node (lf 17594132365324) (lf 1008926169741606940) (lf 17594132365324) (lf 17594132365324)) (node (lf 846779546229620890) (lf 1008926169741606998) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 52232909840411) (lf 7453151215494289850380) (lf 52232909840411) (lf 52232909840411)) (lf 3195211))) (node (node (node (lf 1597579) (lf 1035926879670681652) (lf 1597579) (lf 1597579)) (node (lf 1368227) (lf 9150503893848021368884) (lf 1368227) (lf 1368227)) (node (lf 125907571875973) (lf 1103500665894404116) (lf 125907571875973) (lf 125907571875973)) (node (lf 127008828350631) (lf 765693307493105684) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 253969) (lf 981896878281670732) (lf 253969) (lf 253969)) (node (lf 1433647) (lf 8265042170506912530496) (lf 1433647) (lf 1433647)) (node (lf 927853687049044106) (lf 134706147213416) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 974899) (lf 972865487422292000) (lf 974899) (lf 974899))) (node (node (lf 117110136283283) (lf 810742494416699420) (lf 117110136283283) (lf 117110136283283)) (node (lf 103915996995733) (lf 8855446071655795523656) (lf 103915996995733) (lf 103915996995733)) (node (lf 119311307530437) (lf 7453250292487068925960) (lf 119311307530437) (lf 119311307530437)) (node (lf 3162391) (lf 972874283515314224) (lf 3162391) (lf 3162391))) (node (node (lf 10671579287) (lf 7379535393577343860780) (lf 10671579287) (lf 10671579287)) (node (lf 12953575611) (lf 1117019159478976598) (lf 12953575611) (lf 12953575611)) (node (lf 53332690001999) (lf 828750301761896460) (lf 53332690001999) (lf 53332690001999)) (lf 3309935))) (node (node (node (lf 10000343173) (lf 981886982677020730) (lf 10000343173) (lf 10000343173)) (node (lf 12416589961) (lf 8486484157588052852788) (lf 12416589961) (lf 12416589961)) (node (lf 127007083520195) (lf 1103490771094913056) (lf 127007083520195) (lf 127007083520195)) (node (lf 66527500738633) (lf 81370840432660) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1433739) (lf 1117009265149542484) (lf 1433739) (lf 1433739)) (node (lf 12819226795) (lf 105560230510656) (lf 12819226795) (lf 12819226795)) (node (lf 129756131049668) (lf 828743704423596040) (lf 129756131049668) (lf 129756131049668)) (node (lf 8121147495) (lf 7231889380094826070054) (lf 8121147495) (lf 8121147495))) (node (node (lf 2214780937) (lf 1116994970222805020) (lf 2214780937) (lf 2214780937)) (node (lf 12819161239) (lf 981896874993303628) (lf 12819161239) (lf 12819161239)) (node (lf 4353854988144777773126) (lf 1071957875511640072) (lf 4353854988144777773126) (lf 4353854988144777773126)) (node (lf 3195173) (lf 118759604682840) (lf 3195173) (lf 3195173))) (node (node (lf 53330676293649) (lf 8043699245025388494892) (lf 53330676293649) (lf 53330676293649)) (node (lf 106115691421881) (lf 8855473106447699329120) (lf 106115691421881) (lf 106115691421881)) (node (lf 53332689952801) (lf 7969759128750899150860) (lf 53332689952801) (lf 53332689952801)) (lf 116557561364508))) (node (node (node (lf 1237127) (lf 981890281211904064) (lf 1237127) (lf 1237127)) (node (lf 6862972516324592599178) (lf 7527172404258653405242) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 48933166964745) (lf 1103478677137915946) (lf 48933166964745) (lf 48933166964745)) (node (lf 1080994217999302828) (lf 7453205266386399789082) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 5435957257) (lf 1026940568519524363) (lf 5435957257) (lf 5435957257)) (node (lf 106114751783085) (lf 918844280918343752) (lf 106114751783085) (lf 106114751783085)) (node (lf 14966972619) (lf 675614717875765256) (lf 14966972619) (lf 14966972619)) (node (lf 16376496316) (lf 891803991053746214) (lf 16376496316) (lf 16376496316))) (node (node (lf 85232590957989897410068490) (lf 1117004865827602460) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 34638576050203) (lf 116555346788436) (lf 34638576050203) (lf 34638576050203)) (node (lf 5973385289) (lf 972852292208951304) (lf 5973385289) (lf 5973385289)) (node (lf 3211583) (lf 108858631127110) (lf 3211583) (lf 3211583))) (node (node (lf 11208532131) (lf 8412724198492798189612) (lf 11208532131) (lf 11208532131)) (node (lf 13356277955) (lf 1103473177297993736) (lf 13356277955) (lf 13356277955)) (node (lf 15504023779) (lf 909804097522712588) (lf 15504023779) (lf 15504023779)) (lf 864785690750451723)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1116987273641295883) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11611185285) (lf 900818887292551220) (lf 11611185285) (lf 11611185285)) (node (lf 97926681115941660810297348) (lf 1103500665357533196) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1099004218327990436) (lf 8191075026037589147668) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 81000833945388945089052676) (lf 1026930672914726923) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 103915460059277) (lf 9150566947541339553850) (lf 103915460059277) (lf 103915460059277)) (node (lf 118760746287240) (lf 134703328591940) (lf 118760746287240) (lf 118760746287240)) (node (lf 62129789796432) (lf 828755800662294560) (lf 62129789796432) (lf 62129789796432))) (node (node (lf 12013723795) (lf 1117018061242564708) (lf 12013723795) (lf 12013723795)) (node (lf 12550840499) (lf 109958277021768) (lf 12550840499) (lf 12550840499)) (node (lf 14698586323) (lf 8191093033839028895752) (lf 14698586323) (lf 14698586323)) (node (lf 3178765) (lf 909820590197129258) (lf 3178765) (lf 3178765))) (node (node (lf 4228128799) (lf 1035951066443415580) (lf 4228128799) (lf 4228128799)) (node (lf 12685107373) (lf 1080983764853276758) (lf 12685107373) (lf 12685107373)) (node (lf 50033282596890) (lf 666609717644263436) (lf 50033282596890) (lf 50033282596890)) (lf 3260753))) (node (node (node (lf 7158066364012550996100) (lf 1080962875944468532) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1892519) (lf 8412670159695316156468) (lf 1892519) (lf 1892519)) (node (lf 8412670172896167502018) (lf 1103473178237517846) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1071983720075411622) (lf 891813891221798932) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 385035) (lf 112159515033676) (lf 385035) (lf 385035)) (node (lf 7449485359) (lf 8855337980866691924032) (lf 7449485359) (lf 7449485359)) (node (lf 1679437) (lf 6051162634893771505672) (lf 1679437) (lf 1679437)) (node (lf 64877763379250) (lf 7453250307880231714852) (lf 64877763379250) (lf 64877763379250))) (node (node (lf 116560313360530) (lf 1008900880973791260) (lf 116560313360530) (lf 116560313360530)) (node (lf 9002857885867424759972) (lf 8855464086054305038408) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1098997070630109380) (lf 8781415865796572561416) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 3326231) (lf 909834889216999492) (lf 3326231) (lf 3326231))) (node (node (lf 14966579351) (lf 9150449846254446313516) (lf 14966579351) (lf 14966579351)) (node (lf 1564859) (lf 8412724223781565628506) (lf 1564859) (lf 1564859)) (node (lf 12913153249393488019486) (lf 6272631652368769122316) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 3219847))) (node (node (node (lf 11074117765) (lf 1035930178205564986) (lf 11074117765) (lf 11074117765)) (node (lf 101166882275464) (lf 9150593965840568942644) (lf 101166882275464) (lf 101166882275464)) (node (lf 1035937878814244998) (lf 1103512761327796256) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 13282196226605860028488) (lf 720658410730946582) (lf 13282196226605860028488) (lf 13282196226605860028488))) (node (node (lf 1695879) (lf 125353386082390) (lf 1695879) (lf 1695879)) (node (lf 16040583343) (lf 8412697187890150195264) (lf 16040583343) (lf 16040583343)) (node (lf 129756131000460) (lf 8191020976244990836744) (lf 129756131000460) (lf 129756131000460)) (node (lf 66528440295513) (lf 8781442903887011250214) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 5972959253) (lf 1116998268757737500) (lf 5972959253) (lf 5972959253)) (node (lf 104465954029718) (lf 1117004865827684428) (lf 104465954029718) (lf 104465954029718)) (node (lf 66526426882133) (lf 7305793433487435923464) (lf 66526426882133) (lf 66526426882133)) (node (lf 3227943) (lf 891820483728162884) (lf 3227943) (lf 3227943))) (node (node (lf 105563922088080) (lf 9150503889449974857772) (lf 105563922088080) (lf 105563922088080)) (node (lf 106115557171361) (lf 8855473108646722584676) (lf 106115557171361) (lf 106115557171361)) (node (lf 53332622835744) (lf 792710505600253964) (lf 53332622835744) (lf 53332622835744)) (lf 125353654517788))) (node (node (node (lf 9740205138888510980100) (lf 1035933476472012864) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 837765199679471754) (lf 8265042167208377647162) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 44535120437257) (lf 134701986218032) (lf 44535120437257) (lf 44535120437257)) (node (lf 62129856929839) (lf 7231889373497756303386) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 9731940489) (lf 119856096428122) (lf 9731940489) (lf 9731940489)) (node (lf 132504104607919) (lf 8486421118188385828936) (lf 132504104607919) (lf 132504104607919)) (node (lf 16040845519) (lf 6125012661583527231496) (lf 16040845519) (lf 16040845519)) (node (lf 1818814) (lf 7453277332776530870314) (lf 1818814) (lf 1818814))) (node (node (lf 120409073868947) (lf 1026937269984591900) (lf 120409073868947) (lf 120409073868947)) (node (lf 34088820228122) (lf 9150566961834990714964) (lf 34088820228122) (lf 34088820228122)) (node (lf 8120967257) (lf 999873891047030792) (lf 8120967257) (lf 8120967257)) (node (lf 3350935) (lf 999910174259544138) (lf 3350935) (lf 3350935))) (node (node (lf 11476983971) (lf 9150611975841031946284) (lf 11476983971) (lf 11476983971)) (node (lf 13624729795) (lf 1103486371437723656) (lf 13624729795) (lf 13624729795)) (node (lf 15504007331) (lf 675621313334919188) (lf 15504007331) (lf 15504007331)) (lf 918828887084204043)))) (node (node (node (node (lf 1335429) (lf 918833285130780683) (lf 1335429) (lf 1335429)) (node (lf 15369281669) (lf 8486403092794760036404) (lf 15369281669) (lf 15369281669)) (node (lf 125907571876035) (lf 1103472078591655956) (lf 125907571876035) (lf 125907571876035)) (node (lf 65428391796839) (lf 738671709728833556) (lf 65428391796839) (lf 65428391796839))) (node (node (lf 112711552868493) (lf 109958276907019) (lf 112711552868493) (lf 112711552868493)) (node (lf 103915460010125) (lf 9150611983537613340730) (lf 103915460010125) (lf 103915460010125)) (node (lf 58829040083011) (lf 1103512763877933126) (lf 58829040083011) (lf 58829040083011)) (node (lf 132507192107185) (lf 7453277327278972731424) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 7748434236364146507923) (lf 1117019160754192486) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1466515) (lf 8412697192288196706376) (lf 1466515) (lf 1466515)) (node (lf 14698569875) (lf 7231871349203642138632) (lf 14698569875) (lf 14698569875)) (node (lf 3293453) (lf 1071957878195994672) (lf 3293453) (lf 3293453))) (node (node (lf 6375596059) (lf 1117019159478976540) (lf 6375596059) (lf 6375596059)) (node (lf 864795044787683500) (lf 1080987063388209238) (lf 864795044787683500) (lf 864795044787683500)) (node (lf 120410684874907) (lf 6125012663782550487052) (lf 120410684874907) (lf 120410684874907)) (lf 3318163))) (node (node (node (lf 2483101701) (lf 1116991672963498036) (lf 2483101701) (lf 2483101701)) (node (lf 12416508069) (lf 9150539922645040398388) (lf 12416508069) (lf 12416508069)) (node (lf 8412670172895966150788) (lf 134700241387542) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 62129454243941) (lf 999900282278887444) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 647215) (lf 1117004867103031372) (lf 647215) (lf 647215)) (node (lf 4228243495) (lf 9150503900445091135552) (lf 4228243495) (lf 4228243495)) (node (lf 44535388872717) (lf 7305541231908302716936) (lf 44535388872717) (lf 44535388872717)) (node (lf 1859795) (lf 7969786163542802956324) (lf 1859795) (lf 1859795))) (node (node (lf 1237015) (lf 98961818288156) (lf 1237015) (lf 1237015)) (node (lf 9002857885867424645268) (lf 9150620998433449492552) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1098997070629994644) (lf 8191147077034557440008) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 3277083) (lf 972886383511928902) (lf 3277083) (lf 3277083))) (node (node (lf 53328528793629) (lf 8043681230626878980140) (lf 53328528793629) (lf 53328528793629)) (node (lf 1564831) (lf 9150612001129799385178) (lf 1564831) (lf 1564831)) (node (lf 123710025195679) (lf 828753600296828940) (lf 123710025195679) (lf 123710025195679)) (lf 94567328481308))) (node (node (node (lf 13221798021) (lf 1116994970222805003) (lf 13221798021) (lf 13221798021)) (node (lf 58827026571307) (lf 1035926877456089140) (lf 58827026571307) (lf 58827026571307)) (node (lf 44535120453701) (lf 1103500666968145956) (lf 44535120453701) (lf 44535120453701)) (node (lf 60480320782378) (lf 101165136936982) (lf 60480320782378) (lf 60480320782378))) (node (node (lf 7600842271574581133446) (lf 126453166162006) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 35737416605713) (lf 8412724209487914467392) (lf 35737416605713) (lf 35737416605713)) (node (lf 6376005711) (lf 6493929528659879837704) (lf 6376005711) (lf 6376005711)) (node (lf 8121024600) (lf 909828290939273254) (lf 8121024600) (lf 8121024600))) (node (node (lf 48380659269640) (lf 981894675969933340) (lf 48380659269640) (lf 48380659269640)) (node (lf 1581241) (lf 9150611993433217990732) (lf 1581241) (lf 1581241)) (node (lf 6510288983) (lf 882780300735184904) (lf 6510288983) (lf 6510288983)) (node (lf 3162411) (lf 972885277557784644) (lf 3162411) (lf 3162411))) (node (node (lf 1008911880453079184) (lf 9150539918246993887276) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 869299194305118368) (lf 9150666049822886068324) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 123709958062240) (lf 891813890684928012) (lf 123709958062240) (lf 123709958062240)) (lf 9329000476))) (node (node (node (lf 1138699) (lf 1080969472745799744) (lf 1138699) (lf 1138699)) (node (lf 24741897609229) (lf 8855337977568157040698) (lf 24741897609229) (lf 24741897609229)) (node (lf 57730333810761) (lf 134702926594110) (lf 57730333810761) (lf 57730333810761)) (node (lf 16175194343) (lf 8781442897289941483546) (lf 16175194343) (lf 16175194343))) (node (node (lf 11879456905) (lf 1026943867054456843) (lf 11879456905) (lf 11879456905)) (node (lf 106114751766673) (lf 954873077937373256) (lf 106114751766673) (lf 106114751766673)) (node (lf 62127843418185) (lf 7010456377123196321800) (lf 62127843418185) (lf 62127843418185)) (node (lf 3187075) (lf 8781442906086034505770) (lf 3187075) (lf 3187075))) (node (node (lf 8043618172539877081226) (lf 1117009263874179100) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 103916399648923) (lf 9150593983432754987092) (lf 103916399648923) (lf 103916399648923)) (node (lf 136903762026697) (lf 6051198665889813790732) (lf 136903762026697) (lf 136903762026697)) (lf 3342661)) (node (node (lf 1351717) (lf 9150666019036560490540) (lf 1351717) (lf 1351717)) (node (lf 15235375299) (lf 134699301863432) (lf 15235375299) (lf 15235375299)) (node (lf 55531981545509) (lf 6272586620770541846548) (lf 55531981545509) (lf 55531981545509)) (lf 981879282806915083))))) (node (node (node (node (node (lf 286725) (lf 1035922481624170540) (lf 286725) (lf 286725)) (node (lf 10773348923200854310916) (lf 7379562419573154644020) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 55530505183301) (lf 1103472078054785036) (lf 55530505183301) (lf 55530505183301)) (node (lf 57181383196708) (lf 7969687075554907602964) (lf 57181383196708) (lf 57181383196708))) (node (node (lf 1155211) (lf 918844284475113544) (lf 1155211) (lf 1155211)) (node (lf 26391299260428) (lf 981886979388653626) (lf 26391299260428) (lf 26391299260428)) (node (lf 110514274869385) (lf 134704671424600) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040911023) (lf 7453340374375221149722) (lf 16040911023) (lf 16040911023))) (node (node (lf 1812111379) (lf 1117015861950873696) (lf 1812111379) (lf 1812111379)) (node (lf 16174686353) (lf 954873079279550536) (lf 16174686353) (lf 16174686353)) (node (lf 101553901350691461298487312) (lf 828750301493461000) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 3326211) (lf 7453367404769078444074) (lf 3326211) (lf 3326211))) (node (node (lf 17594132414484) (lf 7114244124) (lf 17594132414484) (lf 17594132414484)) (node (lf 855787295844221098) (lf 9150621005030519259220) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 136354006204616) (lf 7010429357724455305228) (lf 136354006204616) (lf 136354006204616)) (lf 3293511))) (node (node (node (lf 1597575) (lf 981883684142137396) (lf 1597575) (lf 1597575)) (node (lf 10847144907794593103878) (lf 8043699249423435006004) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 112713432342661) (lf 1103489670777962516) (lf 112713432342661) (lf 112713432342661)) (node (lf 4353927054535982596166) (lf 7305676346494193844244) (lf 4353927054535982596166) (lf 4353927054535982596166))) (node (node (lf 918828891648401546) (lf 1117002666804314123) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 8707709976289488486540) (lf 7822320312737077985344) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 120410416455883) (lf 134704670769240) (lf 120410416455883) (lf 120410416455883)) (node (lf 16175169712) (lf 7969885240535582031904) (lf 16175169712) (lf 16175169712))) (node (node (lf 5704491029) (lf 1117024657037197319) (lf 5704491029) (lf 5704491029)) (node (lf 3557179412) (lf 8412724213885960978504) (lf 3557179412) (lf 3557179412)) (node (lf 48384216547348) (lf 828755799051681800) (lf 48384216547348) (lf 48384216547348)) (node (lf 3260687) (lf 8781541988576371720240) (lf 3260687) (lf 3260687))) (node (node (lf 10805829783) (lf 810742496698466348) (lf 10805829783) (lf 10805829783)) (node (lf 1432179870104141854) (lf 1117018059967332438) (lf 1432179870104141854) (lf 1432179870104141854)) (node (lf 999919527894007962) (lf 7969687071156861091852) (lf 999919527894007962) (lf 999919527894007962)) (lf 3162479))) (node (node (node (lf 4630683653) (lf 918836587893719098) (lf 4630683653) (lf 4630683653)) (node (lf 12416589989) (lf 98963160743988) (lf 12416589989) (lf 12416589989)) (node (lf 98531217785703672605851654) (lf 1103472079396962336) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 66527500755017) (lf 891794097059708948) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 1433745) (lf 116557561544788) (lf 1433745) (lf 1433745)) (node (lf 12819243183) (lf 981890277923536960) (lf 12819243183) (lf 12819243183)) (node (lf 130305886871749) (lf 8781280757807751200776) (lf 130305886871749) (lf 130305886871749)) (node (lf 2007269) (lf 972867686445547556) (lf 2007269) (lf 2007269))) (node (node (lf 2214780949) (lf 1080962874132037660) (lf 2214780949) (lf 2214780949)) (node (lf 12416508055) (lf 8265096220299510841420) (lf 12416508055) (lf 12416508055)) (node (lf 48934106488855) (lf 972878683709308936) (lf 48934106488855) (lf 48934106488855)) (node (lf 3277089) (lf 118759604551760) (lf 3277089) (lf 3277089))) (node (node (lf 53330676293661) (lf 9150485875051465343020) (lf 53330676293661) (lf 53330676293661)) (node (lf 4362584096) (lf 1026943867457142880) (lf 4362584096) (lf 4362584096)) (node (lf 1008928926708908190) (lf 7305676342096147333132) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 109960223064092))) (node (node (node (lf 319495) (lf 918839886428602432) (lf 319495) (lf 319495)) (node (lf 90068884532267569981440010) (lf 7379562422871689527354) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 57729796874311) (lf 1103500667102363686) (lf 57729796874311) (lf 57729796874311)) (node (lf 15906676941) (lf 82470352060438) (lf 15906676941) (lf 15906676941))) (node (node (lf 5435957261) (lf 136348770959446) (lf 5435957261) (lf 5435957261)) (node (lf 11216124835161333678096) (lf 1116998268758081600) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 6375989319) (lf 7453160220494521352200) (lf 6375989319) (lf 6375989319)) (node (lf 2007277) (lf 1071957877524906022) (lf 2007277) (lf 2007277))) (node (node (lf 85231410240267290920763402) (lf 1080973869248479260) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 16711688377) (lf 1008922871206690900) (lf 16711688377) (lf 16711688377)) (node (lf 66526963769429) (lf 891787499989942280) (lf 66526963769429) (lf 66526963769429)) (node (lf 3211569) (lf 8191264204709729747014) (lf 3211569) (lf 3211569))) (node (node (lf 3422855203) (lf 1116987273641639980) (lf 3422855203) (lf 3422855203)) (node (lf 4765294659) (lf 1103463281693196296) (lf 4765294659) (lf 4765294659)) (node (lf 6913040483) (lf 7453367388276404027404) (lf 6913040483) (lf 6913040483)) (lf 810742500255236140)))) (node (node (node (node (lf 548875) (lf 1080958477897957420) (lf 548875) (lf 548875)) (node (lf 15369281699) (lf 9150449850652492824628) (lf 15369281699) (lf 15369281699)) (node (lf 55530505150469) (lf 1103489670241091596) (lf 55530505150469) (lf 55530505150469)) (node (lf 130307497435301) (lf 828750302298767380) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 1155085) (lf 981894679258415176) (lf 1155085) (lf 1155085)) (node (lf 103915460059301) (lf 1080966172667199546) (lf 103915460059301) (lf 103915460059301)) (node (lf 110514207752328) (lf 1103490773510832196) (lf 110514207752328) (lf 110514207752328)) (node (lf 62129856913457) (lf 7969732118148251156512) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 12013707411) (lf 1080989262411497483) (lf 12013707411) (lf 12013707411)) (node (lf 3959857203) (lf 1008916274136924232) (lf 3959857203) (lf 3959857203)) (node (lf 5839167571) (lf 720650714149552136) (lf 5839167571) (lf 5839167571)) (node (lf 3227913) (lf 8781541985277836836906) (lf 3227913) (lf 3227913))) (node (node (lf 1302559) (lf 1026940568519524380) (lf 1302559) (lf 1302559)) (node (lf 855786745484361882) (lf 1026940568519524438) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 51683154083914) (lf 666609716033650700) (lf 51683154083914) (lf 51683154083914)) (lf 3178833))) (node (node (node (lf 1335443) (lf 98963160465419) (lf 1335443) (lf 1335443)) (node (lf 15503515811) (lf 954862082821095476) (lf 15503515811) (lf 15503515811)) (node (lf 125908377247941) (lf 134700107366420) (lf 125908377247941) (lf 125908377247941)) (node (lf 131407143297191) (lf 828759098391920660) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 385041) (lf 1008918476045942860) (lf 385041) (lf 385041)) (node (lf 3288719403) (lf 8412616123096857378880) (lf 3288719403) (lf 3288719403)) (node (lf 981897982156300426) (lf 5460866824533992112136) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 811091) (lf 828753601907441700) (lf 811091) (lf 811091))) (node (node (lf 117110136283269) (lf 954857684640038940) (lf 117110136283269) (lf 117110136283269)) (node (lf 99517816152213) (lf 9150593976835685220424) (lf 99517816152213) (lf 99517816152213)) (node (lf 119311307530389) (lf 765686708812726280) (lf 119311307530389) (lf 119311307530389)) (node (lf 3227927) (lf 8781623053369664536624) (lf 3227927) (lf 3227927))) (node (node (lf 12819095707) (lf 9150422824656682041388) (lf 12819095707) (lf 12819095707)) (node (lf 1581247) (lf 131948912394326) (lf 1581247) (lf 1581247)) (node (lf 52232909938767) (lf 7231844329804901122060) (lf 52232909938767) (lf 52232909938767)) (lf 3342703))) (node (node (node (lf 11074084997) (lf 1026922976333217803) (lf 11074084997) (lf 11074084997)) (node (lf 101166882275492) (lf 8855419039062914973748) (lf 101166882275492) (lf 101166882275492)) (node (lf 127007486189767) (lf 134700912476192) (lf 127007486189767) (lf 127007486189767)) (node (lf 66528037642313) (lf 972858890352525332) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 1695883) (lf 119855827861590) (lf 1695883) (lf 1695883)) (node (lf 16040452267) (lf 1080969471202082880) (lf 16040452267) (lf 16040452267)) (node (lf 112713499443340) (lf 7305577260705321746440) (lf 112713499443340) (lf 112713499443340)) (node (lf 8121147479) (lf 7453250308979743342630) (lf 8121147479) (lf 8121147479))) (node (node (lf 5972959255) (lf 900825483422728220) (lf 5972959255) (lf 5972959255)) (node (lf 104465954128038) (lf 1008918473160179788) (lf 104465954128038) (lf 104465954128038)) (node (lf 1777753) (lf 7305766411889671651336) (lf 1777753) (lf 1777753)) (node (lf 3227941) (lf 1071975470918910040) (lf 3227941) (lf 3227941))) (node (node (lf 87046201075363972919820304) (lf 8412634126500250615852) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 106115691389105) (lf 9150621011627589025888) (lf 106115691389105) (lf 106115691389105)) (node (lf 53332287299617) (lf 8191120057635816423436) (lf 53332287299617) (lf 53332287299617)) (lf 9328836636))) (node (node (node (lf 1368199) (lf 1026926277217255488) (lf 1368199) (lf 1368199)) (node (lf 783720904639398026) (lf 7822320309438543102010) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 57729259986953) (lf 134701583761450) (lf 57729259986953) (lf 57729259986953)) (node (lf 1957999) (lf 7969714100451206758426) (lf 1957999) (lf 1957999))) (node (node (lf 3288604689) (lf 1026940571136852058) (lf 3288604689) (lf 3288604689)) (node (lf 132503030849709) (lf 8043699260418551283784) (lf 132503030849709) (lf 132503030849709)) (node (lf 16040714443) (lf 8781325793804024987656) (lf 16040714443) (lf 16040714443)) (node (lf 16040845503) (lf 972868785957175334) (lf 16040845503) (lf 16040845503))) (node (node (lf 102815008776339) (lf 116554004594716) (lf 102815008776339) (lf 102815008776339)) (node (lf 32439015923739) (lf 1080980466318360660) (lf 32439015923739) (lf 32439015923739)) (node (lf 8120901717) (lf 999873890375827464) (lf 8120901717) (lf 8120901717)) (node (lf 3244351) (lf 972886378143219782) (lf 3244351) (lf 3244351))) (node (node (lf 11476967587) (lf 8486511174787770613804) (lf 11476967587) (lf 11476967587)) (node (lf 13624713411) (lf 1103475376321282056) (lf 13624713411) (lf 13624713411)) (node (lf 15369789635) (lf 8781559983183671934988) (lf 15369789635) (lf 15369789635)) (lf 864785695783780396)))) (node (node (node (node (lf 1106053) (lf 1116987274916986924) (lf 1106053) (lf 1106053)) (node (lf 15369347237) (lf 8043681235024925491252) (lf 15369347237) (lf 15369347237)) (node (lf 97926681115943860034904068) (lf 134699570495500) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 9003074083391570215076) (lf 720657311219318804) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 81000834017446539126980612) (lf 1026930675532202056) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 130303739125901) (lf 8412724206189379584058) (lf 130303739125901) (lf 130303739125901)) (node (lf 1663051) (lf 134703462613062) (lf 1663051) (lf 1663051)) (node (lf 62129789796400) (lf 7305676353091263610912) (lf 62129789796400) (lf 62129789796400))) (node (node (lf 14161207443) (lf 126450951569419) (lf 14161207443) (lf 14161207443)) (node (lf 12148170915) (lf 1080973869248593992) (lf 12148170915) (lf 12148170915)) (node (lf 14295916739) (lf 8781388844198808289288) (lf 14295916739) (lf 14295916739)) (node (lf 3195149) (lf 101166881570864) (lf 3195149) (lf 3195149))) (node (node (lf 6375612447) (lf 1117015860944044060) (lf 6375612447) (lf 6375612447)) (node (lf 12953559221) (lf 1117012562409111638) (lf 12953559221) (lf 12953559221)) (node (lf 122610245066955) (lf 8781316788803793485836) (lf 122610245066955) (lf 122610245066955)) (lf 3293521))) (node (node (node (lf 1089541) (lf 1116991671687872519) (lf 1089541) (lf 1089541)) (node (lf 15503515811) (lf 8486457135990288580660) (lf 15503515811) (lf 15503515811)) (node (lf 7822338331541218279556) (lf 134702523662358) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 127008761233574) (lf 909828289731313684) (lf 127008761233574) (lf 127008761233574))) (node (node (lf 647179) (lf 1080976068271767563) (lf 647179) (lf 647179)) (node (lf 3154468903) (lf 9150485886046581620800) (lf 3154468903) (lf 3154468903)) (node (lf 44535388921925) (lf 6272523563778688778248) (lf 44535388921925) (lf 44535388921925)) (node (lf 2007267) (lf 7969759141945038684196) (lf 2007267) (lf 2007267))) (node (node (lf 954862087049461892) (lf 1116987273641295900) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 9002857885867424759956) (lf 9150611991234194735176) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1098997070630109332) (lf 7231916385199915925512) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 3162395) (lf 107764488405060) (lf 3162395) (lf 3162395))) (node (node (lf 14966841503) (lf 7527172396562072010796) (lf 14966841503) (lf 14966841503)) (node (lf 12819325103) (lf 8855446081551400173658) (lf 12819325103) (lf 12819325103)) (node (lf 12913148743045081579550) (lf 7453223273088327909388) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 98965106622475))) (node (node (node (lf 13221601413) (lf 102263910383674) (lf 13221601413) (lf 13221601413)) (node (lf 101166882259080) (lf 8486529193584326639668) (lf 101166882259080) (lf 101166882259080)) (node (lf 1035941177416278150) (lf 1103475378200330276) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 61030076604459) (lf 828753600967917590) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1433759) (lf 125353654517846) (lf 1433759) (lf 1433759)) (node (lf 1450033) (lf 8486484164185122619456) (lf 1450033) (lf 1450033)) (node (lf 1695823) (lf 666607518621007880) (lf 1695823) (lf 1695823)) (node (lf 66528373178456) (lf 855785095410728998) (lf 66528373178456) (lf 66528373178456))) (node (node (lf 5972860937) (lf 918844280247222300) (lf 5972860937) (lf 5972860937)) (node (lf 104465551376534) (lf 9150566957436944203852) (lf 104465551376534) (lf 104465551376534)) (node (lf 5973401685) (lf 882780299124572168) (lf 5973401685) (lf 5973401685)) (node (lf 3260711) (lf 7969885260326791331908) (lf 3260711) (lf 3260711))) (node (node (lf 123156108132496) (lf 954857684774584364) (lf 123156108132496) (lf 123156108132496)) (node (lf 106115557105825) (lf 9150621013826612281444) (lf 106115557105825) (lf 106115557105825)) (node (lf 53332220182560) (lf 7969786150348663422988) (lf 53332220182560) (lf 53332220182560)) (lf 126450682527755))) (node (node (node (lf 13490004101) (lf 1035933474257109003) (lf 13490004101) (lf 13490004101)) (node (lf 1417261) (lf 8412616119798322495546) (lf 1417261) (lf 1417261)) (node (lf 57730333745221) (lf 1103500667773452336) (lf 57730333745221) (lf 57730333745221)) (node (lf 110620845065368920025317422) (lf 7305676349792728727578) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 10805715085) (lf 1080983766665396314) (lf 10805715085) (lf 10805715085)) (node (lf 12953460909) (lf 918844282260521032) (lf 12953460909) (lf 12953460909)) (node (lf 44535523156041) (lf 6272586614173472079880) (lf 44535523156041) (lf 44535523156041)) (node (lf 15973728446) (lf 792726998274670634) (lf 15973728446) (lf 15973728446))) (node (node (lf 837756402512576650) (lf 1035944469373550620) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 32438948806682) (lf 8412724220483030745172) (lf 32438948806682) (lf 32438948806682)) (node (lf 8120901705) (lf 5534689831825006821388) (lf 8120901705) (lf 8120901705)) (node (lf 3178821) (lf 118754235842640) (lf 3178821) (lf 3178821))) (node (node (lf 12013887651) (lf 8855473077860397006892) (lf 12013887651) (lf 12013887651)) (node (lf 14161600707) (lf 1103489669972656136) (lf 14161600707) (lf 14161600707)) (node (lf 1035953273856082082) (lf 7969669061156398088212) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 918828891312324652)))) (node (node (node (node (lf 1597573) (lf 918833289358835764) (lf 1597573) (lf 1597573)) (node (lf 125906229502117) (lf 8855337974269622157364) (lf 125906229502117) (lf 125906229502117)) (node (lf 117111747289283) (lf 1103473178103300116) (lf 117111747289283) (lf 117111747289283)) (node (lf 61029942616135) (lf 828753600833699860) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 112711552835717) (lf 109960491778120) (lf 112711552835717) (lf 112711552835717)) (node (lf 130303739076749) (lf 9150620990736868098106) (lf 130303739076749) (lf 130303739076749)) (node (lf 58829979623499) (lf 134703731245130) (lf 58829979623499) (lf 58829979623499)) (node (lf 16175186156) (lf 8781442900588476366880) (lf 16175186156) (lf 16175186156))) (node (node (lf 1220629) (lf 131948912394251) (lf 1220629) (lf 1220629)) (node (lf 12550824099) (lf 8486484168583169130568) (lf 12550824099) (lf 12550824099)) (node (lf 981901281160872082) (lf 7305658325498614562824) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 3326221) (lf 7305766433879904206896) (lf 3326221) (lf 3326221))) (node (node (lf 4228112407) (lf 136347495776284) (lf 4228112407) (lf 4228112407)) (node (lf 1564735) (lf 1117015860944044118) (lf 1564735) (lf 1564735)) (node (lf 122060489244874) (lf 6272586616372495335436) (lf 122060489244874) (lf 122060489244874)) (lf 3342687))) (node (node (node (lf 4630585349) (lf 864793392096739386) (lf 4630585349) (lf 4630585349)) (node (lf 11208532105) (lf 981883680853770292) (lf 11208532105) (lf 11208532105)) (node (lf 8412670172896167501956) (lf 1103500666028621846) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 66527500755045) (lf 101165002719252) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 81605370723245044590002182) (lf 116557292945492) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 7449468967) (lf 954868679890862144) (lf 7449468967) (lf 7449468967)) (node (lf 43985633099844) (lf 7453115184498247565320) (lf 43985633099844) (lf 43985633099844)) (node (lf 1859763) (lf 792723701350400036) (lf 1859763) (lf 1859763))) (node (node (lf 5838725143) (lf 981883680853491740) (lf 5838725143) (lf 5838725143)) (node (lf 12819308723) (lf 1080973869248757832) (lf 12819308723) (lf 12819308723)) (node (lf 52232775721043) (lf 8781442887394336833544) (lf 52232775721043) (lf 52232775721043)) (node (lf 3293467) (lf 108864000032838) (lf 3293467) (lf 3293467))) (node (node (lf 4362346525) (lf 8265042159511796252716) (lf 4362346525) (lf 4362346525)) (node (lf 1581121) (lf 9150621008329054142554) (lf 1581121) (lf 1581121)) (node (lf 15101321423) (lf 7453232280287582666764) (lf 15101321423) (lf 15101321423)) (lf 98965375057948))) (node (node (node (lf 7231862348606289805445) (lf 1116994971498381370) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 58826892337187) (lf 8855473082258443518004) (lf 58826892337187) (lf 58826892337187)) (node (lf 48933166964805) (lf 134701181108260) (lf 48933166964805) (lf 48933166964805)) (node (lf 58830449360938) (lf 7305793441184017317910) (lf 58830449360938) (lf 58830449360938))) (node (node (lf 1187857) (lf 7114244107) (lf 1187857) (lf 1187857)) (node (lf 62126769446957) (lf 9150593972437638709312) (lf 62126769446957) (lf 62126769446957)) (node (lf 7449747535) (lf 828744803935240200) (lf 7449747535) (lf 7449747535)) (node (lf 16712106200) (lf 101166210482214) (lf 16712106200) (lf 16712106200))) (node (node (lf 1269787) (lf 1008916274136809500) (lf 1269787) (lf 1269787)) (node (lf 16711688377) (lf 9150621000632472748108) (lf 16711688377) (lf 16711688377)) (node (lf 66526426882121) (lf 7453376393276635529224) (lf 66526426882121) (lf 66526426882121)) (node (lf 3195179) (lf 999906875724660804) (lf 3195179) (lf 3195179))) (node (node (lf 123158188531856) (lf 981879282807259180) (lf 123158188531856) (lf 123158188531856)) (node (lf 869299194305052832) (lf 1117019159479009382) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 15101313184) (lf 101164465651724) (lf 15101313184) (lf 15101313184)) (lf 131950724382748))) (node (node (node (lf 106507) (lf 1080969473014235200) (lf 106507) (lf 106507)) (node (lf 26941055082509) (lf 9150485882748046737466) (lf 26941055082509) (lf 26941055082509)) (node (lf 48933703852041) (lf 134703329247300) (lf 48933703852041) (lf 48933703852041)) (node (lf 132507192058063) (lf 891813891624452122) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 11879587985) (lf 1035951066443415563) (lf 11879587985) (lf 11879587985)) (node (lf 132504104607917) (lf 8043735289215570313288) (lf 132504104607917) (lf 132504104607917)) (node (lf 62128917192781) (lf 7231817306008113594376) (lf 62128917192781) (lf 62128917192781)) (node (lf 3195139) (lf 891813892698193962) (lf 3195139) (lf 3195139))) (node (node (lf 18143888236565) (lf 119852807929884) (lf 18143888236565) (lf 18143888236565)) (node (lf 105015911276715) (lf 8486529211176512684116) (lf 105015911276715) (lf 105015911276715)) (node (lf 136904298930377) (lf 6124985642184786214924) (lf 136904298930377) (lf 136904298930377)) (lf 3162439)) (node (node (lf 55528894275619) (lf 7379535397975390371892) (lf 55528894275619) (lf 55528894275619)) (node (lf 8338874188302428700867) (lf 1103500665089097736) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 57731139018789) (lf 828747003763834900) (lf 57731139018789) (lf 57731139018789)) (lf 981879286095626284))))))
set_option maxRecDepth 524288 in
private def p32654 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e743d6479b8f3a1e8a3bcc7ab0f351d1e3d587468dff1ed437f474d8f6a1de2383c7b50e99005638380148e031c0400a46ff8dfe005237dc6fb0029426e1b6819b05720e92842c067210941060d490409fc7022c7f14fdf81163f7a7f0c08b1fc13f4e02c8fd2851f022c14744ab811a12aa054c0870151029604380a48c271b1c30943398d960ce219dc6cb067512b604684ac896302342584275811609d2136c08b04d909be045826e84e3022c1384f9581163e52139c08b04e514de364853688a701c4229407b80d601ea051c0870145028604380a0814f021c053414580da0512308c6c70c21186636386188c2b1b1c30a46178d8e185a29ec6c90a7914e636485388a6b1b2429a453b8d9214ea19bc6cb066d0cf6365833c866b1b2c19a4f8981123e220bcc08902f105de044817688ab01c422a445780e2115a7dbc6cb1f6d3ece1fa8fb29f4f01447d350998cce1bb284bc0f7010e028c05081d5212e19ac1cc82a2a12f03dc04380a3014219ac814c29d0dd93846708818102fe3632708cdb1030638423afd0290ebd404633584cc8b5f16bc3b84773835617640eb476f8bb2076222cc07108b11d663ce87728e7f1cfc3ac4755857a066c1b6901107521d543d8876e8e6f1ecc39b5095848a0d5a849c1a701b93e5e0458f968e4f17fc5ea422780ce089a05fc727017d1c0e0338702a123144c7cc508fa06e025a846c2f101b9422e17980dca1131a4428250878efe1c2a20cc419091d421615b9010a1071e043c6c7b50f19420604582c301b912be04684ae8e43018c05f87210f661c2c03a800720290c0618080dca0ff03fc0eb507d87b20752259c08d096541ee03782c501b941de0cd808120ed41e61e0894ea0ef042439750758072025a838c4d900c60fac838507380c641c62348446a0df1e3c282506d81f21a9a395c72b017d41ae05f87210f661c2c03a50698b9a3e7a833c70f0f254196237878380c61e0a3b8c0bf0e4e1eac3b883a8a0c70dbc35a50618e4202fa82fc36d0751405680a8226a0bb1c3c3b4505b87820b9a82cc5cd0a11415e3d58770a03f005405f901f0dfd4156085905380da06d40a2477b8f621dea3c4c7750f111cfe3ce873ea06f40dc05f47238e4602fa810c36d017e40840b34f9f817e14247cf8720a0a30b2434f504f8e1e1c62131c36d04c5413628985ab0b2128e604182628ec71e643ba871e8e3b1d8c3ce871c8e0b1c143cc4945a09a28e40938944a09b04940948978a017402c0e7504b8a2215bc29347298e5202fa824c30f064d411e1878376a08b08ec1a75043847a0d5a812c0f720491d4607a8750a01303140659008a0830f4407d81d48ebb1ecc3ae503f8f621d52387c7b10e1d1cbe03280bf0e5e050281ec30f064940363af902905c91c5e3da87168e4b40341724703817e1c943818755045540ee3da875ea05f019c81750398322060405f8095206f1c843d98714a04f039413f82e48ea3021c02580a08e131e24382c0bf0e121caa37ec7510eb21bf4382870b0f0e409a81ac725017d1e0e05f87210e4a1bf4381870b0f06409e8138074a0671ec43c150318eb21e743c3502f83d6089a816c0dd00520512815c71720531ed43b3472f8e5e1ec4392476b8e0a1daa813c009088d409604390088e5b1ecc396473d8f561cf280dc067203602fa80ed01d0ea1408e3d987508e731ed439c477f8f661dfa810c739203f1ed4391501ba0361ca2805c0bf20161d0a0bdc08902f51cc639887ab0ead40763d9870aa027022c8094fb1811a3ec280dc22520331c143ac50178bd2196280ac759017e1c143945013859a09c20bec08902f940460f5822482fb044c0be500f85c6403605f876520171ecc390500980a60282803c08902f9401618286a6a00719f437950018d92108c29a4fff8a02174236fc6c50afa1b7a7fec1c10ba53fee0b281869fe71b2c7f94ff985ae0f12370c50f0a4d0d7e362835f0dc13fde2a785d29feb1b44221854c9fe70c4c19b4ff18d8a1b827f7c1f100693fb60e583c69fd7144c2c846e3838e0f1a1b3c6c506ce1b8a7f4c6c50dbd3f9e1c4838b063e09ba184cfe50d850bd618482f501b93f9601780310bed3f8e0fc82cf04dd3f86166826c83930b840e483ca9fbf0b2c1374fdd8cce10bc2664fdb8a1e14927ecc01b006210da7ebc389071a022c0f782cd04dd0a3e0f7828f04d93f561d683889fa70cbc08781309f3b0fd47ce4fd1811a13ac1fa84b29f9f3f3c6b684671ac53f3e7df8d7108d635827e6c2e50ea21ecc3b24fcb872a0e327e4c0c50192171a7e3c4f11f8b06d42e34fc387321bb27e0c0c901b2075a7dfc47d08ca359a228c07108a13ef603580fb00f53eee3c28fb98f561cc27dbc393062a0cd27dac0cf01aa00d20f8c1f103e61b0a7d9c07109d611427d8c4ed09653ebe07d81a703a93eb627a80dc9f57044428f4fa98356171a7d3c0fb00d6122c03d41df821604ca0ecc1df018a0762372c57f0dc93e9636286e29f470f5c7d0c0ff06153e7e3d9878e9f3b023427584aa9f371b2c10d86189f33127c2c74f97859e09c27cac1f504d93e4e24f865c9f231ae433586ec9f1f127c2ca4f8d8d9e3e2e2b186da9f13046c0bc4b7b9f122dec2aa8b9c9f13156c2b38b6e9f0f145c28c80349f0b1b6c7c1c6ad06493e062d58f7f8a26163a7bec2df0501) (ReplayFast.packedGroup 6 0x1bca8fcc27f1b8547de04680890b4547d62808694a3e713fc2e851f1881618028f7c6610dd947b6101903ca3d7086c30951e99c1e37fc0c08d84a3cf159c36d51e58cc647728f1c5790a6947867c688d6a3bf085c15051c18732021c04582ff2381126e24c849b203d4776046808709a1476e2f48602a3b3098470651bd811a02242dd85a29c1b022c8de91d90302060c70651d9a37a021c0458d8102fe36aa8ebc5672271475624f8658a393023404491c8a3a7474c09381251041474e3df81290f99474628785570a4d473e2f48261239b127c32f51cb8252149a8e4c5150b49471e2898f8ea38b16a42c851c3873646ea8e0c665054d46fe1308376a37b021c04580891b3e39a40c28dfca21f138488751bb84260aa28dcc087011239ac6d081851bfd453e365914ea36f0c3c1b951b5830636ca8d9c057014946c61308370a35f07dc0fc86c2a35b021427187a6a3570af40d190348b6b172c2da51a981f20a3405251a781fe46960d480dc898f131c37651a381fe46860d580dca33f13cc22b4f1f85860a240f7826c87a30f641e88f1ea33b378c0208e3ea337013c03d4b3b8c9a192459d51998c86191c31f8b34a32f14442c851958bd218128c9c4b9096e36228c8c2df0789463e6c881511aed463607b8d8ea217136c234910b0891462e348900d8cae40328c4c58d0945461e02c81368e371cf438d8094a30b419c28246798cae19e28c1c08b059a03728c0c105021235e28bfc05d006945f62f986c28ebf0abc171875f1471099615781e504f209928bdc4e90c3e111a8b0c4eb22c145e61c18fe0a2ef0244262517584b20e1a8b9c29b01f202928b8c3ab06320e1a8b7c50f0aa2149a8b6c5e70d6945ae2f38602a2d3084c19a413b821a05da09ac13b003604d28b3c6bd0c21459628a9000a2c7145429a516187ea114a8afc3651f4910fe33086a6886b10d400f843ea2bb015c26483ef086d456e35f8616a2b3145429b5157862a0e328aac5150a75454e18286a0a2a310a429e514f872e1bb28a6c3130671452e2178616a29316a42d051478a9e176a8a2c6490db1450e2aa8526a283100429a513f8aea1b6a89ec30d064d44ee2f8803487c70c141f151398a4e1aac36d51378396175a89ac6a90c0144ce2f885ef00690c0628a859e85df0bbc1805131872a1bb2897c68301b9245e36786da91ff153c36d48f18372177a43bc2df05051f5e43b88f10fae23fc2dd8916a25b04ac0c54917810a020c48b86f1225719bc32e48db885214d243bc081010a165428988da90a70e7c1e347d7922e0214041865d0cde1bcc42987d710ed214e0408083073e0dd41d68852a25307bc1375127810a01fc8905125810a020c88e512385ee0f6a890c4ff09811f5e040807f0fae447e0e38188a23b17a432f511b89de1a2288cc0670f0e40cc80c9035001a089a88bc08701ee037288ac6eb0999444e1f6848508a1444625784b307de13526eac0ed01c203ac6ea510f87d611bc886c4472217421c03a5109834a43ea883c03f01d611ec03a510585660f0439487590749440e6f786251bd1440602580a2a1ff06b40898176a1fb19ac26950fb8b323e2287cc119062a05da87bc10d21eb06940bb50f382ee05ec08d859ea01b09e40f2900ca1d303fc87481d4a1e31b243764f758a8a05027b3c1b302893d967b384dd09ce3d927b3cf7509b63d9a877c031021e044422c90ed8c521b0a2a6c5130a9943ae34e830aa1d30f5c1ec902500a60a6c14c90cd0d924382873c459091d43961fc83f70d85408604182b92041438e80e8226a1c30f5c37650df8d021bc283ec0ff20f943761898334a1b7122403d50d989ba1e9a86bc06d0366037283ec1a720f9406e15b81eb0106406a86ac2f70ea1424e0369092a1a7035c0ea50d18cc61bb2867c1a903a93eb60db8faca19b04cc09d810f0669432e2e78502a1930f9c22250c787e210ea862c2270026111a861c34b0d85430627884588cef0ac4310868f0ced3eb616a8faca17f13c422b50bd8366418285dc3ed09e2114285cc4bd012942de3118deca16b0fb422850b3801211127e6c2b10c421a3c7e68226a163152c0a0506f8f4e41ba857c3ed08b140a630d8458853f0a7c81441f183e2088a856d01d210942ae3878074a15313cc1f68452a14f1c2c852d0230449428e3119031205d4286311909f87ce111a84ec2d5054b13cc06e42a1854a1bac150509788461332806c2af201a0992847c78f0a050a7602a80f7053a028283bc02f022a0cdc111507587da10ea1f8c3f307e21b0a839c19d0f4d41860858144a0b7014c84b5031a062111a82cc07f211d40560339014a073038c81c46fd80d21bf23aac0670ea9098e04182629f7f137482c47b58566416a3d9c2bd20ed1ec626d90728f5f01fc83a47ad88fe3efa372c6c50dc901d6031807482cf02040b3422580ce089204bc07f012d0996041826482d302040b4416d810205b2223c069088d024e03f8092888b01a4222444b80d2112a224c069089105ae040816a8453019c114422b80ce08aa0a0c0650281128e04284a2812b01fc04a409980fe02623d5c4ff097d099e04182668e031ec438047a18f621e823a7c7b10e9d1e9e3d990608df71ecc37d47a58f661e9a3c5c7b30f151dd63ba87ae8f471dd43d2479f8eea1e7a3ccc7750f311df63ba877c8f3b)) (q (ReplayFast.packedGroup 6 0x184233846900d635ac6ba84b90a9622aa030c5d901ce023c03f846709b611a4069806f00d6018401284d10cd609bc6918d6b1a6635d41f582b70dfe068439143d588d249c206ac46924ba49c2013c3d124ea11a422d92a701aa009c93884ad01a2030c1ea84c6a543166c0bc428f86f20a3a6dfc07f010a36fa6d3c18502fe369a65ec6c106ad0f469428cbd07a143ae06880c3002e075405080a309963f0a732c2df0795358e950847508f63db268fc5370d7a34261238612997b01c40368cbd090205247314cbd80e201b40a48e648f7311ec64743d180e201ac9428d4107a21ee4684806b00e201b40a38ce49123061444846ff810607ac37f489181c602523dcc07100d622446b1806d19ca0414037807100d6347c0368ce501a2030c3b981d51aca0f640d08d391ac20ac407984dd0f721cba448c06b00e201b40a58ce487a301ac0388d6107a21eb46b143d180d601c46b08891250a01b46728d4117f2116c0138017028e04fc68485d91aca4a1c37683d10cd619a421c90e887a31374037807100d6347c06980c3197a4aec15882bd057e34e41e890eb1ad14aee95e806f00e201ac68f80d300c2009481a903f210a4aea95ec0d300e201ac0128083257709bc6954cbd81a6030c038806b002e039c0798cbd1a72029433183d906154a1e06880c307ab0f540ea527d8d7a14ea448c06b00e2116c448927d1ac54a16943928521d301c403590e91aaa35842398d66a1d301ac87492931ab943a6230845d2521416e8749025052e416a95bc4731ac14a4e2339292a52b11846764d1d9a3e34742308d22a50f4adc23d8475252a4a1a95cc27f012d4ade94a928500e24a869508f54a56b1984904529588de11a423192851ec14a363cf8734a50b4a7c94692b5252a4a140358cd0a56b4a5403584692547119c66b47058e0a141a94ac07100d64a8c94a52a583c60892951d28d253d4a0e9418ccca4eb01ac9519275254a351293ad2a308d249d2951c06b00e235049518f3aa55f152c470864f11c94a6e94d8f5709063d6a94dc47925354ab6231846f08da3d8a94fc07100d64a7c3d692af255a3582957c46b08da35c294fd29f255e4ab294fc07100d64a7a959c1eb20294ac6101832aa55f11bc2348f76a05f0adc817492992520b7c44052ad80e24a5a3b3c7070ecd4aae6b3845f1ab94aa61cc82aaa54f009c00b86c90d8e10ea946c53325194a962378f48a547120479f52a189023d6a945c46908de4a2a94fcfcf1ae54a766b18f57253711ec7b752998d5a0c9a94bd29708fe12047b752979ed2120c7b65295999e390c2408e46a52711846ab529180d635c2947c5ed0c254a360118017026540e60409038a51711b47bb528988c63d82943c0711ed94a162378e4ca50738d42378e3ea503120c2368f3ea4ff11bc7a6527da4b6162293dc1e3248d49e601380170cc6198421c527787d6128a678d2771966060c6785277830a05fc658526181a2030c0ee9260a4eb01c40358d4108ce352a886c013000e4432939c07100da01ac676846719c949c6038806b1a1e119c684526f8cc21842936c5e70c014986036806b24c149ae3348fc29aeb11a42338d74a4d319a43765267a0ba0b92448c89111a615cc44548918aba158444852659a8e053c66f5261a4be4984666806d00d6498e0a38cdea4c301b492f806b1a0d497e92f814d02a637c292fce0f02923942398c2270e62050292ec0d10186075a92dc3611fe149660a681531be9495e038806f24ab19f431c5253875a0e441ef525180de01b41da831906ad456e334821f22b60cd2927c06f00da0c4c1a9524d80e201bc925c5ed0c6d4926037806d075e0d52923c2b120291bf637e8226a48b1af436081faa48709d41379241863248fe1ca8388a47b06b40a2523b87ce117c222523983c648de15f8226a46b140c855d0ab0f2548ce02580f500f548c600f8027005a00cc7c38538a45f13cc229522d81b203240ee522b87de12aa803c107030605a22ccc599200d48a62c6816ca44f0b041d4522180ca0684394521f87fa1b0a8b8c2c5051a07d41374baf89de0ff42564a358d9e28d45ca85bb0dea1bc41cf83b50cde2a3c5d786ad0d520dcc32c815f092e168a51ac6cf0d5a28d41cf83b5151e487c1b94a358d9e1aa435586ad0d9a45c45678bab11c6238437a86f30b5217042df866f0d0e03745d79221151e28d41c98395149227944c48325064e196c2c8827916a705fc1e54a3586322ebc2c588e311c20e1c1c4815f146a3e3c5a94a3581ba28d4137809d0cd6488a910cbaf1f322d4c913866b2441489e5d7858b243e46fc4f29225813a488e88884d0a43f05944c451719756238c4709213075e17042df86f30d0e03745d781d322e22a3c90f8399244326244f28165237d487e5d583af2426170437986870b7e238c47080dd03a60d741ee517186320e441ef917105fa09bc51ac02f046e05141ab4975872245c24a0c941024a04a44ba49419282049c51a502d80da40b290ec0910319486e1c886eca43319f437852178d9a1b5a90ac5e90c01484e1d786f4a4231924907c603241b1aa436c520b8352460a904c5ed0c2110b633885eb0cb1107620e842d0069481e02b80a8a40b0b5c34b5203810e022c334821f055148068718074a3ff16a42ea4f1b9e06378c13d8f1aa3fb049c8e851fb873e) (ReplayFast.packedGroup 6 0x1c403f8083010a37243328fdf1b7e02046d280b30d3a37bc6f686a50c420b0c840923904e206bc3ab83691bca415c91340ab80fe020c0428dc90cca3f7c6df86610f6e02ac00780b7016602d422087e51b6e07bc1378223059e013c8818cbf22321ec23f2c4411b7e021403f87e5197e01ac34e91030c721f5a34ec6610cca020403f80851b4a020c6e486eb00fa1a747cb82cf070603740d287ec8fcb02ac05b80b5010a01fc23490b70df916763db87db05e61fd425a87e50b3a130a404c4af095a14541f7853a8b3b20243db86350fb6009403f80831b9e1fd425a8dcb0b3a007c40684ac8b3b18d403f80831b961edc3ed80250fca373c3fa84b50b3a203627784eb1b8e203465b8dc3049a1a92406c0ab000611a440680748b3b01fc04180811b3e198425784ad0b3a00cc01883ef044637146da8dd1026217fc6c0853b1281203605580b700fe020c38987990a123efc2e48fc11b5520263db87db0fca3f7c17987f5096a203406d82cf095a0fd4404480d9fbe1fd425a826f006612b427784eb10130214041863910ca1f5a402c6250df918d63db87db004a0bcc3fa84b5101a2024261880501ee177c07c82f31012021404186610c6a3c4c7888e990b9a449447e4635818e3f7c137827103de18d244ac6af0b2920363db87db05e61fd425a8805019212b400f8809015120163fa84b5014e1f9640482f380fe020c179463b818e03241378033095900963ed87b700fe020c01282f3923e1f9433091d1121900963db87db00fe020c406863b004a0bcc0fe828510090bce0408085010639e40d8807f1b9219843fa8809096a01f475a889d01f245cc78a8f112366005c0258f071a5a11d42ff8895091e0bcc27880dc913b020c042912b0d49009631d87b70fb620344048fdf004a031c137827103de0c1c31ac6610dd60204042807f0c6a36946db838310e31fb407d82508c6b03d412840258f6e1f6c4048fdf0c762034330800d016a021403f88711b7e00946e9889d03de088c1378ded009e01741678cbf1bce37bc883862121c50096040807f010a36940d88fdf1b7e1a741618ded1bde09bc310802503f21f5c84084f10c69227603f8085010236940d8807d04a201ac352882989ea0b3c06e47ed810a01fc6f28dd31b620f7c1e088290fd921c67ef87f5096a029400e804b00aa09bc16182508c771edc3ed87f5101212d4055800f000602dc040808500fe020c27684ad095e00cc00f83ef07fa0fd42cd863b1b3e39d473b80a501ea39ec67b845d00ea1c2c3bf844710cb17ac32f463b810201fc7ef826f018e0b3c0528da91b463674312863b0fad20363fa8809096a130e406866d010a01fc04182850986197c0fe84010bca1852427c4f122252016404880d0cc2449440248098cd219943fed125121d1f9648f866510111f6e3db87fd01021fd403f912712021f942f181b903121f6a417c203242120a610188708fcb1ff43f288c51066237a3f2c7fd0fea15e43f2481d8d9e1b5a3f2c08500fe1f9444e48018af2176a3fec7f5103a021404191250cba197c33786af0de21ff42d48f9911da449c2dd88fc8ffb1bc42d486691f321ff489385bb1001207604280830cba021403f808325820a0a3fac08500fe020c41486690cc2199c45988b70fea197432f866f0d621bcc141839f05be21948d8881c905320a403f8083116219ac3318805121e243414182df10e2020404280830cba197c33786b10de60ddc1d6884e90534b0c417866b10514b0e041807f23a3080c142484586320d3a419c12923a120be892880890534494459481d875a21123f2c4fd09811ede3f28667105e207441488330f6e021403f80830cba4b0634884c08f6f1edc41988298cc21f96417912510511ede3db807d010a01fc041882f0fca4b043eb865d224a197c33788290bca1bc433486330c621bcc1198fdf09e206dc06e8efb01f23742960c82f010a10b23f2c07f01064b0441486690fc94b06324925b10751f9614187e4a57f0eb437952bd875e1bca95dc389071e0e547f152af81ee0282886d10d04514a9e35f8636a53f03ac37e52978d820d4a948c31507260e228dac4ef059e1a2237ed10d0df946567a28f530cae3c0a737c40b2329369e6d391b51cdd4a2e07f85e0a50f192c322864f17ad0a6607c829906154a162348d629f9f4a147e74fd7871a0a247eb47ada50a35c43d68d72a50b4a2c94b5279970e102c5af52758c7a192c3248b3ca3332cdc8cc8b308b33046c2cc527383c60af4112510181ea4402938c04d03bd497628a85a0a46f06c409d515b8bea00d2875c5670dad43a61f484b709453f7e0fa8fde9f3f069c733c0f703a935d602484730bfe104a6b5c39b22b534ce15980f30d263e7a691c0570141342e04081090332407a662c5570aba158c5be48ab9f86075237fc6cd0db104163129236804f01b40358027020a49cc67443d18e321d3c103410587a2009c036846908de399a013c3d1020a118c234846f004e3d821eac45d1add041601390e880c314442924027804e4a7c93a83d1250a01840a4845b24b64a44035810524f2342c2c485d9255e35ba082c45b254e0524376806b250e342a06ac5a1096501860a39284804f4a140a3802707a20f5422d83d108ce11a4953806b21d63312013c3d108d24a7c94281050082009c06a92710bb2))) (q (q (ReplayFast.packedGroup 6 0x1d8451c53c58cde1bca9e1c56f26494f062d490e8a77f16a437a53bd8cc24a3a5a7c555169d4eee3308618a773156c5a253b783960f2a9dad3970b1d4ece2d49218a76314447c753af803a00cc21b53ada7521a229d5c05104a1225624f8894a7531b1c2f686c2a617087430c490d921a288452a856514792436985890d0ae2284a985ca190ad628ca6d1c4a70999154e2a98da30aea33145b84553a7524c2c2a953a996ce2df42af8b008aa72cbc2a98b9ea74f05141aa53a58bd619c432d53a38c9e191453053a18aea158c520539f9f1a29229cec64f14394e6e1c4838b01160c7a9ccc55d13cd4e5e2d4910aa72b0224045838aa727158c2bb8b0e863f0c7c19080349fcf0e2c0458fe692530eb41ee48139252204a9c8c49f1f014e3e161826ea71b087430a4fe7875a3f9c1c5938b859e1bca9c4c0db0b8d4e1e1c38fe30d8547be36391eea70b10bc9c1c3ef09594e06363831f0be21b0a9bfc64f0db94df611a85ed0c654dee2a7853ca6e714343599372a2eb196c18c9174a6f308dc9bbc6370c664dd62798450a34f199c8d35373a55a14ea9b8c667085e4822989c2df26254dbe0af936d86320ed41c4536b84b24da618c83b5070d4d9e16f934ea6cb13fc04884c0a6c717b430a536184fe0caa5eccbd90c92193c5994bd997b2193459f535f8a9e1b727b5c6cf0db13d7e33386109adf3d7c7b584631add4d763329130a6b7162429a534184064d029acc05301f202829abc63f0dad4d567ef8386a6a70e341c482cd04dd4d4608f9298a69f071c1e5534d88fa11dc2358f54a69713543a8848ea58b0364962534186524d0430253498be2083c3095299a5321b6a9a3c5f10422184a9a2c23506ad4d0e02984d4a58b032496253418802047c29d513d823e44f299fc515267b017499dc0590a75449e3309126a66f198434f4b79a66e2de299cc319071d4cde2ad8b6aa66b144c5b853338cc61a7a998c511265f143c5cb4af78816102457b532d80ba10ea995c4050aca0182994c23510894c9e1018f84a64b04a489c5323881614a2990c20323b54c7e35b8630a5cf4b9c259531d8f361e1a98dc12b08164b8a98cc3b90de94c5e2a78fe8a62b0c1c353531387964c4c143513b8c32184c218913a9ff30e7c7fc5313830a0caa988c30507b54c3e2ad8a2ea0a34144353530d83fa184a985c5550ad62c3a976c5ed25d94c2618380dca60f0c1c35253058406379a981c4d5011e0632980c15f071d4bfe19583270d661ab429485ff0db14bf692d8a62a1170c1c84552fb8aaa290297cc57f1fd14bde2a7848ca5eb015405452f38a9e1b8290fc3fb243d3f561c883191fa937166e2826ea5e3024414252ef8ab625ba90bc63f242d4bb611a8636a5d704ac97152e987fa17da973c4ef0d3d4b9604782aaa5c7243c2945235a46a2f2a970c12b22714b7e28792dd8816149296dc3f509d612b296cc21705454b5e2aa8980a5ab023c88f42ff85fe1a9a969c07b04a14b46324864d143d4b3e324864d12cd4b360e085d6a59719243258b40a5930d741aa51418a9e4502963c10d02614b160ea85dea58743dc2ee52c18d9244c295dc027114921860138860a573047c82446f7873e1bda956c11f064d4a6e2b786daa52706e41e3523d8252412a91ac551174d48a611a8638a44f0ff42595211873e1bd2901c12b2091475e27782cf23ad225644a865ea24f0ff48934dc585863712789c1f91e2547ee33791faa3af09d401984b2a3a315542b58b14a1730c3485c51b38c86485a8d5c5670ad62cb28d3c425241145ce1a89143835a044c0bc512b8b56174a893c3ef0c21442e1d686f4a207192436e50efa5321b62874c3b50de9438e2128dd2a173057c91f50b7838e063283bc5e70c7a180282fc39f247d3f3e7d586c28f5b3f3c3d65021838e174a7e0c0f320dd3efe28791429f2b156c48b4f758da21ad278ac12b23ad3c4e0f786129e23155448b4f07884e135273dc12b0a4d088611086169cf310942474e778d620c9a73ac5870bb537be0d280dc9bd707f41954de982560c9a6f3c12b0655379636686da9ba7085c30c4dcf92d219244b34dcb8aca159c59b47c7804e1f1a6e3c1c7030d371616786a09b8707d416582749b7f031c0628275005e05da6dac10d027136a60e38ae89b4715942b38551163136760d281da96770bec353491f8a4e243e3598326921b15942b38a209203071c2eb48fd81da48d2476c19b2041237e0859076918b18fc37f48b780ce46aa2dac4dd0b6922ce076910a91630ae482f489d89e643ba448c6bf257521c602192b8901b11bc94947fda55a4a6a3fac19d24511fb60d08f748fcb18fc59d47db81ce42e23dbc2c7234d1ed633186a684c70ae413147b181de1ed23d7c4d921d11d5e02088908d3b069c0a2467f822648f231ac63d22d5167607087ae8b3306c42cc428f859a0a3a261c39b24050bce0d890fa81670b2c7ca40ab80aa088a012c7db0f6e1fd425a82f3004a130c33487fc804b18d4040807f010a16746d280831b9200943328fdf1b7e02ac06d827107061bdc042807f0cfe13cc6f687d70c4637a2055c6350b3a02ac03f8635010602142ce8dc90cca3f7c33080811b4a1edc37580c704de09c40f783831b6e0c1c43840ab80fe02146f580ab1bd219940418dc90f6e02cc6db81ef04de0b3c16186a48167) (ReplayFast.packedGroup 6 0x48ea9a8c08b05960372937c4e107d61112858c107032205a27fcc1a12161334e1f3845f0a461042425cff90d45206627f85d481a3206492d88e5104a01bc03680d110960ebc1ab830d064e04a493788be9097234c40c925b11ca15d49a8882481a3206492d882524a2212c95c886b11a6072c06180d103ba23942ba806d00d6334c2c2885324df01bc0368357296a1b0446c926f0a755336037806b04a5532e3328fc29fef088c128485b81d601d240cc0d1103216a492d88d32996030c0ee885b19d63e544404ceb83963fda42dc06d00d61574675925110b63e5441c485b9f1a216aa65c35d2491206690988d329962064a668861299e15f44198868a99f3e3444054cda99a234a40cc819299b072c9f754cba426234c2ae80d1018601b40358023002e07740988cd2a9930e841e254c78ef6104aa62c1fd04a5216e824885aa987496c440503189d2078c81854c1840618d2a5fc165209949be013888b0852231446a4907885249ba469c90711a552f61ad924e9a1f05240a38d0ea977190c36c54b98a9e245a483d25b120e158c367925b0db6241aa5bd3fd03fa096415154b580e201bc036863729671afc1ab54b18852458a904c4292411416e373905a9163066c4584f258b523c921f1c39707c552be3348dd2a297199c8a5487181ca21c29a3c669268d4d86085869c8937021424d5105832a4412818c6252062041217ed36107950bb617e82ed01b952b602d8fd9026552ae31c8633295317cc22854a7842e4a3aa52c04d00f545a61cd9168a9471a1c37954a1846618caa4fc6612821527630893490839526e1cd86eca933016c21b54978de60b3c9c5838b292b04640bc549385be0f22a48c30f291f0494193512f8d0244baa46c5112917049c29354898592468aa43c5bb0bbd24a61c88928a3d717b48f5538d863a0c6c92685ed284e10749c6946aa90b38ec6a381491cb5520e043808d09a55206044808d0b49410e821835088631984218930aa8ff1984802547d846a4ddaa3dc0f5014951e62f784210c2133760a9814719b951ce3308433261507ee116831b03f551560fe903ca4c70c3c35a525f86aa08ec30991f98d7e0d42446c5630aee22328bec05b026d3d9e189917c9df30984140456ba8aa15542b58aa89d873b0c6f1827d1e053bc69cc89f09d7b497c683926319993aee21784d49d6f108428b853a9d6b0224045838c9b6f36dc75d827b1d693ac633086129bef3bc48fc8eb09baf02346fb4dcd836e0e226dccdb91df2375c13e8ebc9b7336e413c827f1b9936e66dc827b1d6d3b0616182709bc33b046f0827f1e311f6e02287da9ecb07bc1394e5384c2411a6fbc3ef00692a0e6fb8a750ad62a0a6fbc56728e512c625885ef07de185a686c4b92071334e6758e1319a605346fb4ceb9a1a33ac0a98e529a1b051c0a48d0c9e4b138c7b24a6394c626aa791c3531ece0d3a69dcd3b1e46118c7925335a78e1692997d335265e2dd2a3bd46b0d8551d618791b0a72715d49c954738ae229baa38c35328df045c3614a63940a0984531546d88ce12046a0546b86360c7401a51d18d561492789cf1304e92afe55f91d0a8d31b041a74f319e62519e78c83c11d41519602d8437026e0c4c1f85463821e04443615461863a0d3a8e8d1d115892afe2b78abea8bf51047cc4b658ade2d92a2ec51b0959516e2b18b16a8b313c42494abf8ac62afa5b2c56316c93986730856d0aae2c62a2bcb8b0aae2eca8e8c55715a112962689111094a3ec24ddc5630aee26ea4ebc56f0ac6275a2afd1d1160e157c5b65455954e157c55f4e6196e215845854e5f93ba155c4f34ce39cc2338c2348e5ea8a718fc3248a5ea8a33ec4267544f8cde4ff2a26c3ed08a9512e532864b1441512612a919b049d511e3208be087c70d8c1f15309a43219f480185bf0d4a0edc984541ba8361b5aa22d429066950f6205943ca88727f41018a64a88316a42ed543f8f1a1e42a1ec40915f550de2059436a8771a0c3795439a6de3e3aa1bc40915dd4cd62889334a83318f43389418a7170edc9c583869733158c5cc54358bd6196aa19c11f0a6d50c63498724a2b717cc8ad50978cc6425a117c5f5045d50be20f853aa857047ca15542d86ba4c42a01c20306560c9408f86b1280614eaa15c4010a7950a610682190069509e11a85f3089a18daa12c6630999508e33184d4a8431d8c281541f8ace3e1403085ff0db9507633194108e2b1e2c38a541b8d52180aa0cd1db0d2e09e49fe541781e61a4415a8724a82b0964337865aa8270ed480154118cfa1a7aa07c40b08122be2578c40b08122bc29aac31926aa2112a06c55125bd4ffe2d593fea81713fc2eb54098ad204a448f5407873e4642a02c2df276d500e2008604a803125c26753ff8aba174a9f8d3f10ba54ff62f4865aa7f71bcc9fcc4f50de94fde2e184a70b454fd6277921f09650a9603882a4a7e7080c19253f18b524fbe42986f4a7db127c25f53eb86ca3fc29f4c6a70492123a9f3d0e508b14f962059214a7b719bc9ed53e3892e13329f0c23506b621129efc4ed095d4f7610d8614a7b70b7c34c53d98b5248429ebc5831fd14f5620e8610a7a7439431b53d19fbe0d0c1c353cf893e10b29e6c67127970b7c34b53c982520c9a7f3c3ad1fcd4f1e27684ac8ec31a0434f422f845e18da380c1e50e02)) (q (ReplayFast.packedGroup 6 0x2214185881705be34e227bc0891a02023427b4d698b4623ea010c0891a02022c6958021005a00646a7939b06da217a6afc08b1a5602346af8d690cae2492aa7c08d010e46f447d849f09a222f2aa2d54524b602346af89150c8218f4454892b124a123caa6c08d010e553433184d0aa9b00b400c88bd087a552e24f9549a39223eaaa3c02d003247942498439091d13de2d184f711f5551648e83611a8144ee333913aaa871bac59d55418b12458aa9fc2fb0cca1a9a93ec42f24fa452aa9ec0310a36541e2d295070b3d16e625385b90b3d08863348433044154ee15480f9014508462f8821122950e161c286c286230e6c10982a282430c440908326a8a73004a298ca2aa730a343a85531aa6228f2a9bc6c50d921b2c5328129171554d607d919aaa4b11a423a9524aa671b9c3535525aa4a326aa29c4691935295ea298a570c862962a98c40b145954be2cd8fa898eb03b40758c74aa5b078c114552b8d620c92a94d20d0c01549e17d87b4aa4b325402e950eaa471dfc3bb552189ba23f2a8fc4c9087954760f794d4aa3700b422c5519897223f2a8bc6c50d921b2c5858a212a2b04ac4b45513932e04ac5be551180a241d2a87c6c70d9241d2a86c6c70d8a1b24a82550b92fa04a44a455098d921b2c8e9550597062e2c31e8b86970b1b1c3648b850c8619245bf4b858d8e1b245c0863f170953f64ce863d134153ce2ba8b6699a7373434f4047808e334aa53c38505e64e1aa44c31926da51ee33f8356a8e309847be53f987f6165c25952a98d924a8e1a78353036651c40a2526587320ebc8915259862645a2858c5a5246e167a805d1af04dd401e101920e9cd7014c0544e5b842e19a49544e2b842e19a43094e29885e14d26e6c4f5291129760d88dcc887310f42bc84389407018c71449a99352280c1308a5c9c5301940348ce49c0f17340e7404b809651ea6a9c05b0a6923c633494a68ff3354c3fc88f09c0b199c30c4dad821a04442d04da186b643726a9c18511e1354636586c2975b2eb42ab8b869a930af41154d05856233f631194f2900b13a44024cef81c201d2673d3f90d113386167827499bb101c3004cd98c924852667cd911c0e060470948f19b5a05fc6d047f9830639aa3a4c915102e080c41e474590421fe410188c287a3010c13f83d110e1141e9328159029a396a0b3c1b902ce14cc2f143cf805e04c21e6c02d0871096ea31813082cf06e42f1816701c638ac70280410b920efc0a3825b00fe1b24478884f079a19fc8298fd5005e0f3c0c881cf0e8a1d2439c87170eb242c404a80930b1612d413b905d0a0e351425c8d428a0f0d141a38ccf0a0e354a667c4b91aa2141e84d83a7055a0af41368d18879f340467d8d0500d2136c1a2834719fa33d40ca82bd20150f36071808f03720efc2e48ce919ca3af426d8ccf032a06446708cd9079a0f3c044810119ba352467384b90eae1c7c3cc85030a0e009c3488fad19dd352626384ed0b3648aa667c04101c6073c3a287390e2e025425a84b919ce13b4915858b0b36401c66c4ccb8b1a352227bcd650b1a357a12dc15302cf06e40718e2b1c0a0efc2e485df0bc615e42bd884f2546333c01c825b039e1d1438b80950372177c2f1884f0072096c07183bf0b92073c3a287170126059c27b835d1c71096e0c88193199619fca7e8df482cf09dc25a80630372177c2f1884f01c601fc1df85c9039e1d143a187390f4e0ab492c867f20a6332c7ea802f0206059c136816904b638a42c5905c9c8f39342348e46999f38ac70281b90bc615e42bd92a30bbe213c66752a38372178c2a7895b122e25a282ec4ed245537e60a68df899a3417417143678af60d9a667cccf2546334292cc14d24b253f62348df29c0b06e42f18533030a0604715835d29f9380600d9504999738047028469199553f6a7e867f1bfd541e0d88176a9fb06e475e460d8c1a2722715c35d29f91d7e0f282790ebd38a671584b91c5154160188438a9fb53f407e81b9075e0f82a81c1471b09540604182af04f2403aa7ec1b929f953fe15782e6a9fb014403d848b0bc553ee3be871e932b26540e58952a9f3013409b54f781f60772a7ac4eb07ea116291cc62124721d6c3d18650a9e7446422394f1801e004c80a50cb88ca432aa77c3ef278d53b63309152a4cf1bac353504b8b7616824e9c0eb24ce01d24e7d25b139727544e789171395274633e8630939f272c92d856313a9273626c85049393017411149b78af63fa23fbc39306751fce3f993eb13a91fce189835b0fe627244e847f386b60c4c3f987f7046a0d4ca7589cf0c9219344e989b7284e412c10c9429139a237aa75c21b0bda0cd4a74c6eb0c25412e19a89cd8dd650424e4c7f30fee18fc3238643139e26dc4e9821b0cc20ce430986192692047c20e8429021a27241fe904b1399506e324941a87fb1af42d085a507fa4f1aa73c4ed0955397e4eb8e5e9ecf1b2c7b354e581f6075aa71c54f220553867c38534a9b30e5ca6c54df872e086ca6c52d786ba0e641ed4973a5ae25caa6ec2012079536e1ac8ff2a9b30d6486e54d781e6137480754b78bd252dc30154d580ba375aa69cfe90a9e4fc26dbc25904fa36daa68c6250c423cfa94fc2b1253d438687081d4a99f06940bb8023222d42260799088a0d7018c83554b5896e35d291dc4db0a8e) (q (ReplayFast.packedGroup 6 0x205c1858d3e84bf553c24f825e8f470594740425f8cd622f212ec021019e546a010c25d27d6008412e835b04be247444294df072e245431e892b02730ebc988402184ba0d6c189916904be2484010807327d6217c48e8817198e0e7c67b89090272245431e892b124a098467887a303fa08ec3da88bd1a2e21923d1c25705ae1f8c0e383c88273008412e825f077e4fac67b89091242217c1ad831322d2205c03980cb0182022c2fc821b124a095c13082d702721f8c0ed82830d16071c3d1846f1d2d33de12e89210042097c1df93eb10be0d6c1899169102e01cc67b821b124a095c13082d702721f8c14191e5012222f267bc25f123a008403989150c7a190449595471151331e12e835b0626033c06680cb0182331a665c039210e33ba663d02d06a1097e12e93eb04ba0084039892110be0d6c189823522d20954129881705ae07f477c892484bb496c12e888506ba097c1d78cf484bf008492d825f102e022c12e888512ea217c1ae8073003200ac48e8cc7060a095c11194ed124a19bc65bc5eb196d331e92d891d04be205c045825d110a25d442f892b124a330e2f58671196f098432d425f8042496c12e888506ba01cc04382f72382396c12a892b122a08d431e891c84bb496c41e80870116097412f8d1905f632dc42f425f84ba097c11a925484bf008492d881704ba1a2c045891d198617e412f892505ae32c442f826105061e8c23784811e15330e92d8019005624543a48223124a496c40b808b1962217c1308eb30c3e4ff23d1c0390caa33bc3d1871284bf10fc12ec3bf0042496c0318073019e0334060808d010e022c044892b1986205c18582df198e247449286890ce23ca47938efd1cfa376c69484e107d6098412e825f01c200e4685885f1cb20d3499c4cc7803200ac11a924b1fed330e92d892b077e331c48a863d123a08d495380cf019a032c0608ccb073e330a665d25b1a3232e442f4cc78cd2085c698928f027132e641e808701160f1481e82d703fa0a8265bd455054132d62378d6291eb0d8470743c3837e0f0a010d25b00411eee426826111e916de130884d093e211a010c0210b6e34c44928817196a32c43dd4cb5804216dc6988817124a32c442f8261196e32d411e8cca996f021c04582451a211eee42f8261087e331c48e8925019e03340458689125619c43dd8f0e8b6f331c06780cd011602242db835f1faa0c1417b8925123a217c344892b102e09843388d351e1e090c3ddc6231da116de66380210116022492d87bb124a247444281390d16198417d88171a9e184c6a686bf071a217c1308cff0b6e090c1268d128b6f021c03e808b011232e467b8cb71a56187c2708d2f0b6e119c07384b907460e848374d4f8042496c663813905f6205c48e8925011608ec1248cb904c232c442f4d4d8042496c663813905f6205c4928661123a184c35e948111f6479445e849f19fe098442f89211a9933fe046808b1a5a090c67f4d4d99620e7209cd25b123a249406780cd018200a400c80890d120c2c49584c30cd238ac68c82170c8a19c441e885f0c3222a4212842907fa1f8c09c88cd11f604ac0b28e0a9a33022c04483191f95344e76586231dfd331e9768020997334ac3118d18996b021c0458cc71a2632d413c8cb89a2709ec13e8d129a7f0b7c69f4d43848a18da69fc2611de534f635f94e89a63021c04591de9a533b543118f269a4f1e8c3ad4d2584f2360a66dcd7d0bfe3622010ccdb0041348617d82a09a2f39bc24f95491199344611f8df699b732c492d885f019e033406580c119b6247411a86370d7e344468ad02d06a53446043808b049a092c1ad82a1107a1d2481e4cdb9962245442f863d1256249466d8cf104c254fc40b4cf1922a18f44958cf1117a3406331944f0d3d33c667f954b19e133fe046808b1e12188c7674cf1896a245401680190116233421e840b1e0a188c7664cdb810e022c1228243047e0a8440b82611bed32c6045808909ed00860458089004213de1da9338804313dc010808b1a02188c30f925b122a217c320863d115224acaa389251962344466d85b71a31336e06580c1010e022c044836f04c2205c8e0866505f60a8418881fd107a076c3f18cf1065116de046808b1a5a34a469a84e1069a1bbc66d8d31021206642a5858d0b6e4a347fc4cb1811a021c045808919ee32c468182612a9a205c67f9527097622f2688c36d27f9340692d891c9997022c6934cbf8116022465f44f789ee332a67cc399224533d611a863719e71afc1a74ccb819e033406580c1046a18dc35f8cc3a05a0d5a65fc391071513de27b8ff1124a02340458d271a8632fc32b8d4c997f13dc0468d43011233ec7f886ef23ee332c47d4921811602241c9915689ef0d8427b4781901e2484130885889ef008448a89250bd213dc337867d1256192c32c892509ee1bbc8fb88fb0c36021c27083eb088e1e043c38717203232fc817849f19e616346618d21047a090468a88711a7933ce043808919ea32c411e824119e621c467c4cbf811a022c0448cf71a6216346b444f7810e022c31c823d04820a8440b84f7197e195c663ccb71a2209fc6924cbf998e34fc13f8d1689ef0234043808b197e36dc6964021aa8a496c0448d01011634ac5fc80cd018213dc6af86ef0cfa353c010892b06da1bac42f921b2262) (ReplayFast.packedGroup 6 0xf8c43d886d10ce21cc8e788408f970f8c3f747bd871647942db87d31242023404488e90f7a1f2c3f9880b0ffe238c3f447cb8f96022c04488ad108e22d40b281bf1cd11f2e043808901221eec3e58857037e05946cd47bb810e022c3dd81bf1b551f2e048808d010e127c0df8db08f7b1f443e087d50f961f748e787bc91d3021c04586652385238e0b281bf093e39b2463c26111991f4e8f28745071600a400c87d28b6f47943a2838b005200642db87d3826222ba2dbc5b70cc247941c5808d0116248426188c711d21f043e587dd0f7a098424f8e9911c61f4c0e5865d0f8a240e33792bc91c7022c04684c30f7a1f7449087c104c21984060801911c601ec3e48d2d090211ec25f48e992420e2c046808911d21fcc40587e9093e059473681bf229e1fba474c9210716023404388e9116a02444818857093e36c40df914f1081240e1c58087011205941308d9b037e453c43d48b5908e098445a48e99242022c04488cd108e059473481bf229e219a466c08d010e022c04480911b92367c24f816510ad231e490808701161f4445687ff01221eec6d581bf229e21b22dbd1e50e8a0e2c0148019026622bc49084c30b6e1f443ff87bb1c1916de1c5874523ca00640148133115e2484046808b0b6e1f043e587dd0f7a127c130835b1e0116de490838b010e022470688c10b6e231c45a88571016049c04881651af116de49085b7093e1fca457c8270f7e207c418849f118121466d38cce8e8b2334092802110a21d1400c8029064604c41c588c1253247241c5802123ca15d467b88e91206127c4574cf78a9e178a460c08d010e022470888c11cda06146d248cd804223342b187ce919b214401088cd1f0a37940fe93bd0fb12336466885091af15e42f148cd8042021c04587d5264e3e143de81fd1a411d161918cf723a6008446688d7064e0c3c97f8849065634643a24cf790a20c8c8e98661064e1acc187832b03fa1864200852919622122466c8cd0041230604680870112384470148518042230442888cd8646474c94c4851804221443278643118223348e48323005200640988cf7253204943e487dd0fb2469c1eb87cb0fa6127c7c087ce99ef1f444e7c1252531238e214916723c52336460802110a2192494c81250fa9230601088cd1181235e2b788c2919b00844288649064600a400c8131119a158c46b48cd8a9e4544446489b885e520a428c02110a2273c94c8020871735341c580211f1a238a1c5cd111a9a0e2c40d88cd0042023404386490c9e190c44d889719ee230c21184ce99ef4f0c010489b99ee226c44785ed1ebe10042178d351111206e01088350c92193c321882b1036469c416438b9a9a34444668021011a021c01480191a9e0e2c41a8827103e192432786431056206c41685ed106238ac24f87e702621efc1eb809123a636321c5c0cb01820e2c0ea4cb9804223dc32488ee90a3158c471438b9a9e21441c58019005234440988d4d0042474c1eb89cf0c9e04943e449cf824a1f7a1ebc57922a10e2e00c80291a2204c4466808d011602241ae8dff1c4a38dc4e783d307ae0e2c719836d109a211c24f8856939f021c6c2808d1c6e022c7128e2f1a6209ec40587ff093e273a428c019005234440988d4d011a021c42888b90fbe04941ae8e371b0a12e471c4851919a06e401086490faa23bc09283271ff60c3465c88509abf0d749324d4f819603040eb4d4d8196030409c81d499ff00640158cfe9a7f15e429b4139a00a1bac1ae81389a6b15bc0304d118196030468881d49a5328d436d4d17804221443248858923718fc324891a9a230e5ca6c83591a22032c01483d304764e9a688c3af07b524261cb94da919b032c06091bd03ad23062b1856f1181008606580c10042496c4848d1111f6345c0eb91c9119a15a46978d2903821f8a697d1c9005200640994d2b921247244668569019603040148019110a07740e581331a53384c09387e29a2f47242c24d138b52484a688d25b0fc6496c492925b004224240e080cb0182075c68880870116022424f88bd1a2639a468b892110be098440b839b0cd646ea68bc0290032022441e8131024a37ea689c9090382032c06081d71a22162c0678029003216340b2885f124220f409881250b8e3852688c08d010e00a400c80891cda0594708885f124204c267fc2fb044533de0468087084a133a12ec26127f901f613e827b1c35008601080cf005a01f497c845080fb097403e91e5117a24948de88fb243216a4663d09111cd32e61c88eb480fb01f43f1808b12ea217c8de921311f616a4473825f82ca3faa03ec07d073e2494442892b019a0304046808b1962217c12f8cff237a23ec66388bd11ce144c65c8cf18de216a47cc4cb98cde32e480b89149973130c65c4cc7811a021c33584d084bf46f447d8cb110be249412f888512560334060808b0112205c18582df04c233c4739407d8042097449288851256186c06780cd0182021c03e802d0116022499c885f237a1bd437988fb08a2239c2d4862f0a26331c1d183a119ee097c250881706160b7c1308ef71b823b24073870299ef221449580cd018202340458cf719ff205c18582df04c23bd267bc08d010e33c48cb8f8f119a22f421190fc998f46f447d808d0112331c12f8e8719e305943f14cc7910a24ac06680c10116))))) (q (q (q (ReplayFast.packedGroup 6 0x36048518d7e923712241af85889233119c6ca490b888e23de3118d9491e703ec8c68caf116a23a601e88e381da01d2328c651088d21fe4608d911f4e36241f38d970eca1a346c1824910fd230601080fb116a01ac26d806911c6003c00983eb1b1a23a446084ef11e6188c6bf82d301ba063c0d581a91b26361c2e58d33119923ce07d88b500d6136c22485470a8235dc6c981a70cfe40b46e68fad1af20b4c6c18d87033635fc079924691c7238c474cd970eca2332471c0fb116a136c4608447088a188c2a385411afe35dc6c982d3034e13d481648c1804203ec45a806b09b61e1c81990190f26238c4648d831182230a471d0330f2622d426d84f51b26172c46188cd9b0623261268d84918703cc34985089183172c6c981ab01ba0ab416782d31b0235fc0f58623044d22e63b28d94916b11a4232845d195e36447d38d88916709e4172489b868e361243fc61f1b12336c230917b0ca34c74328487b89da4fe2439c3431b0921b604192b290cf03cc15f8469100921462cd8fd08cef1884817875b0eea19dc32b88511b1919de33b885989be363a42bc68f0c42215c0418081001a36046bc8fcd07060b3413b827090af0ac4033901524f61c940f081eb1afa09dc6c0828f22f23f841bf935290ab092c6c248519b1e1d946c58fd110aa21446c348558346066c6c9859b1af121466c787651b160fd403886210176063c01082b1180a21446bc8199033a35dc6c98597028a006ca3b822b0eb60ff43cc84b5211121462cd8d93034235dc426c3451b0911366c7861b05622124010807305ae301439084db09be13746c58d971b2601c43148d7b02023eb46c3814d1aee06d42268fb29093000c00692008c53186c0d584f100e218bc6bf8d950562008434380dd1b1e03ec65784810f5218a46c647a9810a136439046299b2a03ec657862f1afe186c3778d870f5236246a4901d220d113622680210c52186c0388d4920461c2c03a8037028a045ca3b484789b221067d98d8c906b166c25947a9909e0fbc2768c05106a1ea49e34835a31e32bc24384508f5342ec314807107de0234213842328ee045c2cb851e8ecb187c23382b50d22136c3b284470f0e1e7433d47658d220ad430f84db0eca1ea433d47658026002434882b501e61d9417282770c3e119c387903f00ea089c6578d7f047e35f413c8fdf1b011d9630f82b50d22136c3b287a50cf51e6e6c182b501e611a44028d7f0f3608f46c2479b9b06365430f84690d22136c0798d7d007a01d445987110e261e6c3cc86531f2a1422418c4db1b1d04160828d8a905b0ed41c99354905720ac6ac84691eb920ae22e84631ad9209e2b7857516ed0c4633282fb06211fe63fc91e890433a8468381511ca1206e40d892f025224b240dc125024e2692407c80f1c9212ec6c7480f897a12dc6c6480781da42ac3ee480387ce45ea3f9c4db0b9e119428447ef8b7e437a3f3ccad1936189463447df80ae1b1c36483ef2a3d1f7625b89cc8fb333fc15445818b9216023eac7d50c42188c64e47d598d6187c63147d38ec614123e8c0572a1d1f3ea29846709022fe233cc2bb0cf11f2e4bb812912851f06288858e8f7f04640bb47bda29e04d23ddc0fd00a201ea3c0c46908ba35723a2c4731ed116de2f591d48987071c7fd43e3846a09521c5c7bd0fdd0d8e048826110ed059e35e89d0804300841c5874507c60d8c0b387c10986209c41a88311a5e190c41687bf0bda383471582610fcd130e0b3836307c600840148019098634bc3c088f70c9e190c44788f326c610a409944c386c6130c3e0836902ce0f8c1c5802112121f7432185b7043647ac375866706761b04a4087d10ffe21b445680910f751f060b387cb1242213469789090f821f3c42047cb82ce1d141c580210f96209a0b3c0290032162c0b381310fa9059e0b3836307c60e2c01080290032248442c88570c9e190c42188550436469c9b188470852127c3e081331181059e2c581670fa61f561c583e30e8a206c45747d38716059c1b4836307c6008426187dd0c8616dc3e6d1eb0dd61f2610d8da08b6f1f6448c91d9100d059e1f181670fbe059c1b18745004200a400c864f0c8616dc099478184360d8a2dbc7bf0f921f6410d818b88524d8a0b3c11f06d20d8c1f18021005200640b281310266130c3e287810c863fec0c587c50b16202c0e0816729be16da0b3c4c3100e200c3f785ed02ce4f723c0c80f0f02233445c47c58cce226a1b1c3e30042033c06680cb01821f143f989211a2e1f3465c87d30c921f7c0b287d5023e202c43f8363062608d468a480b837e061a3eac3e30f9a32e43f989211a2e00843e986490fbe05941c5835b23711f4e8f080208f9b0f8c1c5802123921f3440586490fa61f52405c7d30fbd1fce1f18745004220d4324882a8fbb1f7c3c08e0c8f9b0084464864911851f1601087c51222190c48547c5923600821f1c38b0e8a00841f187c50f971efc8e487d310411f161c583e31a5e1f143e5838b010e02240df87cd06b61fe23e6c38b1a5e1f323e9cd2f23921b4c04380890ade21448de85848f9f0e2c4908d2f2392212409381bf0f9b0d6c70747cb87c647243e680211e221f3a3e2c9090f8a3834490884111d21f2c130887a8f7b1f142dbc87b10da219c463884087c70e2c8f285b70fa61ef447489210f96) (ReplayFast.packedGroup 6 0x9d23facd7f056e3604156802f04ea0afc6cb84ef1b1a13cc6c583eb09ea364c6c782b71b020af46c380bd02060da41c18d790fea1cec819891912151de60d0819d1aee35e4089874d80220512224c19713990f9631082bf044e1d6c3ba891a851332e40a240eb85621c1c6bd80ef09e6064c033848901d6186c2299161217e0f941f68d8d1b2636248d691930eee35d46ca40eb856203bc0f182270ea640643a680eb1b2613749108085108103ae2798fb3109e11446c68d8907ca52d46ca4011851232bc008845b089203ac6c542898022363c2248d8b01b211fc23a8cda8023363c00884dd1b260a2469a8cae8513363c00884d91b1a11246c582891b2216d62448fb28513363c00884dd1b2606d46bb81ab016b053c6bd40119b1e16cc14480111af616d465787791b0e06cc05a8d7681d70364062880e816b02d46c785b30892362c0758d7f031e03140a795031b2212248cd824d1afa49ec6c147799b1e16cc14485b50ef232ba407c451003e01ea3bcc0eb1afe363c2d980b5031e0af43814731829e364205acd8f0b6611246c580eb1afe03640428081016a36346bc83f5035a06bc0d88d771b0e364c398854508a212246c845b5802235ec2da80811af206b46a645b59b1e16cc14480eb1afe063c46487208023363c2d9828901d635fc0c78011034a06a46578d791b0e020415e87208b6703b40788d208513186c2248d8b1b1e16cc65787071af61de424384891b2a36246c885cf0b6a11246c594f51b1e03ac6bf8067031e035c6c6880f07d2140c3c9878f0ef61e9ca5a82b7056235f46c08d8303de0a2413747798892362c06c84568b67186c2248d8b031e0364683877908a645841f68d8d1b1202142d94d0781d635fc464c2bd1a62361a3bcc61b1a0e11246c5818f090a362401f906b0b6b021469645b3807e41aa224cd8f089235dc0d38d7b01e2136c0d68d790102063c0758d7f00ce06cc6c382bd0f4e1e3c0da8d930b9a16d465784690a0612d405f877901b216cc2c5858d1b1a41ac915803f1b1116d60758d7f00ce363c2248d77034e35ec07884db035a35e4040818f0366361c15e9035207e16d446447b388ba43222dacd8f09b611246bb81ad1af202040c780eb1afe019c0d38d7b01e206cc6c382bd017e1de481a9033036a364c6a78d910a8216d2224cd8f09b603ac6bf8067031e358c6c887b31af603c4224854b1b2606dc0d88d871af20af40409035206640fc0a68caf1192353e22d848b1b2a42846c448c981d635fc062919b1a9d11266c787b31af603c426d80eb1afe019c0c78d691b0e06bc6bc80811b36232481a903312321122464c0eb1afe0ac46c187b31af605344644d9b81d623dc6bf4d699b1e1ecc6bd84db01e203ac6bf82bd11ee1cc23d9cd8f09b603ac6bf8011034a06ac0d48caf1af2364c6c380ed0a961eca6b1cd8f09b603ac6bf8547029e35ec00881a5035232bc6bc8d8701da1eca464c8c9195d353e9398d7c9a6306a40d98d309a9b05346bb4d49a35e09d269ac1b5035634c66bb8d2f829a35ea696d4f51b1903ae0c78d2d1af61c1c0d281ab035232bc6bc8d931b0e02046c28241047a36546c18d7d01d60acc01e8d8f1a2312046884d2d99fe05344904d2581de03ac690cd7b0e0e32ba173c2b505cd34668898d8a9a2f21cc6c34d15890203b4688c4dd20d5341e6c8918f02b2069c6bd4cff888e32ba67bc2411b090b9e34782e699b736448898d888cef01c401080dd23060b441638d811afe360c04181eb19ee03ac92386770902363a48dc2bf09ae19ea460c0ed20d518be317887f89e611623c2c46f0c4644323b3c0ff21251cce12188b91b051c1e0088447848a3612008cd9501f635fc43f87671b223e9c0088d8b09121ccc7de919b1b02007c01b8d7d19b607ac38340118ece364448d8d931f4e362443f8d7f1b2a008407d862308c20f9c27384470f0e40cc80c8793205e360416780111aee424c2778d8f1b1a23246c180f304531a4c3ee40119afe365431187671b223e9c6c4846107ce246c6c984e7088e1e1c80c87851f7208a40088ff88ecf363c67f887f1afe365401080fb00d623046c584f30e6636043b380dd035206946c387551af11d9e43f8d7f1b2a0b246c180f30d2621540f582b71b1235f466d804904f222cc3b382068e0f48bc30d902f0ea61c1c6c28207049a349243fc87f19ff3e9c6c880511b2a03ec03d84871b1e23046c5487f9b2a35fc6cb8d891a0e21fc6c8847710aa33fa43fcd971a0e36246ca8d7f10fe33fc2398d8e90ff365407d919b0912363c43f8d8a9a0f365434788cc99ff35f466d9238934b4c7432947ed88b611ec22983ed1b111cce27980fb00d6022c90582cf1b0e037484982bd035606946bb8d9323021fb43999019254a26923f6c7ed1b2212247de801f26e933de01086230c42362c84e8d968e63067c0328731206a1cbc81f8011044d1cc6005800d0e61333e3488fc098c7318c6bb4cb9822a51ba631c34d1b0d2dde80e807493a311bc6ca49cd89ba41a24d2c8551af925de03580fd01b918a604182b9206902c605880bb09b6136426e84df1b1636346c98d97011a53d46e686291b0524be80e822a925b0fc48bf49219b0a0d1c6bb491b80d603ec7d381ab0bb23624a7b891b1b16363c1f384db08ba3654010887f09ea037415682cf05a6)) (q (ReplayFast.packedGroup 6 0x362c0828d77015e151c6c8813f0e66365c33d8caf029a35ec2ec862b1b1a02143c14733820a35dc09f800f1b2623240898d790232046c6c58065015e008c0148011088e13d43d380dd0e161bbc82183511afa090412288f3020119ee08d87331b1518ae276952e801f18ac6bf800f020a35dc0d0811b1b16152c0898d79015e040c464872f010636041c18dc2801f003c08281131af204641a8400f8236362c08181051aee3fe439a87890c5635fc0d0854b015e090433d8d83088a3494007872e8cf709146ca846f195d18ae464862a888f044c6bc8031005e020c0428d81088e3632315c1051aee068408d8d8b0a9602bc225c8f70749111e277827502ea12ca1d2d11929e2112a089c1130ea6365c0828d77004600a400882c911921cec3a98d97020a35dc0cc80810236362c03280af09ae13bc27a872b1b1a364c6c7878907d6152c48c84448227046c6c588311b06044c6c38d250ea6365c0828d770332020408d8d8b015e040c397854b0dde364a089c1131a4a00bc223867b074a18ac6c041139a4a1d4c6cb873f1afe04146bb81990236362c05781030062036c16a82cf1b0e36041b68113139a19ea3a9c11b1b1613a439f8d7f0c4a04146bb8199010202bc46487028e7f232422381051aee0664040811b1b1602bc39f8d971b0a09146ca8caf0c3e419239fc081020a35dc0cc80af00ca057c22380bf1f721ca43ac811b1b16040c008831d0e5e3fe408e85471b2614746c884f50b8e1bbc2ec8d8706a235ec1d382410782360a223c11b11350e9608d8d8b020a35dc0408199020602bc39785471b22152c6c980650e521d648828447074919ee08d8d8b020a35dc0408199020602bc39785471b22152c6c980650e521d641b6909b220a111e1df876f1af50b0e2238d7e823704146bb8065015e040c018811b09ae13c427584f31b2636346c78d97034202142d9872b0e5e1e642a28d910586115422d84851b12365434687dc8587046c2788d93020a35dc26b81a11b1e16cc05784eb1b1a021403287290f3a13cc6cb861b1b2a1a3433d411b8062046c22840b58e0e02d2133c85b02db001c112411b820a35dc0188011180a1cfc6c382c30176064c0cc8d7b1af21c1c08c811b195e099c6bf845902da43b48c686778cee365a0b6c16d1b0602bc0188c0508b2186c876822b1b2e1d6c34887750cf50b0e39f8d8708b604146bb80af0062008c1618459195e186c0a68d7b1b0a363c2d980b10e620d0c6bf473f88b604146bb80af0062008c0cf84590c360b0c657814d1af6363c05885b30e6208d46bf473190921c0a161c70709121cc46bd416d820a35dc03280af00621cfc16282c7058635fc6c38d81033e020c0b688c920691cfe0828d77004600a4008873b81ba25dc07f8d2f195d1c862408d9484cf04146bb8031180a06840c981991b2635ec6bc91090232099a316ccf71afd0b9e07f8d2e84cf18b422c416da07e40a481741138e7640fc0f58224820b00c40828d9702da246c3fa81051b2e0b4c6bf82cf1b0207ac057811311ee089a089c7f5020a365c1698d7f00ce044c6bc82d51b0e0b3c6c0836d0592360c692880501b60204057810300621d4c81f8739139a40d20b6c7f5020a365c1698d7f059e36040f582c91b06349416a8d8701b6044c6bc8117022a02bc602861b21da362c66d873f044d04163fa82e71b060b0c1628d811afe05b43a981050c3640ba082c16d0ea61fd41738d83058a35fc1618d8103d604143fa80db006211620b6c1131af21fd41738d83058e361c1618d8106da0b146bf81eb100a036c0578103006240ec39c826702da195c40742e785ce362c3908d7f0fea036c018823308b10b9e3908d7f13a232bc03181131af21fd41688d871a4a20140638081015e004427487290ed60b9c1df83c103aa35ea173cd2505ce36524e8c1131af21fd43908d7f05a2361c1658d8106da361c3838d7b078234943af823f1af91c8642c80671a4a20140898d79010202bc394876b13a2361c3908caf0e0e35ec3d8868f1b291c8640281131af2020405787f501b600c43908d8b0c4a1c0a390c45908a2186c22d872093a3349442b8d94900b1fd406d80c7022635e40578023005202b405d819d0322066c6c98d7b1b0e3eb438382d11b2e32bc6bf8d211b1627444024d21802219de33b8d949a2f363430d94f49a0f22d44028cae909b42146c047f58fea21346c34cdb833602bc081803106da21b44e6c16d09c2203e2c584b31b191fd60898d79022a203c82b839f005e1fd44588d80923721fc6c5489b9062362a407c80f1192044c6bc819b113635fc0338081022e04540578c05017e363c26d84d91b16363487694f4921713746c7480f901e23262d98d8e901f365c44d8d7f101e21063108d94901f044c6bc819b073e226c6bf8115015e00bc3fa8d8110b221b23fac275247e09ba3c1c4e90e6632bc23487830c3e3652316c62d0d8518ae1b48274815f02bc67b8d830566345a0a0c1411f7649ba1bcc62b0d850c7e91f8fdf071d02be15680310036008c014802f002235fc15f82bd05620adc6cb8d871b0636046c787f50f6e25dc6bd8caf101e0c7c1c1837904de3f5c1778d7d0dde1a2401e8d930b9a02bc08b8d4c815f186c05e80af180a1b0c8768d8b1b2a11a488788fd1b1a12d45d7480f9afe0ab415b8d81005e) (ReplayFast.packedGroup 6 0x44c6574037820a35dc0cf800501be019c65780630f4e1c2c6c780370226362201bc1051aee067c0338caf000a037c06180c1001e30146c28341006e35f401e872120d500de0f6892c802304146bb8d87033e001406f80c900ce32bc8c7814d1af6463407f8d83002236248898d8b08d200dc001800d214e216a008c03f022611d4835870b001a4292002c0af1b16001400884f10ef2364a008c0af1b16019c6578005020a35dc0cf8d87017600440cc8d79011201c40d08d931f5a19da002cd8f017602bc6c580eb000a35fc1588067195e349406d8d89007e11d48358849010a345a06dc13f1b02022c05d80af1b1601c407580051afe0ac40338caf1a4a018c00883ed01b640d40428d8d09d603741678d970236186c424845b1f65046e0028d7f10821f5a06dc0af1b16046c228811b015e362c2758d8d010a115430d80da827f02ec07580051afe349480d411b80ce32bc07580051afe116c1334113807e11d447140db817603ac0028d7f0562349438140bb80ce32bc082918f0176242c6c940bb815e362c4278d891b1e019c65780bb015e362c07580051afe136423a8d8d023653d205bc00f002204fc08940af9b1e03ac0028d7f0562019c6578d2508d2136c47b86fc806f018c81a906b207e05b2002c0eb05ae019c657800505a6365c6c780370f36362a01bc037000a0b4c6cb80eb1b1e0b446c382cb1b020ab46928067195e365424080db046635f48b080ae806f00141698d9701d6363c34884df0596360404182d11b0e0ab4066806f1a4a019c657845b01b635f40f688b91b16365401b8d9304720b1201bc067195e018c00781a31a221e9c01b878f016d036e0418063007a09e40f280750e161c443ae876b04ca28e415f82e3074619cc3d340af83da03ac0338caf000a0b2c6c082d31b2e036c066806f001e363432b80af220e362402e803507da362c237861f04662ce2002cd8f00de03ac16b8067195e00446ca8021090203740fa8d8b0eca365c27a84ef1b2636341d389210a96050493780050f121c4c11342bf855e22ca152c03f08ea201a075c0eb1b05089e23488e281d7365431680eb0042004431086231b2e362c16482a481d703ac0338caf00e2362c237806f1afe23240f58d7d048e36120f5d52d007a2dda075c0eb1b2e00840338caf0022089c1618d7f0c720afc0f5908101ba360446482c7010640bc6c3903f076204146bb819f10b21cc21d8c067195e11ec2418d891b22213c42c88b71b250b0e11a82278c5a03ac6cb8067195e004415f81eb21023604464902f20461c2c1618d8b09d2089a161c067195e1fb40338caf00ea00fc0828d89231e0fb4242845283d70afc0338caf09ae23241138d8b09e213ac6c78d931b1a1a3424087a907ca06740d181eb1af2361c6c083831e3e078c6be422788de1bf2075c02100ce32bc00882c91b1e03742d984d709e613bc6c58d8d20e21e1c80c910f007a35f411d8d7f00ce1e1465740b7806a0fb41fa8d891b1a11cc3ee4067919a363c161800f0022019c08940b58562136c233862311861e4c819903f2189019e1588d251b2a1c1c6bd819300ce362c26d846719f9019e1d887071af6064c15880671b2a1a4c69280b7016a364424488470e521dac3d88d871b0a215c1258d9701d635f205bc2b11b2a021405b800d1b1a0fd427584471b2211f44618793207e40a41134447810a16d46c643b18e0e35ec00885c90b9a364c1d88085010236346bc84ed0b36171a1d8c7071af6064c42a87071af6173c6c885cd1b2617246928d951afa078c1d88d8b109e13c424484510b060fde1fb853a8763136c3119246874b136c22e909e83eb360c3498d2509e613ac6cb8d8d074a07b40fa8d7d201a36021d2c4eb1b1a13c46c984f31b2e349400783a719fe12041d243a78342068c63143a580c6021415a84d7199e41ac8c9803707da3ed2162ccf709e2360c22c83ed1b1200fc1fa8d8d058a364423f88070d263652162c84f0e423624a7a803f1b1a365467b8d830d26201a133c2b10e1e40fc133411b8562349430d87a91b1a11346ca4113828a35da082c00f0e9902be008806f26a2360438587a50042037483d82d31b06365c34784e50cf1003e08d8d8b1062363c4648113058a35fc08d8d8b020a35dc057800f1af6064c225400f8236362c1628d7f116a00a401183a51b2e003c6c98dcd1b061c1c65788f7253d0e966c7811b1b160b146bf86251192044c0828d77015e0e940c98d7b0e0e341a089c8c90236362c0828d770a8e36441628d7f001e364c0898d79004600a41d38193033e35ec6c387070bb21bbc6578d970762363c4338d8323460f4c91643b18bb2031c1d88d9c874f046c6c582c51afe0e9c33d8d97088e23dc05782c50e0635fa33dc2c51afe046c6c580af0c4a1c0c0078d93022635e401880851b1a13b441a43a7801e364c0898d790062036c1d38085106a36321d3c2c51afe04146bb8065015e40d481f83a71b2e0b3c42643a78236362c057862504550b1633d82cb1b02020c05782c51b0634940828d7700ca0b446c3819f0e521d643978d7b0782067c1d3472f8e0e32bc33d8105018e003c6c98773231d19ee0078d93020a35dc057810311921ccc33d8d97088e1cbc0cf86ef1b0d19ee6c7867b195e046c6c58cf70f351cce6c7800f1b2623240898d790236))) (q (q (ReplayFast.packedGroup 6 0x238e4a781cb12bd237e5d7859e91a3085c9dd48cf82be4522466c6bb0d823522464d2cf133122e635f863306921bca3f9c0f10fe51e062338780895312a4a9e48b789be4222270c4e124ed22d624088e8916719ac87147b389b61eca15fc5c9057d183633580ba83e707cc306489b970a54320d6c03919dd05f60d6817c90e73f64a3243b7876e525a436c4df282d219e0328d0a90b3006c46f475f8ebe398242bc3911fcd21562e293188137026c78343f787da0fda426cfb309a1212602c8fee908f04c409a805b22c52106167912890071184401482b908220ac236846508be355a420d29d108211e42388d6090833d5423f8d54906b199c21284cc906315d47fe48218c7e2ce240ec6b306e5203e9f1858e8ab7156c40e480786ba1d32402c67d25791fde2e190de8feb072ca6947ed880212523f2c495215e124a3d8c7b125f91f7611882350d111f5e9b68319076a45ca3e5c1650b211ec67c68a468f5317b48a547a5846a4b223cec66b22611e6e36392688f13143ca4547878c82179c66e4785824e3efa3c1c09d09491de6093921c85eb17042df82f50dde44bc0e983e08eeb19a41cc82f725b11dbe09581868ecb0244143475f8aee158c2b78afc8ebb334c353475b86b604d2194c30f06511d667488e57029a346a3a9c3af06811d361ee86f48e7f0eb41ee910a8e7719bc34891ff0df11cd626d85048e67496c4f34731808a1044a7d80948e5f54ac30144eb80d213aa396d40f1612101c5a44729856e17dc7f2801d02611c8607f90e08e3716fc34286f08e23109470243dd87ba0f6c6e686f285cf13b41734709a1ca1142383c01d005e04ca381c0c721a51bf60178033275e44ec21d467b8662461a33cc7cb024e049451b4677a3a21b6a31dc36d0ebd138e271918883b7030406581da8c5b0d948b4462b821a05e22dac10d034a05e22d9c0f700a6028a2c1d0e508a9001e00392870b0619343238bd48b074a1c5ee85f9250e511a275c80309d21c22272c04501c6060438d816888a706dc801444da2661852225c51728f91076a4e93492266107498544478cca0bfa19dc6150c321afc375833a85a30afc3678b8c858706fc1e342bf8d9e0b0c15f8a3f0d5a1bcc1da83a713be2a1c1cf91b117250afe16186cf0d9a2e449be8b8f046a1bcc37885c111a2233c2df83bb01ba0b445868079260e0afc3249007241e277c0fe83e585f20942168c64d05a10ec630986eb21b90b8e7998f0306da3a12165c37906a50b0e36782c3059619f415f82e317190e9e1cd82131b410d8e33582a105560e548eb84d086830e5c18994d906b241141ed42e787de12ca171c66f0d0e1a1416882e30d9e2c3417386ef228e1b72173c6f50b821b742a786cf119e2e4c35485e3222e2d944bf83410dd60d8c5a682e722ea2a1a1b1d00108464fe426742e78d9e1aa41b1869513be19a432c82e7171d0d063678b93241212945c78b4d0d2a405c173c4b719b10b8e36788cf11a22b1c1d792130b8203741ae81d3240a0f82168c5770db90b2e36786cd17210b0e36786cd05860afc33e8b9085871b3c3668b91171a0b0c162c5c1077a1bd2161c64f0c92008436782c30dde2e3c58686c70bda4e3411a86c306ae045c0a242c3a1d2484c5c98a87171e2c34563897f234e23c45a6836313bd0afe51a8bb6856f00c400f8130855b0ab40938129128d0ab64bd812514750a3e1478971024a28c2147c127025224fa132c9fd13e213fc4ea416d998a05b42b794f2846715bc5bc4225811a13b48d04011802237646dd82791ba107d64d0812514c9078637583da82db33145cf8cc50ad22dc20a0c1a529c904fea42813f1be2055c66f413f82a2052c666411b80fe0abc13d8724820b0adc43640eb8a0e208206dc12b0a5502ee365949a816f108c29e40b18aaa4b7a057c1bf05be3a7474f86571d25020e26e81a30f4d019e16a91a4806f013486d401180223bec13e8ebe802309fc13d8eb8801f03c486c400d8cd61352003d1990fca49d45a140058a96392a001c1051aee019c6578d2f000a03fc6c180030566361c15888731afd000e0828d77000a019c65782e70006363c00280c300ce02c40804003800e35fc439800280170c543fb4007800e35f40f190a7000e35f40338caf007a04146bb80050192463c0a68d7b231a044c1138d191b11001e0828d77000a030c0338caf001e05346bd918d00161c2c0898d89000e1d6c81f90190f12003404180851b0254746c6400d80ce32bc00281051aee05346bd918d022636248c780df00c640d491080b71b26213c6c584692166089a003c005020a35dc0338caf029a35ec8c6800b0e16044c6c4805d044a019c65781131b12001406180c1001e07840038035044e0fb46c5400b8006019c65781051aee001406f8063180a408c00587a7033208948428d7903c236048bc828f05261bb2005c00d0449000e0828d771b0e00140338caf002235fc01b80af1b1202ec0428d8d000a02046bc800b000604146bb80c900ce32bc67b8101231e036c385872d2226362c7fc8d930bb218aa06dc067195e001406f872100e902be0828d77000a019c65780af05ce360a057c037010a36340418d81020a35dc0028067195e02bc05dd18d1a5d02be00280df00ce32bc23a80af0e221c4c3b587991b2a1a4c28282e5096a09dc31d40af80ce) (ReplayFast.packedGroup 6 0x440c470406da972008e41f802700e201ac011924d00da124c450888b1a32224a036c0711fd2009c0358506804701b40138022907f01b4013807100d6495c2498898904b245c46c402380462262036c06d0f8f0d8400b406d80da01ac03880270a0f124c452413fa4b64aea036c0230d9a009c7c5888a804701c40358492802f3fc4038806d00d6008c00b924f0a0e148409b813f1d7a49842ec87c7107223940948df11c6a152c71e47c780da01ac00b80230a4204dc09f854f264a2092283c5070f8e3e3445f47c78a0e493c3e387c300da01ac09f811f107e20967c68824907f01bc0118327061a3c8a283d24f0f8e3fc446585070f8715e40684507818601bc036806b0a0e1f0a3e3c0c30f8e06fc037806d0f87214c1aa40d38afe0342061c7c310fa218443a886901a6030c037806b107e09540fe830b042e18d4437486190d201c4037806d254e0d4a3e1d4bd10c21f0c43a883f00de01c4434806b04aa0bec24781f30c6d20fe43494cc8fd7199405d47c3a98621a4037806b107e18fc129825510de07f416b82fb0fd62184038806b1cf21f0c431483f90d220fc038806f1a411f0e14380910f8520fe037806b10d2095417d87eb0cde494441f8cb710f121a66c68d9110fa495c43a854f10d621a43688d9311a6291c36b88809b2717241ad80d090d3364443e886124ae21d443488d31b2615f444080d10c7e21bc33084291f3521a66c8887d24ae21d4435854f10c201c40358a47091e220431f886910dd364e4308d930b921b4c2c24d9190c236446c9c88106ca4be40684d919a9a21d46c88f6b10d53646038806f0c92492c4374869880210a47ed8868948f2184035857f148d363e1c990d09b1b01ac523473f87220eb49ca873e8f031e046b892891ed9359e16688cc8f034a143c08d66978f2f1c1308a969b171a343498f2e9b132a8c3258a7e97b32f645ed92cb17c5361e0448dee9b0b378c0c28ea29b070fb424380c908a11d1623087449b033d8c7b7845d1eed35fe25e804508ba0f9c1d295230825021603f80851b490e1e1ca838691631b6c355859120420b423b1c4d90972140c3b180968edb15e429e47399f0e14ea0cdc40b098905ae0cd88b106da1db439c816a9afb1b0c28dc51d0a3600d26bdcf4f0d223c621fdc3fb1ecd35e626f86910a1135de07f83d3061535a62f181ab0bb5185e8c3917d0c2d358e37583b526d250543794d6184d2353e67386f29a9b1b34a5d4b7b96f62f4c5d98551171534d65c580db14c934c655a8967038e2cb2697d049140d34b60599013069d08a6079847304511fee04382a10ff520a604588289a4b02048394381835e0e043df4d238c7e4852690cf5329a23b9268cc5632205333e26f8cce80fb01f40014d179ef21a3c7954d1193f227f431e89f49a171bcc6e686f49a0f4e4c2ae8b2e87bb1384841926e86b3484c1d7835907b933fe35384d101f2242a5d7d393163215cc5cf45998b3248dc29b4b938d7e18ca485c4d11a46133229fc53f12fa262c1cd8833129114fe29f9543134114fe5d7853f073625241ca894d061e242c4b48579255a14f2485cb9313362ebc485896d080e192c27e8f6097272ebc5c94cfd819203640ea4cf78b761bd266ec15f0b4a49742768808975f267c1ca8cdd0062145c1f79507175d33764cf8cdd175f2644485896d175e127c4c5851319e31964677c66f19e1337666e852d121614fc2dd86f10b3e337e27784ac99bb242c29f839b072a25344a48cdd257214da66ec99f12da143428a945f13212ebe2f485eb133623c44ce490b8dd62cec5d7899b13420e6c4a48395129a0c3c4c5890b133a1b4466dc63d22da49b4662c40126e5242e662890a99a70eeca514cc5975e334c4cd490b8a7e1c6c5d7899b07361ba4375890b0c02100426a84cd013e331428a85170965331638d853b02620434a31904b244d242e5d7899b0a7e0e6c375864b12d215e421184d5121614d2602c5190261242e29e851912152ebe2178b938dd6374a2a1ce290d7a452a29fc53f0a8622cc2a188f1133a14fc4cb898b12d22ebc4c885130b562e4a2a1c53f0a86549c4d04543933614fc60289970736262c2a18949198a14044b4842326e5150e4c5839912aa0e544a6899707362524669853f180a0c3c37586b5133e318c3379017092e336c2eb85430ba9336e28084cd084625a2631c8530de514fe6028997073625241ca894d061e262c4b68c631336550c4d084ff2816175429f85430d6a334e2f4899e998b175c29f85d498c725b46028997073625241ca894d061e262c478899d0da2318c4d08e2b0bca1afc35a851313220ff40af90ff236e0e7c8fc8357195f090421f4c6389fe175c2ea854f0ab216ac4b494b1132130161cc897b92f625525d7c42f2a812e4e2ac8ff497230e7c37144c3824a130a5c2c56929192de6375922296ef21c4815902696cb504450e43cd80320f325a6c125129d1d2e0e593f0840f1bec3a5820696930bec21f4a87a2020a82523c0710926218251dc0071e9928e61058215006928de2888e7a93a3542c0938125147927361cf835092f7072c4cb4971a5a2512a487c125121e522a4a3c30f279124fe70b8d0f1ca924863df830902ed246e35f831d27a9246620480da9217027c09848f784ea0a8215ec2bd05723b2a479cdbf054123a65e98da91341)) (q (ReplayFast.packedGroup 6 0x357c1b848a19a261f2a425c8c5160920760b29219200616a41cf881d0b210dc61b1837114de2a9c4ac875f15fe059442548758ba616a490b92191609212e5858de511624ecc582472fa4321bc44e08b390cde09721fdcdcb164d0dc643a83fb06c60dc41b242cd84ea338416686f286e31cbc1b88b2515562c6c4ae8567038e174c2d4921724322c7a1b8c5530a22212c55b8969165e059403084010b2a0dc488f484b9096253c0b29197110316a490c92171561212e28880610802485c331884b02ca1f2c2ca85a9092e486426792d51651212e4b1867d1096400a397cb1d164e25840b2872f232d21d61fd836306ca21d433188a1114a153c4408b25057e4d5ca088b1e914b198c2ed85e3094a03dc957890b003e3ec2440c8a502ca2202452c51112d214942009217284a258c24b92190b52163a450cb1d166e25840b2856f1103144429284010b2a125ca12487586c60fec3f588750ebe22045928899857e1b6a449c7b112ca4b845a048818a22220451b89691f0a1b742ff85249103144451089390f9616a490b9219143921d61b187eb166e4f0c50d43fb94fe29dc1b28363110226b443a932713fe29cc28886630a4a485c2008a79099a48641fd8fb0911715bca4544939296071c2e985a9242e124a440c7eb278627fa397c5ab16210d8e92d83628abf080c397436386c6157c5848b031616220450986491abe401c4dc4881911218722afc36306ca157c0108007075e484c1ae880719ea3f4485d9114900f005c1d7880690d729dc3248a7c8abf0d8c435855f10fa28846af89c726422d0243ec8a90c391b56a5f8b188abf0d8c4358753097e2c8c91e8a1e8aab155458b44bf8ebe440a1b1c36316122c0c1bacb0b0c921b643678afc86c70d941318363163a2c8c5928aab1642192443e9215142e100430689bd05be0984141911d06e3023ca00436384c6144441f836317b2001c43285e906e22d0c11a8375138e0b7c1308ef90cb607f42ff82030cde14a45108b93023e0d6c19c43758a220e9c4b8903d0bfe04a42944371800e17a4324823506e225c4189835b074e0d3c4e2839f04c20dd40b288c886e31444187941f0d6a28d4596436386ca098c41f837116862d048ed81fd156e0d8c36a4371907e0dc455a856b22050dc61b886d90dba28d48d5437184c60d9441f851110fa12fc375866b110219bc37986f1073e16a42c791030abe195c1b886ad0db122069e589a31386476c0fe8da0897f220428891030aaa12fa440c87d0cde4f2c34b82d711021ec44d19215202e52dc2008497222921f643e952891031b2c18993f51102485420091150dd922061d389c290fb43bc2919102907f2cdc41f8879922e2c42435cb37107e1b72131c26314ed219655a8649156d21862a991028dab144437885a90f9625a21b1c66f27961a5c4e382d706c625a404783a702ca44b451044bf8de216a43e5895a86df163c2d486f084c729f453f826322050d9692d836506de12fc575461d872e0d6225fcaef0a2229b425f92190b521f2c4ab44bf90c22bea1b7c36f163a21f457f436f897e0d94432836f160e2c2c24f85e90cbe09844dc88c50cca5044582436f86de48642d4851108163e645a0855f00c10dbe288886b0daa2d0459e85e9093e197c80b8f8f06de187435a48218cde405a36ac6d5104121ae20593e524da2ce2434c49f202d219625f836516062cdc2888b33093e3e3c7cc85a924322cc436685eb20c6219241fc56f166d12fe53b8a7f14e629bc205826300c10d9641f84bf15de2bac2888fe91fe2153c1b291cb142112fe41f84bf10d22bfca1b8fe91fe2153c1b2852b0252285a434c4bf107e21a4435888090d312fc41f8b0715ee21a225fc4bf11162c0a25fca7b14ee29bc5398a7d093e102c25f93e4907f21e457d8af915d62bcc324883f0d9e2bb21acc01706b121e643c8aff160e2c0c440c49f202e19bc37885a91efe2bf243cc881111621e45918b3f16861b562f4849f0a22102c29292151f1e447436a906290f32204445840b10f22c9466c8b2090f32204445840b10f22f6424f84bf897e405a43cc40b242a21e45a044bf8d1a12fa445cb33163a14447c7816512c1220653d8a7714fa29fc32493e490fb2c940588b0c90f348348f848758aaa29c2437c2030c0520fe41f86d690d7102c434d31700c1218e1878f7490c32bcc57a86cd26ae20fe2aa8aec9073102c83b4825961650f459b481386420c5409847c78b76176a3e1d51516151ef62dd86f08e3b005ca22457f9a0e2eba283c6eb0f79124e90c8a7884c729c42aa8a6e84271bd4378839f0cde0dc4358865a827f16ec55640d38b6604c409a8111200103461c1817a80e3010c13e81e501261c74131402388c63baa00bc0232492005a037c563139d01b61f3841080d70f9c81840278cc643c2011c35d002d002e109800a802f009c00b806b0046153c4124027804601b400bc0270046005c03880170f8e01bc465812906b620e2037c0270046005c03788cb00464bcc47240c3824e44e2038c35b0f85009e03580271132008c92d8027114a01b62a78de480d701b4035813e80df0d94069406b802e01c4068836501a2234c037806d018601ac0e583cb05ae495c1288213102501c603680230a9e15fc2bc88e51196143ca5e88cb239620e2036c06d0046495c92688d50a9e) (q (ReplayFast.packedGroup 6 0x184198820b0bb21c0c7d0852f06921bd40d481d501f60f8a1a4c5d90dea0184198854f041606e41cf83488a5f0184364866d0dda0d6c1ce4349800e085449c8ab723662ac2198c57b03b1082e10581d8859703b4887420b8bb21bd403087030bb20cc436481a904161bc40ea852f0b664d8406480ff1a921a241508fd305950cc60ec85d90dea01841a4852f0b66047c38181b90a9e1b241cf81a903aa03fc19f86c30bca352415081fd06622a0c43583c71a5d0d260ec85d90dea082e0ec81a903aa03fc07d80c1154e018412b82550692082a553c33f06860184105825087bb16341ee4aa5855e3b2a541c60314f71b7459b4a798b56175253ac5ab23e529be5108563142929b633f9344948f158c5764a39965a3e5458b44398872288251bc253143a093a3ddc2530f76093a50ec0fd00f521ae4358a7e94271b7453f4a118dba2882225c6bd08952566127897704a510e610189c6842b1b745a1420b8d92082c10a801707e210e249cc6dd2926271a058cb371f1a2c42030c0610162232e1d68cbf0722201a444c3031271212e0e985e287f71704179817906424e1a1bac9692206259a058c3fb0a9e3fa40588aa716060dd40308b0b10962c044628b0520060e7c371895890972c2c444884b2432170446549ff8ba64f6437143fba4b60fea39cc0f9014d0fee030837501622c0c585921728262c12058c0b127ae0fea186c15f061a417a00bc0170e7120a600b88289387005c6c349c1802e35f228dc0170a351cfe00b873e9093005c42449bd802e342a4dcc0171471246e00b891a85eb005c17a474d802e1d323aec0170eb926b600b908a889b005c2264225802e089237ec0170df9268e00b915a925b005c4964965802e5352033c01700cd255e00b94769297005c8994939802e4232490c01729c10bb600b82ec921f005c89748e5802e373220ec0170839235600b8dd69197005c9844893802e51aa445c017285121d600b91a2907f005c8c147b7802e1eda177c01705dd1f0e00b91168ad7005c7d640dd802e037201ac0170069144600b8f8687f702c41fd85111632235458745118aa6245c5978a210f8645ba1fdc3fb06ea18b403043fb87f602c42a9837500c215ac2888b188ad7143c96e851115f50fee24980b1a4b60dd403083fb155e2adc4a780b10c5a281c2b590e90b7628dc555462d8d96363a294d09116491446788921728262c4a1fdc3fb0a2225a4510875f121d14469e189390f0a28521fdc37500c20e4c36590d1107e0fec4128969024e06fc29481870a1a14440af904b16490fee2b786770db6102c355888b12ad0dd61fd8b0916062a9c030837512b22c243168a1312b204940df82c3064e061c1cf830d02be399491f89b88c5b2c2418a81bf1cca18b44dc4861824a43ba407c51328710fee92d83fa8f0716ec874472f8cfe0d422fdd2930bbd12fe0e3940a87f7018441f83fb0bf62c6425f8b168bf717ec7888833144117ee365879d1e222d0c55b8969138e06fc73243fb907e0fec58c8b1715da19249f28b1487f720fc3af850f25ba245c57d4365835e05dc28e892084c716ec825945d0b45018692d806104c61e0c465426380c20d941fd86630e5e453c3c18263107e17ec4b49203144117ee2a99217101e17eca088b128bf71b3c7ed88750bf643aa397c06106ca0fec3c182630cc6154c41f872f16322d0428785250a4e1004a8b87c3099a1bb451084970736447413089c68e5f198c4309217101e485c39785a92822174c4b181c71561218633182770c1a224c2f48861242e21d446ac95b1e2a285243ac50f0d9e1ad41878b6487f70d9403083fb160621d446588d38b76484a43acb0b154e25644698b01038e154c43a48d38b76486458288d5242d232e5808b0b1f2a2bf2458c879166d02c60588aa487f7234c1fd85531162149435586db11950fee59b83fb10f1234e3c18060816302c455448b1904a102c5788f9515d921864698b0f12be04ac3704365a4b60d922aad0f30b450d96131806106ca21842aa8b0b1162484c2dd85531632143c2938b4111ca271c130890327f92396a8b88d98cd63f0a458c8b10aa62362470d4070df1236658c8b0b0a1e522c4b448b18b762adc37a839f2526521a2aac8b10aaa1b3c58b455591622c242aa91e7165915562aa8d2891a726fc3068a18916322c42a988d291630184458836491ab153c3e348d3a2060d92464c497202d21861b2806110c22c2458586491192154c36e48c9961222c4585486186ca23244308b430e5a46ac33b486190c2232e57d8b2f281a2c62464c36511922be45a180b1162d232603083651162018457d87c70a9e4b7c58c48b1a9c61f1a249cb27166e0dc67ca8b1086cb20fc5814263a4b629bc53b806114fe098c1b2878314ea0ebc8018a790c7e1b34875436594fe299c1b88a6d06ca29d4541849286cb005c3fb86630b760d943de85df0dea100434183bd222e13523c1c5bb1ce90dc6537840b0fee0d9453a83710c7e29e433e823529550dc6205913521d50d962dd921914f2348c53d4061a4b601821b1c01723ca198c2e082ef0d461e0c897406186ca0d8c1b888b100c229bc58189b90cc6453c8f68a1280c31d7c1b8836300c22c745929217100a2c7a030c36506c601841b8480fa8222ca2030c5110cc601842008d13101d22fe4028b289163) (ReplayFast.packedGroup 6 0xeb41c8921305ea4af20f9c1f3166e01bc0058a7f05d6271c14286eb16820984a279152850b07cc4b482eb138e29fc59b800b00c2009c57d830d08722d040488261050907ce03780610d9207cc1a0c391075a0bac90992bd1faa0bd6a53897485d7357c03741f383e601bc00582eb075e484c6af83410b520bd41ac857f1ff90d664df88bf1432179c31f886e85eb002c03783af2006258c31f86cd11461b5a175c06f00160bd4909837505d50bd617a80610d92002c03794cb03e60bac8f287f1110e473c44f430d8ea601ba17ac843001601bc175d213257a0d7417a41f383e60d64037413f8b7e0d8a037c73b027e07641758493156e2cbc0df806f1442049418689c70c5b0bf40c6430d824a0b0c6e3830d064d01be0df857f00dd14b61ad8ea089270bac39d813f09262ab40e085750a534f042e944938e76002c36a813f09250bae39d813f05d62cbc55b81bf00160184364857f1632174c89585a9164a4864296925c85d71cec09f800b05d607cc36a8a07155a0fee092857525310bae175873b027e002c1fd8aad038215d444085d287f7002c17586d50e750bae39d813f03b22abc43c81bf00df0d6c03741f385d629da09fc0610e76002c36480b1027e07cc9ae83fb08720e5c51043fb8daa26c45038203072f049419541f3827e1cec0308397156e288453f81bf024a07cc0c3413f8162018439d800b0fd614a4316813f0f062d0457d8b190726203c592413f8fd61b241c985c90daa0fec09f90e887f70ed4874936d07f61bca36ac1bf078e0e7c7c688c520062c4a294c0b1072e018400586c90a52145482585bb243214b2294c0610e7629fc0f98b19138e002c3648b250a262d048e78afb21a21fbc5bc91c50a5114b61b286f48a531bd42ef83bd1ccd0e5e39d80b100163e344628a711626207433e87bd161901be2c48ea08017002c1af806e86b30e5c44b835886eb16ec44741f382be05941988b248393100408f937a80df01bc0d1cb431f1a2c5a037c0b1001601843b8806f03462884092832b1abe10e20d1c64922061b642a786a90d561b3c300840122c6068c4508a710722442c2d4936f0b21068e4308a1680df01bc43e800a80df002c05886490db21aa430181fd29b1002e0f98fe90daa07cc7f4837503e6002c03781a316862cb42ba81c883470dd4005872103e601bc2bf81a280df1c840ec8dcf11c6228c756400b80161dc42948b43143e01bc58b452986ea002c3b880b10a5229bc29681bf024a0f1c7328327030e0e7c85c89c68ee325a4464896080171dc4030837507261b2437680b10e76002c32486d90d521b3c6b18b14801706fc1e38e65073e271c948800b02be047c0c3473b92d23e344ad437586ea299c39d8a07169a412239dc1f322be0dd436acaaf156e21947b58aa886eb07cc7f481f300c20dd439d8a7f16862cbc4b4934f05be271c1d38a21061e0c9c08f91590daa2c9239dc86b03e60dd403088a71472192488186d90d521aac367860114e22c3c200934f038e1b8c8b1839f161a1cec3e585cb0d29229e4af8f9512b521ae0f983750e432cd459b8b270aea21aa1bac06106ea1c8453e8967162e229c591472180c20dd445887210b9224e453f8b19114e2c9249cc6490db21aac35686cf05a229c40b283738f964f641b948c99b9e3dac4ad48b180c20dd453b896116222c74453c51328821f2a451c9690aea257a43ccb370aea2c9a435c96114f614bc593477196862c5c51a8f8a8a5b192443043758a2a456482585bb25850d260b291c683e701842a781f3155e253c1a4857b15522ab40e085d30b5216ac3788aab0cde0c044648ab286932ad4a718ab683e701840f983490ee215ec2a783750a5a112c0df83c7073e399437989bf0cde0e54595936b27f90dd603087710af60dd23b8c939069207cc2a7886b034607265968b430dc6273c36e839f143e4f8400341a386d2440c45388a3165e06fc4808ffd0dc607241e584f903460acc3b8486b8a9e284c49c834903e6153c294c0610d92440c58c81bf1cca0f1c4e3839f0f3a2bec5a086f50b5216ec294434992c20d24030857b164e06fc2a789fe8a5f071c480869307950d2659b854f10f107ce1a48ff103e514b669889ff16590dd62a7895f11c64fc20f9c54f03e614ba117c5e5138107ce0f9854f09260dd41178b2f0897071c4ff422f83e6124c9af8649147107ce1a481f30a9e24e4458852d00c222c4364822f000e21ac669844b1a922f644b88a139a522d0a4b8c649037e3a5413089c7074e52444b84a1185120d5249cc54f11621c864b489671a32256a1a4c3610b12153c1a4852f955e14b655a9103156d0d26117886b06b60bac4b8830f291e373a175c9612922286a117ca7b05d608ba198c51520950bae36e8b1912d206fc1e3839f0dea16a42dd825f164908be53e910314fd085617582f901b9082e06382d325a507ce0ec85d90dea1c0c1058fa10bb21bc467e81f30352075407d83e30d1107ce03083310a9e07643818cfd0bb20d2437a8fa103720184364839f20820cfc1a18709042a001c128863706b6112c11781f32676088a10ac21512722abc55b89b1200e0d6c503434983b2082e38185d919fa018410583310a9e1b2433580bb0dea06a43e1872109aa14b46a482a103fa0d24435903d14364b445104349942240f4509420b83b2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xcec4b385330a85264e4c986432739264e50f864714bd0cee10d833a92c700844ab89630a6926262bc91e312ae258e28b851912c525c651587b1093e293a4b3c73b0dd636824b1c21d041e00d24b0cfd10919257e088917c92af185435e85348677008430a833b12a717bc2f8809a929f16143f249438bda00849b1843308424de444049398bda10cc44049098ace2d3a39dd34900420d6c189821b1f36184c19c85ef0136526238ec1bf132914b69e390e886cb008430c86130866252a053c42f22ce38a2005c02100161cec1b287ef0e3a0b144d686a5121e01e43f2854f0af2029c6f2852c8f0b4da47ef86d48e532dac9e18a44814f1c741b2873b00161fbc1628021135a1a9448780790fca1ed4a9f87290f0a029c08081b90bb24fba45ccfe528c51e1631f8acb15c61e145618801117216a42dd8abb21222b5a3c2c78512a51c76030864d0e76191c38e48e38ac615bc5b440a7a40e012c05380a9091e4c1c00f887e9193481c0258494917f15bc2b18b6a8d07491400b452d96fe3c445d0436586ca1a0c5cc852c9173198c84b84232a4e228ea7a934a8d0715d4296c3651bca1cec48b8ba086cb18fc39d83651f1a2e6a1b2c63f0e521cec29681d90aea22e41b281c70d92002c32680610c7e1cec01089cf11920c4c1d388bf0ba616a437886f521be1a0c1de93e701ba26b445180790152040245fc6c900424ccc331909708461ed426a868127ea455480489ac86cb1b2431f87290e76254c2ba81c11596273c506835b074e20b42e985a90b561bd456b836524b922e67ca89848a5b18fc394873b0da608cc0ec88bf0b0a22e4464835b11c6265429648e3838e3a82464cf95148922fe56189530f122b2a45cc63f1f2a2dac78a89848a5b076429689428793174c9ec83c891630e441d5942c914f0c149334729875e1ca2451c42b00ee123a394c00b06ba0c1445144eda4ba13b4450425b8e52096a451d26707b5228628a90b0913f21bc1a94897a2fa53e424a4239869e0d4411c81432059223e36485150d85221e0b28f8e91031b24288895690fb0eec06e48798dd61a8218fc319063d21be1898345028a042c19b45f38d7a17cc04d8536908b198c67f409b825e026a397c319108a0c7e397831e90d718e431984f1295121966a9853680bb01749d5473b8e76002a42cc56f0ac628ba425c125108706fc316473b846a008433e921920060ef41dd863909e24c1c06e452f8cfe22421f2c51507c90eb633e9219282222e431c84f10dce1c22005c00b0c7e19241d68f8d1755124e42580dc875b002c3248493146a193411a83ad1f1a2c5c524852f25362dba390c35d046a0ebc90988070f4a33cc2e086e9051114be189835b069e0d4c0d981450216045c69f43ad8a5e002c3248721075a210ca488a8e8e4314bc19182350926002c324864d10862c5c5678125037e273c2b78b6f0e422e547fd8a8f0c5a1cec4f248438ac6002c3248d290927002c31f864909262eac7ca8bcc903b484c27a92bc80cf0ebc90992bd07c2019c27a82c901b9124e00586490c9a28e4005864909263e345ce4493a84e08d400586490a5e008440e84930c92070411a8371159e273c524831306b6214c1a7481d801619241b8891689270d741d68493151e5244524477196de29244a38a8e8a5f002c3248f8d13110dc62ba85631739094e1b182528017002c297409b825a00d2005c6430e3a026c010871b19a6002c1d792130b820374181c1d300cf0d7418183e08017193c005809b19a608d403386d51f1a260c5648b8f151606fc7fd83c7024a0e7c521835b06e11b5618c83b521d20d5c2e0867f028a0e3c017924280cf1c6c01087bd0b76521c3e386f521d21edc033854f00f20f8c1ad89170daa260a39dc85306320d5c33f923e8e431b242bc916522b2211c08683fd28c51c767c68ba08a5f3e345d244398d0e1a1406e43fb891614ea1f2c6c9267e07c21bac1fd1f090dc611a8355069e518401094271126051403b80d7018a0f8c12989b906150d6603c83e48137026c1b88bc90c862f141ac8374875b0eac1ae932886eb294c5cc89cf13250dc61b8899901360dd45ea86cd227d0dd61fd8a5906b30d6c1ac43718e42026c321837106b60d641ba43718136190c1b883ab06ba4ca41ba437186e20fec50543599f6e08641d383930d960c64010823506a6216438e89a327a5026e04d87211325026e04d83591792190c5e24359875a026e04d83591791026e04d8439152e2b74a488a5306260d6c1d389ed1a5a2f1c0ec81bf1d2910e604d843906b608d4189834f073e1b8c7ca8ac88873026c21c949114160dc62ba852e86c7203ca13823500ee01e4449834f06a60eec86b409b86ba1dc41ae809b153608d4010942709260d8a04dc64f01360dc439d409b86ba026a407c44f0d0a48a2249c3131212124c3f8c10b06a5026ea13823500420ebc90992bd100e528c67a87a5069e51a4a3084f50dd606d47e3889301ba541c04d92da8ee308d41d7921319ea1e94a348fc721fe3ecc2d2473b964e193c5e447219f2a260a36aca8b2922290a249c88b29b110e67ca8a8a875b0d6432183759f2a2e821b1d49114b10d667ca8ba4868335ec7a3430d89fe45da030d25b00c10bd618c81b503620c7c1ab42eba2860d5a0f9ce01002d018603086c900de0d040f9428590ae) (ReplayFast.packedGroup 6 0x32d440692b71aa907eea368d4508de3cea0a1c02113290476093800281531b1c84c40a3826a000a033c40516b5002e051800b015210a4a5780210016028c05481fb041e08741058429067604740a183b5073e258c033851103fa236c2a7853b023e4a641ef89a70db61a3c3678a488287008400580a3015207ec107821d0416258c08e842904de1afc4a590430216050c8aa8d4f27121bd2137c00b0152028c01081fb041e087428886c70d86236c18c854f0de619bc00580a3015207ec214833b1415082e2f69427110107ee00580a3015210a419d8963023a008438893630c2a255c03386bd0bca153c29d811f03f60eec1de83b5041601e403b80dd089a0434276929912e1082e30a85ef26c61c844df41fba6c626c482a86f4823b10a4330949f0d3e4eeca3c887f27d102a6051800b0d8e0084054866911e2085c715861906ca1af435f842f169207ec162820b064644c40bd83bb0f763c4c08e8a1b0a660be44ff41fb801602a410b826e815302a40fd83b108420ebc1da80a30016259c4c9820f0042087428886c70682182c30786c3227a005a210c421058a0ec40fd80a90dea353c37985bb018e08c416782c90ee2512499c835d0016028c4b3820f0042087428884f7068110861d880a3001607ec0fe80a912ce4e4c34243b18146002c0fd820f004208744b385ed28fa108415b801683f702a400580a3128609bc10583b520260ec422585f103f5112e005844b0146250c4b380210a2213de0058a1301461b1c36d854f0a6e14d4098860928c5112e00580a31286284c21988ff12ad0ec600580a3128602a44b3820b075e0ed41a0c6c7073a1bb2137c00b0146250c03393930db61b3c3668acb130a112c5cd40a98016028c4b386d300421984a4f9473141a51e49a480350a221624033866112724d241378537021a47bc27b839c8147002c36980210c22028c30e835b0626086c3e483390dd61c1c7cd805b0266042c1a883bb077a237c054872906820ec42ed85e30b7e075403c87e48763002c051821b06b60c4c19c87c90dd63e6c02d813302160d4436980a9004218441dd8707077a237c3948341091626fc16b854f074e3edc1cf861d07bd0d061ad831304360ce43e486eb1f36016c1d3873b0b0e176c2f192af094902a6051835b0016086c3e486eb06260ce47cd805b0266042c1a883bd11be0eec1a98401074e1c1c7db8273023e008430e86110da616140b683410e22253c0548db90a56276432189da8683002c051821b06b60c4c010861d03b21b4c0b685850f921bac19c8f9b00b604cc0858351077a237c1a9810d074e1c1c7db827307621af4308873b068203ac919807b01922de21a0c5a10b4a1bbc8ae80eb048636e4323834113ed191e32386431389237e0108677a62a243c34f40a38c22002c50b8a0d0cee028a394c5bb0f7a146c88d859e8147002c50b8a0d058a184437a86f31a9e16ec16782310ee24ce450b800b141a184405186f30cde085c0fe87288ee319fca4a83568e531dc44d340a38c22002c50b8a0d014619de1da87710e510c8e35e85bb11be1ef2051c00b14321c4450b8a0d0c221bcc6a782cf0592031c118825100ee19dc3b8832301460a8233bc6f50b760c6417593388647285c0058a190e2228343088d4f018e08c437982c904a201dc05282cf064636e44d484010c2219dc6f289d89353002c50b8a190c2227b4191ca190016285c50686111a9e08c437982c904a20b3c37a85bb0e22153c2458615295e26c42f286bf0cfe0e3c191897192e226a23b8c8bf0c86158c3b84a198016285c50686110da61d7c50c420b8dea1bcc6a782c90462082c00d805d20a626c250fc6cf0d9a2912033c021075e019ca3f8d4e80cf0d7406380d703ae019a50dca87137d253e121894f061528661918992942f1b4c0b686110e531b6c36786cd0e51253e064894e93ff27fc06e4a13946a1b3c366864f162528361628021140f1fbc4ca491b90fe43043784721a95e0c2c06490e68d0b3e144c94611801617b4308835b04360ec2308c00b26fa1a14343866f046a492c47880210bda1b1c3698611058a037439086d5051228349c6807906ae0e7c377891b2226178494581b904a207f450389a692370084308800b11e24df43428687058a283411a80dd00f21b543379363092a07f448d4a0d8016184411a937d0d0e1b5433788f10da6273c3af9363141707f44d3491b8a9e269a308c00b26fa19bc11a88f1004217b436386d3141607f4107816d0c22183c4e7891b083a32e482183b5134d184600585ed26fa1b4c30886eb0d0e23c4505912926d205b40fe800b26fa19bc47889a69417002c9be8687046a492c4788021293e17b436386d3251e4d8c37589cf090e201c9c6825105ae0c2c0b680c505120d5c1cf83b507bf0f141ef4a07878e2afa4d9c6cd16a1245ea31813287bf1b6c48b86ad159a29a48d889b285db0bb40e9839907bd269e7c287b10db61aa4367865b140209844d349ff8b7e176a4f6c615091a17bc86085da93cb035c14449cf8bda492c1f6937692e31ec44b886431452127c52649a98f62197c6f289a886470c8c94c8de50cf126fe12b834304a126c630a86bf1331268e183843e93330d5c1188d4e8f770d141a687ba932b26b421f4939877650ea210c4211271258e214857912c5259e1ad821b229a)) (q (ReplayFast.packedGroup 6 0x445256bc88f11423c8c11692e894fb0ef41a8455599ee0b142dd87bd0776446c2aa41cb839606fc4cb497b94fa25ea567ce4719ad2b362bc8920959729f44aa4ac996822bec24f8b2495872b9ca0c89b4950f09345434abf97062e9c8fe899a957706fc49b4ab581220a0a559c61128ad285e2c3847888fb11f450b8cd69563467c34f4a97a9062a5a557c21b1d621afc19c4aad8d9624b419c4aa980a22a9e98a807a953701e424589219ad207542f144b3825e2482173c3ef05ce4b142594a978c8e14ea547ca9d04c227d2292c64b0aa614944e24a8ba6b21352396d0e51f6a4f9a033c72d00cd0b2e01e82ca8e8b0b24185445f8e8a4d3422f8f6108ca3d6a3a2cd810e8a3d742338f5688bf11c422f8f6c881354ec151440595162e0c202840916b92a2e203840916952a0e40b826110bd1e265d98b8b0f12268253ec1c1037e2b7a53dc511085529de99885268ef31de44fe4a6997162684a468bc28ef32d8c5c587791341286e1788a1a94cf2f4c5be8b59179620e45e74a5f933a2e1ca468bbe94b3102c5c54a539a963a8c0a68e5c949f26845c58bc3170a2f4a526d0a90f59019e0338b80941b27d432589fc927f082c3d68533295911f649f81531bf111e623c8a0d090611dc23e8d569473266c5de948d170528ce2b586a2945711d42348f2088f32834515847908e235c2515cd5d08fe3d82514c031087528365068a2908e611d46b94a299ada11ec7bb44af895e4f7c86f4a179a1e33b2509c67f06a9276e4ed8a1693db284c68d49e399c627b494a8ce48aff278c2bf4a1b93fe0f824f1d39313c5230677081511cad0386460906b01c2377a50cca190c42188c7a04a199db6187c7734a179e7a49fc6a34a139db611a476f43d59ab60f546b24a0d9ec63d742408d58922f016c48b41d383a6243a011c0231a39282e018801f026527fe06380d703ad227e189889e8047008c23a84691dd1008e0118eec93ef00ec01c80028f0334dc22e8d388417082c3c049ed88ea118c73147fd8ffa4aaa4ecc1fb13b1278e2b98561173d276e9408d4508ca350231fc63f1ef63cb43488f7693b3352c7a484691e7d27164be87c516f926c633588aa866f2e7c0e0898a866b0cd419b805903bd262616486888f7707ec3e6421f9ad6087c3dd833c8a4b102430086af0a491f1628092cc842310a44c4405580aa49f209fc13f0bbd01563e2842f0cce3adc26a8055002e084405080c909663f72131c2c50f0616ec3de855509de12b4131803102ed256628a895907de16924d4c3190952224a138d15904e24552129c23504a5269e11a83ac8fb340942f147018cca022c04387d9054d0aee8929017223a0aec3804995a7722d1a467d021119e371a4c9c42f22a925ce06487e492b3145499a925c816f02dc8b290010846256487885170bb635a42f1905b28a125c60fe811f24f9259e7d890e892c70acca6b48b9917204ca4b0c7030f85257e10d871092b3478c88a887b1001254e2178e04929f110c78643b3a2961f144a9927c85eb0ecc17a413f8b7604fa3fdc08b0ff51bf60798d78805700ac37e48bf88b622fa440c0f111012036078880c928714c44af40d1835e034247fc2c71aed0216040808486ff0dfc6b348df8a2e50ba08dc0e50235236e15a8cce876f035c1db46fd803a1bf2007c197001d22fe2409524911722fc5d6488189b6432a406c1971c0d1f3679b8f3f08ba3d222b3c9730ace4bba39dc6d30e751eee02d90cc8ee3199c30944ed914212b406c813b09d909be360826f20951b5e1f8805b0879030e1d387cd018518e63af85871e99030e061831306b608d41a78353036619f490c89390c7213c4983902c8c8f1b0428c851711160ce2215c42b23c517ce33e86a4853316247a6427188461622061c31306b608d41a783530366030c365800b04e218440a292a3021617948a681fd0dae1b3c3018ba484e30c4c1ad8235069e0d4c0d980c300164aa42fa81450052006c08585f3002e45342a7840103fa1b5c30386cf1749030e138831306b608d41a783b5073e0d4c00586d31e46042c08b914d03fa0a643af80c2853314dc2a7800b28361b5c35686cf1516278c8d88ba281871b5ca0d86cf16d2030c4c1427186260d6c11a834f076a09c440783bb075e0d4c0d986470d96002c36992a30cfe21bc791902d0d7a1bac014810b00f225641f181fd053203fc13987710b0a412c88885df0dde465436b941b0d9e2e8a3b8ce4f1d5a054c6b942738a9e178c0b642719fbe09cc13885f50c391cee2c28f4c8e53350c247472182da1b72215c42b0836026c2888d3e8c8f002c32386dc8d0b002c36e46478a9e0c4c11a835b069e0d4c0d992a90bea051401485f28c87002c36c463f9b16345a30ec6870c6518462b1856f16dd029e33380a6882b10543088a32882b159c9874015802a1df420a46158b524242308c56725f5182e2ba8b988c13478c602876c8b471704400452b88524eea27bc42309a9113609880350836005a225c1b5077306cc37a417382e60ee42d186c114b90ee60b985a482df0c841dc816f071d05c628e85c502e2169a210c6630846228c84b4233846618fc41343df8da605b21d8c16527610e0602c803486cb113c2e343418846425c8b2896086771af4858411d81220472191c8a122b10be633590f084df16ec1c086f48417) (ReplayFast.packedGroup 6 0x87e85892e90d85072e214895682a31014412412f94b22d8a057cb5d17b62a744cd8bbd015e059444a40af951e2f6a04dd3eb015e1b2c04d8313025e282c3a9826303b20d6c2c281510fee12b40e5851f1172006c026839b069a03aa0e5c21b06763ac20a8c09b04c61b2c18980af025e16140b687530186047c1d38e6b03b20d6c69683c904360fe40e58e9b1b663a3c13e87fa825f13b490f88a0815f1d4c04d826303b20c4c1d3835b01861b2c8a6820d0436086497a892d0a3e08ec7f88aed0b0a04746958f3113820ef41fe8fe502ed026e1ad8ff102a2047c1d3835b06262bbc05780c30d96087c04d870714163eac36185f704361f24375812f27764c54a56841d0ec2042c53e80dc825f05b455d8a4e8137030c1d3821f02a239ac08f875306b60c4c69680af03b21b2c096812f1e4608b4396809b0a22487c1f883ff0bde0cb41cd834d076216242bf833d01d626d411f82431b710ec61de848f00f208fc121890f10f236821cdc3510717414c37a433d839601842c4857f1d4a3aac7538db313aa12ec22e890116b10cb639d81cb13aa24ac0c6809116c62d7c5408cc316c1087e49287e310be205c45e88c711f505461ad831315de1d4c05781d90d96453410d851f047e3af41a686f30dea353c3408fc4815f0d6c7f880af043e0d6c36583130a3e08b40a88a0b15e10546365831306b6087c28f83a7015e030c3a9914d1fe607f497a823b24ce18d2057c21f06b61d4c36580cd015e1fac1968061067a0c4c28f8aef058a1fbc2c1906102a208fc49f4151845a0c4c0978da10dd62a9c73580c30ea60e6c06e81d507161f8c40b88bd122a101c0a8439b8d96030404d83f10f750cf610f8753065a01841ad86cb0626453428f820d04322ab42c1823f079a082a196c8a500f22b32057c35b24b2087c1ad80cd01861d4c365866d015e1bb408f812d025e0cb4575851f045a1cb401a8a7b07e2018400387cc815f087c1ad80c30ea60c4c8a682c5041a08647b28aad011a02ba10fc35b0436124410f833d155e19849dd931500b61a7c09980290929087e1cd821e867b030c9f5849104360d6c3a9833d023e1f241898aef0dd612c47cd8a9b04ae3e8c1398abb16c62a8c5c58be317860ec44d044b18f921bac36588731f350cf610d83391a7a0cf2248c21b27d60d6c06187530962124455786611d624eeca39852b10722ac4096894b0a661eb445444b187361e6a248c21b27d60d6c06187530f920c4c8a682c50dd604b469684b11e4608b424884b3015f03040ea80ae892314cc7cd43c98ea6030c248835b22d21de4576863905be155453381cb07911c7619b8acb08861c72575c7e310be221457588fa8c6b04743bc8ac30c6a297e4458a5e95872e9c51c830b8aae2e0a066c57b1f4902be06080cd061602ba55dca7716ea2e245a593cf170d27560e5898b132e4ffc4c8492b93ce27ac4f8842ba73244aa0a8c1bf012236646598daf02a214cc6d941f38a2210ac0f948a5959a15e44b9483995362aa2248c49115d11de64d081bf0ef120ae4ce863d133504764da8955157a047456247fda46a2e0a39dc73b15d11fee13285d713e11cee5708ac315c91c867cb90130de502be06680cf0fc6221440b892512561a2405743f987f226d231cc9d513f2277441c89f48a63464455d83c689232b845728abd10722b121fcc955157a2b2c90e43f382f606bc0d886f481870e9c06140a189aa014c05084cd0192489a061c0c307e6002c369835b04360ecc4af863887e7030c3e486eb1f360c4c06187c90d960fc410d835b229a016c57786eb00161d4c1f98437026600a40858351077a1b4c1fc8a9b0e410fe612b83f90ec226b21fcc6d31f4209cc36e43f38d96016c096853108521b0c4a5888d0db9089e01e8226853301f470c40c381860d6c41683f907e6124421082990dae4e4a14cc3f907e60a6436bd1e5058a1fbc4d687b485330fe41f9835b0922108400586d30531191e3238536883f1b2c097812d083d12461fc83f30da612442a7816d0f8e2292248c3f907e6198c24891e50d4e1a7c1838495858a243a248c00b06b61cea1f9c35b062634b43a9849100161b2c28f822d0d0a12540fe821907e61b0c28b85190a223ed422c80c1111a1ff456684010c0e182a24ac54f045a0d6c00583130d96453473584b3005a22342fb86c30a62125412180110ac61fea248c49107f20d6c10c83130d9622e428f8ff30476499a28fcf231fca4a8a248c6cb06260d6c8a686d707f21b4c38388b91416006c02685f70d86147c13187f70b0a1164248882b00c12bc62fb8fce9427284c1c44ad7891614da308c08d0182242a1fcc0c306b60c4c57786110d0a002c3a986cb15ae083410c83f325521b0c11f85170a3214447da80c1019640b40ea8a5287e73f942fb83f307f21ff47914ad78d0a1d4c1ad861106262bbc2a7914d1f6e04b456b8f231a9e08b41de84b30182033c34486f11242171a259c12d025e1b2c01a83f109651846061861095df0eec118834e8c231a1436988e30c22222c366914495db153c3e3816c8ffb153c11f87fd0922018220fc6eb083e17dc01a86c30a62520a575c1bf1ff52ab632380171aa23f94556492d8a2a223c49692e9216124b68e4888f22aa3f944964ae3a29a04b46d083130d96107c04d8add845a3c8a20fc41f243e))) (q (q (ReplayFast.packedGroup 6 0x2ca6c83c30d920ebc90982c5257a207433783cd065a15e41988493003200a4098839b0d8234fa198c3af24260f341ae823106622842196c01106590f361ae82350f4a5184829432d80c242fc79f86dd08ca0cb21e1c00b29b200446af86dd13ae238c8038858831717e40c54239863a08e2176c0c105d907c604d81f08767118427543ab81e21122069c05301a50d6e0c884e480bf14ec02f868283d7127c3d8418b880e0182008c1d311e2074c008818b06b500460e993bd0bda186c008800b0da60eac22d9363046a4df430e8637090a121c1288fa10e8a09cc06f8ec71dde07ac6b943ab86b6074a1d3c6d302da1a121c9cfc910510cb636c869514690c5e1628a0685d7039c3b141d38d0a0bac2a781d30016072c36c86cf0d9a2e6c2b88b1285d7002c36382c504c60bac18b832c85d7074c008809b0cc20bac878432d865a1b6436789b2865b1b6435586cf0d9a0afc4c28a8d110e2ea218fc6cf0d9a237218bc319076a1bcc4cc852f05110bae1758939076a1b54657831e85d72d241ce417582ea256215dc50f24c5074e04d800b0db21b3c3668a45130a0bac5b54011875e1a142a781d30396004417b809b0022002c39c83171d820d7409a8ec30575004696b809b026a1a142a781d3077e002c1ae88c9049e0f6c0f08fdf0722184c00891f9103643fc0018e311c5a39347048e1d1c82039c31d431792ea4e3c7ef802f06ba4b2449481a7274d0aee40d8e3e83a71a149c986c724d61a140e992bd0cde026c005854f0da626ec19683170576024434a84fd0bc629bc0dc81250319074e95e854f111a074c2f1438b886600d2191c32322b2458c1f784ec86cb14dc43292c686b708d41ad4363a8c6185a1adc9cf26c50d4e18c8391075625d47ef8a128673069c1aa4335a8c2414c1aa4333875e4af450d8ce686630d7435f83af15de353a196c5770ac6256a18bc577148d0c461d7874c85d704ac87742e7947e059449e41d383a2074a15dc57728b509c6175923e845f43b419d421f9296270210dca81093e2a5206bc0d7077a353a096c12d1de106de33e81b684330ef443e420d87160d5a0f9c9350ab624c20dbc6f10de618c40db8364823b2d6408e8b4a82c7058c15d41b38aea158c4c040559326015209dc9e701222d52096c5750ac6278208ec55116a902be4cb897d0aa2262a04dc09b015e0e4c18a835b023902be9f580ae823b08d41a98ff30187042c79140af86b60c4c04d823506a60d3c0d994eb018602bc08e86cb028a0a2433f9061005214741fe85a104e21bbc2c28abf10d604b4365833903fa083410c822f0c0902be061811d06b6026c36580af0b0a0c4c11a83531e4653ac951802902160ffc2f28335229a1bac0fe9411149e04ec302812d86c61fb2057c09b018604741ad86cb074e0c4c11a8f2329d64a8c0178029003604b42f28017229a191c20081fd0b12108c30280ae823b047404d831306b608d41a986cb254619fc35e904a823b07cc3a9809b06260d6c11a834f06a606cca7583a701861b2c951889f20c245340fe8ac30dd608d479180290bca0d4c1a781b320c20e7c38d9411244e123c30186050c961004030836307c6445439c8531023907ce1ad8313013608d41a990ff06621d4c04d831306b608d41a78353036653ac1d386cb25463c8c44f90610d7a17d4014801b0dd614ec0f982e7046a0d3c1a98aef0e36435c26880f90ea20f8a04dd3eb013503ae69d8a2b0f01026e196835b01d6026c8b48311062e0b3204dc21b06b6026c07586cb043e0ccc33188b900b64d0a199c35b01d6086c10f809b0cc64c542188313026600a4085869f06a20ef4487421f8626026c013812d06663c8c1d9822d083d086e1ad8313013603ac365914d155e083410c821b0cc612a42fb86111381086e075831301361b2c99993f5108903ae1d380ea8277149403040eb86261d4c04d80c30d9603ac0fe820d0436086409d821f095215542fb85851a56270210fcac3091e0fe48b58a5e827703ac10d820d06261b2c49680eb06b60c4c04d87530186086c09d83c3043e04b4791823f0d960864106872d066607641cd83bd10de0f340108007083200d21e6c23f14a50f0e211944d000e0f3209dc0c301d6086c0fe835b0626026c36580b707e6018400385830276181c200821f025a3c8c11f820a843f3fcc3758a9682772a744cd8bd7177a2e9c0b284431d1503ae1ad831315de1d4c04d80c30d9645346d0811f0dd603ac09d8707141609b41e18aed043e15542fb88b90a1a161448b80530a4e2a2c6dc89dc8787282c08f8ac31f561b0c2f2848f07f218042008a8b080a07642c2816d14ee0f0ca338ac4880b0b1483089cd0809123ea2b8a68880b2b0c08f83f90c02100426a902504e60f0e53b8ac512fa277416f83c28277030c1ad914d023e026c3a98ae323922baa075c35b229a047c1898aef0136030c4af83b30ebe161c6a783bd027641841a98405091e4fdc3ee87890ea6076407582430c7d123e3af8a4f14ee2714585440586b6368404d914d0766257c2c386eb0aaa176c3ec84a487ff1ff451c43cd83b201842c4857f079a1c747b743f9958620ac31e8b87177e222ca4640b78af202da1e6c5890afe3ab21e4c2d725c90ec65548250869b15cc3e2433da8b21f9219dc48f0416018204dc09b065b0c541ad91691059) (ReplayFast.packedGroup 6 0x5462175c07f1dbe3b8c26e86ab018e1c5400780630002346c07e8ed30e3a3b74175827704fe09ec75791291d951c760318d1b00f23eca38ac6ab1dbe037c064878f0a0612f425c8ed91dba444c7d98ee1090e056468d46ab9dbe032422d86ab1dc211c42328ed9216a3b6a383ce1f0cf23b72355cedf01921aac772847322263b62355cedf1db6119c77246839ce219fc72b4679830239c408692a08cdb210476546478eb2054c82a8e1e8c771d640a9863a8c7f1d6431dd0611c3d18c63ab8e1e8c5f30bc3764617935a499a252c4a5258a2de2254c09b11e22d2410b88b30f36496c4a981351c0a161c3af84a90c2e393a254c4010016003429f84a90c8a34d206dcb7101b6292a30bc2ad13a2353433c44a9872a14fc5108b0b240629fa1e4c1c707960f2485b400d8c5e003433486c70c6244c454f400d933a18e45c3862f0c2e2b945eb809b14c212a4971840124f20034047863e8c7318c454f862f072a43c43cd8bdf0c722f5a317c61715ca27e431d82df17c20b5c3da89f90136298430b8ae50c5e26745af80910c7f06fc0c6463b8c2e2b944ce81bf079518e62f48d628c6b13fc1e0c39f0dea1bcc2d4866f0baa0f0434c4631933a026ca488a608c5f04944ce461d9cee196a30bc09b123a08b21d3ca4d08f10b562dd866b0d721ba42d087bd0dea06bc16a83a7013a36fca4380ff054d13a62cd94e68957060c0208107010201a427482b5017e1c8c39e871702d202542c584b5095512ee1f484bb09c61c5404a44058a6645f214cc40514b501f603e8298879f00741e746118d1a1412303cf450972378a301c09b045918067c186d88347496c0d145698ad21d2a2fbc6010bee2c4c36686428bef17dc0304601a4b62c622fbc09b0bed17f61ca93688bef28542f686c7046a51f431b89cf21ca4d8c18c81fd207a29c22fac5ed0ee200422f7c3b50de5159e38d82c519a60372057c567015d07260058235039219f431941c98d7a07249af85348b73002c907441f883e27c489589ea8b0707bc04d82228aeb3ecca2684cc8a734c34140451188ba1cd2283c0f30e4a41bc13b84b50095115e872891a889b176487a85a087f7006c51443e58a2214e21e6ccfb1d0611a473f43339bba32ec2348dde86630adc09888930fe10c4618886d30b124e4c1e64311845a496c2bf858903b225ec7504309863a0c220e9c71103a508b61ae822d06620d74a3f8332845b0d74198822c86170c2c5d3422d845a04d422b835f045a16140b6831100ee0d7471d8d5f075e484c1cd83350ea2206c12182231bc10f360058f4c845b115c188807706ba0ebc1cd844d045a0c740858350845b1b2403b83cd045a103c1fd43cd8a222b5c00b431186be0d7418883af24260f341f2816d0b0a141c71d86791bca27421f2c3af24260f3440e92bd07ca0c144c443e586ba0ebc9098d5f103a0f847d483e504ad115e1ae83af242620740308335079a115c2ba824313b115d61ae83af24260f3440e845700c20cc41f081ab29ca27622b9c02f0036088a273cedb09ce3b8a067c0cf005a1164010808b123a239c454894f0ab72a0c49243d59ade0f5423484751eb1088635e82210a2114c615b92308a5f09649d24425a34e20d433384251145149645383108a37149495a4237846e146a292c235139d147e3678a4286670f0c19944ed8446272499d44eb91aa1342272c15f09670e549b644b1933e04ac5c444a9970e04ac4ce407d800601f413f8e22892b0adc1fb4493824a24da248d1fd1495123e5be81c112f911261448fe5028910c615b88de884f3ff44cf43fb87f614da20fc9f1038224da20cc20328e1103e35e86c125451016532863d14c1100e52a856914790ffe5aa8b59150225b4a5f8b5686630c443748303a57a0ebc40e82c50606125419880dc87fb24244ca43f9876a1cba1f1c09f084e00321efc03913a50e9ea4085b901b90e6e017831b15b90cb682781ac85cf368c06e41f3884620042bc91e30eda178c43d9025099d0726200952883670e647c891e282f31e2c847406f81360044037800b02f23dac0058861148505e60058f6b1305058e1de89ac80df026c0378163001605e40c5c6dd2a520724877417980163dac5124163813601bc005952902c605e4877812b0db21b3c5a2417994463c445124163927625ac87785230db901be04d817903660ed418c800b065a004436995290802101c0378163200e43bc08f91550eda04940f9923f070e057c12c818b1f2a25fc44a898683173dac4c04163801654a4201840f0802483c2fe817903660ed41b487b10db21b7435586cf0a9e0e6c8b1893d143e28fc4118a412006127c7c78a4926ca058a0bcc2e70016401c0d995290802062c1ef83a706320ed491f82c50f0605e4379868504e200c431792f687bf002c1fc42e780160f8a0d9c3df05ce002c19680110da643bca94811f0802101c037876d0dba04940d943df8016483ca94840b0bfa1b6436e86cf16da0f7c1cdc6ab0b92098c168849f19e10b9e00587b10736002c90a86d90dba100435586cf0a9e458c5008a3f05ce3e3a1cdc39b24290fe640d90ee87c754a41cdc6d908161b3c517432d865a00441cd860b0d090f6e048849f1bd90e6e1cd83c3875e0f34909439b9abe002c3428575065a0e6c80388c513dd0e6e342832d01364e82196c13906ba)) (q (ReplayFast.packedGroup 6 0x3b7c2e684dd0d56037c03f80470a061e443c787950e2e1d1c036880d012a00040218039001e3abc68d82491da60b6404c406d8192387c0708e91021e03140c0806c81933b7c0688ee301c23a442e684dd0d56037c020818501f23b640649421012903260878edf019212d425c922b1db903860708e1f01f6346c00481490206395a070c10f01a23b8c2da8e71033a002406280c701921f0c6de807f01f6346c01c80ff1da63b7c0688ee309ba1aac07082b3055e3b5c1bf8eca821f034400486c10b4200240628119063205da081c1150d3903e625e94210fb5034608180f91d22002406280f51b7a03440c081851ce2387c3df804d102503460688ed91dbe03d46de84bd01fa3b4c35587db0e3e1e6445b8ee70dde0cd2068c0f91d22043c68d805101ea36f40b48ee102f2122c07e80090d5605f41a580d11cad05f67698e911dae0f8483c4179801203140c081851ce2387c87c85331b6905a607c8e9100121afc0628c61029e0a2472b410f80e6040e39d80f980121afc0628c6101f6346c07c8ed90512395c46081490bb2387c2998ff10b0903e606280c701921f0c6de80fb1a36030443a8ed300121afc63082891cae052470f80f904fe3f4c75740f99dbe12f40be40d18012034407d80f91d2103460048d1b0292034207cc14701a3387c04d810f0809011e0688edf096a0eaa004c0091a3603e477088c102ae387c0629060801303e477080d10d563b7c06f80c501ea03ec6de8e910b9e002476c84bd008e06140c08e1f1ce219e43158edd0b1613640bc87ae808f03d46de8edf00123b6425e80f91dc203ec74885cf01fa3b4c35580df0fb61c7c3cc82eb0a1500260048d831db5002607a8dbd00fe03ec74880fd1da603e477080d11dbe037c0238ed9001212d425c8edd07de4174274858b1ce206040c881cf02d2040c08490531cad073e26d80690b9e1d0439e87370f3202fc3a187f305b6073a004cedf09b603ec74880f51b7a03e477080d10d56031444087930f2240cc3c687170eae387c0f78009088a151c8308e5683df03d46de80fb1d221d5c70f80df018a025419681810b1601b63158e70808f03ec74880f51b7a1aac76f84bd008a22043c990330ef648ec03680471cae14849388e1e81f3034476f80df01f23b6c03484db054a36f40f780fd1da60e0c76c84bd07d63b5c77286930a221e4c81983a50dde28621f5c0fb1d2203f4769807f0d563b7c06f82b3032a0bac837438383de03ec74880fd1da60a946de8edf01f23b6c06880df019201442458383096a12e476e83ef09d210dc73885330322387c255863b1dcd0e0e0f780fd1da60a946de8edf01f23b6c26d86ab01be0e0c75788710e3e1e641758504870707bc24580fd1da61aac76f80610c1e3b9434986a7034507be1528dbd1dbe03e476d84db01a2032406380c11a360e0c74888751da607bc25a80d1054a36f476f83ab89723b7425e94ef1db10e0e0dc8100865b037c0628757012a138438342a581a203d407b81019d22191c68d40f9820203e46de410181a23b944278ed90d563b7c06f84bd02023b4c07f80fd1a360a941c0832d1dcd0e0626f8610865b0344377834e854b3a443c887170c7e18c2080c0d1109e3b6476f84bd011e31840648ee505ae1a4c38484891a3604040f785d91f520a9426f8edd1dce53d42cb90ec83df1aac76f80df1dca06b4349918481a3034476f8ee30b9a3a4407d80ff04a905f6355832d0b39034677180d11db603e46de817d1d2203ec0f787151db907be07d8d1b00723b7c26e86ab11fa3b7c06484b5097a4e0c76c417d80fe01a476f86ab02fa0eac2648d1b01fa0bac769417d87023b7c26e86ab0992346c07e8ed305660abc76b8ecb0b621e4c3c890330f1a1c5c0f78edd07d612e493784e30946152c738858b1cae0e0c0be41ef9dbe037c063863b10e23abc0f7912919c209dc1c1871d013118ee25a84bd1db20fbc66f44c980e606e4062863a87033b9c3a6807f00d23b7c26e86ab01be0ad437e878f0f4e34940d0868285d71a4c77240f981f203d412a42279a36089c75740d19dbe3b8c26e82eb01a23b741fa83811b7a03d407c8d1b1da60ad42d88ee70f26337c38784c90e5d0e067718edf09ba0e0438f87990b621d3676980ff01fa1cee748874d1a350e0677182eb01a23b741fa80c10e76346c07e80fb1da63a4415a82af1dce3b2c66f84b51fa221c43ab8eaf1c3e36b40f783808e773b7c26e873b1da603fc748874d8c7e054c70f473b8d5616c43c987358e1e06b238ec1811ce118fe03980c50e69034676f84dd018a1c743c987910e1e1e3438b80d11da603e407f80fd1b7a3a4425c87570c7d1cd6830875881a31aac76f82b3055e3b5c76587351b7a034476c81ad1b06346a068c7af0b1616340688e708e6b03d407b8d1b1d22054c3ac90bd1c3d1cbe0898ed88e3b1aac76f80df0a0612e46de80f90e3a3b4a175cedf1dc6137435582eb1b7a03d407c80f71da61c7468d80631dbe137406f878f1a4a1d64396c67f1ce116c6355871d1dbd0bae76f8ee309ba1aac06f80c900fe0bac72b806503421e9c395878f0f3e140c25a84bd09723b6476e8f9d0b1616c42a291131dc10bae76f8ee309ba1aac06f80c9018e03041758e9101f61d9c68d8ed3007201d438987990e3b230c77247159a3600e476f84dd0d56) (q (ReplayFast.packedGroup 6 0x409426588ab01b2069c88988c0801f003c76c8037002603640228d1b1182444c6de80091d22004c0d28e7103563b8c76d804513da00dc72b854b00723b740078ed91a3623040a48e1f0a66016c06c81331416044406a404580123a4400981ab1dc6069473880d9006e395c0078ed91b7a00047d3805100f63b8404d845b090e052c2a28edb1c3e04d4211925d24563b7401cc4b907b9004e01b801300123a44000835507a6075201bc0091d22069c0a280290002026c11681d480273b4c0078ed91b7a039c03f80091d220004630809b04aa3e9c0288ee11dca51241278693090e3b6c03484db0026395c0a58e1f128604c409a802f021a10a473884ed033209dc08d87251d960acc1498ed7035222aa009c00f1db2095400094491da63b9434980091d223e9c7708013085200dc7d2843f16f500de21486e5087e2aca009c0091d22069c0078ed904aa0004a2484871db6136c7698ee50d26093c02880131b7a039c0eb81d50b920efc46187970ed653fc1748ecb04ee160a00ac0e70fa60252009c00108b65122007c00f08e63b92007cdbd097a0114200800f0026005401b808d1dba133c1f48411013614840148019103e04dc0948e1e806f0b5c68d8063097a011407380091d2200e408988fd0e1a1c4c38785c90e2e1e642ce850504ee1a2c83f88ff031e3b5c31494c5050100560078d1b1b7a1df40234013801e346c7698dbd0e6a12f438c87930b3a21c445b827704f63abc3368ee6801f36f425e8045001e006400d804f009a3abc70f8ee50bfe00dc00a8ed310e20f4438c8013298d005625e804500123a4401c801500da3b6c3bd8489082e148c77040379dca17fc25e804500123a440009449007201b43a7877b1aea00dc20b406d897a039c0048e910e321e4c3ed8503030617240a08e70802b12f402280091d2211041f38d7f082628643bb88e50efe3b8c3d9854b0d3a395a007c00100f636f425e804501ce3b9400782491d5e17fc00a8ee70d1a0e043c990330ef61e8440184170caa3b6c2b784891dc100560048e911dca0084000807b001e00e46de82491d5e005473885ff013601cc25e804518c22394771806d0e9e1dec6ba841700260f9c29082091db604a42448e1f113a225a036c4bd01ce1c643c987db0a06060c2e5815c8073137c26e8ee711ca3b8a00acee5004200247488001034a005426b84df042a26b444487451dcd00560048e91034a3b942ff84bd008a039c00a80f90b9241fa01bc0130252082200ac0091d22069404d84010002075c2e486090a0636d43c98e1f0ef6049c20b400f9dca026c6de84bd008a100407380091d220004769824f0d26003c73881a5002a14143c88717012e09dc13d81d71d9618242c18db5087e0ab470f401589b6136426e8edb1dba2144771400f8d2612f407380091d22000400782290a16141476e85c909ba3b8c4ff8224801f12f402280e70f261e443bd87170fb6025c0c1827704f6387c76581350b0614842fc8416801300040048d1b001e395c0a781471dc2387c01b8039009a3b6c76c8edf07ce117426d809b01e23b949638e71021200546de8181097a03e43ed806d06b6024c2e6871f0f823b4c3cc8228802b003c72b81471c3e002468d804d0002053c77080391db23b7c01b8edb07ce117404d92c71ce2042404084db0326019400a809300e21d42049c00f1cae051c70f80091a360134000814f1dc200e476c8edf006e3b6c1f3809b258e39c408480811dca01941248eaf009235d43bb877f0df61ecc1d281e703d21b442a486b4802b3b9400084b5014a09dc0388249235200547578ecb081610340f2820680e33b94769824f0d26141c1488aa4802b09248d48eaf1d9601242ff81e5002901b625e8730801f19fc0048d1b000239c40078e1f02fe041c0aa8ee100723b640368029003601ec22d84891dbe3b9476d80f107ce01c476d806909b600040da800b012615ac4148ed711da3b2a049cedb1dce28648bd868d134901c6000806d003601ec2448edb00d23b7c26d80f11dca116c08b80391db239c470f810702fe06440408c611dc6173407c8dbd00e23b5c86180931da6093c3498507055e0ad47658ee705223f8a049c001003601ec772809b00723b6470f82491d5e17fc880853b0e222502038c0811a6623b476995391d9501b682983b9028900e62458051146e0924a24400f8216414c63080091a360004026807b0136042ca7c800f1db606e4771803909163b7c7728ee10bc217342a086df00162e7a01cc10b0012346c04d94f9023e04f485e94690a6a153c0ad400f8912121c20785348013002403981b902a6387c0618758801301cc0dc81591dc2040477181531c3e1d6408580e918c21b0435f800f1b7a00e41a5831906360c4c76b84051db202640388edb09ce27943968ee3032e03a40c0815f1dae00e4771806300da024c76582bd0011024e03f826d19c209dc7738093058240da038c10b18c2051433f80cb1ce2060425d8edd07ea53d442486331d5e33840388eca8133042c2028ed908ea3b7a036ce711dae01b476c805b0a6604dc19783151d5e01c44668eca80db0f9c6658444808f1c4c0d6400f80e606e40a98e1f0eb2014c0858313026100261b680810b5e05aa000c0c10012038474880011b7a03d468d81531c3e0c4c02983308003034477180e11d22) (ReplayFast.packedGroup 6 0x39ec4ee41178a4e28f208ac1150652080c73d8b82822b39ec5424113929a25544d08949133e266c20c89368223496c04d85bb13a243a4088894d20922522088c0f50f8e496c04d85bb237a161c37a83430ace041c03c825103fa27441958491147904262dd90e90211043e11b92968213026c2dd948721ee497409a410781fe521a07ac0f5290d040e09d898a8203300464d8463192903e602281290016541207ac2c511a6075407f85bb21d215543da826281cf4e148aa40e180160032049ca510126292a06ac57d01c215e45dc80d50382264206ac57d01c203542bc854f013629444f58bb9132204940c6809b14a2174c17e85a924262b6a06ac57d01aa03845e1809b14a215e42a780e7084619ac4c88125260503c6a47899081cf2ee4a058b5681c3039c070857d013615e42a780f10ba616ac07a8a4a81e315f407380e1013615e42a780f514a9039e07080d50afa15e42a780e701e22f4c4f88e6515bd03c62e985ab1766279c7328ad081cf153c2be85790136038408186c901e204947fd828501cd03862be809b0af2038452a81c11291038607081c101aa15f42bc854f13420cdc4bd87e30a2616ac53a858f12da125c2119115100d03862be85790d9203844bd8997024a41241428a9881c315f42bc81b901c225ec17b925281c315f42bc8a99061e036419340d58afa026c2bc854f01c203e45dc80d50e962b6a07cc57d0af2038407c809b0a9e0404081ca552256292a049c093145904062be857901c203e42a780f481f3199417f897a81eb03c40928ffb030e139407340f1932e44ac4c540e7952244ac54c40e18afa15e404d854f01c225ec07380f5073a174c01383ff01e203e42d58ad114962a44261898a81f329444c88125243903d62be8579013603844bd80e70a9e14a2073ca5515be265c4f881250c59038636482850afa15e42a780f1100a18e40708bb117a22f042d580e681c315f448180e081e3107c4f340e7884e2f42070c5eb0cb619641308497212e086a06cc125132d03568e0822c81a301b44b3405988520f5c2bc80590011024e84887b080e3024c0389486819333542a58cc88187267c4c8849f12d9024e04980710bbd02e65ba856d164902b604d8a208127496c33086a7060e1a7c2d485c10dde024c123823b0669029618c8270814709649804071862e198405186a70bb201c48f291f7048e0084046808701123d447a48f451d0a181c2c688ac814701c433085db0eba1a9c04580870042091c11d82491e92352c7a68de31e06000423f80368133008440b87e3124a22f41ed88fa80e3496c0384097873a47ba049c90f23ca004449288bd198e23ea038c071087e0f6407f82c503a901c6038933680f70ccc1e68183250501c6a3f843f01fe433c21f86610c260bec7f186bf059203fc37a8681137a06ac0a189c323ca3c0c1c780110ab501b6038866300da43a42cd807b0dda129c04682f50c2d01ee37486bb071901b6038806d0b3643a2036c66300da01c46e281f903ee43a443d86630d3e1bbc1c486e90d8501c633184d100da198c836890a80db198c1ca90e900da05cc17d807105560a8c04e88290d4501c60368663072a1bb48f7860d21d201c414884d080e30bec35d83950e02198c1538387013a28ca036d0e9072a198c2cd84a700e21bb41ca86bb05f6297491f838d107e02740364071a1d2129c04683950642297417787b480db0e5433182a70556508c135896480d346c48fd825c80b72744051404f80a64b1a026c6630d45011e019801f0445011652b8298807f496c5be800b0db21b3c5b3403985be0984005869705021b6434d86730cea1aa43568e650cbe0a0c1bb80431a1900de85681ac806310fc1248eb080271054201400f89ea0372004c1350262044429a40019dbe003c0048e910002318401b80391a3600fc00080091d2200dc0ea8031015a02e41df8c61001e00e40098edb04ee22ac14f829b1da63344113403780123a440d48338806300dc00780091d22000463081d10072346c018803fa04a4abc70f801b0292051472b403198c200040048e91001e00dc0e880391a3603b41df80131db6136c034829f11563abc14b829b006100e688089b10ea100de0098edb00d2003c0048e910002075c0ec818f034a06ac0d483bf1ce23b8c76b8081006e1d4486a827712c63b4a01bc0091d2200040eb81a71cae07640078c611a36052470f85b311b24092018ced32a023b2a009c00f00123a4400992330912026c0698e1f1dc2052c72b809b010e08b47d74013801e00247488d1b002600c470f80391f6600da01cc00f00123a440188e1f204a014c2d98d1b0026000401c81a71f3e077c0d981d68073003c0048e910062387c2d990250cd609dc68d80131db200fc07680630002318472b88c10ee63b8c77284dd034222ac0d281a91ce23b5c04080391da60acca184039851a0af468a4037a04a40442d940319a36004c76c847501da002474881491cae1a7433f80311ce23b9401b90c129ea21fc7718edd1dce163425b87af287e0e0201bc0091d22346c0a48e5700263b64081869d006200dc00780870002113c11c87b704a900de630840f08ea11549d480608027003c0048e91000231840098e1f0292055c72b8ee1090a213c33f840f1f663b8c73885a71dba1634772800b09023fc459240138b66))))) (q (q (q (ReplayFast.packedGroup 6 0x874194811f02562dd406a842907c905de005868b103a0ebc95e835d07e61c847998f030fba3a143aa800082e705cc5de88ef2426201c2d4898f0dd20c0c4188bb482e705cc01087ff200e23ea0b9c35d0e7e05cc4f591ed152905ce324920f200e07f412988c513d105ae04d925b02b72944005925b013629440ad86cf147d056e04d925b0db229420acc11f0791055e0ab827d04fe31b20abcc5704f631620aac67b0d9221220a2c2cf201504565bd8233022a18f4006413380162742098c1311e3a1a4c7a541318d1a1a3c78b410f858a4af41d79213103a0e444ba8319271620a4087878482274d8c00640f786562ddc85b40eb945a252404889aa81cb2bec5928b4127222cba040d12701a10096096802480ff4c140584025a4b6009444187e1010201fc0df8188804b0d7c07588151246039448986c7004a02043a9921b1076394c42e40eb81ca244c36380251f8503968928922804b026c01240cd86ba0d4a065cc2b18421a446184089888e0c141d780890a49030e0aa80f481831fe4061896912da265c27d8f428177039c37940978136025a044c021010e022c04482e31e361fa2042cae917a642dc4d0407b875e0d7467a406f98461bb202fc4931355003e0d5800e80670bcc1b2402f8f5a513423c401b8036007c256950680471254228401d8f6e26f200bc39903b200742ec86f507321bac0ec801d002e15e4a9a85d90a9e0a743818cfd072a02ec36481a90de222ac00283f301821294888802313720adc28b8eb707ee14ec03083f1067e03340fd86dc80471b2428c831d004601c49d64023863a38041178308803b005c1cc81d9003a14dc28b8519124203044dc401d802e007408f81fd037204b41ca86eb01763fa429f832b14a23fec502401d873200140ec40178dd60e643818cfd03b20e5405d8133002e472492e85bd10ea17643e182a122b209d40178846802f1bac1ca839919fa1c0c09981d9017603dc0a284a5222201bc0ac85790af614fc0ab801d0516005c00f845101fe07540d481a70416044c1218354802f03fc0ea80cb03b215e467e8fbd0046005c15b84510415008e01780330262114402f824100f500760ec85d90af233f43818133010a09dc0dc82a11b8609d400e802f00663ef4098869d08a2008c075853b13c6280c1ea80e505623c940d08cbd10a6403a0acc14501ee1bac1cc870303b20e5405d8921001203fc00e88f6828b03dc1ca839903b205142bc892101fe0a846e18358828b0e64375814501ee0e5467e87030266076488884a5037242d44db86eb00de0e5405d853f02ae056c0ac949114a1056e5488aa104362a045028561024a056ca9f84fd1545056e7b985331c9105660b28ffb02b204940f58a2c82b3340c74684691d11055e510949114fd03363758399094a0e54066853f02ae276c2bd853300f614fa0a2c1d91f4e05120abcac914fe1e8c59240f781ee0e640ea82c503b104ce4e194cf01fe23ca096c68500b3026c09681590a9e002c02c860b026607f430093a080b3055c02c8159016e04b4005806f013607f4300851f0db101660ac809b0a9e0164099412d825a026c0ad87b0825b17e40ac812d0b7207f42bb8061016e01ba096c12d02b2153c005809b27423364a1590ee82b70564005818a825b056c1b886d30016026c9d0816b264204b20b5d1db03fa549c0374169872a4db41da936921d206c41c986f282b705642a7800b242a1b6420086cf0d9a28d429e811f21de026c0e48a4482b3002c04d88590db243bc367856f024a25ba0abc5770ac617da0aad04900f9052e81e8aa28293026c0228125001653f44cd414581f624820a1d1b702fe4122072cdd501e60394660412799fa049a0a0c431085e0344266413d8a2a40041914009801214f209dc1fd00161802099c5430021049e0d2896081a30344296411b8bea074a08cd39f14c9045e363821e822b209c3fe411384962a1a088c07912e5043e06282ec821309fc85b4107842e12a400840b1a4b602c2082c4431d5103d65208f8d24b62952073c3b506324e1c87d936c81bf080c98940db85e60e1203ec07d00163dac54440c9906600fa03ed25b153100162dd91bd11a603d490c87bd0e361f1c37a86870cde153c92d810904de098c00286c90a2a15e492e830122aa223c07390ed00c206bc24b84c70bca0374a43837b01f601f4567865917b101f604d839d00fa002c29f81f5024a192c52d407d81360e7436e853f024a1ec480b8a5a800b1f1c2a7868504c6042492d809b01ea1ef434385bb0dea1f1c38d921911a646f4087904b02be06bc06e8107290e06e43e189d1000a1e0c226839d202600bc00d80a90446044c03e89ab0ede2772002c78304c616ec08780f50f7a1a1c8de86f5209606bc38d94870f8619ac26a840124b6026c4e880dd01f6041c06f84b504de04243e3854f0c36172422690ff1b7e0b5400d93a9054e43b41bc90c70a7e116c06d8005019239146f98e271c4213740d081048193136c06489f711f9001672180051be9043e92d87c7022204542c382630a3a03d48de83e3290e1a7408741158222098c25a810924b6026c07a87bd0d0e16ec3e3871b237a172408a885501ba521c3e180fb13a2161c71e8ccd1c72116c4fb9520822b143492d809b11a6098c2dd80f50f8e153c90c839d0152044c4e88117022a) (ReplayFast.packedGroup 6 0xed41ca9369168202c41358259063222a49d48221161604ac30e40b18d8e19bc33886f9001a17b406d407f821201fc55b81a304ee4d9c06f8b2f01621b1c07e80bb876a43a416280ba81fb01fc55b81090346037c0589367165e1bac07e8005076a43a43798b250b5217dc289859102be224430940fd83fa042403f81a3156e4d9c59782df0bee00148748b250b52144c1958b530b2101fe3a98a2112d2045c4e380fd161601fc363812b2092047453f40fd822e271c3a98a21028229fc07e87531442050453f89691682015457d8145164a0d242fb414596821d4c510814114fe0c3c08b89c70a2a0c9c729811f19b9015695c805482831b2408ec285022f2d0408481a300c223c43ba852f00190426084801500c104265a4806081fb47b405840818bd60202072d53f0029038e04d80e3003a04b45c48979007e071c09a894503b223d2071c09b0f6204b492d8bd115ce267c25881c701361ec409692eb20921dbc1e3840108162a840c6815f073e2d84047936d09664ce437586e909a643a4379887b0289036638d866b000a48942b340cf87fa0472060c0d901e9026606a8584812f2a741018a04805f1624017407ba4260ebc3d28fc700f50226084832a81031b4415d40598b8a1bd2019c5710aca2dd2018c1fd12a5009e096800c803b04b492d8ac4802b496c00e8071002a146c0088553004e033c18f86da804f198401383bd0dea06d421f925f048252cc68440278cc219da00ec661196243a41da82f50de64c544874015802a022404b4015934619843b08939010232c4071841d02e20372008c43f0cc251e40089209085214ac48d93e88023009c33094790ec212b492d80710136004428a85a50602162401940118022198401380710d3e19f492d80150b120e9c07e94a4802b17dc7c680e48023026ca3f802724b61984a3c8761095a007402c80110a2a43c42d2915502ea0e741be84332702045a008c661004e01c43b0925b0d1651e42568451003a050439c801101360164072868b004e1984a3c8761095a01c439c80110d3e414406089d907e6092401889770c3217c47f1816f07150046008800b0492276479f8f491c7e378c8ce8f4509b6361425c801480b3021c8e48099002201641ba88ae803b1984038876128fe076c00e4141a4b6198403885891a3d009ea3f86610136009c0a0839c81cb03942fb417582ea0e720c5d3d1291106263338eba830b274470941838d8e0d8a012c0250a0d05fe01283b281070094041417d804a236a0bcc02520d505de012886c82e70094382416b804a1caa05fc025017d05a6012872282b300943d34123804a1c9208dc025201d043e0539371085e01c446884210b11041e7f88241075903262299218807300e409680c91786068c97c835f176e2b6436f856916e50326096810700c2043c331811b25f203245da87f506be2b52064d2f90dbe026c0648a3f146203d4a068a2681934be436f835f01922b4c5638ac1281a2ae208dc663013623ec5288bbd0246046c0ac80d511ae20042df801d0d4a19f448780fb0fc905665ab8b75265e04a499141238236198c5ab809b0b462dd499789d12645046e5e0866316ae026c528866513d6080c5cb85e90dce2ee4a068b7501aa181420085350d7a1b040db84570919043e096810700c2043c5de811b01aa0d045ab81230d4d04ee5dc934f15b5048e04d8a5105ae0bec4f582030eca264208dcb75013629444198b96821f0d7c08740c98fea0322087c6df25f2026c0878a09158e20cc560410f81361fd407a80c981922e32083c07128fe041c5928aab0fea2c6a083d25b15b601c45dc809b14a215a45ba852b120e03540fe86bd28660caa078ca51001a2e5c54a932f10c502261ae808881c70ed433080710dea1d8417a85c6807300e4071810701c603c415f864281e303c45da8f95171d03c602c910281c700e492d80e301e22a54087816881e3496c078816a81c7496c01c816b01c60e5c4c840e3a4b62f040b58b2502762ef42f48adb11f208140ff811b04b24ff49d2865f0cde00340ac8b57093a038c5ba8235132218cc35e8123023e412454a83b50149048e56d8d3f177218d437140e3804a19d433993e508161a3434792e3098a0f141e58123032a038c80f415984b22f042f481fd0cbe125c4c8815916ea480c54a83b5046a02920acc66b01aa02dc21184d30a7a2ee414a81588237496c08d816a82772f04478800d274a096408dc0f10bfa2a52078c30f01e100e60b5925b02e600e45928adb023604ec47d8b97042220cc5ba413b93d62ee49b389908237496c56d816b177a27ac06f8990807305cc01c816b02fa20bc09d85ef0cde046c56a800b2795046e08d8319076a410c4209143071d04ee0058aab00c24f2c33786d90d9a4df458f4039a4b605ac0bb8039027627ac5de8a9515b6080c0bc4039a4b605ac0bb813b02fa20bc56a88eb152600e45dd417d9f1a277a09dc13b023604ec54a830f02fa4f245ba413b83fa04ec4f58a9515b605e616f8ef9178105de0b58a7328aa496c592806100161bfc2fa8b1e82e705ac92d8173164a01840bb8a73061e25746f48aff207a07f4008914b0cce10bc050927c82ef05e4030417382e605dc0bcc6c7050904ee09d811a82ef05cc0bb8a95132205e4187817d1bd22dd20bec0d5039505e647d81fd041e)) (q (ReplayFast.packedGroup 6 0x17601e801f04a2116c36386c900ba022c5fb8bfd265a0fb45fc84671801022e02e8bfd08e6300202ec08b00ba324408e8ca280bb022c22d81410d8e1b2401e801f00ba41d2045c8bf007a022a055c6c90d8e10d437380aa816702c400f8c210d8a1b24365813318f102c636486cb026902ae3e8884c807b08d436386c5007a328c36486cb01f2011609a8c2a807b007c07082350d761ba436580ab020200f413b804501660d744df8347071202c463c8c5f04fe305c027812708f902c600f86c70d8a1b24365800b01f202c409a8c2081631b1c36286c90d961a4c5ee9443026a3072022c2770162036c02286c70d8a1b243658149183a40940298137188e042c0a68c32808b002c36586c70d8a0114364820317ba1a4c07c80bc81b7007c63c8c5f04f231ba01ec1010156007c07082350d8e1b1436486cb021226fc1a380db008a226c07c80bd007a1d6c60e40bd803e1b243ad8c20807b22d43898799007a120434989d3017a502446140db803e31d40318c7918be3234620803d0566067c0bb8cad236a036c64f845b09b205e2084c0ab003e038463a82350dd21b9c151810918f2317c637811708b6514c06d9161195a462c64f4117803e08d437486e701560a8c0848c7918de0abc0708c5f007a274c3488cad046226fc67341098d8e1b140058d10820302ac00f82568157038411a801f047a31c411e8c89001622fc0f68693015609dc0808109052231f460682b307bd02ae36286c717ba1b2437386cb139202ac63f84d5025d042636586c50d8e01140fe83b50295040611e8c890d261b1400586cb0d8e01140fe86c50dd24da40a540e181c208f45f940e1846a300400586c50d8e007c5f88bfd0d262f7449386cb008a03cc37486e704ae2fac070944304060aac3ef8bfb137e0d1c26c8bf517d20acc0cf812281db002c5ee40e98bfe311a070cbeb0bfe2fda058c01f02ae302c6038279181102b636286c90b09022e00f825080a31f543f3404b8c46003201bcc290c46307a015c2b1125e216a00fc0370d8a1b24058801f00c20384015805109e642d408b8bf6803f014401b802b26ea007c50e402b815a038405880370d8e1adc3628637000e0bec0458bf9192e0924025802a811700dc07080b100c2119c0458bfc815b02c405640e1816203a2028c0b100a202b6121824117e5014607680370d8e1b1437380ad049a01445588007191101460768051006e018436386c501c2001c3ea82fb001a19344f940e181c202b605680b100163002056c0ed016200dc36286e7001a04042ba80ac81db1adc31980ed263d040605880370d8e1b14364810081db1b9c01b80b10d8e1b1436482430476300c6008beb001603b44268101886a05445fb40ed801602c401b8fb317f61b1c36287d122e22fdc5f785ff0cae2f6a058c0b1006e1b9c7d980ed02122132076c6c70d9200dc21a8100816300dc03086c50d9202c464d846d01d902c6364803700c21b14241846f0b0e3262028c03700c21b1c35b86c90d9609dc028804704924cb411d937708aa02c208bc4770b0e2ffa080c03700c21b14364875f0b0e324c23d8ca68163040405887b917f102c6230846f17ed014608b8051011709346424051822e022c028803700c202c45fe8141992e11bc65141178116014413b803700c2012c3e780b1806e018436286c90fa2285a025c0370dce012c0588fb302131f4426640b1849a3204126803700c2119c6444051806e018436386c90dce304c0588c0f086a21342688c1107de11a421d805117c902c601b806108e6305a045c08f006e018436386c90dce022c084802b109a10d408b811d01622fda08ec47b08e62ff208bc6c70d9200dc373808f01160424015884d086a0184362824d18fe11dc2398587194100ae03086c70d921b9c64b84730902323c0158bf88213022c047803700c21b1c36286c90dce328c64d884d086a325423880ed8b0e329a045c03700c21104045807308de514a045c08b01d33004070c24d1911022e047803700c21b1c36486e708c2119c6488bfd005710d41fd802b00a213aa01bc03701c20084644403781c2022c010808708b609041268c69180231bc01b8c1681c3116c36286c90d9603b40708241048e093408481350266307460f8c1b17ce00f4074814d00ea045c3858345204649cc61241098dd21b2437386cb18a630040a980ff826a18ba070c0ed01c22fcc62486e90d921b9c365815302e103863628c890d6e090c00080ff1902188c31b80e081ff1b14364848904e6321a076c6b701fe04746448145021203b430d844f190218dc98f823b048613bc62d8bf3190a0b2c64140ed81fe047436281451912002c08484d708b600340b780010476090c62d8bf302ea0c140ee8c850b9222d40769067028105d636386e90d8a1b2437386cb029205c609a806e82df188c3108c8109e6322a084c0dd20f604220a2c6bb0352069c1a8411d848204720a0c6c5001a1b1c36585090d1618f4022889b10662e9a08ec3d901fe1aec83e90cf06ad045e36286c90d9631040998c1882131aec163834e81fb510c19540db994630040309453215211d464a40b189023242056cbed17f21894601407f86320ed40c54061a4b604b40568969292204240d18a7f00fe271c1ca93691682096403093a50019018608481a314fe018403f89c70966) (ReplayFast.packedGroup 6 0x3c92d8bc2801f04b4007925b1771003e096800f007214041da801f004a071c499802ba7b61bca012c0390a02009200fc0390a020ed41ca87d7003e071c012d3bf0ba9007e1b08990801f000c92d8ada801700043ce400386be04b46af8003178622c40018bc3152a002ca3f8bbc801727ac04d91ed14a1000e00088fb0072000c181807a80074af43378003001647d45dc400b800223ec18140038c8a193c00640018d921b2c09a802b0016000400f86c50d921b9c35180031566032ca84854f02da176c6b48079001e1b1c24684f101ba01240a48cad007631e2007c02b00160004243931f003e1b9c35080030d8a1b24559888b00a209140988c888017002c000802b0d6e009400782450c650096000801f0dce1a8c03080030d8e1b1498f800719361194651400b80c2000c0058c8108d63222005c061000602ac63f84771911000e000801f0dce1a84001800100561b1c35b86c50d92002c0128ca724e2321c61682450c660522012c02b006e092c0124037800200ac244931f0d8e1ba436286c90dce32240a4927100dd009601584890916116c0008037004a32b201bc0010056122498f848b003e1b1c36286c9029209149388051019630743938c26804b00ac64d8c9518be09140358c6880171b143648587000200ac36386b70d8a002a001c00100561b1c35b86c5006e000c01e800b994e001c3198245190d000e000801f0dce1a8401b800119521b14653800b000600dc0128c51035600ac07d86c5194e008403986c709e20374023804980021adca504025800200dc654801f18ee329c347845b187e019415a802b032601242438c931942137c0be84bd004a3052024cca7000232a4362800b99324c7c005403780060004015801f0dce00dc350931f0092116c24580ad0b921764031805d00ce1a3c025805b1895019e00f86c518e6002e005861f0019012e02e802b009630dc61d8c3d048a02d461a404b8d8a1b1c0a4800b0096003430f8c8e80c7000400f8cad188231e46518c9b18a601940c982b50dfa03cc26d879902d50176000802b003e31ec6528c431916315464e80f309b6064c1228d0518d5016e0158c4f189a312426d83e70c3e092c074865080970ad436486cb01de064c0bf813518510126000931f003e1b9c350802b0d8e1b143648061000e32b46208c791946326c15a84df00ca1a44079845d192a10d47d384b518a6064c2c08172806f00ac36286c90912161a007c0ab00c2000400f86e70d461b1c36286c9000e45846568c7919463254266869100cd000e3788001805600041258003025a1b1436486cb13a1000e02d812d000200ac00f86c70d8a1b9c0018245001e31dc62e8ca7006e121c3538ca119261a4c2ff8bdc806f319c65386b70d8a326431b804a801f000c00080370d9600ac36494f9021a016c9388245003e1224245800f192a31e462f8ca318d231046228c9b009203cc15881e307ce136c433400f8d921b142c28001000600ac02d80370d9249c402e800f0bbd00de0158001048a016c09686b70dd21b14373862f185a12242458729006e0032001c6c90d9604d4373801f0dd2018c15586c50d92000c72f40638d8a04b436386c900c601d4041808b183a17fc185408b8056153c02d86c50d921b2c0699271001e17740b640838056153c02d86e90d921b9c365862f01a649c4629814f1881018e2a7805b0dd21b1436486e70d96018c31780d304e501d6015854f00b61b243658c2701a649c4625814f1871018e0158001048a153c02d812d003e1b1c35b86c50d921b9c36584870d4e18dc08a800d0bc6034c01b4003803e3074610827f0005016e030812d000200ac00f86c70dd21b1436486e70d96092c91982ab13a202c402d8c1d184209fc12280630c5e0ec450640638dce007c37482ab0d8e1b143178c1d1842309c00185ff04fe27d202ec02b1f4e00ac0dc8073003e1b1c35b86c50dce12243538729008f05240ae400f800200ac35d86ef2129000636286c90002161464386c50d9205b2000c02b0d8e1b24642800100c23224239846718fe544464040019912007c6388c85007a172401586c70d8a1a4c00784890916320463f80b5000208fc62d85ff01d9003e010802b0d76178c2ed80fb0ad6003c169834e808b04b45b8402b805600f600f953280771a44651402b8d921b2c01d8045005600ec36386c50292328a015c03d00763194045805d0166186c058802b185500ee023808b00ba02cc01e86e90d921b9c365869300c6186c63480ff005700ec01540638166011c3488693017a007c0458c7500ba00f437486c90dce1b2c6348cad00c61c2c03a803b01fd018e158806301c232ac26e808302b232340d083451881038681186ef210a31bc1678d4e81b704b45744047803e00f4128803d008e31a436486cb001654dc09a8c1e808f007c0458c7500ba02cc158804705ca099c3b4404781660ac405e86c50d960464045805d0d8e1b2435c8277008e15cc06d802100162e2c0aa95371856502405a8c2901c2194c693822a81c3186c310887f1861036e36386cb04ee15cc02386c5023207f437486c90dce1ae406d9007170224440aa81290c5d036e36286cb02321b1c5ee80db005600ec95840db8d8e1b148b58bdc817b007c01e82548117022c0588be68117022c0969536811702cc5fe86931801))) (q (q (ReplayFast.packedGroup 6 0x3c60968b5481df04b455e40ed825a2d8a074c12d16b1039e09688ba81c704b44b640e1825a265a06ec12d1341034e096893681a304b450740cb825a2812061c12d147902f609689dc817704b44fe40b9825a27c205bc12d136902d60968816816704b45e940b1825a2a02056c12d135d02ae0968aa2814b04b454240a1825a217a04fc12d12a90276096894c813304b44f34095825a26aa045c12d12910226096898a80cf04b44be4055825a015457389250c05015602a8319076a019c91f8a6d00ce022402a83b5063235841c34067825a02245f1899f00ce2f449b389fa811304b402a83b5124a1bcc37a93fb05ea011c02dc61700b5019e02a8067008e04b402a83b500ce4fec16289250c2e0002033c12d000a000c04d87b100aa2ec4289899f076a1bcc37a85a906322f8c02489fb00020b7c06f86eb0b2201ac0af838f1122096429c4049876a1bcc1628005063248fc03380a51f1201246a74055825a022c0968aa101361ec402a84b1209101560968089133e071c550809b0f6200445f180950b52206402a8b60812b04b44cf92110dc50226096808901172f44096800500062ec4289812d133e00140018aa102ca026c3d8830f06e50226096899f00d60efc2e480e3038e2e440968bb11542267c37a85a90ba6153c2ac8061027a097c0014085860a0bc41e18d4e810714540014039863200e2007c00f0129016610c805901b901ee8aa800280f3167c0014075a4ba000a039c2db299101b63d889ab01ea28145318949145a03ac08c92f109fe13140fe84011986044a035c09b14b6266c092806d0136296c4cd812500d62b840df807280d7266c04d8a5b024a01ac4658a9c80e70f1c1cf8187031a057c17e924113e901be335803a80db412454e406ba092026c52d4069825a2e2a033c395076d019692d812d15a1018e00280028003000405d405d8002096a02dc00101cd014e000830880a30004224404f80020a22025c00111b101260008378808f00049ae403d8002486a01dc0010dd900e600086c2806f026c3ad8184806703d44a48a05297e292a004c12d00110096525812513150026000803708460094a4186df013602dc116897b001200e41ce90d10dbe026c0194039804a13dc0008423295e455401294830136013c029809d24ba26a412d85c520aa08d41ab83bb05cd002604d8423004a520c11680b708621b7c00184d5011e00ec004803880774b9c84b40378002009489880368013108c26a809f0132002201bc1f30dbe00dc001809b08460094a41822d08621354047803901a2425a01cc97b007200ec73281f5010900ee4f8842b13cd00e656893ff15bd00de36f809b08460094a41822d22ca01b42bc897b006700ec36f91650af2108c8aa811f0a9e145401b803315d20bf4042403793e226d4467893680671b7ca018e6515c237ac388402581361b7c333866b0cc607cc09680250066472411680370dd600e401dc9ab01ea0464a028a0e8073026c8e4822d0a2a047c01c8319079e4d4c0af9403136a202c49b4039823e4124551807d14d650144d7403793ea2f745e58ae126ce266a019c025023e026c36f812d0cce00cc52d8bdb064e41243588d63153900ce09686df004a047c04d866b03e6198c3338033013600dc3a4803b007203d201dc3272092080c35889fb1ac626ba01cc0030dd6026c52589ab0f6241342f488071ac6283c502919106d601a201bc6eb01360cac4d587b1107a17a44038d63141e298c7be403381fa0462012c66b0dbe07cc09684230a7a455404c402380024cf40f8401f8c8a018200bc2352911003e38b8168801b13f403040038072000492d8025003e049401b803b177a00f40018b57001a4d748248a94801b101c5e1864b242a2f02001c03724b600cc0018b9700762ef40128adb037e116c04d80171786192c5e080490046003c0068047088619c47b887030d11003e92d8037007a23ec06c800e8093496c01b803b177a005c5e1864b013600cc2188003172e009456d81bf08b633f40248455008d012638d800e808f04140064017807a19ac007803321e2005c09f403da4b600dc01d8bbd004a007c09292b113d500ee012801f024a37ac000800324b600dc0128adb037e007c092803300762d5c8248a95031a02444f58669226100ee217866724fa452c25480a0806f15dc44c800e803f026c00785c924b6007c5284033a4b6026c0ad809b051e496c22d812d0172247c5ba4025801e172492d8991003f0b442bb86da801f496c001800f025a2b6a007c00f025a2ee2007c00f003e04b44c8809b14a2000c5a489eb006604ea00fc12d013629444c88003001e1a2c5de813b0dc60acc00f8b7502564c6c07b401f813604b44c88003177a04ec00f8a9514a2003c01289eb00670494044402593221b8c1cf8395200600e417c800d0f0e2d5a00fc09b003e294401c85710d09007ea2a903d001e04b44c8801f177a080c4f58665061e00e4a08800d0c8200945cb86d117824854662916c804b2dd40198918803f0da404d800f277a00345e085eb01e200465a48010801f003c92d812d1785003e007801f000600e41a68950803f003c00f803924b626442b8937e803f071c01c8501003e009498b85d6804b14040e380250bad003e007809b01ea263409280c2804b15645cb401f8a0215c42eb400f825a) (ReplayFast.packedGroup 6 0x26c0438cf907c207840dc803d016a031682480ad0162487404e40b5811603ac0c6409787860bc418283af1a9d021e043809b24b604da049c087011b026c09b408786ce026c043811d0c05021e1b38125022a180a03fc5e90c0a485402b814880ef02cc7c0810480e7020c29b407181fa030c8fe808a8033022c0df801100320462019c66f11c100660028e650129001600c80d10116001437a839f058500160088119002603cc04580050196006406885a9005203d403181651fd603f200cc01301e6004408c80050066018c07a80192426010604185a923e6153c2cc853529de013200cc0f32426018c07a8011023216a400c40338026022c00280cb02ca03cc3d891c701f9004e0258071011603d406880fd006616a4810801300120162019c04100e2022c01980030a1a020c0618013291500ce002803280e30014065808b00c6012c06880fd0a261f2c2d486f5073e17ea020c4b5000a012c02080f500c60b140294041800a032c00881190116057c13b811701a2371c0e3911f008205549a7807307460b8482c84f90baa16b407e40618a02018202ec56100c1016e221806080b3156403040578c960182029c58b02f5000e2d08002809b169400140478022353a021d25b021d00d600880d6805f00444cc401591661092002c39500de0154079800501ea0054001849f1f0203f200ac02f000a03d400a806b01e6004408c803502821eaa01ac0350cde4afc008800501ea03cc08c851501a2022c25f91410f5500d602a801500d6405c017c011023203cc00280f5005e004c46580d1097e022a017c0f300aa127c0018497000a03d400881190602022c46585a901a200a60e38818800b03cc02a80050006127c00a806b10420154079800500061bc430a80fc802b053c33480f30022046402a83950052030c10b802f01ea13fc9d2825908120aa402b808f002900be008811900aa00b633880050b6e000a014c6692581003e014866f257a00a408c80550cea19cc13b814b019603d425a811701a20b7c1408283008646449b38e6507460734007402984ee052c02a8119019603d49fe806b005250d40138213234e16a4030890d1ffd00a69fe806b00120184280869526e24e8a010c4ff01e5006e9b880268033004c8f94015833652bc0354011a4b600540088003008e0084013805501ca01aca9f801b005202b49f986b30f6a006467785b68053011c072806b2a7e005401487b5003100a6038805501ca01aca9f801b0022000c8f680b9093e3e04097401b8022000c04d953f008e052c072805500d6008401385eb002a196c88e866f093e013400c401581ca496c17d8015003601ac02a809b008e01c407e80c30026052c96f8d010031006e023806b0136006c05680a5013a025c6f3401ba3da02f490180d28033026c4e580b123da03ca00ac2fb002a011c92d80190042014c04d801100e20934188839b01aa01dc01a841b0a61005692d802100e20054008802101aa1f9419e90de802b00bc03040118fee00548e4802d018a00444d68047002a008402987b50a2a1fdc04d95070036017440440158fee0054014802d018a26b435280150cc2008492d8047005200b4331805929ea54f443f405980e2016421a85850042044202cc585091a117c030402d8fee24e402c40298cc21994023925b0033026c03580b5014247b408e40158fee1a9c00a80190b8a26b200cc7f70d4e00540b186f4802b2cec00a86a70d3e1fdc0108019005a021c046845909a210f419d8243005252048fb86c10dde0832023c04719620ed487486f327f60bd402d402388024d6a010c5f324b60b5c801839f00420ebc1e2810880430084064880f1359008606492190042008c2e189ac8047008406489ad283a4864a0893df0cca400ca4f806105ae0e7c2d48071013613c40b38305020e000c02a815700d6127c0a8932b272213ec02280fd0132008c1018ec4804319f434f802101361994330810700aa01ac09191da80e31b5ca9f925b00e201ac03f809b01e6272c04991ed0161024ea9f89390daa0fe43c2824124cd01fe002800324b6015424f807f027e0dbc92d80050006015424f8071104201aa03fc0050006496c038806b00fe19bc434805480ff496c038806b000a000c25a809b0d3e199402a85e900fe20042d48f990a1a1acc28980932682026203fc69f24b601c40358061080e1bc42d486f3096a001425787ef0006015424f86650dd601fc79a90b51e72018492d866500e201ac04d83b5134e0564221802680ff496c02a8005000601c4035809b00fe42440acc0fd020247b404c4157878a03ba0aac3c701a1014e28c805282a303fc84880e8829f23c4013412d825a544a036c12d00d901ae096806a806704b40194037825a00da012c12d0049025e0968096818304b406040eb825a03aa02fc12d00bd024e0968092820704b408140d5825a03520a6c12d12f5052e0968a62829304b4a214145825a123a0a0c12d2a6104fe096932e827b04b46c4413b825a23a209bc12d13a104ce096853e826304b40fa412f825a1cca093c12d04c9048e0968748823b04b441e4117825a20da08ac12d0fc5044e0968810821b04b4482410b825a249a084c12d110904160968bb2820304b454840ff825a2e7a07ec12d149503ee0968a6a81f304b456f40f7825a2d2a079c12d1459)) (q (ReplayFast.packedGroup 6 0x16c2a6400d809200cc035400b800200ec33380a88007026c0018070800b026c006804900d5000e002803d013604dc0018001002a002c04480651086026200ac09b026e000c00a9049014900564a38100800b0014094816d123d00160228003906600142c28003013600fc09b8135028a019c8248e131ffa02949cb81d8800b00f404d8137000600143708067003a212c05e40058002002c824802a80071d7c2ab8001011a4124052800b017a0cac101801500d5000600185c9004200040b680188003000400185c90042026c0168369002203cc0618005281a01b40354019804200640338003005200042e4802d006e47cca0585a90dea0e7c0a14019800600a400085c9004200b401b84ff061e1544287940d1cf601ac05786f10dea19bc1cf8055003246c4069403781ee033c06a86e08033000c27f8669003200041cc83690d320b5c9a382cd28aa0a8a016c0010136008402280fd24060222010c00300020da4008802101e20414044802d020602648908497016a0102016cd5f0031008600185c90022026c2ae802d00424b34045402d805a026c00080030aba17241b48011006e047c09884ff14ea47cca05807300f616a40a981470b12122c03a90ff19d100de82480008033011c001802d003200dc00080532092047c02684ff00ca44dc2a7853d080200e2029c047000600dc016809b009a03f2023c003005a006401b80010136020c023849700f216a48f9854f00e6047c2ae904901f9011e00c8003005a00dc04d8001010613fc3d5840100f614d408f854f226e4124068401980020064187809b026e0c9a01cd3ed00a900de00185c90136000400880ed02320c3c19281fd006e01a40828b7b25be3f6c035840126c601540408026806f00dc001809b00220464000830f064e047c06d8073007216a46754039806e026c008811900020c3c193811f00f6020c03a807902be4e0c8db84ef0ded00de00185c900ed000e00180298022026c0008119002f04c48244003800601540008017005201ac0168063093e405c33786f10b5242442c98165011100b604d80f3005a0002014c001013600a4079802da922038a014c055005a053a00bc09b01ea00040609048800701540008003002e03a407c80b905be098455a80e0802f000402a8063002e272c04c8513110e034a00bc01700c601540008261208e51d41cf93c51f26197407380ef09420e8443b8e6529ba40e200bc09b01a2018c02a80f3093e00041b4814b012a19748fd9190800700a400b803d00aa000405c809b01ea0c3c82491bf023e057c09680831d6e000a014c03d017203a402a849f000209848e68f930d5e19bc1b740178002026c035803d01ea47b405c400d8022026c02980d0800300041fc800c8003003400080170106004418c83b500721bcc9fd88910fba51ea00bc00100c60d740ec814d02da161401b40018052000400b800d01a6038c04480550a26127c84893b50b52027c90891908053000400880dc8003005c006801100fa0ed4000810b017603b408280db0a261bd42d4804705ba0b642c881610b1e12640144047801a0ed400880010dea16a400b81050a2602ec07683190b22028c55a4001801a0ed400b86f50b5200044e58085013100a605f905707520b0a000c00100fa006604d801901a1000600683b50dea16a418c807d000203c40778feb02be0e3c7328259030221da000c00d076a00a437a85a90022000437586f3058a32c403e804700ca02168488054808f0b7c06f8765016601ac0fe80c7251e011a014c029001a0ed403e809b002e004407480f9017203d408680ff01220b7c2898283078a1d9412c81e5057208040909339012e057c0dd8084805301f400b85c9013a01dc01482df016a03ba014c0b7139600a404c4077802203b40438076813b01f42e480170022031404e84ff0162049a04ec01700fa1724062809d020629e40c0904c818b004406d813b0795027603e8017013a272c058d36701dd027604384c08033026c00c40858386126c2ca407d801a005c066400d802e004405580b1015a0214006807d013a02d60439364801b026c06580b1002e02b400880ab007a03ec8c8839f1cca04040dc800d11ae00ae41980a4801b003401540858136032c00b80b10022018c05580ad00fa0274186840126ce03ec05a80c506ba0ebc0dc808507c102d608f807b01690106041804100f1005e00b80b11abe004402a80fb01ae01f405584ff07823fb206bc0110156018c24f842d004e23c403590170cde1bc430a8100809b157453a4017872a4da41da8269008e0ed41ca8016800701349e3800281ab03dc09580e280c302ec03080b8801f0044101800e8193179c3029077029102a68f6806a812747b405d4053806603cc08c809505be014c9db80f480a7018c8e78054806702541b4800f007a03441b48095001e018c07e8513012a0da40078063006616a43e5808a80670464019825d00a90126024802726e202541b4800f0092009c054814b0e420e742f6866700c60da404982c50116060c02981651bf901261b4811900aa052c9d2400180920002057c0e10b5202bc2e840298b5600a205ac09d02560292010c02101e902ce3378439004e16dc02a409781f23994059402180420462043c49f00a900f61ae8097007a0ebc0f091dd0c0500f61af8097075e) (q (ReplayFast.packedGroup 4 0x3e16f8007000610bc33384d3011e00c4143400b837e39944258118800f000401080070136004c00e800700d6026c00080210026002c00180270da2003c008809b002d003e1878cda800f004400180010012002c0038021004e003c080805b0da201ac2f38627001a03ec000866f00de04cc0df8c62804301ac0058011000600040048007001e0014010855f01590086035809b0022003c0058027000a0084368830f0bce000c0648cc50d69008608294c10131002e007800b0202026c07e801d804a4122005c09b001a003c001800100120044035805d0016004c00e814d03b21624756813d00ae005a00ec00100de04cc092904901420362005c005013600341ce8003000200240088019001604f42af40058002004404d800d000a032a00cc095015a017c824400f801e00d418c83b500a200ba007c319046a0ed41ab8a6d08961bcc448804e801b000c04d801d00220004004804b00aa4dc4035800d007a215c885807f05e6008a006c0110002000c025809b001201ac007813d00ae024c006400f80d6026c000804b002200840a4803d001e000c000804b0132002405c8059002201840898055077e034c2eb80190d3607140de8673056a046a010c06b23b6015200ec139007a000c00080090b1215fc053835d147500660308694802b) (ReplayFast.packedGroup 3 0x125b000e000c25480008007026c003800d00060014032800b01de002400780db002201549b880270da2016c33885eb0c4d003e003800d000a002c00780ee801712d40004005800200140038003010638a4004858900c60016000800700064dc400280130016000c04c80070012009c36880a70a9e4f0400a4013800e003e02180028017003c00580dc801f001c0018011001e07f43d48027279a0152008c0030012001c00f801a801f0b7c0038003050e023c0c4400580320004002800f061e001c001832712e240f2007c101002200040559191073e003c24b93bf1efd)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32654 : (runProg 6 (evenMask 217) (s32654,get4 s32654 0) p32654).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1.H1 := by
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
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
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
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
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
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
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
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
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4277 := (m.poolC true [25, 42] [2] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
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
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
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
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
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
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h30 h46 h54 h58 h61 h64 h76 h78 h84 h91 h104 h107 h110 h116 h117 h127 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u27 := (R u91 Z1341 91)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u127 (R u121 (R u91 Z3057 91) 121) 127)
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u63 := (R u127 Z3211 127)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3433 u208 208)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s32654 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4227,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z881,(R Z5331 u107 107),Z881,Z881⟩,⟨Z1712,(R Z6022 u116 116),Z1712,Z1712⟩,⟨(R (R (R Z2581 u54 54) u58 58) u178 178),Z7061,(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R (R Z2581 u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4462,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),Z5540,(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨Z1837,(R Z6542 u28 28),Z1837,Z1837⟩,⟨(R u127 Z2859 127),(R Z7356 u28 28),(R u127 Z2859 127),(R u127 Z2859 127)⟩⟩,⟨⟨(R Z386 u104 104),(R Z4659 u117 117),(R Z386 u104 104),(R Z386 u104 104)⟩,⟨Z1224,Z5665,Z1224,Z1224⟩,⟨Z2047,Z6772,Z2047,Z2047⟩,⟨Z3321,(R Z7646 u28 28),Z3321,Z3321⟩⟩,⟨⟨Z654,(R (R Z5022 u78 78) u107 107),Z654,Z654⟩,⟨Z1485,Z5776,Z1485,Z1485⟩,⟨(R Z2289 u107 107),Z6889,(R Z2289 u107 107),(R Z2289 u107 107)⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z24 65),Z4276,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z909,Z5361,Z909,Z909⟩,⟨Z1746,Z6126,Z1746,Z1746⟩,⟨Z2620,Z7100,Z2620,Z2620⟩⟩,⟨⟨(R Z294 u78 78),Z4502,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1123,(R Z5582 u117 117),Z1123,Z1123⟩,⟨Z1885,(R Z6674 u104 104),Z1885,Z1885⟩,⟨(R (R Z2926 u116 116) u128 128),(R Z7449 u28 28),(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩⟩,⟨⟨Z446,(R Z4712 u117 117),Z446,Z446⟩,⟨(R u121 Z1280 121),(R Z5683 u117 117),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2136,Z6815,Z2136,Z2136⟩,⟨Z3382,Z7705,Z3382,Z3382⟩⟩,⟨⟨(R u7 Z723 7),(R Z5054 u78 78),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1555,(R Z5802 u107 107),Z1555,Z1555⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z6922 u28 28),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3795⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4372,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z1001 84),(R Z5383 u107 107),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1765,(R Z6226 u116 116),Z1765,Z1765⟩,⟨Z2669,(R Z7143 u116 116),Z2669,Z2669⟩⟩,⟨⟨(R u71 Z318 71),(R Z4556 u107 107),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1149 7),Z5609,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R (R Z1948 u46 46) u54 54) u166 166),(R Z6726 u104 104),(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z1948 u46 46) u54 54) u166 166)⟩,⟨(R u121 Z2963 121),(R Z7527 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z519 u27 27),(R Z4946 u78 78),(R Z519 u27 27),(R Z519 u27 27)⟩,⟨(R u91 Z1369 91),(R Z5703 u117 117),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨Z2194,(R Z6841 u28 28),Z2194,Z2194⟩,⟨Z3449,(R Z7753 u28 28),Z3449,Z3449⟩⟩,⟨⟨(R u12 Z771 12),Z5253,(R u12 Z771 12),(R u12 Z771 12)⟩,⟨Z1614,(R Z5833 u117 117),Z1614,Z1614⟩,⟨(R u127 Z2437 127),Z6971,(R u127 Z2437 127),(R u127 Z2437 127)⟩,(R Z4068 u78 78)⟩⟩,⟨⟨⟨Z88,Z4422,Z88,Z88⟩,⟨Z1032,Z5410,Z1032,Z1032⟩,⟨Z1821,(R Z6410 u28 28),Z1821,Z1821⟩,⟨(R u126 Z2809 126),(R Z7267 u104 104),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4610 u107 107),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1202,Z5641,Z1202,Z1202⟩,⟨(R u7 Z1990 7),Z6755,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R (R Z3119 u116 116) u123 123) u128 128),(R Z7593 u28 28),(R (R (R Z3119 u116 116) u123 123) u128 128),(R (R (R Z3119 u116 116) u123 123) u128 128)⟩⟩,⟨⟨Z603,(R Z4996 u78 78),Z603,Z603⟩,⟨(R u91 (R u84 Z1429 84) 91),(R Z5748 u117 117),(R u91 (R u84 Z1429 84) 91),(R u91 (R u84 Z1429 84) 91)⟩,⟨(R u12 Z2251 12),(R Z6864 u104 104),(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3521,(R (R Z7810 u104 104) u116 116),Z3521,Z3521⟩⟩,⟨⟨Z811,(R Z5278 u107 107),Z811,Z811⟩,⟨(R Z1657 u128 128),Z5866,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R (R Z2505 u104 104) u128 128),(R Z6997 u28 28),(R (R Z2505 u104 104) u128 128),(R (R Z2505 u104 104) u128 128)⟩,(R Z4115 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z4239 u117 117),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z888 u20 20),Z5344,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1726,Z6054,Z1726,Z1726⟩,⟨Z2592,(R Z7066 u116 116),Z2592,Z2592⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4476,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1103,(R Z5552 u107 107),Z1103,Z1103⟩,⟨Z1853,(R (R Z6562 u28 28) u116 116),Z1853,Z1853⟩,⟨(R Z2874 u117 117),Z7377,(R Z2874 u117 117),(R Z2874 u117 117)⟩⟩,⟨⟨(R u1 Z398 1),Z4668,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1228,Z5669,Z1228,Z1228⟩,⟨Z2055,Z6786,Z2055,Z2055⟩,⟨Z3328,Z7667,Z3328,Z3328⟩⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),(R (R Z5026 u78 78) u107 107),(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨(R Z1496 u125 125),(R Z5784 u117 117),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R (R Z2293 u76 76) u107 107),Z6893,(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4291,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z941 u20 20) u27 27),Z5368,(R (R Z941 u20 20) u27 27),(R (R Z941 u20 20) u27 27)⟩,⟨Z1752,Z6142,Z1752,Z1752⟩,⟨Z2651,Z7112,Z2651,Z2651⟩⟩,⟨⟨(R Z298 u78 78),Z4508,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1127,(R Z5589 u107 107),Z1127,Z1127⟩,⟨Z1902,Z6698,Z1902,Z1902⟩,⟨(R u57 Z2939 57),(R Z7472 u116 116),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u12 Z456 12),Z4722,(R u12 Z456 12),(R u12 Z456 12)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z5688,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),Z6820,(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,⟨Z3388,Z7722,Z3388,Z3388⟩⟩,⟨⟨(R u71 Z739 71),Z5203,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R (R Z1579 u27 27) u63 63),(R (R Z5807 u107 107) u117 117),(R (R Z1579 u27 27) u63 63),(R (R Z1579 u27 27) u63 63)⟩,⟨Z2401,Z6931,Z2401,Z2401⟩,Z3821⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4384,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z1008 84),(R Z5387 u107 107),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1790,(R Z6310 u28 28),Z1790,Z1790⟩,⟨Z2677,(R Z7158 u104 104),Z2677,Z2677⟩⟩,⟨⟨(R u71 Z322 71),Z4580,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1165 71),(R Z5619 u107 107),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z1957,Z6731,Z1957,Z1957⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7567,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u12 Z548 12),(R Z4950 u78 78),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R u91 Z1378 91),Z5714,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2204,(R Z6845 u28 28),Z2204,Z2204⟩,⟨Z3473,(R (R (R Z7761 u28 28) u104 104) u116 116),Z3473,Z3473⟩⟩,⟨⟨(R u12 Z775 12),Z5258,(R u12 Z775 12),(R u12 Z775 12)⟩,⟨(R (R (R Z1630 u30 30) u64 64) u160 160),Z5840,(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R (R Z1630 u30 30) u64 64) u160 160)⟩,⟨Z2454,Z6976,Z2454,Z2454⟩,(R Z4076 u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4430,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1051,(R Z5512 u107 107),Z1051,Z1051⟩,⟨Z1825,(R Z6442 u116 116),Z1825,Z1825⟩,⟨(R u126 Z2816 126),Z7295,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u7 Z339 7),Z4624,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1208 u20 20),Z5650,(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨(R u7 Z1996 7),(R Z6759 u104 104),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 Z3206 126),Z7605,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z621,(R Z5000 u78 78),Z621,Z621⟩,⟨Z1447,(R Z5755 u107 107),Z1447,Z1447⟩,⟨(R u12 Z2255 12),Z6868,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3547,(R Z7823 u104 104),Z3547,Z3547⟩⟩,⟨⟨(R u1 Z821 1),Z5287,(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R u1 Z1666 1),Z5962,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u57 Z2512 57),Z7016,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z4200⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4245,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z897,Z5352,Z897,Z897⟩,⟨Z1734,Z6074,Z1734,Z1734⟩,⟨(R Z2607 u116 116),Z7076,(R Z2607 u116 116),(R Z2607 u116 116)⟩⟩,⟨⟨Z267,Z4486,Z267,Z267⟩,⟨Z1108,(R Z5557 u107 107),Z1108,Z1108⟩,⟨(R Z1868 u116 116),(R Z6610 u104 104),(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨Z2888,(R Z7413 u28 28),Z2888,Z2888⟩⟩,⟨⟨(R u65 Z422 65),Z4684,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u57 Z1245 57),(R Z5674 u107 107),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u57 Z2089 57),Z6794,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3357,(R Z7673 u104 104),Z3357,Z3357⟩⟩,⟨⟨(R u7 Z707 7),(R Z5034 u78 78),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u126 Z1530 126),(R Z5791 u107 107),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),Z6897,(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,Z3690⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4300 u117 117),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u91 (R u84 Z948 84) 91),Z5374,(R u91 (R u84 Z948 84) 91),(R u91 (R u84 Z948 84) 91)⟩,⟨Z1757,Z6166,Z1757,Z1757⟩,⟨(R (R Z2660 u116 116) u123 123),(R Z7126 u116 116),(R (R Z2660 u116 116) u123 123),(R (R Z2660 u116 116) u123 123)⟩⟩,⟨⟨(R u7 Z306 7),Z4531,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1135 7),Z5593,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z1922 u117 117),Z6715,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u57 Z2946 57),(R Z7502 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R (R Z487 u76 76) u78 78),(R (R Z4928 u78 78) u107 107),(R (R Z487 u76 76) u78 78),(R (R Z487 u76 76) u78 78)⟩,⟨Z1328,Z5693,Z1328,Z1328⟩,⟨Z2171,Z6826,Z2171,Z2171⟩,⟨Z3427,(R Z7737 u28 28),Z3427,Z3427⟩⟩,⟨⟨(R u71 Z746 71),Z5235,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u127 Z1588 127),(R (R Z5812 u107 107) u117 117),(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨Z2423,Z6940,Z2423,Z2423⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4400,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R u84 Z1019 84) u116 116),Z5395,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R Z1813 u107 107),Z6334,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R Z2689 u20 20),(R Z7192 u28 28),(R Z2689 u20 20),(R Z2689 u20 20)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4592 u107 107),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1172 71),(R Z5623 u107 107),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R Z1974 u104 104) u110 110),(R Z6743 u104 104),(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,⟨(R u57 Z3032 57),Z7577,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u12 Z555 12),(R Z4983 u78 78),(R u12 Z555 12),(R u12 Z555 12)⟩,⟨(R (R u91 Z1390 91) u123 123),(R Z5720 u107 107),(R (R u91 Z1390 91) u123 123),(R (R u91 Z1390 91) u123 123)⟩,⟨Z2243,Z6850,Z2243,Z2243⟩,⟨Z3498,(R (R Z7766 u28 28) u116 116),Z3498,Z3498⟩⟩,⟨⟨Z794,Z5263,Z794,Z794⟩,⟨Z1638,(R Z5848 u117 117),Z1638,Z1638⟩,⟨(R (R (R Z2475 u46 46) u64 64) u176 176),(R Z6980 u116 116),(R (R (R Z2475 u46 46) u64 64) u176 176),(R (R (R Z2475 u46 46) u64 64) u176 176)⟩,(R Z4092 u78 78)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4447,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1073 u117 117),(R Z5523 u107 107),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨Z1829,(R Z6494 u28 28),Z1829,Z1829⟩,⟨Z2826,(R Z7322 u28 28),Z2826,Z2826⟩⟩,⟨⟨(R u7 Z343 7),Z4631,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u84 Z1213 84),Z5656,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u71 Z2021 71),Z6764,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128),(R Z7633 u28 28),(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128),(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128)⟩⟩,⟨⟨Z638,(R Z5013 u78 78),Z638,Z638⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),(R Z5759 u107 107),(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨Z2259,(R (R Z6876 u104 104) u116 116),Z2259,Z2259⟩,⟨Z3610,(R Z7832 u116 116),Z3610,Z3610⟩⟩,⟨⟨(R u65 Z845 65),Z5296,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1694 65),Z5986,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2542 121),(R Z7043 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z4208⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4262,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z904 84),Z5356,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1739,Z6102,Z1739,Z1739⟩,⟨(R Z2612 u116 116),Z7083,(R Z2612 u116 116),(R Z2612 u116 116)⟩⟩,⟨⟨Z271,Z4494,Z271,Z271⟩,⟨Z1114,Z5570,Z1114,Z1114⟩,⟨Z1873,Z6638,Z1873,Z1873⟩,⟨(R (R (R Z2902 u54 54) u64 64) u184 184),Z7428,(R (R (R Z2902 u54 54) u64 64) u184 184),(R (R (R Z2902 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4696 u117 117),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z5678 u107 107),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R u121 Z2119 121),Z6806,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3375,(R Z7693 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R u7 Z716 7),(R Z5044 u78 78),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u126 Z1541 126),(R Z5796 u107 107),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2334,Z6902,Z2334,Z2334⟩,Z3696⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4306,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u91 Z961 91),(R Z5378 u117 117),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1761,Z6202,Z1761,Z1761⟩,⟨(R (R Z2664 u116 116) u123 123),(R (R Z7132 u28 28) u104 104),(R (R Z2664 u116 116) u123 123),(R (R Z2664 u116 116) u123 123)⟩⟩,⟨⟨(R u7 Z314 7),Z4544,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1143 7),Z5600,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1928,Z6720,Z1928,Z1928⟩,⟨(R u121 Z2952 121),(R Z7510 u116 116),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R Z491 u78 78),(R Z4940 u78 78),(R Z491 u78 78),(R Z491 u78 78)⟩,⟨Z1338,(R Z5698 u117 117),Z1338,Z1338⟩,⟨Z2186,Z6832,Z2186,Z2186⟩,⟨Z3443,(R Z7748 u28 28),Z3443,Z3443⟩⟩,⟨⟨Z758,Z5248,Z758,Z758⟩,⟨(R u127 Z1595 127),Z5821,(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨Z2429,Z6955,Z2429,Z2429⟩,(R Z3939 u107 107)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4412,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1023,Z5405,Z1023,Z1023⟩,⟨(R Z1817 u107 107),Z6358,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),Z7247,(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4602 u107 107),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1184,Z5629,Z1184,Z1184⟩,⟨(R u7 Z1981 7),Z6748,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R Z7589 u28 28),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u12 Z564 12),(R Z4992 u78 78),(R u12 Z564 12),(R u12 Z564 12)⟩,⟨(R u91 Z1421 91),Z5736,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2247,Z6859,Z2247,Z2247⟩,⟨Z3505,Z7800,Z3505,Z3505⟩⟩,⟨⟨(R (R Z807 u76 76) u78 78),Z5272,(R (R Z807 u76 76) u78 78),(R (R Z807 u76 76) u78 78)⟩,⟨Z1649,(R Z5857 u117 117),Z1649,Z1649⟩,⟨Z2487,(R Z6990 u116 116),Z2487,Z2487⟩,(R Z4104 u78 78)⟩⟩,⟨⟨⟨(R u84 Z186 84),(R Z4454 u117 117),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1077,Z5527,Z1077,Z1077⟩,⟨Z1833,(R Z6526 u116 116),Z1833,Z1833⟩,⟨(R Z2849 u63 63),Z7337,(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨(R u71 Z363 71),Z4641,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u84 Z1220 84),Z5660,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2038,Z6768,Z2038,Z2038⟩,⟨(R u127 (R (R Z3263 u123 123) u125 125) 127),Z7639,(R u127 (R (R Z3263 u123 123) u125 125) 127),(R u127 (R (R Z3263 u123 123) u125 125) 127)⟩⟩,⟨⟨(R Z647 u78 78),(R (R Z5017 u78 78) u117 117),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1475,Z5769,Z1475,Z1475⟩,⟨Z2279,Z6885,Z2279,Z2279⟩,⟨Z3633,(R Z7845 u104 104),Z3633,Z3633⟩⟩,⟨⟨(R u65 Z856 65),Z5305,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u65 Z1701 65),Z6002,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2560,(R Z7051 u116 116),Z2560,Z2560⟩,Z4216⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4228,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z882,Z5335,Z882,Z882⟩,⟨Z1718,Z6026,Z1718,Z1718⟩,⟨(R (R (R Z2582 u54 54) u58 58) u178 178),Z7062,(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R (R Z2582 u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4463,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),Z5544,(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨Z1838,(R Z6546 u28 28),Z1838,Z1838⟩,⟨(R u127 Z2860 127),(R (R Z7357 u28 28) u104 104),(R u127 Z2860 127),(R u127 Z2860 127)⟩⟩,⟨⟨Z387,(R Z4660 u117 117),Z387,Z387⟩,⟨(R u84 Z1225 84),Z5666,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2052,Z6773,Z2052,Z2052⟩,⟨Z3322,(R (R Z7650 u28 28) u116 116),Z3322,Z3322⟩⟩,⟨⟨Z657,(R (R Z5023 u78 78) u107 107),Z657,Z657⟩,⟨Z1487,Z5777,Z1487,Z1487⟩,⟨(R (R Z2290 u76 76) u107 107),Z6890,(R (R Z2290 u76 76) u107 107),(R (R Z2290 u76 76) u107 107)⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4277 u107 107),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z915,Z5363,Z915,Z915⟩,⟨Z1749,(R Z6130 u28 28),Z1749,Z1749⟩,⟨Z2623,Z7107,Z2623,Z2623⟩⟩,⟨⟨(R Z295 u78 78),Z4505,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1124,Z5584,Z1124,Z1124⟩,⟨Z1893,(R (R Z6682 u104 104) u116 116),Z1893,Z1893⟩,⟨(R (R Z2928 u104 104) u128 128),(R (R Z7451 u28 28) u116 116),(R (R Z2928 u104 104) u128 128),(R (R Z2928 u104 104) u128 128)⟩⟩,⟨⟨Z450,(R Z4715 u117 117),Z450,Z450⟩,⟨Z1288,Z5684,Z1288,Z1288⟩,⟨Z2151,(R Z6816 u116 116),Z2151,Z2151⟩,⟨Z3384,(R Z7707 u104 104),Z3384,Z3384⟩⟩,⟨⟨(R u7 Z725 7),Z5196,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1556,(R (R Z5803 u107 107) u117 117),Z1556,Z1556⟩,⟨(R (R Z2345 u110 110) u125 125),Z6925,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3799⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4376,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z1002 84),(R Z5384 u107 107),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1773,Z6230,Z1773,Z1773⟩,⟨Z2671,(R Z7153 u104 104),Z2671,Z2671⟩⟩,⟨⟨(R u71 Z319 71),Z4568,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1158 71),Z5612,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),Z6728,(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,⟨(R (R (R u121 Z2964 121) u123 123) u125 125),(R (R Z7529 u28 28) u116 116),(R (R (R u121 Z2964 121) u123 123) u125 125),(R (R (R u121 Z2964 121) u123 123) u125 125)⟩⟩,⟨⟨(R u91 Z531 91),(R Z4947 u78 78),(R u91 Z531 91),(R u91 Z531 91)⟩,⟨(R u91 Z1372 91),Z5705,(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2195,(R Z6842 u28 28),Z2195,Z2195⟩,⟨Z3469,(R (R Z7754 u28 28) u104 104),Z3469,Z3469⟩⟩,⟨⟨Z772,(R Z5254 u117 117),Z772,Z772⟩,⟨(R (R (R Z1627 u28 28) u30 30) u160 160),Z5835,(R (R (R Z1627 u28 28) u30 30) u160 160),(R (R (R Z1627 u28 28) u30 30) u160 160)⟩,⟨(R u127 Z2441 127),(R Z6972 u28 28),(R u127 Z2441 127),(R u127 Z2441 127)⟩,(R Z4070 u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4426,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1044,(R Z5413 u117 117),Z1044,Z1044⟩,⟨Z1822,Z6422,Z1822,Z1822⟩,⟨(R u126 Z2812 126),(R Z7273 u104 104),(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4612 u107 107),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1203 u20 20),(R Z5643 u117 117),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u7 Z1992 7),Z6756,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R Z3120 u123 123) u128 128),(R Z7594 u28 28),(R (R Z3120 u123 123) u128 128),(R (R Z3120 u123 123) u128 128)⟩⟩,⟨⟨Z606,(R Z4997 u78 78),Z606,Z606⟩,⟨(R u84 Z1431 84),Z5750,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u12 Z2252 12),Z6865,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3524,(R Z7813 u116 116),Z3524,Z3524⟩⟩,⟨⟨(R u1 Z814 1),(R Z5279 u107 107),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1658 u128 128),(R Z5869 u117 117),(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨(R (R (R Z2506 u104 104) u110 110) u128 128),(R (R Z6999 u28 28) u116 116),(R (R (R Z2506 u104 104) u110 110) u128 128),(R (R (R Z2506 u104 104) u110 110) u128 128)⟩,(R Z4116 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4240 u117 117),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u84 Z891 84),Z5346,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1729,Z6058,Z1729,Z1729⟩,⟨Z2593,Z7067,Z2593,Z2593⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4478 u107 107),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1104,(R Z5553 u107 107),Z1104,Z1104⟩,⟨Z1859,(R Z6566 u28 28),Z1859,Z1859⟩,⟨Z2878,(R Z7381 u116 116),Z2878,Z2878⟩⟩,⟨⟨(R u65 Z415 65),Z4676,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1232,Z5670,Z1232,Z1232⟩,⟨Z2056,(R Z6788 u104 104),Z2056,Z2056⟩,⟨Z3351,(R Z7668 u104 104),Z3351,Z3351⟩⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),(R (R Z5027 u78 78) u107 107),(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨(R Z1497 u125 125),Z5786,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2295,Z6894,Z2295,Z2295⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4292,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z942 u20 20) u27 27),Z5370,(R (R Z942 u20 20) u27 27),(R (R Z942 u20 20) u27 27)⟩,⟨Z1753,(R Z6150 u104 104),Z1753,Z1753⟩,⟨Z2652,(R Z7113 u104 104),Z2652,Z2652⟩⟩,⟨⟨(R u7 Z302 7),(R Z4518 u107 107),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1128,Z5590,Z1128,Z1128⟩,⟨Z1919,(R Z6702 u116 116),Z1919,Z1919⟩,⟨(R u57 Z2940 57),Z7475,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z459,Z4724,Z459,Z459⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R Z5689 u117 117),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),Z6822,(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,⟨Z3390,(R Z7723 u104 104),Z3390,Z3390⟩⟩,⟨⟨(R u71 Z740 71),Z5206,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u91 Z1580 91),(R Z5808 u107 107),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2402,Z6934,Z2402,Z2402⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4386 u107 107),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z1010 84),(R Z5388 u107 107),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1791,Z6318,Z1791,Z1791⟩,⟨Z2678,(R Z7164 u104 104),Z2678,Z2678⟩⟩,⟨⟨(R u71 Z324 71),Z4582,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1167 71),(R Z5620 u107 107),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z1969,Z6732,Z1969,Z1969⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z7568 u28 28),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u12 Z550 12),(R Z4967 u78 78),(R u12 Z550 12),(R u12 Z550 12)⟩,⟨(R u91 Z1379 91),Z5715,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2207,(R (R Z6846 u28 28) u116 116),Z2207,Z2207⟩,⟨Z3488,(R (R Z7762 u28 28) u104 104),Z3488,Z3488⟩⟩,⟨⟨(R u12 Z777 12),(R Z5259 u107 107),(R u12 Z777 12),(R u12 Z777 12)⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z5841,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2459,(R Z6977 u104 104),Z2459,Z2459⟩,(R Z4080 u78 78)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4434 u107 107),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1054,Z5519,Z1054,Z1054⟩,⟨Z1826,Z6446,Z1826,Z1826⟩,⟨(R u126 Z2818 126),(R Z7297 u28 28),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u7 Z340 7),Z4625,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u84 Z1209 84),Z5653,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u71 Z2016 71),Z6760,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 Z3208 126),(R Z7607 u104 104),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z623,(R Z5002 u78 78),Z623,Z623⟩,⟨Z1459,(R Z5756 u107 107),Z1459,Z1459⟩,⟨Z2256,(R Z6872 u116 116),Z2256,Z2256⟩,⟨Z3550,(R Z7824 u104 104),Z3550,Z3550⟩⟩,⟨⟨(R u1 Z823 1),Z5290,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u1 Z1672 1),Z5974,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 Z2518 57),(R Z7022 u104 104),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z4202⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4246,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u84 Z901 84),Z5353,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1735,(R Z6082 u104 104),Z1735,Z1735⟩,⟨(R Z2608 u116 116),Z7078,(R Z2608 u116 116),(R Z2608 u116 116)⟩⟩,⟨⟨Z268,Z4490,Z268,Z268⟩,⟨Z1109,Z5560,Z1109,Z1109⟩,⟨(R (R Z1869 u104 104) u116 116),Z6614,(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨Z2897,Z7423,Z2897,Z2897⟩⟩,⟨⟨(R u65 Z424 65),Z4687,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R Z5675 u107 107),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨(R u57 Z2095 57),Z6795,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3359,Z7675,Z3359,Z3359⟩⟩,⟨⟨(R u7 Z710 7),(R Z5036 u78 78),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u126 Z1533 126),(R (R Z5792 u107 107) u117 117),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R (R (R Z2319 u46 46) u61 61) u173 173),Z6898,(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R (R Z2319 u46 46) u61 61) u173 173)⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4303,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z950 84),Z5375,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1758,Z6178,Z1758,Z1758⟩,⟨(R (R Z2661 u116 116) u123 123),(R Z7128 u28 28),(R (R Z2661 u116 116) u123 123),(R (R Z2661 u116 116) u123 123)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4539 u117 117),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u7 Z1137 7),(R Z5594 u117 117),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z1923 u117 117),Z6716,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u57 Z2947 57),Z7505,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R (R Z488 u76 76) u78 78),(R Z4929 u78 78),(R (R Z488 u76 76) u78 78),(R (R Z488 u76 76) u78 78)⟩,⟨Z1331,(R Z5694 u117 117),Z1331,Z1331⟩,⟨Z2177,(R Z6827 u116 116),Z2177,Z2177⟩,⟨Z3428,(R (R Z7739 u28 28) u116 116),Z3428,Z3428⟩⟩,⟨⟨(R u71 Z748 71),(R Z5238 u107 107),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u91 Z1591 91),(R Z5814 u107 107),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R Z2425 u63 63),Z6942,(R Z2425 u63 63),(R Z2425 u63 63)⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4403,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R u84 Z1020 84) u116 116),Z5397,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1814,(R Z6342 u116 116),Z1814,Z1814⟩,⟨(R Z2691 u20 20),Z7198,(R Z2691 u20 20),(R Z2691 u20 20)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4594 u107 107),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1174 71),Z5625,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z1975 u110 110),Z6744,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z3071,(R Z7578 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R u12 Z557 12),(R Z4986 u78 78),(R u12 Z557 12),(R u12 Z557 12)⟩,⟨(R (R u91 Z1391 91) u123 123),(R Z5722 u107 107),(R (R u91 Z1391 91) u123 123),(R (R u91 Z1391 91) u123 123)⟩,⟨Z2244,(R Z6851 u104 104),Z2244,Z2244⟩,⟨Z3500,(R (R Z7768 u28 28) u116 116),Z3500,Z3500⟩⟩,⟨⟨Z804,Z5265,Z804,Z804⟩,⟨Z1640,Z5850,Z1640,Z1640⟩,⟨(R (R (R Z2477 u46 46) u64 64) u176 176),Z6986,(R (R (R Z2477 u46 46) u64 64) u176 176),(R (R (R Z2477 u46 46) u64 64) u176 176)⟩,(R Z4096 u78 78)⟩⟩,⟨⟨⟨Z141,Z4448,Z141,Z141⟩,⟨(R Z1074 u117 117),Z5524,(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z1830,Z6506,Z1830,Z1830⟩,⟨Z2828,Z7332,Z2828,Z2828⟩⟩,⟨⟨(R u7 Z344 7),Z4632,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u84 Z1215 84),Z5657,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u71 Z2022 71),Z6765,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R u127 (R (R Z3259 u123 123) u125 125) 127) u128 128),Z7634,(R (R u127 (R (R Z3259 u123 123) u125 125) 127) u128 128),(R (R u127 (R (R Z3259 u123 123) u125 125) 127) u128 128)⟩⟩,⟨⟨Z641,(R Z5014 u78 78),Z641,Z641⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),Z5765,(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨(R u12 Z2260 12),(R Z6879 u116 116),(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3611,(R Z7833 u104 104),Z3611,Z3611⟩⟩,⟨⟨(R u65 Z847 65),Z5298,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u65 Z1695 65),(R Z5990 u28 28),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2547 121),Z7046,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z4210⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4268,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z905 84),Z5357,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1740,Z6110,Z1740,Z1740⟩,⟨Z2613,Z7084,Z2613,Z2613⟩⟩,⟨⟨Z286,Z4496,Z286,Z286⟩,⟨Z1118,Z5574,Z1118,Z1118⟩,⟨Z1876,(R Z6646 u116 116),Z1876,Z1876⟩,⟨(R (R (R Z2904 u54 54) u64 64) u184 184),Z7430,(R (R (R Z2904 u54 54) u64 64) u184 184),(R (R (R Z2904 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u65 Z431 65),Z4700,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z5680,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u121 Z2126 121),(R Z6808 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3376,(R (R Z7695 u28 28) u116 116),Z3376,Z3376⟩⟩,⟨⟨(R u7 Z719 7),(R Z5045 u78 78),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u126 Z1544 126),(R Z5797 u107 107),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2336,Z6917,Z2336,Z2336⟩,Z3754⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4307,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z997 84),Z5379,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1762,Z6206,Z1762,Z1762⟩,⟨(R Z2665 u123 123),(R Z7133 u28 28),(R Z2665 u123 123),(R Z2665 u123 123)⟩⟩,⟨⟨(R u7 Z315 7),Z4545,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1145 7),Z5603,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1931,(R Z6721 u28 28),Z1931,Z1931⟩,⟨(R u121 Z2953 121),Z7516,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R (R Z492 u76 76) u78 78),(R Z4941 u78 78),(R (R Z492 u76 76) u78 78),(R (R Z492 u76 76) u78 78)⟩,⟨Z1339,Z5699,Z1339,Z1339⟩,⟨(R Z2187 u110 110),(R Z6834 u104 104),(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3445,(R (R Z7749 u28 28) u104 104),Z3445,Z3445⟩⟩,⟨⟨Z761,(R Z5249 u107 107),Z761,Z761⟩,⟨(R u127 (R u91 Z1597 91) 127),(R Z5824 u117 117),(R u127 (R u91 Z1597 91) 127),(R u127 (R u91 Z1597 91) 127)⟩,⟨(R u127 Z2430 127),(R Z6957 u116 116),(R u127 Z2430 127),(R u127 Z2430 127)⟩,Z3966⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4414,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1025,Z5406,Z1025,Z1025⟩,⟨Z1818,(R Z6362 u28 28),Z1818,Z1818⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),(R Z7253 u28 28),(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4603 u107 107),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1191,Z5630,Z1191,Z1191⟩,⟨(R u7 Z1984 7),Z6752,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R Z7590 u28 28),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R (R (R u12 Z570 12) u28 28) u140 140),(R (R Z4993 u78 78) u107 107),(R (R (R u12 Z570 12) u28 28) u140 140),(R (R (R u12 Z570 12) u28 28) u140 140)⟩,⟨(R u91 (R u84 Z1422 84) 91),Z5740,(R u91 (R u84 Z1422 84) 91),(R u91 (R u84 Z1422 84) 91)⟩,⟨Z2248,Z6860,Z2248,Z2248⟩,⟨Z3506,(R Z7801 u116 116),Z3506,Z3506⟩⟩,⟨⟨(R Z808 u78 78),Z5274,(R Z808 u78 78),(R Z808 u78 78)⟩,⟨(R Z1654 u128 128),(R Z5858 u117 117),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R (R (R Z2501 u104 104) u110 110) u128 128),Z6991,(R (R (R Z2501 u104 104) u110 110) u128 128),(R (R (R Z2501 u104 104) u110 110) u128 128)⟩,(R (R Z4107 u78 78) u117 117)⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z4456 u117 117),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1079,(R Z5528 u117 117),Z1079,Z1079⟩,⟨Z1834,Z6530,Z1834,Z1834⟩,⟨(R Z2850 u63 63),(R Z7338 u104 104),(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R u71 Z365 71),Z4644,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u84 Z1221 84),Z5661,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2041,(R Z6769 u28 28),Z2041,Z2041⟩,⟨Z3317,(R Z7641 u116 116),Z3317,Z3317⟩⟩,⟨⟨(R Z649 u78 78),(R Z5018 u78 78),(R Z649 u78 78),(R Z649 u78 78)⟩,⟨Z1476,Z5771,Z1476,Z1476⟩,⟨Z2280,Z6886,Z2280,Z2280⟩,⟨Z3635,(R Z7851 u116 116),Z3635,Z3635⟩⟩,⟨⟨Z859,(R Z5308 u117 117),Z859,Z859⟩,⟨(R u65 Z1703 65),Z6006,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2563,Z7053,Z2563,Z2563⟩,(R Z4220 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4231,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z884,Z5338,Z884,Z884⟩,⟨Z1723,Z6030,Z1723,Z1723⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),(R Z7063 u104 104),(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4464,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),Z5549,(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨Z1846,(R (R Z6550 u28 28) u104 104),Z1846,Z1846⟩,⟨(R u127 Z2868 127),(R (R Z7360 u28 28) u116 116),(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨(R u1 Z389 1),Z4665,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u84 Z1226 84),Z5667,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2053,(R Z6774 u104 104),Z2053,Z2053⟩,⟨Z3326,Z7660,Z3326,Z3326⟩⟩,⟨⟨Z663,(R (R Z5024 u78 78) u107 107),Z663,Z663⟩,⟨Z1490,Z5780,Z1490,Z1490⟩,⟨(R (R Z2291 u76 76) u107 107),(R Z6891 u28 28),(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4278 u107 107),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z938 u20 20) u27 27),(R Z5364 u107 107),(R (R Z938 u20 20) u27 27),(R (R Z938 u20 20) u27 27)⟩,⟨Z1750,Z6134,Z1750,Z1750⟩,⟨Z2632,(R Z7108 u28 28),Z2632,Z2632⟩⟩,⟨⟨Z296,Z4506,Z296,Z296⟩,⟨Z1125,Z5587,Z1125,Z1125⟩,⟨Z1898,(R Z6686 u104 104),Z1898,Z1898⟩,⟨(R (R (R Z2929 u104 104) u116 116) u128 128),Z7464,(R (R (R Z2929 u104 104) u116 116) u128 128),(R (R (R Z2929 u104 104) u116 116) u128 128)⟩⟩,⟨⟨(R u12 Z452 12),(R Z4716 u117 117),(R u12 Z452 12),(R u12 Z452 12)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z5685,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),Z6818,(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,⟨Z3385,(R Z7713 u104 104),Z3385,Z3385⟩⟩,⟨⟨(R u71 Z733 71),Z5198,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1574 u27 27),(R Z5804 u107 107),(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨(R (R Z2346 u110 110) u125 125),Z6926,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3800⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4379,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z1004 84),(R Z5385 u107 107),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1787,(R Z6286 u116 116),Z1787,Z1787⟩,⟨Z2672,Z7155,Z2672,Z2672⟩⟩,⟨⟨(R u71 Z320 71),(R Z4575 u117 117),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1161 71),Z5615,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R (R Z1950 u46 46) u54 54) u166 166),(R Z6729 u116 116),(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z1950 u46 46) u54 54) u166 166)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7552 u104 104),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R (R Z4948 u78 78) u117 117),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R u91 Z1373 91),(R Z5708 u107 107),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2196,(R (R Z6843 u28 28) u104 104),Z2196,Z2196⟩,⟨Z3470,(R (R Z7757 u28 28) u116 116),Z3470,Z3470⟩⟩,⟨⟨Z773,Z5255,Z773,Z773⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z5838,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u127 Z2443 127),Z6974,(R u127 Z2443 127),(R u127 Z2443 127)⟩,(R Z4072 u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4427,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1046,Z5415,Z1046,Z1046⟩,⟨Z1823,(R Z6430 u104 104),Z1823,Z1823⟩,⟨(R u126 Z2813 126),(R Z7276 u116 116),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4614 u107 107),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1205 u20 20),Z5645,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u7 Z1993 7),Z6757,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R Z3123 u116 116) u128 128),(R (R Z7595 u28 28) u116 116),(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨Z609,(R (R Z4998 u78 78) u117 117),Z609,Z609⟩,⟨(R u84 Z1435 84),(R Z5753 u107 107),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2253,Z6866,Z2253,Z2253⟩,⟨Z3545,(R Z7818 u104 104),Z3545,Z3545⟩⟩,⟨⟨(R u1 Z817 1),(R Z5282 u107 107),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1659,Z5954,Z1659,Z1659⟩,⟨Z2507,Z7003,Z2507,Z2507⟩,Z4191⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4243,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u84 Z892 84),Z5347,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1730,(R Z6062 u28 28),Z1730,Z1730⟩,⟨Z2596,Z7070,Z2596,Z2596⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4480 u107 107),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1105,(R Z5554 u107 107),Z1105,Z1105⟩,⟨(R (R Z1865 u104 104) u116 116),(R Z6594 u116 116),(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨Z2884,(R Z7383 u104 104),Z2884,Z2884⟩⟩,⟨⟨(R u65 Z418 65),(R Z4679 u117 117),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1235,(R Z5672 u107 107),Z1235,Z1235⟩,⟨Z2083,Z6789,Z2083,Z2083⟩,⟨Z3352,(R Z7671 u116 116),Z3352,Z3352⟩⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),(R Z5029 u78 78),(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨(R Z1498 u125 125),(R Z5789 u107 107),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2310,Z6895,Z2310,Z2310⟩,Z3663⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4296,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u91 (R u84 Z945 84) 91),Z5371,(R u91 (R u84 Z945 84) 91),(R u91 (R u84 Z945 84) 91)⟩,⟨Z1754,Z6154,Z1754,Z1754⟩,⟨Z2655,(R Z7116 u116 116),Z2655,Z2655⟩⟩,⟨⟨(R u7 Z304 7),Z4524,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1129,Z5591,Z1129,Z1129⟩,⟨(R Z1920 u117 117),(R Z6710 u116 116),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u57 Z2941 57),(R Z7484 u116 116),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z476,(R Z4921 u78 78),Z476,Z476⟩,⟨Z1320,Z5690,Z1320,Z1320⟩,⟨Z2164,Z6823,Z2164,Z2164⟩,⟨Z3422,(R Z7728 u116 116),Z3422,Z3422⟩⟩,⟨⟨(R u71 Z742 71),Z5223,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u127 Z1583 127),(R Z5809 u107 107),(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨Z2406,(R Z6936 u28 28),Z2406,Z2406⟩,Z3824⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4392,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z1013 84),Z5392,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1794,Z6322,Z1794,Z1794⟩,⟨Z2680,(R (R Z7165 u104 104) u116 116),Z2680,Z2680⟩⟩,⟨⟨(R u71 Z325 71),Z4584,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1169 71),(R (R Z5621 u107 107) u117 117),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R Z1971 u104 104) u110 110),(R Z6738 u28 28),(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,⟨(R u57 Z3020 57),Z7570,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u12 Z551 12),(R Z4977 u78 78),(R u12 Z551 12),(R u12 Z551 12)⟩,⟨(R u91 Z1384 91),(R Z5717 u107 107),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R Z2210 u171 171),(R Z6847 u28 28),(R Z2210 u171 171),(R Z2210 u171 171)⟩,⟨Z3489,(R (R Z7764 u28 28) u116 116),Z3489,Z3489⟩⟩,⟨⟨Z778,Z5260,Z778,Z778⟩,⟨Z1633,Z5844,Z1633,Z1633⟩,⟨Z2463,Z6978,Z2463,Z2463⟩,(R Z4084 u78 78)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4440,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1070,Z5521,Z1070,Z1070⟩,⟨Z1827,Z6450,Z1827,Z1827⟩,⟨(R Z2821 u117 117),Z7301,(R Z2821 u117 117),(R Z2821 u117 117)⟩⟩,⟨⟨(R u7 Z341 7),Z4627,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1210,(R Z5654 u107 107),Z1210,Z1210⟩,⟨(R u71 Z2018 71),(R Z6762 u116 116),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R u126 (R (R Z3210 u110 110) u125 125) 126) u128 128),(R Z7613 u104 104),(R (R u126 (R (R Z3210 u110 110) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u110 110) u125 125) 126) u128 128)⟩⟩,⟨⟨Z625,(R Z5010 u78 78),Z625,Z625⟩,⟨Z1461,(R (R Z5757 u107 107) u117 117),Z1461,Z1461⟩,⟨(R u12 Z2257 12),(R Z6874 u104 104),(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3608,(R (R Z7825 u104 104) u116 116),Z3608,Z3608⟩⟩,⟨⟨(R u65 Z840 65),Z5292,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1689 65),Z5978,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2535 121),(R Z7025 u116 116),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z4203⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4247,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z902 84),(R Z5354 u107 107),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1736,Z6086,Z1736,Z1736⟩,⟨(R Z2610 u116 116),Z7079,(R Z2610 u116 116),(R Z2610 u116 116)⟩⟩,⟨⟨Z269,Z4491,Z269,Z269⟩,⟨Z1110,Z5564,Z1110,Z1110⟩,⟨(R (R Z1870 u104 104) u116 116),(R Z6622 u116 116),(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨(R (R (R Z2899 u54 54) u64 64) u184 184),(R Z7424 u28 28),(R (R (R Z2899 u54 54) u64 64) u184 184),(R (R (R Z2899 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u65 Z427 65),Z4688,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1268 121),(R (R Z5676 u107 107) u117 117),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u121 Z2115 121),Z6803,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3372,(R Z7676 u116 116),Z3372,Z3372⟩⟩,⟨⟨(R u7 Z713 7),(R Z5037 u78 78),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u126 Z1535 126),(R Z5793 u107 107),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),(R Z6899 u116 116),(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,Z3692⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4304,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u91 (R u84 Z952 84) 91),Z5376,(R u91 (R u84 Z952 84) 91),(R u91 (R u84 Z952 84) 91)⟩,⟨Z1759,Z6182,Z1759,Z1759⟩,⟨(R Z2662 u116 116),(R Z7130 u28 28),(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4540 u117 117),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u7 Z1139 7),Z5595,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1924,Z6717,Z1924,Z1924⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),Z7506,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩⟩,⟨⟨(R (R Z489 u76 76) u78 78),(R Z4930 u78 78),(R (R Z489 u76 76) u78 78),(R (R Z489 u76 76) u78 78)⟩,⟨Z1336,Z5695,Z1336,Z1336⟩,⟨(R Z2183 u110 110),Z6828,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z3430,(R Z7742 u28 28),Z3430,Z3430⟩⟩,⟨⟨(R u71 Z749 71),Z5245,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u127 (R u91 Z1592 91) 127),Z5817,(R u127 (R u91 Z1592 91) 127),(R u127 (R u91 Z1592 91) 127)⟩,⟨(R Z2426 u63 63),Z6947,(R Z2426 u63 63),(R Z2426 u63 63)⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4404,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R u84 Z1021 84) u116 116),Z5401,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R Z1815 u107 107),Z6346,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R Z2692 u20 20),(R Z7200 u116 116),(R Z2692 u20 20),(R Z2692 u20 20)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4598 u107 107),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1175 71),Z5626,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R Z1976 u104 104) u110 110),Z6745,(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,⟨Z3079,Z7587,Z3079,Z3079⟩⟩,⟨⟨(R u12 Z559 12),(R Z4989 u78 78),(R u12 Z559 12),(R u12 Z559 12)⟩,⟨(R (R u91 Z1392 91) u123 123),(R Z5723 u107 107),(R (R u91 Z1392 91) u123 123),(R (R u91 Z1392 91) u123 123)⟩,⟨Z2245,Z6856,Z2245,Z2245⟩,⟨Z3501,(R Z7798 u104 104),Z3501,Z3501⟩⟩,⟨⟨(R (R Z805 u76 76) u78 78),Z5266,(R (R Z805 u76 76) u78 78),(R (R Z805 u76 76) u78 78)⟩,⟨Z1644,Z5854,Z1644,Z1644⟩,⟨(R (R (R Z2478 u46 46) u64 64) u176 176),(R Z6987 u104 104),(R (R (R Z2478 u46 46) u64 64) u176 176),(R (R (R Z2478 u46 46) u64 64) u176 176)⟩,(R Z4100 u78 78)⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4450,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R Z1075 u117 117),Z5525,(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨Z1831,(R Z6514 u104 104),Z1831,Z1831⟩,⟨Z2829,Z7335,Z2829,Z2829⟩⟩,⟨⟨(R u71 Z361 71),(R Z4636 u117 117),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1217,Z5658,Z1217,Z1217⟩,⟨(R u71 Z2023 71),Z6766,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128),Z7637,(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128),(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128)⟩⟩,⟨⟨Z644,(R Z5015 u78 78),Z644,Z644⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),Z5766,(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,⟨(R u12 Z2261 12),(R Z6881 u116 116),(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3613,(R Z7834 u104 104),Z3613,Z3613⟩⟩,⟨⟨(R u65 Z849 65),Z5301,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1698 65),Z5994,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2548 121),(R Z7048 u104 104),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z4211⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4271,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z906 84),Z5358,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1741,Z6114,Z1741,Z1741⟩,⟨Z2618,(R Z7093 u116 116),Z2618,Z2618⟩⟩,⟨⟨Z289,(R Z4499 u117 117),Z289,Z289⟩,⟨Z1119,Z5575,Z1119,Z1119⟩,⟨Z1877,Z6650,Z1877,Z1877⟩,⟨Z2908,Z7438,Z2908,Z2908⟩⟩,⟨⟨Z436,Z4704,Z436,Z436⟩,⟨(R u121 (R u91 Z1277 91) 121),Z5681,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u121 Z2128 121),Z6810,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3378,(R Z7696 u28 28),Z3378,Z3378⟩⟩,⟨⟨(R u7 Z720 7),(R Z5049 u78 78),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1547 u78 78),(R Z5799 u107 107),(R Z1547 u78 78),(R Z1547 u78 78)⟩,⟨Z2339,Z6919,Z2339,Z2339⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4308,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z998 84),Z5380,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1763,(R Z6214 u104 104),Z1763,Z1763⟩,⟨Z2667,(R Z7134 u28 28),Z2667,Z2667⟩⟩,⟨⟨(R u7 Z316 7),Z4548,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1146 7),Z5606,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1937,Z6724,Z1937,Z1937⟩,⟨(R u121 Z2961 121),Z7518,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z493,(R (R Z4943 u78 78) u107 107),Z493,Z493⟩,⟨Z1340,Z5700,Z1340,Z1340⟩,⟨(R Z2188 u110 110),Z6836,(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨Z3446,(R Z7750 u28 28),Z3446,Z3446⟩⟩,⟨⟨Z762,Z5250,Z762,Z762⟩,⟨(R u127 (R u91 Z1598 91) 127),Z5826,(R u127 (R u91 Z1598 91) 127),(R u127 (R u91 Z1598 91) 127)⟩,⟨Z2431,(R Z6961 u28 28),Z2431,Z2431⟩,(R Z4056 u78 78)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4415,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1027,(R Z5408 u117 117),Z1027,Z1027⟩,⟨Z1819,Z6386,Z1819,Z1819⟩,⟨(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R Z7255 u28 28) u116 116),(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R (R Z2743 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4604 u107 107),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1196,Z5632,Z1196,Z1196⟩,⟨(R u7 Z1986 7),Z6753,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),(R Z7591 u28 28),(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R (R (R u12 Z572 12) u28 28) u140 140),(R Z4994 u78 78),(R (R (R u12 Z572 12) u28 28) u140 140),(R (R (R u12 Z572 12) u28 28) u140 140)⟩,⟨(R u91 (R u84 Z1425 84) 91),Z5741,(R u91 (R u84 Z1425 84) 91),(R u91 (R u84 Z1425 84) 91)⟩,⟨(R u12 Z2249 12),(R Z6861 u116 116),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3517,(R Z7808 u104 104),Z3517,Z3517⟩⟩,⟨⟨(R Z809 u76 76),Z5275,(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R Z1655 u128 128),Z5860,(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R (R Z2503 u110 110) u128 128),(R Z6994 u28 28),(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,(R (R Z4108 u78 78) u117 117)⟩⟩,⟨⟨⟨Z194,Z4458,Z194,Z194⟩,⟨Z1082,Z5529,Z1082,Z1082⟩,⟨Z1835,(R Z6534 u28 28),Z1835,Z1835⟩,⟨(R u127 Z2856 127),Z7352,(R u127 Z2856 127),(R u127 Z2856 127)⟩⟩,⟨⟨(R u71 Z366 71),Z4651,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1222,(R Z5663 u107 107),Z1222,Z1222⟩,⟨Z2042,Z6770,Z2042,Z2042⟩,⟨Z3318,Z7642,Z3318,Z3318⟩⟩,⟨⟨Z651,(R Z5019 u78 78),Z651,Z651⟩,⟨Z1479,Z5772,Z1479,Z1479⟩,⟨Z2282,Z6887,Z2282,Z2282⟩,Z3641⟩,⟨⟨Z864,Z5310,Z864,Z864⟩,⟨(R u65 Z1704 65),(R Z6010 u104 104),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2570,Z7056,Z2570,Z2570⟩,Z4223⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4236,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z887 u20 20),Z5340,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1724,Z6046,Z1724,Z1724⟩,⟨(R (R (R Z2586 u54 54) u58 58) u178 178),Z7064,(R (R (R Z2586 u54 54) u58 58) u178 178),(R (R (R Z2586 u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4472,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),(R Z5551 u107 107),(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨Z1848,(R Z6554 u28 28),Z1848,Z1848⟩,⟨(R u127 Z2869 127),Z7364,(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨(R u1 Z392 1),Z4666,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u84 Z1227 84),(R Z5668 u117 117),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2054,(R Z6783 u28 28),Z2054,Z2054⟩,⟨Z3327,Z7661,Z3327,Z3327⟩⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z5025 u78 78) u107 107) u117 117),(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨(R Z1495 u125 125),Z5781,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R (R Z2292 u76 76) u107 107),Z6892,(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4284,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z940 u20 20),Z5365,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1751,Z6138,Z1751,Z1751⟩,⟨(R Z2634 u179 179),Z7111,(R Z2634 u179 179),(R Z2634 u179 179)⟩⟩,⟨⟨(R Z297 u78 78),Z4507,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1126,Z5588,Z1126,Z1126⟩,⟨Z1899,(R Z6694 u116 116),Z1899,Z1899⟩,⟨(R (R (R Z2930 u104 104) u116 116) u128 128),Z7470,(R (R (R Z2930 u104 104) u116 116) u128 128),(R (R (R Z2930 u104 104) u116 116) u128 128)⟩⟩,⟨⟨(R u12 Z453 12),Z4721,(R u12 Z453 12),(R u12 Z453 12)⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z5687,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),(R Z6819 u28 28),(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,⟨Z3386,Z7717,Z3386,Z3386⟩⟩,⟨⟨(R u71 Z736 71),(R Z5199 u107 107),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R (R Z1578 u27 27) u63 63),(R Z5805 u107 107),(R (R Z1578 u27 27) u63 63),(R (R Z1578 u27 27) u63 63)⟩,⟨(R Z2347 u125 125),Z6928,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3818⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4380,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z1007 84),(R (R Z5386 u107 107) u117 117),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1788,Z6294,Z1788,Z1788⟩,⟨Z2674,(R Z7156 u116 116),Z2674,Z2674⟩⟩,⟨⟨(R u71 Z321 71),(R Z4576 u117 117),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1163 71),(R Z5617 u107 107),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1956,Z6730,Z1956,Z1956⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7562 u116 116),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u12 Z547 12),(R Z4949 u78 78),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨(R u91 Z1375 91),Z5710,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2198,(R Z6844 u28 28),Z2198,Z2198⟩,⟨Z3472,(R (R Z7759 u28 28) u104 104),Z3472,Z3472⟩⟩,⟨⟨Z774,Z5256,Z774,Z774⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R Z5839 u117 117),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R Z2449 u107 107),Z6975,(R Z2449 u107 107),(R Z2449 u107 107)⟩,(R Z4074 u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4428,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1049,Z5509,Z1049,Z1049⟩,⟨Z1824,Z6434,Z1824,Z1824⟩,⟨(R u126 Z2815 126),(R (R Z7285 u104 104) u116 116),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4616 u107 107),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1207 u20 20),(R Z5648 u117 117),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u7 Z1995 7),Z6758,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 Z3204 126),(R Z7596 u28 28),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z620,(R Z4999 u78 78),Z620,Z620⟩,⟨(R u84 Z1438 84),(R Z5754 u107 107),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2254,(R Z6867 u116 116),Z2254,Z2254⟩,⟨Z3546,Z7820,Z3546,Z3546⟩⟩,⟨⟨(R u1 Z819 1),(R Z5283 u107 107),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u1 Z1663 1),Z5958,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 Z2509 57),Z7010,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z4192⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4244,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u84 Z894 84),Z5350,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1731,Z6070,Z1731,Z1731⟩,⟨Z2605,(R Z7072 u28 28),Z2605,Z2605⟩⟩,⟨⟨Z247,Z4484,Z247,Z247⟩,⟨Z1107,(R Z5556 u107 107),Z1107,Z1107⟩,⟨(R (R Z1867 u104 104) u116 116),Z6602,(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨Z2885,Z7407,Z2885,Z2885⟩⟩,⟨⟨(R u65 Z421 65),Z4683,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u57 Z1242 57),(R Z5673 u107 107),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u57 Z2086 57),(R Z6791 u116 116),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3353,Z7672,Z3353,Z3353⟩⟩,⟨⟨Z705,(R Z5030 u78 78),Z705,Z705⟩,⟨(R Z1499 u125 125),(R Z5790 u107 107),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),(R Z6896 u104 104),(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,Z3689⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4299 u117 117),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z947 84),(R Z5373 u107 107),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1755,(R Z6162 u116 116),Z1755,Z1755⟩,⟨Z2658,(R Z7118 u28 28),Z2658,Z2658⟩⟩,⟨⟨(R u7 Z305 7),Z4528,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u7 Z1132 7),Z5592,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z1921 u117 117),Z6713,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u57 Z2945 57),(R Z7491 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z486,(R Z4927 u78 78),Z486,Z486⟩,⟨Z1322,Z5691,Z1322,Z1322⟩,⟨Z2166,(R Z6824 u104 104),Z2166,Z2166⟩,⟨Z3425,Z7729,Z3425,Z3425⟩⟩,⟨⟨(R u71 Z745 71),Z5233,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u127 (R u91 Z1586 91) 127),(R (R Z5811 u107 107) u117 117),(R u127 (R u91 Z1586 91) 127),(R u127 (R u91 Z1586 91) 127)⟩,⟨Z2412,Z6938,Z2412,Z2412⟩,Z3825⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4399,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R u84 Z1018 84) u116 116),Z5394,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1797,(R Z6330 u104 104),Z1797,Z1797⟩,⟨Z2683,(R Z7168 u116 116),Z2683,Z2683⟩⟩,⟨⟨(R u71 Z326 71),(R Z4590 u107 107),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1171 71),(R Z5622 u107 107),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R Z1972 u104 104) u110 110),Z6741,(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,⟨(R u57 Z3021 57),Z7572,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u12 Z553 12),(R Z4979 u78 78),(R u12 Z553 12),(R u12 Z553 12)⟩,⟨(R (R u91 Z1389 91) u123 123),(R Z5718 u107 107),(R (R u91 Z1389 91) u123 123),(R (R u91 Z1389 91) u123 123)⟩,⟨Z2242,Z6849,Z2242,Z2242⟩,⟨Z3491,(R Z7765 u28 28),Z3491,Z3491⟩⟩,⟨⟨Z782,Z5262,Z782,Z782⟩,⟨Z1637,Z5845,Z1637,Z1637⟩,⟨Z2472,Z6979,Z2472,Z2472⟩,(R (R Z4088 u78 78) u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4446,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1072 u117 117),Z5522,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1828,(R Z6486 u116 116),Z1828,Z1828⟩,⟨Z2825,Z7303,Z2825,Z2825⟩⟩,⟨⟨(R u7 Z342 7),Z4628,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1212,Z5655,Z1212,Z1212⟩,⟨(R u71 Z2019 71),Z6763,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u127 Z3257 127),(R Z7628 u116 116),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z637,(R (R Z5012 u78 78) u107 107),Z637,Z637⟩,⟨Z1464,(R Z5758 u107 107),Z1464,Z1464⟩,⟨(R u12 Z2258 12),(R Z6875 u104 104),(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3609,(R Z7828 u116 116),Z3609,Z3609⟩⟩,⟨⟨(R u65 Z843 65),Z5293,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1692 65),Z5982,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2541 121),Z7026,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z4204⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4248,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z903 84),Z5355,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1738,(R Z6094 u116 116),Z1738,Z1738⟩,⟨Z2611,(R Z7080 u116 116),Z2611,Z2611⟩⟩,⟨⟨Z270,Z4492,Z270,Z270⟩,⟨Z1112,Z5566,Z1112,Z1112⟩,⟨Z1871,(R Z6634 u104 104),Z1871,Z1871⟩,⟨(R (R (R Z2900 u54 54) u64 64) u184 184),Z7427,(R (R (R Z2900 u54 54) u64 64) u184 184),(R (R (R Z2900 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4695 u117 117),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1270 121),(R Z5677 u107 107),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 Z2117 121),Z6805,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3373,(R (R Z7692 u28 28) u104 104),Z3373,Z3373⟩⟩,⟨⟨(R u7 Z714 7),(R Z5040 u78 78),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u126 Z1539 126),(R Z5794 u107 107),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2332,Z6900,Z2332,Z2332⟩,Z3694⟩⟩,⟨⟨⟨Z35,Z4305,Z35,Z35⟩,⟨(R u91 Z958 91),Z5377,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1760,(R Z6194 u28 28),Z1760,Z1760⟩,⟨(R (R Z2663 u116 116) u123 123),(R Z7131 u28 28),(R (R Z2663 u116 116) u123 123),(R (R Z2663 u116 116) u123 123)⟩⟩,⟨⟨(R u7 Z310 7),Z4543,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u7 Z1141 7),Z5596,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1925,Z6719,Z1925,Z1925⟩,⟨(R u121 Z2951 121),Z7508,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R Z490 u76 76),(R Z4935 u78 78),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1337,Z5696,Z1337,Z1337⟩,⟨(R Z2185 u110 110),Z6831,(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨Z3441,(R (R Z7746 u28 28) u116 116),Z3441,Z3441⟩⟩,⟨⟨(R u71 Z751 71),Z5247,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u127 Z1594 127),Z5820,(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R Z2427 u63 63),Z6953,(R Z2427 u63 63),(R Z2427 u63 63)⟩,Z3911⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4408 u117 117),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R u84 Z1022 84) u116 116),Z5403,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R Z1816 u107 107),Z6354,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2735,(R Z7217 u28 28),Z2735,Z2735⟩⟩,⟨⟨(R u71 Z330 71),(R Z4600 u107 107),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1182,Z5627,Z1182,Z1182⟩,⟨Z1977,(R Z6746 u116 116),Z1977,Z1977⟩,⟨(R (R (R Z3092 u58 58) u64 64) u188 188),(R Z7588 u28 28),(R (R (R Z3092 u58 58) u64 64) u188 188),(R (R (R Z3092 u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u12 Z561 12),(R Z4991 u78 78),(R u12 Z561 12),(R u12 Z561 12)⟩,⟨(R (R u91 Z1393 91) u123 123),Z5730,(R (R u91 Z1393 91) u123 123),(R (R u91 Z1393 91) u123 123)⟩,⟨(R u12 Z2246 12),(R Z6858 u104 104),(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z3503,Z7799,Z3503,Z3503⟩⟩,⟨⟨(R (R Z806 u76 76) u78 78),(R Z5268 u107 107),(R (R Z806 u76 76) u78 78),(R (R Z806 u76 76) u78 78)⟩,⟨Z1646,Z5855,Z1646,Z1646⟩,⟨(R (R (R Z2480 u46 46) u64 64) u176 176),Z6988,(R (R (R Z2480 u46 46) u64 64) u176 176),(R (R (R Z2480 u46 46) u64 64) u176 176)⟩,(R Z4103 u78 78)⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4451,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1076,Z5526,Z1076,Z1076⟩,⟨Z1832,Z6518,Z1832,Z1832⟩,⟨Z2848,Z7336,Z2848,Z2848⟩⟩,⟨⟨(R u71 Z362 71),Z4640,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u84 Z1219 84),(R Z5659 u117 117),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2031,Z6767,Z2031,Z2031⟩,⟨(R (R u127 (R Z3261 u125 125) 127) u128 128),(R Z7638 u104 104),(R (R u127 (R Z3261 u125 125) 127) u128 128),(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩⟩,⟨⟨(R Z646 u78 78),(R Z5016 u78 78),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),Z5768,(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨(R u12 Z2262 12),Z6884,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3632,(R (R Z7844 u104 104) u116 116),Z3632,Z3632⟩⟩,⟨⟨(R u65 Z854 65),Z5304,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u65 Z1700 65),Z5998,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2556 u117 117),Z7049,(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z4212⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4272,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z908,Z5360,Z908,Z908⟩,⟨Z1743,Z6118,Z1743,Z1743⟩,⟨Z2619,(R Z7097 u28 28),Z2619,Z2619⟩⟩,⟨⟨Z292,(R Z4500 u117 117),Z292,Z292⟩,⟨Z1121,Z5579,Z1121,Z1121⟩,⟨Z1879,(R Z6666 u116 116),Z1879,Z1879⟩,⟨(R (R (R Z2925 u104 104) u116 116) u128 128),Z7443,(R (R (R Z2925 u104 104) u116 116) u128 128),(R (R (R Z2925 u104 104) u116 116) u128 128)⟩⟩,⟨⟨Z440,(R Z4711 u117 117),Z440,Z440⟩,⟨(R u121 Z1279 121),Z5682,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2131 u107 107),Z6811,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3380,Z7698,Z3380,Z3380⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z5052 u78 78) u117 117),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1553,(R Z5800 u107 107),Z1553,Z1553⟩,⟨(R (R Z2342 u110 110) u125 125),Z6920,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3757⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4370,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z999 84),(R Z5382 u107 107),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1764,Z6218,Z1764,Z1764⟩,⟨Z2668,(R (R Z7135 u28 28) u116 116),Z2668,Z2668⟩⟩,⟨⟨(R u7 Z317 7),(R Z4554 u107 107),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1148 7),(R Z5608 u107 107),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),Z6725,(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,⟨(R u121 Z2962 121),(R Z7520 u116 116),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u12 Z500 12),(R Z4944 u78 78),(R u12 Z500 12),(R u12 Z500 12)⟩,⟨(R u91 Z1368 91),(R Z5702 u117 117),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2190,Z6838,Z2190,Z2190⟩,⟨Z3447,(R (R Z7752 u28 28) u116 116),Z3447,Z3447⟩⟩,⟨⟨(R u12 Z770 12),Z5251,(R u12 Z770 12),(R u12 Z770 12)⟩,⟨Z1606,Z5830,Z1606,Z1606⟩,⟨(R u127 Z2435 127),Z6965,(R u127 Z2435 127),(R u127 Z2435 127)⟩,(R Z4060 u78 78)⟩⟩,⟨⟨⟨Z87,Z4416,Z87,Z87⟩,⟨Z1030,Z5409,Z1030,Z1030⟩,⟨Z1820,(R Z6394 u116 116),Z1820,Z1820⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),Z7265,(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩⟩,⟨⟨Z334,(R (R Z4607 u107 107) u117 117),Z334,Z334⟩,⟨Z1197,Z5636,Z1197,Z1197⟩,⟨(R u7 Z1987 7),(R Z6754 u28 28),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R (R Z3118 u116 116) u123 123) u128 128),(R (R Z7592 u28 28) u104 104),(R (R (R Z3118 u116 116) u123 123) u128 128),(R (R (R Z3118 u116 116) u123 123) u128 128)⟩⟩,⟨⟨Z599,(R Z4995 u78 78),Z599,Z599⟩,⟨(R u91 Z1427 91),Z5745,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2250,Z6863,Z2250,Z2250⟩,⟨Z3519,(R Z7809 u104 104),Z3519,Z3519⟩⟩,⟨⟨(R (R Z810 u76 76) u78 78),(R Z5277 u107 107),(R (R Z810 u76 76) u78 78),(R (R Z810 u76 76) u78 78)⟩,⟨(R Z1656 u128 128),(R Z5864 u117 117),(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨(R (R (R Z2504 u104 104) u110 110) u128 128),(R (R Z6996 u28 28) u104 104),(R (R (R Z2504 u104 104) u110 110) u128 128),(R (R (R Z2504 u104 104) u110 110) u128 128)⟩,(R Z4112 u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4460,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1088,Z5530,Z1088,Z1088⟩,⟨Z1836,(R Z6538 u28 28),Z1836,Z1836⟩,⟨Z2857,(R Z7355 u28 28),Z2857,Z2857⟩⟩,⟨⟨(R u71 Z368 71),Z4655,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1223,Z5664,Z1223,Z1223⟩,⟨Z2044,Z6771,Z2044,Z2044⟩,⟨Z3319,(R Z7645 u28 28),Z3319,Z3319⟩⟩,⟨⟨Z653,(R (R Z5021 u78 78) u107 107),Z653,Z653⟩,⟨Z1484,Z5774,Z1484,Z1484⟩,⟨Z2285,Z6888,Z2285,Z2285⟩,Z3642⟩,⟨⟨Z873,Z5328,Z873,Z873⟩,⟨Z1706,Z6014,Z1706,Z1706⟩,⟨Z2576,(R Z7058 u28 28),Z2576,Z2576⟩,Z4224⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32654 ok32654)
