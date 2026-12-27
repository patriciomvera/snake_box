import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1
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
private def s24697 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1026937272601968724) (lf 155653) (lf 155653)) (node (lf 15235063971) (lf 1117012562409111638) (lf 15235063971) (lf 15235063971)) (node (lf 1613893) (lf 7453340372176197894166) (lf 1613893) (lf 1613893)) (lf 16175177933)) (node (node (lf 1155211) (lf 900805693153017884) (lf 1155211) (lf 1155211)) (node (lf 837765199746654346) (lf 1103489670912180246) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 58829979639883) (lf 999900283486847014) (lf 58829979639883) (lf 58829979639883)) (lf 3227907)) (node (node (lf 12013707411) (lf 7822338320538517733428) (lf 12013707411) (lf 12013707411)) (node (lf 132504104607917) (lf 675614717875765256) (lf 132504104607917) (lf 132504104607917)) (lf 5839167571) (lf 3318163)) (node (node (lf 18143888236557) (lf 8043735289215570313288) (lf 18143888236557) (lf 18143888236557)) (node (lf 855787295844221082) (lf 8781316788803793485836) (lf 855787295844221082) (lf 855787295844221082)) (lf 14967070927) (lf 1116991672695062580))) (node (node (node (lf 1597575) (lf 136348502523990) (lf 1597575) (lf 1597575)) (node (lf 15369281699) (lf 9150593986731289870426) (lf 15369281699) (lf 15369281699)) (node (lf 125907840344261) (lf 792718203792261146) (lf 125907840344261) (lf 125907840344261)) (lf 16040911023)) (node (node (lf 6346382602072256233604) (lf 8265123215508996046876) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 130304007577741) (lf 134702523793446) (lf 130304007577741) (lf 130304007577741)) (node (lf 15906480331) (lf 7453340383171314171946) (lf 15906480331) (lf 15906480331)) (lf 3211535)) (node (node (lf 99516339626131) (lf 8486529193584326639668) (lf 99516339626131) (lf 99516339626131)) (node (lf 12550824083) (lf 7453223270889304653832) (lf 12550824083) (lf 12550824083)) (lf 6376054867) (lf 900805696709787676)) (node (node (lf 846763051944411276) (lf 8412724213885960978504) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 35738356244527) (lf 828755799320117260) (lf 35738356244527) (lf 35738356244527)) (lf 1035953273856082082) (lf 1116994971229945914))) (node (node (node (lf 4630683653) (lf 1117015862219309152) (lf 4630683653) (lf 4630683653)) (node (lf 15503581351) (lf 1117024657037197418) (lf 15503581351) (lf 15503581351)) (node (lf 47834057990211) (lf 7453277327278972731424) (lf 47834057990211) (lf 47834057990211)) (lf 679987)) (node (node (lf 1302667) (lf 918828887755554860) (lf 1302667) (lf 1302667)) (node (lf 7449468971) (lf 1103492972131467326) (lf 7449468971) (lf 7449468971)) (node (lf 1695943) (lf 909831590682116158) (lf 1695943) (lf 1695943)) (lf 3162407)) (node (node (lf 2214780949) (lf 981886979388653626) (lf 2214780949) (lf 2214780949)) (node (lf 12416606375) (lf 8191147077034557440008) (lf 12416606375) (lf 12416606375)) (lf 6510256201) (lf 918828891043889196)) (node (node (lf 10671579287) (lf 9150566957436944203852) (lf 10671579287) (lf 10671579287)) (node (lf 1564831) (lf 828747003763834900) (lf 1564831) (lf 1564831)) (lf 61029942616103) (lf 1080969472745799744))) (node (node (node (lf 581639) (lf 136348770959466) (lf 581639) (lf 581639)) (node (lf 101166882275464) (lf 134699570495500) (lf 101166882275464) (lf 101166882275464)) (node (lf 4899528713) (lf 792723701350400036) (lf 4899528713) (lf 4899528713)) (lf 8121139304)) (node (node (lf 9731940489) (lf 9150593961442522431532) (lf 9731940489) (lf 9731940489)) (node (lf 62126769446959) (lf 7305541231908302716936) (lf 62126769446959) (lf 62126769446959)) (node (lf 16174915785) (lf 999907975907491910) (lf 16174915785) (lf 16174915785)) (lf 3244351)) (node (node (lf 85231410240267290920763402) (lf 9150485886046581620800) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 16711688377) (lf 8781559980984648679432) (lf 16711688377) (lf 16711688377)) (lf 50033282596890) (lf 1116987274916986924)) (node (node (lf 123705863938193) (lf 8412724220483030745172) (lf 123705863938193) (lf 123705863938193)) (node (lf 869299194036617376) (lf 855785094202769428) (lf 869299194036617376) (lf 869299194036617376)) (lf 66528037642343) (lf 1080973870792310856)))) (node (node (node (node (lf 286731) (lf 1117009264881107028) (lf 286731) (lf 286731)) (node (lf 12013887651) (lf 1117015860944044118) (lf 12013887651) (lf 12013887651)) (node (lf 55531042054213) (lf 909809595080851478) (lf 55531042054213) (lf 55531042054213)) (lf 15906480301)) (node (node (lf 1155085) (lf 8855337961075482624028) (lf 1155085) (lf 1155085)) (node (lf 26941055131685) (lf 1103512760656707606) (lf 26941055131685) (lf 26941055131685)) (node (lf 8043708269824413548682) (lf 7453376409769309945894) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 3326211)) (node (node (lf 14161207443) (lf 8265096207105371308084) (lf 14161207443) (lf 14161207443)) (node (lf 16174686353) (lf 6272586614173472079880) (lf 16174686353) (lf 16174686353)) (lf 14295916739) (lf 3244399)) (node (node (lf 17594132414476) (lf 9150539933640156676168) (lf 17594132414476) (lf 17594132414476)) (node (lf 12953559227) (lf 6272586616372495335436) (lf 12953559227) (lf 12953559227)) (lf 6510329888) (lf 900822189384204346))) (node (node (node (lf 1335443) (lf 1026940571136852058) (lf 1335443) (lf 1335443)) (node (lf 15369347237) (lf 9150666044325327929434) (lf 15369347237) (lf 15369347237)) (node (lf 125908377247941) (lf 7453340374375221149722) (lf 125908377247941) (lf 125908377247941)) (lf 7584202856)) (node (node (lf 7527046286980775231620) (lf 9150611967044938924060) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 8707709976289488486564) (lf 1103512761730449446) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 13758931085) (lf 891806191687614506) (lf 13758931085) (lf 13758931085)) (lf 3211543)) (node (node (lf 117108525670533) (lf 9150620987438333214772) (lf 117108525670533) (lf 117108525670533)) (node (lf 29140413874196) (lf 828753600028393480) (lf 29140413874196) (lf 29140413874196)) (lf 5839052823) (lf 981870490002604060)) (node (node (lf 2214846487) (lf 8855464086054305038408) (lf 2214846487) (lf 2214846487)) (node (lf 1432179320012783646) (lf 792710507210866700) (lf 1432179320012783646) (lf 1432179320012783646)) (lf 57181383442500) (lf 900825487919087680))) (node (node (node (lf 11074084997) (lf 1080989262411497483) (lf 11074084997) (lf 11074084997)) (node (lf 12416508069) (lf 1103472077786349576) (lf 12416508069) (lf 12416508069)) (node (lf 98531217821735768159698950) (lf 7453340377673756033056) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 1859795)) (node (node (lf 1695879) (lf 8855355984270085161004) (lf 1695879) (lf 1695879)) (node (lf 11879702699) (lf 134703462809670) (lf 11879702699) (lf 11879702699)) (node (lf 14966972619) (lf 909835988728627270) (lf 14966972619) (lf 14966972619)) (lf 3309863)) (node (node (lf 270359) (lf 1080966172667199546) (lf 270359) (lf 270359)) (node (lf 12416508055) (lf 999900281473581064) (lf 12416508055) (lf 12416508055)) (lf 696393) (lf 94567328825388)) (node (node (lf 14966579351) (lf 9150611993433217990732) (lf 14966579351) (lf 14966579351)) (node (lf 4362584096) (lf 6272613642368306118676) (lf 4362584096) (lf 4362584096)) (lf 131407143526599) (lf 1116998270033264704))) (node (node (node (lf 1630343) (lf 6641602571436743295004) (lf 1630343) (lf 1630343)) (node (lf 58826892337187) (lf 1103473178103300116) (lf 58826892337187) (lf 58826892337187)) (node (lf 57729259970569) (lf 7453376408669798318116) (lf 57729259970569) (lf 57729259970569)) (lf 2007277)) (node (node (lf 10805715081) (lf 9150666019036560490540) (lf 10805715081) (lf 10805715081)) (node (lf 11215908654132681342992) (lf 5534689829625983565832) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 16174915729) (lf 3195205)) (node (node (lf 102814874558611) (lf 1080969471202082880) (lf 102814874558611) (lf 102814874558611)) (node (lf 1531963) (lf 5903624713299868942348) (lf 1531963) (lf 1531963)) (lf 122060489244826) (lf 918833285130780683)) (node (node (lf 1008894837821505680) (lf 8855464092651374805076) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 5033730115) (lf 7453178242589612261398) (lf 5033730115) (lf 5033730115)) (lf 62129454227529) (lf 981896878281670732)))) (node (node (node (node (lf 77978150488493595035746308) (lf 123154362794070) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 29140078338083) (lf 126450951569494) (lf 29140078338083) (lf 29140078338083)) (node (lf 97926681079912863791333380) (lf 7453205266386399789082) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 62129856929871)) (node (node (lf 81000834017446539126980612) (lf 954848888681562140) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 26391299309604) (lf 1103492970118201376) (lf 26391299309604) (lf 26391299309604)) (node (lf 981897982089117834) (lf 828759099868315690) (lf 981897982089117834) (lf 981897982089117834)) (lf 3293449)) (node (node (lf 3556941843) (lf 1008905279020646452) (lf 3556941843) (lf 3556941843)) (node (lf 3557187603) (lf 7305604282303086018568) (lf 3557187603) (lf 3557187603)) (lf 981901281160872082) (lf 3187075)) (node (node (lf 103914386186389) (lf 1035937872303800392) (lf 103914386186389) (lf 103914386186389)) (node (lf 12953559221) (lf 6272613637970259607564) (lf 12953559221) (lf 12953559221)) (lf 6913040483) (lf 981886982677020730))) (node (node (node (lf 1089541) (lf 1117012562409111559) (lf 1089541) (lf 1089541)) (node (lf 125906229502117) (lf 9150666047623862812768) (lf 125906229502117) (lf 125906229502117)) (node (lf 8412670172896167502018) (lf 891797395594592282) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 16175194289)) (node (node (lf 647199) (lf 7822230229749414133804) (lf 647199) (lf 647199)) (node (lf 8707709976289488437388) (lf 134702523875376) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1695823) (lf 909828291610361904) (lf 1695823) (lf 1695823)) (lf 3326231)) (node (node (lf 954848892909928580) (lf 9150449853951027707962) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 101716973625493) (lf 828755799051681800) (lf 101716973625493) (lf 101716973625493)) (lf 8120885333) (lf 1080949681804935196)) (node (node (lf 6375596059) (lf 1117002666804592712) (lf 6375596059) (lf 6375596059)) (node (lf 1581247) (lf 7453340366678639755276) (lf 1581247) (lf 1581247)) (lf 125909316706469) (lf 105562176667712))) (node (node (node (lf 13221601413) (lf 1117018061242564708) (lf 13221601413) (lf 13221601413)) (node (lf 12416508041) (lf 1103490769484300296) (lf 12416508041) (lf 12416508041)) (node (lf 8486430125394151096454) (lf 909815092638990368) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 2040053)) (node (node (lf 7600842271574581133446) (lf 954857686116761644) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 11745452199) (lf 134705073422430) (lf 11745452199) (lf 11745452199)) (node (lf 16040845519) (lf 130854232637544) (lf 16040845519) (lf 16040845519)) (lf 3244331)) (node (node (lf 172041) (lf 9150611983537613340730) (lf 172041) (lf 172041)) (node (lf 104465954128038) (lf 7453340364479616499720) (lf 104465954128038) (lf 104465954128038)) (lf 991329) (lf 1026915282369413164)) (node (node (lf 4362346525) (lf 9150666036628746534988) (lf 4362346525) (lf 4362346525)) (node (lf 106115691389089) (lf 8191075026037589147668) (lf 106115691389089) (lf 106115691389089)) (lf 130857387704486) (lf 109960491614280))) (node (node (node (lf 13490004101) (lf 7527082315773431414812) (lf 13490004101) (lf 13490004101)) (node (lf 90067113590792198824411146) (lf 1103489670777962516) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 13490512009) (lf 7305676356389798494246) (lf 13490512009) (lf 13490512009)) (lf 16040845503)) (node (node (lf 1319057) (lf 7379562419573154644020) (lf 1319057) (lf 1319057)) (node (lf 106114751783085) (lf 7453151213295266594824) (lf 106114751783085) (lf 106114751783085)) (lf 16175079569) (lf 3227975)) (node (node (lf 120409073901723) (lf 9150593972437638709312) (lf 120409073901723) (lf 120409073901723)) (node (lf 34088820293674) (lf 6493920523659648335884) (lf 34088820293674) (lf 34088820293674)) (lf 53332690034775) (lf 98965375336500)) (node (node (lf 1008911880453062800) (lf 9150621005030519259220) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 14161584323) (lf 7453223278585886048278) (lf 14161584323) (lf 14161584323)) (lf 13282196222757368004680) (lf 112157300195339)))) (node (node (node (node (lf 1335429) (lf 126452897726550) (lf 1335429) (lf 1335429)) (node (lf 55528894275589) (lf 136347495776342) (lf 55528894275589) (lf 55528894275589)) (node (lf 117111747289283) (lf 7453232287984164061210) (lf 117111747289283) (lf 117111747289283)) (lf 16175194343)) (node (node (lf 112711552868493) (lf 1026906483659030556) (lf 112711552868493) (lf 112711552868493)) (node (lf 103915460059301) (lf 134702523777060) (lf 103915460059301) (lf 103915460059301)) (node (lf 5167988748) (lf 8781442906086034505770) (lf 5167988748) (lf 5167988748)) (lf 3244301)) (node (node (lf 5704491029) (lf 1080962874132316212) (lf 5704491029) (lf 5704491029)) (node (lf 1532083) (lf 7453205256490795139080) (lf 1532083) (lf 1532083)) (lf 134154714497220) (lf 774704907143184412)) (node (node (lf 103914386137229) (lf 8412697192288196706376) (lf 103914386137229) (lf 103914386137229)) (node (lf 12685058205) (lf 7453223273088327909388) (lf 12685058205) (lf 12685058205)) (lf 15369789635) (lf 1035930178205564986))) (node (node (node (lf 4630585349) (lf 123154631311456) (lf 4630585349) (lf 4630585349)) (node (lf 10847144907794593103878) (lf 9150666049822886068324) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 8412670172895966150788) (lf 7453232291282698944544) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 974931)) (node (node (lf 1187975) (lf 9150449846254446313516) (lf 1187975) (lf 1187975)) (node (lf 4228259887) (lf 134703463465030) (lf 4228259887) (lf 4228259887)) (node (lf 6375989319) (lf 7453376415266868084784) (lf 6375989319) (lf 6375989319)) (lf 3293467)) (node (node (lf 954862087519248516) (lf 8855337977568157040698) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 9002839869819446395028) (lf 8191120055436793167880) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 794711) (lf 810742500255236140)) (node (node (lf 10805829787) (lf 9150539935839179931724) (lf 10805829787) (lf 10805829787)) (node (lf 1564859) (lf 828744804740546580) (lf 1564859) (lf 1564859)) (lf 9003074083391570215076) (lf 1026926277485690944))) (node (node (node (lf 7231862348606289805445) (lf 1117019160754192486) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 12416589961) (lf 1103472078054785036) (lf 12416589961) (lf 12416589961)) (node (lf 1646665) (lf 7305676355290286866468) (lf 1646665) (lf 1646665)) (lf 8121147495)) (node (node (lf 3288473613) (lf 1080958476085805100) (lf 3288473613) (lf 3288473613)) (node (lf 16040452263) (lf 5903588682303826657288) (lf 16040452263) (lf 16040452263)) (node (lf 15101190345) (lf 909831585313407038) (lf 15101190345) (lf 15101190345)) (lf 3211569)) (node (node (lf 50029725442067) (lf 900825484362317888) (lf 50029725442067) (lf 50029725442067)) (node (lf 104465551376534) (lf 8191246156226359771144) (lf 104465551376534) (lf 104465551376534)) (lf 52232909840411) (lf 1080958477897957420)) (node (node (lf 53330676293661) (lf 116555346788436) (lf 53330676293661) (lf 53330676293661)) (node (lf 106115288670369) (lf 828755799856988180) (lf 106115288670369) (lf 106115288670369)) (lf 1071983720075411622) (lf 1026930675532202056))) (node (node (node (lf 106507) (lf 9150422815860589019164) (lf 106507) (lf 106507)) (node (lf 102816082665643) (lf 1103469879702585366) (lf 102816082665643) (lf 102816082665643)) (node (lf 50033081294923) (lf 8781442903887011250214) (lf 50033081294923) (lf 50033081294923)) (lf 15973728446)) (node (node (lf 1812111379) (lf 8043681235024925491252) (lf 1812111379) (lf 1812111379)) (node (lf 12953460909) (lf 6493929528659879837704) (lf 12953460909) (lf 12953460909)) (lf 1080987069697327248) (lf 3195211)) (node (node (lf 8043618172539944263818) (lf 9150666030031676768320) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 105015911276715) (lf 7305577262904345001996) (lf 105015911276715) (lf 105015911276715)) (lf 123710025195727) (lf 1035926879670681652)) (node (node (lf 2886000675) (lf 1026940568519524438) (lf 2886000675) (lf 2886000675)) (node (lf 15235342531) (lf 7453277321781414592534) (lf 15235342531) (lf 15235342531)) (lf 60480320978986) (lf 1117004865827602439))))) (node (node (node (node (node (lf 286725) (lf 116557561544788) (lf 286725) (lf 286725)) (node (lf 11476983971) (lf 1026943867054456918) (lf 11476983971) (lf 11476983971)) (node (lf 55530505150531) (lf 7453367393773962166294) (lf 55530505150531) (lf 55530505150531)) (lf 16175177901)) (node (node (lf 1269899) (lf 8043681221830785957916) (lf 1269899) (lf 1269899)) (node (lf 837764100167843978) (lf 1103490770423824406) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 99740291233317385788735498) (lf 101166210678822) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 3252619)) (node (node (lf 14161191059) (lf 918833285802065972) (lf 14161191059) (lf 14161191059)) (node (lf 132503030833297) (lf 5903651732698609958920) (lf 132503030833297) (lf 132503030833297)) (lf 6107603027) (lf 3342687)) (node (node (lf 15944730714125) (lf 8265096218100487585864) (lf 15944730714125) (lf 15944730714125)) (node (lf 855787295844155546) (lf 5903633720499123699724) (lf 855787295844155546) (lf 855787295844155546)) (lf 14967070879) (lf 1116991671687872523))) (node (node (node (lf 1204363) (lf 136347495612427) (lf 1204363) (lf 1204363)) (node (lf 125905692565667) (lf 9150612001129799385178) (lf 125905692565667) (lf 125905692565667)) (node (lf 125908377215173) (lf 8781442897289941483546) (lf 125908377215173) (lf 125908377215173)) (lf 1080995317645164718)) (node (node (lf 7526974222789667537028) (lf 9150566931048665137180) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 103915460010125) (lf 1103490771497566246) (lf 103915460010125) (lf 103915460010125)) (node (lf 13758980237) (lf 7305793452179133595690) (lf 13758980237) (lf 13758980237)) (lf 3244303)) (node (node (lf 117108525670547) (lf 8855464075059188760628) (lf 117108525670547) (lf 117108525670547)) (node (lf 1482805) (lf 8191093033839028895752) (lf 1482805) (lf 1482805)) (lf 6376054855) (lf 918820095219302428)) (node (node (lf 846764701413179532) (lf 8855446071655795523656) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 35738356244511) (lf 7453250294686092181516) (lf 35738356244511) (lf 35738356244511)) (lf 1876069) (lf 1116994970222805003))) (node (node (node (lf 4630814725) (lf 1035953267949748324) (lf 4630814725) (lf 4630814725)) (node (lf 1892519) (lf 1103463281693196296) (lf 1892519) (lf 1892519)) (node (lf 98530627489893313900199942) (lf 8781442900588476366880) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 64877763379250)) (node (node (lf 1433739) (lf 8412634126500250615852) (lf 1433739) (lf 1433739)) (node (lf 4228243495) (lf 134702925938750) (lf 4228243495) (lf 4228243495)) (node (lf 1827023) (lf 104465953521726) (lf 1827023) (lf 1827023)) (lf 3211559)) (node (node (lf 1543675913) (lf 1008908577555529786) (lf 1543675913) (lf 1543675913)) (node (lf 12416606359) (lf 8781442887394336833544) (lf 12416606359) (lf 12416606359)) (lf 8120967253) (lf 918828887084204043)) (node (node (lf 12819095707) (lf 9150593979034708475980) (lf 12819095707) (lf 12819095707)) (node (lf 1581121) (lf 7305604288900155785236) (lf 1581121) (lf 1581121)) (lf 57731273252903) (lf 1080969473014235200))) (node (node (node (lf 1122439) (lf 1117024657037197319) (lf 1122439) (lf 1122439)) (node (lf 101166882259080) (lf 1103464382010146836) (lf 101166882259080) (lf 101166882259080)) (node (lf 57729259986953) (lf 909828290805055524) (lf 57729259986953) (lf 57729259986953)) (lf 2040052)) (node (node (lf 10805715085) (lf 9150611975841031946284) (lf 10805715085) (lf 10805715085)) (node (lf 35737416605713) (lf 7453115184498247565320) (lf 35737416605713) (lf 35737416605713)) (node (lf 13758963857) (lf 1071965570348154950) (lf 13758963857) (lf 13758963857)) (lf 3277119)) (node (node (lf 85232590831888008332066826) (lf 9150503900445091135552) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 2039993) (lf 999873891047030792) (lf 2039993) (lf 2039993)) (lf 122610245066907) (lf 837768496066019380)) (node (node (lf 123708011454621) (lf 8486511196778003169364) (lf 123708011454621) (lf 123708011454621)) (node (lf 869298094524989600) (lf 909828289731313684) (lf 869298094524989600) (lf 869298094524989600)) (lf 62129454243913) (lf 1080973871060746312)))) (node (node (node (node (lf 548875) (lf 1117009265149542484) (lf 548875) (lf 548875)) (node (lf 15235113123) (lf 1035953265466703958) (lf 15235113123) (lf 15235113123)) (node (lf 55531042086981) (lf 6272613645666841002010) (lf 55531042086981) (lf 55531042086981)) (lf 1080994217999302828)) (node (node (lf 42334217805837) (lf 9150485866255372320796) (lf 42334217805837) (lf 42334217805837)) (node (lf 26941055131661) (lf 1103492969715548186) (lf 26941055131661) (lf 26941055131661)) (node (lf 927853687049044106) (lf 8191264187117543702566) (lf 927853687049044106) (lf 927853687049044106)) (lf 3178761)) (node (node (lf 12013756563) (lf 8855392017465150701620) (lf 12013756563) (lf 12013756563)) (node (lf 8855301943827497320592) (lf 6493947543058389352456) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 14295916691) (lf 3285391)) (node (node (lf 17594132365324) (lf 981894675970048072) (lf 17594132365324) (lf 17594132365324)) (node (lf 12685107381) (lf 828747003226963980) (lf 12685107381) (lf 12685107381)) (lf 15101321377) (lf 918836583665713163))) (node (node (node (lf 1597587) (lf 1035947770391609434) (lf 1597587) (lf 1597587)) (node (lf 12148056197) (lf 9150612004428334268512) (lf 12148056197) (lf 12148056197)) (node (lf 117111747289221) (lf 855768598575562778) (lf 117111747289221) (lf 117111747289221)) (lf 62129789796400)) (node (node (lf 253969) (lf 9150620974244193681436) (lf 253969) (lf 253969)) (node (lf 8707655931444491223180) (lf 1103478677137915946) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 15906480269) (lf 8781541985277836836906) (lf 15906480269) (lf 15906480269)) (lf 3227927)) (node (node (lf 117110136348821) (lf 1116991671688314932) (lf 117110136348821) (lf 117110136348821)) (node (lf 3557064724) (lf 7453232278088559411208) (lf 3557064724) (lf 3557064724)) (lf 52232641372183) (lf 1026906486276390940)) (node (node (lf 4228128799) (lf 9150611991234194735176) (lf 4228128799) (lf 4228128799)) (node (lf 12953575611) (lf 8781442889593360089100) (lf 12953575611) (lf 12953575611)) (lf 57181383442468) (lf 918839882200645643))) (node (node (node (lf 13221568645) (lf 1080989264223535204) (lf 13221568645) (lf 13221568645)) (node (lf 11208532105) (lf 1103473177297993736) (lf 11208532105) (lf 11208532105)) (node (lf 127007083520195) (lf 7453367399271520305184) (lf 127007083520195) (lf 127007083520195)) (lf 1859763)) (node (node (lf 1433759) (lf 9150503889449974857772) (lf 1433759) (lf 1433759)) (node (lf 11879702695) (lf 1103512763877933126) (lf 11879702695) (lf 11879702695)) (node (lf 16040714443) (lf 108864000032838) (lf 16040714443) (lf 16040714443)) (lf 3326247)) (node (node (lf 188425) (lf 1116994970223034426) (lf 188425) (lf 188425)) (node (lf 12819259559) (lf 101164197412872) (lf 12819259559) (lf 12819259559)) (lf 991317) (lf 981879286095626284)) (node (node (lf 14966841503) (lf 8855473095452583051340) (lf 14966841503) (lf 14966841503)) (node (lf 35738289045536) (lf 828750302298767380) (lf 35738289045536) (lf 35738289045536)) (lf 131407143526567) (lf 918844284475113544))) (node (node (node (lf 1122313) (lf 7822194192156302082076) (lf 1122313) (lf 1122313)) (node (lf 58827831877675) (lf 1103478675661520916) (lf 58827831877675) (lf 58827831877675)) (node (lf 7047028745) (lf 909817291662245924) (lf 7047028745) (lf 7047028745)) (lf 2007229)) (node (node (lf 11879456905) (lf 837768492509249588) (lf 11879456905) (lf 11879456905)) (node (lf 11216124826914795126800) (lf 5903624711100845686792) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 16175079625) (lf 3227973)) (node (node (lf 120407060603027) (lf 1116998268757917760) (lf 120407060603027) (lf 120407060603027)) (node (lf 34638576115739) (lf 6051198665889813790732) (lf 34638576115739) (lf 34638576115739)) (lf 122060489179290) (lf 918833289358835764)) (node (node (lf 1008911880453079196) (lf 9150611997831264501844) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 5033746499) (lf 828750302432985110) (lf 5033746499) (lf 5033746499)) (lf 66527500738633) (lf 1008918476045942860)))) (node (node (node (node (lf 1106053) (lf 123154631229526) (lf 1106053) (lf 1106053)) (node (lf 55528894275619) (lf 1080990361923141718) (lf 55528894275619) (lf 55528894275619)) (node (lf 97926681115941660810297348) (lf 720660609754202138) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 62129856929839)) (node (node (lf 81000834017453136398098442) (lf 954848890023739420) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 26391299309580) (lf 134700912672800) (lf 26391299309580) (lf 26391299309580)) (node (lf 1679437) (lf 7010555475006696325162) (lf 1679437) (lf 1679437)) (lf 3326217)) (node (node (lf 29139004465171) (lf 1026919677798563892) (lf 29139004465171) (lf 29139004465171)) (node (lf 1482931) (lf 7453178234893030866952) (lf 1482931) (lf 1482931)) (lf 5704818709) (lf 3219847)) (node (node (lf 88521223348365) (lf 109958277021768) (lf 88521223348365) (lf 88521223348365)) (node (lf 12953559213) (lf 828750301761896460) (lf 12953559213) (lf 12953559213)) (lf 7181475939) (lf 1008908580441292858))) (node (node (node (lf 872488965) (lf 1117012563415990362) (lf 872488965) (lf 872488965)) (node (lf 125905692565637) (lf 8855473108646722584676) (lf 125905692565637) (lf 125905692565637)) (node (lf 7822338331541218279556) (lf 909811794104107034) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 16175177905)) (node (node (lf 647215) (lf 810742496698466348) (lf 647215) (lf 647215)) (node (lf 1433647) (lf 1103492971191943216) (lf 1433647) (lf 1433647)) (node (lf 5302214727) (lf 101166881767472) (lf 5302214727) (lf 5302214727)) (lf 3195163)) (node (node (lf 954862087519248530) (lf 900822185827434554) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 103915996881045) (lf 7010528434717234380808) (lf 103915996881045) (lf 103915996881045)) (lf 712789) (lf 1116978478555529244)) (node (node (lf 4228112407) (lf 9150666034429723279432) (lf 4228112407) (lf 4228112407)) (node (lf 12953575599) (lf 7453367388276404027404) (lf 12953575599) (lf 12953575599)) (lf 1099008066820260036) (lf 981890281211904064))) (node (node (node (lf 11074183301) (lf 126453166194790) (lf 11074183301) (lf 11074183301)) (node (lf 12416589989) (lf 1103492968507588616) (lf 12416589989) (lf 12416589989)) (node (lf 1035937878814244998) (lf 7453232293481722200100) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 2007269)) (node (node (lf 1187857) (lf 9150539918246993887276) (lf 1187857) (lf 1187857)) (node (lf 12819226795) (lf 134706147213416) (lf 12819226795) (lf 12819226795)) (node (lf 13893214409) (lf 7453367415764194721854) (lf 13893214409) (lf 13893214409)) (lf 3260715)) (node (node (lf 270345) (lf 9150620990736868098106) (lf 270345) (lf 270345)) (node (lf 104465954128022) (lf 7305793433487435923464) (lf 104465954128022) (lf 104465954128022)) (lf 991305) (lf 1035922481624170540)) (node (node (lf 6509830173) (lf 1008922871206690900) (lf 6509830173) (lf 6509830173)) (node (lf 106115691323553) (lf 7453223277486374420500) (lf 106115691323553) (lf 106115691323553)) (lf 1071983720075411622) (lf 981894679258415176))) (node (node (node (lf 13490069641) (lf 810733700605444124) (lf 13490069641) (lf 13490069641)) (node (lf 90068884478223274941366282) (lf 1103490770289606676) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 13490495625) (lf 7453250308979743342630) (lf 13490495625) (lf 13490495625)) (lf 1949918)) (node (node (lf 1450129) (lf 864790090273521716) (lf 1450129) (lf 1450129)) (node (lf 132503030849709) (lf 666607518621007880) (lf 132503030849709) (lf 132503030849709)) (lf 1080987069697327304) (lf 3260743)) (node (node (lf 120409073868947) (lf 9150611986836148224064) (lf 120409073868947) (lf 120409073868947)) (node (lf 34088820293658) (lf 828743704692031500) (lf 34088820293658) (lf 34088820293658)) (lf 52232909938767) (lf 981883684142137396)) (node (node (lf 1335331) (lf 1117009263874359380) (lf 1335331) (lf 1335331)) (node (lf 15235326147) (lf 828753600967917590) (lf 15235326147) (lf 15235326147)) (lf 13282196226605860028488) (lf 112159515033676)))) (node (node (node (node (lf 1597573) (lf 126453166162006) (lf 1597573) (lf 1597573)) (node (lf 10773348923200854310916) (lf 1117024657037197398) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 125907840311491) (lf 7453250302382673575962) (lf 125907840311491) (lf 125907840311491)) (lf 16175194319)) (node (node (lf 95118293049477) (lf 1035913683047989276) (lf 95118293049477) (lf 95118293049477)) (node (lf 103915460059277) (lf 1103489671851704356) (lf 103915460059277) (lf 103915460059277)) (node (lf 42336164282380) (lf 891813892698193962) (lf 42336164282380) (lf 42336164282380)) (lf 3260685)) (node (node (lf 3556941829) (lf 1116991671688151092) (lf 3556941829) (lf 3556941829)) (node (lf 1466531) (lf 720650714149552136) (lf 1466531) (lf 1466531)) (lf 134154714497172) (lf 810733704162213916)) (node (node (lf 720662262378037388) (lf 8486484168583169130568) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 12684992669) (lf 738667311682322444) (lf 12684992669) (lf 12684992669)) (lf 15369789603) (lf 102263910383674))) (node (node (node (lf 2483134469) (lf 1117015860944044039) (lf 2483134469) (lf 2483134469)) (node (lf 1324114368627269638) (lf 1080990361923174502) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 8412670172896167501956) (lf 6494019613846566944800) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 974899)) (node (node (lf 1302673) (lf 7527172396562072010796) (lf 1302673) (lf 1302673)) (node (lf 7449485359) (lf 134703731900490) (lf 7449485359) (lf 7449485359)) (node (lf 7449731143) (lf 8781541988576371720240) (lf 7449731143) (lf 7449731143)) (lf 3195173)) (node (node (lf 10256777031044682629126) (lf 9150485882748046737466) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 9002857884217955877012) (lf 8781415865796572561416) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 8120885321) (lf 837764098019508268)) (node (node (lf 10805829783) (lf 1035940071327055948) (lf 10805829783) (lf 10805829783)) (node (lf 12819325103) (lf 7453160227091591118868) (lf 12819325103) (lf 12819325103)) (lf 1099008066820014244) (lf 1035933476472012864))) (node (node (node (lf 73735) (lf 131950724382826) (lf 73735) (lf 73735)) (node (lf 101166882275492) (lf 1103475376589717516) (lf 101166882275492) (lf 101166882275492)) (node (lf 4899528773) (lf 7453250307880231714852) (lf 4899528773) (lf 4899528773)) (lf 8121147479)) (node (node (lf 2214731785) (lf 1116987273641639980) (lf 2214731785) (lf 2214731785)) (node (lf 16040583343) (lf 6051162634893771505672) (lf 16040583343) (lf 16040583343)) (node (lf 16174932169) (lf 891820485338775620) (lf 16174932169) (lf 16174932169)) (lf 3244337)) (node (node (lf 50031738724379) (lf 8043681241621995257920) (lf 50031738724379) (lf 50031738724379)) (node (lf 12953526453) (lf 891787499989942280) (lf 12953526453) (lf 12953526453)) (lf 51683154083914) (lf 1116987273641295879)) (node (node (lf 6510092321) (lf 1080980466318360660) (lf 6510092321) (lf 6510092321)) (node (lf 869299194305118384) (lf 7453250299084138692628) (lf 869299194305118384) (lf 869299194305118384)) (lf 62129454243941) (lf 1035937874518523976))) (node (node (node (lf 221195) (lf 7379562406379015110684) (lf 221195) (lf 221195)) (node (lf 102815948431523) (lf 1103473178237517846) (lf 102815948431523) (lf 102815948431523)) (node (lf 50032947060803) (lf 882806693175001126) (lf 50032947060803) (lf 50032947060803)) (lf 15973728446)) (node (node (lf 1812127763) (lf 8486403092794760036404) (lf 1812127763) (lf 1812127763)) (node (lf 11879686289) (lf 828744803935240200) (lf 11879686289) (lf 11879686289)) (lf 1080987069697294480) (lf 3260747)) (node (node (lf 8043618172539877081226) (lf 918844282260521032) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 105015911211163) (lf 7453151215494289850380) (lf 105015911211163) (lf 105015911211163)) (lf 15101321435) (lf 98963160465419)) (node (node (lf 11208532131) (lf 1035947767908483158) (lf 11208532131) (lf 11208532131)) (node (lf 14161633475) (lf 8781442895090918227990) (lf 14161633475) (lf 14161633475)) (lf 60480320782378) (lf 1117004866834595916))))) (node (node (node (node (node (lf 548869) (lf 1080980467862077524) (lf 548869) (lf 548869)) (node (lf 12013854883) (lf 1035951066443415638) (lf 12013854883) (lf 12013854883)) (node (lf 46734412161093) (lf 7453376400973216923670) (lf 46734412161093) (lf 46734412161093)) (lf 15906676941)) (node (node (lf 1400971) (lf 8265042150715703230492) (lf 1400971) (lf 1400971)) (node (lf 837765199679471754) (lf 1103492969447112726) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 120410416455883) (lf 7453340380972290916390) (lf 120410416455883) (lf 120410416455883)) (lf 3293443)) (node (node (lf 10403111059) (lf 9150503893848021368884) (lf 10403111059) (lf 10403111059)) (node (lf 12953460881) (lf 6051225685288554807304) (lf 12953460881) (lf 12953460881)) (lf 6107619411) (lf 3309929)) (node (node (lf 18143888187405) (lf 8412670170690432434248) (lf 18143888187405) (lf 18143888187405)) (node (lf 846779546229620890) (lf 7453160222693544607756) (lf 846779546229620890) (lf 846779546229620890)) (lf 1008928926708908190) (lf 1116991672963498036))) (node (node (node (lf 1335435) (lf 136348770959446) (lf 1335435) (lf 1335435)) (node (lf 12148121765) (lf 9150621008329054142554) (lf 12148121765) (lf 12148121765)) (node (lf 117111478853765) (lf 909828290133966874) (lf 117111478853765) (lf 117111478853765)) (lf 1974385)) (node (node (lf 7527046280383705464964) (lf 8486511165991677591580) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 130303739076749) (lf 1103492970520854566) (lf 130303739076749) (lf 130303739076749)) (node (lf 112713566560397) (lf 7453367404769078444074) (lf 112713566560397) (lf 112713566560397)) (lf 3260687)) (node (node (lf 117110136283283) (lf 9150611980239078457396) (lf 117110136283283) (lf 117110136283283)) (node (lf 3557179428) (lf 8781388844198808289288) (lf 3557179428) (lf 3557179428)) (lf 7986733143) (lf 954848892238331932)) (node (node (lf 1302559) (lf 9150593976835685220424) (lf 1302559) (lf 1302559)) (node (lf 11732417495893935505438) (lf 765688909446594572) (lf 11732417495893935505438) (lf 11732417495893935505438)) (lf 55531981545509) (lf 1116994971498381370))) (node (node (node (lf 9463472261) (lf 125351439925259) (lf 9463472261) (lf 9463472261)) (node (lf 15503515811) (lf 1103464381204840456) (lf 15503515811) (lf 15503515811)) (node (lf 98531217785703672605851654) (lf 909828290536620064) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 2007267)) (node (node (lf 1695883) (lf 8486421102795223040044) (lf 1695883) (lf 1695883)) (node (lf 7449468967) (lf 1103490773510832196) (lf 7449468967) (lf 7449468967)) (node (lf 1958095) (lf 909834889216999492) (lf 1958095) (lf 1958095)) (lf 3227943)) (node (node (lf 188437) (lf 1026922976333447226) (lf 188437) (lf 188437)) (node (lf 12819308711) (lf 891813890416492552) (lf 12819308711) (lf 12819308711)) (lf 794709) (lf 918828891312324652)) (node (node (lf 14966579355) (lf 8486529206778466173004) (lf 14966579355) (lf 14966579355)) (node (lf 35738356162593) (lf 7453178241490100633620) (lf 35738356162593) (lf 35738356162593)) (lf 61029808136231) (lf 1116998269764829248))) (node (node (node (lf 1237127) (lf 1117024658043895920) (lf 1237127) (lf 1237127)) (node (lf 1400875) (lf 1103469879568367636) (lf 1400875) (lf 1400875)) (node (lf 7047028805) (lf 101166076461092) (lf 7047028805) (lf 7047028805)) (lf 16712106168)) (node (node (lf 11879456909) (lf 9150620983040286703660) (lf 11879456909) (lf 11879456909)) (node (lf 62126769446957) (lf 8190984947447971807240) (lf 62126769446957) (lf 62126769446957)) (lf 16175079629) (lf 3309887)) (node (node (lf 85232590957989897410068490) (lf 9150539929242110165056) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12953526453) (lf 5534689831825006821388) (lf 12953526453) (lf 12953526453)) (lf 122610245001371) (lf 864790093830291508)) (node (node (lf 123708011454609) (lf 9150593983432754987092) (lf 123708011454609) (lf 123708011454609)) (node (lf 1597507) (lf 101165002719252) (lf 1597507) (lf 1597507)) (lf 66527500755017) (lf 1117002667811340360)))) (node (node (node (node (lf 286739) (lf 119855827861590) (lf 286739) (lf 286739)) (node (lf 8338730055520019054755) (lf 1080989262411497558) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 55530505150469) (lf 828750302701420570) (lf 55530505150469) (lf 55530505150469)) (lf 1957999)) (node (node (lf 80999653353768227677749252) (lf 7822338307344378200092) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 24741897609229) (lf 134702523744288) (lf 24741897609229) (lf 24741897609229)) (node (lf 981897982156300426) (lf 909818391173873702) (lf 981897982156300426) (lf 981897982156300426)) (lf 3211529)) (node (node (lf 14161240211) (lf 9150539922645040398388) (lf 14161240211) (lf 14161240211)) (node (lf 1466419) (lf 828747002958528520) (lf 1466419) (lf 1466419)) (lf 14698569923) (lf 3342703)) (node (node (lf 88521223397525) (lf 1008916274136924232) (lf 88521223397525) (lf 88521223397525)) (node (lf 12685107373) (lf 7305604284502109274124) (lf 12685107373) (lf 12685107373)) (lf 15101313184) (lf 918836587893719098))) (node (node (node (lf 1597603) (lf 119856096428122) (lf 1597603) (lf 1597603)) (node (lf 15369412773) (lf 9150621011627589025888) (lf 15369412773) (lf 15369412773)) (node (lf 125907840311429) (lf 7453367395972985421850) (lf 125907840311429) (lf 125907840311429)) (lf 7584202800)) (node (node (lf 385041) (lf 1116978477548781596) (lf 385041) (lf 385041)) (node (lf 8707709976289488486540) (lf 1103492970789290026) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 130305886822541) (lf 8191264189316566958122) (lf 130305886822541) (lf 130305886822541)) (lf 3277079)) (node (node (lf 117110136283269) (lf 9150666023434607001652) (lf 117110136283269) (lf 117110136283269)) (node (lf 103915996995733) (lf 8191102041038283653128) (lf 103915996995733) (lf 103915996995733)) (lf 6510272597) (lf 1035913685531148316)) (node (node (lf 2080595991) (lf 8855473093253559795784) (lf 2080595991) (lf 2080595991)) (node (lf 12953575611) (lf 909828289194442764) (lf 12953575611) (lf 12953575611)) (lf 55531914428452) (lf 918839886428602432))) (node (node (node (lf 10000375941) (lf 1117018060974129252) (lf 10000375941) (lf 10000375941)) (node (lf 12416589991) (lf 134702523547656) (lf 12416589991) (lf 12416589991)) (node (lf 127007486189767) (lf 7453376406470775062560) (lf 127007486189767) (lf 127007486189767)) (lf 1728691)) (node (node (lf 1695903) (lf 954857684774584364) (lf 1695903) (lf 1695903)) (node (lf 12819243183) (lf 134703731245130) (lf 12819243183) (lf 12819243183)) (node (lf 14966972615) (lf 111063023288394) (lf 14966972615) (lf 14966972615)) (lf 3162411)) (node (node (lf 2214764553) (lf 9150566947541339553850) (lf 2214764553) (lf 2214764553)) (node (lf 12819259543) (lf 1071957875511640072) (lf 12819259543) (lf 12819259543)) (lf 8120967241) (lf 1008900883859898412)) (node (node (lf 1318945) (lf 9150621000632472748108) (lf 1318945) (lf 1318945)) (node (lf 4362469408) (lf 7305631310497920057364) (lf 4362469408) (lf 4362469408)) (lf 131407143297191) (lf 954873081494143048))) (node (node (node (lf 1140924421) (lf 8043555121041219354652) (lf 1140924421) (lf 1140924421)) (node (lf 58827831894059) (lf 134702523645972) (lf 58827831894059) (lf 58827831894059)) (node (lf 13490512069) (lf 828755801064947750) (lf 13490512069) (lf 13490512069)) (lf 1941693)) (node (node (lf 1187977) (lf 837768493851426868) (lf 1187977) (lf 1187977)) (node (lf 11216124835161333678096) (lf 828743704423596040) (lf 11216124835161333678096) (lf 11216124835161333678096)) (lf 15101141137) (lf 3162439)) (node (node (lf 120409073885339) (lf 8412697187890150195264) (lf 120409073885339) (lf 120409073885339)) (node (lf 34638576050203) (lf 6124985642184786214924) (lf 34638576050203) (lf 34638576050203)) (lf 120410617757850) (lf 954862086377865268)) (node (node (lf 8265006124671624773776) (lf 1035944469642133588) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 13356277955) (lf 7453205264187376533526) (lf 13356277955) (lf 13356277955)) (lf 66528037642313) (lf 1026932871938015243)))) (node (node (node (node (lf 1138821) (lf 125353386082390) (lf 1138821) (lf 1138821)) (node (lf 29140078338053) (lf 1117019159478976598) (lf 29140078338053) (lf 29140078338053)) (node (lf 117111478853827) (lf 7453223280784909303834) (lf 117111478853827) (lf 117111478853827)) (lf 110620845065368920025317422)) (node (node (lf 86321394720901) (lf 8855392004271011168284) (lf 86321394720901) (lf 86321394720901)) (node (lf 24741830492172) (lf 1103475378200330276) (lf 24741830492172) (lf 24741830492172)) (node (lf 42336231399437) (lf 7453277332776530870314) (lf 42336231399437) (lf 42336231399437)) (lf 3178765)) (node (node (lf 46732801122323) (lf 1035926877187522612) (lf 46732801122323) (lf 46732801122323)) (node (lf 12550840499) (lf 828750301493461000) (lf 12550840499) (lf 12550840499)) (lf 46734747664404) (lf 109960491499527)) (node (node (lf 103914654638229) (lf 1080973869248593992) (lf 103914654638229) (lf 103914654638229)) (node (lf 12953559197) (lf 7305631306099873546252) (lf 12953559197) (lf 12953559197)) (lf 7181492323) (lf 1026922976333217803))) (node (node (node (lf 1409359877) (lf 1117012562409111563) (lf 1409359877) (lf 1409359877)) (node (lf 8412526040113556504708) (lf 9150621013826612281444) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8412634141899923931268) (lf 7453223284083444187168) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 132507124990128)) (node (node (lf 81605370723245044590002182) (lf 9150395803058917769260) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 3288719403) (lf 134701986414640) (lf 3288719403) (lf 3288719403)) (node (lf 6375989323) (lf 7453340386469849055280) (lf 6375989323) (lf 6375989323)) (lf 3244315)) (node (node (lf 954862087049461892) (lf 8043681238323460374586) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 9002857885867424759972) (lf 7305676339897124077576) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 6510272585) (lf 1116978477548142603)) (node (node (lf 6375596055) (lf 954875276960628812) (lf 6375596055) (lf 6375596055)) (node (lf 12953575583) (lf 909804097522712588) (lf 12953575583) (lf 12953575583)) (lf 1099008066820260004) (lf 1026926277217255488))) (node (node (node (lf 13221666949) (lf 1080990363735162982) (lf 13221666949) (lf 13221666949)) (node (lf 11879620745) (lf 134699302060040) (lf 11879620745) (lf 11879620745)) (node (lf 1035941177416278150) (lf 6494019616045590200356) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 2007253)) (node (node (lf 1140957193) (lf 981879282807259180) (lf 1140957193) (lf 1140957193)) (node (lf 16040452267) (lf 5460866824533992112136) (lf 16040452267) (lf 16040452267)) (node (lf 15101190349) (lf 7453376422963449479230) (lf 15101190349) (lf 15101190349)) (lf 3309867)) (node (node (lf 1269787) (lf 1116994970223198266) (lf 1269787) (lf 1269787)) (node (lf 101167016493206) (lf 882780300735184904) (lf 101167016493206) (lf 101167016493206)) (lf 12691900407449786155080) (lf 94565113888779)) (node (node (lf 35736342732817) (lf 1026937269984608340) (lf 35736342732817) (lf 35736342732817)) (node (lf 106115557171361) (lf 828753600833699860) (lf 106115557171361) (lf 106115557171361)) (lf 127008761233574) (lf 1008916276754251848))) (node (node (node (lf 900799099506311300) (lf 8855247889082935050268) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 90068884532267570048622602) (lf 1103492969312894996) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 110514207752328) (lf 8781415882289246978086) (lf 110514207752328) (lf 110514207752328)) (lf 1949886)) (node (node (lf 1204243) (lf 9150449850652492824628) (lf 1204243) (lf 1204243)) (node (lf 12953460911) (lf 5903633718300100444168) (lf 12953460911) (lf 12953460911)) (lf 1008919579920498832) (lf 3293511)) (node (node (lf 6862900449933387776138) (lf 9150620994035402981440) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 32438948806682) (lf 7010429357724455305228) (lf 32438948806682) (lf 32438948806682)) (lf 12913153249393756454942) (lf 1026919677798285323)) (node (node (lf 2617548835) (lf 9150666041026793046100) (lf 2617548835) (lf 2617548835)) (node (lf 13624729795) (lf 7453232285785140805654) (lf 13624729795) (lf 13624729795)) (lf 61030076604459) (lf 1080976068271767563)))) (node (node (node (node (lf 1138823) (lf 131950455947350) (lf 1138823) (lf 1138823)) (node (lf 11611185315) (lf 8412724223781565628506) (lf 11611185315) (lf 11611185315)) (node (lf 125908377182403) (lf 765696606027989018) (lf 125908377182403) (lf 125908377182403)) (lf 16175194287)) (node (node (lf 112711552835717) (lf 1080949679992782876) (lf 112711552835717) (lf 112711552835717)) (node (lf 97318390243469) (lf 1103492970386636836) (lf 97318390243469) (lf 97318390243469)) (node (lf 5167939596) (lf 909828291207708714) (lf 5167939596) (lf 5167939596)) (lf 3293453)) (node (node (lf 5704687637) (lf 9150566944242804670516) (lf 5704687637) (lf 5704687637)) (node (lf 1466515) (lf 6272631650169745866760) (lf 1466515) (lf 1466515)) (lf 1098995421161226388) (lf 837755301926486044)) (node (node (lf 846764701413228692) (lf 8855419050058031251528) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 7084401006900703232156) (lf 828753600296828940) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 15504007363) (lf 1080966174479351866))) (node (node (node (lf 4630618117) (lf 1117015861950873696) (lf 4630618117) (lf 4630618117)) (node (lf 1368227) (lf 1117019159479009382) (lf 1368227) (lf 1368227)) (node (lf 47834058006599) (lf 7305676353091263610912) (lf 47834058006599) (lf 47834058006599)) (lf 811091)) (node (node (lf 1433745) (lf 9150485875051465343020) (lf 1433745) (lf 1433745)) (node (lf 3154468903) (lf 16443179112) (lf 3154468903) (lf 3154468903)) (node (lf 7449862223) (lf 909823888732012592) (lf 7449862223) (lf 7449862223)) (lf 3227941)) (node (node (lf 10671546515) (lf 9150503897146556252218) (lf 10671546515) (lf 10671546515)) (node (lf 9002857885867424645268) (lf 7305703361494888349704) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 712777) (lf 864785695783780396)) (node (node (lf 12819112095) (lf 1080976068271849548) (lf 12819112095) (lf 12819112095)) (node (lf 12819325087) (lf 5903651739295679725588) (lf 12819325087) (lf 12819325087)) (lf 1892455) (lf 1035933476740448320))) (node (node (node (lf 188423) (lf 136348502524010) (lf 188423) (lf 188423)) (node (lf 96768164659336) (lf 1103478675124649996) (lf 96768164659336) (lf 96768164659336)) (node (lf 57729259987013) (lf 765702103586127908) (lf 57729259987013) (lf 57729259987013)) (lf 7986798679)) (node (node (lf 3288473609) (lf 8486484153190006341676) (lf 3288473609) (lf 3288473609)) (node (lf 1450033) (lf 6272523563778688778248) (lf 1450033) (lf 1450033)) (node (lf 16175079631) (lf 909834883848290372) (lf 16175079631) (lf 16175079631)) (lf 3309873)) (node (node (lf 50031738740763) (lf 8412616123096857378880) (lf 50031738740763) (lf 50031738740763)) (node (lf 1515701) (lf 8781541966586139164680) (lf 1515701) (lf 1515701)) (lf 51683154083866) (lf 1116987274648551468)) (node (node (lf 53330676293649) (lf 1117009263874195540) (lf 53330676293649) (lf 53330676293649)) (node (lf 869299194305118368) (lf 828759098391920660) (lf 869299194305118368) (lf 869299194305118368)) (lf 66527500755045) (lf 1035937874786959432))) (node (node (node (lf 352267) (lf 8486367050803601473564) (lf 352267) (lf 352267)) (node (lf 6862972516324592599178) (lf 1103478675795738646) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 58829040083011) (lf 891813892429758502) (lf 58829040083011) (lf 58829040083011)) (lf 3187075)) (node (node (lf 10134659219) (lf 8855337974269622157364) (lf 10134659219) (lf 10134659219)) (node (lf 16174686381) (lf 7305586267904576503816) (lf 16174686381) (lf 16174686381)) (lf 1080987069563076752) (lf 3277145)) (node (node (lf 1286173) (lf 9150503904843137646664) (lf 1286173) (lf 1286173)) (node (lf 102816351084699) (lf 8191020978444014092300) (lf 102816351084699) (lf 102816351084699)) (lf 15101321423) (lf 98965375500340)) (node (node (lf 11476967587) (lf 119853881704534) (lf 11476967587) (lf 11476967587)) (node (lf 15235375299) (lf 909828289865531414) (lf 15235375299) (lf 15235375299)) (lf 58830449360938) (lf 1117004867103031372))))) (node (node (node (node (node (lf 155659) (lf 1080980468130512980) (lf 155659) (lf 155659)) (node (lf 15235080355) (lf 1080987063388209238) (lf 15235080355) (lf 15235080355)) (node (lf 55530505183301) (lf 891795196571336726) (lf 55530505183301) (lf 55530505183301)) (lf 15906676909)) (node (node (lf 1663115) (lf 8412616103305648078876) (lf 1663115) (lf 1663115)) (node (lf 1417261) (lf 134700241584150) (lf 1417261) (lf 1417261)) (node (lf 120410282221763) (lf 7453367402570055188518) (lf 120410282221763) (lf 120410282221763)) (lf 3318163)) (node (node (lf 12013723795) (lf 954862082821095476) (lf 12013723795) (lf 12013723795)) (node (lf 16174817457) (lf 6125012661583527231496) (lf 16174817457) (lf 16174817457)) (lf 14698586323) (lf 3342697)) (node (node (lf 17594132414484) (lf 954873079279550536) (lf 17594132414484) (lf 17594132414484)) (node (lf 855786745484361882) (lf 5903651734897633214476) (lf 855786745484361882) (lf 855786745484361882)) (lf 1843297) (lf 864793392365174842))) (node (node (node (lf 1597579) (lf 1008926172627337306) (lf 1597579) (lf 1597579)) (node (lf 11611185285) (lf 1117012562409242714) (lf 11611185285) (lf 11611185285)) (node (lf 125907571875973) (lf 101165405372442) (lf 125907571875973) (lf 125907571875973)) (lf 62129856913457)) (node (node (lf 7527046286980976582794) (lf 9150593952646429409308) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 6936768500368374268044) (lf 134701315325990) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 15906480325) (lf 7453376411968333201450) (lf 15906480325) (lf 15906480325)) (lf 3293455)) (node (node (lf 99516339626117) (lf 8855473082258443518004) (lf 99516339626117) (lf 99516339626117)) (node (lf 3557179412) (lf 6272640657369000624136) (lf 3557179412) (lf 3557179412)) (lf 6376054807) (lf 85771235803164)) (node (node (lf 2214846491) (lf 8486529204579442917448) (lf 2214846491) (lf 2214846491)) (node (lf 1432179870104141854) (lf 7453277316283856453644) (lf 1432179870104141854) (lf 1432179870104141854)) (lf 57731139018789) (lf 900825487650652224))) (node (node (node (lf 10000343173) (lf 1080989263955099748) (lf 10000343173) (lf 10000343173)) (node (lf 11879637157) (lf 1103469878763061256) (lf 11879637157) (lf 11879637157)) (node (lf 98531217821732469624815622) (lf 101165808025632) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 2007219)) (node (node (lf 1433735) (lf 918828889097732140) (lf 1433735) (lf 1433735)) (node (lf 7449600047) (lf 134703328591940) (lf 7449600047) (lf 7449600047)) (node (lf 13893198023) (lf 107764488405060) (lf 13893198023) (lf 13893198023)) (lf 3260711)) (node (node (lf 2214780937) (lf 1035930175722405946) (lf 2214780937) (lf 2214780937)) (node (lf 12819308695) (lf 909828288926007304) (lf 12819308695) (lf 12819308695)) (lf 8120868937) (lf 954857688331354156)) (node (node (lf 12819095703) (lf 8855464088253328293964) (lf 12819095703) (lf 12819095703)) (node (lf 4362584112) (lf 8781343814799604269076) (lf 4362584112) (lf 4362584112)) (lf 4353927054535982596166) (lf 1116998268757737483))) (node (node (node (lf 1368199) (lf 1117024658312331376) (lf 1368199) (lf 1368199)) (node (lf 58827026571307) (lf 1103472078591655956) (lf 58827026571307) (lf 58827026571307)) (node (lf 4899512329) (lf 7453340379872779288612) (lf 4899512329) (lf 4899512329)) (lf 16712106168)) (node (node (lf 1187981) (lf 1116987273641803820) (lf 1187981) (lf 1187981)) (node (lf 62126769446929) (lf 8781280757807751200776) (lf 62126769446929) (lf 62126769446929)) (lf 15101173905) (lf 3350935)) (node (node (lf 102815008792731) (lf 1026926274868330560) (lf 102815008792731) (lf 102815008792731)) (node (lf 16711622837) (lf 5682263784414951669772) (lf 16711622837) (lf 16711622837)) (lf 122060489244874) (lf 900818890849321012)) (node (node (lf 864779649745649808) (lf 8486529211176512684116) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 4765294659) (lf 7453340371076686266388) (lf 4765294659) (lf 4765294659)) (lf 66528037642341) (lf 1117002668079775816)))) (node (node (node (node (lf 548899) (lf 119856096297046) (lf 548899) (lf 548899)) (node (lf 1351717) (lf 1117018059967332438) (lf 1351717) (lf 1351717)) (node (lf 97926090784102505085681668) (lf 7305631313796454940698) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 62129856929895)) (node (node (lf 81000833945388945089052676) (lf 9150503880653881835548) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 26941055082509) (lf 1103489671583268896) (lf 26941055082509) (lf 26941055082509)) (node (lf 981896882577490058) (lf 8781559997477323096102) (lf 981896882577490058) (lf 981896882577490058)) (lf 3227913)) (node (node (lf 1220629) (lf 981883680853770292) (lf 1220629) (lf 1220629)) (node (lf 3959857203) (lf 7231817306008113594376) (lf 3959857203) (lf 3959857203)) (lf 14698569875) (lf 3252619)) (node (node (lf 88521223397517) (lf 1026930672914841672) (lf 88521223397517) (lf 88521223397517)) (node (lf 12685107357) (lf 7453178237092054122508) (lf 12685107357) (lf 12685107357)) (lf 1859683) (lf 954865384912748602))) (node (node (node (lf 7158066364012550996100) (lf 1080983766665396314) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15369281669) (lf 1117015860944126048) (lf 15369281669) (lf 15369281669)) (node (lf 125908377182341) (lf 7453376403172240179226) (lf 125908377182341) (lf 125908377182341)) (lf 7584153648)) (node (node (lf 647185) (lf 9150666010240467468316) (lf 647185) (lf 647185)) (node (lf 8707709974640019669132) (lf 134701583761450) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1062962225558880396) (lf 909820590197129258) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 3293463)) (node (node (lf 810733704834072708) (lf 7379562422871689527354) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 103916265447573) (lf 6494019600652427411464) (lf 103916265447573) (lf 103916265447573)) (lf 5839167561) (lf 85771235967004)) (node (node (lf 4228112411) (lf 9150620998433449492552) (lf 4228112411) (lf 4228112411)) (node (lf 12953575599) (lf 101164465848332) (lf 12953575599) (lf 12953575599)) (lf 57181383196708) (lf 954868683447631936))) (node (node (node (lf 11074117765) (lf 1117018059967332363) (lf 11074117765) (lf 11074117765)) (node (lf 11879637129) (lf 1103489669972656136) (lf 11879637129) (lf 11879637129)) (node (lf 927851487757353094) (lf 891800694129475616) (lf 927851487757353094) (lf 927851487757353094)) (lf 134155586912434)) (node (node (lf 1695919) (lf 8265096202707324796972) (lf 1695919) (lf 1695919)) (node (lf 16040468655) (lf 1103512764146368586) (lf 16040468655) (lf 16040468655)) (node (lf 16040714439) (lf 1071967774337515594) (lf 16040714439) (lf 16040714439)) (lf 3195179)) (node (node (lf 270357) (lf 9150593969139103825978) (lf 270357) (lf 270357)) (node (lf 12819161239) (lf 7305766411889671651336) (lf 12819161239) (lf 12819161239)) (lf 794697) (lf 1026915279751708683)) (node (node (lf 35736342749213) (lf 1117004865827848268) (lf 35736342749213) (lf 35736342749213)) (node (lf 106115691421857) (lf 7453205263087864905748) (lf 106115691421857) (lf 106115691421857)) (lf 130857387704518) (lf 109960223178824))) (node (node (node (lf 9740205138888510980100) (lf 9150359765465805717532) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 58827831861283) (lf 1103486372243030036) (lf 58827831861283) (lf 58827831861283)) (node (lf 110514274869385) (lf 7231889380094826070054) (lf 110514274869385) (lf 110514274869385)) (lf 16376496316)) (node (node (lf 11879587985) (lf 9150422829054728552500) (lf 11879587985) (lf 11879587985)) (node (lf 11879702701) (lf 7305577260705321746440) (lf 11879702701) (lf 11879702701)) (lf 16174882961) (lf 3211591)) (node (node (lf 102815008776339) (lf 9150566950839874437184) (lf 102815008776339) (lf 102815008776339)) (node (lf 32439015923739) (lf 6272559594774731063308) (lf 32439015923739) (lf 32439015923739)) (lf 1826911) (lf 98961818288135)) (node (node (lf 1008911880453079184) (lf 8855473099850629562452) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 13624713411) (lf 720658410730946582) (lf 13624713411) (lf 13624713411)) (lf 13282160193960349040712) (lf 1035940073810214988)))) (node (node (node (node (lf 1204357) (lf 125353654517846) (lf 1204357) (lf 1204357)) (node (lf 55528894341157) (lf 131948912394326) (lf 55528894341157) (lf 55528894341157)) (node (lf 125907571876035) (lf 828753601236353050) (lf 125907571876035) (lf 125907571876035)) (lf 13503521126143666798638)) (node (node (lf 95118293082253) (lf 9150539909450900865052) (lf 95118293082253) (lf 95118293082253)) (node (lf 26391299260428) (lf 1103478676735262756) (lf 26391299260428) (lf 26391299260428)) (node (lf 5167988804) (lf 792726999885283370) (lf 5167988804) (lf 5167988804)) (lf 3195149)) (node (node (lf 3557007381) (lf 98963160743988) (lf 3557007381) (lf 3557007381)) (node (lf 12148170915) (lf 7305631303900850290696) (lf 12148170915) (lf 12148170915)) (lf 117112149942421) (lf 131950724382727)) (node (node (lf 103914654638221) (lf 1117002666804428872) (lf 103914654638221) (lf 103914654638221)) (node (lf 12685058221) (lf 7453205258689818394636) (lf 12685058221) (lf 12685058221)) (lf 15504023779) (lf 1026922978950807610))) (node (node (node (lf 2483101701) (lf 1117012563684425818) (lf 2483101701) (lf 2483101701)) (node (lf 1324083581831888902) (lf 1117018059967381604) (lf 1324083581831888902) (lf 1324083581831888902)) (node (lf 8412670170696942895236) (lf 828753601639006240) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 974947)) (node (node (lf 1187979) (lf 9150422824656682041388) (lf 1187979) (lf 1187979)) (node (lf 3288719399) (lf 134703329247300) (lf 3288719399) (lf 3288719399)) (node (lf 7449731147) (lf 7453367408067613327408) (lf 7449731147) (lf 7449731147)) (lf 3277083)) (node (node (lf 7822230220957683957892) (lf 8412616119798322495546) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 9002857885867424759956) (lf 7453250292487068925960) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 8120967255) (lf 1116978478823964700)) (node (node (lf 6375858207) (lf 954875278302806092) (lf 6375858207) (lf 6375858207)) (node (lf 12819325087) (lf 5903633724897170210836) (lf 12819325087) (lf 12819325087)) (lf 1099004218327990436) (lf 1026926274868150283))) (node (node (node (lf 13221798021) (lf 1117019160485757030) (lf 13221798021) (lf 13221798021)) (node (lf 12416491657) (lf 1103463281961631756) (lf 12416491657) (lf 12416491657)) (node (lf 1035941177349128326) (lf 828755800930730020) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 2007221)) (node (node (lf 2214731789) (lf 1008900880974135340) (lf 2214731789) (lf 2214731789)) (node (lf 12819226791) (lf 5682227753418909384712) (lf 12819226791) (lf 12819226791)) (node (lf 16174932173) (lf 891817186803892286) (lf 16174932173) (lf 16174932173)) (lf 3178801)) (node (node (lf 50029859676187) (lf 9150666026733141884986) (lf 50029859676187) (lf 50029859676187)) (node (lf 104465954029718) (lf 7453376393276635529224) (lf 104465954029718) (lf 104465954029718)) (lf 1794139) (lf 94567328989228)) (node (node (lf 53328528777233) (lf 1035944469373567060) (lf 53328528777233) (lf 53328528777233)) (node (lf 106115557105825) (lf 7453232284685629177876) (lf 106115557105825) (lf 106115557105825)) (lf 130857387475110) (lf 1008916277022687304))) (node (node (node (lf 1138699) (lf 9150395794262824747036) (lf 1138699) (lf 1138699)) (node (lf 90068884532267569981440010) (lf 134700107366420) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1663051) (lf 7453277330577507614758) (lf 1663051) (lf 1663051)) (lf 1818814)) (node (node (lf 1543675923) (lf 900818887292551220) (lf 1543675923) (lf 1543675923)) (node (lf 16174686383) (lf 6272568599774962565128) (lf 16174686383) (lf 16174686383)) (lf 1080977173958426768) (lf 3342663)) (node (node (lf 8043492070650799079562) (lf 1116998268758081600) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 105016045559979) (lf 7231790286609372577804) (lf 105016045559979) (lf 105016045559979)) (lf 12913148743045081579550) (lf 1026919680415924276)) (node (node (lf 2885984291) (lf 1008926169741606998) (lf 2885984291) (lf 2885984291)) (node (lf 14161600707) (lf 7453250300183650320406) (lf 14161600707) (lf 14161600707)) (lf 60480320979018) (lf 1080976070084001868)))) (node (node (node (node (lf 1204359) (lf 131950724382806) (lf 1204359) (lf 1204359)) (node (lf 12148056227) (lf 8855446081551400173658) (lf 12148056227) (lf 12148056227)) (node (lf 117111747322053) (lf 7453277323980437848090) (lf 117111747322053) (lf 117111747322053)) (lf 16040911055)) (node (node (lf 112711552966797) (lf 1116978477548617756) (lf 112711552966797) (lf 112711552966797)) (node (lf 103915728511117) (lf 134701181108260) (lf 103915728511117) (lf 103915728511117)) (node (lf 13758980293) (lf 101166479114282) (lf 13758980293) (lf 13758980293)) (lf 3162383)) (node (node (lf 46732801187861) (lf 9150593965840568942644) (lf 46732801187861) (lf 46732801187861)) (node (lf 12550824099) (lf 6493992579054663139336) (lf 12550824099) (lf 12550824099)) (lf 134154714382484) (lf 864776899690758172)) (node (node (lf 846764701413228684) (lf 9150566955237920948296) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 1564735) (lf 7453232280287582666764) (lf 1564735) (lf 1564735)) (lf 15504007331) (lf 1116994970222804999))) (node (node (node (lf 2483200005) (lf 1117015860944044043) (lf 2483200005) (lf 2483200005)) (node (lf 1433767) (lf 9150666050922397696102) (lf 1433767) (lf 1433767)) (node (lf 56630687899719) (lf 7453250305681208459296) (lf 56630687899719) (lf 56630687899719)) (lf 811059)) (node (node (lf 1695889) (lf 7822338316140471222316) (lf 1695889) (lf 1695889)) (node (lf 4228243499) (lf 134706147819630) (lf 4228243499) (lf 4228243499)) (node (lf 1695947) (lf 8781560002974881234992) (lf 1695947) (lf 1695947)) (lf 3309861)) (node (node (lf 86871553228934) (lf 9150539925943575281722) (lf 86871553228934) (lf 86871553228934)) (node (lf 12819308723) (lf 7453277314084833198088) (lf 12819308723) (lf 12819308723)) (lf 991319) (lf 900814492802809900)) (node (node (lf 14966595743) (lf 1117004865827684428) (lf 14966595743) (lf 14966595743)) (node (lf 1564847) (lf 6272586620770541846548) (lf 1564847) (lf 1564847)) (lf 61029942616135) (lf 105562445267008))) (node (node (node (lf 319495) (lf 136347495776267) (lf 319495) (lf 319495)) (node (lf 101166211170440) (lf 134702523580428) (lf 101166211170440) (lf 101166211170440)) (node (lf 7047028807) (lf 7453277329477995986980) (lf 7047028807) (lf 7047028807)) (lf 2039929)) (node (node (lf 3288604689) (lf 9150566939844758159404) (lf 3288604689) (lf 3288604689)) (node (lf 35737416622125) (lf 6493884492663606050824) (lf 35737416622125) (lf 35737416622125)) (node (lf 15101173961) (lf 909835983359918150) (lf 15101173961) (lf 15101173961)) (lf 3211583)) (node (node (lf 50031738707987) (lf 8855337980866691924032) (lf 50031738707987) (lf 50031738707987)) (node (lf 1581241) (lf 8191264170624869285896) (lf 1581241) (lf 1581241)) (lf 51683154018330) (lf 1116987273641295883)) (node (node (lf 123705863954589) (lf 9150566961834990714964) (lf 123705863954589) (lf 123705863954589)) (node (lf 869299194305052832) (lf 7453277320681902964756) (lf 869299194305052832) (lf 869299194305052832)) (lf 57731273498697) (lf 109960491778120))) (node (node (node (lf 614411) (lf 9150449837458353291292) (lf 614411) (lf 614411)) (node (lf 783720904639398026) (lf 134702523662358) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 58829979623499) (lf 909828290939273254) (lf 58829979623499) (lf 58829979623499)) (lf 3195139)) (node (node (lf 10403094675) (lf 9150485879449511854132) (lf 10403094675) (lf 10403094675)) (node (lf 106114751766673) (lf 7453160220494521352200) (lf 106114751766673) (lf 106114751766673)) (lf 1728595) (lf 3277151)) (node (node (lf 18143888236565) (lf 954873077937373256) (lf 18143888236565) (lf 18143888236565)) (node (lf 855787295844221098) (lf 666609717644263436) (lf 855787295844221098) (lf 855787295844221098)) (lf 15101321375) (lf 1080962875944468532)) (node (node (lf 12013838499) (lf 1080983764853276758) (lf 12013838499) (lf 12013838499)) (node (lf 8338874188302428700867) (lf 101165136936982) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 16175177957) (lf 116557561380948))))))
set_option maxRecDepth 524288 in
private def p24697 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xa2c1448b989b4701f40d7836d1b4605826ecc0e91a321a1c05183930c1237641ed4d6f878a037c1b682b918fe01f412b8c5303ee0a2436682768dd735bc36746b788b203a403e8aa502fa065c0b086b50d6e1c3c38586eb0da609dc13a800f000607dc1438c53014a095c2498337046a168c2108411190d37060a48c488d930a2412b8c668d4f011407482b700c6095c633807519b20a246bd85c308e23352220cc5b04ae327205ac0d900be018c0fa803b046e1b2438086a70d0a1abc05a801102760f942208d03194d322e64584b9191311c46444d5585721bc46aa8c1b17ee06bc03180e1008a01d407d805f193a36ec36487010d5e11c409d8529194d36ee02f82571b82316a6aac2b91b7607e403e805f1aaa1b1438786d104e60a246f5cc1504ae30926ddc1f900fa0ae41b682770da21c3c3628dba9bd3170c6024dbb80be0ae46aa46f1808a03840318c7318322fd402e8dbb015e37a4368870f0de201d4683845908e2321c644852907ce110a6f4cbf501f60db403e80e1057209d435182e302fa36aa689c58b1a2536ee5fa80fb035e31cc1b6807d057236ec0be81610d6e1c2c369827703ee379e629825718fd36ee022806301c201d404082b90d0e028c35182870d9e1c4c36c82e907860f1461c84df03d536de03d8db68d4701f4040827704ea07dc14386a318a515ce2b9813b0d5e1b941d445738ae636ea22bc06908ad36de0b28da384ee368c35b46e58e021b92370c2c300be06bc6db86e11aa936a66d486c89bcb0b0c0d7836d1aaa0ea4370c6c50e1e1b82698cd5504d634c26f1c25106b1378638787130d7a1b1436c821b0472377e2ed82ea9bbb06ec0684cfb810a33ea683c04b1a0d376e02f82389bb3095c15446a58d4a02d2341c05f0d05375e2828cfc9bab03cc6e9c4c301a1374617b80d09b9f01f435546ed8dda1a2a6e6c17d03cd36f61f58dbc9b9703cc0684dc9857a3552388c0f30e21371e37786f98e261be2388c08505920342246c08709191a7e02d80b50d3e1c44345806f00063562181c30301a137161ec81e68923021c2484dc380ce0b2c0684dc183ea08da6dfc0b50d3e1c44345806e9b7b17d42414dbb816a1a94371c70b0dc60ea26dcc36d075135666ac82389b6f0db41d24db58d1e1b6a6d9c3c505d9358e38586e28cff004405a8d630cfd36c638086d49b5f03f46d6c065039204fa6d5c1af00f636aa37bc6e70ded36ae1d281610dca36a638086b88d431a8405a4d6586da02d46b2816084e30db41384da78a0a15c42ae4da580fa09c26d1c70b0da5368636a87010d39224e08b811d1125367e35380b49a5f0c3c19346cd8d9a34bc1744d9d861e0dd26cdc35f07b5366612383509b2f078c1ef4d9584920d626b5c0e31ad5364e26280d09b2303843434d51817603046a84d8f87a203a40f34d8d861e0c926c5c70f0d891a3e387868e8d57017405a86ab027536263678d6f05d528ee31385c1147534860238d208d2f1c4c34b4d539aa60baa351c04f01411a0e05a86a30d061b1411d4d7b80fa017c0fc8d7b04e61b0c6c3c7130d9d361602f8d7a8d2b069c0c080b5011e1a7c38886948d83036414782ea8d0f020402280a08cfb011402381a0800b1b04364867d0d0e1a2c37a80049b071a8c05a4005800a01ba6c0c0b5088a1a8c6bfc70f0de135f636487010de935ee0fc82389af3064c0f34d7787d614ac2244d7581a2008c09f4d73811a0ba46b8c6971adf1c4c36c4d6d810e12fc06846ab8d561c3c35146dd8d0e1b72002c005088935ae04081931aa135a638586b69a6334c41744d5f9abe02d26b0cd610d81359e38886c08d671c4c35946ed8e221bb26b2c6b31ac71c4c3504d5f9abe1a9a0bcc08302f11ab6356870b0d8d3586388868a9aaf02146ab4d5f846e357634386c89ab7164c2fb4d598d9202d434386a69aaf0b4c140417b810605ea6aac1f9046d05ee082817a9aa702d436b87110d3d354602680a09a9f020c0bd4d4d8c3219d2103c655083e1462102c205040e193a6a5c15b030d199632b8d4a86c319441b086649a970c4c19b4d4983fe00ba6a3c1db07913516282855c9a8707641e446638ca2198a6a0c38107060c7c13f4d3f8c9e34f6014802b0b4134ee10582d504fd34e63228cfe84fb0b4c13e44fd85a209fa279c4f3017e13f269bc017005610ca14cc1fd053209f269ac3ad0701272e04384c707ea12424e3c0fd025d27164e289c70bb6179c4e649c793a217744e549c59392271c2f089c49a670bac698c6c11a5f1c4436b4d2d871a0e12695c0bb017e1612694c4cd1a4f07242c24d25872619ba691c0bf019a07a2227c069089d348603180e900e9347e3798d1d8e161ab268dc38b062a0cd2100c0c5019200ba0ffc1ff0402193a68cc0e90376079a68bc4d101a1345608185109a27130c0df858483e303a40dd81e883d707c405d81ea8ccf19443334d118b16130c27d4d0f87ae03bc1854d0d8cae08b42dd4d05810e0fbc6824d0b898201a423683ed08a1342603184c108e21142683c06301da11cc03a4d05893e12fc2444d03898211c42274d01873619ba67fc3950cdd33f623f855a99f70b541404cf9840609f267bc47f0bf533d623f856099e7136427680d099e304340bb4cef8a12142c0174ced8c760c92675c2e50c5d33a62b88ce78a0a156a672c2e50521) (q (ReplayFast.packedGroup 6 0x13c07182a3032e02826acc029020e0cdc11a4a85950a29d254eca9d14e9321e0fc82b518d71a8c1394c6998d6170c2388c688d4707e415a86a284eb09d461c80b5190e2cac63f8347028e2fd26aac3ed086d34760268d1981ce0282643c2751872037c15a80b5190e2e7c14581811bce323601d81f7191702346d08272990f30e402280e101be069c03a8c8718fd322603e828903ee1b32643c0e101020ad403e8257068e314c5fa828903ee01741398d870d4232240e58c8a84eb02d413a8c7f073e2e7c6438c53068e095c5fa814b1655321e06c828b039a01f40fb8be787921b3213ac0b504ea31fa449c3f307e2193a13ac1bd154a0d1c4768bf517ae09d40a18b2a8d6f1af43684275856a095c6298c8d051207dc01f82730da21af410d85a71a0e321a05ac275016a224a1a1c36d0d6d08e60c18cb4816b08e413a80b50686328464e8c3f17ce054c59b4be7974630fc1e28c1b030237dc15b844181b200ec1478d58816b09d41a18c1b04722e8c05a8441166e06ec0a88bdb0daf03f409f44418882036415b803b03ea0a3c11b86c31ace1a5c36b808d05d205f41e18d18816b32841ab8bf700f606bc07d80b50d8f052c59b443d80be08dc3638d5d1a3a1a446cf813b096201bc3428459087a0f945f340b5856e095c05a8c5a868709d40fc82b704720d0c5c7828b1aa309cc36886c99b1637221a1c1f9056e1a8c13b827306da0a2c5d8423984ea224c11c8343166e1b24656c153187d1b2636481bb155a23b4647c15117b52f9e2278ca691db013464746c9955a0d5c5fb814317b601340c988ed1aa20c741ac434384ea08e41a186c916a2054c62446df84ee361c36f46c983f20adc6e486c30d8e361c6b1827706da30441e281ab074d0d0e0fc82b706862d446e486c31b0e09cc1438d6b0ae705445f3434381c607e415b8dc90d86361c13b827306da0a1c1448c15009e02940508197151629d211cc27511260d0c13a8cad047230fc6508c9d1836069c1e2857284731b2411c8c28996b03e438746c983f20adc6e486c31b0e09dc139836d0d9132b61a18d551b8230021a1c2750686224e65a8c1f192a1bc615f86e386da07e435bc2770d471b446c5823686870114070827500be0adc1a18c1b194201ec0d78d55037601d435b86a3078632740f78dbb1aba367c6fa858b19591ade22c82b7015e341c2388ca5195e329c1f385c30d4f08ec6be84448d4732740d78573856e36ec3638d63074d0d0e13a82b703f237243618d8704ee09cc14486a706da37aa13acc19190a31cc63b836d057e06bc1a18b9f051609d41d2c6e30da50d0e60c8c85035e31cc15f836d18ee0d0c595857318720f141d286df1b0e09dc0068dab02fa039c35145739832052c5fa81bb035e0db42b9815103262f5a2b9c0e3057e079c35183c30da6358c1d243438102306464281af18e60afc1b68c77154a03843788d6f008a30e40dd8dd91bf601d40cb8bd7070603e444981f30d6e0d0c63f41b7836e15ca698c05f1a611b3615a86cc9ab301e46b9471380be356234ac0d70d29001603080048e1f0afc6d1470d80be3792138c07d04e11c2e15c8db28e0f01fc6de44b5896a35da382c2bd1af501be02d806e82c301ec0b0423780be08da048c079012109ce03e827282c701ec0b1416580f60592223c061088d11160308444811b01e4046444380c2110a224c061089108ee02f823a8277017409d408f80f2023a049c079012509de03e8276890701fc241427580fa09d2340c70f0d011af638786bc8dcf1b9c38647038dce1c1a380c6e70e051bfe38087048d7f1c0435f46fd8e161bfa374c70b0df91aee38986e88d131c4c35d40118d120042342c68500211a0634080109bfb0db40d782bf0749372602f8dc89b1f06f46c74d3b810a34ea27ec08509f909f6042827c8533021414c4d0380d2340a688c0f11a21122604384888153020405440a5810202922dac6530b690ce632b83388677195c19d448b810e122a247c087091d0a16042828484ff021413f4281810a0a0267cc08519f10a0e04282828a37195428d445180d2114203ac06300e9028e04080a28143020405040a78102029a09fc065027d16ce32985b28b77194c2dd45b78ca616da2dcc6530b71147e32a851e8a33195428c451d8caa147219bc657066d0cf632b833c866b195c19a4cf1810633c20bbc08302ed05d6041817488a701a4229445580d2115268dc6571a3537ee0228c8f832623b2644c0630962034416d8c8f09763222366c6cd04e51b263648cc09bc3181433746a78d4e33026a8c0bb009a02040978d5101460cc41978de094eb12ac33748ed81c6020405180a103ce37ec30483930551224e071808106da368c0be80a30142079c30483930cde195c32a8a75112623b26fdc0e30102028c05086091bf30a8c3374df784ae316a6fac4b908e2329a343c04501c2020434380a3025e0e5c6f0c60905511b3e02f86d11bc21b3a6f9c28b175937c66f8818102fe2dea6f8cb9703062f3a6f7c25717311b1615c86c4847330940fc807d0572095c60a8289047209ca36ccc4502fe2f8a362c0df078a0ba211cc6cf0e261b64368870f0d8a0114070805f0572019403a82391bde037c6e64def85720ba41e28dcd98a2170c2388c4c8dab09cc36786d50e261c0436c869d05d202341e18dcc9bdb) (ReplayFast.packedGroup 6 0x372433986c30c36361c646830a847333040fc8238996b2d4465a8af09a672bc40bf8b189a2f186c3394c3f82fa060461f80ef1961333e1898334997b096464e4cb980ca071c0684cb78b1607ba11cc239175932c60dd8dc4847308e45f14caf95fe0d1c5a34ca58102011406884d900e932361438272991731ac5894c7787b23092635c259184931a61a18b508e1f0d0c5d840f9998207e438780f917c5314e14f8c2f854219ba60fc2871aa1306615e825918c6333466285a700861a72604c2f91b21300e0328ddc97f306bc0d68c0097b7032c0f34bd38c620c2a5ddc0cf09e918ce07784f70c6619ba5d3c58b03d92cfe1e18dfc956706643374a8584a6314a51dc3d3037a079a468c39b0c060aba05ac0b518fd1ade16681cb1ba90a8e0e582a28d3b07dc13986b704351856098813902020cd205ac2590127024c6588093016a32722f8c893086d104615b85c10c4e1852151c2db1a2d09d62668454816b024c612827503f20adc05a828b01260a8c0c085f10d3a00f45a38d07198902d60498c2501262eb41518093016a10445a3814d028e2f8c5fe86d5838e1b5a351c3ed099a113a208c0810546069c06f8275056e024c05a80e1008a01d4155c14900c601f402f8bfd038e37246ae8d9f0962034416d8ccf097611c46644093816a0aac0498c77192a104462086d50d462cfa36acba718ee0af460f8c410302035c367825718bd1b3e1468c8c8823104459f834702962fe234ec03301aa322a208cc95174e095c62f82a7051a341c2088d2108e232f438285c31971104665b8bdf0a3e144c4684093855602d413a841101260d1c5f4869d028e2c4a34ec0df183607e415b8b8f051609cc12b8c1500761b3c619409381261a741a3814717ed1af618783708d3b0adc0fc869d006617c234ec347028e2e1234cc4c11515024e06f809317462cdc0c082570d3200ec62d4699856e095c6578c5b03ea0a3c04686990d3a1af46c586dd0436377c6ed40938daa052451d8a85030200f406f828b03f20adc1398db10d3a125c0494a8598d637ba36ac1f901be0adc2f88ae31bde07e415b828904e61b3c5da45f181be06041458c8a882309d415b82ab016a104460d8b8f182207e414580d9037a17c458980f10da917c612b8d8f182a05f4646441184ea0aac05a82a3174630fc2088b3702960d1c5fb441181b20adc12b8d8f18b605f40fa828f0076023434c869d0d7a362c36e821b1bb60bac2ed8cae84eb306413a8c72855702d420882ab167e17c43518c4091db130422746a3828e0d1c5fc45f195660d1c3518bf902862f7a155c411016a0aac5568b370be22f6c1a38bf70d46051c61f46a3837a23b22f8c34702862fda155c411016a17c41558b13068e051c5f442ab8be2037c5e980b505561a8c1a3814718120d1c02680e717760a1c05080a503322a125ddc1f9056a09cc3828d730da216f42e185e30d1e30140378d0b0072300a545c3ed089d1a8e0a68147068e2eea2f8c411016a0a8c5458b13182206f44768bc5068e050c5f444118be231dc64a82bd008a038403a8d0704ae11642388cb7197a317c65c85a70086170c1f387051b0a0a1c36180a50d76124c20845f1808a03843518c73056e17c25f8c2b70b82189c6998dda8be301d4683825708b211c46528caf18b6329c02185a703ea170c1f38ddb0d861b2c35d86f70e06104c22385310be11a8e02280e117a61a8c03a825708e230cc60a8c2f05122fb62e1870497a709d460c4a9d8a5604ea351c06b05550f4601482348557039c05a827505460aac1a383d10d0f052457f43d1809a095c1e8819904ae0ad40fc86a304e60a1c1448a9d01490f463438d90855707e415a86a304e60a241558af1028228ea155c25717a6050415542a384ea07e403e80b5073e0a8c06e83d11b1203c41e882a304ea02d40de81f90daa2eb41a3814b17091b5606e82b500fa0a2c01986d487a30f4462283d1016a0a8c1a38be782962fb2152c2a51bf10f4615180dd04ea07e403e80b5037a038c1e88d77176705445f141ff83fe08d2567cd611b910f4607181bd07a2079c0c983470d9b05440a58bba85570d1c5f842a384ea07e403e80b5073e0a8c1558b97051603645f342ab8556036436642ab83f201f41cf82ab18d22b8a155c39f01d22b3c155804900ea11c46f98b61990e1c12567c0e903f20ad412b8d8f1bda05f41398db10d3a2b3c018808d18d62e62567cbb300e90a8e13a82a316323114070825716c230d2151c275016a06f41518a5311da2bc42e9cb47028a28ea151c0e3016a06f40408063008a01d456782570546174c03a870508e2321e66685c319912b3e02280e3190e0a1c1448db3014928ee1a38afe8ba70a1c6c880a508e2137c25584e109a607bc0688d3905b6174c3378acd14762b3a366cae30d9a095c5d64b6185121c140228dcd00e9185e30b8b609b77130422b4db3850e36440cb8a9c9b5712ac0524da3957619ba6c4cb9718d30a2c5f34bb383f237b415a82730e0a31a46468bb50d9e010c6838bb29afb0b6c26780d08d9b07e415a8ded1aa10aae0fc83c900fa3224366828b17310a9e155866d054d1a1e070804d01461824154839701c2013405180750d0e04e46bdc103040d35de6b58193050e1b341e181e69ae70ad46c4827298d707e415a828918d535be1ca819c8547))) (q (ReplayFast.packedGroup 6 0x12ec2df844498130c4c1cc833698030dec13e4bfd81161272150c2a101ca02925fcc3ab06320dfa5fbc09f03452fb62c885aa97d316443214be7844a0cd209cc0ff02e904ce09c801702652f5e32485b2979f141c1034bb38a0e146221dc0e709f10d9e1b38666852b01e403e8217052910c6218801b08752ec607380a4975b192c2dc4ba78a0e146a5cfc31507092e16283851c96c30c1c31a4b5f8846147a1f8c6490b6a16cc02b83f108652d461c8866e967f0c4c19c4b2b885216e2590c5e70cc12c66200851895e305b42b44ab3861a0c9a1f1c30707c52a46094851c950b166c2cc802e8607141c2b342f385e60c0a363c61d0c361b1a529c61d01a128ee0f081df01a11c3e1728292833315ec33b867305b60662384c4230a311c161cf83c88de30b540fe827e8ddb01fc03c84988dc701fc03e86328d9f0be41ed46c989861b1e27880d08c67164c2fe461780be1bd46bf8d5d1b0600246ed45d38102038c068457380a2028a25ac0f1174d10f61f58463074b1114376806e868706fc0788dd28557017429584b51a3e04ea14fc03901ba11a4037429d808a028a11cc2cf0c620666262862281f3020c2be857b01a2007c0bb40b5838204140ba40ad8c1212ba050c56319e1024e07f81b9031a05d2047c17502f204342b3406d812601b46398cbd166e32b464e8cbd166e02b40478aad01aa314c5d1408f815a03bc65e8b3718362ab405a8ba3006603e45fb8347196230fc65081950586094c62d81f5046e02843618d5d09621a5c348808f00de124c22c863281f332f436340b587b203bc03d8d6b03261c2414e8cb11942316c5fb8bf9058607d401b80fb087902b665e8c8f166d028603d805f058606bc6af406d812602d407c80d3015a036c03680d503322e5c6228239009a185c54882bd04a6314461a8ab30142028c14384a90d3a169c625423982a22f3a0ccc19904722eb46b58193009a0a8414f829d0c2a09ce32a866e847306645d941b78d6e19ca0ccc199171e06dc0a88bc483330af40fc8199036e052c5c283470e1d06de15e8d8883331b3415e83470dc615ca056c093191602b407c80b5012606dc11c8b4701f2034c05a809304aa011c03a8471033209cc590419981f2034c02380930332185c6d1423981a6096458c80d715c6013430b825914a62acc30b8d8f014106de0fc82ab04b228ea056c1b7015a1c145a341b7815a309405680f901a602d404981b7037608e41e981e703de162c1d2834303410e961668c0884732d1c11c804500ea11c42e9434383760f4c0f782cd057a07e40408c8d197102b605a82bd03f2024c54280ad068e096463440ad81f202ac05a81f901260f641a18705074a0b3436480ac86871b3c0a28342874b0af40fc83a516a11b66293813a8d9f096457f434384b22bc20dbcbe3028a2ff207cc0f9036e0d0c0a98c10868706dc07c86cf06861b5436c46df838e04fa36cc15317cd0d0e05a80f9036e054c15e81f9068631221d2c36d074917262e4864e8d9f05440a98bce836f03e405a82bd012606dc0a88bc518ee1b3c0dd814b17d11b3e61280ef03ce05f40c98253171e1b3c60a41b7812603bc05a82bd03f206dc36c82cd037a07bc2c586730c62307c18546d9812602d407c81b70db206ec378814b18011b6607781ef0d0f162c33b43a5874a09da0dbc2bd03f20f4c1ec86df198103e605a81b701f22c645a38b130de22d441a3868685572c645788d33028232bc65a40f9816a024c635825501d60af407c804704b201d423885d30556020436c4b21972e30d46288c4d051a2fb2155c0eb04b20aaa2e9c2bd03f2321c6608d8506da36ac36140f984aa0af412c80f9059a174c075804500ea11c45b082871b2202946b784e1061528ee5f1814f18890aae0238075057a31140d382aa8db32eb46228c6303021b3a2e9cdf1173d03e636c80f8836f02d415e81f9012603bc2e9870516262cfc59082bd03f2017c03e81a5037a06ec0df8b5115fe2d7c1b680fb036e36da382c0b50126095412c8d211a0e11c451d819316561c143788c19182a0a345c74b2b81de0b341e981bd03de13ac185828716c128ee12a82bd165628ec5c78c15185a30cc01d828d1a71174e0fc8bb116262bc45eb817d0ba632d25ebcb4701de32c40a28afe976331ac0778bb102fa096407c82cd07a606f40f7858b17ae0684604c39b1a1e18c43394bd780c632925d8c0ef04b22ec40f381eb037a08e402280a309be01d25d8c3d3181208e2590c1e702fa064c57186cf1642094c5a34b3f87a62d4436fc36d0dbe2cfa5cfcbad0d9e318a51dcd2104aa03bc59586f114761c1615e8bb118ce336401d828d0d3a1c142d385c319a611bc66a4b2b84b2011c12a81990c2a19546174a8584b22c4a05ac0b516562a140a98c38954b0fe41fb864e950b02d45958aa501262a1406a8b9f02a2314c5eb4a8598fe024c05a8b2b02a22f5c6de8b9f1b8a05f45428c85068e3702542c2bf0d9e2a126e2c0ef196237060a58bf49b7b2a94629cc531ad5359603e82bf1ac936ce1cc83349b57361c13b4c2f833230bc6b54d8f853e19ba6c4c1f9183e35aa6bbc893086535ce00b813e9aa3065c3374d398b4e1a72384c1bd1af1066614f81991b21185e1508daa84e7035c5d640ad815e02b406986d10e1209cc143830b0c4a18c430b4c8d8afa) (q (ReplayFast.packedGroup 6 0x6fc25a47b7871234d2046c1c501190a6616982988f570e5c6c44795838a02823bdc2d119f11dd6246848b0a0e0fbc28e40038b8a000a3b4c16d0ad219341c2475580f601f46ce474f89a20b5406847438b2a17f2376c4bf09150a5614a876886eb043c19542958dda01fc03c807d052a181c2ff86050fe21fd43a185fb0bfa183431f867505260e7c17287ab06e21dd214ac29500f201f43f686090c021d3c424884505260b943db807b00fe01f42fd85fd0c1a18fc33a8375075a1e5214ac2950eaa18243bd478b86320d423aac6e30ea91dee37187f08eeb0eb43c547698dda1da4302877b0dc61dd2713c3b10ce938961c08387071a34ea711c64b0ba9388618a838b070136161f384469af30a24362400589960b54311400380060012670cccd19a217d464f4c3f881630fa66dc5e90bc617b451a4c0793e2102c4e649a98bb617a42f389ae934f26ac4d489a6811b0434046429d83ea0b0c11b40e181c20a725d6c5070ad12e560e2813896c7167c01744fd840613f25adc1bb01c635e258bc39717592bbe1cd8e2288bf01ec07d81ad0cfd114629985390a7e27921bbc6590cc103262e2845080270324009846100ca018c22f8b0085330ddc14c4013828a004a064c01315de050c034806501912bf617283cc95df004c031806900ca051457e47d58c921472380c42917ae1472048c28f01210cbe38086b0804307d411b401380261184009806900ca0084064c46b180d00860a5801380d2018c58b84590faa0cbc2b78aef0026116471080c908b23884010866e95e7117c2328b528027004c2c64aef80d2018c577845f15e52c5e5a2845f16952c0e233846b19b52b162308467158913de0fc8712865f2c5c230832e894f0af46c2432f962e11ac5ca832f0b1601a45ad8c4e8193032405c84a7160613da5adc06500d2051c6034b5590ca0b943e2432f80d211ac6704013803e004c1978195025d2c5e5ca8b630b1601a4032806316aa117c57e8149162d06460c8812e96ab162c03280631602052458d445b96b6116c5aa4e238c0619ba710c06900c638845a9846516b53886031845b08be2d5270fc3930561008601080130caa194c21b4b6380d2018c5ac845f16c538760b683190701386e31d8326972b2e54331883d0a762042704c5970b69303e32b8e088d2b01ec34a4b958cc6386a5c6cb8d181e060c5ca4b8d830a05fc5c64e1b8a9a14d44104dfd83ea37f2581c021002618042ff8434874b0e9456c818316050e960c2817f15ad000e00780030749383e1c78e0e9c3317fc2d94e178c0e19ba6dacdb505d51f563ea88110a9e1f3a3eac5390a7a1f5257dc14915f538560a08afa977338540a3814d177138565e5814317d5384e6ed86ad027538460f7839503d12fde1cd8bf69c1f05b40ce4e0d80d2019c705c6190bad38261cc866e9c0f019c03283b906320d625d6c60704622eb419a4e0580d2019c701c5970ba9380632e8be89bff019c03283b106ad37f615b8712800b00146ed4dfb8c9219341064df9850a09fc6fbc3191beb0e341c04db1838204fa35cc3e708b6110a34dc1f508a30b146ed42b5808a038403a4271899e11420b0c0cd017e07ba046c5631a9d00061b6828b011a0584000800d0569023635c8d691b621a6c1388003011930be1c7866e856b0ad46174df3835a03ec09d4ded87fa193a50bc39b033e068c07f8d4e937b196c4de89ff0af619dc339839f077218344a48a170c7618dc1b985f702aa11dc2b549bd8cb2196c50986391be60efc1e089bd0ade15f440f881d1bd926f640f881d0ce6183430f80d1142e26f431b8cbc9be7196c31c86591426207c40e86770cea15bc2bf857d0c4237b66f680d09bdf05fc1e64ded942e33f44dec4e713792fe61c48bf89aeb01946ba4deb8116062a6f3c3890cdd379630c86729b7736ec23a4ddf8b2616a26eec3b10ced37662f38dcd8b56371e31b86609b2f19b46cb4dc5837a30b26e0c66d033e067402680a49b7b165c2d94db78bbe36ae2c885a89b47183c2ca85f69b430e6c304809f0559363e20b8427005d362604080850c0e08c41574d7f8ade16226b7c39f0ce92e861478ba09ad7021c041856a9abf17fc3374d39842e3632699c22d0b69347e29f881699b308a41534c87872602040428301190d33061ca80810106330223dc47908f619fa66ac5930b55334e1358bbe9793021c041857b0ad52efe0428bbf19a606040c18bc899a72efc040808516de05fc5c84cc183c6067a65ec47f0bed32d60438083194132c66588119022e1db2658c71b023a1c92657c59304d632b623f85fc994b0204041819e9943141c2b64c8f8a0a33d2646c56f0ab9322e1cb8c6a990f180c1564c8584d60dd25dfc081010a020c5c48c0b030a2efa63bc033087b12cc21e4c6b844a0aba634c081010630345c5818517812d4632b8b5098cf0c3c1b9437184d60dc2631c2090416193a629cbb10736028a241c4b307d611246e3848298a312dc1f585c5089131360778c4b837a0342624c0ef037e0342024c04900e926b62f585e7135926a62f085e50bba26a2622c5030ab930fe2c985ac98730b941e34c3582962d92617c28b185d30ce0298134985f02346d08da4985b021416980d081ef03dc07d8b66984b12ac052860309f1307e0858d4e9833015c01746eb856a0ba43758da4982b) (ReplayFast.packedGroup 6 0xd420b5c50f02d63a8c7cdc6d10ad93a8e2b38569091605ac10045019d4614044ef4f919f2218d27cccf8f0c9d3e5e18783709def154477b4f9586aa3e4e084864e925723bc135892a9f1f0c6c7c74f91898a13d27c7c31d005d3e3626184f48417082c1424f8b99de00bc091851a9f1319341a84f338a8a3cca7c3c055086604d4189889282030404081864e9f0b0c741a84a179476034404b8a169f0714342454f818a7e26527bdc54b1ef53de67bc85490a66265a7bfc9f50a66286a7bec0231ed123362a5853f11993dee29f89d89ef3277429e89889eef234c29988da924f17742f389269ee709947b94f7582da15b27b9c4770bf93dc6472821712513dbe49685e911fd3db6130804904b53dae2ef8a3e87c70d941f14f69802a04d477a4f6791d2085c4964e8985ca3a220b3c38f077a059c1c04f6587763d8e30e86748d8f1b1c3394ea38a063a8a7a6c5db0c1e3d32775c3bb1dd60dfa26ac4e709aa0342501c53f14053d862ca85f89ebf043c28d4b638b3a2d8a7a1c20f1e853d7620c851c9eb7043c7ab4f59842e0cac192810f0c7e3d0c28e4f578802147a7aac21f045600ba225c2430b3a112c2ea4f53889a17527a8c2db05ae175a7a7c6191bca1adc31a4f4d99aa18ac1448f409e9709947a4c60d0bf13d1e3008c2e9d6f182c337478b86323adc3c54f4582aa06721e8c05307a13c461728f109e8710042d64f418b2617e279fc67509c7134433b44d389a6138a016c02d0a213cf610b8324994305b46504f3b912610d279ccaa508ad3cde2058dde9e6b06740cf804d02693cce2a7853912fd3cc62a4853313193cbe3068ec89e5b13242464f2b845a16da794c56f1de13c9e787805103413c9612485d49e4713f41a2837e9e4311fc6d14f1f85ca18aa78ec4270b6d3b5e08e83269a830eb46a04da5871e3b5a368c4c909151a060fb86810da2369278dc60d0ce93c6676881550aba15bc7384f178ade19da78ac5ff1c113c4e2ff85ba9e23076c1e64eff9dfe156a787c19d0342038c0524f0d809609726d8c6530b2e193a2a3c22f0b7513ee05b80c509f514ee29d8db10aa211444ee453b8a76151c786453b93a6279429d89829e1b26942978a089e1704fc1ab4f098b2a183c2fc4f078aa214fc4884f058a7e2462781c3810706021418f4f018a72236a77fc56f1c913bf6041808507053bee29c8a009df302dc06081ef19493ba61c78ed102d23ba277bc53f0aa62632774c38f1da23ba40b3813e863f0c7c190802e9deb020c04081a09de7166c1064d41870602146a04b55875a0f723aecb550eb93bc61cf86769ddf11fc6744e679cce12ba776c2c904fd35061d68d4107063bae16a86749dd30c641dc8eb706b13b9e06785849dcb0dfc69d864e9abf194c6af4ee38486165c2e84e5989fe190472c4ee188fe125a76fc10f1c613b761228edb8baa1744267844e9ca318147284e599cb2147276cc089052539761728e5c9daf05b47684ed581120682769c1551da30c641dc83809d9f0c641dc837e9d9b194c3028c2e9d970b947584ec985ca18b2763c5970b6d3b16147832a9d870fbc2474dd9842e3762760c65b0cc13afe2148ebd8c0a16ca75dc6031c813ae61f786ec9d6f13f41bf4eb38c923aca75ac38507020b4c13f4eb3848a1762758c1d907993abe2cd82210b693ab62cd82230b693aae12183589d4f141c02b80530a39278e75389e29d530c641c34ea78a6e275a752c2dd1d113a8e28289dc8a031404500497b881610244bd4ea184861e2a74fce330bed3a7610b8cd49d3719142e746ff8dfe1bd274cc3bd0ced39761e68297030a0caa4f0ce5d13c13a5e18383da9d2b14dc4834e93841e16d22a3c5310a8e263273dc5971cf53a4610b8e2c9d1f05541c34e8d86560c9c320863b0a2a169c3304e8b8cc624aa744c1cd079937461848dd09d0f14c44884e85809e02a23b4c38f0ed137b61fd8dec9d07083c7044e81842e0caa71bce370dd939fe04584989a6b0e2418c8d349c4b389413f4e7d809e028a73dc2430ba939e608f8d889cef0ff42d04e758a1e05cc2b44e7381120ac2738c3b90ced36266c485149cb7396c5154e6f87ea131c2454e6d84520aa2735c07504b939a632a8e4091fb179c2f588fc9ccf12fc2484e6586be0d5a049c0930b19398e00987e48f4f004c3d34e61821e34ba72fc39f0cf1138e27180d09cbb14dc4ea4e5b8a5a283a72cc10f064d395e12185d69cab00ac00d81349ca703c40cf4e4b823e34ba71bc3fd1c9538961648e248417082c71b4d6f8c1a35ba722c30d1c8939462108dbc9c9f0d4c726c1c1020a05da725c3ef0b6539261d686769c37386c3304e47884238aa722c1551be9390e0ec818a9c830e343374e3f9a2a193a71ec0cb03dd38ee2ca8e398cba190a71bc1fd0b6938d611985b89c6718fc1934e31841e0caa717c11f064d38b608f832a9c5708a42dd4e299116179c4444e2585aa18d26dcc20305a20a126dbc1d912f136c62a085430a5a265a6c4c641064d000615c80009acb06bc6b24d5981fa356267cc5dd06ed314e2038db6855706d41554c4d857e36e207cc1c501f102463258e24807700ec0484b0388c22c0a36cc1b50db130960738c24935b17744d64849859a3132385c0df0e151c1e2598706908b06ec09f47f5820a36c23f8c5db17d91fb60738c52896b)))) (q (q (ReplayFast.packedGroup 6 0x2f2441b8b4588fe137c3fe4ae1968a198c0408ae1010e2d5c42885df0bb61f9c433886120c22d4c24ac49520c713843fe506189c2009c00a87fd0872417e23f905d996a20da5acc56b16b220da5a2c85906c62d123eac4290faa2caa82dc02b0a1a3ffe2b68fff0acd416628f841f1ded38d6303842f1c69413615780e50145249e2cd822316550df61be864e86230e5c11282a882270c440898326924741344864921924e24842f08922a09b102c4824faf9b861742466c63f06492246448811d1199371e6e385a8919b194432b854b1235224632a8657120e224432886550aa22772448c65513a6224432886551f5e2772448c891209a194c322866b0ca219543348145029e05444ee89d5205a233482c89d7157a2a1c5498a5503c206ec12c825104ae0aa42ea85d1089a0b546ba50598caa19444ee904d06ed415e0f1858c9123195432b90570a96224408b890688cf119c56344a5894a10e22b9c0e7095215ca82bc6510cae246c328865513ba047c44f5055914e047c4f250538ca6194432a89ee93c7152c329865513ce13ac4f185dd13c1414644b811d10ed27be4f589f50bb627c24f4c61d0c69279e329865513d217842f389e693d3194c32a89e90bba27ba827c8ab0bb622ba826c6510caa195c826891b023a2772826c54b0ca619544ea85e70bd6276c4bf84eb209715444e950498ca2195c823c11d125141160df8e48a0870df43ca8ee4a083183c314503f8c1a3d0281ec097056140ee76890398fea0d6281bc6551a0140d61358ce4a06719547cac35106aa071c7ca813e8d9f0e4c1d886cea0630c4c5f3502f8ada2e542b3502d842e3732815c60d0c5102a602680a89c3f08a43038e1ea05308a4813c6070b6940962148518876b13441da4fa3838a3e8a220c3c50572110280dc66d033d231e24a828d118d3f5e02a85188307181c7eb417fa036060c0bf50238c0a16ea810c0ff020615a2667c35d199d407e04282d51f914076335819ca03706140bf50198cae193a80bc257202b3e146d65013942a14cc4f846a78b860b0c3534c1d80fa01ec60e40038976000a808c0d500dd138e2718622981b0b541424455898211525e6c3b30ced2f0e078858c9727179c6ef4b8b96f22f340c08bc282ff2e4c0bf8b8a8307060c606500f90a21d8410b8784a01b1db43a38217100136be6838daf06be2bee0a98afa95f3054c0a48af8a01700a40975009861e0ca221ac02708693ae624f8eb8a00b04040974daf839a40146d7858ca00f0e540cf5005829e40125a4c55916912d665ac855916ad40166838153039a16348028ae982922ba2802c1c90a36142c09f500198c609f234cc46d0d31229600b88a49fff07140ba46eb83ee0a243754c8996e22dac6448b6e914b00ac21a487d914a076c43e4db5808e04d26acc0e903dd2d8626383f508ad1a6e2e0869b0d961c0c2f748cb8c2e1114007c00b001e1c4a464c3ef0da123162ff8b60918715ec2b448c181ba36d403748bf9182198c29f88ca9177015c11a474587160cea3a0c74106ce232a3a0c741117e23123a0c35d06261d043a2824306a20d5419a88c30bce17ac46488bb089640041158f551ffe356219ac22d0b2e0cd4801c66d0b69400619a8fff8cda3d3a45fc5dd0bca178446188bb119208b42ff85bb0846152c45f4ffd825630221fec6490ad215b41fe86d09ff704ac5d34ff991a6151447048cf8aa2152c4674f77919a3dda7fbccef0a313fbe1c88fee9feb0e441168fee9fe708546c64ff186b619927f7c35b199d128e1c9830107bd10ee251843a973309941468b989fdb17142e08cca80231bdc0084dbf80b636fa35cc4b90d713fae07680630396374a351c46d0d450f3e1e7866e953b06d454e4fe79fce198c408855110413fa611a825c9fcf14e440847c58cc61f127f2c20f04b938660ad8da6907b108c70c4811907a20427f1c5e10cc120f6331853f10793f8605182b09b7b108c6de4c4d835e31327efc09f01590f8e1c883e29fbb181c7154b2b8c0a2caa01dc0d900753ab63038eac9d8b03f4422447b80fe11ea698c26d1a610bfe76283cc85e30bfc17880d09fb7015469b81309fb316742274fd7845238227eac04700e92f9e1cb8be69fa7188433a4679847219e27e8c5ff1e9e35327e7c5b31d5e363a7e6c3970cdd3f2e02a84329f9303c46c94fc78cea0b547758383021605da7e2c30f1893045c1934a538c36294a1dac2cf18910ece1da83b301a12d561c48b549a67165c6994fc38102021c2574fc18106021c2b64fbf85b618d26cacd9506a510b62ff842d0a8d3ef62cb8edb84863b6a7ddc599083a16ca000c0d900013ee63c28d8d0f493ede2ff842f0a8d1f5e2a885530fad3ed61078d8c9f67192c1a94fb18a7e154c3e84faf8aa625fa7d6c39503c6068a7d5c5030a293ea6283850b1a9d38f605e8e3c9f4f06e46a74fa580aa04d25ddc0bd177505a601781691e05317e1cc81a3033e048462f4f0184d60a4270acc65175e0a3464f4bb99e022382576cbb9162a38545764c91883a142428e4c5f810600ba62dc083010a0e125cccb9918be0a2c62d4c578bfe16d25d0cc911742315a7d1c1cb07013e861648280850707f41414f9f8386353a7cec26b1b3916e6247859907de16e2751c301056124ae1698284891324ac45a43fb87f6122236fc3550dbe) (q (ReplayFast.packedGroup 6 0x21406a87c917f21e941af806b002a009442c845f060e098c11a88c510c218342ca826688bf198c42c82550ec2021406a87c917f21e94433886107d71654307826784d617e212ac2390cc603543e4835f00d6020417c8c871c3e098443388510486176c42c40d58cc61e14040808501aa095459182fd160a1e9212ac0d504aa090c70542558cc61d8406a808510b2117c13383eb10c20dbc3d2826b0c62095222fc663002a0094428900f046a21843318761010a0dbc3d2826b18b216fc7a043eb8cc61d8406a83c30b46194c2ff886104ce0b7412683eb04d61e94597832887d703543128239010a0a4c1348463193509a601985f320221c0c34942678cc62164430859501aa17fc1b787a504d63d2431a40d5878608e4331805b00d6031406180b7010e0204042808310ce2b9c3b0830b05ca2c7442c88610c46183c65f8cbb1932308c5d58ad709660fac135826704d20354019845f0f4a2fec1a78ea8963b005401282431c063fa2573c66310ce0f0c58e88510bb621641218e23018a030c06080b7163e0e7c5734b1f8cc62c8c58587a4963b181c1148af71c1204da585c785010202141e38d8d05ba083c1534b059f6a0a9a56fc38f194913ee30284fa8473198c11c44fb89f62b6e2108fc2905b1e44135882c892b09ac3c8847f0f190ca618c8c5a84ab09542e085bf18e108e6194823915ee2c74042886110b21d8456d836f0f4a09ac56f84950bfe2c7c12b8b2c95b70ca411c8af70ec221841b787a504d62c2c56d824916092c2e040808504a22c2a596cd070b75125658e885910c2031406180850c46219c307825584aa32aa11ccb1d018a030c042808304720d8469a830705f2218442c87a50c46219c3b0826b0c1e2cec655824f04ab170c63a4239963a0ca404280830cc6218442c81370bfe0bf43b082550b6a125432583850f4a09ac11c824f04b22c7a11cc085166a16fc11c8b3a84ab0ca43318b1d026e0bf43b0885910c20214123825515be09ac1b787a4892b0ca43318b1d026e0bf43b088610bfe216432985b50b7619247e08837165a1ff423f849504d61e945718b2f985e2c9a596c4e5084210a442087e70a82202a24ac087010a2cdc1278494964f0dbc1ce41378cc6216443080c5018602dc0408023002a021404186230616219c3d5860720522c8c11485e30c1e1e143d282af0b761f9c1cd842108460ff439b8137101620dc08f815b178d2c961cd8ca49647021404183191a592c7e63685c319352c7673d832895bf2cd42e18b2695bb2e345c54adb8102021456e8b1d15b60a2456f4b1d85160a3458f4b138bfe18d2587c2e5161d2c4612885d4961f09ac6494b0d8c96400a57bc081010a336256bcc790b8632ea2bbc28916e10e965b585a716ed0ca61d28328888b30fc23f905d10150e9633183a515ae219c6a6885910c20dbc3d28445049e0bf42bb44458cc60dbc3d28ad710ce21841d28d4d10b22bdc33b8081010a11143b082a70496405c1ab44458cc62b5c4338851074a353442c85df0fce13843fe836f0f4a218457b8081010a09ac2228b0b84962e8257bc081010a096412b8251054e15de2bb826b0ec12b5e1d2836f0cc61e944288081010a176c42c8b0910c2096412b835d06be0a9c80787c90ec209ac1728c54874b0dbc33187a5018a030c06080b7074a216412185d50c962b5c570cd7506a92b5e040808504b2095c1ae82a70f0a403c6c643a587620dbc06080810046005404288510f4a1f242ef85db0fce219c43083a50aee09ac3b0860305fa0a9c18882ad09d6095c3c2839b1082356439b812f03b6045c5e5457790a2176c43385df0fce418c222c49520be111224ac087010a329c2e18c72888b124c4288027002a021440584390816328c2e18c6e874b02040428251049e092c153876104d62e821b7c08501060cba194c08501060ca4197c3b91d510ca62228ae1010a2c2c2e185bf0cc621443d285df0bb61f9c43384eb10c212545868329065e2c9a194c0c1016e0204042808306de09ac3b08c870c060bf41538311055a083c3c2839b03da1cdc1d28328865f021c0428b3716662cec259834f0ce22bdc59c80fb035a14ac2ac8577065e2a7224ac0870102020c56b8b1320c212545874b0d86da3d02585c66310b12c160428b3095cb02140418ae4888b11145824b0984861754583c64b06a12c1606280c3018202dc12185d50c962b9e6ba835895cb0e241c14445888a199c4308087010a2cc45a38ae50bea2d32572c445010e2d1c0418b0d0cce19c46b58b49106d2b8e042808307162e7a222c36308891bd63ac885b04d61e72222cae110a221842c98ae30c1a186443385e90bee218457186711ad620dc2de808109660fac22286ef0dea1a5c6ae8ae7094e11fc582855915ca2cb4124824d164600ec5a04b058102020c5838ad704920934582803b16152b9e043808501062c2459c85591e052b8e04080850bae092412682a70ec22b8c57385f515bb2b7458e828f165d2b9e5738b43051e2c92571c087010202145718b99166d2b86570866301062c440428b3514a2030c05b8b5916ae19c430c8b4f16ba219c1b6866d0f4a379c72087c906161d841728b3c96b3020c588808716b13c0e2b5883696bb020c5888085166a00740138015169e3c0c1b687a496af021459a808716ae2d742fa886096a7) (ReplayFast.packedGroup 6 0x1b6036806b0bce17b42f08d1f02221f742cb8ebd0852152c3e641118c0a2b6a056c06b0efe179c2f685e10eee1d9c728877880db04dc1238269039a01ac043808100460054409806d0efe1dcc3b585e70bda17843bb87670ef2165c3be902908fe1ce405681e3025e1c6c5af808b19622dea056c76505ca2b5a036c13704d2073403580c1016e02b40f3806d021e3bd41c7839b0222179c2f6811b15fa1ee43d4811d16be1eba08dc10f0ea21cfc08e8b5f0e8d04460438081010a1c5c3e1882f0fee1e743ac83cd023604446c682df05c60f24144828f04220e8c23d8ba280db04dc05680c1016e079c0368327061e1114462419580d620bc2f3882880db01ac09b80ad04d20734036819507061eb43fb85e10fde165c8148afd117d0e0e035847f0f7e216c2f08853079a165c17290290ead065603587b3105e1784415859720522bf43a5406d815a01ac09b8087010a020c0ca885b00da17841218852832b01ac09b8195065314fc40f419580d604dc06080b703ce07340618087010a17841c183cd0f7a165c814830b0e7a2f7c64a819504d60ca43c343838c4e3a7a056c81303c602b41c180150046091c097813700d632c45af83d30bda045c39043d3822e1cc21c1c0150046091c40981e3025e09a4043808501060d7c5e08bd917c61e5c1e983d707062f841b687910f1a11fc3cd479781022dcc0438be3010a2f645ee8af705161d5c3a5847f117d02b600a8023048e204c0f1812f026e09a404180ad105e1cc408b835f1782056c46283ad15c902b640981e304d2073403585e70e5620a408b83271a960c3405687968d9f0d7c367481380d6030405b81ef039a2b0429f88129583117c2c44137818202dc56081ef03d20e541af813695af0f343b248d1810202144684267802a00941334ac180d62ab62758fb0848f030405b824703ce0e645568d5f018202dc12381e7073207bc77a812b155a01ac40085eb158213ac3e64ac18a9601aa556c247018202dc0f383991dea04ac0358aad100f20042f3854b100d20062a58800955b030405b824703ce0e6477a812b00d62ab42a587ae955b091c06080b703ce0e6477a812b0f560734035854b100e2bf43a348c580d61e5c2f3879c90ab17742f38854848f0e447f7835b118a030401183d3048e3c2a462c3b107b51d4603587590bce1d42405c3911fe109a606080b704d2020c04381e90b1615aa27dc53f0a961ffa134cd6b0b16020c043856d0c9a0304011813f196a02dc0f7839510163da2035c06b0cc609a427d883690170d6c1d883528e0732d400e8081004e008c00a80250d2513ee4208cb509f51a4e0988c5f026917ce00e8081004e00540128c5e88bf15bc6ee42698cc609a439b806b1082117c1cc85f31fe204ac27d45f387323be227dc5451015117e331806b04d217cc3d2873710820204041878509f6066c6528b25021e0e543b087c903b6351c17f845e89f7198c03582690be61e9406280c1016e07bc349870305ba0be43b08f01201e0c1c27d84f88e07198c1348737018202dc03581ef072a0ec46cd46938cc621822f9c737088b0e3c19442698cc62184331806b1082074c06080b702fa07a41348081010a020c23f87fd088a302c2f98ae30f4a09ac3b083970c1231aa2f9c17d004600540418785025e045c5de44459082074c06080b702fa07a41348557018a008c00a855902b61e945718785025e045c2c28bd084d305f40438081004600540418c1102b637c43d28ae3025d099e17e823484ab09ac7a0406b8cc601aa056c38918b501ae056806b01ab031401384eb089d02b606a82550ec221845e48ddd015a20dc2b788251bae1ff212ac0d500d6330439b808517f21e940628087004e020c5e48837089e21840ad826b16a6306a06ac0d5073e21843e48867018602dc043808506de1e9412a8267179220dc05687fd104a141413483cb8ce615bc67e42698c1a09a46ad885084d31eac58540ad80d6021c0408027015a11b4476425580d62184062802716a6113a06ac06b10c20314013808501063aa43d28bc90cee20dc22788250ade141406a8b450f92219c06180b7010e021412a82678ec20c2c172826b19290956043808104aa311467a880b0ffa107c0564255810e02141b6815b155a095206ac825179220dc2828087010603545a98c291582056c12accfd0e6e1ff411cc6091a0103563e48867018602dc042876106162c3a035c0d506ce01ac06a835d04aa21643e48ff5072221442ed8867026f0ec474b406b81aa0d741898be704aa2b8c11c806b06ce1e9442c876104ce0e7c2f98841026e21442ed85df10ce1f9c430826b04d2083c27087fd088a1d0a134c2631b660b7439b81d9079504de11c80d504aa0f0c1b385f310822b8c3d2835d06262f9c3b0806b018202dc04285a3045a21841318db304d60b7409b873703da0a4c31281d904d2118c61e45f381aa2b8c11c825507860d9c3d2835d06262f9c3b0806b0be608b443082631b6609ac16e81370e6e0a4c272808b0ff917ce12a885910a2176c2ef886709d61f9a133c0d506ba0c4c06280c3018202dc133445f810202140418b8706da2e42133cd7506a5095606a836701aa08e40358ae30f4a0d74189824317ce098412f876105ba083c780886081ab198c06a87c906be09541d88b0884ab08e433182550ec2))) (q (ReplayFast.packedGroup 6 0x37f46a981f303f22dac1438b6f0532300413e83791d69131e26380690b8230b45b781f9094e2fc46b382890d162dac737849f16ee0a7c56a871784ae2dca381c34716e503260648b788deb17141f384bb08911a4e1cd8097034517ce3008dc08b9f034428ac4c31a2d13ee18480ed04c512961dc838b0f1512562a589e08623180c17e8310888b2c540a58bea87c7052c0a88153176d0f5e4678ff887a70f4c435811d10d10f4e08b811911610e0e7bd8a2f06cb15144f9433b8afa345a134cad315921714553426780ae10e2108c0510ca619541f784a4832b099c157417f82fe17042e18aca82ff2aa42df8aa2823703b47ea41118b2a32f206ac5970c3203542e740ad8a0a3232036c24304c101ae1c1873c803b01ac040808300da044408d817f003a02b40ca87730efe1df438185e103361de438d8597177e40a41358738832b00740bf811b00da01ac0408023002a020c0ca870306ca20bc2f685e10fa620ac7048ec72036108c098419582fe1eac0568369003a046c036806b0102020c0cd880b07c617840ca822d1a6619b4302833b0c9a3f04394874b0f661fa40458716815b007403680ad15c61e4438185f310161c7424a8786815b0074088806b07ae1dca00ec11100da008c00a8557003a08443b180ad15be04ba108c01d02fe046c036806b0102008c00a808315c61e743cd85ed0bc21e243cc822d1ca23824763878d2036108c23f871d0262084200ec557003a0f4c056c06d0102020c0cd811b022202b413443d380da00741b4817f023601ac3d583e30bc20654699866d048f08b466741958102020c0cd872d10a6334c3a9401d82360444036801d0102009c00a8025032a091c3bf8c5f0e61091e0ca817f022201b4035801d0102009c0118015004a17b42f082470d250d96116817e848f020404182470e361de43b3901b1b79091e09587210e5a08b42118ec6832b043c1b4817f023601ac011801502fa056c09781310f5604dc0ca85e11a9604dc2ab872303a60d947fa824686cb1eac3a9874d0e7a165c6d78f2a832b1d6437a83d30fed04de302813682ff046c03580c50186030405b817f088a2b8c46284fb032a14542f387190e62056c38f810f0e461f0c1b2831304862b82391c1d1030d1c7e08d84fb032a111457188c500d614542f387190e62056c036835d18d11c66222806d0be5145668f806a89f7046c0358cb5100d111608d811100d61dfc2f3877687c70204041819b0e621bd45df417f80d605fc42585e1108505fe42a806a8237046c00a806d0102009400e802718be01b404080830236066c381901b0222008c00a8773164a329409a8739071e1d8c3be826b02fe1ddc09b876b08fe33dc3a1860d1dc61de20bfc77d00d617ac657876709c21daa08dc11100d6046c0bf83d7996a152c3b6417f80da046c38183d707c601b4040808303a211141ae817e888b01b43818444892b01b45718703196a1e3c08c81d1088b0d745e543e3823632d4392806b0a621c9a1ebc80b0e3e2efc5718787092a111413587be87071c7c123c7bf0f661eb41d18786823701b4123811b07060f5c24a8ae3088a0f8c3df87b30f5a1ee46578786888b0f8c39e43d780da091c08d838315c6021c041849509f611143a087570e960f5c39d44458a2a021404187e90f1a11140ad81d118151456040808301161c5c28a879b03a2056c5c347178102021441681d1172114560458087010211fc0e88b9689f71ca438e872b0e461cbc6578718892b0204042860319150f5e0ad81d108fe30421d1c26b07a50e0e123811100da008c00a83828237091c088806d0046005408d8383825e09a208dc3830bfe091c03687ab07460f5c391872f08fe021404387ab0e321cbc571871d04d617fc05b8015023601d43908b3708d2125a1ebcae300da021c04183d70e821d5c39d847f02b630440e88b510e790f5e571806d010e02041eb8445011612543cd847f172e07445a88786892b01b4040808302b609ac5c381d116a21efa222c78d04d61fca1ebcae3010a020c1e9878d02b6302c0e88b510f590f4e0438081010a020c0458ba3171211fc0ad879a87472b8c04080850e521fa43a5808b105a2e440e88b510f650e0e123811100da008c00a813104d22b8c3d583830e521d2c4168bbe870701b40888247002a008c098826915c6021c04283830e3a1c8c397871908fe09ac1ae8c9c87072b8c036808101062efc108838310061fcc3cd87570232022c0ad8b6687072b8c24a847f0e8109a63b9871b0ed61df423f8210848f01ac27284e10fad04461348111048e0054011832302fa04bc0368211196a01ac1c18551155a209c41c847f0fd508460438081010637c41088c11030a2e3a1c1c4e520b109a6088806b00da09a4652838f0102020c0cd810f0aa2154c1c18d2f0f250e0e2758d2f0f1109a629f8726848f0c8c00a8023026a091c03680810106066c658806b10020c9c1878e8d0f1e0cac591900c848f01b40888323002a008c09a80810106066c65885ff064e1904187832b041e16ec200851506de1e3a108c0870102020c6f88bc48237108c5eb8518822301ac27d806b0222179c1918023002a046c0978d1f16be3ec209bc4291f85046e03581110bc201b404080832036066c652810f071e0c9c187832b0f323a0c462406d826e01b4088c32900d5) (q (ReplayFast.packedGroup 6 0x2bc5b685c500062d941648b6f0a521cc20b2c05f16f212ec0018b65035a0af403d80af034e2db2083c05f16f212ec0578b6d0b8a000c5b281ad00f60af434180df80be2de40018b6501ea007c011803101a6034426184bf16fa0aac5bd40af80be2de40018b6501ea007c0118031015e034c3538b710596370c06f8dd5097e2e045be8b7b16fe16fc15540af80f6000c5b281ad057a041c02f8b7901ea02ba083c05f16f2000c5b2801f004600c425884bb17020b647e4810581a203b4064c4c715a902c602f8b7900062d9403d81ad01ea0af4057c5290d5500860108b6c80bf1304001802b089e11c436c405b8d5a129a004c6b51b1607e411b4003805600245c0805b058602bc0048b8105b22db416a8b6f03f20af4001871d1bb5000e057800917020b645b6805f020a2d9c16d8b7505aa2dbc1b682cf16e21a9c00180cf00f60af407a802b0d86362c35985cb1b05016e057800917020b645b682d516de07e41678b710d4e0b6c5ba80cf020a2d9c0848107057a295c2de85c916f213dc6d48dda801302bc0048b7105920b2c5b78b6d00b61b0c05885bd094d02c602d86c3015e00245b882cb16da0b245b781f9019202bc067802b08ad016e0828b67015e00245b882cd16ea0b245b7836d05962db40fc8003019e0af407a802b1b0e1acc13b81650bea15da004c05b16f200245b680af019e00ac120845680b700245b680b115aa016c0828b67015e0b5c5ba82d116de1a9c00180bd00f60af407a80310976367c6b286dd02fa0a641e183c503ce2da214cc6a705da2dfa058c10516ce02bc0048b6d05ae2dd41688b6f06da2dd40068b69078a1a9c375824b16d500263538003020a2d9c03d800916fa12f40588ad50d121a9c6fe872680130af400484bb096e17bc5bc8b7b0b7a1a8c1fa8b7715aa2dfc388829e8013017c3538003020a2d9c03d82bd1b3e1b740048b7501622b540068b690e16189c5bf40b1800604145b3807b057a02bc067802b01622de40d3c5c50d0502c622b844f0b7a116434f40098d4e0a645bf4003815e033c05e810516ce0af400f8023015602c40d881a7035e2df45b48b750546003416b8b8115aa2db40048b790e56000a004c03100122dfa057c0af0e062dd227bc1af057a03d4015836d09ee172e0b284b30aef155c2488b7a815f04145b38107015e358c1cf80290aee31345b742c385862de2057c0af020a2d9c0d7807b057a1bfc5b6805f03ae1a942bac023003e00c4258872901a1075e00f80230062034c6c940af820a2d9c0d7839f020e03d400f8023005200c45c085cb01a6034426084c3097e2de45be8b7b0ab202bc37d87070aee2dba057c4c316fa12fc5bd8559015e35a437e81630aea05f42c381d71a462da22e5cb810dfe2db42e586898b822dfa2f7c4bb096e1cb22e5c10516ce06bc1cf86ff16da017c08382bd005215dc5b781f906da172c13b85f516f613dc015801f004600c425884bb09162de426988ec8b9701ec15e80f50da6361c6b486a102ca12ec25b855716f2272c5bd4577850a37d413f44118b7e2dfa15ec2bd08222dc415c869a888f172c32743a59bea13f41c342bd803e2db41628b810062131415e41a5806204fa06fc2cf1b2502ce6ae84a6806300c45b885ef0e322b52018cb7f0bde2b540068b690aee2db40d282b701be00c422c847108e62de45bb85c307ce232c05984b90d962df437b81c9088e01262948b64806302ec2bb8b6d056e2dfc2f78ad50196341c03a8049074a006400d803116d607d43708ddb0d861a2410d8287051209fc5b746e18b7a170c6848b788477318c14240b3816615dc5b685c3047515de2bb8b69001a06ec36ccc3515a915de2bb81470e3d1a9e06f80dd16d2003456a42ed85760bb234dc71316e917be61a815303762da22bbc02115a9131e0a38b68882309345b942ed8c4e0bb2004c069003a034461682b305ae0b345b78b6d16e207e40048ddb01ba1b2c37384110bea131c5bd42c3899e115a138c2d9099e188a07bcb7707ce17ba006c00d004309445b9400d80422db45bf801d01d2018c6838b7708ca13140068b7907ce03dc5b78dc505aa2dd41a18b7d09721a9a07bcb6d16fe00345bc85c30042341c5bb8465003a03a403180f701960b6c5ba8271094e2d9436586f71b0a148c3fa8b7d16ce32dc1e186e084e3372436586f70a523612006c471001903de5b68fc9037a06e45ba870d16cd00365b68021001a2dbc0fc8b7f1a0e03a4024807516d60e9400d803104e216f425386c30d122dcc10d82590aed00866838b7f16da2e045bb80f708ca1c5c01040f796fe189c38d402196d60e9434d400d899e03a403180851b8a0b545ba80d118060b0c0df81b916ca2df407b86d90d5e35740108726801300742e185c116f235f45c04007836601740038d830d56362c0068dda800f001c0048e128e630acc1658b6d03f2376c3568df28e5f041c7c9472d96f62d845bc472b88c62dfa394c0f101da2da40a98ad48e4f1c5c5b5472580c603ac06847119ac208ea15ec2b7057a2dc43888b6e87eb0fd468147219126306238fcb7306922d9238ec5c316fd1c6e5b8871984b22dca37fc34916e517be2df8b77074a117460a86ff0bdd1c4e1a28b7289ef01f427b42998c4e170414c807d00f600245b78b6717e20dec169828705010a6615b805f0e26) (ReplayFast.packedGroup 6 0x1abe0ed88a68d5b23f47b746ab861e3b5a354ca311b6e22ba353c6470c9a08ea344c64b0ba20d2c33a403181e200c2243c48720b505ae014816a835f1a246a64001835e0002351c6091c8d03de2c380f68d43182402f42718b9a09c2006c0f3001912fe4f39052806700cc808443b897e10ea34fc5230d71185e30186168147064c051417b838205ea34dcd371f0d0eee1dd8fc682d30e3c0b4416b802e05aa344ce0d1e9d1a0e2a88efa8c2f0e4c75145f388823de22f7c3891a810fb62c18e98800f0fb400345cb80a635222e4c12f026601545d945c58252048c5b145778c0640da2bacee90c1230ba2a3c35f07ed14ae2c08d168a53091410644b989723a2a27bc23f0486188a263ced106320ee472744bd82b6157225cc53f122d12c60878f44894f090c732449197663ae418144838ca6385a018c4c50061118e08c8dea8893181c1c982f91cd9111610b8bec852f022c14b444385620a9c1c68c0c8883154c29f854b12fd10867998f31130614f44e9441181de07ba0c2c3b103090fde164867687eb0eb41648e4887bb18346bf867a87b7198c46d43a7919a16aa1bdc1a303360e3c7d442f781be168469e8019025d0bb62be861f0ce50b2e210902285930f741ed83b50ce90b0e552844e857b00640148130856702f45ed42ab866230ca14cc19f009a06720f6c053009e0682071c0b7018207b2051c0e3009a028a13bcaa508a5002e0058cdb04ee17ac2f28a3284ef336c51c85a319b63daa120c6030be508de0e58d4c83f3142476d41f585ee27a20ebcfcf1d5e2a146c78546836b165c78e41b381ee196c4fb413b83a20f2207bc65b027603dc487863b0cea0ee40d288d512820e7c1b889fc81ef04ec32d865913f63b8c4fc82430cea19cc2bf880f101a15f41df80d10aa6262c03984ef01ee179c8168dcd11aa083c0d6c2fb04b9069e1cd819c82cb330c64f836d184d04ee32d813b02ca27da0d2c397044a333a0c2c39106263fbc1ad8d9907b50596310861f0aa6196c406880f1316059433883c1178603420b2c6770afe196c406880f19e504ee32d865913f5041e2bf83c10ced04163278359021204fa07bc9bd143d037e015801b025d03260648119023a21d2064c895022e242a057c451015e152c825400f801e2ea45cd8289174902ce4578117125902c633683da815f114450484510a8a2772055c319183d01f657d844480bf195c7e6405d883e147a02dc1d105ca310462185f5187501261c7827280630b6c6254021830a110200fc39507bd003e0078c97051a3182007c28f05163172006c2cf17a5002e4d389ad135226ca004c3150e89000e001871b0e2e2dfc0058b81003a018c0768031001213040688b6b00422dfc31382b30d4e00345b485c103ea376c5f88d8b05121b6c5b7870b05a62dd2005cb7f003a018c07680310012130406886a705ba00345b482d905aa0b6c5b68b6f16ea0f1438b8b6b191234c4375400981da2dfc00e800d16d2018c0188b790012002c5c084c501a20b6416a82db16da2dbc5ba84a71b161b6c6bc872680172de45bf86270e2e341c07b400981da2dfc00e80630062170c2df8b6d17020b646c9400787ee1472001cad5186a0694015805f16f200245b38003096212e4259807d16f9000e0018b65003e008c018800b16fa001c0078b8109a202ba007c05f16f201745b685c500162df4003805b0092000c5b282bd003e008c00781a906862da2003c04900ba2db402f8b7900062d9415e80b1015603245c085c5000e2dd41698b6f094e1b2c37b8c510dea2dec6828b768157012402e8b6d00be2de40018b6501ea02ac3538b71059e0b2409d8b8116de1abc2e280b2819301240018b65057a03d416d82d516ea2dbc0d98dce816301240058b7d00122d9c0018b65057a03d42b28b7b00fe02c40648b8105b62dd40d986aa819302c40048b6700162df42b28b7b0aae012402e8b6d00be2de40018b65057a1714003848316ea17d41698b6e816301240058b7d00062d9407a80ab0d4e2dc416782c902762e045b786a90df2037a024c05f16f2000c024407d96f61594248405d81620b445b7807d057a0b2c5b886a700062d9402e82d716ea06cc6cf86e501922da41e281b3074d037e0048b6700be2de42ab85650e0e2dea064c00d15aa000c61a40b180162df40018b65003e008c01883430986041202dc01f004600c40698dd28017016c5b6800b05ae000c5b281b500be2de4295800916ce0af407a80b10d5601f45b7837b1b7102c602f8b7903ae2e0420880de8017002c001800916ce042c1a9400b80be2de407a800316ca2a7435886f700b62db40da852b057a09340588b7108861a9c00586aa816309445bf846315a9016e0838b7100be2de40588b810b8a032402f8b7900062d9407a82c916de016c54e40c981be0322058c10716e2000c5b281b500be2de429582bd01ea0b3c0eb86ab00122d9c015802900fa01fc5b780b116f5041e35380c980062d940da805f16f214ac15e871d001d02c6265828502e61242007c617001e1122004c009020e2e0400f802300620b3c6e58107098a2e02004cb7100121a9c2ba80b0815f034407680f1019100263538107170202bc5b6800316ca06b402f8b79057a03d401580cf05b60b545ba8b6f06da00242e580b0820f041c5b886a702c9041e083805f16f2))))) (q (q (q (ReplayFast.packedGroup 6 0xdea3d4cdcd11791bde32a851d0c9e100437b478987363bd43c04715842e22f20aec8bb04b901de339860d00ee1c7400e87a90fc63c7c39f40778e8a1eb432a82390e3a01dc38a87a90f961e243f387e317921f4c0ae87de8e3b1c7433947ad935614fc4c747ab8e8a1cb609586f881cb0eb457283890a8d029e07280a68027004c396472980261ca237ec0130df91c7e009871e8a1b004c28643f580260fd238ec0130e39172e00985ca876b004c1da46b580261ad235cc0130d71171600985c48063004c01843f780260fda3d3c0131ba11e860098d6c8e43004c39045cf8026173a3cec0131f311e6e0098a848f2f004c7e8479380263fda3c8c013203d0bc600982f08767004c1d9478f80263f223c6c01314a5075e00981d682d3004c0b4478b80263e2a26ac01309a91e1e0098f8e8f03004c50b44d38026134a3bfc0131ea90c7e009831e8efb004c6c74777802637123b9c01318591db6009884885e7004c17945d38026174a3b5c01314750d0e00983428547004c15146b780261ada3b4c0131ba9034600980d08ecb004c679402f802600ba3b1c01319dd1d7608b8e1a8eb315ec738475188fe356a3a7c57b11863e0c2b546c7802619dc1e086c6811f023c2b5474d8c1a397a3a4c01305da2f323a3c9a1135614dc4c747458cc617ca22fc45f09791d0e17e87391b4207f4169c285181a0b4c33a473b82aa09946ce43a7842e0e9a2a3c0130762151a0afc7e702bd1cce70c89968e63182404f82ae8d93144c70d439192be179c4b042e78ab615bc33942c980261b220afc39102bd09b63068d5a836f004c0db867482bf004c164415d8bce11fc5c986331ab6100c206826f04da183430882e702ba33d42af86410ade397c1b9415d82ba057c33f42e785ce18ba016c02900591cbe1878e388def163c2d445678c9a3dd21f8c3f10acd149e009857b17921c741adc57b0ce508961ad86f6818f004c3b48af104f6143205ccfa70345028e20c851880fb028c0c9812f1af604ca033c72f027d004e0338dff002501a6300827280cf0d7c0094065871e3872004c2250011018e30390368027004c034806700fa02e42eb860d00c614fc399862880c714fc40e401380d2019c03e85d50c92198c00980630fca208442e84751d7201a403285391022137c3fd80c70ace20cc6eb847f0a46149c60240c78ade15ec6eb883280fb01f433188570a7e206205cc07d0026383433187db0e8e215a03ec0b906c601f205cc7450e86004c39880c70172019403187e5109a1cec3a481db102213ac185875d15f11cee03185bd00ce1cec12e820f044a1e046c68e070f411cee16e82fd10ca1cec3174749909a1644031873100ce1d2412e82dd07991d26426806300d2004c3f28f4308e91d163a1806900c61d1423a84230cc6208429988088e8b1d0c3318e628e87196467c87451fc61d0a3a2c7450e8f13ac2a888108e8b004c29f87ce8e87004c03480630fc2211c23a84230a9620123a0c19d0fda066a39ec39b05511cee2f385db10ad1ce61cd809f0c120ac2399c5e71c0a205203ec07d00ca019c1ab839f039a0f24398407d80ca018c03e405f8c06017a398c7330f821ce439888108e73161c7f347338f8a1c443dd87331d821ec2399c06900ce179c70187b48e6313ac3d343f587120eb477e83f48d4f0b4c35347018c0a1c02086c10d1e1d1cb632a81010a2e172a000c18100011cae1c6837e8e5333bc28e472788161272209c06109763602020c5130082104a38fc64f0a1b143c286802e8e3b19dc018858c8e3719b41dc8ecf1e9619d238cc6031d9e0ee438bc2790e27138c33a47118cb23f8a385ca1b087e28fa383c43f15b91c0e3bd8d5706a11bfe04082a70e911bf6042874e8df733345d78c9f198e319467088c6876b19d41da867686b73bdc29c89a4859337741d8835b05911ae630386b91d5a363a37cc35d18111bde77b89970a9e2822046c08d172a146a37ac64b0ba11bae04f86091ccd02d61cd80b5112e14cc44f46d99f6a3822321c0bf019a079a2fbc57b0ced17660aa856d175a13243ba45258bee0f2e30683ca816b0e6c45685d9016a0e5c1c68879113e21dc18785251cc2146a292c8ad111e13fc28388a30c8614946eb45d98b2616544548183115502d605a84e507361b6445488af072e21dc1c68879061e227c2ec88ab0cba176c5f48dab0dcb100472c45d98dca1762373c3bf1fa51b961cd86d90dca22a22ecc0b507361b6445487330e6e19ac26f84e7111617a42d4840120560bb433986750afe146406886490c9a0b5c16185d88dc3142c09746d9885219b47154521a04a192459540b5816a1484351839b114e227c29a888a8a430e6c45486e10736229c44f86d90736227c1c68879114e0e5c43b85210dc20c3c32185250b1114861cd86e4816b1b841cd88a7072e21dc1c68879061e227c05a88a90b12148429286430dcb164c45646d98a42162205ac39b072e21dc1c68879061e227c0c188ab0cba40a42c7864b0c86141445183fd02aa02d4633839f0cea3ecc1ac824d0db11b861cd83930d5f1abc43f46d9873619b41148443888638aa360c03b1ae21b0221ac01508691b4e08b887a8ae708a417e8f130c6a110e756857308851b2e04082a68d87038415346b98b662a1411985ba8d6b0874113802e8d63414408c81171219) (q (ReplayFast.packedGroup 6 0x72c0684009801217742f385c90a7e284a2e4c0090bce090c2e4853f123218dc37bc54b13b518de189835d06a20d540e3813f01fa042428d45c98dee00242f385c90c6e14fc7e289488b931bdc191817d048600242f385eb0a7e26544b4811703a2152c4ed85c913fe352c4a481a90e32236237bc6f70012179c2f5801d0a7e22744ca86f585da1b9c37a44d19bba134471343058762377471383e1060a134416780d08e7f19343c3842515211cce4ed89190d56252237bc0090bce1ad62a8853f140d097e2f7825e8013002435a46c7824a00ba004c5e10df618ec00e82ed0dce00241d88ddd0afe0344225c1e5060b0d7c18283e0801317b4004863b0dce1bdc12186c70e6214fc44c896713f225140e88d4b0792045c1cf891306ba112a398c319077239c41ac857f0fea04fc1c380291bf11b1e373801d0d8d1c66382831906b21fd46fa45c98caa2f3c5d385c901fe0ff4080471580da0b6c2388e568def1bdc35a85e10df714fc50546f78d6a17b431d801d05da1b9c00486f58ed61b4e2c6857f0ec91b1e2bd867707821d9235ac53f14191ab6310861f01a11a2632a8ea703fd112e121835706a23e1400e844b0f0e04fc03880cb017601b412f86b5061506b603981ac8c771544501463787560d7c75045ef8a6e112c121807100e61e1c1a88355077e32e229bc44d0c3e395a279c54b1309139e3008c0e8957078c00f415f8cc6057a22fc319039207141d28358882739341ac4391914a1ca21c5c5051c010dee77485ef075a0e246ee8e2720862fe21a0c65519fd06a617f818a82cb045c195415f844a00240b286770cea15fc30e815e82cb0efc1e0815f835201de16486c6801300241b080768283043c28f407789421eb4004874500ee057c0b288ff022e0cac367814082cb179c33086370c72196c2d484011766059422f8933071239242b78ed30ab905963ae88f882bf05940af800882cb00243d685e70cc218dc2d5820f1fdd002633183910cc612840b2800900ee1eb41a0841303a2045c1e48afd064e061c1cf8e45117901de03b888b0a6e221a004c4a10e8a01dc0b2838b0caa19bc3d6837b0012179c33086370cb61c6c4c9400983a20f2457e839f117a38840048155021e061a0b2c165125e01dc25588f10da634ba255c36702ca0e464ae896107223b044ac41658cc605921eec7630a35059603b874509ce059449d89b3134a222c75882e5117a069447f830f064e043c5d38733133d0596279807709ce12ac0b285e70cc2196c4c681d91a860e7c1ee862889e71d1c273c0770e8a024c27987e3127222244ca84e7133913ce3a2809300ee13cc1bd85870c7624ec3f3899709ce267a31dc5e70cc218e431d865b036624cc0ad8373897a3ca41b945379c523b0444044f38e8a024c03b89370fb2221c4c7899909cf141425e84ad8ade1c72255c551110912867c089b28827179c3ae40938a0e2e9c461857b01250fee0ad8c8e87cb019c1ab437b911614fc4404281817a0b64735407780ee1d1432a857505010d365d3851b0a1602e203bc07706c21d1403b8281069a048c11283950caa19bc0f184ab200e0dec7cf8d4f0afe19da1bdc57b09420c0a1a6c51b072a195433785070a1602e4256851e817302e40d04281850213ca19fc3950a8d0a0603b874505020cfa1a5cd4f200d0cfe1ca86551d6d0a063a28077072a19543378cc1076237746cb857d0afe0bc203bc07705021d1432a8575067d0d0647f853f11ed0cfe3a28655071e3ada162c10f02b90a0603b838f0e8a1954337831907723b4438c81f98fea3aaa03bc66300ed05964d18537132901de03b822482bb2fdc752873882831c5447f410587361cc203bc7450caa1eb43d580770afa041408781a90282002c35685c50486175455982c282831d1408281a902ba04a43d68675028202f416782d900ea09741078cd51b9a26c20a0c7ab0e8a01dc08281a902ba15ec2bf81231a9e04fc2be878102820d5c6618bff0ef607e40b2892e828315fc3a281a90afa03440948281068208f43b18140850315fc3a281a90afa15ec3c08123027e04a41ac831b046a1da408d825c83f31dac62383c519661c940a38b4a835300743f38ec10fa1057603b8671020a1d140ae800b048617142e8415d8f5a01dc2bf857d0af60efc3c080d10ce21d14082812302521eac32a815d0c9a145c3b182c31d66135407383fb050206a41078dfb068a1bea0d4c7a9035240b44b08ceb136506a647f8cf911f505762bf857d077e0344069876b0af61e043388d4f0e8a04fc32a9001183a05041a5833f0dea1e1c6238c8317fe334413a83e503520b147f68413199505063a2865509ce3cec28c41058e8a04140ae800a820b050403b87ab0f5a1d141a681050e26057628d864903f1041633a857f0e8a195411f82cf02ba1924326810482bb1d1428e86f71a0e0c6c0ae434d8afe15ec2be839b0f123bd433a82d905aa1eba0a0c0770afe15ec2be87ab0f5a19c43b387450caa050400582430bae1a2416141418e8a0efc3c48141004a021400a80810e7e08d470a4141877e1dac623837b17ca1bdc1a6814117fd1ebe32a839b0a36192432685091f520684152809b041a1e2a3b3c0770ce215fc2bd857d0e8a1eac3d68655068a0efc19f82c30bae002c3c486f706f61f9c3b3902d0e7d0dee3b580d101ce) (ReplayFast.packedGroup 6 0x1bde37b8729203234f440347b38a0e1ecc3908e77205d1c8665a87b3170a34f4390481d967e04940968ccf1ffa0c4c32b84190d8e08f436f44198cda10646f68d19095d20663d987bb0dbe08f473b481582b630c2357c65b0cb2282a0edc1db03a2229a0e9c1d30d5d204e4d8897d08fe267a408c9771e9a22e2407c08b052520362ee8f7e90171dd418147ef9f861fba404c22d18ae192c19c48078cae1c8419c480589f601d23fdc12d0f251fbe37b851c8fcb2a941008f38814b02e405280bb1a9d1f8e33380ae8b8f16442e347dba09a0aa2202c7db080a27aa3d7ccd50b5e25ec3d74405880a10244e447db880e10244dc47b98ec209ac3d241d383a607444b8475999aa1fc451e446391d227444fa8463115d07a617a81e88b972d2c623814717fd153e5818af308b512362468f2d1a2d0ece1d985ca86af1fd41ab42258a9e08920f4c1e907c1153e77b854e8e9f052c5f9402b8056006c09841e9817a032c0f4461586261ee222dcb0308b517d66718cdf0bea32a22a7c54f0a7a2822118cb170462185419e435b88461f6a0bac7d5026e10a43028c911cce013c39489271a31023e08387590af60d6c04784cb09161d3c01581748f87141c3e183ef0ad9097e121825e8fb3090c3ebcde50c3213323e9c3991abd1a06200849c832b180c0428081032a0ab2179c8d105e640f406842c18dc6356c31982c10d010de660683790ce913ce2a984f28f9710a45c247c38a0e3e6c5d641238252048c3cd47af93da26dc62989868bd717ac0984797845a0b2a3bfc43f1951117e59581370fa61f521dbc3b708bd031e6b580c68dff021437f46a78a2e1f6206ac0d50f2d05ae015816a8837166420d437986f21a9a3b4c5091eb90eee06583ba8e671f0c8094731820a3dcc7ef461580aa1852264c6050b690bbe15882af05de0a1209cc7bb0916033409c84c88e13224c21cc05508711c0632788930a2e3f2a37bc64d0a1614243bf8338882b105428c459d86260d74121835106aa071c819859f027e008c2ce41098dee0c4c1ae824306aa197c36f80fd0212146c2f946f786260d7412183510a6e0efc1aa81c71aea01cc079806c882b109420a86c707b91b0e0048660821b078c7d680ff200d040632781010219188631085d08bbb14fc37b45d78c0a17722a1c5430bae24222a1c5431d2919e62b78dd68baf150c74345cb8cf20f7a2dbc4231e2515ce3018634877b1094029851e864307240e3867682e305c4190856b0c9a3e8a190c1710ad9087600c821d1fc105be19083bd02de0e1a055c08b0155110e21485ca865f180c2b943058e620aa217dc66d1c110a063048272823300742eb40ab8232000a009c6531bc100260048013015600741408221045e1d8c3844281801202ac009827f88461f5a031c0cb1dcd004e05580090ca600740098607030608a42dd842904fe3bdc083828100c639041df820b0d860bec3f2427f8452181c3f1857705fa110a009c0090156007413f822f04421d8c28d8519083a16c4009427f84fe3bdc00480ab0f5e16da13fc00901561c0400e85ff0f2e3edc3fd8fbb1d5e00bc3b183050f1617fc3ee8eaf04fe146c07f8d5f065e0e72055c009003a02ac1ae8313045a091c19c8db30cda343402a813101fa0d4c1df83c10fd61d941ae8313045a0ce46d982470cda343402a813101fa0d4c1e083bf003a13543e545e19d7215b2055c7ef0fd61fec39987eb0ff6041c3f786770cea1c4c2bd82d5047e02ac75487eb0ff61fbc2f040ab8fea02ac1ac4733877217863e185e10a7e1cca3b3c39b090516de14083bf020e007438e8feb0ed21f82140c6770cea1c4c167823f0502005c3b38dad0b6d200e32d865912290c1600e835f076237741828713060e20061a183e0860b0cfc1af80bd019607a418246c38d861f823f2c7e501a11fee083801d0fef1f7403b47f381e60c2a20dc41b1d791fbe0048ee30c4200743f581070eca11023f5c65f015d1fa632c89ba83cb0bc40f2839307bd1f962be871c8fc700740dbc1b70c691f86131834504b916de2db864b0fbf0d6411f87128fbb0efc7b147cd883a1f32380c22d0a421f722e5c6050e02408c09185ca8fb714643eb85090a161f6a3eec7cb0cda333a3edc22f044200ba3ecc1031f491f5e2db86490a311f4e2cc859b0d8d1f3e05e80cf09f11ebe2cb801d1d8e10bc20e8edd0f5d1f362cb842f0f5d172e7dd8653003a16cc32485ca8f973abc00e835d062608b468685b5067216643638fca8e8f074443e47319cfa0ab22f2c01d0b7616d4217879a8bbb10a45eb902489af13a426b80d0801300242ee84eb0bc91bee76784fd0e6117ae69e81008bcb057c2f587470bca1bea3e2c53f0a9627523e1c54b0a7e275a2eec63b0bba1d1c2a8853f14091f0620a878a8f7f005c05244c9975a13243dd42f785ee40123dec299014a401a3ddc507205d1ee619b83548f6b0f041df87448f671954283864e8f63056c67a47af8caa1d8c3ce474589b61d123d5c3bf01a10cde1898347027e03f419b459d8c92167428d86c7825a1b1a2e2c6490b8a146a2ebc4f101a113362eb85d1099a3f623d4cfd70a351e26683825c8b97172c28e476780ae3c323a3c0090486007430c8de51a9a0f041df85d10bae1674266844f0e8b13bc06847198fea0242344c5070d1118de26082c28b93))) (q (ReplayFast.packedGroup 6 0x14dc2f7858500da003433940ab8b3a00aa02dc05b00560c4c1ae824306a20d540e383350212195c7ca86150dae2cfc10784f30cda090c36f80230b1e0d541a881c7104206bc7bf85ab0bd2021e3b2815e80b700ac189835d04860d441aa81c7066a195c7ca86df0dae167c01180170722090c1a88355038e208426a405580a20bba015c367025a016c01584e700aa0e640848247199e083c09840558e5a00ae1ae802b00aa2f9c188831705a50156043835d0626208402d802b0cae038c09c86010bd6005c02a804d015612bc1e084e90f41038e189805b00d2049419986df08be08f41f9408786ba0c4c02d802b0cae2cfc404821f0456021c30084870e42168421b871e810f0d7459f822b00562024189805b0c02195c0bc808709c217c468c8e671bda12ba043c8090626016c08481850cae13840af82770386021c04088250e6e216407187068387139402d402b834a0424015820f045a070c098c4f31efe04c45f68732838700ac116821f0626195c3d9802b06ba0c4c02d8185045a070c1188283024a1b7c19981eb104202ac1e08337062a0074269800a862b092c2e54231883e08920e1c109005608b4107831300b6195c26f817902be002c13b81c30eb208c2141c6650cda1fba118c8af12ae28a43858814838725444548a351446283c0ad843f186100ae1ae83131042016c0848657167e333c33681390386207c0158d150c9e163c7bf80af09e604c42d484011f86076e08384d4838704241ae8b3f021e016c0c2881d196a118a09cc32900b504c627985db0e65049e16e8e7280b7069402d4121816e01d202dc36700b60e641ae86570626091c37c872d199e1c240938121043e04c428887e5049611d2098c05b02621cb429d413180b60e641ae86570cde0c4c123872d199e182c288824b0dfd016e02d812d862a0d745f384a4815310fc2e3408786262cfc10f822d04561bda02fcd0704c5016e1b3805b011e195c189805f015e04e46f687ba80bf016c189835d0cae2cfc10f822d0f66199c40f405b86ba199c02d80af02120694043805f021e06141ae831300b6195c092812d0dbe08f43f286c70ec637b444983ff0b3202a405587b5044902ae1a98dad0ced02a620c81db0a2e2ee40c5808b13a2273449e83eb139d021e43087370f4a1d843fe83a3106d017e1ae83131042061402d81eb0cae2cfc116851104962bb41a786750cee1c4c30d8d2680b70d74333805b02620d7432b83130a2208f402f802b0bb9017e32b831306ba04c428881a500b604240c28b3f041e3a1412586ff0155016e098835d030a195c333805b00be13ac04383130a222084083833b0dae02a412584f101a2079c00e85ca815304b440280a90212061427880d103ce01ac39b8761082a1ff2043c13100b613ac1ae8313167e087c11586f7086a147a02dc35d206204c41ae86670212061432b860b00b619bc087832d08c6144411e87ae80b704c41ae8109030a0c4c59f8107043e08ac14186f7010e016a098c35d045a070c118813110123c4c2758fda84630e5c1184131838608b41ae8339048e0c4c410866d067a343402a8d070262098c0118d0f0da50cf6123866d0cae1a6c6864339845a0ce4586833c838708b41b3835d021206143ab8703101217fc62b8f131f6e16dc7578d0708aa04942dc85e503861e6c3f3886110b220941fc843f0be91d5e1cb84828e0708b41b3835d021206141238313167e041c33681250e0616e436f823d0f5e016e05b81e700b5118e39b87a50f92201c41b40ab8156118c27987f10e650c2e29989ea80b702dc061830b00b51bfe27585af82be10c422a854e8a2f227c29c88a6882b07440458b8302962b621c8c763082a0e42231c8af03a2118a055c8b910fe258c055896489e727ac22dc533141d10ce72d89ea883325e44b9881112e909f667d8d570ce9016e06180c50e6e1f243b0886110ce188c02d41c384fa34ec33a417982f2070c0e286768213069408442019a3a399a084c1090402197c194c22d08be1e5c2f942018212091c3368d0d0626042432b8893045a0d7459f8055104236cc0c28201086604c401180fd06a60f0468382630fe6136c3d342018cae015409285170846193c7d8879a821304241ae84a50652080427084e51ded0fce32b812d024a106215ec1070f1908061ae83130e060af400483290cae144411e84f3041e08ac1f9864f0a12142c3b1820108ae3ec422d84eb080216bc31d44f3847a0d747fe80090626195c59f80a90f5e009c7d885a10c9e145c6dd824f001e14fc37f42bd857a083c00484f30652197c27580ae8a231b7c69e8f94857b195c189835d167e1c246d98329057a17ac0158017008e168432785110a56115c3a9c4750a9e057a2eec5a11c7d0d5e1ab8380886f009c7e184e1086d0fe60068262865304241ae8313104217747fe8009030a195c194821f04560fcc819864f049614242858763040202dc0608d7503ce172a1f9cd3d0b420fcc1fc845b0dbd0ca60c2835d0bba3ff418980090cae2cfc6678d1b025a049440c86df047a10643d7806b065233ac31487570c1e1d4a3d7c125025a195c01788930ff5177608485dc89e71ebc2794821877e08fc1a845dd8cbe1f142ee87330cb22c8240fc527015d116e125845b08ea057a20cc66d08321684017864f0a2e3f0a403c1d11a95) (q (ReplayFast.packedGroup 6 0xb0e1c68ece846723dc2cb8653075a187c1948233075e0c641dc82c31b62175427e83a5014a1e5473843af9266198c4cb8fb5074508ce2cb87d10c0e409c75685b3041e08cc1d78d8d12650ebe32987cd063235da1d6c3ad1dc6263a1d6c5a302bd0e8e2cb84c901550e661dc867487230bb408386e701a1048600a8120844708cc111802e833f068c0cf80ff1b690506004814080ab015c02a41418486050430c85d0828319240a0851886f305240a58b1a86cf377c66a8401041e1cc21aec40b1cf10a967498290809f013c3f68c250cdd00d601a843c827b0a9409e435787c60d5c0a2814f15e90d5e1f18ae915d50d5631b854e866734ac7c6431d9a5e24ea165c31d1a7d00a61658028857b0d7c19941e986be0af41af833303d1009e062802708ae00740428859104a1f9c3bf834f8f7221821a5c423024616ca19ec6491c6a1d8a19cc2651e11098e08387f6814f36440538e8504c50cde4d78a150a5e27c209cc30f02710cd62ff8eaf085a106c01743338fba0c1c1d888011bb90cb632d891283d30cfc10481e88653165c20d8eda86370e3476840df93e2047c455400781be001a09fc0671a7a04fa18ac0df0ed10c4e26885851bb90c4610b90348153177c054412981461e2c21581290a3d0be649685db12510bce2e982ac85df247c2a2890c857b0bbc335820b9c4e0ec4268810708960af410580d0844f014c11a40b98782135a04dc09b017101c604286ca80b3026c1138071084a04a402c42f18f821e4a103c2070dc20172160ce9d1e0d09de07e8f34848f34bc2588c6683670c6c1948d4e828310046e3412d84f20342047c00d0156023c004812d1d8200243ae8912825b00247608898811f0034047812d001206cc0a042459eb6386a0a0c0091d82240a096c00d011e00246e3812d0282386c08f86610cb626d20a0c9010a62240a096c8710d922232047c00d048a00246e38401011e050470d408f8012371c201840d08023734122808f06d212e433086390cb62ecc439890f0ede11fc67a8e7f025909161228009205a023c6e380f7048e1fac18c83b90e5609e41b781070ec9091e0048276848b0024123408f811e0914141c0090367386c7ad8dc6811f00246e68dc708161694330865b13b21fac31c8587011e06cc23f8524848b002425c82450012377c33084010c72196c5d988eb121e0a0c67a4245848a377a13bc3d31c35091e6e382458cc2102c32d8906847f022c23f8bb484130ec41048ddc84170ec46ee820906be08fc17983e484130d7c1219015094d03de2d180f683ff08241bc41eb8b3e0c52051c5090145079605b81e4836b00340ff419987861d1a03ec04d00f905ee2688ddd1c4e0ec41c98b2317f20c6469a83b704f21e54178827709c60ac43348447016103de203815e815700a42cb8ec704861a642ea40a5871e3b3a014c0a504fe00a43f540a580523bda03bcd2b0df900a6014827f00ee197c055407789d600a6052844100ee3ec407b871d0afa06643298107036a10bc20e878b0f0e00a42cd870103d6353c0f0874081ef1d9c3298107036a09f428f851902521934188876280ef041c3ee8fb100ed02c618c903a814b0294058800904fe198432d8659140a15344c840a58012194c083808f014a06d407b40a58162029400685ff02f609ca07bc0f70cc2196c3f440f78cc218e432d865901ee226c4a387b11421075e32d8659103506d618c83b90cea1f7c38c806682f7040408387dd06de05a61648e7082030cbc1ce40cd82e61f0a058c00d0012198432d8659122a226c16089d6814b0034123832d072a02c42cb8ec7036a108c8138ee9014a355c18a8f7d082e194c3c381010ef9029620b84230b2e0e543298f7d0f3a1e1c35381011e4e02943be80cd048a0d62058c24704fe02c2091c64902461472058c32d048e0d7c058860705f23f742248af71d5a082c0b4831281630ec41af832d072a091c0068e9701620bd438940b186be3ba41ca8263016201c42da8f7d03ae3ecc0b580fd02f63c3a196c3b1048e09fc19a82f9001a0cd400480a706663e841af81331c2a0cb219ac24706be098c05884730b750cce5fc8eed09fa00a41af8e6516aa06ec785432d87a62f92123cef7065a389c30680090c52091a196c1071bba1f747d882c88173005c09480b886531efc086431b83c60e543de431786320e241d58bf909fa0d5a18ac31b0a510c4e6dc90271d5a24ac5834311847a3bca105c3af0756082a0f4c3b11c4e07a4271410d83c604341a542f386be192c1d888210e250bbe1d883f682d3109c20b81688583047c70d4283921e056c4394277875a0f7c69190450ba5091e2a98f8084630714068422d882637d2066c0670fea36b4066848b0ad5025e04b8e5284571e6c38f421f927a11fc4a641ed81960f0438941eb80ce03441df87de81c7038c5dc41c787821eaa0e1c4d5077e19da0d2c9c9144611fc51b417592c625dc23f896e82b3253c49f852d129504f60f68f0e827309ac1b88d6f0bf104c630182f2825b056416041258f9605d2084c8db011626fa071c5510a7e235a055c80d0e221cca02dc5710ab500ae4f2840b138500361b3835d062600ac121835506a2071c410800d0cae04fc03387f50046143c1fe85690ce2134c266400d80b60d74015818501560694189824306aa1b7c011813d0a76) (ReplayFast.packedGroup 6 0xcbc712857d0afe07d408c8047014e035431a84f10ce203e400040d5804e0cbc2ff857d0afe003432983070f4e0dbc1ce866e804f15fc2ff81f501aa198c3298c2f0ece0b247d8802680d70c64116405f84ca3a3a023c58b0cc6011c10785ff0ca6139427584dd02c6357c33b867300620b6c00e806b185e1f4c1cd80d500be031e1bb87791b1a1e6202fc0c710c2165402f406b8ca617fc1e7839f008e198c10781cd00d60e5c75d80d51f7200740eb866080d70f24738806a82e700743b0873710c21ff411f883682e3087c4aa40478cc6011a0b1c4911c6e0fc202fc60d0ed621841a785f8808f011c318858b0ce5011e023816300be3c4a0b1c3d51abd011e2ff8635008e139405540478c3618742ff865302c630bc6a8876b0ece33ec00e804682c713c40f3857f037a19da000ccc3184e311c64f8cb300022eba04cce71013205c40b14099813235ac73a83348133180404c818d04423894117817306de14320b9c41b031a08bc3008fc1063e0cd40b9856d070e12140e587a71f7e135a0c6c18d0ca6315c789842d0c92192c2cd8fc1045605cc2f041718c0205c20c6c60103ea0fb426b8171802a32d421b41638c02160c0fa84d681330634300838d0cde357c350819502e239c40b182fd0c8e0e340ca8601055a1cac04c82a30c690636738838d0c021594242866f071a191c7d18df5070a13a43b9416384f2135a09ec567070904de1b88d6f04a9048e75f8429026e048a09ac2b5033d02e63ee80b90ce9046e44f843f111504161cd809f03320412081c92105f103ee33189e50012198432d89d281933ed405540618602180c1c983b109a237743ee84a3037e0724179404d85ca00243174033959e00ca023c00f0ec1011605e82cf1f5d01062a182ee807b03f4023813480230b1461b801106462ca2008cd07002200f428f8047001a038201ec011058a30dc01e858b1902341c63d804508b211c42758667190631f41f3869f0dde1aec006813317aa032402085e70d6101161628c370532046c03a8bd5002e05141694011858a30dc01e829903be00445ea814517e601146b98074808b341c63d801117aa144c01e82c5186e162c640858708b211c46418c7d0a461a7c37986e900121552008c17d058a30dc01e858b1902341c63d811b008e063423884df001a305c6418c7d0362007434f80110dde36d472a86b301ea4084247833702c500f6683804d17aa046c0238471001a320c63e801d01c21f8c008c2c5186e063460b8c7b07ce01840228b9d007a01e41788bb303e6344c7628c8117e61a7c07d801081c304cc09781030a31013608782c5186e05145f981f1053206ec70880450fea0682022c2c5186e01340c98bd5032e063c5508a750cde04f40a88b29008a0a8412d404d858a30dc0708b290e9e05440268bd481c30b1461b82b5008a038400684df040e04cc0f88bd5028a2fca19bc55918fd0136026819316b606144e343238e9e05447628bd485a721145f942c5858a05245f942c5858a053c5ea42c582a62ca468380fd02a62ca40068db50daa3e2428c4135801a04d214cc0ed01e609820d4ca770cdd066639d81a0826308a435186630a4217ca009c39b0025049e0ec83cd024e390a06fc19901be181c32981311c82254a06fc0c7035227c451a8299001a24a406f8d890812301c26f89ae835304c44a98199071a09cc2418a3d07e628d20ccc3d312ea239416282e5147e003449480c711560b4c19184e5033206a2191c8e5001a24a41e9897505a6031c45589cd011607440c542d3818e0b4a162c3d312ea031c45581d10799031e0638299945a14e450a40c78786031c14c8a250262254c1c78a150a0a3c6214cc39f026201944a940c787a625d40988953071e0b14512816d064628fc61c88e50792073414c857b018d0c8e1628a250262254c1c783d312ea0cdc6af88e5146a085c1e481cd06ea383a162c2c507c628d419183f907ca19544f88c07208e3eaa1fcc13112a628f41f9c5930e350f960988c2f12a50f8e1e989750262254c1c786531abe28fc61c8e1711c90b161e98975058a28fc61c88e507920f1c0e682dd17ee3b7c39c42c5864604c44a9838f066e357c7a38069146a27c47b89049065504c61fc83f3001a24a418783d312ea04c46c68327041e0b12098c3d312ea0fcc1cd800d125204c40ffc3e3079104c651e89cd073e04c41f281ff0ced04c609883d312ea28fc51681fd873e19dc33a856f0c1a16241e2862c826328f44e683f30736003449483d312ea1f746c6820f07fa0e7c33a86770c3615bc098858303f90ff66c6820f078e1af416e8265077d0fe6455800d1f8a24a21f9c00d12520fcc51a8f711b190fce1fc83f310b2098a1fcc8e507a625d451f83f785ca30e41cf86750c1a18b21f9c8e5001a24a41e98975145a363410783f31e2228fa1f9c00d1252315c51e858f02710f961cf85f687c707341234337866e180c32a8e4112a600344948aef1f8a22aa19bc4eb066d0b4e08b88aa83ff15bc0feca251bae28520e4cdb90fba07fc2688ddd05a609f41ac81c903fa128c2e9861687bf38cc2fc43d390b207a21e1c00d12510f0626185c8877f180c39e42f985f2249200cc01920150ebe1ca8012875b33b433043298cc61282119c3290466264432c86c2846708cc0af43298cc6265a119c00d0465)))) (q (q (ReplayFast.packedGroup 6 0x164178827b045d027e0b288a28137198c513828d133e0134511859312de20c441b82190426026c1328f411e1217f430680df013e270423e80d713be045412185d10c92146c0878d2f129a0ee4035411580b20bc42e282030ba1035e03286130c223cdc20586271b1212741e383cd022a06ac06b867e813f09945138593041e17f423b8609024e0d9c04f815d0b4e07ac0878d8913bd049e451812713be392c4a683b9048601aa093c60909be107c257851f14420a6c09341eb883e028c733409b8cc60a340268a23041e289c161894d061e0c9c04d80df0bb6410204dc10f129a0c3c41b81eb02c604744ef809b07b90136513818301be3c24132804d01570b0c4a6404d8c0e194c18783271a02045c45140298cc602ac014899f009a20dc500835b019314cc4ef404d8cc625bc026828d1446237c0e48ee9114500a6055804d051a097c6ec80c907321834014896d00123c7a014c02906320ee46ca86f1014a39341c340c98012256c0af8f1f0c1a198432c8ee313350136331828d0192013411f88df144625344b7821704410136331828d019208fc12f8dd9009a25b212fc53f11a908fe11f8029047e2534187827f1dae277a11fc20f047e237c4a6896f04430b947808a2681930a3449a8fb50cc6267c0af800906ee0e8c4cd40ab851a198c0068221133e057c12f8935061e03244418e2f1302363410780ab0c0a10a43ea8315040103260af83af0191097e17c815e8443097c11082f98ca60dea110c25f04420be411fc23f00510be641b833e845f36344a6422184be0be44a688a304420c3c13f8e2f13bd088641b820f044208bc804810f023e277c211872885f3002431284d10762389c1af817904fa330c64f84f7184e1c34008425f84be288c41485470cd6082c2a88a1c84bf097c00e874b205a20da12fc35f07ea097c179c8df1a72253212fc5e71b9a40b4107825f19f22372146c00d0cc624740048663001a2474146865b121d0a3600686630cc22472093c10f024d0a2e145828d051e2aaa145ca9505162a5a177cf3502650b4e155833107a10b3e00486b08463130c11841e38f8a283a00fc1e3003e03cc66083950e923cfc1d942c9820e389c1d88ddd09a20e245fc83191dd61bf40f286fa85833b1c06f42958fba041c19d84e901a107ce19586c11c85062618681f280ff043c082407b92fa267c4d88eef13490196023806480f33a440f840658cc60a543e380650e6a01ec03c81d10311019603285270cc620d4331807b00fe0b3a032c663107e0b2433182c10f4601941cf82950f8e351c41f42c18cc60b0214ac36105de1d7c42f82d3109e194c14a807b030a379c3c18f9d0f450bbe169884f0ca60a5469242cf859e1582169c6e310bd0b063aa82c0859f141441142c9906a01fc6748822852b003414a42c1801a1e0a141c35f062d091616481d6845b223c4b181d913850286050867480370de400d40c7803a02ac10780c6828325e45188e43115d038e1d8835f1611024e536866e80372c040a98bee802f005c00d848b1ffd001e003844e811f1db41da4087854e36e412e4047801a021c1698009008e18ec116820f075a3c1a023c0470aa60b3a023c04709be021c0048093011e198432d86af102e1bd2049c00d041e0eb41968660808f0b4c26f800d0012197c1168001041e0ef40238767012614fc1d6822b11e6013445940939dd2024a043c087001a050425c40878b460b4c00480e3048a00340838b930cc2100432d851f021e386c40187710aa61b9c043424581c60b4c004800d1e0e09145c9414185060b4a071c2d302821ad417785770282197c00480e3001a0b02177c1410d6a002477b8cd5041e13840474077871a3b441dc8ecf1ce2071403b867482830b4c0048ddf0cc2100432d8659137a147c0878e1b001a050448a42d38012197c05781070be6198432d86590a961ffc39986e70ec90b3e29f8232859334bc0cc41958b1207340d1851f028b02243404103821e002c0068103022e04740ca8009059e0514164851f084a1d043fa8d0706ad0516087800d0206047408b8009029e05140058195059e12fc00e82d305b628ac28d851f03be078c324864d0a1210943c5806712e608f4382835885b714e450742d3859e037c2ed8a1b05a62904005819501be12fc00e82c90a36147c0ef89c50c92142428384251d861e2c0338a29047a11fc3668aff17ea11bc6f442d38a7228c2167d04f11510b26005805d03290b162f380de8547101c46685ac827b05b409e429982d60e7212dc099062a0494214820081c3038428f423f841e00241d6422d8a4202aa04dc39b0135025e1cd809680530e8c014422b9e0a24b210fc4950865079605d81e4840f0a3c72141f592c20b9445e41f3871e0dfa0f8c6630f59079e21f8c4e83af244429f8663123d02861dc83191dca028476841c9842e39720dfc79506f906c635483cd12f106660cc80091d82250a0ccc663129d0426084889e832f22d408e88d2832b00244f7418f8012037a0c6c58109960c0a0b1cc491145046679e8a228203030418940f98bfe0d2a049c09320ae15fc5d8810c80a71d9c197404788462d7c02980e08003011c000858c81ab277c2a4899e814f003447f4027801a0402000c4eb0002009c19785ff03ea15fc00686530cde0b241af8b26800317fc75784e5004e) (q (ReplayFast.packedGroup 6 0x1d4a075c03304e2098206dcab70952297a067c46b08cd00ce01980558ca219542f94045807200dc54d40338066011400e8abc80670114042801d010211641268259154e2954557803314c1011622c86510caa195c02a8045049a094c12c80cf01d604cc1678a6714d22994521803701b6051c03781450d160d1c6b3829d14dd03ae02a804504b203bc52380eb0fea04b2075c04504b203bc02a8a47203a03ac096c149148903be02a815301de03ac0a58a7881df19ac532819d02861fd453c40eb8cd6195432b87f504ed033e33586550cd2195c5498a5502be053454381a90fea03aa022c055008a033c5268a8d0cd619543348657025a05340e0809301d703f417740cf8ca22af4322824f002211c455c85c30baa063a022c651157a015402280cf01d6093c00880ef01be059c09740ef80122af2022c055019e0114322824f1ea61c92067ca8d0cd619a4526812d029a1b5c049405581de01540b0812f019e11342628e9a819f03bc02a865102c22af4004812f019e037c0b38011049e29343a286530cd61944334810301263b140a58a7e82cf170c2e08ab9099e2afa097c0d11b8604ba0b0c647037a06ec1a94055849a0f640b080ef0c8e104471e8055037a0d620b0c4d9011d04b60968a7e82bf051c12c8a54808b19140678044828b194432a8657150e0b3c531412f8c8e0b341a8412d949a051c54641259ece0caa053c3190772051203cc663008e029c0af812511161d9c097832900f2258445e8e89117a04bc1948125111626c4096893b02de0fac33686d901bd04b603c812f065222f409681f502c2043c0b3820f13620494445897d071e383c0d188130112126c6d184010581059e0978329024a222c03c89611b1a30e4148893b073e09940c4832482c30c74092888b071e04b44be83270c823694768899f02aa33d44d8412d824a222c096893b1d9a057a096c15f0c0a1b6406f89b1024a222c0af8013117a04bc1f58328824b3f1409783291276049445e838d1d9e26c4132812d1e12037a096c12f065205f449d815f024a22f418d83b9071a3b3c4d8812d04f6099418c87e71b620cf44c4811f07bd04b6329860d0c1e19ec06f8597037d04960be812f00f2258419482871d9607244d281f10ca60494050c3b91ce2041c050412580f225840978329039207c476589a50cda049429383b91ce219d44cf856f046614142ae8155012216d2092c20f025e01e419489611d96269417282330a4e39c44cf856f0a0a0cac6f7855c80f3061447f812d1116059c45e8125131201e4329811f1a5e05b449d412582ce22f40c288ff02e624ec0b0818511fe05cc49d812d111626c4092897d02f6267c1fd823282f726c40c288ff02e624ec1878167117a141c1938f9d021e1762092ce61024905ce32a816d82ce0dea096c15f02da24ec77480130c0e05cc0b6893b1dd204b4724417382da24ec4cf881306823bfc281898882db04bc1948395030a23fc0b388bd02da26c40b7c30f064e3e746c6810f02aa083c1f580df1c123b1c3028f2682db058445e4167936204bc194815f0306112419c80de825f04bc024815e82cb07642c4412f825e057c0b2805311790596006893b050e012447f81619a7207c2096c31907261f9c7d181610af20eac0964161825e05840b687b682c3061447f888b02c2043c08f8ba7131105860c288ff0656083c0bd412f81ae057a096c38d06fe079409640d981b20a3c17441238dce076a080c5910b2a28da07cc951042e23ba071cddd0762129c69480e2819b081c195405582c2300a017c5991d5a181c111802f00aa16ea063c5830ced0306182821d1819020e2a6854113bd01ee02380de80d328bc4708f01033101263318027000202ba013c069001a000408085ff0cc601ec6de84db09de3eec2458027002a008c06081ef0106043c0978049018e1e946978784804f17fc0b2807b0c6a20f469d84ef020203e42ff883d0ca63edc09180270cdd01ee03481010bfe3eec376807b0a0e09cc2b68507001a2ecc3d4851b019a064203dc1650bfe01a40008f9101da0ccc33b87e1000205942ff80691f2203b405b8fbb0cc6194c7db8eaf0ec61e1c32785b106aa01ea0b2c00102c7145431880f30cea19cc0e582cd078232d42c2407b846614fc03d4083810232d40238083033605ca091c79b02de1e32034c1010bfe0034034812304b60e7203dc07b0465033606682988203000415e8cb5020105766488fbc828b3c8c058412782aa3b52032c0651b7d045603286a4820b019434240d7871a357a064c667049a1f5a054c65d0151026e11b8de4805b08ec0168284805300a4023809b0157198c514409b808e02ac0af866309d6026a05fca211d6225ba055c0ab0cc6267a055c66300022884006891d0a8a277c2db883d041e19247af832a813f0324500409b8d06288203bc91d01be28044a685010e5d00a6023802880b30e341dc8e71016219d42be84f6809b02f405f8780805300a4331804d00b22534164807680b30a34331839301360a0402c409b8cc60a344e0830f02c60c3c193810f06d20e4c04d811d13bd026e28f8145069901664ef830f1b1a0c9c717820f021e0414451404d8cc6267c014828d013601346c680aa809b289c0268a23106e01644ef8c3f1c5a27044518d8d064a2534186827902ce134a02cc837013e) (ReplayFast.packedGroup 6 0x288c01d8a290bd200340138315000a2804010896f03a21164321804308a600f2021c2ed001500f60f380de8077139400540398cc6154c01a8a23004200cc08b8e8111bd00d60108033022e38c400180050cc6154c010896f03a200cc08b8027001a00d44e08d2f129a062c04588df0c0e390201ac315085218143ea8131040100ce00686630aa62472013c66308b2011c06a40218cc6154c451400b8cc60014005804712dd002e00580471441002e0058027008e228c010894d001a247400280d711be00cc05f4027808e003448e88a3000a002c3128a23017e350c15c802713be047c1ae81f2804f003402388a3000a288c05f8021129a2474005802711be00ce08b80cc804f228c6a1839f071a3534014828101be314c4e04021801a008448e854d005100867da8d8d0016011c0108a23042e237c3018837061e00a40d780df0bbe020c500865d144e377c3728be880430da4006800b1e2a037c513859500ee004619780268017002c014854d0cc60042005c00b001a075c45081170489004629a8a008017011c05580470016198c510400b808e002c1dc80110042076443680319e5e19d2008c3b9071a131c00881d900433c5c2c4401186c6228a005c0050cc625ba002c361008e001451488370579001600188370052001410580e2800b389c30680050c5100261dc8677076e0dbc33a861b01320a542c240058bc617b406f400380aa001400184711d3600cc33486350ca219544068733012e094455f8ab10c4e2af2001c0050012095c018800508e2000c44880110062011c00280330ca619ac32886550cd2195c35880af029e14cc48689eb00e62a7c0058a93042e077c01a81968023004400480050c8a2c4400186530ca200e40814011806211c40024003800a00cc33586510caa19a432b80110562000c099819f015e3ddc0ef87910041000e33480330cd6004415886510caa000c7bb40118ca2011c3298655008600ec022801114ce169c2794011800a00c432886550cae01f401e80110b1a02ba022c005006219ac32a86690cae06a403e803d1526052454340439a0e001201dc0050062195432b8a7100fa00f454781491501000e0198a6714d60a3c00140318086011c0048005006619ac32886550cae095c15a81350d6200c412887890075010e0238009000a00cc33586510caa19a432b80e904ae348403a8121056a012c158803b032e1ac4010867d05aa06e43c7403b8cd200cc33582b10ca619440d48a6714d629c400185a7051e238a008c009000a191c3388de280172b4456485231121002600486510caa02ba004c0050c8a19440048471157a2ae400580110baa170c4f180de801700140048abd08e62adc32986510caa092c54c85a703c61f141854009800a00246838ab6801319440048653157a002c00280ed00f200cc22e8ab90b9a3db2004c6530ca2195427584e500f22af42188ab700121012002c0050073194432a80af09d617ca01ac6fd055100c632a865702650016018803304ba090c3288655101a00143288035006f176c1624035800a12fc32886530012116a010c0330516297452c828914b50016018800500661f82002c005006200cc121825c800b19dc00280c30e25001626180310066008401a8ac714aa2ad454f80dd000a03c4688858b09f21164249806f0d1a1a5c35d803b14c210ec56683e9081e19ac33486570a2601f40d4400580662ad452a8031153e03745618021006a2a4c00280390d221b7401b825c807301bc22c8274806f00cc55a8ac3078a0ae4323866b1af21b1406c8aaf050e2984168877b01ce08c41c04005835600cc55a82b901ba2b24562806f00ca1a4425d84b30dba2b4c5668d79000a2aba01ac045149e010c52440219a1600c40198a55156a2a7c5618ac901ba00dc0108d110686162c22c87cf00de124c254868d14c21a5c01d402194aa00dc0198ab50572194c33586550cd22a4c0d5803509662b3410883ef093e298421c8021035100d652a8033156a03742308064806300c402b80ef006a092432886450baa011c06f8097098a188c06580cf0072170c528809314e6052c36b8a82807300c401a82490c8a015c07785d50ca2033c02380df012e131431180cb1496024c01c814b0dae29ea04bc17f04d1024e32986510126040a01cca730b8629a2018c0cf003a00e401a86530ca2195423a84c10062025c5218891020611442768390812f00cc32986470cd61954334865704920aac169813301fa03fc52280970292291c0c982ad0eee0d62018c0330ca619540a580db04920aac16980fd050e29f453d82b70061036e0a981510296194432a8a6314ca0d1c34380ae806300c436d868f053e052c540403181ba007432382eb0c4e0d640a58153151200c453c40cf806a19ac32a866914aa033c0d482ab01fa052c54340cf82a22952049c6451e4900e603c8039019e295201cc03908ca01e201cc079019e293a01ac039149a2adc02b80eb157a03bc55c80350b7a16fc55f84c505b2188a01acab700ae03bc55c803315620374329866b0caa19a432b80db04ce0fbc55d80351caa024a06dc0331562037455b849f01b631dc55d40ef8ca619542368d5481d700cc130403981d600cc329866b0cd2195c5588a4d157e0aec01c8261157a07ec313846911820a1c1138151012503ae07584010ca6))) (q (q (ReplayFast.packedGroup 6 0x1caa009c0470012290400988ad007228bc76588e68013011c00988ad003e0ee44308f650cee0edc01e88e7009200c400489cf0e8a022c03c8407093900e6023801f077200e46a680df000200c47b286750c1a2864083886101521d1403c4039808e149c002800d0972007c50c8505002622b41dc86750cee15bc18c8a41005e239c00182e5039219b42ae803102aa0e1c0488265054900be1dc8675020e149c18c8df500fe01ac67880450e25007e023801f008e004c45681d91afe011c00988ad1de2350a00fca2f008e149c0028a190a0a011c00988ad0a4e00144aa815b001a12e418783728027011c00684b9015a2554187801f005e25dc01c801300623cf44738577070500e6023803911ce00bc4bb800d097202b44aa830f064a085c00980308073011c00f8a2f06ca011c50c839b003e00bc4bb8a2f001a12e40568955061e02841928327073e083c0878039139e06542b785710cf600140c6880a805f011c430833e803f011c02180a312ee0ebc02e802f0a4e02b405584ab003e15fc08681b3012a0a82055c04701460ec44bb40a38026010e02380ad12aa003425c802f11ce34e4018402f808e149c002800d097202b44aa830f10c2010c3b38031072228641c580de8027004c00280ad0145004e02385271b4a28bc058804710c20e6c009816b005e40a2051c047017e004c4e7828712aa02ac05183a1145e168c00684b9061e0c94697803f021e030c34e8d9c81870e6c0aa81a1034e02240e684990ab2162205fc04712aa02ac51780b191ce01247888a408157011c00684b90a4e1d9c000800511ce29041728c391a5e0e7c0878afd015607340aa836d1db2066a056cda5000a0e3c7688155077202ae0238677015a2862051c369001a12e40508047001a12e41fe8d8d11ce012410b80308143011c4aa8a4118720f2447381cd0736091a04fc30705ea0824389409d8a0e001204cc3190051025e35f81048127071c06380d0809b2e14002404381760132018c00d124a00c44548117012e00c400689251152045c049897303a20272018c099000a05f404f8031008613ca018c0a11472024c4b988e305ca00c41e340a1813e2144131409f85b628aa049c093013e22a2049c00d124a045c04980e512a102761e4839f030e062c0aa82ff1bee238a04ccda512a2149c04e821e80b314d403c4043915202d4021857700b1010e5078505008627242ab8a37034a33d4093849880b3026402c895080671824019409f90a20cfa04cc10f0256026204ec5070a363fec08780999a5e2492018c39f11c600c44b940979a5e2542049cd2f001a2492041c04713e901fe1c683ba80fb198c023896a80ef3634697820f00fd01d629380048007000c050402d800600b2039c00305ed013e001804e80df000c1aa406780060b2a032c003027d01760018cfe80af000c0da40558006019a025c00315dd011600184468087000c11c403d80063aea01dc003040900d600188928067000c33740298006193a013c1d710ee23bc70c891a8033011c00c40219236045c44f4019979e003420f80191f8607a426f8021062a198c733808909c200cc0134021883e2f3c05186eb083e00647e1866309be028c39f800d005209f428c805d02521924087823d041a083c19580208053000c00c8e41005100ce18a841f1cce0274070402989be198c5e7800d083e00647e181e91dd20c54733808909c2009e0e9802717722bf40598140804f25ac29c89708043246c29c81d68033003433186050c12180426f804700ba043c0108cb503d2009c3368019116a075c1158f1111e900660068cb503d2141c087802906323ba400c8eb502aa3d6445c872310dd00a60878d2f12ae06644988f11116d009e001892511c628e451589731d9622a4697857512a1008602e810f001a198c02386050042249451b83271a5e18fc38d89508043011c331805d021e003430484df0c021814010800d004e403c019802903ad00ce1938d2f042e18fc473871b116d00a6002866d001a246c45a84b91b4e164c2a3871b11ea23bc61c836b026d009e336800d065622d425c87850b26151c38d88f509123392010c1250455002e2f18078800b198c0024007848602c2002c047006600a40028021144628a42f4800b1382101c0034005801627040108a23080e083c00280270736180c17e82b101121272019c00b13820084511800d123a0a8c0144027800a3ba4006891d00420bcc5114021944e0084002839b004e357c51440278042060c06f82290c0e00141cd860f1ec2099415482dd0c56178c0144021944e237c013894d009228a4019896f00423cbc7714033800a0e54006891d11be009c4a68049145205bc51340279dd20012005c00b0066009c5144033801a24744a68029000a00cc51185e9006a237c01c820f19aa289a01cc07f1a5d00d60148033144617a400683a7123900ce04f80050026110c1d788df19d625ba013c003001a24740028f470e86253446f830f00920462010c3eb01bd002e0018575000b00a40018663004200cc08b8553006a288c01c80051382002c75d8d2f1299002e2038a290bd2001e6ef8a26800b154c3318027000a280401a8a23004225bc0e88459001a00ec51485e9144e010c003800b01be00f421f860f19c60acc311400b8cc6154c41b81230015010e3318553006a) (ReplayFast.packedGroup 6 0x149c002847f001e00c4136800901d2149c00286730cf203fa007c1470c0e03a4000822b00120e343078017019608a408880051b463c2423b8265027a1f6c15780510112003a00bc6071cd1005609a8496802301ec01b9040801f1c9c7ee80308003198c0088005002a003c03d8009004600c400b801d0002028c2228f3d0bbe190403c84e100360f2c0884001800200540118031002e007469c80bf004a006c27080790a6a04ba012c0010012008c0188017003a00440028d39017e11fc674812e803b0044002800d002e005409b8023004a0024018800f00f616542fc86330c1a11fc05c801a802f00240118031001a005400b8011000a000430186350c1a00746ad847f01d21d0c013401d802e180c31a860d0012003c03d85950022001400a8001003a0e7c33b856f006a00a405d803b005a030405a815b1a8a32f4071402d8002005400880050012005c01a803b0fba15dc0168d8d041e0efa01dc199021a3bbc0544035802a00741cf86770ade005c30186350c1a018400480230062003c03d8011000a00043a184e102f212d403c85df006a066429a810c806b00d41b68f60806b30846a28c13078a01f200ec0230062003c03d8011000a005400e86770052071401a874309c201e413a85df19ae30ac21f811b02b6043201ac0170c0618d43068009004600c46ad8011000200540308009000a11fc0a0813307fa050a014c515002200042c2401d802a005c00e85150012008c018800f00f6071c3da80e701da01e42ef8cd5041e021a00ec0711f6a01fa00bc0230cc60bf400b803500520c2400e4029801a0004020401d802a0094018800100220014014801d02aa04c469c80431b4e02fa01ac01505fa009428a808e805300c400680290146025402280f91c5900a669c80c71c96034200ec0150012000412081b70c1a04c412a83d68037003445f80a91a7203a200bc00102c50046295801d196a00d405d80110f4e005a008c0490ece004200bc015003a32d40078067006a02ec3ee84d70a0e14ac006801b0aee3ffc00b80730ee9006e00e8cb5006a003c00686890cc601ec01884ef01e203b427d807904ba177c1a4801a803b00742ff8601005200d400784ef01da16ba01ac52b0fba024a014c5ff0c0600543318025801a00c4056807f1a7204aa00ec01d0047014c024401d804a00747e08d6b0c9a0bf40408023010a18d415386711b5a3652012c00d002a003c00e866300f601fc0048101015a04e4095401d8fba000400e86770b061d14210401d80021ed42104015801e007401e87dd00920dbc1dc83191ce20e9477483b7002a158c1188745007600a407680790b4200d4037401d803a0edc738401d9eca00f4331801c802b05dc678810b0029007600e836f0e8a01e4007807b0012009407980490062177c7f28cd4804b0dbc2e7401d80020dbc26b874501da1e347c68672802b34f4014400f9a9a0ec430c80a7162615cc006804b004a005411a801d01020214053800f0cc602b2025c0a7009635341cf8de50ade026c000800d035e19b4261806d0e8a3d9416b8f510c4211c433186490b3e018c12e8057044e005c02781a3039a0f242c480ee80db18646f284cd1a9a0d14053804b1a9a026c6f28001018a02dc03640c58e2a1d1205bcbbb1fd5029e33182dd1a9a0e7c05b83b1014d02de05b809b0a6e1e9a05bcde51a9a1adc0258001016e031427a404b8c0206bc025830705ba13846a6839f0192029e1e381188097180430c8634800313940258663000200c4053800d01d222fc0a58d390151052e33180a7025a1f7408381688097012c33184e5014e036400680e9007a3f1405440a78a4e001433180010062029c30687510011029e275814d0cc600040188079080e19cc2b786750926149c246833b000a002423f86030cda029c6628a8b199201e43318603000200c400683b90fb2052c21f807a814f198c0048527000a0004018800d014e375c0a5414d8cc60024331814d09d601ec000803118a601e20a6c4930a4e1234002847f0cc6000401884eb00f2101c0d7801d086a33720a5c0ff021a34e4021414382860f2407040678a16019a0a4c1051bae03720a3c18300f5011e02390548063011c0184027808e009a010c04700410406023810081f3011c07c4069808e01a20a2c04702dd050e023822c8283011c0b84109808e042209fc0470361046e023811a826f011c2444135808e248a099c04702e904c602381588057011c01540b5808e02d2059c047016504be02383da825b011c3fe412b808e1e12094c0470eb5049e023883a824b011c4204123808e219a090c04710c5046602387c8822f011c50d410d808e252a082c047141103fe023891a81fb011c49840ef808e25c2075c04712f103a6023890481c7011c4df40e1808e258a06fc04713a1037602389c281b7011c3fc40d9808e223a06bc047114d035602388ae81a3011c43740cf808e23d2066c04711dd032e023890c818f011c46940c3808e23a205fc04711c102c602388b8815b011c3b040ab808e28c2054c0471279028e02388b68143011c4ab4095808e24fa03fc0470f4901ae023879e80bb011c43f4045808e21e2021c04711b500e602388b4803f011c43b4013808e227a004c047001225dc43081e88013007c18c83b9002637d40fc80130012007c1dc83190e2e)) (q (ReplayFast.packedGroup 6 0x175c0024001801600040068031000e003c03e80ff021a045c008804306220022008c10d001a03fc00880211a5d0046001800d00ee03fa007c00500060064011400b8016005c18c83b900ca0052005c31904860ee41ac81f9064219d40488054800f00cc002800300320892002c003015e137c2f94003801e002c0038003000a34bc087851f0802009a002c005001a14e407f400f800a001c001800d003e043c29c8d2f01fd002e002853901c5001e0028587015d00160008005000e030c0558075001a08ac001800b00120474041810f022e141418781231a7238ec018807b06b60572005c001000a000c0068028800f00040028003001a08ac6978001000a02ac00380090ece00c42c9800d0456048c087801b023a020c1c881031eae16a2003c00500020034001822b016634ba002c0050d9e00140048003000e002c018800f002201f4004800b006201d4282800f00ea11fc1e58d5a802301d423f800d1ab6183478d839f0ce615bc6eb855f01fe056c05a81ff0025003e001800d01d2003c697810f003604b41c8801080370784349400f801a03a400780028017000c0068767001603a4007cfc501b1002e00481471e4201d2003c00d00060014143800903ae037409381251a5e363401f820f000e006c01886071c1201ec784800b001e368a00dc007001a075c0018d8d1a5e037400485a71dc2006c35580fa8037043c00f4007801a075c0018d8d041e34bc01f810f024a03740028009000e377c31484010056410407b860d00f601340a4856f048614dc33d81ad038d001e1078125024e037414380310c0e382403d860f1e12368c003800f84de11f435c821b01ea025a002c00900060da400680050036075c06e80ef017e003c172826b006201a4407820f01ae09ac784814505f601ea00dc00900ea006c05688bf08fe010c2568ce68037006c03a8009000609ac6ce8f97073e3c6c67b85fb01b6038424083a10e1e2bf47f98694803700340678075001203a423f800306d204dc01c85fb1ade30e2002c01d003600cc0048003017e00340eb830f1a5e32140878155004a011c04e8c9100090096092833e803b00cc05f80dd001211fc001826b195a33dc31e860d05cd006e001800d006200cc007c1d71a7202fa003c00b0c51000e00e8003000e027400083190772026433a8f3f012213dc81c4007800601d40574003801e000c003801d0036034406c80130012141423f8dd71dfe15bc017805c803700ec00e400f80060074000803b01a9000e003801d000200d41dc80030242030c06f811701d6141433b856f00360b8c16f855d02ae156c23c800e803700741dc8001000619dc2b78007022e141406180df0632157402f880e800700741b783b9006a001c01281070cea19dc306856f000602c445f8129008614142ad855d008211e40ab80d3001e0b84316400f822a358c1d4813a8007000c01a800d001e033a001c01d077219dc2b78319006a000c07180e11a8a05541c38afd04ca06043874003803a0ee401286770ade05f400080030cda19d4083836f006a006c016807c80370b940e48297008200c410780bd1c12006a012c025003a0ee401a800d000e000406e80ef017e075c093810501160b942828293078e0a5c13281f7057e08540898ea9007a05540e78044804b00d40038587009e009401b82e50092038201bc0b10096010a012c00101be00dc012404f82fa001c01a858700a2013c29c810880a3000409f404f806a001c02788bf1d960382027c0370931003e006817d001d01160ea847b0ac100d600e80070505007600380a90146007401a8049008900d601a807f067d012601b8e7e806b001c00080350142028c0cc8f1101f900d600380a30002028401983f701f9007605480070146007400080750142066403f806b067e03f461c8ec915fa0b1c0d583a903ba358c08a84b7021a04c424b804f1631007600680cd000e02a400080750142028c0cc804517fa100476580fd003a00d41af83b1039a027c1f0401d821e01340244007800e02a43678001001203f400e8199014207f46a3401d8002028403a847f1b4601ec0c180311ab6183433986790219001e1c68ecf077209e400d83b9071a001a002c01d0da20012027c4ff00b60272017cc390e9a3b22001c02f0005012e2b881648093011408f809480831834356807b0222002201ec0ef15fa02aa01dcee9014a09941dc803b0062002481f867480770e3c241403788fe0022019cddd06be00cc1d8858b07c100d669780a3015237ac022403384120bd418383b10e2500b66eb8008805334bc11540279dc20022012c0ab19d2045a00fc09d0a35003e00f81d1000208ac0078afd0071003e01280cf003e003c33b839f0275003e00f800f019a0094067856f02ca075c03a815b1a8a03fa012c025001e009c0148ddd013a023428c88c9003900a603a8040804f009400f800f019a056c07484b9191e03fa012c02503ae03fc020801900b1009600780cd003e04ac03a80ff0a0a12f42b781070385008e29e8078800b15a4002401d8ada001200dc0010e25005e00081ec802b00043ef400f871a00cc00480e9002e075c007800508fe33a407f400f8036003c01880e9002a03a42838b19092d006e00b804101d2002423f800508ee005c0eb8ca10606007c072856f02ca033a00bc0e90012) (ReplayFast.packedGroup 0 0x33180030002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24697 : (runProg 6 (evenMask 217) (s24697,get4 s24697 0) p24697).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1.H2 := by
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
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
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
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
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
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
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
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
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3926 := (m.poolC true [35] [2, 4] 0 1 (by decide))
  have Z3962 := (m.poolC true [55] [2, 4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4277 := (m.poolC true [25, 42] [2] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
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
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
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
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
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
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h30 h44 h46 h54 h58 h61 h64 h76 h84 h91 h104 h107 h110 h116 h117 h127 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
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
  have u40 := (R u104 Z2030 104)
  have u108 := (R u44 Z2242 44)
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
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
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
  have good : Claims4 f s24697 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4568,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z847 65),(R Z5794 u107 107),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1712,Z7259,Z1712,Z1712⟩,(R u126 Z2812 126)⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4993 u107 107),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1073 u117 117),Z6202,(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨Z1885,(R Z7594 u28 28),Z1885,Z1885⟩,Z3321⟩,⟨⟨(R u65 Z421 65),Z5363,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1223,(R Z6762 u116 116),Z1223,Z1223⟩,(R u57 Z2086 57),Z3756⟩,⟨⟨Z654,Z5664,Z654,Z654⟩,⟨(R Z1496 u125 125),Z6900,(R Z1496 u125 125),(R Z1496 u125 125)⟩,(R u127 Z2441 127),Z4306⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4614 u107 107),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z894 84),Z5821,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1750,(R Z7351 u116 116),Z1750,Z1750⟩,(R u127 Z2869 127)⟩,⟨⟨Z294,Z5029,Z294,Z294⟩,⟨Z1118,(R Z6410 u28 28),Z1118,Z1118⟩,⟨(R u104 Z1953 104),Z7654,(R u104 Z1953 104),(R u104 Z1953 104)⟩,Z3384⟩,⟨⟨Z472,Z5403,Z472,Z472⟩,⟨(R u121 Z1280 121),Z6800,(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R u44 Z2190 44),Z4076⟩,⟨⟨(R Z703 u110 110),Z5687,(R Z703 u110 110),(R Z703 u110 110)⟩,⟨Z1555,(R Z6972 u28 28),Z1555,Z1555⟩,(R Z2556 u117 117),Z4414⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4668,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z950 84),(R Z5869 u117 117),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1776,Z7438,Z1776,Z1776⟩,(R u57 Z2947 57)⟩,⟨⟨(R u71 Z324 71),(R Z5259 u107 107),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u7 Z1145 7),Z6578,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u104 (R u71 Z2010 71) 104),(R Z7735 u28 28),(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,Z3498⟩,⟨⟨(R u12 Z547 12),(R Z5551 u107 107),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨(R u91 Z1369 91),Z6836,(R u91 Z1369 91),(R u91 Z1369 91)⟩,(R u44 Z2253 44),Z4210⟩,⟨⟨(R u71 Z742 71),Z5730,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u127 (R u91 Z1598 91) 127),(R Z7058 u28 28),(R u127 (R u91 Z1598 91) 127),(R u127 (R u91 Z1598 91) 127)⟩,Z2620,Z4458⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4716 u117 117),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R u84 Z1021 84) u116 116),(R Z6094 u116 116),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R u44 Z1827 44),(R Z7520 u116 116),(R u44 Z1827 44),(R u44 Z1827 44)⟩,(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188)⟩,⟨⟨(R u71 Z361 71),Z5296,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1191,Z6724,Z1191,Z1191⟩,⟨(R u104 Z2068 104),(R Z7830 u116 116),(R u104 Z2068 104),(R u104 Z2068 104)⟩,Z3609⟩,⟨⟨Z620,Z5596,Z620,Z620⟩,⟨(R u91 Z1427 91),Z6873,(R u91 Z1427 91),(R u91 Z1427 91)⟩,(R (R (R Z2320 u46 46) u61 61) u173 173),Z4248⟩,⟨⟨Z799,Z5768,Z799,Z799⟩,⟨(R Z1657 u128 128),(R Z7128 u28 28),(R Z1657 u128 128),(R Z1657 u128 128)⟩,Z2671,Z4502⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4582,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u65 Z854 65),(R Z5800 u107 107),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1726,(R Z7281 u116 116),Z1726,Z1726⟩,(R u126 Z2818 126)⟩,⟨⟨Z247,Z4999,Z247,Z247⟩,⟨Z1077,Z6230,Z1077,Z1077⟩,⟨Z1919,Z7612,Z1919,Z1919⟩,Z3327⟩,⟨⟨(R u65 Z428 65),Z5375,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u84 Z1227 84),Z6767,(R u84 Z1227 84),(R u84 Z1227 84)⟩,(R u121 Z2117 121),Z3821⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),Z5670,(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨(R u126 Z1530 126),Z6920,(R u126 Z1530 126),(R u126 Z1530 126)⟩,(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176),Z4376⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4628,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z903 84),Z5835,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1755,Z7364,Z1755,Z1755⟩,(R (R (R (R Z2899 u40 40) u54 54) u64 64) u184 184)⟩,⟨⟨Z298,Z5045,Z298,Z298⟩,⟨Z1124,Z6446,Z1124,Z1124⟩,⟨(R u104 Z1963 104),(R Z7671 u116 116),(R u104 Z1963 104),(R u104 Z1963 104)⟩,Z3424⟩,⟨⟨Z484,Z5410,Z484,Z484⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R Z6808 u28 28),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,(R u44 Z2198 44),Z4092⟩,⟨⟨(R u7 Z710 7),Z5695,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R Z1579 u27 27) u63 63),(R Z6990 u116 116),(R (R Z1579 u27 27) u63 63),(R (R Z1579 u27 27) u63 63)⟩,(R (R (R Z2581 u54 54) u58 58) u178 178),Z4424⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4683,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z998 84),Z5974,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1791,Z7455,Z1791,Z1791⟩,(R u121 Z2961 121)⟩,⟨⟨(R u71 Z329 71),Z5265,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1158 71),(R Z6646 u116 116),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2018 71),(R Z7748 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3505⟩,⟨⟨(R u44 (R u12 Z553 12) 44),(R Z5556 u107 107),(R u44 (R u12 Z553 12) 44),(R u44 (R u12 Z553 12) 44)⟩,⟨(R u91 Z1375 91),(R Z6845 u28 28),(R u91 Z1375 91),(R u91 Z1375 91)⟩,(R u44 (R u12 Z2257 12) 44),(R Z4220 u107 107)⟩,⟨⟨(R u71 Z749 71),Z5741,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z7070,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,Z2651,Z4464⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4921,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1030,Z6118,Z1030,Z1030⟩,⟨Z1834,Z7546,Z1834,Z1834⟩,(R u126 Z3204 126)⟩,⟨⟨(R u71 Z365 71),Z5310,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z1203 u20 20),Z6731,(R Z1203 u20 20),(R Z1203 u20 20)⟩,(R u104 Z2072 104),Z3633⟩,⟨⟨Z631,(R Z5622 u107 107),Z631,Z631⟩,⟨Z1447,Z6886,Z1447,Z1447⟩,(R (R Z2344 u110 110) u125 125),Z4271⟩,⟨⟨(R Z806 u76 76),Z5776,(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R u1 Z1666 1),Z7182,(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2678,Z4524⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4594 u107 107),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z869,(R (R Z5807 u107 107) u117 117),Z869,Z869⟩,⟨Z1735,Z7301,Z1735,Z1735⟩,Z2828⟩,⟨⟨Z270,(R Z5012 u107 107),Z270,Z270⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),Z6326,(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨(R Z1923 u117 117),(R Z7633 u28 28),(R Z1923 u117 117),(R Z1923 u117 117)⟩,Z3357⟩,⟨⟨(R u12 Z443 12),(R Z5383 u107 107),(R u12 Z443 12),(R u12 Z443 12)⟩,⟨(R u57 Z1245 57),Z6772,(R u57 Z1245 57),(R u57 Z1245 57)⟩,(R Z2131 u107 107),Z3866⟩,⟨⟨Z684,(R Z5675 u107 107),Z684,Z684⟩,⟨(R u126 Z1539 126),Z6934,(R u126 Z1539 126),(R u126 Z1539 126)⟩,(R u57 Z2509 57),Z4392⟩⟩,⟨⟨⟨Z35,Z4641,Z35,Z35⟩,⟨Z908,Z5850,Z908,Z908⟩,⟨Z1759,(R Z7381 u116 116),Z1759,Z1759⟩,(R u104 Z2914 104)⟩,⟨⟨(R u7 Z315 7),Z5198,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1128,(R Z6494 u28 28),Z1128,Z1128⟩,⟨Z1977,(R Z7691 u28 28),Z1977,Z1977⟩,Z3430⟩,⟨⟨(R Z488 u76 76),Z5519,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1328,(R Z6819 u28 28),Z1328,Z1328⟩,(R u44 Z2245 44),Z4112⟩,⟨⟨(R u7 Z720 7),(R Z5703 u117 117),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u127 (R u91 Z1586 91) 127),Z7003,(R u127 (R u91 Z1586 91) 127),(R u127 (R u91 Z1586 91) 127)⟩,Z2596,(R Z4434 u107 107)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4688,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z1004 84),Z6002,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1814,(R Z7477 u116 116),Z1814,Z1814⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨(R u71 Z333 71),(R Z5273 u117 117),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u71 Z1167 71),(R Z6702 u116 116),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u71 Z2023 71),(R (R Z7768 u28 28) u116 116),(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3521⟩,⟨⟨(R u44 (R u12 Z561 12) 44),Z5575,(R u44 (R u12 Z561 12) 44),(R u44 (R u12 Z561 12) 44)⟩,⟨(R (R u91 Z1389 91) u123 123),Z6850,(R (R u91 Z1389 91) u123 123),(R (R u91 Z1389 91) u123 123)⟩,(R u44 (R u12 Z2261 12) 44),Z4232⟩,⟨⟨(R u12 Z770 12),Z5750,(R u12 Z770 12),(R u12 Z770 12)⟩,⟨Z1638,Z7079,Z1638,Z1638⟩,(R (R Z2661 u116 116) u123 123),(R Z4480 u107 107)⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4941,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1044,Z6138,Z1044,Z1044⟩,⟨(R u104 Z1851 104),Z7571,(R u104 Z1851 104),(R u104 Z1851 104)⟩,(R u127 Z3257 127)⟩,⟨⟨(R u104 (R u71 Z369 71) 104),Z5340,(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨Z1210,Z6742,Z1210,Z1210⟩,(R u104 Z2076 104),Z3645⟩,⟨⟨Z641,Z5636,Z641,Z641⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),Z6890,(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,Z2402,(R Z4280 u107 107)⟩,⟨⟨(R Z810 u76 76),Z5781,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u65 Z1694 65),Z7209,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R Z2690 u20 20),(R Z4539 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4602 u107 107),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z884,(R (R Z5812 u107 107) u117 117),Z884,Z884⟩,⟨Z1743,Z7326,Z1743,Z1743⟩,(R u127 Z2856 127)⟩,⟨⟨Z289,(R Z5023 u107 107),Z289,Z289⟩,⟨Z1107,(R Z6362 u28 28),Z1107,Z1107⟩,⟨(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166),Z7642,(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166)⟩,Z3375⟩,⟨⟨(R u12 Z453 12),(R Z5387 u107 107),(R u12 Z453 12),(R u12 Z453 12)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z6787,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,(R (R Z2183 u108 108) u110 110),Z4056⟩,⟨⟨Z695,Z5681,Z695,Z695⟩,⟨(R u126 Z1545 126),Z6953,(R u126 Z1545 126),(R u126 Z1545 126)⟩,(R u121 Z2541 121),Z4404⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4660 u117 117),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z940 u20 20),Z5860,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1763,Z7417,Z1763,Z1763⟩,(R u57 Z2940 57)⟩,⟨⟨(R u71 Z319 71),Z5245,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1137 7),(R Z6542 u28 28),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1995 7),Z7712,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3447⟩,⟨⟨(R Z492 u76 76),Z5529,(R Z492 u76 76),(R Z492 u76 76)⟩,⟨Z1338,Z6826,Z1338,Z1338⟩,(R u44 (R u12 Z2249 12) 44),Z4192⟩,⟨⟨(R u71 Z733 71),Z5715,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u127 (R u91 Z1592 91) 127),(R Z7043 u28 28),(R u127 (R u91 Z1592 91) 127),(R u127 (R u91 Z1592 91) 127)⟩,Z2611,Z4448⟩⟩,⟨⟨⟨Z87,Z4704,Z87,Z87⟩,⟨(R u84 Z1013 84),Z6046,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1818,Z7505,Z1818,Z1818⟩,(R u57 Z3020 57)⟩,⟨⟨(R u7 Z337 7),(R Z5282 u107 107),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1174 71),Z6716,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u104 Z2061 104),(R Z7785 u116 116),(R u104 Z2061 104),(R u104 Z2061 104)⟩,Z3546⟩,⟨⟨Z606,(R Z5589 u107 107),Z606,Z606⟩,⟨(R (R u91 Z1393 91) u123 123),Z6866,(R (R u91 Z1393 91) u123 123),(R (R u91 Z1393 91) u123 123)⟩,Z2310,Z4244⟩,⟨⟨Z774,(R (R Z5757 u107 107) u117 117),Z774,Z774⟩,⟨Z1649,(R Z7108 u28 28),Z1649,Z1649⟩,(R Z2665 u123 123),Z4492⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4977,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1051,Z6174,Z1051,Z1051⟩,⟨Z1873,Z7587,Z1873,Z1873⟩,(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩,⟨⟨(R u1 Z392 1),Z5355,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u84 Z1219 84),Z6753,(R u84 Z1219 84),(R u84 Z1219 84)⟩,(R u104 Z2080 104),Z3663⟩,⟨⟨Z649,Z5650,Z649,Z649⟩,⟨Z1484,Z6894,Z1484,Z1484⟩,Z2429,Z4296⟩,⟨⟨(R u1 Z823 1),(R Z5790 u107 107),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1701 65),Z7242,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R (R (R Z2741 u54 54) u61 61) u181 181),Z4545⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4576 u117 117),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z849 65),(R Z5796 u107 107),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1718,Z7266,Z1718,Z1718⟩,(R u126 Z2813 126)⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4994,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1074 u117 117),Z6206,(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z1897,(R (R Z7595 u28 28) u116 116),Z1897,Z1897⟩,Z3322⟩,⟨⟨(R u65 Z422 65),(R Z5364 u107 107),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1224,Z6764,Z1224,Z1224⟩,(R u57 Z2089 57),Z3757⟩,⟨⟨Z657,Z5665,Z657,Z657⟩,⟨(R Z1497 u125 125),Z6902,(R Z1497 u125 125),(R Z1497 u125 125)⟩,(R u127 Z2443 127),Z4307⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4615 u107 107),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z897,Z5826,Z897,Z897⟩,⟨Z1752,Z7352,Z1752,Z1752⟩,(R Z2874 u117 117)⟩,⟨⟨Z295,Z5034,Z295,Z295⟩,⟨Z1119,Z6422,Z1119,Z1119⟩,⟨(R u104 Z1954 104),Z7660,(R u104 Z1954 104),(R u104 Z1954 104)⟩,Z3385⟩,⟨⟨Z473,Z5405,Z473,Z473⟩,⟨Z1288,Z6803,Z1288,Z1288⟩,(R u44 Z2194 44),Z4080⟩,⟨⟨(R Z704 u110 110),Z5690,(R Z704 u110 110),(R Z704 u110 110)⟩,⟨Z1556,Z6976,Z1556,Z1556⟩,Z2560,Z4415⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4676,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u91 (R u84 Z952 84) 91),Z5958,(R u91 (R u84 Z952 84) 91),(R u91 (R u84 Z952 84) 91)⟩,⟨Z1787,Z7443,Z1787,Z1787⟩,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩,⟨⟨(R u71 Z325 71),Z5262,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1146 7),(R Z6594 u116 116),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u104 (R u71 Z2012 71) 104),(R (R Z7739 u28 28) u116 116),(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,Z3500⟩,⟨⟨(R u12 Z548 12),(R Z5552 u107 107),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R u91 Z1370 91),Z6838,(R u91 Z1370 91),(R u91 Z1370 91)⟩,(R u44 Z2254 44),Z4211⟩,⟨⟨(R u71 Z745 71),Z5736,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1606,Z7061,Z1606,Z1606⟩,Z2623,Z4460⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4721,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R u84 Z1022 84) u116 116),Z6102,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z1828,(R Z7525 u28 28),Z1828,Z1828⟩,(R (R (R (R Z3118 u108 108) u116 116) u123 123) u128 128)⟩,⟨⟨(R u71 Z362 71),Z5301,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1196,Z6725,Z1196,Z1196⟩,⟨(R u104 Z2069 104),(R Z7832 u116 116),(R u104 Z2069 104),(R u104 Z2069 104)⟩,Z3610⟩,⟨⟨Z621,Z5606,Z621,Z621⟩,⟨(R u91 (R u84 Z1429 84) 91),(R Z6881 u116 116),(R u91 (R u84 Z1429 84) 91),(R u91 (R u84 Z1429 84) 91)⟩,Z2334,Z4260⟩,⟨⟨Z800,Z5769,Z800,Z800⟩,⟨(R Z1658 u128 128),(R Z7131 u28 28),(R Z1658 u128 128),(R Z1658 u128 128)⟩,Z2672,Z4504⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4584,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u65 Z856 65),(R Z5802 u107 107),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1729,Z7295,Z1729,Z1729⟩,(R Z2821 u117 117)⟩,⟨⟨Z267,Z5000,Z267,Z267⟩,⟨Z1079,Z6270,Z1079,Z1079⟩,⟨(R Z1920 u117 117),Z7620,(R Z1920 u117 117),(R Z1920 u117 117)⟩,Z3351⟩,⟨⟨(R u65 Z430 65),Z5379,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1232,Z6768,Z1232,Z1232⟩,(R u121 Z2119 121),Z3823⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),(R Z5672 u107 107),(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨(R u126 Z1533 126),(R Z6922 u28 28),(R u126 Z1533 126),(R u126 Z1533 126)⟩,(R u104 Z2489 104),Z4379⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4632,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z904 84),Z5841,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1756,(R Z7368 u116 116),Z1756,Z1756⟩,(R (R (R Z2900 u54 54) u64 64) u184 184)⟩,⟨⟨(R u7 Z304 7),Z5049,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1125,Z6450,Z1125,Z1125⟩,⟨(R u104 Z1966 104),Z7672,(R u104 Z1966 104),(R u104 Z1966 104)⟩,Z3425⟩,⟨⟨Z485,(R Z5413 u117 117),Z485,Z485⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z6812,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,Z2207,Z4100⟩,⟨⟨(R u7 Z713 7),Z5696,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u91 Z1580 91),Z6991,(R u91 Z1580 91),(R u91 Z1580 91)⟩,(R (R (R Z2582 u54 54) u58 58) u178 178),Z4427⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4684,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z999 84),Z5978,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1794,Z7462,Z1794,Z1794⟩,(R u121 Z2962 121)⟩,⟨⟨(R u71 Z330 71),Z5266,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1161 71),Z6650,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2019 71),(R (R Z7752 u28 28) u116 116),(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3506⟩,⟨⟨(R u44 (R u12 Z555 12) 44),(R Z5557 u107 107),(R u44 (R u12 Z555 12) 44),(R u44 (R u12 Z555 12) 44)⟩,⟨(R u91 Z1378 91),(R (R Z6846 u28 28) u116 116),(R u91 Z1378 91),(R u91 Z1378 91)⟩,(R u44 (R u12 Z2258 12) 44),Z4224⟩,⟨⟨(R u71 Z751 71),Z5744,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R (R Z1630 u30 30) u64 64) u160 160),(R Z7072 u28 28),(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R (R Z1630 u30 30) u64 64) u160 160)⟩,Z2652,Z4472⟩⟩,⟨⟨⟨Z141,Z4927,Z141,Z141⟩,⟨Z1032,Z6126,Z1032,Z1032⟩,⟨(R u44 Z1838 44),(R Z7555 u116 116),(R u44 Z1838 44),(R u44 Z1838 44)⟩,(R u126 Z3206 126)⟩,⟨⟨(R u71 Z366 71),(R Z5331 u107 107),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1205 u20 20),Z6733,(R Z1205 u20 20),(R Z1205 u20 20)⟩,(R u104 Z2073 104),Z3635⟩,⟨⟨Z632,(R Z5623 u107 107),Z632,Z632⟩,⟨Z1459,Z6887,Z1459,Z1459⟩,(R (R Z2345 u110 110) u125 125),Z4272⟩,⟨⟨(R Z807 u76 76),Z5777,(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R u1 Z1672 1),(R Z7192 u28 28),(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2680,Z4528⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4596 u107 107),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z873,(R Z5808 u107 107),Z873,Z873⟩,⟨Z1736,(R Z7305 u116 116),Z1736,Z1736⟩,Z2829⟩,⟨⟨Z271,(R Z5017 u117 117),Z271,Z271⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),(R Z6342 u116 116),(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨Z1924,Z7634,Z1924,Z1924⟩,Z3359⟩,⟨⟨Z446,(R Z5384 u107 107),Z446,Z446⟩,⟨(R u121 (R u91 Z1265 91) 121),Z6773,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,(R u44 Z2151 44),Z3868⟩,⟨⟨Z689,(R (R Z5676 u107 107) u117 117),Z689,Z689⟩,⟨(R u126 Z1541 126),(R Z6936 u28 28),(R u126 Z1541 126),(R u126 Z1541 126)⟩,(R u57 Z2512 57),Z4396⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4642,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z909,Z5854,Z909,Z909⟩,⟨Z1760,(R Z7386 u116 116),Z1760,Z1760⟩,(R u104 Z2920 104)⟩,⟨⟨(R u7 Z316 7),(R Z5199 u107 107),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1129,Z6510,Z1129,Z1129⟩,⟨(R u7 Z1990 7),(R (R Z7695 u28 28) u116 116),(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3443⟩,⟨⟨(R Z489 u76 76),(R Z5523 u107 107),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1331,Z6820,Z1331,Z1331⟩,(R u44 (R u12 Z2246 12) 44),Z4114⟩,⟨⟨(R u7 Z722 7),Z5705,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u127 Z1588 127),Z7010,(R u127 Z1588 127),(R u127 Z1588 127)⟩,(R Z2607 u116 116),Z4440⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4696 u117 117),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z1007 84),Z6006,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R Z1815 u107 107),Z7495,(R Z1815 u107 107),(R Z1815 u107 107)⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨Z334,Z5275,Z334,Z334⟩,⟨(R u71 Z1169 71),(R Z6710 u116 116),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u104 Z2057 104),Z7770,(R u104 Z2057 104),(R u104 Z2057 104)⟩,Z3522⟩,⟨⟨(R u44 (R u12 Z564 12) 44),Z5579,(R u44 (R u12 Z564 12) 44),(R u44 (R u12 Z564 12) 44)⟩,⟨(R (R u91 Z1390 91) u123 123),Z6856,(R (R u91 Z1390 91) u123 123),(R (R u91 Z1390 91) u123 123)⟩,(R u44 (R u12 Z2262 12) 44),Z4236⟩,⟨⟨(R u12 Z771 12),(R Z5754 u107 107),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨Z1640,Z7089,Z1640,Z1640⟩,(R Z2662 u116 116),Z4484⟩⟩,⟨⟨⟨(R u84 Z186 84),(R Z4943 u107 107),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1046,Z6142,Z1046,Z1046⟩,⟨(R u104 Z1857 104),Z7572,(R u104 Z1857 104),(R u104 Z1857 104)⟩,(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128)⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R Z5343 u107 107),(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨Z1212,(R Z6746 u116 116),Z1212,Z1212⟩,(R u104 Z2077 104),Z3647⟩,⟨⟨Z644,Z5641,Z644,Z644⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),(R Z6891 u28 28),(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,Z2412,Z4284⟩,⟨⟨Z811,(R Z5784 u117 117),Z811,Z811⟩,⟨(R u65 Z1695 65),(R Z7217 u28 28),(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R Z2692 u20 20),(R Z4540 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4604 u107 107),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z887 u20 20),(R Z5814 u107 107),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1744,Z7337,Z1744,Z1744⟩,(R u127 Z2859 127)⟩,⟨⟨Z290,(R Z5024 u107 107),Z290,Z290⟩,⟨Z1110,Z6370,Z1110,Z1110⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),(R Z7645 u28 28),(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,Z3376⟩,⟨⟨(R u12 Z454 12),(R Z5388 u107 107),(R u12 Z454 12),(R u12 Z454 12)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z6791 u116 116),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,(R (R Z2185 u108 108) u110 110),Z4060⟩,⟨⟨(R Z700 u110 110),Z5682,(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R u126 Z1546 126),(R Z6957 u116 116),(R u126 Z1546 126),(R u126 Z1546 126)⟩,(R u121 Z2542 121),(R Z4408 u117 117)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4665,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z942 u20 20) u27 27),(R Z5863 u117 117),(R (R Z942 u20 20) u27 27),(R (R Z942 u20 20) u27 27)⟩,⟨Z1764,Z7423,Z1764,Z1764⟩,(R u57 Z2941 57)⟩,⟨⟨(R u71 Z320 71),Z5247,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1139 7),(R Z6546 u28 28),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1996 7),Z7717,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3489⟩,⟨⟨(R Z519 u27 27),Z5530,(R Z519 u27 27),(R Z519 u27 27)⟩,⟨Z1339,Z6828,Z1339,Z1339⟩,(R u44 Z2250 44),Z4200⟩,⟨⟨(R u71 Z736 71),(R Z5720 u107 107),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u127 Z1594 127),Z7047,(R u127 Z1594 127),(R u127 Z1594 127)⟩,(R Z2612 u116 116),Z4450⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4712 u117 117),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R u84 Z1018 84) u116 116),Z6054,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R u44 Z1820 44),Z7506,(R u44 Z1820 44),(R u44 Z1820 44)⟩,(R u57 Z3021 57)⟩,⟨⟨(R u7 Z339 7),(R Z5283 u107 107),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1175 71),Z6717,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u104 Z2062 104),(R Z7801 u116 116),(R u104 Z2062 104),(R u104 Z2062 104)⟩,Z3547⟩,⟨⟨Z609,Z5590,Z609,Z609⟩,⟨(R u91 Z1421 91),(R Z6867 u116 116),(R u91 Z1421 91),(R u91 Z1421 91)⟩,(R (R (R Z2316 u46 46) u61 61) u173 173),Z4245⟩,⟨⟨(R u12 Z777 12),(R Z5758 u107 107),(R u12 Z777 12),(R u12 Z777 12)⟩,⟨(R Z1654 u128 128),Z7112,(R Z1654 u128 128),(R Z1654 u128 128)⟩,Z2667,Z4494⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4979,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1054,Z6182,Z1054,Z1054⟩,⟨Z1876,(R Z7589 u28 28),Z1876,Z1876⟩,(R u127 (R (R Z3263 u123 123) u125 125) 127)⟩,⟨⟨(R u1 Z398 1),Z5358,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u84 Z1220 84),(R Z6754 u28 28),(R u84 Z1220 84),(R u84 Z1220 84)⟩,(R u104 Z2081 104),Z3666⟩,⟨⟨Z651,(R Z5659 u117 117),Z651,Z651⟩,⟨Z1487,Z6895,Z1487,Z1487⟩,(R u127 Z2430 127),(R Z4299 u117 117)⟩,⟨⟨(R u65 Z840 65),(R Z5791 u107 107),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1703 65),Z7247,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R (R (R Z2743 u54 54) u61 61) u181 181),Z4546⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4578,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z851 65),(R Z5797 u107 107),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1723,Z7272,Z1723,Z1723⟩,(R u126 Z2815 126)⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4995,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1075 u117 117),Z6210,(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨Z1899,Z7599,Z1899,Z1899⟩,Z3325⟩,⟨⟨(R u65 Z424 65),Z5371,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u84 Z1225 84),Z6765,(R u84 Z1225 84),(R u84 Z1225 84)⟩,(R u57 Z2095 57),Z3799⟩,⟨⟨Z663,Z5666,Z663,Z663⟩,⟨(R Z1498 u125 125),Z6911,(R Z1498 u125 125),(R Z1498 u125 125)⟩,(R Z2449 u107 107),Z4308⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4616 u107 107),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z901 84),Z5830,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1753,(R Z7356 u28 28),Z1753,Z1753⟩,Z2878⟩,⟨⟨Z296,Z5037,Z296,Z296⟩,⟨Z1121,Z6426,Z1121,Z1121⟩,⟨Z1957,Z7661,Z1957,Z1957⟩,Z3386⟩,⟨⟨Z476,Z5406,Z476,Z476⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z6805,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,(R u44 Z2195 44),Z4084⟩,⟨⟨Z705,Z5691,Z705,Z705⟩,⟨(R Z1574 u27 27),(R Z6980 u116 116),(R Z1574 u27 27),(R Z1574 u27 27)⟩,Z2570,Z4416⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4679 u117 117),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u91 Z958 91),Z5962,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1788,(R Z7447 u28 28),Z1788,Z1788⟩,(R u121 Z2951 121)⟩,⟨⟨(R u71 Z326 71),Z5263,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1148 7),Z6602,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u104 (R u71 Z2013 71) 104),(R Z7742 u28 28),(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,Z3501⟩,⟨⟨(R u44 (R u12 Z550 12) 44),(R Z5553 u107 107),(R u44 (R u12 Z550 12) 44),(R u44 (R u12 Z550 12) 44)⟩,⟨(R u91 Z1372 91),(R Z6841 u28 28),(R u91 Z1372 91),(R u91 Z1372 91)⟩,(R u44 (R u12 Z2255 12) 44),Z4212⟩,⟨⟨(R u71 Z746 71),Z5738,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1614,Z7062,Z1614,Z1614⟩,Z2632,Z4462⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4722,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1023,Z6110,Z1023,Z1023⟩,⟨(R u44 Z1832 44),(R (R Z7529 u28 28) u116 116),(R u44 Z1832 44),(R u44 Z1832 44)⟩,(R (R (R Z3119 u116 116) u123 123) u128 128)⟩,⟨⟨(R u71 Z363 71),Z5305,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1197,Z6728,Z1197,Z1197⟩,(R u104 Z2070 104),Z3611⟩,⟨⟨Z625,Z5615,Z625,Z625⟩,⟨(R u84 Z1431 84),Z6884,(R u84 Z1431 84),(R u84 Z1431 84)⟩,Z2336,Z4264⟩,⟨⟨Z804,Z5772,Z804,Z804⟩,⟨Z1659,(R (R Z7135 u28 28) u116 116),Z1659,Z1659⟩,Z2674,Z4506⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4590 u107 107),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z859,(R Z5804 u107 107),Z859,Z859⟩,⟨Z1731,(R Z7297 u28 28),Z1731,Z1731⟩,Z2825⟩,⟨⟨Z268,Z5002,Z268,Z268⟩,⟨Z1082,(R Z6310 u28 28),Z1082,Z1082⟩,⟨(R Z1921 u117 117),(R Z7621 u116 116),(R Z1921 u117 117),(R Z1921 u117 117)⟩,Z3352⟩,⟨⟨(R u65 Z431 65),Z5380,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1235,(R Z6769 u28 28),Z1235,Z1235⟩,(R u121 Z2126 121),Z3825⟩,⟨⟨Z679,(R Z5673 u107 107),Z679,Z679⟩,⟨(R u126 Z1535 126),Z6925,(R u126 Z1535 126),(R u126 Z1535 126)⟩,(R (R (R Z2503 u108 108) u110 110) u128 128),Z4380⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4636 u117 117),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z905 84),Z5845,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1757,Z7371,Z1757,Z1757⟩,(R (R (R (R Z2902 u40 40) u54 54) u64 64) u184 184)⟩,⟨⟨(R u7 Z305 7),(R Z5052 u117 117),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1126,Z6470,Z1126,Z1126⟩,⟨Z1969,Z7675,Z1969,Z1969⟩,Z3427⟩,⟨⟨Z486,Z5415,Z486,Z486⟩,⟨Z1320,Z6815,Z1320,Z1320⟩,(R u44 Z2243 44),Z4104⟩,⟨⟨(R u7 Z716 7),Z5699,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u127 Z1583 127),(R Z6995 u28 28),(R u127 Z1583 127),(R u127 Z1583 127)⟩,(R (R (R Z2585 u54 54) u58 58) u178 178),Z4428⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4686,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z1001 84),(R Z5990 u28 28),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1797,Z7468,Z1797,Z1797⟩,(R u121 Z2963 121)⟩,⟨⟨(R u71 Z331 71),(R Z5268 u107 107),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1163 71),(R Z6666 u116 116),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2021 71),(R (R Z7757 u28 28) u116 116),(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3517⟩,⟨⟨(R u12 Z557 12),Z5564,(R u12 Z557 12),(R u12 Z557 12)⟩,⟨(R u91 Z1379 91),(R Z6847 u28 28),(R u91 Z1379 91),(R u91 Z1379 91)⟩,(R u44 Z2259 44),Z4228⟩,⟨⟨Z758,Z5745,Z758,Z758⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z7075,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,Z2658,Z4476⟩⟩,⟨⟨⟨(R u12 Z152 12),Z4929,(R u12 Z152 12),(R u12 Z152 12)⟩,⟨Z1038,(R Z6130 u28 28),Z1038,Z1038⟩,⟨(R u104 Z1845 104),(R Z7568 u28 28),(R u104 Z1845 104),(R u104 Z1845 104)⟩,(R u126 Z3208 126)⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R Z5336 u117 117),(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨(R Z1207 u20 20),(R Z6738 u28 28),(R Z1207 u20 20),(R Z1207 u20 20)⟩,(R u104 Z2074 104),Z3642⟩,⟨⟨Z635,Z5626,Z635,Z635⟩,⟨Z1461,Z6888,Z1461,Z1461⟩,(R (R Z2346 u110 110) u125 125),Z4276⟩,⟨⟨Z808,(R Z5779 u117 117),Z808,Z808⟩,⟨(R u65 Z1689 65),Z7196,(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2683,Z4531⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4598 u107 107),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z881,(R Z5809 u107 107),Z881,Z881⟩,⟨Z1740,Z7314,Z1740,Z1740⟩,Z2848⟩,⟨⟨Z284,Z5018,Z284,Z284⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),Z6354,(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨Z1931,Z7637,Z1931,Z1931⟩,Z3372⟩,⟨⟨Z450,(R Z5385 u107 107),Z450,Z450⟩,⟨(R u121 Z1268 121),(R Z6783 u28 28),(R u121 Z1268 121),(R u121 Z1268 121)⟩,(R (R (R Z2161 u46 46) u58 58) u170 170),Z3926⟩,⟨⟨Z690,(R Z5677 u107 107),Z690,Z690⟩,⟨(R u126 Z1542 126),Z6939,(R u126 Z1542 126),(R u126 Z1542 126)⟩,(R u57 Z2518 57),Z4399⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4643,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z915,Z5855,Z915,Z915⟩,⟨Z1761,Z7405,Z1761,Z1761⟩,(R (R Z2926 u116 116) u128 128)⟩,⟨⟨(R u7 Z317 7),Z5206,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1132 7),(R Z6526 u116 116),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1992 7),Z7699,(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3445⟩,⟨⟨(R Z490 u76 76),Z5524,(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1336,Z6822,Z1336,Z1336⟩,(R u44 Z2247 44),Z4115⟩,⟨⟨(R u7 Z723 7),(R Z5708 u107 107),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u127 Z1589 127),(R Z7025 u116 116),(R u127 Z1589 127),(R u127 Z1589 127)⟩,(R Z2608 u116 116),Z4446⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4700,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z1008 84),(R Z6022 u116 116),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R Z1816 u107 107),Z7501,(R Z1816 u107 107),(R Z1816 u107 107)⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨(R u7 Z335 7),(R Z5277 u107 107),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1171 71),Z6713,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u104 Z2058 104),Z7776,(R u104 Z2058 104),(R u104 Z2058 104)⟩,Z3524⟩,⟨⟨Z599,(R Z5582 u117 117),Z599,Z599⟩,⟨(R (R u91 Z1391 91) u123 123),(R Z6861 u116 116),(R (R u91 Z1391 91) u123 123),(R (R u91 Z1391 91) u123 123)⟩,(R u44 Z2263 44),(R Z4239 u117 117)⟩,⟨⟨Z772,(R Z5755 u107 107),Z772,Z772⟩,⟨Z1644,(R Z7097 u28 28),Z1644,Z1644⟩,(R (R Z2663 u116 116) u123 123),Z4486⟩⟩,⟨⟨⟨(R Z189 u76 76),Z4949,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1047,Z6146,Z1047,Z1047⟩,⟨(R (R Z1868 u108 108) u116 116),Z7577,(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,(R (R u127 (R (R Z3259 u123 123) u125 125) 127) u128 128)⟩,⟨⟨Z387,Z5350,Z387,Z387⟩,⟨(R u84 Z1213 84),Z6749,(R u84 Z1213 84),(R u84 Z1213 84)⟩,(R u104 Z2078 104),Z3649⟩,⟨⟨Z646,Z5645,Z646,Z646⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),Z6892,(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,(R Z2425 u63 63),Z4291⟩,⟨⟨(R u1 Z814 1),Z5786,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1698 65),Z7221,(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2735,Z4543⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4610 u107 107),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u84 Z891 84),Z5817,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1746,(R Z7341 u116 116),Z1746,Z1746⟩,(R u127 Z2860 127)⟩,⟨⟨Z292,(R Z5026 u107 107),Z292,Z292⟩,⟨Z1114,Z6378,Z1114,Z1114⟩,⟨(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166),(R Z7646 u28 28),(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166)⟩,Z3378⟩,⟨⟨(R u12 Z456 12),Z5395,(R u12 Z456 12),(R u12 Z456 12)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z6794,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,(R Z2187 u110 110),Z4068⟩,⟨⟨(R Z701 u110 110),Z5684,(R Z701 u110 110),(R Z701 u110 110)⟩,⟨Z1547,(R Z6961 u28 28),Z1547,Z1547⟩,(R u121 Z2547 121),Z4412⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4666,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u91 (R u84 Z945 84) 91),(R Z5864 u117 117),(R u91 (R u84 Z945 84) 91),(R u91 (R u84 Z945 84) 91)⟩,⟨Z1770,Z7427,Z1770,Z1770⟩,(R u57 Z2945 57)⟩,⟨⟨(R u71 Z321 71),Z5256,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1141 7),(R (R Z6562 u28 28) u116 116),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1997 7),(R Z7721 u116 116),(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3491⟩,⟨⟨(R u91 Z531 91),Z5540,(R u91 Z531 91),(R u91 Z531 91)⟩,⟨Z1340,Z6832,Z1340,Z1340⟩,(R u44 (R u12 Z2251 12) 44),Z4204⟩,⟨⟨(R u71 Z739 71),(R Z5722 u107 107),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u127 Z1595 127),Z7053,(R u127 Z1595 127),(R u127 Z1595 127)⟩,Z2613,Z4452⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4714 u117 117),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R u84 Z1019 84) u116 116),Z6058,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1821,(R Z7510 u116 116),Z1821,Z1821⟩,(R u57 Z3032 57)⟩,⟨⟨(R u7 Z340 7),Z5287,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1182,Z6719,Z1182,Z1182⟩,⟨(R u104 Z2064 104),(R Z7806 u116 116),(R u104 Z2064 104),(R u104 Z2064 104)⟩,Z3550⟩,⟨⟨Z615,Z5592,Z615,Z615⟩,⟨(R u91 (R u84 Z1422 84) 91),Z6868,(R u91 (R u84 Z1422 84) 91),(R u91 (R u84 Z1422 84) 91)⟩,(R (R (R Z2318 u46 46) u61 61) u173 173),Z4246⟩,⟨⟨Z778,(R Z5759 u107 107),Z778,Z778⟩,⟨(R Z1655 u128 128),(R Z7118 u28 28),(R Z1655 u128 128),(R Z1655 u128 128)⟩,Z2668,Z4496⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4986,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1070,Z6190,Z1070,Z1070⟩,⟨Z1877,(R Z7590 u28 28),Z1877,Z1877⟩,Z3318⟩,⟨⟨(R u65 Z415 65),Z5360,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u84 Z1221 84),Z6757,(R u84 Z1221 84),(R u84 Z1221 84)⟩,(R u104 Z2082 104),Z3729⟩,⟨⟨Z652,Z5661,Z652,Z652⟩,⟨Z1490,Z6898,Z1490,Z1490⟩,(R u127 Z2435 127),(R Z4300 u117 117)⟩,⟨⟨(R u65 Z843 65),(R (R Z5792 u107 107) u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1704 65),(R Z7251 u28 28),(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R (R (R Z2744 u54 54) u61 61) u181 181),Z4548⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4580,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u65 Z853 65),(R Z5799 u107 107),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1724,(R Z7276 u116 116),Z1724,Z1724⟩,(R u126 Z2816 126)⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4996,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1076,(R Z6226 u116 116),Z1076,Z1076⟩,⟨Z1902,Z7606,Z1902,Z1902⟩,Z3326⟩,⟨⟨(R u65 Z427 65),(R Z5373 u107 107),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u84 Z1226 84),Z6766,(R u84 Z1226 84),(R u84 Z1226 84)⟩,(R u121 Z2115 121),Z3800⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),(R Z5668 u117 117),(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨(R Z1499 u125 125),Z6917,(R Z1499 u125 125),(R Z1499 u125 125)⟩,Z2454,Z4372⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4624,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z902 84),(R Z5833 u117 117),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1754,(R (R Z7360 u28 28) u116 116),Z1754,Z1754⟩,Z2885⟩,⟨⟨Z297,Z5040,Z297,Z297⟩,⟨Z1123,(R Z6442 u116 116),Z1123,Z1123⟩,⟨(R u104 Z1962 104),Z7667,(R u104 Z1962 104),(R u104 Z1962 104)⟩,Z3388⟩,⟨⟨Z483,Z5409,Z483,Z483⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z6806,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,(R u44 Z2196 44),(R Z4088 u107 107)⟩,⟨⟨(R u7 Z707 7),Z5693,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R Z1578 u27 27) u63 63),Z6986,(R (R Z1578 u27 27) u63 63),(R (R Z1578 u27 27) u63 63)⟩,Z2576,Z4422⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4682,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z997 84),Z5970,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1789,(R (R Z7451 u28 28) u116 116),Z1789,Z1789⟩,(R u121 Z2953 121)⟩,⟨⟨(R u71 Z328 71),(R Z5264 u117 117),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1149 7),(R Z6622 u116 116),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2016 71),(R (R Z7746 u28 28) u116 116),(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3503⟩,⟨⟨(R u12 Z551 12),(R Z5554 u107 107),(R u12 Z551 12),(R u12 Z551 12)⟩,⟨(R u91 Z1373 91),(R Z6842 u28 28),(R u91 Z1373 91),(R u91 Z1373 91)⟩,(R u44 Z2256 44),Z4216⟩,⟨⟨(R u71 Z748 71),Z5740,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z7067,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,(R Z2634 u179 179),Z4463⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4724,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1027,Z6114,Z1027,Z1027⟩,⟨(R u44 Z1833 44),Z7533,(R u44 Z1833 44),(R u44 Z1833 44)⟩,(R (R (R Z3120 u108 108) u123 123) u128 128)⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R Z5308 u117 117),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨Z1202,Z6730,Z1202,Z1202⟩,(R u104 Z2071 104),Z3613⟩,⟨⟨Z628,(R Z5619 u107 107),Z628,Z628⟩,⟨(R u84 Z1435 84),Z6885,(R u84 Z1435 84),(R u84 Z1435 84)⟩,(R (R Z2342 u110 110) u125 125),Z4268⟩,⟨⟨(R Z805 u76 76),Z5774,(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R u1 Z1663 1),Z7139,(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2677,Z4508⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4592 u107 107),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z864,(R Z5805 u107 107),Z864,Z864⟩,⟨Z1734,Z7300,Z1734,Z1734⟩,Z2826⟩,⟨⟨Z269,Z5010,Z269,Z269⟩,⟨Z1088,Z6318,Z1088,Z1088⟩,⟨(R Z1922 u117 117),Z7622,(R Z1922 u117 117),(R Z1922 u117 117)⟩,Z3353⟩,⟨⟨Z440,(R Z5382 u107 107),Z440,Z440⟩,⟨(R u57 Z1242 57),Z6771,(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R u121 Z2128 121),Z3854⟩,⟨⟨Z680,(R Z5674 u107 107),Z680,Z680⟩,⟨(R u126 Z1536 126),Z6926,(R u126 Z1536 126),(R u126 Z1536 126)⟩,Z2507,Z4384⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4640,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z906 84),(R Z5848 u117 117),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1758,Z7377,Z1758,Z1758⟩,(R (R (R (R Z2904 u40 40) u54 54) u64 64) u184 184)⟩,⟨⟨(R u7 Z306 7),Z5054,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1127,(R Z6486 u116 116),Z1127,Z1127⟩,⟨(R Z1975 u110 110),(R Z7676 u116 116),(R Z1975 u110 110),(R Z1975 u110 110)⟩,Z3428⟩,⟨⟨(R Z487 u76 76),Z5509,(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1326,Z6818,Z1326,Z1326⟩,(R u44 Z2244 44),(R Z4108 u117 117)⟩,⟨⟨(R u7 Z719 7),Z5700,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u91 Z1584 91),(R (R Z6999 u28 28) u116 116),(R u91 Z1584 91),(R u91 Z1584 91)⟩,(R (R (R Z2586 u54 54) u58 58) u178 178),Z4432⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4687,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z1002 84),Z5998,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R Z1813 u107 107),(R Z7472 u116 116),(R Z1813 u107 107),(R Z1813 u107 107)⟩,(R (R (R u121 Z2964 121) u123 123) u125 125)⟩,⟨⟨(R u71 Z332 71),Z5270,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1165 71),Z6670,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u71 Z2022 71),(R Z7758 u28 28),(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3519⟩,⟨⟨(R u44 (R u12 Z559 12) 44),Z5570,(R u44 (R u12 Z559 12) 44),(R u44 (R u12 Z559 12) 44)⟩,⟨(R u91 Z1384 91),Z6849,(R u91 Z1384 91),(R u91 Z1384 91)⟩,(R u44 (R u12 Z2260 12) 44),Z4231⟩,⟨⟨Z761,(R Z5748 u117 117),Z761,Z761⟩,⟨Z1635,Z7076,Z1635,Z1635⟩,(R (R Z2660 u116 116) u123 123),(R Z4478 u107 107)⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4935,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1041,Z6134,Z1041,Z1041⟩,⟨Z1848,Z7570,Z1848,Z1848⟩,(R (R u126 (R (R Z3210 u110 110) u125 125) 126) u128 128)⟩,⟨⟨(R u71 Z368 71),Z5338,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u84 Z1209 84),Z6741,(R u84 Z1209 84),(R u84 Z1209 84)⟩,(R u104 Z2075 104),Z3644⟩,⟨⟨Z637,Z5630,Z637,Z637⟩,⟨Z1464,Z6889,Z1464,Z1464⟩,Z2401,(R Z4277 u107 107)⟩,⟨⟨(R Z809 u76 76),Z5780,(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R u65 Z1692 65),(R Z7200 u116 116),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R Z2689 u20 20),Z4536⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4600 u107 107),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z882,(R (R Z5811 u107 107) u117 117),Z882,Z882⟩,⟨Z1741,(R Z7322 u28 28),Z1741,Z1741⟩,(R Z2849 u63 63)⟩,⟨⟨Z287,Z5019,Z287,Z287⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),Z6358,(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166),(R Z7641 u116 116),(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166)⟩,Z3373⟩,⟨⟨(R u12 Z452 12),(R (R Z5386 u107 107) u117 117),(R u12 Z452 12),(R u12 Z452 12)⟩,⟨(R u121 Z1270 121),Z6786,(R u121 Z1270 121),(R u121 Z1270 121)⟩,Z2171,Z3962⟩,⟨⟨Z692,(R Z5678 u107 107),Z692,Z692⟩,⟨(R u126 Z1544 126),Z6940,(R u126 Z1544 126),(R u126 Z1544 126)⟩,(R u121 Z2535 121),Z4400⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4644,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z938 u20 20) u27 27),(R Z5858 u117 117),(R (R Z938 u20 20) u27 27),(R (R Z938 u20 20) u27 27)⟩,⟨Z1762,(R Z7413 u28 28),Z1762,Z1762⟩,(R u57 Z2939 57)⟩,⟨⟨(R u71 Z318 71),Z5233,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1135 7),(R Z6538 u28 28),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1993 7),Z7706,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3446⟩,⟨⟨Z491,Z5526,Z491,Z491⟩,⟨Z1337,Z6823,Z1337,Z1337⟩,(R u44 Z2248 44),Z4116⟩,⟨⟨(R u7 Z725 7),(R Z5713 u117 117),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u91 Z1591 91),Z7038,(R u91 Z1591 91),(R u91 Z1591 91)⟩,(R Z2610 u116 116),Z4447⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4702,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z1010 84),Z6030,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R Z1817 u107 107),(R Z7502 u28 28),(R Z1817 u107 107),(R Z1817 u107 107)⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨(R u7 Z336 7),(R Z5278 u107 107),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1172 71),Z6715,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u104 Z2059 104),(R Z7780 u116 116),(R u104 Z2059 104),(R u104 Z2059 104)⟩,Z3545⟩,⟨⟨Z603,Z5584,Z603,Z603⟩,⟨(R (R u91 Z1392 91) u123 123),Z6863,(R (R u91 Z1392 91) u123 123),(R (R u91 Z1392 91) u123 123)⟩,Z2295,(R Z4240 u117 117)⟩,⟨⟨Z773,(R Z5756 u107 107),Z773,Z773⟩,⟨Z1646,Z7101,Z1646,Z1646⟩,(R (R Z2664 u116 116) u123 123),Z4488⟩⟩,⟨⟨⟨Z194,Z4950,Z194,Z194⟩,⟨Z1049,(R Z6162 u116 116),Z1049,Z1049⟩,⟨Z1871,Z7582,Z1871,Z1871⟩,(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128)⟩,⟨⟨(R u1 Z389 1),(R Z5354 u107 107),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u84 Z1215 84),Z6752,(R u84 Z1215 84),(R u84 Z1215 84)⟩,(R u104 Z2079 104),Z3651⟩,⟨⟨Z647,(R Z5648 u117 117),Z647,Z647⟩,⟨Z1475,Z6893,Z1475,Z1475⟩,(R Z2427 u63 63),Z4292⟩,⟨⟨(R u1 Z817 1),(R Z5789 u107 107),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1700 65),Z7232,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R (R (R Z2740 u54 54) u61 61) u181 181),Z4544⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4612 u107 107),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z892 84),Z5820,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1749,Z7347,Z1749,Z1749⟩,(R u127 Z2868 127)⟩,⟨⟨Z293,(R Z5027 u107 107),Z293,Z293⟩,⟨Z1116,(R Z6394 u116 116),Z1116,Z1116⟩,⟨(R u104 Z1951 104),(R (R Z7650 u28 28) u116 116),(R u104 Z1951 104),(R u104 Z1951 104)⟩,Z3382⟩,⟨⟨Z459,Z5401,Z459,Z459⟩,⟨(R u121 Z1279 121),Z6795,(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R (R Z2188 u108 108) u110 110),Z4072⟩,⟨⟨(R Z702 u110 110),Z5685,(R Z702 u110 110),(R Z702 u110 110)⟩,⟨Z1553,Z6965,Z1553,Z1553⟩,(R u121 Z2548 121),Z4413⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4667,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u91 (R u84 Z948 84) 91),Z5866,(R u91 (R u84 Z948 84) 91),(R u91 (R u84 Z948 84) 91)⟩,⟨Z1773,Z7428,Z1773,Z1773⟩,(R u57 Z2946 57)⟩,⟨⟨(R u71 Z322 71),Z5258,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1143 7),(R Z6566 u28 28),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u104 (R u71 Z2007 71) 104),Z7722,(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,Z3495⟩,⟨⟨(R (R Z541 u76 76) u107 107),Z5549,(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R u91 Z1368 91),Z6833,(R u91 Z1368 91),(R u91 Z1368 91)⟩,(R u44 (R u12 Z2252 12) 44),Z4208⟩,⟨⟨(R u71 Z740 71),(R Z5723 u107 107),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u127 (R u91 Z1597 91) 127),Z7056,(R u127 (R u91 Z1597 91) 127),(R u127 (R u91 Z1597 91) 127)⟩,Z2619,(R Z4456 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4715 u117 117),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R u84 Z1020 84) u116 116),(R Z6062 u28 28),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R u44 Z1826 44),Z7516,(R u44 Z1826 44),(R u44 Z1826 44)⟩,Z3071⟩,⟨⟨(R u7 Z342 7),Z5290,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1184,Z6720,Z1184,Z1184⟩,⟨(R u104 Z2067 104),(R Z7821 u116 116),(R u104 Z2067 104),(R u104 Z2067 104)⟩,Z3608⟩,⟨⟨Z618,Z5595,Z618,Z618⟩,⟨(R u91 (R u84 Z1425 84) 91),Z6871,(R u91 (R u84 Z1425 84) 91),(R u91 (R u84 Z1425 84) 91)⟩,(R (R (R Z2319 u46 46) u61 61) u173 173),Z4247⟩,⟨⟨Z788,Z5766,Z788,Z788⟩,⟨(R Z1656 u128 128),Z7122,(R Z1656 u128 128),(R Z1656 u128 128)⟩,Z2669,(R Z4500 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4989,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1072 u117 117),(R Z6194 u28 28),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1879,(R Z7591 u28 28),Z1879,Z1879⟩,Z3319⟩,⟨⟨(R u65 Z418 65),Z5361,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1222,Z6758,Z1222,Z1222⟩,Z2083,Z3754⟩,⟨⟨Z653,(R Z5663 u107 107),Z653,Z653⟩,⟨(R Z1495 u125 125),(R Z6899 u116 116),(R Z1495 u125 125),(R Z1495 u125 125)⟩,(R u127 Z2437 127),Z4304⟩,⟨⟨(R u65 Z845 65),(R Z5793 u107 107),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1706,(R (R Z7255 u28 28) u116 116),Z1706,Z1706⟩,(R u126 Z2809 126),(R Z4556 u107 107)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24697 ok24697)
