import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1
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
private def s36947 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3211553) (lf 90117) (lf 90117)) (node (lf 4228112411) (lf 7822338316140471222316) (lf 4228112411) (lf 4228112411)) (node (lf 1581241) (lf 9150621008329054142554) (lf 1581241) (lf 1581241)) (node (lf 66526426882133) (lf 828750302432985110) (lf 66526426882133) (lf 66526426882133))) (node (node (lf 352267) (lf 1116978477548142603) (lf 352267) (lf 352267)) (node (lf 15369412773) (lf 8855464075059188760628) (lf 15369412773) (lf 15369412773)) (node (lf 106115691421857) (lf 134703328591940) (lf 106115691421857) (lf 106115691421857)) (node (lf 1859779) (lf 7305676353091263610912) (lf 1859779) (lf 1859779))) (node (node (lf 1812111379) (lf 116553870278663) (lf 1812111379) (lf 1812111379)) (node (lf 103915460059301) (lf 102260353335354) (lf 103915460059301) (lf 103915460059301)) (node (lf 98531217821735768159698950) (lf 7231979435594699227144) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1974385) (lf 7969885243834116915238) (lf 1974385) (lf 1974385))) (node (node (lf 14564139157) (lf 8412553052910864777244) (lf 14564139157) (lf 14564139157)) (node (lf 12148170899) (lf 1026937269984591944) (lf 12148170899) (lf 12148170899)) (node (lf 1695943) (lf 6272640659568023879692) (lf 1695943) (lf 1695943)) (node (lf 1153058410315284696) (lf 1071978769453793374) (lf 1153058410315284696) (lf 1153058410315284696)))) (node (node (node (lf 1204359) (lf 3309867) (lf 1204359) (lf 1204359)) (node (lf 1318945) (lf 8855419034664868462636) (lf 1318945) (lf 1318945)) (node (lf 102816351084699) (lf 1103463281961631756) (lf 102816351084699) (lf 102816351084699)) (node (lf 14832853147) (lf 891795196571336726) (lf 14832853147) (lf 14832853147))) (node (node (lf 918828891648401540) (lf 98960878764039) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 15503515811) (lf 864791189785149494) (lf 15503515811) (lf 15503515811)) (node (lf 9445602264933595480224) (lf 7969624018563054534664) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 57731273252903) (lf 7969849211738563002400) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 46732801122323) (lf 116557292945492) (lf 46732801122323) (lf 46732801122323)) (node (lf 7449468971) (lf 8412697184591615311930) (lf 7449468971) (lf 7449468971)) (node (lf 57729259986953) (lf 891787499989942280) (lf 57729259986953) (lf 57729259986953)) (node (lf 1153054011731607728) (lf 855777394668585002) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 85232590957989897410068490) (lf 8855392004271011168284) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 101716973625493) (lf 1080990361923141704) (lf 101716973625493) (lf 101716973625493)) (node (lf 132505178579089) (lf 999900281742016524) (lf 132505178579089) (lf 132505178579089)) (node (lf 7382745150) (lf 8191327250706466537534) (lf 7382745150) (lf 7382745150)))) (node (node (node (lf 4630683653) (lf 3260743) (lf 4630683653) (lf 4630683653)) (node (lf 1335331) (lf 864790090273521716) (lf 1335331) (lf 1335331)) (node (lf 7084401006900703232156) (lf 1103500666699710496) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 778327) (lf 828755800259641370) (lf 778327) (lf 778327))) (node (node (lf 1695889) (lf 100060390408203) (lf 1695889) (lf 1695889)) (node (lf 828759099600830600) (lf 8855355989767643299894) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 55530236715075) (lf 5903651732698609958920) (lf 55530236715075) (lf 55530236715075)) (node (lf 66527500755045) (lf 7969759141945038684196) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 12147925125) (lf 1080983764853276683) (lf 12147925125) (lf 12147925125)) (node (lf 62126769446957) (lf 8412634137495366893632) (lf 62126769446957) (lf 62126769446957)) (node (lf 1695939) (lf 7010429357724455305228) (lf 1695939) (lf 1695939)) (node (lf 1859795) (lf 891809490222497840) (lf 1859795) (lf 1859795))) (node (node (lf 1286173) (lf 9150666010240467468316) (lf 1286173) (lf 1286173)) (node (lf 105015777091751) (lf 9150611993433217990732) (lf 105015777091751) (lf 105015777091751)) (node (lf 14698569923) (lf 8191291194421656813580) (lf 14698569923) (lf 14698569923)) (node (lf 3260681) (lf 999907975907491910) (lf 3260681) (lf 3260681)))) (node (node (node (lf 581639) (lf 9060401163) (lf 581639) (lf 581639)) (node (lf 55528357404707) (lf 9150503893848021368884) (lf 55528357404707) (lf 55528357404707)) (node (lf 106115691372703) (lf 1103496269726875696) (lf 106115691372703) (lf 106115691372703)) (node (lf 6308954192) (lf 7969849208440028119066) (lf 6308954192) (lf 6308954192))) (node (node (lf 3288604689) (lf 1026922976333217803) (lf 3288604689) (lf 3288604689)) (node (lf 12550774955) (lf 8486529194683838267446) (lf 12550774955) (lf 12550774955)) (node (lf 1026937276964839618) (lf 7674593206973476683784) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 1957999) (lf 828759099599880230) (lf 1957999) (lf 1957999))) (node (node (lf 100615985488019) (lf 9150359765465805717532) (lf 100615985488019) (lf 100615985488019)) (node (lf 132504104607917) (lf 9150566950839874437184) (lf 132504104607917) (lf 132504104607917)) (node (lf 121510062301381) (lf 7305604284502109274124) (lf 121510062301381) (lf 121510062301381)) (node (lf 7986798679) (lf 999906881764573252) (lf 7986798679) (lf 7986798679))) (node (node (lf 103914654638221) (lf 9150422824656682041388) (lf 103914654638221) (lf 103914654638221)) (node (lf 9076653868811560468630) (lf 8855473099850629562452) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9003002018649834406084) (lf 882806691967041556) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3195157)))) (node (node (node (node (lf 155655) (lf 3227941) (lf 155655) (lf 155655)) (node (lf 6375858207) (lf 8855355984270085161004) (lf 6375858207) (lf 6375858207)) (node (lf 1531963) (lf 9150666049822886068324) (lf 1531963) (lf 1531963)) (node (lf 5973385289) (lf 7305658333195195957270) (lf 5973385289) (lf 5973385289))) (node (node (lf 81000833945388945089052676) (lf 94562832187399) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 125905692565637) (lf 9150666023434607001652) (lf 125905692565637) (lf 125905692565637)) (node (lf 106115691323553) (lf 1103512763877933126) (lf 106115691323553) (lf 106115691323553)) (node (lf 57731139018789) (lf 792721502327144480) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 10134659219) (lf 119852807815179) (lf 10134659219) (lf 10134659219)) (node (lf 846773498580123812) (lf 1080966172667084858) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 126457193447558) (lf 8191210127429340741640) (lf 126457193447558) (lf 126457193447558)) (node (lf 62129454063665) (lf 936839988938145830) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 14564139145) (lf 8043645193033766928412) (lf 14564139145) (lf 14564139145)) (node (lf 12550824099) (lf 119852807929928) (lf 12550824099) (lf 12550824099)) (node (lf 16040714439) (lf 8781397853597086302220) (lf 16040714439) (lf 16040714439)) (node (lf 1153058410180837560) (lf 7969876249829001691198) (lf 1153058410180837560) (lf 1153058410180837560)))) (node (node (node (lf 1597587) (lf 3309873) (lf 1597587) (lf 1597587)) (node (lf 2214830097) (lf 9150620983040286703660) (lf 2214830097) (lf 2214830097)) (node (lf 846779546229620890) (lf 1103475376589717516) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 14698569883) (lf 972859989864153110) (lf 14698569883) (lf 14698569883))) (node (node (lf 385041) (lf 954862082686615563) (lf 385041) (lf 385041)) (node (lf 127005875298467) (lf 9150449851752004452406) (lf 127005875298467) (lf 127005875298467)) (node (lf 4765294659) (lf 828743704423596040) (lf 4765294659) (lf 4765294659)) (node (lf 131407143526567) (lf 7674737335355692335136) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 10182836931262867980292) (lf 1035944469373550603) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 11879702699) (lf 9150611983537613340730) (lf 11879702699) (lf 11879702699)) (node (lf 57730333745221) (lf 8191327221019652587528) (lf 57730333745221) (lf 57730333745221)) (node (lf 974899) (lf 882806693846089776) (lf 974899) (lf 974899))) (node (node (lf 102814874558611) (lf 1035913683047989276) (lf 102814874558611) (lf 102814874558611)) (node (lf 9002839869819446395028) (lf 8043735291414593568844) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1080978823360118928) (lf 7969849200743446724620) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 141303889133760) (lf 7674737355146901635140) (lf 141303889133760) (lf 141303889133760)))) (node (node (node (lf 13221568645) (lf 3342673) (lf 13221568645) (lf 13221568645)) (node (lf 3422871587) (lf 918833285130944564) (lf 3422871587) (lf 3422871587)) (node (lf 4362592315) (lf 1103500666968145956) (lf 4362592315) (lf 4362592315)) (node (lf 52232909938767) (lf 8191120065332397817882) (lf 52232909938767) (lf 52232909938767))) (node (node (lf 1433759) (lf 100061329932299) (lf 1433759) (lf 1433759)) (node (lf 101166882275464) (lf 8412670160794827784246) (lf 101166882275464) (lf 101166882275464)) (node (lf 55531042054213) (lf 693629116385280008) (lf 55531042054213) (lf 55531042054213)) (node (lf 66527500755017) (lf 792723701350400036) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 117108525670533) (lf 1080989262411497483) (lf 117108525670533) (lf 117108525670533)) (node (lf 91882494649641645491191824) (lf 8412670166292385923136) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 1679437) (lf 7969660049559096819724) (lf 1679437) (lf 1679437)) (node (lf 2040053) (lf 972874283515314224) (lf 2040053) (lf 2040053))) (node (node (lf 18143888187405) (lf 9150395803058917769260) (lf 18143888187405) (lf 18143888187405)) (node (lf 135802102669479) (lf 981901273039814740) (lf 135802102669479) (lf 135802102669479)) (node (lf 48933972369429) (lf 1071933684510949388) (lf 48933972369429) (lf 48933972369429)) (node (lf 3195149) (lf 8781623070961850581072) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1630343) (lf 819740903148535836) (lf 1630343) (lf 1630343)) (node (lf 10773132750418740527108) (lf 8855392017465150701620) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 864796144299327662) (lf 134702926594110) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 5906235424) (lf 8191291202118238208026) (lf 5906235424) (lf 5906235424))) (node (node (lf 10805715085) (lf 1116994970222805003) (lf 10805715085) (lf 10805715085)) (node (lf 837765199746654370) (lf 9150620988537844842550) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 8412670172895966150788) (lf 828759097586614280) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7584210991) (lf 936849888703545382) (lf 7584210991) (lf 7584210991))) (node (node (lf 14563860629) (lf 9150395794262824747036) (lf 14563860629) (lf 14563860629)) (node (lf 16174686353) (lf 8855473088855513284672) (lf 16174686353) (lf 16174686353)) (node (lf 990906280989720716) (lf 8781343810401557757964) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 16712130743) (lf 972886383511928902) (lf 16712130743) (lf 16712130743))) (node (node (lf 6936696433977169445004) (lf 864785692227010604) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 12953526455) (lf 1035947767908483158) (lf 12953526455) (lf 12953526455)) (node (lf 9003002018649834291348) (lf 101165002719252) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3326229)))) (node (node (node (node (lf 286739) (lf 3227943) (lf 286739) (lf 286739)) (node (lf 14966595743) (lf 8855392013067104190508) (lf 14966595743) (lf 14966595743)) (node (lf 34088820228122) (lf 1103478674856214536) (lf 34088820228122) (lf 34088820228122)) (node (lf 16711885013) (lf 999900282413105174) (lf 16711885013) (lf 16711885013))) (node (node (lf 112710479126669) (lf 1035922479140667403) (lf 112710479126669) (lf 112710479126669)) (node (lf 30239724199971) (lf 837769592020877366) (lf 30239724199971) (lf 30239724199971)) (node (lf 106115557171361) (lf 134706147213416) (lf 106115557171361) (lf 106115557171361)) (node (lf 57181383196708) (lf 891813892027105312) (lf 57181383196708) (lf 57181383196708))) (node (node (lf 10403111059) (lf 136347495497735) (lf 10403111059) (lf 10403111059)) (node (lf 846773498580074636) (lf 8043699252721969889338) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 48933166964805) (lf 7674728314962298044424) (lf 48933166964805) (lf 48933166964805)) (node (lf 62129386946608) (lf 8781650069469870669862) (lf 62129386946608) (lf 62129386946608))) (node (node (lf 972878684649324680) (lf 85767678918684) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 29140413874196) (lf 136347495612488) (lf 29140413874196) (lf 29140413874196)) (node (lf 7583965263) (lf 765688909446594572) (lf 7583965263) (lf 7583965263)) (node (lf 2007261) (lf 7674737351848366751806) (lf 2007261) (lf 2007261)))) (node (node (node (lf 872488965) (lf 3350935) (lf 872488965) (lf 872488965)) (node (lf 10805829789) (lf 819754093999734836) (lf 10805829789) (lf 10805829789)) (node (lf 12685107373) (lf 1103496267310956556) (lf 12685107373) (lf 12685107373)) (node (lf 14832853149) (lf 7010483408616565243930) (lf 14832853149) (lf 14832853149))) (node (node (lf 647179) (lf 1080962874132037643) (lf 647179) (lf 647179)) (node (lf 11208532105) (lf 981884780365283382) (lf 11208532105) (lf 11208532105)) (node (lf 15235326147) (lf 7969660047360073564168) (lf 15235326147) (lf 15235326147)) (node (lf 135805189808295) (lf 8781587015776552484896) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 12147925139) (lf 125351037157387) (lf 12147925139) (lf 12147925139)) (node (lf 11745452199) (lf 954868679756546112) (lf 11745452199) (lf 11745452199)) (node (lf 48933703852041) (lf 5534689831825006821388) (lf 48933703852041) (lf 48933703852041)) (node (lf 64877763379250) (lf 999900284157935664) (lf 64877763379250) (lf 64877763379250))) (node (node (lf 120407194820755) (lf 8486484144393913319452) (lf 120407194820755) (lf 120407194820755)) (node (lf 30239992635415) (lf 981896874993303628) (lf 30239992635415) (lf 30239992635415)) (node (lf 5839167571) (lf 7674728317161321299980) (lf 5839167571) (lf 5839167571)) (node (lf 3227907) (lf 936856481612562500) (lf 3227907) (lf 3227907)))) (node (node (node (lf 11074183301) (lf 3342697) (lf 11074183301) (lf 11074183301)) (node (lf 15235063971) (lf 1026919677798449204) (lf 15235063971) (lf 15235063971)) (node (lf 4362592287) (lf 1103500667102363686) (lf 4362592287) (lf 4362592287)) (node (lf 14967062686) (lf 8191147086930162090010) (lf 14967062686) (lf 14967062686))) (node (node (lf 1187857) (lf 1080963973643681803) (lf 1187857) (lf 1187857)) (node (lf 90067113590792198824411146) (lf 1026920777310191670) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 97926681115943860034904068) (lf 7674566185375712411656) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 66528037642313) (lf 999900283352629284) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 1237015) (lf 1117019159478976523) (lf 1237015) (lf 1237015)) (node (lf 132503030849709) (lf 981890277923536960) (lf 132503030849709) (lf 132503030849709)) (node (lf 5369339916) (lf 7674521151578461880332) (lf 5369339916) (lf 5369339916)) (node (lf 2023543) (lf 936853188446388286) (lf 2023543) (lf 2023543))) (node (node (lf 17594132365324) (lf 7527091331768779194412) (lf 17594132365324) (lf 17594132365324)) (node (lf 135802505322663) (lf 1117009263874195540) (lf 135802505322663) (lf 135802505322663)) (node (lf 48384216547348) (lf 7231817312605183361044) (lf 48384216547348) (lf 48384216547348)) (node (lf 3326221) (lf 1071978764487688286) (lf 3326221) (lf 3326221)))) (node (node (node (lf 9740205138888510980100) (lf 85766739034123) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 15369281699) (lf 1035926877187522612) (lf 15369281699) (lf 15369281699)) (node (lf 860289795624386718) (lf 134704671424600) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 6778806307) (lf 8781650062872800903194) (lf 6778806307) (lf 6778806307))) (node (node (lf 11879456905) (lf 105562176667712) (lf 11879456905) (lf 11879456905)) (node (lf 24741897609229) (lf 7822284280641524072506) (lf 24741897609229) (lf 24741897609229)) (node (lf 56629748359235) (lf 855785093397463048) (lf 56629748359235) (lf 56629748359235)) (node (lf 16175194343) (lf 1071957877524906022) (lf 16175194343) (lf 16175194343))) (node (node (lf 12416376969) (lf 819740899860201500) (lf 12416376969) (lf 12416376969)) (node (lf 3691421747) (lf 112155958018120) (lf 3691421747) (lf 3691421747)) (node (lf 7449747535) (lf 7231844329804901122060) (lf 7449747535) (lf 7449747535)) (node (lf 66528373178456) (lf 972891881070067792) (lf 66528373178456) (lf 66528373178456))) (node (node (lf 8117414155484147122316) (lf 9150449846254446313516) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 16711622839) (lf 1080989262411497558) (lf 16711622839) (lf 16711622839)) (node (lf 52232641470487) (lf 882786897804951572) (lf 52232641470487) (lf 52232641470487)) (lf 3277079)))) (node (node (node (node (lf 1106053) (lf 3162411) (lf 1106053) (lf 1106053)) (node (lf 12819095703) (lf 1080958476085805100) (lf 12819095703) (lf 12819095703)) (node (lf 103916399648923) (lf 1103496267042521096) (lf 103916399648923) (lf 103916399648923)) (node (lf 51683154083866) (lf 8191210135125922136086) (lf 51683154083866) (lf 51683154083866))) (node (node (lf 112711552835717) (lf 819754097288069172) (lf 112711552835717) (lf 112711552835717)) (node (lf 10847144912193109417990) (lf 9150422830154240180278) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 141300197630113) (lf 828739306377019400) (lf 141300197630113) (lf 141300197630113)) (node (lf 134155788124324) (lf 101165808025632) (lf 134155788124324) (lf 134155788124324))) (node (node (lf 14161240211) (lf 981896874993221643) (lf 14161240211) (lf 14161240211)) (node (lf 4228259887) (lf 9150539925943575281722) (lf 4228259887) (lf 4228259887)) (node (lf 57729796874311) (lf 8781532959386884407304) (lf 57729796874311) (lf 57729796874311)) (node (lf 141303419117745) (lf 792726999885283370) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 50031738724379) (lf 1116978477548503068) (lf 50031738724379) (lf 50031738724379)) (node (lf 3557064724) (lf 1117012562409111624) (lf 3557064724) (lf 3557064724)) (node (lf 5436448785) (lf 792710507210866700) (lf 5436448785) (lf 5436448785)) (node (lf 7449862207) (lf 8781541996272953114686) (lf 7449862207) (lf 7449862207)))) (node (node (node (lf 1409392645) (lf 3342661) (lf 1409392645) (lf 1409392645)) (node (lf 12953329821) (lf 9150422829054728552500) (lf 12953329821) (lf 12953329821)) (node (lf 12953559197) (lf 1103500665894404116) (lf 12953559197) (lf 12953559197)) (node (lf 995415378645057692) (lf 7231862351899992031258) (lf 995415378645057692) (lf 995415378645057692))) (node (node (lf 81605370723245044590002182) (lf 837769590141796363) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12416589989) (lf 1116992771199664182) (lf 12416589989) (lf 12416589989)) (node (lf 1728707) (lf 7305586267904576503816) (lf 1728707) (lf 1728707)) (node (lf 1108012517094375590) (lf 1071944679627227168) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 117110136283283) (lf 136348502523990) (lf 117110136283283) (lf 117110136283283)) (node (lf 16040452263) (lf 1080969471201968192) (lf 16040452263) (lf 16040452263)) (node (lf 1695949) (lf 6124985642184786214924) (lf 1695949) (lf 1695949)) (node (lf 2007219) (lf 8191210149419573297200) (lf 2007219) (lf 2007219))) (node (node (lf 981871590655615122) (lf 8855464061865049227292) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 531454995955236886) (lf 1117004865827684428) (lf 531454995955236886) (lf 531454995955236886)) (node (lf 6107619411) (lf 7969885229540465754124) (lf 6107619411) (lf 6107619411)) (node (lf 3318163) (lf 936857581124190278) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1105927) (lf 3342703) (lf 1105927) (lf 1105927)) (node (lf 12013887651) (lf 7822338320538517733428) (lf 12013887651) (lf 12013887651)) (node (lf 106115691405495) (lf 1103500667370799146) (lf 106115691405495) (lf 106115691405495)) (node (lf 6376071249) (lf 999900282681540634) (lf 6376071249) (lf 6376071249))) (node (node (lf 5435957261) (lf 102259413696523) (lf 5435957261) (lf 5435957261)) (node (lf 102816082665643) (lf 8412697182392592056374) (lf 102816082665643) (lf 102816082665643)) (node (lf 125908377247941) (lf 738665112659066888) (lf 125908377247941) (lf 125908377247941)) (node (lf 1958115) (lf 7674737337554715590692) (lf 1958115) (lf 1958115))) (node (node (lf 84023517546408279781031942) (lf 7084324429206577840156) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12953460909) (lf 1116998268757917760) (lf 12953460909) (lf 12953460909)) (node (lf 14832771277) (lf 6493947545257412608012) (lf 14832771277) (lf 14832771277)) (node (lf 8121147447) (lf 1071961177267748926) (lf 8121147447) (lf 8121147447))) (node (node (lf 121506840682651) (lf 7084387488397454164012) (lf 121506840682651) (lf 121506840682651)) (node (lf 9076653869361651925158) (lf 9150566961834990714964) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 117112149942421) (lf 7231844334202947633172) (lf 117112149942421) (lf 117112149942421)) (lf 3260687))) (node (node (node (lf 1122437) (lf 981870486713761803) (lf 1122437) (lf 1122437)) (node (lf 12148121765) (lf 8486484157588052852788) (lf 12148121765) (lf 12148121765)) (node (lf 4362584096) (lf 1103500668712976446) (lf 4362584096) (lf 4362584096)) (node (lf 15369789603) (lf 828753601639006240) (lf 15369789603) (lf 15369789603))) (node (node (lf 14027202705) (lf 1035933474257109003) (lf 14027202705) (lf 14027202705)) (node (lf 24741830492172) (lf 8486367067296275890234) (lf 24741830492172) (lf 24741830492172)) (node (lf 56630687948871) (lf 972878683709308936) (lf 56630687948871) (lf 56630687948871)) (node (lf 132507192058031) (lf 8781505954281794551846) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 12416458901) (lf 9150404801462079504412) (lf 12416458901) (lf 12416458901)) (node (lf 3959873587) (lf 1080976068271767624) (lf 3959873587) (lf 3959873587)) (node (lf 1712335) (lf 828752500785184780) (lf 1712335) (lf 1712335)) (node (lf 141303956299993) (lf 999917876880851032) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 2214846487) (lf 981879282807144492) (lf 2214846487) (lf 2214846487)) (node (lf 136902151184565) (lf 1117024657037197398) (lf 136902151184565) (lf 136902151184565)) (node (lf 4353854988144777773078) (lf 936830093333495828) (lf 4353854988144777773078) (lf 4353854988144777773078)) (lf 3195163))))) (node (node (node (node (node (lf 155653) (lf 3244321) (lf 155653) (lf 155653)) (node (lf 6375596059) (lf 918828887755554860) (lf 6375596059) (lf 6375596059)) (node (lf 16711688377) (lf 9150666044325327929434) (lf 16711688377) (lf 16711688377)) (node (lf 5973401673) (lf 7305631311597431685142) (lf 5973401673) (lf 5973401673))) (node (node (lf 1155085) (lf 810742494416699403) (lf 1155085) (lf 1155085)) (node (lf 15369281669) (lf 9150611980239078457396) (lf 15369281669) (lf 15369281669)) (node (lf 106115691389105) (lf 1103496271203270726) (lf 106115691389105) (lf 106115691389105)) (node (lf 1859747) (lf 765699904562872352) (lf 1859747) (lf 1859747))) (node (node (lf 5570207763) (lf 116557292929096) (lf 5570207763) (lf 5570207763)) (node (lf 95119232770189) (lf 981886979388538938) (lf 95119232770189) (lf 95119232770189)) (node (lf 127007486173379) (lf 7305766411889671651336) (lf 127007486173379) (lf 127007486173379)) (node (lf 62129856913489) (lf 8191246172719034187814) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 12416458889) (lf 8855274910680699322396) (lf 12416458889) (lf 12416458889)) (node (lf 12550856883) (lf 1035944469373550664) (lf 12550856883) (lf 12550856883)) (node (lf 1827023) (lf 828753600296828940) (lf 1827023) (lf 1827023)) (node (lf 1153058410315284664) (lf 130854232637544) (lf 1153058410315284664) (lf 1153058410315284664)))) (node (node (node (lf 1335431) (lf 3178801) (lf 1335431) (lf 1335431)) (node (lf 35736342749213) (lf 9150566939844758159404) (lf 35736342749213) (lf 35736342749213)) (node (lf 855787295844221098) (lf 1103466580496564236) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 14967070931) (lf 8781541974282720559126) (lf 14967070931) (lf 14967070931))) (node (node (lf 918828892453732493) (lf 98965106786356) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 12282355879) (lf 8043645207327418089526) (lf 12282355879) (lf 12282355879)) (node (lf 9445602264933327044768) (lf 630578721601978376) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 61029808136231) (lf 855771897110446112) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 29139004465157) (lf 116554004594699) (lf 29139004465157) (lf 29139004465157)) (node (lf 4228243495) (lf 8486484160886587736122) (lf 4228243495) (lf 4228243495)) (node (lf 48933703852101) (lf 7969930263337716285448) (lf 48933703852101) (lf 48933703852101)) (node (lf 140753663295664) (lf 7674737340853250474026) (lf 140753663295664) (lf 140753663295664))) (node (node (lf 87421711769747) (lf 9150539909450900865052) (lf 87421711769747) (lf 87421711769747)) (node (lf 103915996881045) (lf 1117019159478976584) (lf 103915996881045) (lf 103915996881045)) (node (lf 131955422773452) (lf 101164465848332) (lf 131955422773452) (lf 131955422773452)) (node (lf 17249018097) (lf 972881980096708670) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 9463472261) (lf 3293511) (lf 9463472261) (lf 9463472261)) (node (lf 2617548835) (lf 8043645206227906461748) (lf 2617548835) (lf 2617548835)) (node (lf 1564735) (lf 1103475378200330276) (lf 1564735) (lf 1564735)) (node (lf 6376054815) (lf 7010528444612839030810) (lf 6376054815) (lf 6376054815))) (node (node (lf 1302663) (lf 954863185621057590) (lf 1302663) (lf 1302663)) (node (lf 101166882275492) (lf 9150503894947532996662) (lf 101166882275492) (lf 101166882275492)) (node (lf 55530505150531) (lf 828747002958528520) (lf 55530505150531) (lf 55530505150531)) (node (lf 57731273498697) (lf 765702103586127908) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 14295408773) (lf 1117012562409111563) (lf 14295408773) (lf 14295408773)) (node (lf 62126769446929) (lf 8855355995265201438784) (lf 62126769446929) (lf 62126769446929)) (node (lf 1794255) (lf 7231790286609372577804) (lf 1794255) (lf 1794255)) (node (lf 1859763) (lf 7969930285327948841008) (lf 1859763) (lf 1859763))) (node (node (lf 18143888236565) (lf 810742495758942252) (lf 18143888236565) (lf 18143888236565)) (node (lf 105015777091735) (lf 8855473095452583051340) (lf 105015777091735) (lf 105015777091735)) (node (lf 14698569875) (lf 936825695286984716) (lf 14698569875) (lf 14698569875)) (node (lf 3293449) (lf 8781650087062056714310) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1122439) (lf 126452897726475) (lf 1122439) (lf 1122439)) (node (lf 55528894275619) (lf 954862082821095476) (lf 55528894275619) (lf 55528894275619)) (node (lf 105015911309487) (lf 1103500667773452336) (lf 105015911309487) (lf 105015911309487)) (node (lf 6308954144) (lf 8191210137324945391642) (lf 6308954144) (lf 6308954144))) (node (node (lf 5436088337) (lf 1035930175722176523) (lf 5436088337) (lf 5436088337)) (node (lf 11745452195) (lf 8855464076158700388406) (lf 11745452195) (lf 11745452195)) (node (lf 954875284410613892) (lf 7969741112153366380552) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 7584211047) (lf 855785095410728998) (lf 7584211047) (lf 7584211047))) (node (node (lf 819742003734659206) (lf 810733699665920028) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 132503030833297) (lf 8486529200181396406336) (lf 132503030833297) (lf 132503030833297)) (node (lf 114912724033677) (lf 7674539165976971395084) (lf 114912724033677) (lf 114912724033677)) (node (lf 7986798647) (lf 107764488405060) (lf 7986798647) (lf 7986798647))) (node (node (lf 121506840682637) (lf 864785691287486508) (lf 121506840682637) (lf 121506840682637)) (node (lf 106115288719541) (lf 9150621005030519259220) (lf 106115288719541) (lf 106115288719541)) (node (lf 9003002018649834406036) (lf 891813891221798932) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3227925)))) (node (node (node (node (lf 155659) (lf 3309861) (lf 155659) (lf 155659)) (node (lf 10805829787) (lf 9150503889449974857772) (lf 10805829787) (lf 10805829787)) (node (lf 34638576050203) (lf 9150666050922397696102) (lf 34638576050203) (lf 34638576050203)) (node (lf 8120901717) (lf 891813891356016662) (lf 8120901717) (lf 8120901717))) (node (node (lf 81000834017446539126980612) (lf 918828887084204043) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 125906229436549) (lf 837769591081353270) (lf 125906229436549) (lf 125906229436549)) (node (lf 141300197744817) (lf 134704133898320) (lf 141300197744817) (lf 141300197744817)) (node (lf 57181383442500) (lf 8781442900588476366880) (lf 57181383442500) (lf 57181383442500))) (node (node (lf 10403094675) (lf 125351037042699) (lf 10403094675) (lf 10403094675)) (node (lf 792728653582860428) (lf 1116994970222919738) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 126457663250566) (lf 855758702970912776) (lf 126457663250566) (lf 126457663250566)) (node (lf 62129789796432) (lf 8191327237512327004198) (lf 62129789796432) (lf 62129789796432))) (node (node (lf 828750302433935496) (lf 9150449837458353291292) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 12550824083) (lf 125351037157448) (lf 12550824083) (lf 12550824083)) (node (lf 16040845519) (lf 828755799320117260) (lf 16040845519) (lf 16040845519)) (node (lf 2105589) (lf 8191237178713918963774) (lf 2105589) (lf 2105589)))) (node (node (node (lf 1597603) (lf 3326257) (lf 1597603) (lf 1597603)) (node (lf 4362346525) (lf 9150666019036560490540) (lf 4362346525) (lf 4362346525)) (node (lf 855786745484361882) (lf 1103478675124649996) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 999920078253867162) (lf 8781623039076013375510) (lf 999920078253867162) (lf 999920078253867162))) (node (node (lf 647185) (lf 98961818288139) (lf 647185) (lf 647185)) (node (lf 8486322024707295297670) (lf 918834384642572342) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 13356277955) (lf 7231790284410349322248) (lf 13356277955) (lf 13356277955)) (node (lf 127008828350631) (lf 7969885240535582031904) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 10182981046450943836164) (lf 1080980466318344203) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 11879702695) (lf 9150620990736868098106) (lf 11879702695) (lf 11879702695)) (node (lf 48933166948361) (lf 972852293282758664) (lf 48933166948361) (lf 48933166948361)) (node (lf 811091) (lf 891813893100847152) (lf 811091) (lf 811091))) (node (node (lf 120407060603027) (lf 1080949679992782876) (lf 120407060603027) (lf 120407060603027)) (node (lf 9002857884217955877012) (lf 8486457149184428113996) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 131955422773392) (lf 8191210129628363997196) (lf 131955422773392) (lf 131955422773392)) (node (lf 3162371) (lf 7969885260326791331908) (lf 3162371) (lf 3162371)))) (node (node (node (lf 10000375941) (lf 3318163) (lf 10000375941) (lf 10000375941)) (node (lf 11208532131) (lf 954862082686779444) (lf 11208532131) (lf 11208532131)) (node (lf 35738356211759) (lf 134701181108260) (lf 35738356211759) (lf 35738356211759)) (node (lf 6376087639) (lf 765696606027989018) (lf 6376087639) (lf 6376087639))) (node (node (lf 1695903) (lf 981884780365135883) (lf 1695903) (lf 1695903)) (node (lf 101166882259080) (lf 8855392018564662329398) (lf 101166882259080) (lf 101166882259080)) (node (lf 55531042086981) (lf 828750301493461000) (lf 55531042086981) (lf 55531042086981)) (node (lf 66528037642341) (lf 855785095276511268) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 117110136348821) (lf 1117018060974129252) (lf 117110136348821) (lf 117110136348821)) (node (lf 11216124835161333678096) (lf 8486457142587358347328) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 44535388872717) (lf 8191020978444014092300) (lf 44535388872717) (lf 44535388872717)) (node (lf 2007269) (lf 8781623053369664536624) (lf 2007269) (lf 2007269))) (node (node (lf 17594132414484) (lf 6863008545114027376684) (lf 17594132414484) (lf 17594132414484)) (node (lf 135802102669463) (lf 1026937269984608340) (lf 135802102669463) (lf 135802102669463)) (node (lf 46734814781461) (lf 7674521155976508391444) (lf 46734814781461) (lf 46734814781461)) (node (lf 3244301) (lf 999913473465630800) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1122313) (lf 819740897712504843) (lf 1122313) (lf 1122313)) (node (lf 10773348923200854310916) (lf 9150539922645040398388) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 864796144299327646) (lf 134703329247300) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 1859683) (lf 936833391868379162) (lf 1859683) (lf 1859683))) (node (node (lf 11879456909) (lf 105562176553024) (lf 11879456909) (lf 11879456909)) (node (lf 1417261) (lf 9150666024534118629430) (lf 1417261) (lf 1417261)) (node (lf 1026937276964839556) (lf 7231916385199915925512) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 7449927759) (lf 972878685722574886) (lf 7449927759) (lf 7449927759))) (node (node (lf 10805764233) (lf 6863008536317934354460) (lf 10805764233) (lf 10805764233)) (node (lf 132504104607889) (lf 9150620994035402981440) (lf 132504104607889) (lf 132504104607889)) (node (lf 1695823) (lf 6493974566855176880140) (lf 1695823) (lf 1695823)) (node (lf 16577781943) (lf 999907981276201030) (lf 16577781943) (lf 16577781943))) (node (node (lf 8117288054694580748428) (lf 8043645201829859950636) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 12953526455) (lf 1080983764853276758) (lf 12953526455) (lf 12953526455)) (node (lf 52232775721031) (lf 1071957876316946452) (lf 52232775721031) (lf 52232775721031)) (lf 3162391)))) (node (node (node (node (lf 548883) (lf 3260711) (lf 548883) (lf 548883)) (node (lf 10671579287) (lf 9150539918246993887276) (lf 10671579287) (lf 10671579287)) (node (lf 32438948806682) (lf 134702523547656) (lf 32438948806682) (lf 32438948806682)) (node (lf 16644776148) (lf 1071957876451164182) (lf 16644776148) (lf 16644776148))) (node (node (lf 112711552868493) (lf 1080958476085461003) (lf 112711552868493) (lf 112711552868493)) (node (lf 10846928735012479320070) (lf 8043618185729653817398) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 106115557105825) (lf 5460866824533992112136) (lf 106115557105825) (lf 106115557105825)) (node (lf 134155788370116) (lf 936849888300892192) (lf 134155788370116) (lf 134155788370116))) (node (node (lf 12013723795) (lf 136348502523976) (lf 12013723795) (lf 12013723795)) (node (lf 1433647) (lf 8412634134196832010298) (lf 1433647) (lf 1433647)) (node (lf 57729259987013) (lf 7969876220142187741192) (lf 57729259987013) (lf 57729259987013)) (node (lf 141303419363537) (lf 828759099868315690) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 972878685320429704) (lf 1026906483658915868) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 3557179428) (lf 1026940568519524424) (lf 3557179428) (lf 3557179428)) (node (lf 5436448841) (lf 8781415867995595816972) (lf 5436448841) (lf 5436448841)) (node (lf 2007229) (lf 7969885257028256448574) (lf 2007229) (lf 2007229)))) (node (node (node (lf 1409359877) (lf 3178821) (lf 1409359877) (lf 1409359877)) (node (lf 106113677910173) (lf 8043600170231632674868) (lf 106113677910173) (lf 106113677910173)) (node (lf 12685107357) (lf 134699570495500) (lf 12685107357) (lf 12685107357)) (node (lf 14832804045) (lf 7231844337501482516506) (lf 14832804045) (lf 14832804045))) (node (node (lf 385055) (lf 1116991671687872519) (lf 385055) (lf 385055)) (node (lf 12416589991) (lf 1026920777310076982) (lf 12416589991) (lf 12416589991)) (node (lf 1630403) (lf 666607518621007880) (lf 1630403) (lf 1630403)) (node (lf 1108016365720846534) (lf 8191327234213792120864) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 14295408787) (lf 126452897726550) (lf 14295408787) (lf 14295408787)) (node (lf 12819226795) (lf 105558888218688) (lf 12819226795) (lf 12819226795)) (node (lf 57729796874249) (lf 5682263784414951669772) (lf 57729796874249) (lf 57729796874249)) (node (lf 2023669) (lf 101166881767472) (lf 2023669) (lf 2023669))) (node (node (lf 120409073901723) (lf 8855419025868775440412) (lf 120409073901723) (lf 120409073901723)) (node (lf 34638307581975) (lf 1026932871938097228) (lf 34638307581975) (lf 34638307581975)) (node (lf 6107603027) (lf 7969876222341210996748) (lf 6107603027) (lf 6107603027)) (node (lf 3252619) (lf 8191327254005001420868) (lf 3252619) (lf 3252619)))) (node (node (node (lf 13221666949) (lf 3162479) (lf 13221666949) (lf 13221666949)) (node (lf 11476983971) (lf 1035926877187407924) (lf 11476983971) (lf 11476983971)) (node (lf 4228341815) (lf 1103512761730449446) (lf 4228341815) (lf 4228341815)) (node (lf 122610177917086) (lf 855785094605422618) (lf 122610177917086) (lf 122610177917086))) (node (node (lf 1140957193) (lf 1116992771199516683) (lf 1140957193) (lf 1140957193)) (node (lf 10994466657705893576714) (lf 1035927976699150390) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 117111747289283) (lf 720650714149552136) (lf 117111747289283) (lf 117111747289283)) (node (lf 13282160193960349040712) (lf 1071957877390688292) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 10256632915856606773254) (lf 1117024657037197319) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12953460911) (lf 1026926274868330560) (lf 12953460911) (lf 12953460911)) (node (lf 5167939596) (lf 675616916899020812) (lf 5167939596) (lf 5167939596)) (node (lf 991351) (lf 972881985465417790) (lf 991351) (lf 991351))) (node (node (lf 88521223397525) (lf 819749695953223724) (lf 88521223397525) (lf 88521223397525)) (node (lf 135802505322647) (lf 8412697198885266473044) (lf 135802505322647) (lf 135802505322647)) (node (lf 46734747664404) (lf 7305604288900155785236) (lf 46734747664404) (lf 46734747664404)) (lf 3162383))) (node (node (node (lf 1188989884648439812) (lf 918820090991050763) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 99517413499043) (lf 1080962874132316212) (lf 99517413499043) (lf 99517413499043)) (node (lf 1581121) (lf 134705074077790) (lf 1581121) (lf 1581121)) (node (lf 15504023779) (lf 828752502127362080) (lf 15504023779) (lf 15504023779))) (node (node (lf 14026940553) (lf 105558888153099) (lf 14026940553) (lf 14026940553)) (node (lf 26941055082509) (lf 864793388808405050) (lf 26941055082509) (lf 26941055082509)) (node (lf 47834058006599) (lf 882806691161735176) (lf 47834058006599) (lf 47834058006599)) (node (lf 16175194319) (lf 7231979452087373643814) (lf 16175194319) (lf 16175194319))) (node (node (lf 14563860617) (lf 8043600157037493141532) (lf 14563860617) (lf 14563860617)) (node (lf 3959857203) (lf 981896874993221704) (lf 3959857203) (lf 3959857203)) (node (lf 6375989319) (lf 7305631306099873546252) (lf 6375989319) (lf 6375989319)) (node (lf 8121139304) (lf 999913478834339920) (lf 8121139304) (lf 8121139304))) (node (node (lf 8117414157133615890572) (lf 918828887084433452) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 16711622839) (lf 1117018059967332438) (lf 16711622839) (lf 16711622839)) (node (lf 52232641372183) (lf 7674737328758622568468) (lf 52232641372183) (lf 52232641372183)) (lf 3293463)))) (node (node (node (node (lf 1204357) (lf 3195179) (lf 1204357) (lf 1204357)) (node (lf 14966579351) (lf 1116987273641639980) (lf 14966579351) (lf 14966579351)) (node (lf 105015911276715) (lf 1103500665089097736) (lf 105015911276715) (lf 105015911276715)) (node (lf 6308978714) (lf 882787997316579350) (lf 6308978714) (lf 6308978714))) (node (node (lf 112711552966797) (lf 819754091852234763) (lf 112711552966797) (lf 112711552966797)) (node (lf 88859811120685952352403462) (lf 864791188845625398) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 7121298999747529801888) (lf 7231754255613330292744) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 1892455) (lf 1071957877122252832) (lf 1892455) (lf 1892455))) (node (node (lf 7748434236364146507923) (lf 1035940071326973963) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7449485359) (lf 1026922976333447226) (lf 7449485359) (lf 7449485359)) (node (lf 44535120453641) (lf 7674737322161552801800) (lf 44535120453641) (lf 44535120453641)) (node (lf 140753663541456) (lf 936849888971980842) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 85231410240267290920763402) (lf 8855355975473992138780) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 103915996995749) (lf 1035953265466703944) (lf 103915996995749) (lf 103915996995749)) (node (lf 7583965257) (lf 855785093665898508) (lf 7583965257) (lf 7583965257)) (node (lf 7919747166) (lf 7969930293024530235454) (lf 7919747166) (lf 7919747166)))) (node (node (node (lf 2483134469) (lf 3162439) (lf 2483134469) (lf 2483134469)) (node (lf 106113677893777) (lf 864790089333997620) (lf 106113677893777) (lf 106113677893777)) (node (lf 12685058221) (lf 1103500666028621846) (lf 12685058221) (lf 12685058221)) (node (lf 1826911) (lf 6272640667264605274138) (lf 1826911) (lf 1826911))) (node (node (lf 1187975) (lf 864791188308672523) (lf 1187975) (lf 1187975)) (node (lf 11879620745) (lf 7822338321638029361206) (lf 11879620745) (lf 11879620745)) (node (lf 1859779) (lf 7674521149379438624776) (lf 1859779) (lf 1859779)) (node (lf 1108016365720617126) (lf 828753601907441700) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 10537312389) (lf 136347495612427) (lf 10537312389) (lf 10537312389)) (node (lf 16040583343) (lf 1116998268757803072) (lf 16040583343) (lf 16040583343)) (node (lf 14698520771) (lf 6272559594774731063308) (lf 14698520771) (lf 14698520771)) (node (lf 2023651) (lf 855780693203468336) (lf 2023651) (lf 2023651))) (node (node (lf 981886983952629915) (lf 9150611967044938924060) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 105015777091763) (lf 9150566957436944203852) (lf 105015777091763) (lf 105015777091763)) (node (lf 14698586323) (lf 891789699013197836) (lf 14698586323) (lf 14698586323)) (node (lf 3178761) (lf 8191327255104513048646) (lf 3178761) (lf 3178761)))) (node (node (node (lf 73735) (lf 3252619) (lf 73735) (lf 73735)) (node (lf 15235113123) (lf 918833285802065972) (lf 15235113123) (lf 15235113123)) (node (lf 106115691405487) (lf 134701583761450) (lf 106115691405487) (lf 106115691405487)) (node (lf 6376071201) (lf 1071957876719599642) (lf 6376071201) (lf 6376071201))) (node (node (lf 2214731785) (lf 918836583665713163) (lf 2214731785) (lf 2214731785)) (node (lf 11745468587) (lf 8486484158687564480566) (lf 11745468587) (lf 11745468587)) (node (lf 117111747289221) (lf 828753600028393480) (lf 117111747289221) (lf 117111747289221)) (node (lf 1958059) (lf 936838889426518052) (lf 1958059) (lf 1958059))) (node (node (lf 10671546515) (lf 774704902646890524) (lf 10671546515) (lf 10671546515)) (node (lf 11879686289) (lf 8412697187890150195264) (lf 11879686289) (lf 11879686289)) (node (lf 14027432077) (lf 828747003226963980) (lf 14027432077) (lf 14027432077)) (node (lf 974951) (lf 891820490707484740) (lf 974951) (lf 974951))) (node (node (lf 86322065875085) (lf 837764093523214380) (lf 86322065875085) (lf 86322065875085)) (node (lf 9076653869361651925142) (lf 8486529211176512684116) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 121510599237829) (lf 7305631310497920057364) (lf 121510599237829) (lf 121510599237829)) (lf 3293455))) (node (node (node (lf 1187977) (lf 1026906483658555403) (lf 1187977) (lf 1187977)) (node (lf 11611185285) (lf 8855419039062914973748) (lf 11611185285) (lf 11611185285)) (node (lf 35738289045536) (lf 1103490773510832196) (lf 35738289045536) (lf 35738289045536)) (node (lf 1892579) (lf 7305658338692754096160) (lf 1892579) (lf 1892579))) (node (node (lf 7674638256168252833928) (lf 1080969471201902603) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 26391299260428) (lf 9150449853951027707962) (lf 26391299260428) (lf 26391299260428)) (node (lf 98530627489893313900199942) (lf 999900281473581064) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16040911055) (lf 7674728331454972461094) (lf 16040911055) (lf 16040911055))) (node (node (lf 14563942549) (lf 7084387479601361141788) (lf 14563942549) (lf 14563942549)) (node (lf 12282405043) (lf 1117004865827602504) (lf 12282405043) (lf 12282405043)) (node (lf 14027448519) (lf 7674584201973245181964) (lf 14027448519) (lf 14027448519)) (node (lf 141303956299961) (lf 118759604682840) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 4228128799) (lf 1026915279751938092) (lf 4228128799) (lf 4228128799)) (node (lf 1515701) (lf 8486529214475047567450) (lf 1515701) (lf 1515701)) (node (lf 1777753) (lf 6272586621870053474326) (lf 1777753) (lf 1777753)) (lf 3244315))))) (node (node (node (node (node (lf 286725) (lf 3277089) (lf 286725) (lf 286725)) (node (lf 4228112407) (lf 8412634126500250615852) (lf 4228112407) (lf 4228112407)) (node (lf 16711688377) (lf 8855473108646722584676) (lf 16711688377) (lf 16711688377)) (node (lf 8120901719) (lf 720658410730946582) (lf 8120901719) (lf 8120901719))) (node (node (lf 42334217805837) (lf 837764092583575563) (lf 42334217805837) (lf 42334217805837)) (node (lf 99517413499013) (lf 8855473082258443518004) (lf 99517413499013) (lf 99517413499013)) (node (lf 106115691389089) (lf 1103500669249847366) (lf 106115691389089) (lf 106115691389089)) (node (lf 1876069) (lf 7305703374689027883040) (lf 1876069) (lf 1876069))) (node (node (lf 1812127763) (lf 9060401224) (lf 1812127763) (lf 1812127763)) (node (lf 103915728511141) (lf 1026922976333332538) (lf 103915728511141) (lf 103915728511141)) (node (lf 113263053914246) (lf 7674701293364533772296) (lf 113263053914246) (lf 113263053914246)) (node (lf 62129856913457) (lf 891803992664358950) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 14563942537) (lf 9150422815860589019164) (lf 14563942537) (lf 14563942537)) (node (lf 12282388643) (lf 1080980466318344264) (lf 12282388643) (lf 12282388643)) (node (lf 1958095) (lf 7305658327697637818380) (lf 1958095) (lf 1958095)) (node (lf 9445854497302812229816) (lf 7305793463174249873470) (lf 9445854497302812229816) (lf 9445854497302812229816)))) (node (node (node (lf 1597575) (lf 3211569) (lf 1597575) (lf 1597575)) (node (lf 4362346527) (lf 8486529189186280128556) (lf 4362346527) (lf 4362346527)) (node (lf 855787295844221082) (lf 1103469879031496716) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 122610245066907) (lf 8191291199919214952470) (lf 122610245066907) (lf 122610245066907))) (node (node (lf 918828892453707908) (lf 98960878764043) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 15503581351) (lf 8412580088802280210486) (lf 15503581351) (lf 15503581351)) (node (lf 9445602263833815416992) (lf 5682263782215928414216) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 4353927054535982596166) (lf 7305793446681575456800) (lf 4353927054535982596166) (lf 4353927054535982596166))) (node (node (lf 46732801187861) (lf 981901273039798283) (lf 46732801187861) (lf 46732801187861)) (node (lf 7449468967) (lf 8855419042361449857082) (lf 7449468967) (lf 7449468967)) (node (lf 57729796874309) (lf 8191291192222633558024) (lf 57729796874309) (lf 57729796874309)) (node (lf 974947) (lf 891806191687614506) (lf 974947) (lf 974947))) (node (node (lf 102815008792731) (lf 981870486714236956) (lf 102815008792731) (lf 102815008792731)) (node (lf 9002857885867424759972) (lf 1117024657037197384) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 114912791199888) (lf 1071957875780075532) (lf 114912791199888) (lf 114912791199888)) (node (lf 17249018049) (lf 999903577860980798) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 10000343173) (lf 3342663) (lf 10000343173) (lf 10000343173)) (node (lf 2885984291) (lf 8412580087702768582708) (lf 2885984291) (lf 2885984291)) (node (lf 35738356244535) (lf 1103478676735262756) (lf 35738356244535) (lf 35738356244535)) (node (lf 778319) (lf 7674611231267590848538) (lf 778319) (lf 778319))) (node (node (lf 1433735) (lf 954863182198259723) (lf 1433735) (lf 1433735)) (node (lf 96768164659336) (lf 954863182332723254) (lf 96768164659336) (lf 96768164659336)) (node (lf 46734412161093) (lf 7305604282303086018568) (lf 46734412161093) (lf 46734412161093)) (node (lf 66528037642343) (lf 828759099465662500) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 14295670933) (lf 1035953267681312868) (lf 14295670933) (lf 14295670933)) (node (lf 11215908654132681342992) (lf 9150503900445091135552) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1794243) (lf 7305577262904345001996) (lf 1794243) (lf 1794243)) (node (lf 1728691) (lf 936845486496284720) (lf 1728691) (lf 1728691))) (node (node (lf 18143888236557) (lf 8043591158634331406380) (lf 18143888236557) (lf 18143888236557)) (node (lf 135802505339063) (lf 9150621000632472748108) (lf 135802505339063) (lf 135802505339063)) (node (lf 981901281160872082) (lf 8191327223218675843084) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 3326217) (lf 8191327260602071187536) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1237127) (lf 774704900767711243) (lf 1237127) (lf 1237127)) (node (lf 55528894341157) (lf 8043735278220454035508) (lf 55528894341157) (lf 55528894341157)) (node (lf 105015911309471) (lf 134701986414640) (lf 105015911309471) (lf 105015911309471)) (node (lf 6308888608) (lf 7674737332057157451802) (lf 6308888608) (lf 6308888608))) (node (node (lf 5436219409) (lf 1080966172666970123) (lf 5436219409) (lf 5436219409)) (node (lf 12550791339) (lf 9150611981338590085174) (lf 12550791339) (lf 12550791339)) (node (lf 1026932878448541828) (lf 747672311913824264) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 62129856897071) (lf 882806693175001126) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 10805764245) (lf 8043591149838238384156) (lf 10805764245) (lf 10805764245)) (node (lf 12953460881) (lf 8855464081656258527296) (lf 12953460881) (lf 12953460881)) (node (lf 121510062301325) (lf 8191048000041778364428) (lf 121510062301325) (lf 121510062301325)) (node (lf 7986667575) (lf 1071964475802632260) (lf 7986667575) (lf 7986667575))) (node (node (lf 103914386137229) (lf 7527136367765052981292) (lf 103914386137229) (lf 103914386137229)) (node (lf 12416639157) (lf 9150666041026793046100) (lf 12416639157) (lf 12416639157)) (node (lf 9002984002601856041108) (lf 936849887495585812) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3277077)))) (node (node (node (node (lf 286731) (lf 3162407) (lf 286731) (lf 286731)) (node (lf 10805829783) (lf 954857684774584364) (lf 10805829783) (lf 10805829783)) (node (lf 34088820293674) (lf 1103458883646619656) (lf 34088820293674) (lf 34088820293674)) (node (lf 66526426865737) (lf 936849887629803542) (lf 66526426865737) (lf 66526426865737))) (node (node (lf 95117487743109) (lf 94563771711499) (lf 95117487743109) (lf 95117487743109)) (node (lf 8412526040113556504708) (lf 7527109351664846848054) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 141300197744801) (lf 1103512764549021776) (lf 141300197744801) (lf 141300197744801)) (node (lf 57181383442468) (lf 855785095008075808) (lf 57181383442468) (lf 57181383442468))) (node (node (lf 12013707411) (lf 126452897726536) (lf 12013707411) (lf 12013707411)) (node (lf 846773498580123788) (lf 7822338323837052616762) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 1035941177349128326) (lf 8781505937789120135176) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 62129789796400) (lf 972868785957175334) (lf 62129789796400) (lf 62129789796400))) (node (node (lf 972865490509791368) (lf 918820090991411228) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 6863008549520194945170) (lf 126450683002952) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1712209) (lf 7305676342096147333132) (lf 1712209) (lf 1712209)) (node (lf 2105565) (lf 882809987549134910) (lf 2105565) (lf 2105565)))) (node (node (node (lf 873787397950718084) (lf 3244351) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 4362346513) (lf 6863008549512073887796) (lf 4362346513) (lf 4362346513)) (node (lf 12953559227) (lf 134702523580428) (lf 12953559227) (lf 12953559227)) (node (lf 14832853205) (lf 6272613645666841002010) (lf 14832853205) (lf 14832853205))) (node (node (lf 253963) (lf 1026919677798285323) (lf 253963) (lf 253963)) (node (lf 11879637157) (lf 954863182198407222) (lf 11879637157) (lf 11879637157)) (node (lf 1614019) (lf 7305577260705321746440) (lf 1614019) (lf 1614019)) (node (lf 135805726941351) (lf 891800694129475616) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 10182981059645083369476) (lf 1117009263874179083) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 12819243183) (lf 9150666026733141884986) (lf 12819243183) (lf 12819243183)) (node (lf 57729259970569) (lf 999873891047030792) (lf 57729259970569) (lf 57729259970569)) (node (lf 811059) (lf 936849889374634032) (lf 811059) (lf 811059))) (node (node (lf 120409073885339) (lf 1116978477548617756) (lf 120409073885339) (lf 120409073885339)) (node (lf 9002857885867424645268) (lf 8855392030659290234956) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 131955422757008) (lf 855760901994168332) (lf 131955422757008) (lf 131955422757008)) (node (lf 3187075) (lf 891820485338775620) (lf 3187075) (lf 3187075)))) (node (node (node (lf 11074117765) (lf 3228009) (lf 11074117765) (lf 11074117765)) (node (lf 11476967587) (lf 98961818452020) (lf 11476967587) (lf 11476967587)) (node (lf 4362592311) (lf 134702523793446) (lf 4362592311) (lf 4362592311)) (node (lf 14967062734) (lf 828759098794573850) (lf 14967062734) (lf 14967062734))) (node (node (lf 1695919) (lf 1026920777309929483) (lf 1695919) (lf 1695919)) (node (lf 1400875) (lf 9150539923744552026166) (lf 1400875) (lf 1400875)) (node (lf 97926090784102505085681668) (lf 7231844327605877866504) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 62129454227529) (lf 936849888569327652) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 117110136283269) (lf 1117018059967332363) (lf 117110136283269) (lf 117110136283269)) (node (lf 11879702701) (lf 8855392024062220468288) (lf 11879702701) (lf 11879702701)) (node (lf 5369339972) (lf 666609717644263436) (lf 5369339972) (lf 5369339972)) (node (lf 2007253) (lf 882809992917844030) (lf 2007253) (lf 2007253))) (node (node (lf 17594132414476) (lf 7084369473998944649260) (lf 17594132414476) (lf 17594132414476)) (node (lf 105015642841255) (lf 1035944469373567060) (lf 105015642841255) (lf 105015642841255)) (node (lf 48933972254741) (lf 828747003763834900) (lf 48933972254741) (lf 48933972254741)) (node (lf 3260685) (lf 999917871512141912) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1188959098322862084) (lf 837755296490422283) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 11611185315) (lf 981883680853770292) (lf 11611185315) (lf 11611185315)) (node (lf 864796144299262110) (lf 134703463465030) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 6913040483) (lf 8781587012478017601562) (lf 6913040483) (lf 6913040483))) (node (node (lf 14026940557) (lf 918839882200645643) (lf 14026940557) (lf 14026940557)) (node (lf 26941055131685) (lf 864793387868880954) (lf 26941055131685) (lf 26941055131685)) (node (lf 1630279) (lf 7305703361494888349704) (lf 1630279) (lf 1630279)) (node (lf 7449927727) (lf 999900283486847014) (lf 7449927727) (lf 7449927727))) (node (node (lf 12416458903) (lf 7084369465202851627036) (lf 12416458903) (lf 12416458903)) (node (lf 8855301943827497320592) (lf 9150666030031676768320) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 5436465223) (lf 828750301761896460) (lf 5436465223) (lf 5436465223)) (node (lf 136356019617974) (lf 108864000032838) (lf 136356019617974) (lf 136356019617974))) (node (node (lf 8117414157133615939732) (lf 8486367059599694495788) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 136902151184567) (lf 1117012562409111638) (lf 136902151184567) (lf 136902151184567)) (node (lf 52232775720983) (lf 8191210134026410508308) (lf 52232775720983) (lf 52232775720983)) (lf 3211543)))) (node (node (node (node (lf 548899) (lf 3309863) (lf 548899) (lf 548899)) (node (lf 12819095707) (lf 981879282807259180) (lf 12819095707) (lf 12819095707)) (node (lf 105016045559979) (lf 1103489669972656136) (lf 105016045559979) (lf 105016045559979)) (node (lf 1794139) (lf 7305766419586253045782) (lf 1794139) (lf 1794139))) (node (node (lf 95118293049477) (lf 1116987274648551468) (lf 95118293049477) (lf 95118293049477)) (node (lf 10847144907794593103878) (lf 8412553067204515938358) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 106115288670369) (lf 5682227753418909384712) (lf 106115288670369) (lf 106115288670369)) (node (lf 134155788370084) (lf 972878685319921696) (lf 134155788370084) (lf 134155788370084))) (node (node (lf 14161207443) (lf 112159246434380) (lf 14161207443) (lf 14161207443)) (node (lf 3288719403) (lf 9150503897146556252218) (lf 3288719403) (lf 3288719403)) (node (lf 40136939708425) (lf 8191237149027105013768) (lf 40136939708425) (lf 40136939708425)) (node (lf 141303419363505) (lf 7305703380186586021930) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 972878685320413320) (lf 1035913683047874588) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 3557179412) (lf 1035947767908483144) (lf 3557179412) (lf 3557179412)) (node (lf 62127843418185) (lf 828759097855049740) (lf 62127843418185) (lf 62127843418185)) (node (lf 1810621) (lf 8191246185913173721150) (lf 1810621) (lf 1810621)))) (node (node (node (lf 2483101701) (lf 3195205) (lf 2483101701) (lf 2483101701)) (node (lf 12953329823) (lf 9150404814656219037748) (lf 12953329823) (lf 12953329823)) (node (lf 12953559221) (lf 1103472078591655956) (lf 12953559221) (lf 12953559221)) (node (lf 14832803997) (lf 7305631313796454940698) (lf 14832803997) (lf 14832803997))) (node (node (lf 647199) (lf 1116991672695062580) (lf 647199) (lf 647199)) (node (lf 11879637129) (lf 1035927976699035702) (lf 11879637129) (lf 11879637129)) (node (lf 14161600707) (lf 828744803935240200) (lf 14161600707) (lf 14161600707)) (node (lf 1108016365720846502) (lf 972865487422292000) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 99516339626131) (lf 126450683002891) (lf 99516339626131) (lf 99516339626131)) (node (lf 16040452267) (lf 1026926274868215872) (lf 16040452267) (lf 16040452267)) (node (lf 57730333745161) (lf 5903624713299868942348) (lf 57730333745161) (lf 57730333745161)) (node (lf 2007267) (lf 1071957878195994672) (lf 2007267) (lf 2007267))) (node (node (lf 120409073868947) (lf 9150566931048665137180) (lf 120409073868947) (lf 120409073868947)) (node (lf 531458844581576742) (lf 1035940071327055948) (lf 531458844581576742) (lf 531458844581576742)) (node (lf 5704933443) (lf 8191237151226128269324) (lf 5704933443) (lf 5704933443)) (node (lf 3260675) (lf 972885278631592004) (lf 3260675) (lf 3260675)))) (node (node (node (lf 13221798021) (lf 3285391) (lf 13221798021) (lf 13221798021)) (node (lf 12013854883) (lf 1080962874132201524) (lf 12013854883) (lf 12013854883)) (node (lf 4228341791) (lf 1103478677137915946) (lf 4228341791) (lf 4228341791)) (node (lf 14966964382) (lf 891813891624452122) (lf 14966964382) (lf 14966964382))) (node (node (lf 2214731789) (lf 864793387331960843) (lf 2214731789) (lf 2214731789)) (node (lf 10994520702001000833034) (lf 1080963973643943990) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 125907840311491) (lf 7231862342004387381256) (lf 125907840311491) (lf 125907840311491)) (node (lf 13282196226605860044872) (lf 7231979450987862016036) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 10256777031044682629126) (lf 1117024657037197323) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 16174686383) (lf 1035933474257289280) (lf 16174686383) (lf 16174686383)) (node (lf 43985633050636) (lf 6125012663782550487052) (lf 43985633050636) (lf 43985633050636)) (node (lf 8121147495) (lf 999903583229689918) (lf 8121147495) (lf 8121147495))) (node (node (lf 88521223397517) (lf 8043600165833586163756) (lf 88521223397517) (lf 88521223397517)) (node (lf 135801968320663) (lf 8486484175180238897236) (lf 135801968320663) (lf 135801968320663)) (node (lf 48384216432660) (lf 828750302298767380) (lf 48384216432660) (lf 48384216432660)) (lf 3211535))) (node (node (node (lf 1188989885118226438) (lf 954848888546885643) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 125905692565667) (lf 1116991671688151092) (lf 125905692565667) (lf 125905692565667)) (node (lf 35738356162593) (lf 16443179112) (lf 35738356162593) (lf 35738356162593)) (node (lf 1876195) (lf 7305649331493499338784) (lf 1876195) (lf 1876195))) (node (node (lf 11879587985) (lf 981890277923356683) (lf 11879587985) (lf 11879587985)) (node (lf 26391299309604) (lf 8043645209526441345082) (lf 26391299309604) (lf 26391299309604)) (node (lf 56630687899719) (lf 891813890416492552) (lf 56630687899719) (lf 56630687899719)) (node (lf 16175194287) (lf 7305766428382346068006) (lf 16175194287) (lf 16175194287))) (node (node (lf 14564139159) (lf 8412535038512355262492) (lf 14564139159) (lf 14564139159)) (node (lf 3557187619) (lf 1026932871938015304) (lf 3557187619) (lf 3557187619)) (node (lf 7449731143) (lf 7969714092754625363980) (lf 7449731143) (lf 7449731143)) (node (lf 8121139288) (lf 114361558171728) (lf 8121139288) (lf 8121139288))) (node (node (lf 1302559) (lf 954857684640268332) (lf 1302559) (lf 1302559)) (node (lf 12953526453) (lf 1080990361923141718) (lf 12953526453) (lf 12953526453)) (node (lf 65426780905495) (lf 7969885233938512265236) (lf 65426780905495) (lf 65426780905495)) (lf 3326231)))) (node (node (node (node (lf 1335429) (lf 3244331) (lf 1335429) (lf 1335429)) (node (lf 14966841503) (lf 8412697176895033917484) (lf 14966841503) (lf 14966841503)) (node (lf 105015911276699) (lf 134699302060040) (lf 105015911276699) (lf 105015911276699)) (node (lf 6107578394) (lf 7674737329858134196246) (lf 6107578394) (lf 6107578394))) (node (node (lf 774704907479523460) (lf 837768490630152203) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 11745419427) (lf 7527136373262611120182) (lf 11745419427) (lf 11745419427)) (node (lf 9445602264933595545776) (lf 7305541231908302716936) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 61029942616135) (lf 7231979448788838760480) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 1220629) (lf 1080976068271767563) (lf 1220629) (lf 1220629)) (node (lf 3154468903) (lf 1035930175722405946) (lf 3154468903) (lf 3154468903)) (node (lf 57730333745223) (lf 7969885227341442498568) (lf 57730333745223) (lf 57730333745223)) (node (lf 140753663541424) (lf 999900283755282474) (lf 140753663541424) (lf 140753663541424))) (node (node (lf 85232590831888008332066826) (lf 9150503880653881835548) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 99517816152213) (lf 1080989262411497544) (lf 99517816152213) (lf 99517816152213)) (node (lf 101553901283135817486237712) (lf 891813890684928012) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 7919747134) (lf 8191291221909447508030) (lf 7919747134) (lf 7919747134)))) (node (node (node (lf 4630618117) (lf 3211591) (lf 4630618117) (lf 4630618117)) (node (lf 12953329809) (lf 7527136372163099492404) (lf 12953329809) (lf 12953329809)) (node (lf 12685058205) (lf 1103469879971020826) (lf 12685058205) (lf 12685058205)) (node (lf 6376087639) (lf 828753601236353050) (lf 6376087639) (lf 6376087639))) (node (node (lf 1302673) (lf 100060390408199) (lf 1302673) (lf 1302673)) (node (lf 12416491657) (lf 918834385313693750) (lf 12416491657) (lf 12416491657)) (node (lf 1613893) (lf 7969669054559328321544) (lf 1613893) (lf 1613893)) (node (lf 9076870067985174806694) (lf 7305658340891777351716) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 12147990677) (lf 1026940568519524363) (lf 12147990677) (lf 12147990677)) (node (lf 1450033) (lf 7822338327135587500096) (lf 1450033) (lf 1450033)) (node (lf 1679555) (lf 6493920523659648335884) (lf 1679555) (lf 1679555)) (node (lf 2023635) (lf 7674737344151785357360) (lf 2023635) (lf 2023635))) (node (node (lf 981886983818403986) (lf 8855473069064303984668) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 101717107957927) (lf 8486529206778466173004) (lf 101717107957927) (lf 101717107957927)) (node (lf 14295916739) (lf 8781541968785162420236) (lf 14295916739) (lf 14295916739)) (node (lf 3211529) (lf 972886378143219782) (lf 3211529) (lf 3211529)))) (node (node (node (lf 188423) (lf 3187075) (lf 188423) (lf 188423)) (node (lf 8338730055520019054755) (lf 8412634130898297126964) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 106115691405471) (lf 134702523875376) (lf 106115691405471) (lf 106115691405471)) (node (lf 6376005665) (lf 7231979445490303877146) (lf 6376005665) (lf 6376005665))) (node (node (lf 3288473609) (lf 102260353220619) (lf 3288473609) (lf 3288473609)) (node (lf 102815948431523) (lf 8855419040162426601526) (lf 102815948431523) (lf 102815948431523)) (node (lf 125907840311429) (lf 7231871349203642138632) (lf 125907840311429) (lf 125907840311429)) (node (lf 1859755) (lf 999889284209819684) (lf 1859755) (lf 1859755))) (node (node (lf 12282159251) (lf 8043555121041219354652) (lf 12282159251) (lf 12282159251)) (node (lf 16174686381) (lf 8486484164185122619456) (lf 16174686381) (lf 16174686381)) (node (lf 14832738501) (lf 7010456379322219577356) (lf 14832738501) (lf 14832738501)) (node (lf 974935) (lf 936856486981271620) (lf 974935) (lf 974935))) (node (node (lf 103914386186381) (lf 8043618180232095678508) (lf 103914386186381) (lf 103914386186381)) (node (lf 9076626847213796245654) (lf 8855464092651374805076) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 119311307415701) (lf 828753600833699860) (lf 119311307415701) (lf 119311307415701)) (lf 3326223))) (node (node (node (lf 106507) (lf 1035913683047514123) (lf 106507) (lf 106507)) (node (lf 15369347237) (lf 9150566944242804670516) (lf 15369347237) (lf 15369347237)) (node (lf 4362469408) (lf 1103496271069052996) (lf 4362469408) (lf 4362469408)) (node (lf 15504007363) (lf 747685506053357600) (lf 15504007363) (lf 15504007363))) (node (node (lf 1204243) (lf 1116998268757737483) (lf 1204243) (lf 1204243)) (node (lf 97318390292645) (lf 918836583665827898) (lf 97318390292645) (lf 97318390292645)) (node (lf 98531217785703672605851654) (lf 101164197412872) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16040911023) (lf 882796793409601574) (lf 16040911023) (lf 16040911023))) (node (node (lf 12416360585) (lf 837755297430192156) (lf 12416360585) (lf 12416360585)) (node (lf 12550840499) (lf 116554004594760) (lf 12550840499) (lf 12550840499)) (node (lf 14966989007) (lf 7969732107153134878732) (lf 14966989007) (lf 14966989007)) (node (lf 136905775325369) (lf 1071975470918910040) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 6375612447) (lf 1035922479140896812) (lf 6375612447) (lf 6375612447)) (node (lf 16711622837) (lf 8855464095949909688410) (lf 16711622837) (lf 16711622837)) (node (lf 5973401685) (lf 828747003898052630) (lf 5973401685) (lf 5973401685)) (lf 3277083))))) (node (node (node (node (node (lf 548869) (lf 3195173) (lf 548869) (lf 548869)) (node (lf 6375596055) (lf 8486421102795223040044) (lf 6375596055) (lf 6375596055)) (node (lf 2039993) (lf 9150621013826612281444) (lf 2039993) (lf 2039993)) (node (lf 66526426882121) (lf 828753600967917590) (lf 66526426882121) (lf 66526426882121))) (node (node (lf 80999653353768227677749252) (lf 864785690750451723) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 125906229502117) (lf 9150620987438333214772) (lf 125906229502117) (lf 125906229502117)) (node (lf 141300197744825) (lf 134703462809670) (lf 141300197744825) (lf 141300197744825)) (node (lf 57731139264549) (lf 7674638256163890004000) (lf 57731139264549) (lf 57731139264549))) (node (node (lf 3422740499) (lf 119855827861576) (lf 3422740499) (lf 3422740499)) (node (lf 97318390243469) (lf 1035930175722291258) (lf 97318390243469) (lf 97318390243469)) (node (lf 1035941177349128326) (lf 7969849198544423469064) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 62129856716849) (lf 8191291208715307974694) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 14564139169) (lf 864776896133988380) (lf 14564139169) (lf 14564139169)) (node (lf 12282388627) (lf 1117009263874179144) (lf 12282388627) (lf 12282388627)) (node (lf 14966972615) (lf 747674510937079820) (lf 14966972615) (lf 14966972615)) (node (lf 1121531563521802424) (lf 7674728344649111994430) (lf 1121531563521802424) (lf 1121531563521802424)))) (node (node (node (lf 1335443) (lf 3244337) (lf 1335443) (lf 1335443)) (node (lf 35736342732817) (lf 9150611975841031946284) (lf 35736342732817) (lf 35736342732817)) (node (lf 855787295844155546) (lf 1103472078054785036) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 14967070875) (lf 936831192845123606) (lf 14967070875) (lf 14967070875))) (node (node (lf 253969) (lf 918833285130780683) (lf 253969) (lf 253969)) (node (lf 15503646887) (lf 8486367065097252634678) (lf 15503646887) (lf 15503646887)) (node (lf 1597507) (lf 5903624711100845686792) (lf 1597507) (lf 1597507)) (node (lf 4353927054535982596134) (lf 882793494874718240) (lf 4353927054535982596134) (lf 4353927054535982596134))) (node (node (lf 46732801122309) (lf 1026937269984591883) (lf 46732801122309) (lf 46732801122309)) (node (lf 7449600047) (lf 9150566947541339553850) (lf 7449600047) (lf 7449600047)) (node (lf 44535120437257) (lf 936823496263729160) (lf 44535120437257) (lf 44535120437257)) (node (lf 974931) (lf 7969930282029413957674) (lf 974931) (lf 974931))) (node (node (lf 120407194837147) (lf 1026906483659030556) (lf 120407194837147) (lf 120407194837147)) (node (lf 9002857885867424759956) (lf 954875276960628812) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1080978823360118928) (lf 7231979437793722482700) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 17248952513) (lf 1071961172301643838) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 11074084997) (lf 3178833) (lf 11074084997) (lf 11074084997)) (node (lf 2886000675) (lf 9150449850652492824628) (lf 2886000675) (lf 2886000675)) (node (lf 35738356244527) (lf 1103496268921569316) (lf 35738356244527) (lf 35738356244527)) (node (lf 778271) (lf 7969759136447480545306) (lf 778271) (lf 778271))) (node (node (lf 1695879) (lf 100064618528822) (lf 1695879) (lf 1695879)) (node (lf 101166211170440) (lf 8043735279319965663286) (lf 101166211170440) (lf 101166211170440)) (node (lf 55530505183301) (lf 7674539163777948139528) (lf 55530505183301) (lf 55530505183301)) (node (lf 62129454243913) (lf 7969786163542802956324) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 99516339626117) (lf 1035953265466703883) (lf 99516339626117) (lf 99516339626117)) (node (lf 11216124826914795126800) (lf 954868679890862144) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 119860593524930) (lf 7674512144379207122956) (lf 119860593524930) (lf 119860593524930)) (node (lf 1108019663920054450) (lf 8191327243009885143088) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 15944730714125) (lf 8855247897879028072492) (lf 15944730714125) (lf 15944730714125)) (node (lf 101717107859607) (lf 9150666036628746534988) (lf 101717107859607) (lf 101717107859607)) (node (lf 1744981) (lf 999876090070286348) (lf 1744981) (lf 1744981)) (node (lf 3178765) (lf 972891875701358672) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1368199) (lf 810733698323546123) (lf 1368199) (lf 1368199)) (node (lf 55528894275589) (lf 8412670159695316156468) (lf 55528894275589) (lf 55528894275589)) (node (lf 7084410014100092207262) (lf 1103512762401538096) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 51682952740896) (lf 891797395594592282) (lf 51682952740896) (lf 51682952740896))) (node (node (lf 9731940489) (lf 1116994971229945914) (lf 9731940489) (lf 9731940489)) (node (lf 12550758563) (lf 8855473083357955145782) (lf 12550758563) (lf 12550758563)) (node (lf 1026937276495052932) (lf 7305676339897124077576) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7584211023) (lf 891813892429758502) (lf 7584211023) (lf 7584211023))) (node (node (lf 10134659209) (lf 8412526031313100505116) (lf 10134659209) (lf 10134659209)) (node (lf 16174817457) (lf 9150611986836148224064) (lf 16174817457) (lf 16174817457)) (node (lf 121509793800333) (lf 693631315408535564) (lf 121509793800333) (lf 121509793800333)) (node (lf 16712130791) (lf 936857586492899398) (lf 16712130791) (lf 16712130791))) (node (node (lf 121506572181645) (lf 7822284272944942678060) (lf 121506572181645) (lf 121506572181645)) (node (lf 12416639157) (lf 1026940568519524438) (lf 12416639157) (lf 12416639157)) (node (lf 9003002017000365523092) (lf 999900282278887444) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3293461)))) (node (node (node (node (lf 548875) (lf 3211559) (lf 548875) (lf 548875)) (node (lf 12819112095) (lf 8043735273822407524396) (lf 12819112095) (lf 12819112095)) (node (lf 34088820293658) (lf 1103472077786349576) (lf 34088820293658) (lf 34088820293658)) (node (lf 8120901705) (lf 972878684648833046) (lf 8120901705) (lf 8120901705))) (node (node (lf 95118293082253) (lf 981879282806915083) (lf 95118293082253) (lf 95118293082253)) (node (lf 1368103) (lf 7822257256844736544822) (lf 1368103) (lf 1368103)) (node (lf 106115557171377) (lf 134704670769240) (lf 106115557171377) (lf 106115557171377)) (node (lf 55531914428452) (lf 882806692772347936) (lf 55531914428452) (lf 55531914428452))) (node (node (lf 14161191059) (lf 126450682888203) (lf 14161191059) (lf 14161191059)) (node (lf 846771849111306380) (lf 918836584336949306) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 44535120453701) (lf 7305793433487435923464) (lf 44535120453701) (lf 44535120453701)) (node (lf 62129789599792) (lf 999890383721447462) (lf 62129789599792) (lf 62129789599792))) (node (node (lf 972878685320429716) (lf 954848888547246108) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 1482805) (lf 131948912230472) (lf 1482805) (lf 1482805)) (node (lf 5436465229) (lf 7969759128750899150860) (lf 5436465229) (lf 5436465229)) (node (lf 2105533) (lf 8781532989073698357310) (lf 2105533) (lf 2105533)))) (node (node (node (lf 1089541) (lf 3309887) (lf 1089541) (lf 1089541)) (node (lf 10625612834976808796176) (lf 819754093060210740) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 12685107381) (lf 1103490769752735756) (lf 12685107381) (lf 12685107381)) (node (lf 14832853197) (lf 828750302701420570) (lf 14832853197) (lf 14832853197))) (node (node (lf 385035) (lf 1035926877187244043) (lf 385035) (lf 385035)) (node (lf 12416508069) (lf 100061330079798) (lf 12416508069) (lf 12416508069)) (node (lf 14161584323) (lf 7674512142180183867400) (lf 14161584323) (lf 14161584323)) (node (lf 131407143297191) (lf 936836690403262496) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 10537312403) (lf 119852807929867) (lf 10537312403) (lf 10537312403)) (node (lf 16040468655) (lf 918839882200711232) (lf 16040468655) (lf 16040468655)) (node (lf 57730333810761) (lf 1071931485487693832) (lf 57730333810761) (lf 57730333810761)) (node (lf 679987) (lf 972878686393663536) (lf 679987) (lf 679987))) (node (node (lf 102815008776339) (lf 8412697168098940895260) (lf 102815008776339) (lf 102815008776339)) (node (lf 1499191) (lf 9150539935839179931724) (lf 1499191) (lf 1499191)) (node (lf 1728595) (lf 7305793435686459179020) (lf 1728595) (lf 1728595)) (node (lf 3195139) (lf 7969930296323065118788) (lf 3195139) (lf 3195139)))) (node (node (node (lf 13221601413) (lf 3309929) (lf 13221601413) (lf 13221601413)) (node (lf 12013838499) (lf 981883680853655604) (lf 12013838499) (lf 12013838499)) (node (lf 4362592303) (lf 1103490771497566246) (lf 4362592303) (lf 4362592303)) (node (lf 122610177917086) (lf 7674638252865355120666) (lf 122610177917086) (lf 122610177917086))) (node (node (lf 927837191354318982) (lf 1035927978913873974) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 32438613270563) (lf 981884780365398070) (lf 32438613270563) (lf 32438613270563)) (node (lf 97926681079912863791333380) (lf 7305631303900850290696) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 66527500738633) (lf 972878685588357156) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 7822230220957683957892) (lf 1080990361923141643) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 106114751783085) (lf 9150539929242110165056) (lf 106114751783085) (lf 106114751783085)) (node (lf 43985633050636) (lf 8781316788803793485836) (lf 43985633050636) (lf 43985633050636)) (node (lf 2007221) (lf 891817192172601406) (lf 2007221) (lf 2007221))) (node (node (lf 15944663597068) (lf 819749695013699628) (lf 15944663597068) (lf 15944663597068)) (node (lf 105015642742935) (lf 1080980466318360660) (lf 105015642742935) (lf 105015642742935)) (node (lf 48384216547396) (lf 7010456383720266088468) (lf 48384216547396) (lf 48384216547396)) (node (lf 3293453) (lf 1071975465952804952) (lf 3293453) (lf 3293453)))) (node (node (node (lf 9740205138888510980100) (lf 864776894657298443) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 12148056227) (lf 1026919677798563892) (lf 12148056227) (lf 12148056227)) (node (lf 864796144030826654) (lf 134704134553680) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 6778806339) (lf 8191327230915257237530) (lf 6778806339) (lf 6778806339))) (node (node (lf 10805715081) (lf 954868679756480523) (lf 10805715081) (lf 10805715081)) (node (lf 26941055131661) (lf 7527136375461634375738) (lf 26941055131661) (lf 26941055131661)) (node (lf 47833655337027) (lf 7674638242969750470664) (lf 47833655337027) (lf 47833655337027)) (node (lf 13503521126143398363182) (lf 101166210678822) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 14563942551) (lf 819740898920677404) (lf 14563942551) (lf 14563942551)) (node (lf 1466419) (lf 954875276826345544) (lf 1466419) (lf 1466419)) (node (lf 6376005711) (lf 7010483400919983849484) (lf 6376005711) (lf 6376005711)) (node (lf 2039929) (lf 1071965575314260038) (lf 2039929) (lf 2039929))) (node (node (lf 8117414157133615939724) (lf 8855301941074556616748) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1515703) (lf 1035953265466703958) (lf 1515703) (lf 1515703)) (node (lf 48934106488855) (lf 7305793440084505690132) (lf 48934106488855) (lf 48934106488855)) (lf 3227927)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3326247) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 14966579355) (lf 1035922479141011500) (lf 14966579355) (lf 14966579355)) (node (lf 105016045559963) (lf 1103490769484300296) (lf 105016045559963) (lf 105016045559963)) (node (lf 6308978770) (lf 7969849206241004863510) (lf 6308978770) (lf 6308978770))) (node (node (lf 112710479093893) (lf 1116987273641295883) (lf 112710479093893) (lf 112710479093893)) (node (lf 10847144912192639614982) (lf 8486340043499488362550) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 141300197695665) (lf 5903588682303826657288) (lf 141300197695665) (lf 141300197695665)) (node (lf 1099004218327990436) (lf 999900283084193824) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 12013756563) (lf 112155958018059) (lf 12013756563) (lf 12013756563)) (node (lf 3288719399) (lf 8412670162993851039802) (lf 3288719399) (lf 3288719399)) (node (lf 48933703852103) (lf 882780300735184904) (lf 48933703852103) (lf 48933703852103)) (node (lf 132507191877809) (lf 7969786166841337839658) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1269787) (lf 1080949679992668188) (lf 1269787) (lf 1269787)) (node (lf 29140413874196) (lf 1080983764853276744) (lf 29140413874196) (lf 29140413874196)) (node (lf 7583965261) (lf 7969786150348663422988) (lf 7583965261) (lf 7583965261)) (node (lf 140753864720572) (lf 891817186803892286) (lf 140753864720572) (lf 140753864720572)))) (node (node (node (lf 4630585349) (lf 3227973) (lf 4630585349) (lf 4630585349)) (node (lf 10805813393) (lf 837768491569725492) (lf 10805813393) (lf 10805813393)) (node (lf 12953559213) (lf 1103478675661520916) (lf 12953559213) (lf 12953559213)) (node (lf 14832738461) (lf 720660609754202138) (lf 14832738461) (lf 14832738461))) (node (node (lf 647215) (lf 1116991671687872523) (lf 647215) (lf 647215)) (node (lf 12416508041) (lf 1080963973643829302) (lf 12416508041) (lf 12416508041)) (node (lf 15235342531) (lf 7231799291609604079624) (lf 15235342531) (lf 15235342531)) (node (lf 1071983720075411622) (lf 999887085186564128) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 117108525670547) (lf 131948912230411) (lf 117108525670547) (lf 117108525670547)) (node (lf 12819226791) (lf 1035933474257174592) (lf 12819226791) (lf 12819226791)) (node (lf 14698537165) (lf 6051198665889813790732) (lf 14698537165) (lf 14698537165)) (node (lf 2007251) (lf 7305766433879904206896) (lf 2007251) (lf 2007251))) (node (node (lf 837756402579759250) (lf 8486529180390187106332) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 531458844581576726) (lf 1080976068271849548) (lf 531458844581576726) (lf 531458844581576726)) (node (lf 5704933395) (lf 7674737324360576057356) (lf 5704933395) (lf 5704933395)) (node (lf 3293443) (lf 7969930297422576746566) (lf 3293443) (lf 3293443)))) (node (node (node (lf 7231862348606289805445) (lf 3309935) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 15235080355) (lf 1116991671688036404) (lf 15235080355) (lf 15235080355)) (node (lf 96111964126363120197550110) (lf 1103496269324222506) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 122610177917086) (lf 936849887898239002) (lf 122610177917086) (lf 122610177917086))) (node (node (lf 3288473613) (lf 102263641669690) (lf 3288473613) (lf 3288473613)) (node (lf 10994520702000933650442) (lf 1116992771199778870) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 125908377182403) (lf 7305649318299359805448) (lf 125908377182403) (lf 125908377182403)) (node (lf 13282196226605860028488) (lf 8191210142822503530532) (lf 13282196226605860028488) (lf 13282196226605860028488))) (node (node (lf 10256777044239291965446) (lf 6641602571436743295004) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 132504104607919) (lf 1080969471202082880) (lf 132504104607919) (lf 132504104607919)) (node (lf 14027432133) (lf 6272586616372495335436) (lf 14027432133) (lf 14027432133)) (node (lf 8121147479) (lf 104465953521726) (lf 8121147479) (lf 8121147479))) (node (node (lf 103914654638235) (lf 9150404810258172526636) (lf 103914654638235) (lf 103914654638235)) (node (lf 7010591510958326464662) (lf 8855419056655101018196) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 119311307530437) (lf 7010483405318030360596) (lf 119311307530437) (lf 119311307530437)) (lf 3244303))) (node (node (node (lf 9731907717) (lf 85767678558219) (lf 9731907717) (lf 9731907717)) (node (lf 125906229436579) (lf 8412697181293080428596) (lf 125906229436579) (lf 125906229436579)) (node (lf 4362584112) (lf 134706147819630) (lf 4362584112) (lf 4362584112)) (node (lf 15369789635) (lf 738678306798600224) (lf 15369789635) (lf 15369789635))) (node (node (lf 14027071633) (lf 1026926274868150283) (lf 14027071633) (lf 14027071633)) (node (lf 26391299309580) (lf 8412580091001303466042) (lf 26391299309580) (lf 26391299309580)) (node (lf 56630687883331) (lf 936849886690279432) (lf 56630687883331) (lf 56630687883331)) (node (lf 132507192058063) (lf 855775195645329446) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 10805747849) (lf 8855256896282189807644) (lf 10805747849) (lf 10805747849)) (node (lf 3557187603) (lf 1035940071326974024) (lf 3557187603) (lf 3557187603)) (node (lf 7449862223) (lf 720652913172807692) (lf 7449862223) (lf 7449862223)) (node (lf 8121024600) (lf 1071971072872398928) (lf 8121024600) (lf 8121024600))) (node (node (lf 2214846491) (lf 94563771940908) (lf 2214846491) (lf 2214846491)) (node (lf 12953526453) (lf 1117019159478976598) (lf 12953526453) (lf 12953526453)) (node (lf 4353854988144777773126) (lf 891794097059708948) (lf 4353854988144777773126) (lf 4353854988144777773126)) (lf 3162395)))) (node (node (node (node (lf 1597573) (lf 3260715) (lf 1597573) (lf 1597573)) (node (lf 8191210140627843104918) (lf 8486484153190006341676) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 105015911211163) (lf 1103512759717183496) (lf 105015911211163) (lf 105015911211163)) (node (lf 14967087323) (lf 7969885235038023893014) (lf 14967087323) (lf 14967087323))) (node (node (lf 918820095555379332) (lf 864790088797028363) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 12282290339) (lf 7822284278442500816950) (lf 12282290339) (lf 12282290339)) (node (lf 9445602264933595545760) (lf 7674476113383164837896) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 61029942616103) (lf 7305766425083811184672) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 29139004465171) (lf 1117004865827602443) (lf 29139004465171) (lf 29139004465171)) (node (lf 4228243499) (lf 1116994970223034426) (lf 4228243499) (lf 4228243499)) (node (lf 48933166964745) (lf 8191246156226359771144) (lf 48933166964745) (lf 48933166964745)) (node (lf 132507124760752) (lf 8191210146121038413866) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 85232590957988797898440714) (lf 954848888681562140) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 103916265447589) (lf 1117018059967332424) (lf 103916265447589) (lf 103916265447589)) (node (lf 132505178595533) (lf 936849886958714892) (lf 132505178595533) (lf 132505178595533)) (node (lf 7919616062) (lf 936853183077679166) (lf 7919616062) (lf 7919616062)))) (node (node (node (lf 2483200005) (lf 3227975) (lf 2483200005) (lf 2483200005)) (node (lf 864779649745649808) (lf 7822284277342989189172) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 12684992669) (lf 1103475377529241626) (lf 12684992669) (lf 12684992669)) (node (lf 778331) (lf 6494019610548032061466) (lf 778331) (lf 778331))) (node (node (lf 1433745) (lf 100064618414134) (lf 1433745) (lf 1433745)) (node (lf 12416589961) (lf 8043699250522946633782) (lf 12416589961) (lf 12416589961)) (node (lf 42336097181763) (lf 675614717875765256) (lf 42336097181763) (lf 42336097181763)) (node (lf 62129454243941) (lf 828755800930730020) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 14295474325) (lf 1035947767908483083) (lf 14295474325) (lf 14295474325)) (node (lf 62126769446959) (lf 918839882871832640) (lf 62126769446959) (lf 62126769446959)) (node (lf 1794253) (lf 828743704692031500) (lf 1794253) (lf 1794253)) (node (lf 2023603) (lf 7969885249331675054128) (lf 2023603) (lf 2023603))) (node (node (lf 981886983952621714) (lf 9150620974244193681436) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 101717107957911) (lf 8855464088253328293964) (lf 101717107957911) (lf 101717107957911)) (node (lf 14295916691) (lf 7969930265536739541004) (lf 14295916691) (lf 14295916691)) (node (lf 3227913) (lf 8781623065464292442182) (lf 3227913) (lf 3227913)))) (node (node (node (lf 319495) (lf 3219847) (lf 319495) (lf 319495)) (node (lf 1351717) (lf 8855355988668131672116) (lf 1351717) (lf 1351717)) (node (lf 106115691372719) (lf 1103490772168654896) (lf 106115691372719) (lf 106115691372719)) (node (lf 5973352481) (lf 7674701303260138422298) (lf 5973352481) (lf 5973352481))) (node (node (lf 5435957257) (lf 981886979388424203) (lf 5435957257) (lf 5435957257)) (node (lf 11611234467) (lf 9150566945342316298294) (lf 11611234467) (lf 11611234467)) (node (lf 125908377182341) (lf 7305658325498614562824) (lf 125908377182341) (lf 125908377182341)) (node (lf 15973761194) (lf 828755801064947750) (lf 15973761194) (lf 15973761194))) (node (node (lf 12282224791) (lf 8855211860285916020764) (lf 12282224791) (lf 12282224791)) (node (lf 106114751766673) (lf 8855419045659984740416) (lf 106114751766673) (lf 106114751766673)) (node (lf 13758931085) (lf 7231817308207136849932) (lf 13758931085) (lf 13758931085)) (node (lf 974903) (lf 972885284000301124) (lf 974903) (lf 974903))) (node (node (lf 121506572230797) (lf 8412553061706957799468) (lf 121506572230797) (lf 121506572230797)) (node (lf 9076653869361651826838) (lf 9150611997831264501844) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 121510330671253) (lf 855785094202769428) (lf 121510330671253) (lf 121510330671253)) (lf 3178773))) (node (node (node (lf 221195) (lf 1080949679992307723) (lf 221195) (lf 221195)) (node (lf 12148056197) (lf 8486529193584326639668) (lf 12148056197) (lf 12148056197)) (node (lf 106115691421881) (lf 1103500669115629636) (lf 106115691421881) (lf 106115691421881)) (node (lf 15504007331) (lf 828755800662294560) (lf 15504007331) (lf 15504007331))) (node (node (lf 1543675923) (lf 112155286896651) (lf 1543675923) (lf 1543675923)) (node (lf 97318390292621) (lf 954865381221662778) (lf 97318390292621) (lf 97318390292621)) (node (lf 98531217821735768226848774) (lf 1071957875511640072) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1080995317645164718) (lf 7674737338654227218470) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 14563844233) (lf 8043618171436002656284) (lf 14563844233) (lf 14563844233)) (node (lf 12148170915) (lf 981901273039798344) (lf 12148170915) (lf 12148170915)) (node (lf 16040730831) (lf 738667311682322444) (lf 16040730831) (lf 16040730831)) (node (lf 141303956054201) (lf 122058139566174) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 2080595991) (lf 1116987273641525292) (lf 2080595991) (lf 2080595991)) (node (lf 16711622837) (lf 9150612001129799385178) (lf 16711622837) (lf 16711622837)) (node (lf 48934106603593) (lf 7674539171474529533974) (lf 48934106603593) (lf 48934106603593)) (lf 3178785))))))
set_option maxRecDepth 524288 in
private def p36947 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xd123fec0810402102c3fe819a9037209440d50f18402017c1d990f08a1b01a428647fd8ffa0b5a40fc2110ca91ff640f87fc905f212c41744a38f1a1e5424e449b89461e3c24d47f790ba1fda40ac07d01ae0bcc01d80868f6f005c3db8814a29303fc0a95147805213a28a2c0290036139a8a1c10b0059450610680cea27f057408d50c5a18a0b5a83bc75f0e6102e605c870720ed0a5602f82948fb31f6405c510180be440289ec0f90af6033a89dc0f9227315f4067497b92d611344bd513786a6033a89ac355019d1f9642a87e4a26711d4117513190761eea897c003225b016c036512b8f7601d2851d0a3017141fe18e907ea25303e4893c329019d44961b180cea22b016c88a50a5817242940aa5115a22a13ea891c0670656033a88fc20100fe447a890c3b32115447e08283b321794476018808aa2371efc40e5119879e0b2288bc05b0a3613f2423c8470b394456003806e8fbb1f7405c511380b60552888c445045d443e29087b380b61eca3e9c7d3017141de83b834aa103420414a50ad876642b2886c44d1521442602d9108a2171efc413407580b601d2884c03500d9441e06d83172115441602d909a80e3016c038510388ea0d2a856c3232117016c856884b102a0a4c0088005211542b602d87c30fe642b2851d0a30531440608281ff0102102c1d9819b21e21fbc3fd508f802e02e484787ae9043212c41050ff84320f6287ec0cd0b5520de42d8836a1f709341864845906221123eac7d50171424620580b92122066a87cc32f0e3543de85f822ea1eb016c069808700de43ce3df87caa1e304140a942d188160b42877c5b90c7a1862876c21521d70cb423650e981020b42873c44908ed439602d80db03f208bc0a987ef1005207e42a881ea1c7212441887d08f9f208442587ce84af1d4c12b50b581d60c1c85a50e1847207b23dbc84b0f6d41d605c907500dd1f6e3ed80b8a05b0dcc1ca4819903240b41a250df87de0f6286ec44d08ed436e3ae90d98c821e7a86bc21508e14356200849c80e314b401b8070a1a71b043b950d186f2114c20747e18fc2217c3de50cf86e6103a866c57f019d432e2c586528f73039c3dc50c986e60e4a863c2d3218b02e4847881aa187217440c50c1848e1a8c14d481190b6204285fc8030f7f216c3df50b780be42da85ec05d017242940ac50bb819611c285cc81b104a0d1a85bc03300d91f2642f87c8a0f341e41a350b5809a0272858c85f1035428e8518810a13f017c858483f83ee071405c80890fa621743e3480d81ae0bcc1a347b9808602723d6c80d102a1eb43dc87bb1086427a3ebc7d701711ece05c87d30fae1eb43d987bb107e427e84f8070a167216c41f50b1848e0a52857c105214142b6036800302a50d261a480b8a157021c1a290a98f92209642f8824a14f15e406750a1a14202e23f7c85b0fdd42963f790a390b61f5a850c7d92046054a1a4c7db069220a63dc8828a13f001c27e47eb90ba1faa84ec05d006a036c84dc06d213302e483ad0750f75425e42a87fca10f421c406509583fe054a849c85d10191fe642f87f89077217441d50918ff2423e42f87d4a11b11c419684a48fe31fc442a8812a117054c03690898fd6421e42e87baa10b217c3f050838f722052840c81501721ee43ed507f848e0a4a83ec111037d41ee1a29079817241de411907590ba1f4a839c0bd017e11c2838c75b0f3941be3a9877288d71d4c3ce446988d60324234506d819611b212bc60f0da21dc212ac25504ae1d1a81fc4390c6e40fa711ce231c121a7c7104391823a097c1c8506b80f6064a834c0910ad1419e3a9879ea0b71d3c82d5065867a11da831c6050ee9418607b823ea0bf16c42e8505d8ec213d42fb505b86f60e9a82cc21d209e11b282bc7690e921e941f68784a0ab1d243d187828f031d243d18780a0a71d241f98786a0a3093c016504f819a1952826c5b90c31412e1158478a093163438d50478ebe1e7a822c74d06fa05141d350438c5e1e5a820c74908061e121b5c7490f010d5e1b58357019d40fe11d809103dd16b619982e88b47168c06085aca07b1d7c22683b4a07717fc81cc5b10b9d40de00d802909c50c06126830105d140162599004a06b1d3c1fa8435074940ce81990350d7e1b2c5e25035978e1b045e1503397822efc3628bbca06340c469185191a3940c68138d270a3a346a817c347101a40b642e8822a05710c42145029817a030432750278a5e145c690450580d21412812c841204721543f85021885e0df41d24251818e00b2127c24f04a21d1a80fc0690b02141280ec71b0e460cbc80dc58b019d406608785c4a02f084432747898f4a1e2280ac7670f0d404e05d80c3047d40463a48788a01f15f42d5500d819208fa805c493201303d41b65007865e1bfa802c5810a8d400e3a782810d313ff62568ffc8ca315ec283c0690956141a326c65101961932800c2111fff15f43294ffd8aae3fee2bc8546851715ec2824277851609dc0164ff9887e1e5a7fbc6370f2d3fd612982e89fe71abc7ef4ff1821e04640f64fef823206e27f6c6050c162f3a7f5c7590ee93fa62de85bf00593f9e3ba8fe58e520e4a7f1c3410e213f861bc844508193f7e129833105553f7631e8fdb8b72185a7ecc6050c1e2cca7ebc6050c1e2aba7eacb590c062cea7e9c34105e9) (ReplayFast.packedGroup 6 0xbe412f88e3128e24fe1b5873b0d29238e040807d05f2182426482650b9e22bc471843d10f9153e03f807d23ea24fc317891b0b26153a931c07f24ba498630d893ea4bf18fc331525d8c5a16ec2f1525b8e5a1a2a92cc5bb0bcd495e2248410a4ab01f404082f6a4a706b40f852518dc21e6a927c281075149363d383670e39492e3058774a4371d4c90d52498c761e6a923c371089a0eda922c7410d2a1a4c02a84af09c5490e1bd83a8a483136434b523f85c240aa91ec443084948ee31881ad0c55488e9119230a4730dbc1ca52378cf200b291ac78f0e35186e31f861a8c3b01fc2d785bb0c3948ce3208934a4631d4c3ba522f8f4e0d9c252522d866611b2915c7a70f2d48a62e887270ee9489e0a485e6a44b19e433b802ca447181449a520580fe0204218843b24094496200849a86a30d44892522188621e5a30ec61d127d153e262854ea43f40ec49a521d8eae1dd290dc5fb0ee948660a583aaa42f04fc2f142f786820bda90ac125039d484e3008774a423110c23c520f85c21b7a906c18103d9482e33a869491c701fc040872f082647e4471842d11f148261708422a40f47e447c520591c622bc901c3730825480603e91faa3ff0fd41d651fd86b212728fdc5970aa147e603f807d039b08ac0e651f78442127a8fac5b30c3947ce199841f21ad47c602f88432166420c8f7c7d7001a0a528f6c0e9019d47ae027809e8c4b161c10586250c9d47a601c805d01aa47a481387eb0f8d47a60e48086a3cf0c6423a8456a3cb00dc06e852d00dd478e18c84750fb620bc22b51e189fa44c6898806ea3bf010c04f51dd842604440db51db8e061a7437751d9822e0df40db51d78f1208fa036c47503f601b28eac3ef02c5474e10283b302a542e61768245217147468c786fea2971a0c8a551cf8c2a193a8e6c6350f2d1f3e0e287ce896f12dc25a8746a123020418f9090a39710f41d250c581020c7c20590c4a393421c14a50f1876643c43f88292a38f12c427144938932124c3cb51c58b66185a8e1c2432212421c14951c18e761e0a8dfc37b0749123e2478796a37b00c4293854b00de46ee8798088a37319d434951a588da11bc21991a4a28301948a051b78a92022238cc7190f2d46d6336868ea303034c8c051b386421f5a8d8c0cd0b4946be07a85a4a35b18cc3cb51ab88160c7c3fb90c32352004416b51a9881608040cd51a788de46961c18428a3471174067501b843a406a404c24505a6202413551a1895213ea8cfc6f3019d46764188816a33704240b1519980aa138a8cbc0290a09465625884e6a3270c5c34f87050ddd406e19d901aa323161c285518f8cf61ae28c6c4ab0b0e14128c5c7f703391f3e17887cea31315ec8bd51878a9602228c2c3af08cd460e31985e2a30300c4896517f86e610328bec0bf017a11b2243c4870f2d45ee2558504a2f312ac2715177805613928bac379081d40be18b869f0e0a40bc14a517382aa1fac3ef51718be60562423c7d3108d45be2e6812aa2db15f432a516b86761bfa1efc2eb07bd141e2c48506a2d312a427e51678af614328b2c33b22c7162406750b9862a42e416951618fd642528afc40908e6119a8aec08722b71f2c8acc7bf2259455e07685630141455625584e6a2a7446c89647cf8076091404387cf05a5206604082ed048a20628a8d089225912c625884af0e8d453e10187d2a29b03740199149a25a422484a513d867611ba88fc371072544763d190109013202440e50ab81ae00ec17990aaa22f03dc2d251138b2a15321efc1c101390f5e1eb873f07bd206618a8818a15701f4855508180be4202851c05f214520fe06a883e8f5b01843d6509d83f242723fec31f0ff90b4604082d0a2070c6488151078646447a860c061218143d603e90f49fab3f647ea502783f2452242fc069227921760fc911290b707e488348598ada445a42bc07d22392156298902680e7016c039406f80b601ba0cdc07f03350a4e02f8292811701f404542d381020b4a0cec07f0339068603f81a089fb018427e408780fa021a27dc06109f51406030850089ff018427f429780be0a5a14dc05f05350a6602f829882b301740ac415580ba05520abc05d02ad054e02e8152811301f404448538b2e153216bc08105ad0b5604082d4833f01fc0cf47b190b61ec2426c85b1099202642d88088fc7216c3f147d390ba1f4a3d5c85d0f55214642e8852906320c442c484f90622142424c831109120e641888389097212c42b48359096213a405c84b1015201642a88048f5f217c3d7480790be20d23dac85f100d005e3da80168f631ec400b47af8f5e005a3d5c7ab002d01b606d805b00d941fe02f907ea12b041402e9094a1ef07dc8a65045885e411280ac74920291e263a48788851701a414546958e961a521d4c74f07510eae3a783aa9fe7019c7f942ab80ce0aaa2f1c74d0bc5058e03281628d271d2c34946998e961a6234bc74b0d2d17a63a685e88bcb1d342f245e18e9a17822f3c74d0bcd0e9e3a783a6875b1d3c1d643a58e9e0e923c1c7490f051e1e3a487868f0b1d243c2450980d21422285c0690a151e063b38780a0431d3c810501f8966407a7efc0671fbd206640c82d280db43dc036514d80fe04040e1819aa2971a0401650b781ba42da0f5c437061107a60f5879503d1209618c80e108ea)) (q (ReplayFast.packedGroup 6 0x1332499c40726ce3c444994fd18eb61b8c3cd493380ca01a40338f791ed6384477685ef0f0e1d9c4998fc38d423dfa788c0c7018619520acc29b0fe20562787c71705913c0e7e18f0f1e061a747884fc39fa23f0434f8fc29fa31a843518fd0a6d716ac7b953698ece463a9b3c5fb0cc14d960348f6aa6c70314061806700ca0f5c3b483dd25d20e0c2365361889a411a931c43f24c54d7e31881ad03d94d763188796a6b701a403393598ce61ae288ac7c11082146c88a53578db61b7435951e783f6479a9aac31721011eb63d68294a6a710c421253518952144427d534f84864d361928294a697007c012802b1fd217929a4c5890a194d1e37d867b0d654d162af9343895a151a9a0c101038e067299fc31b01ae1f5a99ec4331fed4cee0ff810502b14ce625d8746a66f02ec256805300594cd63139004a66704540b146ef90621bba750cea10ddd4cc626f80510d2d49c62169270a65f10b43cb532d8eaa1dc2995c76907e21e12994c72d072d4c9e39385d0a4f70f9c93d5325898e1b3c34553238d964c8634687250ee54c7e1079298a63b1d4c3b845cb8e56172c347531b83de07b402580a0a63319cc34953178d864c56336868aa6271a54349805524cd496e92d8394a62318fc30b530f887e026c18651478036451a986c44d08f14c2e02780a4a6130cf4386530799b63b9428a8ee6a60b097c34653038ece4ba2980c27907594bfe3d286110f0947268e4806ea5fb183c3ba52fb84ca0bd297cc43507494bde1798d8aa5eb0d9c979c7a70e454bc63b38782a5df100497452ed8b361c2a975c5970cc14ba63d28782a5cf132c34552e58996173a971c6e10f394b86229879c9bab1bc438e4dcd9baa37340e28d3ea5bf1d643b952d386e20e52750c84b0fb538c613290c89baf04741ca4dcf8f2a1e34251816d094135be6e792d31bae071c6b74dcf9b9e38c2730c2bb094936a67308ea1038a36a296ec03100de43cc42b52db8472127a96cc44508f1481621b9204a5af16cc2e852d58f2a12926e7cdcf03923572969c1c3038a3502968d08902a54b3e02780a0a59b1c9439585f6a597096412d8746a59349b421f809ea58f195405e85a8a58b017c12187aaa587041485252c19d3a071472e52bf864608243eb52bd82820eb295dc0eb05fe028295cc215083e06da95bc0f5256b083c06752b381ea4ac610880cea55f1624285529b86520bf412682e89d573aac7c98f3f255e083c94d52af892a121479b52ad8d9e1b2c5d052ab8d8a1b243608b9ca55316cc30c52a7868211da898d13109f54a9607b80e91a8d4a8e2b6851b226213fa950c70721714a7e35782aaa53b425c3e68088a5370cb423351b781a600c483085a5038246da8b7c04122dd4a6619980ce8fc314ac2e687e100dd4a5e07f81051a651f863f0812aa52b045c0df52938f5e1ef2852c05d2149446e88d90e8a5230bbc947c24721d14a3602a802ca51719f43b58746a5130d7c21b80930619206e18a8345103643a2943c315048a0bb416952858aea1a7427e5283a1520d1a940c707069549fe109811102c549f62c0850aa4f70dec21e83a6a4f3085420f833308cd49de20f85aca4eb02142aa527381d60282938c4590706108a931c637013607ca930c58b200d47de22191f6a46716c42fe85d0a44719b4398521f8cda1a32902c359094936fe1fe83a692a3100c3c4494f87fe251e09e83a6926b09e41d24929828a0fdc1d3490f8f4a1e5a457c10b036d13ae275922312a217ec3088929121e24d432085b1207622bc33048f9897a173a471c7410d2522be2fd875d0bee143c487489180fe186a43ec33308dd18762dd85e08bbf1d24939454f8b161bfa275d22312a2153c2758929121e18243d1894f0b3648cc33044eb8a9e1e34275454f921e01fc2ef854f125218b493044eb89d618742f045df8bbe488c4a887490f2d177e27588e3023a243c3ca85df0e7a178449a89290b6217fc2e845dfa4460dac4a844eb9b7e24a447185df115e224491189510e9248142758dbf125213644a388af112212f4487922312a21e3c3d287a311f2253c366859b0d22097c8fc871110fa0cf4903c09b062136fe25e88e3023a36fc4875205a40a1e5a457c90f11c612f427588af243e24a26dfc6090ba922be911895109b2251c6df88af029621f493187a5240d498e911895107fa40426dfc07d010236ce13282f892371cb434744eb923612f403e855289c3138400f84ea91c736cc48792631252238c90286090a9e488c4a8874900fa49a43cb87a3129e166c6df8f278aae168a6d9c90f24c624a42a7860911c648146d984c9128e49c4262891b244625443a4807d1e4e15a43cb85790f4a1e8c47c85ab01ee07cc6ba822b10f93c9e2ad8f26a4e3488c4a8874924e149ce3d187969e4f020479383030d3136ce48792631252238c90286090a9e488c4a8874900fa36cc3cb87a3129e166c7d7926b8ab6168a471c90f24c624a42a7922312a21d2444888e324d6251c3cb87a50f4623e44a783410b361b34388526f8abe13aa935c90f24c624a430492650cea49ac349890f24c624a444888e30c12153c91189510e9201f402a926f0abe155c6df92718f2e166c3d1894ea4df498c933526d81da0282935c07d1afa1a64934c04f0abe499e25684e2a4cb097c90548e3a446254403e80810f1e) (q (ReplayFast.packedGroup 6 0x374019812b0b8e3bfc7548f151d4a14b47564f1580d2009400c84e30a92158c0448d729dff01a42998eac9bf3171c0954dafa6be37e46d78567092e01a47b3806500d2387407f80db00664e9c89687bd210a04ac2e3937e9bf336bc2b3849701b6030c05d806900ce01940108019038207240e18df91dfe38746db8e6503f202740db82eb08123c5485a82ff1db23c8c8848243063a446a78ac021018606dc204806500d238740338eff1e7a3c5485b91210f763e4486192b9251e3c8a6fcc4970382159c29981c900d236ec2b380bb0032027c2af85330a4e37e278ac06900420c5c191831d1e6e4ae478a5159806645629b7c74d0e9231ec29591738c2632126d7ccaf018e02ec2d285490ace125c06d803300d236bc2968dbb22b7456c4904daf995e031c05d85a50a92159c24b80db006601a489687bd0f9224842ab8dae995f031c05d855b0b49159e031806900ca32e424b8cf5195e159c66781f901fe05543f691731a364d7e32e890ca2e7018c0348ccf018e02ec2d291730072010464e85631a1d45ce2a487c900c601a48b98921839224828b9c55b193933b601c892181aa02222b3c06900c6159c0c38d1c8acf4dbc031806900ca17ec08e80c300424d7c6768c9d0ace33140dc81d50319159e0318069023a4d7c6768c9d0bf6031c05d801922e6027c2b38921268a17a22b3c06900c615942b38d1b0a46343a8b9c06300d2019465c80ff03fe05543f6908519da327406381c1025601049a28d0e99db018c0348065197203fc6768cc503fe45cc6fb4ced8072018c0348065197203fc0338cdf018600840dc81bf038204ac3ef87e30fd61f2c8e981551a06029c20f808719da339a9afc5fb24ba24826fbc039038e04aa6f8c12b1a3f1f8c3fd4cb18e82179a657c0c7018601a403186550c82347a471c63309b2238c2f34cab80d2018c6578cab1a1d32be6978d170a1e349a655cd1b0a4a348224bccaf092e01a40318cab272233d2655ccaf196201a40318cab030232b2676c2ef05e233b415c8cd69a5f14646974cab892e32bc6558cb09967144c65f4cab9966018c2898181195532ce0318181196537be1d9885a995f37bc2968caf1be24f040348df69be3125c6f8408b85e6022a70dd3931f5137be0348497195e3d6c65881811bdd37e60348fac9be301a49be4caf892e01a49be8cb1092e145429081811be132a60328e1a892f32c406380bb004a00649c4849709c61774654851b0a4216946fc4ca980c6009400c84e30bba031c05d935f0b4a32ba24bcca9196206049e19389278e14849e4448f892e123a9e4c5571bf14f1e0318557195d4f0e9c480630a361464659538980d2018c9dc93c31be64e2465653c584860a4a9e1cca92783060465853bf8dc61a929ddc6e3089a41c29dcc0c701764e5e2ab85a4a72b1b3c3bb537f880e184a654c02500324e54654855709c532a60318cb100d217749bf8ca8a72b018c9ca93b9272e33da9dcd3950a364d8a9cac06300d233d49ca8f66a76f08ac3344cb199624e9a9dace1f0a6a38827a0cf3f0a6a3d02658d3b5196144be06e83170fa642943dd912ea76b031c05d85a5276a155c9d553b5818e02ec9dd85a4a5871eec8964cb180d2018c9da8cb125864efc0bc93b700d2018c9dc53bf818e02ec2d2806900c6347469585130aae344a9dec51d0a52343a658c06900c632b4658851d19654eee0348557271d4ee632d8ccea76f018c28e865b19a54ed667a8cf90a3a33f29d1c06900c64eb49d153b3818e02ec38c85aaa76343cc884538fa71e3eac29a8faca71f14ac9c753ab8a2a148428f8fb4a74f01a403193ab10aa4ec49d38d1aa763147428f8d26a7574ec49d593a6a76301a403190311a554ebe1239080a75b147c9d5c5210a363f1a84fc31d213d4ea68568f04a74f01a49c553a5840a44829d1d0311a5601a403190310a2e349a9d0cd210a22345a9cfcd1d273b344c2898d2aa737009400c874d0e96139a9ccc1ad070610929cbc5211ee94e562998f6ca72714cc7d6539199fa144c67953838a424e0a9c7c52d1f794e363948394a7174e2c29885331f794e2e7db85351f714e262998df6a58723ac96193889a5f144c6884d199a5e144c68c5389921a19829c3c6730d2920fe2ba832500fe00ec41f49458d921b3c4a2538580fe20fa9c1c51f1e223f3235dc7a7265d1ade35d873b0d6d4e06018909aa6ff378c2908de8a6fb4df429685151ed94df67ad85211ec538d600785009ac3358471a81c71ae535860e481c31ac14dee39787290bed4de63f58152a6ef1d2c3cb53758ea61e6a9aac66b0d154b0e3078603127133063138652994f026c2b44ca584864d5264bc1ff258522d62d985ce912b225445a82651295325664a8ca7192607146524c95992a325c0e38cc0992b07240e18c94a6cb0994348486190c242929b1c06900c633d428c8cfca6bf01a40318cb30a3232b28f0c015000a4782696c06900ca018c65f8519197124ce034806319a6146466748eb926623ac486cf111a5923ae48680c7018a030c203936308de22fc475844d0caa3d527e1c43326bd243620187a512661e0c3b38f111a5a24349b280671f863bb29b9c44321b54dc621b836109490fb63b483ed25d134b603480631a5a3f042998d1e9a5b146c28c8d2ca6df17f43048904a6db442c1a35367900e) (ReplayFast.packedGroup 6 0x185407f8cd103f2072409587df0fd61fdc25f819d1a4a189c6634059892213c49dc83b10ac2061c24b80ff03ae019c03180590a92157c44a886911e2338466881f90392035467687cb0f921fbc3db8155016e13bc14848f1876212442b0818726be24ca434c3b103ae018c434489580c601f4434cc9f0a32328a2b3c627037113c61d884910ac2061c24b80ff03ae031c05d806700c601642b38869112a13c40fc85a50a92156c4788cdd19d6326c18b80e1039233b43e487b691e3031c05d85a50ab615240fc80ff00c6016425480410a2623c405b80ab0f6e1f244908ca291e3031c05d85a50ab6018c65180c7017616942a4806700c601641488ce4882b105418048c383f2038485248998e9a1d243094895995e01f40318c9b0a26328a3dbc7ed0f6e1f52434c3b11955218e1d792788f6f13cc0aa4567876215840eb84971956018c2b387171a32019c03486b7080e018c07f806700b20d7415c83fb0d3221a46728d1719b21a8c25480410486218c3db934e90d3018c2898945112a33522b3c0c7017616aa278c063199a144c66943b1892215840c381d70a2a14841d8856709e2202c75344f18ace075c29084910ac2061c0338e7d0ace075c24b80330922158407f88690a42061c02c8d7701a613c415c8e7690d3159c1d884910ac2061c0eb849710d2034c06e8d6a90d331b42a48187018e02ec44c88690e0216aa44cc5211d1121a629090b7062e1f0c41483471aee0bac07f90b70f761fac8e987bd0f921484019802301120bbc0e38e371d4649dc74145678762075c24b80c70176159c2d2855b01b600cc8a880c7017616942a480590a4203fc06184bf10ba13bc27982910caa371a2b3c3b103ae148428a80c7017616942ab80671df90ec60eb8497006612442b0818710d2036c1d88567225a146c28a80671df600cc07f87bd210a157c6fc45679132148428d8515006603fc7d88edb0486157c2b3489980b2226428d852105723d1244cc1f901b603fc85b83170f761efc3f5909310ba13d427991ee8763146c29088991b86148428d80671e12097c06d80330761226606d85210a3600cc07f806700b2226478484f11db5226606d851b018e030c6bd91090f761fac25f86551b810ec689681c9006603fc02c87bb0f7a1fac842902702520ec41c944f180fa13c2434c51b0a423aba278c24309e24424277929289e3090c03e80d322121eec3f59093258a055427880b3052912460eb8561113212442f988688923075c9c184909133075c248851f0a421dda248c1d7092217bc307856110d3101c49c4491892e04740328063031a075c9d180631836019c6718561092e031c05d85a50b5623c43d384850922341c3cb83b307d60fdc11c8633118621a4092889891e3018c0eb80c3017608fc06385a51b3a32840e08549044223c432a8d2891e3125c01c80ff03ae17cc25f88f10fda1f2404480d708f93676031880b2739158603185611b3a4d8c67b4d9d80c615840eb93b927210a4601c807d01fe07e449080d50f961f1c3f787b10fa60a440a94c6d818e02ec2d2480b818e02ec2b185a48acf02ec012801909ca02846fc868505d61f9c405826a8ac3075c290851b018e02ec034937d272e3dd225fc207092b17cc0aa41d780d2159c0eb937d0ace125c03481d718da12fc01980c7018602ec0108f6d0a663d9c2d285ab0a9215842b18d9d01a644b43de87c9011207040e390131caa1e9c99781b683af12fc2b3806903ae39ec7a08e7b097e125c2b384951b7137e605d80250032027c27181c11bf1125603480c7017639d424a4db99d0203fc06380c3017601a4033938b1b72380c29a8f05216e1eec3de87eb0f92474c7cb8485236d380e06380c3017601a40338f011c0642dc24287bd0f9246da752c5571ffa3a7e92e84e29b7336ec29a8db89d0301a403293b49cf7061c25f4e6785e6021a70dc34108f9380e06e806900ce019470f8f011f260c5c9d241d79c06075a6b9ce1b0a4e14b47dc41d780d2031c05d81d7030e12562d2938a88cf0ae434a41d7892a39ec03480c30176061c9c593b3047e10fc0e080692716125473d8d73067a088406280c30176019c032802306da1c640eb843307de0ba42338e810a6a3c147108f251cce44047cb4e8180d2019c0328e1f1b723aac78080d31e6d35ce0348d73030e39d273dc0c3017618dc11f4e75a716158c9c741e183c21e5a701c06927364dba6d7c52d18f535ce03480c7235e061c9c544bf8ace125c0348daf1d223bfc74284bf1ae63ab403480c7017614cc2d28ea89ae701a478a8eac897f01a40328e0301fe019c73d803300b2009400c8d7300fa034c7408e9f0f9602242a482b91cea442412187bd0f5e421425f812b1d4a171c2714e9f80d235cc06991589d0301a46b980d300ca380c0338e7b006607046b08e811d3e3cde10290ac9d03008406181b7081201a495c8e811e6e0bc415c8e749e6f019c0348e7b048e0c74069915321d13bfe24b806900ca36bc70180ff00ce39ec2b380c3004242dc18b87bb21861fac8e98e9f1dfe070479b8d731ac24ae40db8e8108124a4279bc4970ace36bc0348eff0382019470180ff00ce39ec85b87bb0fd6474c3e18829062e037405d8019013a0bac23c83449e2b14cc2968ea90ac63a9277fc06900ca380c07f80671cf642dc3de90850f92)))) (q (q (ReplayFast.packedGroup 6 0x518e13291eea8c31e8ca2d545f844211f2a2ec60d1fd544d61b49134a8b31daca2c545b8ed251661f88782a8af0a9c86f545584ca0e4aa29c76321a5514602680a4a89f0dc481e544d8dc21634a25c33d0e3d41de1b89076a8931b849e4544784ca447a701c6310866380a99cc4b9267151169c394438d6e0ab438f5441885a243aa1fc78d0e3550f63d1871aa87718ac39b8796a87310b41c18459084950de3b58d6aa86b0994a19c08505f150c60428552a85f013404f499f8c0a267aa16c371283550ae115930ca84350841cb542986ba0c22a13c33d06114cb6360932ca84b0a9c35c447b845610c48158423032e110c0e6847b01060cf41865423824a440aa10c72f0ba5507e184830d0e4609ec076809ea0931b84824541d8c82419aa0dc25f072550661658c9b0621505e2e181b50c55505612f8690a207440c2e95229824a48a2a09c22b282317f49b1540f8b624b92a06cf9b1f26143c7c4540b84fa0c228f0c4ad23c1469e0dc91a6a81311345635407889a1e7aa02c38308ca108aa01d02b2803108c10a81b8a7ff026418653fd80fe01f490a515d8f4e45729fdc6070ee14fe61f782c2a67f10dc99f53f79fd217842f184ad026e00b29fac64b0c2d4ece11593b2a7e71b2c3678a54a7e31d74325879ea7df18fc83350538ed2414a9f6c0cb08dd450e2f085e3095a450a9f5c64117cd489e31984db244d4fa630885e2a7cf10dc48753e58c0a3faa9f1c60f1fd54f8600c8912a7bf0ccc9eec21508d94f6e08e902ca4971d4c92553d9889210329ebc371072d4f562c68710a7a7110c3cf53d1844211e29e7c5fd17e54f363978392a7970d7418853c98ebe4f1e226879ca78708c406753ad834a07ba964c125205912ee25d93ac84b7096c96453c18d8a41ba9dfc6010c1a2e3a9dcc213022206e29dac0f70b554ece31e8662a75b12b434953ab88861e729d3c67327254e9611581d0a74719b435f868aa73b04942d985d2a7370aac163539788ca0f6a9c9c7670d654e4651d844d145d4e3e302860f16f94e2e2e785f70a1e1982655c35d0e3d21566558854a7131b3c83753838456198a9bfc5b326214df609281d0a6e303944234cd999b2064a9b7c35f0621243e3a4890ea0c71d5c83153638c82198a9afc44921b54d36264903aa67f0d6418853178bfa173a97fc12524654b261268694a58f180490e52c580aa15a295fc12525a54ade09285d0a55b137414486969bbf377c6f587991bcd4aae39585cea54712f48a9529f938204945f252938dc641c2948c20b019d4a3e1b0890ca503097c1cc527b824a0e528f7c1250731478613e8696a3bf0fac1eb51db845646f622484789147006445151b784fa1a628d7c27d0d29461e2fd818e9207006448141cb8456072a8aec361086e43528adc22b16d94566304860b0bfa2e428a9c1250ba94546105823ea2370d74391511586b60c42881c72f07294406304860b14ad42461009090a18b0804862412d808204b2278c6c109e112460708490a1eb1d6c9df50f181be4452860c07d267d42de2639316a0630394940502780be4afa809c57d258d3fd606f92a29e8b15d48ed4f41864643c2659c58d196537de0808df6811700ec0454d2f8a4234ba79ed3ab271d3cde36092ac9e4b03648c34f15865a4ada782c0d923790b4618f82d09dff03848814efd8642430277dc03121e935de3168d769d5b085c4304567842e159a4a3c43d128d248601c8920994f18dc6534eab8f4e4dc2753c40525fd24a621a8928929f10f44a74ea38d7e487a741c339253d3a0610e913c9cfb03b49644e7b8422418273bc05d204d215e0698856882b0ccc20a4e75827a49ea733c3311fe93956026828c9c6f1a8c3d64e058cba1542701c1ad1bf318ac3a284289b8f01fc04092029b8704fc2f34db980fa367626585529af71d5c3b84d77835a25126b5c38307b1354e20390109a5b088419e84a49a531d743cd4d19880e1e0a677c76725dd04b62e6812c99db478414b4ceb8e861ae2671c74507b933761be842f084933668cd819499ab03b40514cd185da20923d6d1e10f593336028814e998f132c93a4cbd8d9a1b1c3688c06996f03ac183836c9967146c6b94cab995640c242accab1a4e21546954caf94a22e04092899299574eb49c54ca997c6132c5e24ca38d7e1b343658ba299432e7c9558b9a912b00c444a4c9b81ce477a4a2c5bb0c5524ce33f802c922b182c3b8490d8f4e1c82478c47108de10b4214489581a64572430c58319810ffe1ff87829017086423747b784960aaa3aac2e106111586371879c89e31d543b9446786e21cc20ebc6a32699006603281d70032119c278851f0a4238a2278c06500c632f428e8cbe892f18dc0f944678032075c032806308ce145465944678ac20194031801903ae125c06380bb08ce32dc2789397197513c600c8d2c88cf019428d852108ce389a248c1c91ccd119e2908065030e32a470280651016031c05d85a50a92148401980db22b6354a1d8c6330bcd01660ea809e803313c41d884910ac2061c24b80ff03ae047406380bb00ce018c01280192772016427185470b8e176c44a8ce119a207e42338cef0f6e0c5c0708c9f0142027c21f81ed0c4e34942b985f310c1119e02c801909e20094272867508ce158244ac1d70b2624542f9890c90d31bc435b47b78072) (ReplayFast.packedGroup 6 0x5264a4a55e5a93252545ec55e38c6a06b42dd86550c555786ad881372bbf10cc0d4811b02de07b2aeecaad0c162ae2ae0c7232b821c72addc76b26b61d1aad2d5a52b75576e2248a8aabb3190458f55d7895656faaeac60f15fd574e5a78449163157461ee95cf822a1d1aae6c5190a6633d2ae5c1ab2a45572634a87430749571e09a802cab7f0dfc1c0802ca6b70e14adf40c580ce03149ad5157809e455aae2c9ff0c12284aae1c21b032557062bf85a4ab7f0e1c01655bd8afa1692897c05f225d56ee57d8453155156de1ee95b707b156e6224879eab6f0ccc10c846cab6b05741eb55b3834604bc11881e8ab6318d47f4802d026e178aad7c1f303e208c40df55ad827a0eb2ad5c74507b14436224910cab5351cc56655a78c162a3a9c7cf2f167618245a74f2f8c164e3a74acf531e5e11d474a4af195e2114c54f55a5889a112454c55a3821a043c3a3557f8ea655fa9e1c237278556861f983d8ab3f19d48d750c5848e4312acec449252556662c9959ca6b70194061846d07ad47862e1862a9bf310fc33a82e10dbe4d6c8f081ad0c6237e4213833b043a46928f0d59923c1297e52f859314a9567626286091f5d5666170843f013609f4187535b8cea0b8436f959d23c21d2c17086750dbe1614acb95990e7e4ab4987853d2ac6542c9ad9006a3c30b8433a86df0b0a47842a351a388b6468aaced597087e06b43188df9084e3c46788901aab3706942135599887e40ac21181a5035a116c06780250a8e53bc245930eab2f10fc047835f0619565602680a0950b1b043658a849d333a6479984751ead564e05f80bd08dd56465148265150d563e14f83dcab1b12ac284558b8d86302aac4c3f5245d561e196846eaac355843b85585aad20e92ac1c0db00dd55f6265957cab0328ac1328a88aaff1d743af8ad6aafb13245bd4b73899613245b954998b665262abdc2392ac955e631a956caaef1d042de94f0926719f449954fb888653eaabac2650d19549e33f9526aae7134c2f35571aaae43baab7c3e928eb1e9ca3a4a0d8c0a182c506556d84ca55ae1cc8393023a1cb4aa785e6aad309bc13f802caacf0cec19b86b6aacb100491755638f4e4cf2ab0c7250d19557e0728707063641e25bcc4cb09922de2aaec44327e1556e04b8496aaab18d4aaa55598c761e7aaabc19703d95556753873d27d1554e31b85dea8b31e8ca2c55518b2e19a2aa7c4bd0d1d553631f864117d54fa609f93e89baf375c0f654f98c7e53e29c6d38d0f3d4f369e68618aa97166c366870aa2c701a48b155498d86487aaa3c4b70a19551606585a4aa870a041fd9020aa830a0434b483da10a20f2a9fc5930c1e1982824c75d0c824122a9ec403245d54ee2cb8593170954e6a919537809e07c2a9ac5970e1d54ce39f878290fb10a443e8424aa631d6c5c6552f86821c32906c187241954b6a348fd2aa57131481d55299fd62a7aa93c2a10d7154960cb91f4974f18145d3552383da07c407480a0aa43007401584e2aa3f0124162551da2b248c2a8bc2830d3151ce3048ab8a203440452b860914d544068809472a71f183c5985159a2b24e3ca8b4eb59f8e3ad432e8fccaa37542c211551981ee41a2a8bcbd10c062e1aa8ac5970b362922a89c605149954462c18654aa1f190431f8a6caa1b1094a85c389071600b2a6cc63529b154261578782a15f01748575507880e4052a82c6412a07180c33155018c8253fe30186609a53190469453758c824dd2a49c13f292553f63b582a70ce61ad2a7dd4f70c3153e63208b50a8f71d5ca3d54578ed6515aa7bc197084953d63258d28a91352241c954f3823a4a02a78c6b90d6a162428254ef8e964cf2a76c64b0f3553ae26c9318a9b31844a6c5477868251daa38c34128e153a62fe94e78c821982a72c3410e1d538e3398696a9c30bcc1cc50f589ea43d2a3ec75b0dc651f2a6fc63f1fa14c8e1329322a9bb1d5c3b954db8c7e1e7aa6cc13f0bd1535e3678770a9ab18444a854d38b2649d2a68c4d90d254fae31f93eaa99f0ad435b54cd8bf6198aa65c5af2621532656f94c7a88e288aa62c76b0cfe1d1aa61c63f0cc1530602580eb0139370e31a8dc285531d0439e82a8a97f19e434954bd8c66025ca5dc4db0ad152e63a686330d7552de2c9866085530aa435e54b58bf61dc2a59c52f0a5214747d454b18e86108aa57c11d039d52b633c82710d2952ae80f86b6839b02140e654a987de50daa53c2a10cfe0972a52c38308c6108aa51d2d31fd604742fd85e2a94318b42dd949f80aa01442f3523d832e48f2a4ec33d21b9526e3a483830ed21d1aa2fc33d28bd52662dc8bd0a92f16cca4ac5b117d941a631b90688523017c1485493847207ca824c79b2092198248dc91b07255246304948f8992173aa46c05509cd522e3ad879aa86f0a9ca1b548986de108aa43c0e90139521639987350d65520e39f87430d65469e0dc91a7084d52062f98d4aa8ff20d4421547d8c821e6aa3dc6070ee948461109210a8f30da4391547788fa51dc17d52378d321a5426e9236a0cb110c83252fd8ea64bf2a3bc1c9073151d61b3849ca8e718145315471845611f287cd0f90e454e2e3ae938aa8df1d7c22690d8a71716c4320938aa8db0e0ca35c76b07b951a612f8694a84b1daca1254678c521d1aa32c369019d50ee21981ad2875)) (q (ReplayFast.packedGroup 6 0x7146e94d6d9ada070c6ad4e2f838e38bab57c031010d5ab60828154ad5710e40f756a98b064d0ab53c61503715a9696585aca217442c1a256a38eb21d5c557569d80365a72b50c055005a135c500569f810201fc6ab40b9863602e240dc24505da206a40ccd3d1a6e206469d569d80521392b4dcee707663d3a3e8c8390fa15a664ca86cd13795a5e8f884fd26db003c00a9080a0bb10b43158583095a468ca864a07828a0eb2502c0dd26da01ba4f9c3390f6d27964f28a0b13e648c2501c239087255924f9ca0313ca282c30389f29403015414649e5880e27948088a050c222802502c9e50f06280c2d88767140e40442fd864120ba27ca4f2c7a30f4a28244f289f30d9a1b1c5028a072632280c50489f30d9a28143638a070ce61904b4b93611402274426b9620ad2f19043ae8a090bfa59bab4ac3fd05025a541d2878f2383470434a56958e861a52b49d5bf005a04c41d35691854a11c2b47c42f07555586365956087730ed41dc820502a95a3631885dead17160c2a356078e9e581ab44c6930aae57dab43c2a70ed65a1633d86b4ad0714e42d55681859a45fab3fc6f30dbd59f611a846109350f8e21a83e2acf70d643aa4dd58f4e0d9c6ea5679885a109c250820b2c7143561b387a721a959de677840307da59d67ef82c2ace70fac11c849a87c70f8c8df507b81ca15bc83d567180aa57d2b37c6610e061e6ab36c0652a1a0444016566b8d461a7c7b651a9841603dc85343df841606da0f0c1e303c10b468d483df05a141d602d9074905740443d185aa868f03941a3859d109220aab0fc0330202070c06d819d2c3e01bab34c2070bda57c29a8c57326a1599e2b685ef26a144e60798063043a44e2b32c331019d598e08081f70339335608885668fc3156c66a809f009a1d52246c0330fc1120624684810f2d45c61039170acc312a428885cd0999597e33a86de928b18b44a2565380ca018cb29565d9dd60ecc7a94447888e11dab25c67b241d23aeb2588eaacb71d1421256598e7e1cf431587950849595e1f783d6acab06b49f0c43308492416b2a93e10c0a241290bc635242d595691893e0aca708e409f818aaca30664877490580322412b27c5b10bed42fe06d822f217e01bab26c5151f61592e00c964aa7c300649f088eb2c97190448256498802064ab23c7430e760f72b22c7a706c21c72904c431241152c690782e12961124601c8490a0630c6c81855ad887a56b2ac4c4352b114fa631a93e88eab10c43aa408b81ae022a8f0c63123c157e621795f88c3b18b430e50a180ba42828f1c1fb23c5590e0fc95f0a263149c01b806ea1e343c428d902310ba004c0019130992f01fc64b5641808e4142a70d4e108f90d7e1af834f019d58fe13e9386926b10ec49a563d88761e5ab1dc16307020e9ab1cc0f7219958de19792b2ac6b18fc823536f811e4dba35ec6df1cce1af2062c0c52b9310f414083fb2b9158ce224879ca73f3cf49cf56318f1e1c8ab16c3db055e0f82aeec15d07b9545e1ed890385464f7245fc2bf10a9031e39e873f02350316063867529a2031226ec4dd2a2d031606389032c5a52b433a86930d2a137412f92690aae14e4b1795dd117e0fbc06255ddabea56cc06793c306d25772b17c3550dea1c7ab16c6372c571d2c9154903818e14fc06386750d26136425e94ad22b2240c26a84dd086618dc016812f0352157c0f840c7ab3e031ab14c6732c431dac15394f0ab97039c0504e7d8cee135c3494c6d8d321a5433b84e29147112451b40c7abee4bdc31a9621295a031c3c787232b8219d473e8c6d01ee1a4c7fe93f72bea17740d581e8818f031c45195f6a5ef137ca8b48a38c6a19d4349869509ae137c12f827125ee228cad8802d0bba572ab13c2b307c158963a1873b07b5588e0c38185058d58861aa83692bee031c33a86930d2a135c26f92cf04be09c497b85432c42228e45180192192235ab10c6352b6257d406785dd23c206ac10881e8ac3f1fe43de561d83d249fc0c5561b8d5a1d1aa4ad4950b9d586610e846ca45710e491555ed8af21692af1c76b0d71031e3a584330cea1a4c34a825f050609c4afb863509ae1e5c06387151e2e018c03388bf2bc30fbc1644f17aa16578245fc8a30032447c45f40c7abee18d433a869309ae1a5414186df1e2e030c06395e32bd9577603d80faab535774ad45617a45a083c10a81eeabc318d47f495e10059585610581beac27083c0f456118b4a1c7ab07c02d03525432b06c12f227d582e2c994e6ac13083c43e560786f64a2ab02c6f50dbd57ce1768476abdf135c2de85e6abbf1bc436f52f7abde57b412695f29d971e647654f1785ce542c7f495b12bea1774aef4f139cce52aa763c78f03e53afe78992f71d7d3b067a68f610f323d92329c6531b2f3ab410e84249b1f10f40d4813503e135f63c7871c9397272c78b8d9705e23b1a4e5c9cb05da0bcc6c749cb9afa0bbc7604907889a11244e549039206006445a8906ac071cf4a7851e183564782b00c329065e1b7aaffc32905d157f605e9544abf701543494f25807a3c92afcc37d074d57de33a9312abeb12b401655d58c165752af9c0cd05d157c607f8154abdf19d436f86f32bdb12ec2a355eb8972151aaf4c63f0c822fb2aeec60f2bb9491e3af9246abcf17cc64b4f7d9ea63de43cc8f7ca92b) (q (ReplayFast.packedGroup 6 0x1d349374c8980a6053a629c2150235313e627869f0d423222627cc530d3a313a673c15b02353396871859c99c3013cb6e4cd78de25a1227dc01309f5334e8158215084533262639274997f097c3aa4cbb822e06da2fac44d2bb50f862fa83e099731e8c6a948ebac021ff637a871c8beb15f432686550a7e57f21f0c7a30e360f841b58751197d0f863fe91b907c21e8c38d86f10dc218ec326853f0c2217d245fc75d2a6117d62fd948b170617d45bb84cb1735105e20b917c8ffb1e8c38d864d0c22339a2facb8d20722e0a1f0c7a30e4632e41f08cd70c990f863d1871b0e461bc48c888bf0c221e8c38d86f123221ff466988eb043a32ec66485210a32341439190f919725cf467086a107660f842fa8cbf8dc249221f0cad307da1da41f08b550706112458e48eb8f461c6c39186f321f223aca324cbb99a61e8c38d86f123221ff465f85210a3232ea65fccd30f461c6c37891910ffa35cc28d8cbe99a71e8c38d86f304361952664c8eb0f461c6c39186f123221ff46b9851b1992342c1b4901a99931e8c38d86f123221ff46b9851b0e4633241d98ce5056633f2664c7a30e361bc48c887fd1ae6146c67e88eb0f461c6c37990f90e461bc48c887fd256635cc28d8cd303f2038c2b6836905664074672821719920c8c03f910709ea428a6b9c8eb0f461c6c37990f90e464acc6938eaf01b63dd46b9901d2036086c10b8f9f1c4e39ac6f982b91db600d48a44df38e460ecc1598f088f9b04143e587c70f9a1fbc3fb8805212a44440cd4d738f4651e265cc7a30e361bc48c887fd197234bc66f8fb10a2a349a66fc51b0a1e345a65cc7a30e461c6c37891910ffa0afc65c8f750a1e3d8a65cc5130a323d7245fc8bf20211ff647587a30e361bcc87c872328ca1ff47dc8cb91a42037c3d1872303ea086c10e8e211f2e3db415993a899731ff43d18723057e3db23fec7a30e461ff43268cb919af0aec90582bf2022184429f84e09973335c0c48cb899af52cc7d58ccf8a4a3eda65ccf5b0a4a3d9a3fec8551ae6346c2928d0f0c9a1e8c391871b21f21bcc37888eb2566333c30a87fd19be0ab4b9e8cd70b8e177432a8cad03ea086c10b803f1972331408281c31be20672673c53f0db236da3fec7a30e461c6c87c86f311d64acc66787fd042e0da480e47fd998a14fc36c86db19ce091c6db85dd0caa32b410e810103861ff46814db7a62613822aec55d0c3e5aa26b9c8eb0f461c6c37990f90e464acc2998ea91ae636dc2e385dd0caa37cc10d821d042e00cc70e8f911cca03fc36d81c31e4604ac8d587de9b6f23ac3d1871b0de643e439192b31d525cfc27085492e863b64ba080db00a6013c6f98db727622482ba1c0552e8312b4273573f8f461c8c90582b91ecd5cf6156920b28b60aac8eac01d0056139a398c6870e6106360ca91d503195cee15382c8a6fb02149be57398c7a1982b9bc75d0bed5cd61ae871c909f00c436b96b3109e1f12b99c78f0f055cc62908d72ae5f126c6e9c16b07ad35866b08dd2ae5b50b434a572b8ce61d9c35c9509270d5ca615e869499d71cfc67557279a6e1a246a157258ed60a9c8c7572388a61e7ab90c76b2e4147f621b91fcae430a9c35c874307b15c7e2168426ae3b00ac014838caa9f16bc395954f2d794fe6153835d27f15c6e13c95ac996318cc26c8cb124815c6621882ff065a10a410a80ceae2f00b40da950cae2b19d401482e10716483c8158585036a151ab89c2e108621d54b88c30f01d6027ab87c43b04f20c221bbc377023e0e52542cc1d150a322ab86c33b0dbd43ce2c2916a90af43cc42b5705ae0a29aab7ac51b0a4e5bd2b85ca730b362932b84c78b0e455bd6b7a8c86950b146c6434a81950a29fc3628a80ae0f05bc1ed57058996298280bc627202d5c0e06f80dd18c15c0689186b48493090c1248392adff090c14b56fd8abe47aab7dc72d07255be60d69438adef0b8493856f599020154b6e56f38a563202b78c31705295bbe2b184e0addb20ec41956eb8ac647aab74c12514c15b9e3a587490e9e2a0c09289baadcb0aac16056e381be44c2b70c78b0e395b7e3a787490e9a44043a595c504ca4f3e9e78bdeadbb1d2c3a69154adb71d2c3a4874d17be2f943668b86adb31d2c3a4874d17be2f9435f8be2adaf097c8644bdb8e961d34b6b86c50d962f6ab6bc74b0e9a2f743608be0adab26fc35f89c0ada70d5415182c8ada31d243a69158ad9f58dc38d56cd81d607cab30c0412cc102e607280b8a5c31d7c97056cb8cf61b7aa13c4451fc211dc1669426ad931d3421f91ccad8f568c01656c584ca4c828bbc01d22ed5b0e02580a4ac6f162cb1b50ab88ea0c6485556c18056008c00e84332a35442e8859108ad7f1d343168796ab97010cae556b980a61782aefc45306f21032a33d467085138be33d95de9adb5ae47178d6c84d70bcc00a8007101e1f243da808b04d619bc261868a821f042c087862aad7b18d42f351bf87ca46fab5dc7930f2207b2b5cc1c91ad95ade7a786a11dc55ad61918298ab571cf4ad54e4b8d425a5a57cc08100fe392a553caf908a62a9a71bc5751c6d5ace069806e9c6715ec2854d7187d20a9c1614c3d8c6617a2612cc25187a07246114c25838e070c6124d5f9abe071c0e18d709abf357c0e48e329ba7374c6a256b19ba207146ec4dd39bb6) (ReplayFast.packedGroup 6 0x4074937576fa25a01cc06f852d0a42351c6a186511a8949be69b926f2ecd5d96106820b2ec949be99d8c93006a0ebc06e912d0f761facbb78d3f078e353469891492ebe49bc699576f84320854bb2d7651a615db61e08d40aed70874108975f1a695da62ba974ca2cb17cc27f4321a2ca083c1908d34a5874cec6495165a6764b0c03f8d330416459469a52c39926350419391651a6a082c1088d331a9615dcbb480351a6e0ab496180dd1a795da61088d4b0aee0c9c02e81f521360374bb3d5311a794596baf8d4c86434cec10e8d4b0aee0854699807f03ea032c64980db06424592bafd5312ebd5d9684a8d32aebf5d7c6a7910b9a7a324c6a084750632036c80e8d3722160bb4bb0c6db1a755d7e64980db1a8254c469e87051dfe209c80e87bf221234daa98c2b31a7d5206382834aa58701fc0fa91c3aa6244128b2d5e722ca3512190c0cb017a030c1908327063634ec6a08d3d263e0864159818aa2cb01fc882803722f6350a840d08110631f4c00292c28da701a4067929906260cdc1968d3b1a7234f41239165052a205c41891928047094c69d824b1a6e008c8e186af0da652046a251c384a634ec1258d370056008c9a48d450be6352c2c5901b043a470c40f974f01f55d4e3579348ae4f0c846a783151a7a1b4c8e155cf8432058aa98c0351a4533b629086a119d9519621d905aa6e30ad4a328d3ca6770adc69f52878a5a14342558d42a2cb1a8434f8d4522ca353a14dc20500ba0ecc0ac87d7217a2044008829a82b3002c0068158a13b0a6c3f8933a9feb1c1c9b846d381021abc6a280611a9a034406080bd017e1b4c64980f301de5d4c6a38d351a7a15b4384831505da41e4ba1865f1a911b4e3578d451a9a034401a852100de1eec86186d3250e34f2369c0f91a8e1b4c2b685711a8a1abc6a746d381ea34d407c8d4701a2030405e80350d36020461086d31a8a3fd484e831f064235046a786a90d5a54c4bb28d30aa630f3c0b181132b9d427602d909d0fa634c40fb81fb1a6635041e7927e8da703e46a380c1006a353429995310d36097c3dd87c3212620d4baf8d390d5e353c6a685330e061b4c8bd9726aebf091418e8294a10f421c03751c381f2351cbaf80d101e2324c07c8d4701ea34d48e18d390102030405f8c212ece3514bb082ab213a0c7c6a083cd07a2551abb3c0f51a6a03c464980f91a8e034406080bd21e25d962f997638caa352abb0c02b01821432bafc56d24fa35128e1c08103f20c748e1909d215a0ebc2b785711a7e35046a58d4f22bf120c74050e9862a0bb4885915f21d1576e2f995daaebb20ec1e08ff31fbe351434d84ff2eb714846a65759843a1952691cd3f055e34da082c063101e204c85887b52046055c0aa83b30006041494b8d3f1a820af410a92991a6e033c69d832d1a4634f2babd0e31a6d5d56009801502aa1fc414a48439082210c811908302aa004414a575380c603c40675751881207040db574b81020c7c3eb418d831a05d4ba5816d82da34fa0bac1751a7d06360b9818ca2530c5c18e8d3d225234eaba7c57f0ca906360b5974f031a351aba7c56d2e9b407c6a2574b832a0f1c69c8c93075e02ac2b58d49184206541e583bf078635040c68d470ada14c46a280752a8e1eec34d974c831b05740af974b01e60632ba5c15f00ca0ebc6a48c211b9a324c0ca83c707960efc69c974b1a8a12dc145574da1265ad2ba5c0ab016e15ac28f85751a9e033c19a8d3b048e2144149574989660a2aba3cd3f078e34e2946c4b125195d1669f83c71a615d0e0fc81731a615cfe28c8d4cae7b34c4b87c1731a915b763508d4cad0b03bc9528c93276200d4a9855db82c634c2a40d01b290144462b991111a95569e0088292aa63037c03753a9a75213f2a45c1831a7d51fe69e9479857e34faa32c6471a994ec628d8517192606146a453af878e34fa9d4d47f0da54b76aa38d44a4df082c69a43c1878234fa924c081275d472669d92791a65467614c90a3212600049615139802a075a895cd49031234fa890c0e5064a146c71b51118ada44e46a346ef8e0a1a7c18b9111001a1bbc14a5111862e017c75050e3857a34fa377c6ef102d3d16000800d23912146849912a909b01d4649484ba24234c2411d19d0529191e41190310d3a146418d856d0c8e13f4421884b1e89191e383831b01ca1a7428c856d00c2003c42684ff108642cc41a87d70daa11443239066909b003c18d80e50ada018442687d70c861d74228879e909b003c383831b01ca1a7428c856d00c2213436a8f4510621f7411286430c0a198a411c31b104621447a24f239a7a0c6c072851b1c6e34e4791901d855e34fa791cd3d1a9a1a7428d870701ca34dc01a806f1fea1f0c41a90630da93c2669f817102ea324c28f8d489db73b6c0b68d349db707dc93f8d329cff075c6a24dcd82e234fa691c24505da09a486790e89a2710fc04781f2915f04fc4574af786d21c8c07982ca954f2a9c689851b1f5d2a9e28785151a452a9632e8e7e952f0d74b874a959ada37324ecc9d9154a114c57b49d9889a112454a49cd954e11342248a96920f241c4e6845313b13b663db82ca9d535694732ce6508921134ad34e658c162bc2713c0db045d334e2188cd29c432d3c4c58125148d32a66548c069c3b03fc8504df381a64b726b9c04f0e96))))) (q (q (q (ReplayFast.packedGroup 6 0xce469c83351a76091c003881b2dba0a5240dc31d0da6353c19c8d39022234cc19d8d41066a34ec2058247000e586a377c31d0da6353c19c8d39066a34ec19d8d41022234cc34d973c8da70c743698d3d06520cac69d8d390dde203c40d869b213d206e377880f063a1b4c69e832b1a720ca469d82471cfe0c7406680290a191bbe0888d33063a1b4c69e832d1a820ca469d840b065634e4123800721611b4e3698d450dde34e418e80cd00520a9428646d38dde34e440d8c9300b60444699831d066e35041a286d300fe001c2ba87db1052216423a838490b30d14a408d4c90370444699831d0dde34e419b8d41066234ec2058d41291634d423a834510360ac469b47b3868a1a8c65297568ddf00a494b86d3068a1bbc6a646d3863a033405f81111a66001c01080a7016a080c0fb82011a9634d46a0901b29160cdc6a78c931a721b4c6a2975b1c6d1b4e01186d31a990c760148859063a14146a2431d8f66353c010802310b2033c068831d1a72044469980070d4615d476d8d3503ee44e276dc0d129164a949d88e3719251ece01187b31a82044408a811318421b6436d8edb0e8d44e67849696a18b0f0c69f4edb87a623c242cd2c30f66350442c8d3f07863b6a42cc56b063a34e402f81111a6601fc00387db0fae420c85985851a9e16042bc8d451a8e1a8c89c856b09fa216428b970f19251ece3d985850f660444699831d1a72431434d97612e7b001c123840b213e586e40790b1a1620b5a862c7b326e20444699831d1a7200a4b0d805f0db6431469d561b8896352c2b99479a69235129b8c021004603440aa80cf0afe351a94bc5710aea351c1458d448f67353c3cc8d4b0b06112a18ed3af06391ac62ba93711926146c3d9869d1a990c7608a8113004e3084155831d1a8a1aae35586b10e8d0c7608a8113004e0aac0888d33000e0c7496192970406160c6a552c382aa4ace2bc8d46a52f3084354933b1926353c2ba869b00fe4a5a18ecc21022a044c01382ab0d52353c0108023019e0c74649937101e6351a18ec0210046033c0688c21022a044c01382ab0d52353c2ba869b022234cc03f8007063a4a5ebad87b2863b008401180cf040607dc6a58d35254a4acc7914007804e3084189831d252e353ca3c82ab000e34c408981150d51001e18992971a9e009c18e947905561bec9618d4501fa001c32bc023097e5d8a003c3130042008c94b8d4f004e0c74a3c82ab0df6033c6a6869b2586351405b80a90052006c3fa9023108a1f04a62851909fa459400384a91a9601bc6a18657192614fc27282b1270d53166a380f31926148403a5479863a54c469e83192ed94b0e18e92c3252e353a961c0292ea54a5e18e831b2ecd1aa6354961a8643195c6a5431d9a720c7469d8325064149be2c28d4ea2530c946a780230afe44a21c2c16d1a690aa61c282a92989427619285f30d4642728f2c20500ba05543dd800b0fa60c8c18c97671a7144ae34d86af10b23512883c0351b9b0ab469b48179a72090c6a281d71026205c8419023108a441c6e68d4b0bd617ccb9e4dcd9b9a351c895948b0cbe34d2883c575064a1a8c02f948b1a6a140427f800f0026441c6a58dcd1a8e055428b87db2e863522883c4bf1a6205cc6a4851d1a993d0640b9093108a1eec27e800700e537362be844b8046195214dcdcd1a61008e0118d45019612cc282415581be038c0aa41058a1e4682011c1051a8e008c698820d1a6a086c14cc65d1a95008e0828d470ada008c69c81f5089634d407182990be6352c10e82171a8234cc94b8323076601fc8504299820a351c2258d3501c615b40118d3900be07d414d8d41042a34cc03f8f4105321f5c859973f09fd0a660118d39062e34f40828d47089634d42b680e321e20a627a0c0232dba34e214dc1051a8e112c69a856d01c6008c69c83232dba0a6a225c1051a8e15b40118d392916082c108820f192634cc6a58d4101be17cc8834105820a34f42258299a8f2324a082c0cb017a16ac38080231a72112c6498d4d21c634dc121833d0586522c69a80e1062e017c0fa80cb017a06240b88d491a623d044138eff1a82085410e8d331a9601fc2f687d7020a0a6414a8d450d3649f27a0c0231a720c5c0658811052a1a6c35084958a163512225cd4d004634e422580db1a6a0834105820f1a6234cc6a083b32eca3d043f99023000a420c3e0976f0d365ad2225c44b004634e40fa901f1a8a1a8429096970646350424a908900e93a0e38b85aa8c9319ec36d86b4889702ac2258d4b0ae65d32225c0231a7207d410d821d1a6242b46a04299816e008c69c86a10ae60a646a5821b043a34c41d98d4080475d9c011834581c203740aacd352916324a011cd3f056e0abc6498d4d1a6e47943e18829004635040aa8d31041a34d423a8cd1290234ec190c6db1a9d055669f82b70046350418c8c9323ca1f0c4148d4d2ed6352c3df805b24de0abc69b92c30fee1fac190975f1a9e34d4105844b252e0d1425f82ed1a8a3fcc69d4023a5861fac93781f50432085424a8d31252e351419081551a9e008c741444b83ea0834105820f2eca34c469992971a82112c222815500fe068432487d6892b07d410c8215043a34c494b84951a954b0e3dd91e52585520618d9480a3cb3534bb380cb01ba479403a8d430a425dc68bd8d44a4df) (ReplayFast.packedGroup 6 0x448c2c08d45256605543ec8dcc8d671acc42c47d98536324c29080350ad6001c011806f0f76160c41d8d4b09fe4594ba295da8d671bbc6a7829b1926008c19280a9224e033c69d857d213e424c3dd86b31a8a15d43d946b38536324c94386b281530c9414d8c930ad602a43d985811a891ece29087ac81530a6c64980a900e51bbe011832f0b0a033a359c29b1099195e18d87d6853751fc87186b31a9e018c14d8d4701e6008c32b857b019e34dc8588d4d0e0a0c4c1a2948b1a6a1a7c1218295205e204417688271a763bfc1998d408d67018c14d8d4701e6008c32b857b019e0d1419e948b1a6a0cd419d8d4108ea438c40c41d783ae06da32bc29b1a8e03cca458d3500c6008c6a286570d66353c2bf80cf06720cd419d8d391a76350484f8811104e3344bab46b3a1c634dc99d88168caf03cc6a6806300461a8434e8d391a9e0ce4866429ba1620a6c18b83451a9a522c69a81f9203e35142b685191c9513f62b6850f22d10e163848d4c83af10248f34187a12620ec0eb8015250902ae6988205109502a606d838480e70d1469e81551a8e008c035857d10be351406d8d351a6201cc2f78d49030e34fa039cd31068a34f40aa8d47004601ac2be885f1a8a148405580a7015201cc6a5913b00ce34e43509755108613f2039cd31068a34f40aa8d47004601ac2be885f1a8a148405580030d66459403386a11a71000e2908841108a408c3e284bf000601ca2becc93068a34f4055832f06560ca46a78d391a761a7c84f857d1a8a14847a0457d9926036c69a816d1a620d1469e832b1a720cb46a083b3065e353c34f83291a76427c84987bb1026408c0aa8d47014e054c00180730a5a46246a145018a424a12225d0ad1a71091e2b5844a800f3b6c6a282471a66001c2b98ead1a950c862c5881e863b160c80b4007800e352c1238d3300462182010c57d1981001e0108d39000e0d14bb34007848e34cc1908501075e47cc69d8081063a34c41038edb1a8a17cc00380fd214914060108d3906420cdc18e8d31040e3b6c6a285f3048e34cc08c8117000e03f40138c2122e21fd442287d9217a02040078d3b0a021a6c15586dd07a21d1a190c0211a720c841a28d3d06561f62190cd411db6351407e831d1a620c8410385f3000e42f43ee881a8643008469c831d1a62081c76d8d450be6001c1d795311a7a34fc1a282b7055e0c846498d37006a01bc3e28f4520ea211434d8e3486430adc6a68521192500860108d350dde34f476d8d450ff2353c351831d1a62001c69f832101b61eca190c2070be60c82010c7f91a9e1bbc69e8021065a1e646a04021848e34cc010865702aa46a46a347f98dde34f418e8d31040e3b6c6a285f3000e03f41979371214a1f7604097608f670afc64946ef868a195e18e8d31040e3b6c6a285f3000e5b74190d1f126da1402123c321048e353c32b8d39063a34c40ff807f1db6351400380fd0042008c19793710dde033c07c8d470ada34fcaf390a11a960ebc1d9915f1a811bbe123926e86430c7469886571a721bbc1d98d41075e34f419082471a9e065c014801b0042008c36d84712a1623c2377cd3d0642195c69c8edb1a8a0c74698802100461bbc6a087b30ad615b488880cf254a324c42d8d348f6734f41a291968ddf0c841a286571a72465c76d8d45063a34c401080230ad615b40678d4701e64a946498def1a690c861a282471a9e195c69c831d1a6207fc76d8d45000e03f401180cd06760cd46a08d3b0766102c3779197034215cc30a8320848f195c69c831d1a6207fc76d8d45000e1a8c2ba87b3048e34f41a287dd076644e46a042478f66033476d8d450cae34e418e8d3103fe03f40118329065a34ec6a0824708160ecc84e8efd1a96203c3fc91cf03411ece3ec8edb1a8a15d432b8d39063a34c40ff807f00ba001c3ed9083205234f43d981d71062324a814c31d1a62195c69c8d3f1db635142ba81ff000e01fc02e87db21061a8c15c934f1a6d1f7676d8d450aea0c7469881ff000e01fc32b8d390d46428a3ecc0210d67008c06881550d634acc06746578046195c0688155068a351c69e85792245195e0cb86570d620c7469881ff00fe3b6c6a280070d66353c69f82b71a9a324c34e910e8d6701fc18e8d3103fe001c02e81970cae1ac43ec902301fa009c19c82ab075e054a358cedb1a8a0c740108027004615ac2ba85731a9e352c19c82ab019e0e1c08d85c32051195e0cb831d1db61acc3588d47032e442c19b9249063a34c476d8d4501fa0084011857f1a9a033ca6287bb0fd6195a358c2a72a6234f40cb910b066e492434d831d1a6207fc03f8edb1a8a0174003856d0d621f6c3ee8d4f105221146a685190e1245941a58d4b08e63a02924cedb063a4dc4359510ba21635328cbc31d1a6201fc0ff80fd000e4282885c1971db6351418e802100461acc19c91970ad615b40678d47254a03e4079910b1a69465e18e8edb032e1acc19c93710d360c7469881ff00fe3b6c6a280071a7e0adc8878c928d67031ca4186b30e82046a89cc32d066634f469d8345249142c699d8d388b3b05542ce85492669406e20f8d3a9e8b001c7ef8d3b010241d276dc581232d39fe7a290a29c6f14cc6a64859aa6234e240dc7991a9d1bbe3fd8811048e1b4e1d98292863b00a43698d4f0dde51e418e86d31a9e)) (q (ReplayFast.packedGroup 6 0xf141dd96ff19da1a6c96e40a980020c5c15c8d3c80db000400180f51a7a0c646a083151a760c6c6a783171a7202dc0558d310536324c0078d4500da1eecbae85f30642352a036c00301ea34f40078d4500020c5c69c96851a45003e00083191a820c5469d831b1a9e0c5c69c83c11fe5000600081552e99002e35792ae800b0df4b474001815634c400580a9001602ac69882071a96003c0028d39000201b405a83cd02a6351400192a50536324c79183211a9d054e0558d31040e352c0ff8d33184249f431286aa816b000c00581750f76430c0558d3103fe34cc00780051a7200040368d3d01a202fc14d8c93000e008c0a98d3b016a348a0a9d2b9047649e205ac24521d1002e00780051a72000400180d10536470c6494001815634c400180d1017e0a6c649800700463084040807f015a00040058d3b1a6644b4129841f25721eec93b81bf0fd618840a98d1309024612002c00f015634c400180d10536324c02d80b508e600143dd87c102da201469a81f91c4e1f4c03f81ce800b000c068829b192644b40ba8001000905b62428d3e816b02d469e800f015634c400180bf0536324c011816d000a07fc10381f91a66352c69a92a502ea1eec3e290931092061c6a291211a9e3a041d7846d20fe406a0c3c003015634c40fc8d35254a081c6a581ff1a66061c1c2859c830f000c0558d3103f234d495282071a960a6c6498527231a350a0bac003015634c40fc8d35254a081c6a580d10536324c89880751a864ec48c68d44800b02d469e80ab1a62000c06880c10536324c02d87d30fae426c89787bb1022001403a829509ea1a6c24a416d815634c400180d10536324c040807f015a34ec6998863211502d600780ab1a62000c068829b192603d469a81f9211634fc1d7848300da020403f91c880db02ac698800301ea34d40fc80f91a8e0344060829b1926016c3e9909b0f7600dc03a8d430a365dc2007c0ab1a62000c068829b19263504102844b2ece000c068829b192602ac6988d41040a112c0558d311a82081414d8c9300b6000c068800f0fa61eec0368d43016a00bc01a8d370496000c05d80072be902d60558d311a82081414d8c9300b6000c068800f213501b614d8c93006e01b2007cd41015634c4000800d001e34dc03687bb21261b4c80e8d3880db000c068829b225a324a007c33d0536097c16280031a8202d40368d35254a020469d8fdf0536324c007800b015634c4102800301a244240c387bb0f8620ec414912b1a9e1134818406d8536324c03f8d33001600040558d3100060344003806d221207043dd85670fd6352c320885c816b02ac6988d41040a000c06880bb0536324c00383af016a34e40b68081001634ec12981751a8659c469b818782a64224884417582da002c00083af015634c4102800301a20a6c64981751a7a03e46a3852725a201ba0bac16d00fe34cc00583af015634c410280030536324c003802302ea4a9469a847502a643943f981c1105e075a0bac3af015634c49bc829b19261eecb71416d875e02ac69882050006034414d8c9300b61f4c3eb87bb0ffe1fbc0ba816d2dc6350a0bac0ab1a62081400180d10536324c02d80070046351c95280f91a6a34f484a847523c634ccba88e2682db02ac69882050536324c00180d10176001c6108d3f077a0f2407d8d37006a38dc83a40fb84964a3205ac0ab1a623504102800301a20a6c8568c928157001c01181632e8e02ac6a296dd016a34f418b829b192602ac6a280070046058c0c6800301a23c243d640b5800e008c0b180b5218a350205ac0ab1a8a001c0118163031a0ebc05a8d392dba000c068829b19260c8c07a8d3503f603e46a3851b1cfd02d60038023275e058a055c175000e008c0b1818d075e000c06880c10536324c61080ab1a8e4a9407c8d35032a34f41e383c307960efc69c8d412a8e0c5c0fd869b233902ae6a480070046058c0c683af00060344060829b1926308429880ab1a7a03d469a819505660f0c1e583bf1a723504aa3832303f61a6c73f40ab85361634001833d02da03ea054c1f91a69000eba68003016a02aa001c29b1926000c1a280a91a720c5cb6e87b31a9902ae00180a91a720c5c14d8c93068a02ac34d8d4d0f6605562b982471a9502ae00180a91a720c5c14d8c93068a016c0558d4f0d4615d427590808157000c0548d390536324c1a28d4d0d42148436d8d3b10a2427a054c0a9066234ec19c8d4f00060d146a68705203a42e469b40a980ce008c35880670006008c6a680cf0b023514323926e8007000c69e40738aae169a001cd4d10b2000c011869f0d42353c6a2832f22c5000e14d8c930152019403380691a6201cc69c8d450a42000c05588cf0766350469f82b91a6e090c01a806f0f7620ec8498187052a353c05b915f22ca352a055c0a90536324c0348d450a42019c69c806500e60ebc0558d37057234fa001c29b192602a40348d450a42019c69c806500e633ac00183af0ed60f7415c8d3701575bfc01a9086800734fc05480ab00d2019c35b829b1926351429080651a62457c6a5857300064592055c29b1926019c69c806500e6350419180aa81531bbc6a7829b1926008c35981551a721adc0549127019e34ec2be832d0102427c6a0881121261eec03a829b192614b46a1918d2ed2409c6a541558046) (q (ReplayFast.packedGroup 6 0x36c8964d8d810201f46c650e385c2597a1dec7450b7a16fcab483bca19b17ac2f68e14a18f1cfc3a186b4a18b1e3cb9a50b9859a4f62858c585268542b61c3913ea15710fc21b898b086226149af89aca1531d6ca6d480d842e06ea045c08b21522032761c6cf1d85427e31d9360a13b16142a34a2d833243424bdc2cd2d9525ae516896b024a2a3a4b6c96d12f53ac6136827b005925b6224845312d93a2e26285930c12175433481c90aa93a1e7458e870e0a3ac2745c7090e063a2a522c9670456291284dc22b25b10c7e191831f1dbd42568ad89c0a1173f7c15583392cbd42260e191bc8fe31124867440da2ea103476487f1213d421e08b81bca103114c86d507f88a6411a2fbc5b90bed192e2dc97368bef192c2fb507d97ce2b64229941c826704cc0a1802c9a9303dc6a4506b83ee587a424c4011091414610e974e99bf146466f47e181da1f82820c43926dd3bfe3a08efe84d703e41354d4d8f4a3532420c7a7108121460318850820b15b408240a981f202a2818c6332ae540a61fd971a97b72f6cb6c41eb86c207aa811c0312d6540762f59350a037070cb31501780ce5992417c3eb2cf9074e0e9882e9fe701f4b4f4fa9842641f27a2c0ed2dd53d0603196408ca7160c3294f378866583a791c3872ba13c662b8955e9e131d9c35a4eff8b82580a77ec63527ed3b66318943a971319045c44df79db20b2268fd3411a3e37da02cc0e900b13b6e02890509d9307fcb564d118fde2044ad391d299c70bbcb574aa780ba08143ed40d7809e12b42af84e480e715e4039408781ae4a0c04345318e7a338a1e4c3c9154e147c28b85111a210f261e485310a56148c68d45319f5214c468743c987923eaa763d1d719b13b0e3b88725264934f669e84128dcb0cfc372870c9d070cf49ea4e7f88424ffca854d45ac8a35143774e4b8c825c8a71bc767270e0abc9ac4e3587e650da713c43f0bbd216e21c885a9bdf4ccc8cd85e29b9b0474aab4d9988924fc26bfc7670ce64e1ca8494f09a9f1b8c3854d4d8ece41026a5c215037535262bf816c87930f247db4815886e0d64a0543cb886e1e9c1e5480f9a6e3f7c21147b580fa016c069938084d715fc74142698486017c179803b00fa203c13587c90f6a1ebc40a837704d10f9e1f396930282416a17dc08505f5351e2198631035a548a6a2c57f086e51d491780f702d920663ca878d07fa20626a1c3350dfd0f1e37183c69a835b3c3914d3f8c66178269ec081218d34ee173825c88173b7c2058ee29a730b0469bc337055534d6156871c9a67572c0c54d318386198a691c5970e2132f611e8cbc9a3b196c23c4d1393a6286ca308a188fa300f426687d1011133b6b7d868c99a319ac39286ada5c61b7a354c4c90ba905d60ba86b484ab0a9c35686a904aa0e32478c52511e12de65bc8b85098e2eb265ec365094932862b690f099271c543cb4c218f465cd2602c6032e7101a603495d697d3020c1778ebe949312dc28248f18a961a245ba48cf804e00aca90923709cd218e52888619492132c525485f80a6465242ec0e90145216e1f592da90b30fdcafc485181de4c7a246c101091921360f7804b03d9212e028804d03e1212611e906a908710c417097151bf2500a420c4372d7d20c608581b8905f042c10581b89037012c04f4819aa660e9a40bd10d1541204e1878585268901b60368cbd100a1b3c3648c04900b32f46048685197a562a3ffc60327151fe601e80d5038a4a740ce47f385c210c418747dda41601548dc4005828e00123ecc27b27951f16717900526ad1ece0af8383272d1eb6378964a8ddf1e9c1b087228da71bd48cf43ab887656fc1d546b389b60ec2358c43523fd195e3c685688c8f0dec1f381410751189621f81ec8b3b014402381908afb10ec13c91be800b0a1400244a19456165c50544958b064ac205ac0b51b3235fc1768d90890b19045f44483885a127a225c6e329e90f2e1b0849c87932a9c2938d1c878f1afc38540fb80ce03ea1e2c74f2c790f061c1829a877f1b84b2f43bd887a48621ddc7e302550e162fd9216853710cc14d434586e2506c9054331886655ea190c3b70bda411a18ac4bd28290a6e91d82999b2e544214ac6cf0d21091e0a694a10009075e05d96712a310636076809c830f10cc3a691cc82eb1d0c39d83d882db0cec95a415581c2195a0a9c1c9215503461d98e770fe25ad205bc439094102d605a8f1905e23b2205ac2f305de3b0a059c78d1d8d02ae10a961281530cbc38b836c80db328479b8ca31749008e02795f4801f161437f40078866025cb0740038abe4b3a000c0a91a7254c400183af015234e40008d3d06360c540078d4f1a763f7c3569356800702a469c80ab1a620a6c649806d0002000c0688007004602cc69e83150632003c69d8d411a8a3534129852100ea02d43dd91611a6502ce0548d39000202ac6988003016634ecb938dcc816702cc6a080a91a7202ac698829b192601b400180d1000e008c12980b51a66441c8a440b3800603e46a380a91a7202ac698829b1926000405b80b301a2441c89687bb23ca4de205ac41f257249dc0df86311a2502a669f8001064635041928d4f000602ec8948d47062e34f40368d350152457c14c40a98002353414d8c93000603440548d3722121eec84983231a8202dc0608c21075e) (ReplayFast.packedGroup 6 0x4004907498d8996263294bd461155d4a1e1158998a50b241404d9263194e46a40f85283a0c62e2a90cd219170129263a7837b149149bea308ab2a4b357545855253832e0b3490146bd8cf61af2487c4390c6e243a924c26519d948ee58286cb1611487604d830ea4332e7c90c921d171548be55b86cb157148665cf92178c022e2a903c7030a9947fe26593a280c710c40314e818e860e0c74086dea3e325142a19758a3cf241421981ad0a8a54328f2c4df2662179a8f1c0a52616013434c4247ac0203ac1b640bb920a091c0a580bb0a7e351a8ecc43326b9474e5c3957d173d45a648285450059453e2199252a29740043a34ba19742214c5bb5001920a452a7f0c1311e832414ac24ef9920a09bcab4868122c53a9e11f8cd89c57023c8974e198352442a70bc9051c0648ec16e85c09c2b58540f94e0f89a634fa6dac905028e571a6d8c7a5086a54cc1d24d7b895213322ccc599211d349e3208f789a3f18b492c4cdf8f1a1c82664c4332731331630a8546997b0a049054cad9f4e3be43508f98993b1114af98fe0963710fc1844b138dc254ba4efd1691c31252e21f9206927312f48dc4929827a57e2489d65d1c1d235e0a5843d2d7a231e3a283a68ecb5a6c70a46438be638aa061d1691c2d02ee0d6914f247d019e173842880cb014ca9b406385c248fc21387430706087489e920e803310043a685c7086a24a4358806304fe416c89687450e7e1d0c1c0825f0bf6184400c95691e82407c03280670176030cb29818b013a47641108765118e244c4a589390cd2198c348850f0a4e190c31e8cc5195a347c64e48c780ce1d943b887570eb2231a3b2c2c90d720d9c036401980c6184400c89290e8a100421a905b23c640c44ef88d716261d9458d86cb0da22acc659d08117152c6e58d8ae321022fc258dc6cf156e2c3e8408b8e8ecb277c200843523c6416c031861112521d1481888d71626006458787650d9a2bac8408bf88ecb018c3088ab917221d9458d4b1380c6100421a905b208a0d9c9179475046a0614b4882c8961f0064200912d00c61844358827f12521d1481891f11965277e200912d0d6209fc4948745206247c4031861104be10d482d801913be2c4c5878cb397822fcc5138b9f1376534c25e85e70c5a59445ff4b0f92521d1481886b104fe100489691f100c6184421a905b19662c6c4d68a1b17222c3c5dc4cb393ae2b0c4bc8b0f15712c6e725801896271c943468ae50eca2fca4efc6b104fe100489689290e8a40c48f8843520b6277c3ab875915a22abc55e89d312e22c3e2c98cc893bf52d40314981880232f246bc06d23a60d9cab28185059100960128d272c9a3ee2031c14507ee235c03180650321235e0a286b112521d142f2838123c659c237bc0cd08e101a619d8470803324a439f8ea707021d140a286b107ee411400c85e72d7a0ec431681bd225a0a0413f80a500d22ca45858b15130a2c7c59389e1098e164c31e80851b6236d400090011abd01a60a286b105020fdc49487450032179c31685e50bf60ec4822843504be01a437b88d7160a2c04365863d1612198c473c2212ac9235e3678fdd16351bde822825f0e8a05141d885e50bf60a0437b87450bca17ec6bd8b0080d32c0c59086cf00d11bde0348d7b163501a66bd91e5161d00966598cdf1a4100661fb8145225a0514358805507ee4114494838123c6009437b802d003201a237bc1450d62015425e89290e8a0fdc822903109ae2c4c8f889df160a164c93a8980804b05143588055097a0fdc82289290e7e3a9c1c0874523c600944f088e7005a2c2c81891f1162a534c4c24025828a1ac402a83f7208a24a41c091e323ce01a40128605160101a646b802c804b0fdc8228145086a1ac482d892923ce0154034825f004a2a2c3ac95610ee22c24360956528ea2c1c11e94830dee05b28f8c435028a0fdc82d86352a4608e40f98d33a4fe34ca8f3c4bd04be0a528f2c4c70529478e1bf8928a3af18d42f451d3855602fc0668339065658428e7c7a30c2224fa8e6c67904961a527a5c7030e123d2a8e4c78f03d9297659686cd1615218e4318a67098a29728e1c74d22b2323a05cc571017146b631f8bfe9d6f3adc32f8fca9af30bb46bc4ccf8a26333a8cfcfb51f7a143c7e3519d9f763f1428c8fcc9d0b039474250af80fe42ba8cdc6230b0657aa742c0e31d09465e21884229aeb03640718d74a30b3fa42f35171899615528b4d1690be617b47c951699f2a17bc7d051658376046a8b0d16107cd458e3a385c18b86170401651618972581a1a4c4750691457e1fb849aa03303d4244836c8bb3176480c515b8b0a483a8a7c5452a153fb67f68bf90bfa2f92413c4f51ac120961d98825063234444135149818202f432a513b8d060b7c36f51399fbe1b7a898c06f204600cc000512f88620b84186512d88764c02895c5c3023532ee03f914e977b085420e8cba97572ddc5d584c9177944a605e80cb0b5544863a691aca22310b4211510fa21e3abc32c8eb4808b018c02296c6a21f196c75a510b825e07a2878c04909d13fd60cb817700c605ac2a290f10e823fd2878d0f122130cccb865107a08e56a27fac7430d063fd2878c0ef041e018c2a180ce9feb046c03c802c9f9315c47fa4f439f921c147a150e9945228ac35f8a26841b08340b150e58066)))) (q (q (ReplayFast.packedGroup 6 0x17d25dfc4c5177d1be62349589046a11c437c924caa3b05ec0c0849ea77f03041b65397865e0b0a909c11507b544ae026805103e539be98f81f2879b19cc9ac84ab29e105d61e686d10d8a484c0ba8e6f097a137c26c84d725a258a45bb9397027e482ca568eb3260205742fd912b17124baa9cbc6d10d8a265433a920b235e097c4fe92750e120bea737d1b902e90f361e68e6f0d924de2737c3cd02ea46e49098e7d295a39bc9cb4dd38c6a238c34c81371ba5484e90993bf0da21b140ba94371705522e32092eaa4274efca4587530da21b149098b8caa1b2e243cd53bf879a522c9df8be10d922e129dfc3cd277e48c2a45c175286f46e433a876b054e4d6425596209d6752b4141802c8cf3117c1eb44878cee19e409c447f88fe121a737c67309be522a6e9ce7d0e961a4c3a0873b286d37166e28e6f038a3aca417c6f32685175e0af846507ad11861f5846102be0f5a1e6c175295a54343b780c507de0f342eb8e7d25ee3fa409992d1005a057408d921b031e064403d91508baf1dbca8e43cd87de1d2c3d3882f06ce493439195c11ba603cc1648675237257dc1e683d10bae1d1a830d5fd20c154c6a17830caa3f00b4912951b89aa1a4aa86c1750ede52d4a8e482f8f4e0d9c417924ca96b39f426c88e30d2619e409953af8b42167c06752838182032c11f521786ba1d520bac1750d924ebc9414fc39f8633220bad3af02ea485aa49c35d05c24c3a9d7c1750d821b3c9d75119885a1164ab748498872524a417cdd30e46117c41783eb0afe033c42480f32231374e1b3882f07d6126ca5a96d30672374aa5ad4b5266a126aa85c16507ad542611984390c62069c42680a12d55534e3d3871ca98b169488b80f9093552d63d39631093952c63a685bb0e8d522e3a68fe926b5450e2318465019d0536a3c91428273053409c54818c6652042f185e109a604caa40c6330b7a3fa409984db0bd151fe10a80cea8f35ae42f1545f8f1a1c72a1bcedb0bcd4fbe02a951e82eb05d466bc2a70ed6335a9e5c21d019d48ee12f956aa423042c0de4fc3a4223f0a0bad23b0d821b2c0ba9397a0c62fd20bad23b0d961b3c1538b8f07de05d29bad06314e54b668318b56827304e4016448388b2120a963c3872bb944ae0d5912a82eb1daca0e93750dc2110c0ba529d88b20fa4a1b5285853e09bc163525984fe191a91dc76f00da0a9c3b5867b0d6a1b8491d86d126ea2e2a91dc76b0cf60a9c35a86e126ea2fc2917c34121cd485e8318bee9fb310c4a584d77a0de4a0c365937893f318fc6bb89f89c9754ec5b74b038b2e49d2576d1a32675276e31b928492fb0df4002923f03524a724adc4532c6910361db8b0b15721d7c7258b90876f48bc4be8aed076e10344ad89db22ea28b400c8a4f288e10046a289f893b7114c9f791751725256e5828019146e511c4ed8841086e2c0c86a86018eb2536a206d22f258e25f457683b7132600644b184011a8a511c4ad43b795da3f6492c921706f2114c3ac83b706422df21dbc60106f2114c3ac83b7076a13c42064fd99fd62bb6917897d15662a2c91d8019145e10046a293ca92fb4b1c2fa9397246225f47ec875925b2196c3cf497d95da412c4be53978bea25bc8258a9aa42f485c5c0538d8c764e32963d2c7140648ba963c5f5258e4e5c3ac8feb0bf604fc92e943b8f3e2e2631f8b88a72f4b1c8ac8feaa70310fc04d863703dd4b1e2fa941d155d48ee55692c7155d45d622990470c7645d40cb8944877b0ef42f14e159c2a026c9c0522fa45e2e9455c8b0b2bbe0b3497086e10dc65b2c5d1522fa72e48ec3a9922f08a601b4a0dc79d0dc225ecaef54158dc20b3436f522fa45e2acaa05c6fb0dfa033aa01c06d1ead17d62fa8a9b0bea114c57653478b024d1a9ffc21512894fde2dd862d2ad94f56529944713f94f2e71889cea1ab110c86a53c3a1922c2a9d8d11f15354ebe8318b8ca2cb05748b253a38562062a9ccd44713ed00660a28018a72f5a8c3b9538b869a0d6c067500d817e40321afc1a506bd4e0631a925d0bc616fcad75371803a0ba270ac63524ba178c2f485bf0b7a13949b8804f1c293a0e7418ca6a6f3418c5c7537180ca139290ec43f243948ee91d8b0a96e72dcc5c9513786ca44da8c2c0eb014524164829184a52324149485163920a458a2e0c9050b81458648291609db7241476d43bd920a0ef2758c9051d6104ce48281329a9324146a443e7920a0f9a6a0c9051a8139fe4828e7e9a8b24146a25135920a44d21d5c905075512564828494919f24144674933920a24ca369c9050da5001e4828006a14f24148534023920a008a946c90525194dbe482967082db24140b6536d920a5c629adc9052b754d464829716a44b24149125137920a44da9a7c9052d414cee482951a86bf24141af5335920a58e282ec90520b946a648291a8a6672414b495331920a58da992c9052cf13cde4828f36a63f24149e14f17920a3c5a985c9052be9468e48291a2a6032414ad852dd920a56fa968c90526b54b0e4829568a5732414a8552b5920a543291bc905246d450e48291429dfb241477e52b3920a4c7a893c905224d4a6648292989e2b241478a4351920a0d428f6c90523d90d5e482835684ef241413b40cf920a033a016c90500593fa64828fe8a5630df41fd8934a54b252ca2f9262a53b) (q (ReplayFast.packedGroup 6 0x4ef49d0404590be011428a85271f21217e7c38d010a363e1237ccd61192a14546af80010df207146e846f99bb214546ed45a7a4fa00920a5c5a702961382358cba50b2e2dea2d3c6350c6e1382022cd030a1e341200cc019008904e6add84ad0271122eb3f8546886b583c66d43f587a20b221f1cfe91a7d04e696e81388213231c2f34069918e1792022c4350e9e0fd4084806907c64be481083ad0e7e1d0c1bf8177008a5594aee960302fe122c80f84ad0a7a150434c85a7081a01b48ac919e891704241fa843500d20eb43a792f90e861cfc0bf960307c640840bb95dd2aca0dfc022901f095a14f42a085450d32169c20686b109365d648ac848a8d630ad4675448ba33a55348cf86cd0da246b2034c10905020ac415d8047086a580c034861322b2122c35885a309c2407c7a084a70a8a2e243268f471f8a3ecc7858fcd1f761c24350856d16f24ea2358c435008e140e29e8f40891710d41fa960322b2184c0348281008e3d0429e85a309c2407cb0943f98c9a3de211ac2350d3e1a847b742359dce1a74778410987ea10d408483e3206a40841bf82350f4e0d9c37c8d38846b1ac408483e3206a4b741bf838107ea408411a930b07f21034309961b07a7407c1e44235a6161a62084c43502121e9cac48981046a1b4c926410984de1ac41fa843502120b24245861322b20f4c8af823d046a3d0401485031bee3f7c19c8db08a070a942a080ce87a710d41fa826f09160a04b9d83d289171e941f68cef1a35042614086b107ea10d41568f492876042411a848922b23f1c1ce816510be244c7a0961b091635dc55c448b86ca2154281958d00da34aa084d43b1e920ab414083f52c9206541ce81090916456442f8cd924fe44a466e840d203e215242fc28121be0f4e0368fb482130fd4a1d8195073a1d3c1409649086a127cad383d310be09bc3588109149204747a49159273e3ed40ba951aa877184c7a4c6b107ea10d43d292e90f121cfc7a083a72a3a3d24a1d407581be01d2a1dc4430ea250ea7a4c4350d623d04b0d83f519de3d24ac68ce6ac3714f42d1543b8a8a50eab09cf711ed2143c7af55998b362f1cacc8be4ac23151431c560f9dce146c7745607801e1b7a7bccb891ef139860078db1a0021b7a1fcc3f91b61352602984e687ef0c0c214406987ee1e9c21a82bb1cc2129424e905b2bf208d46a480690e3d35266a4924c9f8f416c7e3560387ee10d43c492e902fe1cfc6df4fc7ac7606427dac3f51ef534ae7da8d2b273e149c7198fc6a2bf0fdc8af86132b4d57d63a7837d22c5140e1a982ad019e140c35b826b10a9437e3b590deabbb02fc05e80f108e2457a524c37b0e9e292425b8250aa3745645c8905f170d346e1648d370939009668d80249a7334e424e53a19e7a4e827a4d51b1e9214cc2928cf29e9333f42938f6299cf339caee426989b2168a121c24304d25bc27a1cf431f9e3d243838fc6abcf17cc7b755dd99fa3dd428d8f6c827304e41d34cf999f23d7aaedc593178d2e5e5848ab712b62e5aaebd0db171d42ee06690ba8def087437b9758abab3dbc77886a11f0539860bb8e6099f333e428a8f68aba3339c699551b9eea33dc2968f5ca64f1324955d2ab0d150ffe3b383fea6434c9c3b850898fe24224816528584be4c82927c4bd0aa916663098eea84ef051413b44c389861662243c3fb249d09de26c84871f9209dc1d84b4196922d4c59a952b168149060428da29d074c2c6534cb19d06252a195c32b0555178626c8698890f49042438cb0896b142425a85e09fc30df47f041af871606ba91bc3e525090ede3b783b68bef1d742fb4ce381a6338a056c0af0159328606d8ca0a29f40c491b4019886a00622ecc631229d12be25785d8a0330cb480c50318cee546a7e4c5bd20610c863ae83209027204c36f4e7f880e063a20cc4191cfd2fa618d8fc88f9b08043e648cf867a2fa20acc01d119d02b60568158ab8b14ccb7a4a0d941a5712699cf631eda143c7ba499f8c16267a00cc3f51a66006288ac09322295736152834d05851be61fd84350df251d2ae3c7450b7e16f496183a8961b13242638b0cab7f059c16055bb84fe014c1d646b38e8a40c43594f4b82724b0c1d646b386fe04e435992dc9e830fec96e8f409c3308e470c4f439e963d0aac2d5852461542605e95089e834ccc0138f40ab631e3c1845273860e49caad3c1930212573a7f0c3fb085e3f84afc46b184fe050435855858c165612ac5c11d1a3d56163028ac4aafb181456a4109832a04240c94ac982ea2b2c3658ac8a27b085489e557b834a0b9406747d9887e02543ec5531811a1f620f5c4372a6207aaab9d0631541121631f8484aadf536c56754d38d8227321dec36705960b243db833929a5052e0a583bc9523181454851cb828e09fc137945e828f10f48e583ad028e4b72a2fc43d1b6a4b741d34aed885a2bb2518d0631461128ea2f84a30e46352425249d3a0c6274a54bca9704f20d747ef83fb058555a668e92309ba713646e95561aa620c22aafc175156a1b1455b55578dc24932545d0c9151509de2df8276aa8f10046974d1da6c2113468e553ba0c62b52699c281140d34be31a8439027e08e40f98d3303d9346eb988d2f1a1e149468d418181da3d1404f85e7030234fa673d5cd19ee14847b341af835e339aa9bc4431e6e) (ReplayFast.packedGroup 6 0x19f4aa1904509c257e408e861310be231c8ac8b3d8baa4b5c2a28b7295e31db425b48c797062e1c5c09453155919f68108fe1208a006430986f109661adca2182b120c257f466c4639808a4ac4810825f1fc200acafc9543208a0df400c867d101e18e493e85a309c204745d5817f1a7e333c4638b3d15e22de48da8ba096f32de426592330d7e2ed2578caf10d21333e2d18ccf0b4618248cf4d3f8b4613845038d33199f52cc663cccf1f5e14647d54bc38a4614447dc4bab89c242dc1648025140e2d0476380f519b12d062fd85d50ba216c45b884cb17152cf65a08b0da8de2e2a578cbc31d46132c5d548c7939e25bc55988c7198e2aaa503cb83170a2cc49dd8aac8cfb0114aa190452bf204747f0802b06fa0e9c3a7867d0c721d9c80a84e10b4657d43a384b70bf605fc01285af1712174472586608c7301147f08545008a411400c87a90e9e18e43cb47858c263a9a1e2cd0b1f3e146c7cb4045874e140c1d3804504f21e1449a873f078a281c3c3893506fe44b413c817f06552a3e4ec83ad0bea27347e384c92629281e80f935691e312cca414785ae220c223b8c61322b21934af48fa0878b0e9c28183c48c1b27641d6860d0d511c666f68f4b17bd0f1602282791b520e9c0228f4104f2281c00c87a92c220f12358cb2918122d9cace8c068c1b569430683ad95e211242268a8e874f09fc95e43a58b4619345c48f9d208e231a195c2cb06560b1a128cb3d0be9011602280699a7e0eb40a08502808b1ac40228251203e0e942a2825f074e32e42d190152d2a01a4270801908d219343b888f107921e1ca06873f296636fc7d28177221d0e961d38045074a1cfc3c34045808a1ac63c283ad074a04c40a0837f005901161d382512d2a01a427080190e9e00a400f8981014a168c3588719203e151412f85a308d206f43b888f1008a05fc0c28173056235bc9cd876512e923c65c48ab326c22cd23b8cf3b0e4a4ea238cc681003211a43b385450ee219345cb8b89203e3e947ce86b90e120ab479c46b184a2007c1d3874f00d226041d6817f0d625a54270864d2d2a168c00c801f014a00a4015846905960cf4aff901f1b6201143708b9717121c3c3868ed71b5623c47c5425180d20e9cb4a80190bea276412890151619094600c83a72d2a17d403484e10e3209443c2c26f04fe4cca128c3ad074a04c40a0817f0e7e0dfc12890550a0a168c0124719874e01a43a787190f0a26063d196110f2d1e1612f80192d2a27642fa84e10b461dc44e6866d23591dc63408767203e009415886b88e330e9c00c96950bea01a427083ad074a05fc39f90550b46407c01246f99cce1b7a1d3c6f904fe140c3b880192b4a01a41d386f908d21e143b8801900d21be4140945109c20e9c78995a5081a09fc12f84690e9e49f47a080290a8a15040de863913021c646f69549008a369c4df818525811dc637c827f0a060e9c00c8f130df20a0403484690ee2486c3c2d45105021384789840d04fe1d3c93e8f410a8a150431c8719008a0aec38f86db281a2834a598f208e33169438c80bf00f637da3b8c753081a3f1c7328770874f00643c295a50df20a04206806908d234fc27085a3074e56647cd8f871bda4f3a3c2c0190df20a04206806908d21e1469f83a71493168c270860f1f123e6c9ca859b149134fe13f85028df31be41d2837f0e860eb40a0813100d21a5469f8e629e9713142648bc09cc70064ad2840d028204c423485030d624c2c4c08ded22b23e226f6c4c709922eba69fc0190d2a103423485030d62401498587530f0a183c7c987710a263e223c2c40d02133aa408446f9875a05042fd92310032569469f86b18a8a3d021d3c0690c2504e62cd86b082134e544ec4069803211a40a28a07074e09bc3a2873f070201a408495a51e963f242a29451210e57a43268e631bda36ac0e389ad27e226d2084c6110bc61e343c24069828a0e9c1c08a0704fe0a04137801908d21dbc9de908700d217ec206864d1bb63c4c2818139203e3d2ca2881090a821e3437c8fc513b24cb44e64fc59f8a44d4a0c818b20c20112a0cc07b2b813f1605e821f030a3f1237cc16f02e6058cafe86f880d304e403453bf8bf6376a9dec5451e95376e3a987710d9e376c4ec9066a7531e7c79d866d09093cee34682730f3e411c3ae875b15a53c867908f3b05de36b29d0c9d929a656926d4c35d2831272e3698db092b33a546d489cb12b14e7e3208bf6a7374b747ba92f98a1e3e3296ec5190a263e1a85bc0c91f6a37da59ec9d9161b27347e3866d0d1642dc2648b0d1576111459e51ad8d1a1b345bc868ea2bf27647e38690a06b03349df4fc7939a1b0c4ec4f139c5e1bc47894fc5808a15042d24fb5819202f41b64f79837221f237cc4690df225b40224d079a0e14547c94f4981920ba4717939a9e8f0db4b724f3d9cce0b025e1c691243e132c5e14f0b8a7a4b72139c2732a99376eaa686cb27d534feaf48d3e9bb30ba4b034dd1893a0ab41eb4d3faafe1e7a69cc2071cb134ae2ea8bd113462f64b288b189a37542c24d4cddaa2218aa64ad75909352efe2658be4850b1e3424c96aa84e7121435f93ea828f051c139828528bd2bf62658afd21a22aaa524cbbf17b928b651386cd1455128e3d384a2930326ec5ff8b29145a2b92463cab70b2e2aaa42fd39f1e7a))) (q (ReplayFast.packedGroup 6 0x64022842f081a0f7c14a807b02fe05dc0b3843b087a1ee403b811d074618340a081310f0a1524234878f24fa5d04524853f2002484447590a7043e18ec1d3871d0db6441c4ac43a794920ad438b83a704a256a42888764852b01141d183df052a52b4195429587be0064022842f087601dc1cd811d074618340a08469081a49f4ba0861305291836789920b0c191e164948045107e0f7c03d842f102e00641cd840d021213842348785126920fe022842f087601dc494881700320e6c206810909c211a4789883e925301141cd801900ee10bc234843b023a0e8c0a08c6d09c21034494817f00f63c4c3068935a4fa57b4524492987be011408e839b003210bc23484e1081a183441fc78524fa0a523c2c613073701dc1cd86b38c2244721cdc04500ee05141cd8795074a1e3c3a783df0eda571c35987470aae1b6438d43df808a01dc217843b1e250e6e03b8145102e01143ca843b087a10bc00c883f22ee5a74ae385e30c223c4c3b6878507364c2c1ef80491252062a1efd283103e0f7c4a2934292533d240b1483f828a0e9240bc2810d2a1d0c1d447858e9e4a341d44771931e26344c9460d9d520eb49d093212b49181e99c802c852b181c14a8d068c0f3e14680851f1f110e9e7c28f8f1daa369c72e8ef31d3a018441f43a5ab8e179a14ac52b0a22340a128cfa30a263e4a0c6c18d08a61134577418d951a112454e407784a2011403b827f050210ec21e842f00320a541d2818d0a7a139a0c6c25f031a0e9c29f8b971d462c1c55a895b1729063612f860724fa11a459e818d152e02fc07c80f31bed181e2fa89d9075a13248af43a5808a10bc03b826f04a20a543ca827f05020e8c12f80191fd224142f184bd074a184449443a58c22205a14ac281003210bc234878f07fe103429f829522b204246ed8770852b193480f8019085e0a04206879504fe09bc1d1825f08d224147f484bd0aae178c14a83a5277e57a21d2cf9d1f2a14647d2429593b20a54ad24251808a10ec03b82810b4609fc13783a304be006421784690f2a1e3c3038195120a094493e8b3d126a0e9c503878320221cf439d85fb1bb20e942e580c919ba065c57e4607850209fc13783a3003210bc23487950f1e0ffc2068607129e24140cad69d261504f694193b480ef04f41d4837f0e860114306843b087a10bc00c8f0b00ee1e140ca8dd90dbe580479e4785808a10f421d860d027a0ea478580770d6600643c783ff0f0901de3dc804900ee2a5a084c1092b4904f60a280450c1a10ec21e8131028204f43dc807b152e14f401694ad1a9104f6022860d027a00643ca842f087a10ec0a2814102622d0480082c11f6a58040b18dd9104e402c0c9802b1a925a543094b419fbe40046d88af18672581a09ec019008a10bc3c783ff028a11a48ac8613270e103408e813c952f1e54b4185688f0b184c54b878519b203d41654a979f6a0b2a413d4c106da03e42b446bd92da17d4034882713991836022860d0f1e1af4a9983a88d7b0064022860d2d2a1e3c1ff811d028a1af45038b4120212926a068a491f0e145c7c24a498a22148c7c846bd8c1a5a540a284e1008a10f400c842f08761e3c1ff86bd0b4611a480f8b3c8d7b25b42fa8069139a13d435e83a90e860dfc1c0901f1bb202fc064900d014606dc6b046bd828a2a3a306c60d07520e041bf873f0e8a0064022842f08d210ec3ca920b081a181c4a785e726160124195901f0d7a1bf4524494fa2b2184c4a74a498f2a179c98580490596402c7da898182c6062a303c40d2b4a01a43a986070bea535c4ec460da416047400c8045085e11a4206814522b2184c306894f89c2292438c8f88926b10342708b3c925311a4a0148f18b8218aa0cac67d118e3d1c19c82c0827b18347a94045808a24a409e414b819a4fb209ec0452396052c0ca813d0089235e7d38f990a42343209ec13d126a23c454b413d803e00a4015853d1b6215142a082e92bfe02fc05085a519be04f20a5c53d0295206633686a48297052c4c0804484f31a7c34e8ef48297052c02282790bf6253c3c342798b460654340814b2726011425688d70a8a09e481485a32006006401484692b96094459e8af1023a2064ad74b3d967a4b747c285251f212cf67cb92f91f3d09e680188d7003e00a40158019004a0cac13c90b715e206fc08e88192a452bc659e8a0682970114256868111ae5504309814a832b01140ca89818966472a2e5c5d50b96173a0cac195008a14f48e5413d827a56ba4a7c73f129d19f605f80c10dfd052e2d1814b0cf9251e34886b0902f4e8440b48c7865e0db240bc69113b1065602289470e7e065482a95ad027a40a48e5801f0052161440c952324fe205c37f80c90a8a06fa40bc02919d61514158961503150656022813d2b92472c2568585102e19f42d2911700f6065240bc045239612b446b86128cfb18e42064069902e114c8868af2808b01a4022463996f252cc5e18fb10a2e3eb21d3cb9b173a2acc9dd8b34808b01147f090450e9e18e44c080450c723f841be874f0cfa2bc40228fe10c7219f4aa1904509c20064afc902116e605fc15d83a70e3e1b845d088c7175656a49e4938e975757e408e8b3c974345645bc43a7808a18e433e8fe1005240841be83a700321d3cafe8f790eda3be25bcccc7233d2dce0228fe10c72) (q (ReplayFast.packedGroup 6 0x126a1ecc60f2a250f5621882e110250e9642b9180873701a42fa84f513990e063ca831086f75c4c02787f285c72f845e784f5170909fe5d78085142509de58f895b15ad06e666981b884df0134939425d943602145dc4195937608ac5b341618bfa2ee2098c9a30bfa26b2022c045026210bc1c091bf04de45820a2c6cd264d04c6022801907f60e041bd876b054e51ac86f9259258e057c236893306761ad2022c04507fa1d3c1c0837b0ed2051492c81310f0e05fc91b8606828b01141c0876907fa5ccc82d4045808a0e0421791bf04fe140c0ca414185c20e6a022c045028a05841c083e50afa065454b8277032a058400c838106f60f94494874f237e1e5409881410f0a48444ac900100560a7c12e83d905c626343a88b3d275e1934af4816702ee4f4c10f4277828a06540b0838107ca15f400c924304de09fc20b82a3055a0ac45474145828a065413b838107ca490c1d2826f04fe18341c083e5248609bc13f8fe9032a0dec4ac913f02ba06ec10593a315f905860ca8019070215f41f28161028a0f54098814120022efc29e8f4125861e54413974108790f560b08145032a24a480184bd0a7e04741ea4161832a14fc1c083e5248609fc1bd84150e821cec800816122c910561c083e5248606541bd857d177e14f4961815d15f905860b08c532c590e9631983a4832b0654022c3fb00890f9e19d8934808b39d40224281a63e58720cac281032a15147f04281832a0df41fd8281008a1da47f0874f26710ea615883d6850306541fd9021050224a41f384e107461934309915907510f9e1fd9045032906f639d873d221224d20cac3fb008a06543b481bd06f61d3c1f3841504fe04c477c4415808a1da4a30837b0afa00648df83d90f1e1e541518bbf26561d0449a816907b50f9e1fd8045032a31b482d4195882a04c41fd8045037a49640ca826f22d10c0627a8818832b1054098811d07f601140de819507ce496400c857d06f61d3c8df87950f0a0c04800873d104e2efc49a82c702ce0f5a20ac92907f601140de819507ce0064921825f128e0114921826f24b20dec00c88170b8244fc0ae84150e76589448192c6882b011482d924324b2205c1bd826f0b8244fc0d8815d0032150c89a841505622c1a20ac795008a29241eb86f5082a1b7a1f3d25906f61d3c140848702621a6434b91c6860324a41fd80450afa0e8c00c830100da097c1ec86b126aa2efa1d1c71923a50c062e986b0837b06f41fd8045060209bc1d186470ed20dec3a7933907cd191e0de811d032a32f400c8929174257a48ac83d50e324e0c3b8430187f6011432383fb008a06f42be830128c21da41ec8bbf02624002180c3fb008a15f465e8195037a04741bd89290e9e49f40988301129e00b46d893390dc21d445e1871907ab45646954301803224a4022857d0262400490896c3023a0dec14f825d05c648dc0b3817702fe0f5c91696192bd24564afe8d2b1b8a46743b841bd80320fec022837b248609fc0de87410e7640040ae92c72a2e44fa0decca907f6011482d878f06f61d3c0de93390a8e3fec379871a837b0fec022837b0e7a06f4014913f0a8e032c0dd41bd87f601142be924304de32a44948cbd032a416c13f8c6d0f1e4b0c2a081bd05620ab41ea9631222e062a0dec1bd0ea2514493e8a0711d60ba46d886e117861c64663807b13960c040af8a8c860317ec0c28b970602268a663cf0f004932a60ca83fb008a32f400c905b248631b412f8929128d31b63c7945a928f01b44a38ca9243e1ac20cac14503292f0e5c894ed17312efe14f82a31bb106561fd8045197a416c921879504de09fc0ca83a49743262c5a28b4f1d162cea34bc73b0d2e548498545d38ba632a43368ba10d192eae5df8bc6974332a481986bf177d174e347872b0cda174c5f14b9d97ee17f45f14b979abe5ac40004b799ff61c6a5b9c6df0d02151a5a0d71300961fca59ed23700592c1e82d818b20c258c257ec5310236352c1eb4a9d8db61c7a54bc27f04de006454e8a97082f416c4ac815d258e031c1eb873b082e085493b8aef8da61b7a54ec27f05460ab41588a8f152f0e8c2814a8fa0b658c430993af02be0642546c18f02da0f5a524c27f04de00642e089352b6a205a503d14726dd0f661bd83dd21fe0f624c6c6db2469256629e802c929f399c2d695ff2b7e0f5a3c2d0010f0a1cf42a28543005a0a7c12e82e3126a0f5c0b3815f226a0b0249ad3dd2c3218aa3b2c1750ee50f661bd83d90032490c81090eb0ec924a61c0883f82ea41ba413c2a32c020b0a40bc54525851e168b1829f2b6e09723b2d5bf07b918362a2802d0a7e5a7221ec82705850ffe33686a687bf1b8ca9743a9abd23eca1d3c25f0b950e6e214829510610e061fd804486ff108c14a846e8603525c2e74295884608542144251819a0aaa084c5e30e7a55da03bd2af1c661c6a022c0770212415439f825107520064022842f0f1e0ffcb4a839b151e1d4439d88eb06021ab2128c019008a10bc3c7810907fe5a541cd8a8f00ee41543a8911d074604c40a0817f058e3f7c9718db082130064022842f087601dc1cd8295102e0424206878508d23c4c93e837f04fe5d04309915904a23e221bfc3a90e860dfc1c0853d005a14e403c8f49226a0b047ef960505550426084840c852b01141d1920b0736) (ReplayFast.packedGroup 6 0x4e1c3398749054e4d647918ef389563aca76bc5bb0c5a19d4a58854523ca4b4276ad6011cc105062a281409d8f1b4c38d447b85c211ea761cbe3024a26fa755ca13024a2582754c6410eba4d8c8fb879e9d4f5a0c2d14e9d87060d748979209247e0b8404784651d3a2bba750c383241248fc2318e9d10260d6c7154e9d8d0206a48008eb1012a1fca740cf23005939960ea830c9cc718d40a480652d790f9ea36946b07ae14c41f390c69cbb132452c43018d860c02725d2271e2d3856499930109b605242f44e0fa30613942f24dfd8cf6407caf14ded95121afc543448387061164b8384829bb710e411c8ba09b9b0e0c9044307860e0b1a463c67d118d37162d181391b7f01b47e54dbb8c22415a09cc1392bb62e926d4c6112029369e2dd8cdc9b0f18448294d71978a4e7ca5b8ba29adf27c45118a1b27e2110c22489e121de0e0c21994f6974f2e8c2638bc48c17182c5d34d6184ca33620e9c051051906469dc964903a6064214fc383053d357ea0586de9a9736c42c2816c9a930db480496cc9a7f5bb46bd4d3b85be341a21ec2dd2d8107ae04a843c82873aac11e81ea806300c450240578132050c26d80569a1b006c0d5812f2a45337e2cf8d0d0136337c342835d225e4e241db4d0d99be167c342804520de1b3c36083b71a1a4f5455a4d39886652f429e8a3c9a1b19ec71786f11a1a0b9429c931e9a1b10cc31b8d0c89cf139c6a4955a9a5718dc04b92c49a3b0b7c90e4d11835236c2686cba1199e2f0a0a3c53d028d341e8f091689a03167c5018cdfa0de1b3c3428d7699b34ca43464ccf835204bc0f64cc7a11a127a65ec1492ab532a67f4914a98a7314c69c8dfc98a707fc1018e1081bb039406e8cf6978714f436f82e700592e8609d955a972f14e48d14b418a7e06fa243c4390802121a59ed02d1b9a433a564d1772d3a008a51eca3d1e6d260e31a81ad23ce05240328d1e91830b84acb459f808a167a45ecd870d4636ea450cf970d463bda2cfd06f0d9e1a142cf8d768c0310c45488b3d13a5167e5a086010de21eb471782cd0b3e260c29f906f0d821b3c36594ab051e2e5c45e944f12c622844528ac8917b260c2a489cf12de28bc55888bd1182099417a8753045618fca6d879b0cca11445f44b9794762a6ca2389e28c03167c8378b970d821b3c4c18ab5089a14fc3008b94972f1b043678b36967b14f459e4b41a0de1b3c34283b6967b0e2c7584a9188620b843aa87f30a7a026495c933b0296205a4b8c36f04be25c252dc2e106fd28f6173933a8b4316bc8c1459f808a260c83786cf147a1a146bb87a706c21bbcb22859f0b421bd41db91a305c24c9251ed06f0d0a260c3678a3d1aee52e41db4a3d8ede48c48808a0d288e56a2518c6e12c9527b6170920922b64a248d149d385c2592c37e837e934f19044d24983808a260c2e4825f1fce447c7eb4983930611cc51849838b92269c4c1825f223e55ca4c1c9a713061b3c36086cb0b92097c4e98fe7223e55f24e9cdd5223e2ad24d3c9830d9e28ec4c186cf0d821b2c9ba8dd514a5260e94285c9907e418c90585c91306269ca158ad09307251c90585c912ef418c5a94971a41241943aa47318cf64d6a2e4c83f0b911a1e30a90048b931724343906f0d96418c5db46878b92011483793f30d0e25c44bb944728561d64365895f0372260ca1387950e6125de4a3920b27e61d644bb49718d9654ea343c9470d964b622e4c5c920de1b3c4a3804524161dbc3438971089a274ca2389e5242e10324e9d41d14b525c60228a3d288e279459f9217031a5072343d063157917268378947241628c44b883712462511c969811d223e1a1c13190770b92274c22690dd207a4f2423c80e1205d274e88f86890bf6511c3ac86c113a61bc4797854d0e621634a1f49d38ede2d2c4f6925d242e2d749d094da92e3251c8378a31246255cc59e8e2f059a25c48448a91242e50d44e94971a0c625c259ec6c1160f418c5694a31808a28c49188d1d20c62902564d30d089a11dc111822708d6419c18d85771d4125de365923112ee2d3456489a11256113486e936106e2491c9e48377261a0c8418d8577118525de2659103284617244bb84670d0e447a398c371294616bc398911e95fb13847b14af78e8218aa54bc60f1d852a3e22194da951b03241998aee949319b4aba4947a462482c4a3860f1aed281e2008d4493b719b437186a6928f10041b387a7128e57024c6c66d21e90d1e3838346929f0d9c6b8494780f60d9416543e389b20f8a40cc43f13b50ece1d98818926b101c35949338b7a383a12ac04504a90e161c29158925310fc70a4903883e47c20f5c36103d5215e20d8e80909307fc857482f8e92470a413c63b221d20661918d108ff307dc3fc481781d64db21afc7550fe6410404a835f2346456c3a19001035248fa0dcc2e12e260dec5a0801b003e347c1d58743037248fa1d5d15b0a8d04d6014813507550d7e170971f1fb216141af481385c2483c6698785a816581a3b8c7a7030d1c6622193e08d635c7499c469788724d72323c5bb26b518360998d1e853f0a7c69d4607905e597a2e9d3b9084915f6066906c8a0710e41f584878472129220bc3eb082d10f631a801b029256ba217c6351091105e1fe82c0882b2bdcae043fd87d65cba1fdc2e71e2d0f9696596a52bfe)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x38c425b8b8d117e0d3458087150ac22e3c45189f68ac311242b048a3896e2e3438a84f1172251846109449155d1c5625b88bf171a2ccc38a84b7117e2e343d288a3171e1b8c7518265080627dc9d591fc9147228c483496d88063512483c4b70806518441848a3869a2c0421b8e3113ed20c61de8789030a54f21a6c4b7117e2e341a68715a1a62e421a6c34d28c22abc9cc942d242d0d361a68b33096e2e345c786bf0dc654bc4fb9309096e2e343aa825f223e4a4c5578679888637321a6c4b7171a19e45c88715171e3a8c12f826513ee5bdc1a687548e2b100c3a4842d06ce128c35d4679896e13c45c644b7896e19e46778b328cf319e455794490e291ff60228a4c8cf30a9c6fe44b7896e19e43788714896f011452687fd0ed619cc3a582a72c42578c1e684b729c60e0c12f90c916011c5633d8715171e38bc80f8831288a4c647fe85572626043cb1f89031e2520c62ec867b008a29345c58831155e1034907939890631c5466b8b8e8e2b17645c88045149a1c544fb883126462e2a418d4fd0ffb01145268345155d1c56b1f87010bb219e66bb8b908bb319ec80f93928b871e8c38e44e3a03e4e9a247c5eb0be638a2220c51b22610dae2038da885fb16f439e874129e216fc3a2874d06d603ec9c3425b96761124585419388620b848d3410f8bb212ec08785472372482c06080cb0b0a01543038ec70e3e48d412d929b05fa0aec01287a7256a59b494182b91062062a087c4bb0bb2043c38f86d90d261a5402a84e30bb2043c38f86d90d2a064c12584bb0de2422c15882af0d26015493e8ce7235e1b6cb18933b0e461e8c97980c528a23c2c75684410f690e7e099925c8327176408792f30e3e1b8425d86db0e461b6434986952c62015499d839f032612f43c691af04e23acc2e08d0d0c5618ec3d0890712da50c40c6439f8bb2043c38f86d90d26064c1cf444182ea19e459d439f8d2a12ec78591990d29064e25d85d9021e1c7c36d96310db21a54349819300aa4cec39187a3018a4774b2b4305914628ea0c9c5d9021e1c7c37887230f461d2c36c86950d2618a43b6824e821f57dc90585c30c423ab425d810f282e3aca087d20b0b86188475685d90e961c543c792350b0a1b6434982bb021e1a5c247849323ba064c0c5410f85761e3c87c8305294209c48b48d07021e06c40888441019e0e7c07a818a8e2b482c94d85c30c421d2c649965e8bd31cec3a196272c49170e33a86950cea12ec38a878f0f2a17a42e14131933e04c238ac7fd0e2a5afc98949838bf640e23fec4bb0ff9170e31585c31d651ff633a91b90dbe015495a929a8bd301142ec871b0db21a4c313861f24164ddc36d84ad1a821a4c02a85e9060a09bc7598367221611022f4d2b9085505860b08bae8bb346e490585792686176433a8db7222e16944a280f30bd2092c9b7810b02220abc0c545e98af2169407c80f32bc246e425685790e9619d490593431b6e16ec2ec8945049e141443485a501f203cc3168f870bd21db23e2cf010bda38222f4c2711bee1df40a6424f8e8e093c08b936e8bb357f48b6441b862e4f12129c6850ede094c0ba86cf0cf638bc2ec841b19be1f1220dd4b1081a10cc20d89828bb31d4412985d90ee90a066738b891efd094e98e85fb0de238bc14082528bb317ec0ba8e2f0de2337c129c5d904a63bf22ecc635029251e492e873d0f890a0631a8e1504a7094ca5541d386d23b1a023c16f0bd2456467c40258502093401282e925361ff405f80c9019a1bd4b178d7d0f1a16940628f9b00362d044254025850203141728f9d008a09347cd81d31caa007c2ec80250f1a2de2012c24d008a39540e985d91f36007c1728f9d0866212c7fd80250de639ba012c24d24ee3e6c023804503a62804140825f059a1c7c926833d055a0ae480280251ade179cad58fa09adf3e8417a8d6f141a48c27d0c2f513c643744e74f9d88660a0431b8f9d275e03140d2884b1f353e7669580c51f352de636d8b7885031e8c14087fd0e924cf40c395f685031e8c14087fd849a0ba494d87fc85030a047cd804d00a2007c3d18749267a17647fd4281a8c23e6c0268051008e1e8c391962f0e360ae437982809f370934022828c9f33505417a4cd18e5a42e4668437f835a4d7439c902a869b0b84218834d06b2581c3a1837e9f1f09940228a349f1718449f4873d0f0d107620e929489f71fac41d85f30ae613ec25f49dfa19a277a681c5330a32340a7c4d60926a5179699c854686d717942f4873d0f1a0daa7c3c0bf23613e162bb85751ed533e667c83f89ef315fc37f4eb98f1a4b526d1c1d305951ed67ab8f3319fa3db47bf8da3063215cc10487b49d5f009c00d828c9d133b9c2b98eec8eaf1d5c9fd4e879d0e3abc75c87071d11269e31f89a69e9718bc9f34b758b36165c5ba4f49a4261d1a7a3c09d003601348a74f418f724614a2882ca9e7b12f479dc25f0d313ce631e91c48cf32e449af8b0a8c1b2efc33c8dd889bb52b426e951e891719d4b0343f586ce1e9c3918ed707ea39f492686db296a19d424543f58c1a0fd20c9c5dd03253c8602694869e1f180cb054ed78cea5a221fac3670f4e493439195c10afe3b5ca6280f307e9183626c94bf0a761832785c28304e239f40998fe9215a3aca77cc6732062588277bc59b0d8e353a77ac7692632) (ReplayFast.packedGroup 6 0x103c59580c5180e04d45f18635000a28a414a8c01017616ecab68a86852b12640028a29018a301c09a8be30c6a2e8c2078b2b086609941cc811d17ee180c3874005826a2f8c31a840f16560014543840f1656485c74e825f223e2ba209ac0c5180e2e8c2078b2b0c1213240228135074e485a09ad5910b95001617084330e9e0df4002813512fa0a544e58c931c5504d6002837d086606a46c783f70269175e1a7840f16562dac37784430bae19ac60047b5a71a385a377c47908ee088419e926329e6252a36bd0c904be11dc8bf833d059a2c6a36ad3db27a2498a335cf3917ed103e24c90c9069e2dac224917f04be19ac19e82cd05da28a458d840e8cd70d3c8738b6a8c1b46f41108b3c8baf18c41a78b6b2caa33240d6874515d2427c315448b9b9a2ba2207c9bf069e42245b5434f869e1834595848b08b611742eb86d5251e4ebc5e28ba30cd626fc2078ae90ebe110ca6d8e8b180221045f146d58916103c574875f08864b8a335c60d1656122c2eb834f0dde59142bf86679182468a245c5d722ba0d3e3068b2b0bae122c1a7849d0bae1834595848b083310dc90482e11fb214f42138585200e106224ec43705c23f642c2867d200e55821a7c2390916175c24e834f22491276245860d1656175c90482e10e86581a245c60d1656175c22d849d180e0b84245449d8c1a2cac22d85d705c21274b03866b0d0a01b4346460d8c1a3004207895b15d118363068be3081e45d4574460d8932183431885d7086e103c574866721a204740cb90e08ccf103c57483790bae0e5c36a95de8c1b171c7618bf70b62171c5ce85d083a3074408e8d1f18022fdc31e86030ccd175e5148045150e103c57485d7008a2a1c207834515d1175ea238c06881f1b5c306878d03222cac2eb8e75150e0dcc11c843906b2375cb3981970886103a306c5d70c1a216a387c63d0cc60884ab8460d8886183236bca2903222cac0228a8706e60e4c12f82652416301a306d0db17ed175e2eb8ba317ee180c6b845d7808a064459589bf0a7e30040cc860d150e175c0c88b2b24061b56166849c8c1b2a1c0238c072b22175e0c890c91655127621b825f06b20c2224cc045150d117e9ed81ec88b33e04af38e1288af0ce47ef9606882f25e40928acc8187277c06143fd8c4e5a2a08dc7410e86046a1facded15050d9604091b2850b160c89b8217043a0d6420082390872127c3c6884d06ca0a14050853f0c99057630a864c808f567ca5683e907da0fd4a1b901f0cea06443068bbf1bb205740af845f2c0259cc6e784172b56126c68d83fd036e4dbc66e8046850300b4968958e83b33aac4e4419187d24a7488c92712dee50e422c83ed081211cc36d81d91d5a06442eb849908ae0a0436a8ecb1da50a062eb828107d250e422c849c8dab0cf402282b524161b540ba8f830f323d5a36ac6d51d3633fc7c1803501b6201403787c3106a1c3cac086d68e1f197438746d58aee1e647468f5719e207f4402803501b601bc3e188350daa41d44a689550d7e13aa36ac6e90dda1b5222bc3af1eaa3e047688e9703f60c9c22b882d0f7e20449e28eed056a482c7bf8cfb02ea201401a95828baf0a040c894391d5a0fa488c927105ca5bdc22c83ed093646a411e92910a72150c05189472bd23b447b98f311b420bcc250428188b259cca1c81a924e20b9c0d291370a8200b42c082e506ca429c88c96f903224a741f6920b1d5a0fa403c806d050106460ec878d24e20b9cb7b9439085a06440d4936f0bae126489591b91f35175e0c884592ce50646a1c8ead07d24a7493882e52dee11641f685d7093608847908a5523be0ac493e823d2522150c0c887b50bf605d4af4866294ab49c417294392772150c11e92908baf0fa4a1c8459055a12761eb85d72772150c89b41d9a4e210b436d83e905ca50e422c849f093a082c1b29137092a150c0ec93b91ba229520ecc42d07d2116424f943903b24cbc63b8c730f3231a252ac459085a0fa424f9439093a082c89b85430a7249c41728365092a4a7488c83ed128e482caf48dc4949b08ec06749f782923fa24cfc21d2531265e1ea937917492646877834c920f3f943b944838cea4ab43a584310a7e0b84907853d26764ae4879923f13da334c4e98fef0e610f5620383d50ed2575c2218907167200643d2885b20ae36ec52a899709062e14092902d1611241e1ea834d0c821d74aeb84430ed2101c2248b0907060f6c0a887870bf618445c285b10bf11e269af834c87ab2adc1ea8b0f16110f5655b83d5067a1e2459c88bfa6c2228e320834c8f13101c3d2842d093a110caeb43d5956e228c1a6842d0f4a101c3c485fb1d510dee33a8df90d320f5429f837a9147437459c47fda1b60d321dac75f07690d361a687fc896f1e9421c874b26ba54321a6c34d171612dc5c688a3160222fc37086e3171e438c4fb8907018a26445c8834d1716597c166920b2372097ca198b7109b22df48ac9228920f19d43d1943d23720f8438e85790aae3ff489a93130366251245fc4b7117e4eac483911f155e228c580899f171e29345c8876907060d345c5867529361d2c90591b92c5a0a0c13884b1022a00b2526c4b727822e324cfc907223e2abc4cf883f1721267e483911f252d241e12f834d24162e2a451c34d17161c5633a8561a8d243221a6c34d1602)) (q (ReplayFast.packedGroup 6 0x1f2c3f180d90b9a45bc00987c2859f3ba406c80531bba00e41678eeb0cd63b9429185cd1e4a1f0c3e58013077519ae80f82cf1dd61c0477480d900a6377401c80831dce145c2b6882d0a9212b432f8e790cd615741fe919b2d5238f42f186150e26336c03884408e2712b47fa810f21e119ae7748eeb0b33196477645018ada1402167c97d0e023ba40298ddd007215b41678ee50a03152c287882c859f0b3c0c28e7900923ba433584ad1dd215b438080531bba00e4416865d0a923bb42728583073b5d6408742cf9dd2014c6ee803919b63c1477282cf204601bc3dd85490fee407c77382e91dda3ab4b548e3d0c2a406c0388e7885d3197427d88051cf10b3e774816519b5084e2ab893280e3014c6ee81c702021eec3de87f70f9201c40ce419b80a6377471e81c719b600cc02d810100fe120c7728f051dd215e480f85a91dce4c1c2548efb20463bbc3dd87bd10761fdc3d587c90a0209040388ef103361b643898409059e23ac1748ede80e3014c6ee81c70906080c1008eed1dc6160c9598f1500e1079e3d192f0804315242ab855b073a3b946c187cb0f9201f406a87ef03ce38f4ba4802083cf014c6ee81010ff23f7476485d68043079c10b802083cf3b9c03080531bba120c7768e8903fa079c3ea95f10626381c10990a68817014c6ee81c302023bac2cc916f19b6177c772439d80a637742a4855b1242360a0aac483214e15e40298ddd0ff643dc0aa8ee1224e0cb4205415583ee120c853883d1de20e74771833302aa3b9c25986df0cf6459a0aac1f700fe01842ba8154907b0cbc19d8ee1073a3b8a2efc4ad00923a922ccc0531bba197c77480db0cb612347768ee5231a3ff477386150a3e41aa2c5c6151ff912661108053230d0e7607091328517407441e916e83cf17ac2f985d71dd500de01b958282cb14cc77740719dbe338c770406fa046034c8dd405382ca014c0bd8e7880a705940bf8cdb00a63b9403881e7093201ba0f3c0531dca120c2a4881b1b06152c1ce8ee880df0d340298ee500de0796254897c80df05940bf8cdb00a63b9401b80db00de1ef440385fb023a417c266407182ca05fc66d828b00a63b940e080711dd207947828d8283cb26fc0e081e503b6079c71e85df00fe07dc4cb817f01c6336c02d80372dc642fc3dd84730b221f4c189833f1dc232dc1634071851605940bf8cdb01b601c40f281e70bbe49aa038c0531dca05940bf8cdb006e07046c1839d01121f2c3df80711ddd0e7624185492bd90a2e0b2828b0c25059e1ce8ccc82cb0a2c0b291591dd5059677580531dca120c0b2858b1dd2148c1a6859902ce3b9c80a91908b33160c40f95c30ca905967768eeb00a63b940b283d58cb639e20b2c17702ca336c703852b0bda0d32029c0531dce0f5477588c11dda17ac2cc48c187aa0a2c775915900a63b9c241858b1dd2145c1a685ef1c0e05944e5458b9972403a1eac58b0aae0a2c0bd8e7902d2381c0bf8cdb00a63b9c7748435194217cc7768ee907aa184a2c5c17f19b60a2c0bd8e7902d2381c30980531dce23047748435194217cc77683d587c20f5477787090e063b84778832f0b1649843b391d09183120cade8eed1dde17cc290834c8b3323041a6405380a60a2c626915513be28a4ac686732b461d9c8ac85989453011464449df825e0a2c0299155095600b47798158928f14bc777428b92fa251c775828b1dd2145c1a685eb0bde3bb4703821b2a2100f6082803d0a9634fa4e5c65f1cf1251e4e58549128d272e1458ee90bba3b944df85c702fe336c01b96e30f7a201c6bd897c937f149c0bf8cda928f251c4bed01f1dcd251e2ee8ee505163ba42e384830a1e12a409f817f1036336c6c180372dc6152c9b387bc85170a2c499c4832bd9129e17983a48517129c4998eeb0aae0a2a253c549094d187664b8e06894f05ec2538e7885173b9430e828b1dce14441a685ef0bd6381c776821b1ffd230628e8eee894f171c0bf85dd19b63b9424c80db006e01bc3de88071af6133477384a70515216e78a82c8906b0cbc2c29140905b0364672808890231494777480582de381a3e8c5710ade3bc49988eec8f87152c3e841678bde059c7034483a292120c7748eed0cba39e407780f5059119ae28c8eee8baf05cc70344998a5a3bba245cdf305de1b6c76f448381e603e4164440f8e963fda1fbd25303e10a560d682e105290e9e3b495a084db09b4683437d887e0c4418480951a750d3e94f8a88817737e42414005869e02ec5b58005137e103c595822b20964c34221848a83a31e6433240bb800a26fc51480bb17c601145438ec328c6301c09ad1031e7a47ba05dc135180e52d45148135180e4bdca5680bb1cfa00144df8bc5014a0214099800081770d3c5b58005137e04744718bc5010a2e8c2c9822b017504d60228a872b220e4c1cc872d023a1a3c25e8d1f17ee3f7460040bba4ea12f40e84005881e2cac09a834f16d600146058a29068202ec6038433008a2a1cac892fb08ee0b342219488852b018c7014135852a04d45e2800510a6302a14ac045150e0a542eb8be2852b0d3c00287a92d9104d605d8ba7180d02ee0028c0b069e103c5958b6b1bf228a41a080bb2cbe1b8409a9535178904d62078b2b000a0d3c3d494ee81770b341a78b6b000a302c2078b2b1bf228a433a952c800b) (q (ReplayFast.packedGroup 6 0x14c6ee8eeb0abe3b942ad8ee90a46022471e8483216a3b84777870900e2070c73c8495201a35144cb4071807a360c031855b1dd2005404d80531bba034c775401580a63774775803d1b06018c2af8ee50b9a01042ad8ee90a4630f42a480891c7a040424180a7013a07048b780710fbe1f9c3f487e51cf2430c3fb882910721f0424a84d1099a5b8c1898685002a336c09682bb1f363b8476f8eef01ca0b443848479069504b6029803d1b06018c2af8c3d1dca120c6ee80891c7a04042a4855b1dd2029c04e81c11dd645bc02085230b9a1fa441c84d11d761a2477740a780a6377477585cd0082148c021804d19b63aecb7187bd100e4214268812d04ca27d2031c58300a637740448e3d020200f46c18eeb0906018c77281a101460284ae581c1003e336c8b7848d0a8e1f7c0538615231506860298ddd00c63b940208583011238f4080807f007a360c775848305d6068400f8043009a151c66d8ebb0c2a016c295906b1cf2125418982db1dbe0914169881d03ca1ec20d0c0631dca014c6ee80891c7a040401e8d831dd6120c04f81c122de1f7c0388e7903c60682038c0531bba3bac0448e3d020245bc3f1865f1dd201c410d8498834307048cd85831c7a014c2418625092a084416d8edf23563b8c7888cdd16e5018e2c18089007a360c0298483259e15748f5881f0c4900be044803d1b063bac0298ddd090606ec311861f005e06842e68ee50abe4b3c0278062805f06ec30f8623011200f46c180531bba120c01780411dca157c9678063a0ba018a0d0c40900a637740448e3d020200f46c18483048239e40d087fb0f7e1f8c100812b1dca0704b7e42018422120c24a81bb0b06014c6ee80891c7a040401e8d831dd645bc0e0820119b65b8c774855b0fc239ec1ab85a88403010c3dc8c9b05b214ec95c902a8343084424184950376185420480531bba022471e81010342067c10081c11dc6116c11f41bb8812160c0448e3d007a360c77580531bba120c9a28ee5008217341208e7903761252120c101038637c487b41bb80a63774775803d1b06160c9a28ee50b9a0104afc8409011238f4080848306260b9476f81bb02561f7c86191ab059e0b547718241048a0bac7888ebb2cbe39520ddc03d1b06120c0e081bb013e007cb4541bb80a637740448e3d038639e401e8d83038214f40dd874325725804021804d058106ee172842b247e0cb479087b90581055600d838b247e0272044c03d1b063bac24180891dd2055477685830c4e085c067934506263b94291824d0382159c0dd801b022e027c04e92090a920bac788832d1de23b842b88346849b02247748eeb007a360c0aa8eed0b06189c9a28ee50a46014c6ee85cd0082085c24180cf049a381c07f916f0fbe1fa4861883b1072599c77390050a92133400a82cf101a07544e542cf8626102417282d71dbd093601e8d8302aa3bb466a81d51cf20224774865f1dd505560448ee90cb23baa069c55f1dca30f42e68523131d0226241803d1b060224776855b01a6326c01940d3890600f46c180891dda3bac0ea83d48113156c313821707fa00a400f8681037e0284865920e807b00f473c80891dda034c7568e3c81a700f473c80891dda014c6ee81c900123bac24c821b00e21f8c20540719006055201eceeb00a6377401e8cdb01a6407c773851f2046093471e81c7091a01c4004858b1dc9093601e803302cb0c74776403da03e014c01e8ee50bbe059201ecee71dd605ac70385ef00a637742e68511007a3b9c0298ddd04421994b3490252039059677580531bba3ba400481c71c7a0c742cc40898cb63baa019ceeb0066021e32c8ee880673bac66d84830af216940298ddd0066120c62685490ab615642ab8d831dca14ac03781c10392071c73c8e3d22a2124c2408ee11dc6122c3cc8ef080270bcc18d8705010d00261dd82c90776336c774816507760ba41758cdb0026110402a80531bba02240808e3d01fe381c00480fd059e3ba406c8039090601bc81185490f7e12b498583fd049a3bb476f856f0cba39e441a90191de23b8c104836488830b1c1ddc0531bba022407f8e071dd205cc775816b13950ba644a8cda8113004c77480531bba00e41748eeb095a251c0448cdb00de408c2a487bd210a04ac2e39199058d022680f8088846b12b474f900481133ba400982e91dd6014c6ee80390112152411a812b0fbe1fdc2cc84ad00a637741fe96a91c7a185480d93411cf208047fa8ee2846b02247748ee70ada004c17484ad01b2152477584830cbe19642fe8e791dda12541fe83131c7a05ac30e40899dd23b9c2b682e91dd6251c06c80531bba00e42418089105a1f2c85987e30256197c32c85fd1cf23bb427f84951dde1c2411a832f1dc10ba61dd8cdb0bf63ba406c80531bba00e4041901f1dce10d422087bb0f7a1fdc842812b0a02407c77385fb05d2198a280cee900a6377400984bd0cba3bb475688b5203638f21ddcee9030a39e40b98e07203e3b9c2b682cf1dd2036432e8eed0b063ab471e83bb0b26165c4cb43bb80ba014c6ee8039090602249c287cd06264f2c77140139dd23b944088ee91dca3c943e587e31e0a336c0298ddd0072004c77583bb025225f479287cb106e42cc3e3854b00fa018428084a909fa133c3d585d784c63a8a1ddc0531bba03fc2eb40139e4a) (ReplayFast.packedGroup 6 0xd941a4837b155640c426e959f004e006c4e7890f15360d04a9b847686f70c7c1a4837b24160a0c1388e7d260217eca45834c86f70c7c2a495f686af10cc211434986ca0d24905896f06ae2aac380825f04fa51444e782fb010a1c242d184071b3d0d961a487011572482caaf91b904be09f425e89cf06ca25bc8f79431155a53ac5554365a41609c4141825f15721d4c3ba836515620e4c397931086cb17041c24349869241bc55c434986920dec1b2896f0a920b6420189cf1e8249021bdc36519de4bbc55a87510dc612da1b2d59f1536273ca9786e10dc6138c55a4349955641bc55c834906af25bc09a8aad11c653cc2f04349ab3e273c9058675121e097c54d83411f3254ba09ac12502690d1e79e9102865f12f434c431f863e0cbc1a38b3500321e9c528835707da2acc1b88395069232ba1abc32f24310d261b38486865f0cbc59a8347868e2c34559432f803229441978b05063e52e43b883491566447c12f89350b922e7a1a5c0ed2a8a429a1a3c31f28c20d1a1a4c3ed068d0cbe18f832f196649ba197cb9f0ea610243b2840c863f0c7c59a832f15660d241f68b9e86930cbc41f8ab2868f20fc5cf432f91460c7c59a801914a20dc41978993068e49ec5c04347863e2cd46bb8b9f132e18446a6834d28fa2e6a197c32f20fe2c12197c31f166a35dc5cf87a50e92265c99e8b750cc20cbcaaa8b80865f17f41a6431f863e2acc2268997121611dc23c8343008a4eec18e8a50863f0cbc1c1831f068e08ac4c98cc927c22e4c0cb8990868f265c18f83831c3648244fd432f8f122c1218fc4430ff90c761b893c926c2447c81e857703fa3292189c41909390ba6263911285b30d6440a827d2ced0b5e37885d885ab18443c042d18b6223e2167c43114b50a2e1f88ef485131e9496d427f8f1e1e346a4427584ca51da044c08906f50976286958d0cee1a4a126c7670f461e0c98c8e37095635fa122c44916d909061209699136d090636186c7137108d645e8dc8842709744d64211983a080e64385151901080665f839283ff53849d24147828e275a0fbd3930a7a14120f2c6cd1319078e0c88d00838f09fc04296e8837716ec92241a192d60e6201ed45b007906760228a56833757ec34a4199882e28d20b2c9e1089227c20a3cf8f15c904b629f8ade8253502cb254105885a41ca06fc75d0c8216c42fe936320be539c3cd879f03f6038c2b883271c3a17e206dcaeb0d7e2b9206cc3c51a063e442908d0481a718a47f740a784fa0dea044c27505125c548b4408780aa1392038c9ad09ea2662037c53d028e0e8468e8db480c718dc21f809b07ee487202dc02b003e0a32029ca8107e9010e2018cef1061010641f8d00807b1edc19c8d34806f209c75b8eb480670024b3595d4805f5adc7ab4021817e0cbcb80401580b614ac06d9099006d002680f803d1b0600cc73c80531bba0724004802f1dca010400a89330a92008466d930700dd00f64be80531bba00cc73c80711c7a070c0fb810100fe00f403180430ab63ba42a4802f1dca120c0448313019e08740438ee28113143c2b684a900c2038c02087d30fae211c84787df106642cc09484cf0bae13f2038c063007a085c660403d8086156c7748033007a39e2031c0430ab63ba401980631cf1010e0198e7912663ba402180638b0600f2021c97d00e2336cae582eb1936070402189331dd215b40308063006639e407180531bba3ab471e862500fe04040fb86310c9e087477190911dbe1b6c95d8ef11dc20c9c383834880e324cc774802f1dca018c31d80331cf2014c6ee96e30f7620ec3fb81051d5a38f408081f703863f6c0ce4063806639e44998ee9007b197477640338066360c01e85790ab6445a01ec02f1dca120c774803d19b6016c06f96e30f76018c773858100e2033c24a9291041e3bb471e8ee30ade32ec043c327063e1b6c7784071802a3ba401e80631dce16040b78e07005e3b9466d96e30f7e03247748cdb01be016c241885b1dc6081416487d1224e5d2c76f4063802a20142b6801500c600bc772803d19b65b8c3dd87eb0f7e037c02d8483097e3bb475684951c7a0c4c03f81ff0fad018e0298ddd01fe201201ec185002900ce0178015030a00cc80f93068067014c00a802f1bba00cc71e81c7030a336c772804100de3bec2a482eb033500ce0178ee5002a014c6ee816f1c0e03fc18e8eed203e3b9c74484bf0be61fd442291a10a263bba017c01500a637740178d83203e3b9c1098ee9001203640e481c71cf238f40c28cdb086a44c43dd816f1c0e13ec0b2402f8906157c967959f01ad0056029803d1b0600bc0218033002a3b942af8234802b01c40e08033096616040448e3d002a3bb410180531bba040401e8d831dd645bc3ef87f7033a1854031854680e300f46c1802f008600547768eeb0906027c031c55b010d00ce01e8d83005e010c00a8eed1dd6014c6ee84831dce17ac019809f0a92156c2af8ee91dca0414b769660806700547768eeb1dce00bc0298ddd011238f408081c105163b942ef8086805f00540198eec802b018c01e8d8300a63774775855f1dca1734020855b1dd2148c2a4802f011238f408080151d7601c48b787e910723bbc34484d080e3014c6ee8ebb1dd63b942e68c3d1dde1a643448b17033214fc5e9401580c600f46c180150136)))) (q (q (ReplayFast.packedGroup 6 0x1e8c3bf93a323a1021e08b8905095a021a08bc75b0aba045c32088ed2b72236a011c09b097e076c0ef808f012a06940d48129004613ac48281bf022e3a8c48e41bf80fe249c8fa893c822f01f42a984cb1256248c2258924819b159c3d180cd011e02540d281a905c21d5409490011da903362b3959f0f46025404d80cd00521a042a28541097212cc0df811705fe1b6c9c982550ed2166212ac04509d6151401481df01ae076c0158905096612e4756926b0e92452c2ae971d07e2095427a8d3304e63daa12ac8ff17120fd208bc0c90f461d246d896070ece09548e840cd8ace3ab43d180950136045cad890ed096e341c8028fa90a8e12a406685850cf617a427582ab0b0112de047809b096e44ec0d385432816401a08bc1d503be025421f874905be0bfc36e802d1fe2045c3a387690ece16663bd96748b1f495c4724581880e00ca2b3c1df0e923fe22aec931122e24dc8ff89228ab335546b4869f1acd152e3af95b8876f456c33340a381460edc20ac9431fba24ea1dbc3b712a2184449289090ffe24ba1dbc9510c2201fc8fa8fdd1245028e1db80a3008a1e943a4841528821a5c317853b10e621dca9588708a7718c43168874882b10b44a885fb0f4a5104b5f862f082a4ff42028ea91245105645488a7115654ac45240a3808a028c20a88dd083a236220ac0a30f4a1d246e388ab0d2e004443340a3814623940228dc7116108d6275807d010208d429d8d811b0a1b6c34e8d8881471e943a4869712da0fb429f840303ce4ba4051927d0e7623ac20a85430a9510563db83670829152e275807f00fa020411a853b1aaa36048f986db298a1c6a11ac4eb00fa02046c886db046914ee03e869f0d4236f436d8d8c814721748c284fd0145141633a86930a7e043c6db93ff08e10ede1db88810a0a14fc48f853b2402255229dc1ad0c6210e403f807d01021e9c35d8ed90e7230fc6118583091a1b6c07580ed12191416022840d116d0ede1db8501808a22da1dbc07f00fa140444b9215125a073c1db958a8a034ff4496807d108225548fd853f123d10366e388e8876f12f403e80811b662534a1884d9123d0eae32684851efd094e012965e83d71a143b7859f19be14141d5825303d6370cb4e91770a762a5c206425387561404282859f0d0a0edca9f8d7704a613c44fe43b78c76167c3428a9713f20eda1d5c50119be0eac4e889e525bd0eae2cf850519be1a143b781eb1b865a748bb853b0756103229dc0d726de1fca1d5ccdf0c1e51ec7f58abc83d71d042df85bb0b7a12fc1d581eb00591416925850519be2dbc3078cdf1fd62aea282ca970a021a146bb83b713ea13c43d68b828a031d4c28087650b3d1406022906f02ea1b04365853b0a0a152c12990630a01152ea238b068a7741bc36586c10a0a4dd4129906314e1143617293ae8a0b01143b78505220248c2282c83f288e5612280d44715a913fe31b8569012e256227ed073093513ee6968d2289c70dec52b44d1933a08ac5a244cf95724d8459d44cd81f23a9a261d0fb062112fe01584b78d060b7c25444af8bba21521d4c2bd075112a684e86de894732ac3d444939e563d3c23a8e90891b468c2124455817e43f21e9c5092b1a4d2a169c8552b1a0f4a128c5090a1600ac1284229808a29c20fbc6bf0d86265a0e2c04507f9070e31a86650cc208842fd81f323ae020c9274107adaa26ea00ac7a322350046320875d0e0207dc2a485971a521b9c37492eb0f3e42043328455045248040e185a30382102400a8085038a39a48ee8e25154e42844108011020e0b4c20940158a9215546e08015193634920e1c54920264524a888549042e086c0e18dff00ba387485081cf0022041c0428d3c838707040e181c51092372c40d8d5083ef123425184a9092614e433d8d290dc207da254d47d0c8241fc9af84a909d6594406f8bd4895359445ae8dbb15b5128e29f8492891b124c29f90630c8259442468b98893b011451d4499a19e070c816449389264d7c24e4493892633bc24c449d883a2cba24cd0630c821c045bd813929fd124e20e947d16ed12362cd94fe883b180c20e448b835214f4800933b227a1b7a241c47721920cf412f96810611120631f87a088b7113486e847906860c72220c77d203e339a21ac4f51f6d10762cd94e688331e5425141eb887e07aa20bc433199d0a7e341829e82cf0e1cb06410d821a059a205c6d10ead0ff69ba8a88842b085420e43f98b1e130a1fbc74d0c8d0a26202828887eb15244cb85a30b2e3dca1ead65f078b0b347e943bb889233421bdc34906f60c7a1c2cb3b068227fa1bdc37b03220e141dd834d078a05d4a6e43c5869a2cec32094b516f60f143d48139030e4a1c33243c58cea031434991af133212f4a1889fe87770fbc8ac861307f2482c1dd828304e245a21ddd1590c260fe429f903723710e161bd83830e961da41f894ad0cea482c8dc949b0336458c94684af022a2e243268f230232379c70882b1055a396467d914d1e610dee1c2837b074352b41f887690e9619d4acf91b903363bd45df84ad1d010e16a30837ba416097c864883f16150d968448b3a86930c7c1a4899706ca25bc9058675237209f425e89cf28622aac29f94d115624e745564365818a1e8ca56874b0fba482cacf83e12372097c0128d070c0e4cf45454349863e) (q (ReplayFast.packedGroup 6 0x2202006c00d082a003402788d3004a23a466484430046225c05188fd008a22dc7e1811d02761ed2012c00d008a371c45b4023801a10540068045116e10340068045116e028c47e82eb009e234c03e8081086606b41c18cc90852110c95389551b660094011404f801a1404006804f112e00346e388e901460a5420a404f801a447ca23825f0047482c4a6400d8146101c00680ad01d2008c44888cb202a447427593bb1281008e308800d015a03a4011804f089a4dfc462404f889a232a011c00d015a03a4011892527e2248a011c07f23ea232ca37892e801b02b400687490ed20e0c058804f00464ce436e85c52935008e00680b1015a008c03f807d003606a432681670e820fcc6ad8e590db602bc72d8e57287a091caa687071c99059e0d48166809f003405882e707061da43a4804f1e2e00a4654404f82da013ca6c416d801a18d40b680ad0c9a02c4219807d03e2107c1f88da11b361b6c3cc8da482db003405882e707061da4056874926721b74a4d95a313ee1712058c00d004602b41f88383086610a40d487690e9201f40408d8b2672194c0ea8f1d02da05e404b8ffb016105e63a483830ed24ce414f802c82db020403e8d8b009a02bc05840ad801a1d240b6876907e202b20b6c00d004614fc07484332d1a05b44459201112505b6b46807d01020bdc468891d089a1d7c3cf8e05261903a60068433112223d429f88ed2d1a480447d40ad870610cc03f807d0c6259540d6846508c6356c214854323da0b9c36e884d22c5003603f80ad001a235486888ba801b0114056800d0c7603a444e854b113503a600680ad08d23ab403f8dc71172113407440ad801a18ec0118045019a02b40b640cd91aa371c44f40ad804602b4733800d1d5a01fca3080cd11ca0d0423b844307e60e9c72682592bfd03a62038e52815b0034756807f010202b40bc88d500fe020423488bb08a6390a056c00d1d5a01fc04080ad034e11a445c844d1c8502b631d807f010256e4224875b0ebe1d747218469043a11b419b8e411c760f0c0568dfa801b020400680e9037e23540ee84691172113478f41bf81d2020400681db0eba56e40df81dd87e23c720dfc081037d076e06688f2837f11a445d84531e3d05b644388852b721d7444640e981d2190446e40e983b601fc040841081632a9478d400d80461b6c73386dd001a3c24275927d1e050036011800d0dba1b6c7338f091cce49f411a400d8dba008c36d800d0e9207740ef80b1287a1e5c12380e903aa3a1c0b640e98dba1b6ca1e82471cce196c074816c81db49f401940e99e861dfc3bc8649203e00cc275400d81d21b6c074802300fe01f436e800d1aca39c40588e69287a091c728870711f62394adc875d126d02c636e926b015e1e8c4759370801b03a40118e6700fe01f4076800d2bfe0ca407c801d06da0b5c2758559015f156c936400d801a170c935400d801a02c4057807f00fa35546b48d671ab2464c34f882281db03a436e802300fe01f40768d631cda50f40b6824704aa393a076c023037e03b438d816c837f1e8c076816d8c8224da076c59701da4954476863f0a7e23d2076c88b0a7e18fc44740e980fe02047f98e4901d206fc722816d01da1964723416d8e9205b20dfc55b0af22dcc36f863115ed05b67f9807f010219740f08e2c81db01fc040877f1c8103a603f80811c923fcc01185850db203b43d1926b1c8a1e8c7f9807f0102091c32e8e3f1c5a03a40b68af91c861c240df40ed8b0a3fcc3a4807f01020784716865d1c8a156c07685a4834f020403f817987e23902043c53d1d61008e01181a7010d008e10a8023034a08c49c040238046085421f863704da4e040f8807f00fa05e46ad426d842a008c136841f261e0bfcac3426d887a06a4011821504da3a0c69587f284db10fcaa984cd225d085617081a700463fcc0d282ff04da08540a5827285ff01f404083f31b1509ce3a485e5225e1da4ac3426da25e0b847ec8ff30b0a06949c541a7852a14fc0d341db8c8209b20dfc1bf11f5069e3188e27004610fc03f807d0102076c0d38d572c2e35740df920104e506fe22488e4834f069c8a480c1017e06ac01186290a8a18c4713843f0e9239bc09d8d0709860b7c89d9007037e0c3a136c8f3089223720d3c0230c62389c13681a7087e04ec17f83330dbe0b6c2a18e6e866710fc03e80810cf613ac36e830f061a49f46c68d93055a1a8c6c042ffa816150c36d9007061909b60d581a7087e40042a2802d09860b7c89d96010f0906fe3b38eda811f23846e388ac8047026c21f807f00461e8cb64968d011e37e40df861b123106fe0df807d11223674492408f887e008cb468086804709b4043843f0046023c04a807f010248fc170838b24d636c472284271a963c44716865d1c9109b6011926b04da23ec03f8081052a163a136c09b00fe020414a81db04da0fd47228e5f06060bfc199961906f90fd603f80810b2e495c46d426d813609b42cb82738892236a136c07f0102391417f86db1c9e39b412ac7051cd5076e03f808111aa480c022889e822f480447640cd80fe020492b408780fe020444888f524ae237a011c0cd1d5a02541368567019a567c12f87a303aa076c0ef80950136008c04388f711c224f46cc8930810f3ea425f900506061e8c04384eb0ece5b2c37d86fd1cfe) (ReplayFast.packedGroup 6 0x3620add4ad0f461e0c39d819b0d261acc0ad930a81b3087c06c80a911ae09e424281d2843f2e2420741d39a1214847d2415b8f461e0c39d8693206e00f41aa87a30f061cec34a82bb02b64ebc0e9415b82b6087c085818a807b1e8c391803d01e6570468c873b0aae1a4a01ec03d0f461c8c38e857f23124c6412e403d8f465cac20387a3059200f4165440f9b5634244278fa4869311a4087431d8c224c4a17cd41726150a6e218900d25064a4411f8f8908ca1092114c349145d05160a28bef2b3e08a20a2c29b028a20fc002414585360be45e6946117ea0d34304814485f3361c14d41d183a21c2a16cd3c926c215dc226837108ee11e488f903d01c207f417c429b85362d54569844d008a29c423b847901c20c72114c229081e2fd450b82d917de4924366834c881f0b645f7840f008a29c450b826528c2447c569440f84520b645f78a17000a5b14367834c85b310f414d8b55142e0b644d4804514e2103c5fa800d254e2b4c221844920a62c741a685fb070659542cd84850cc1103e0228a71080e518482a840d15a50b6614d8b55008a29c4a388bf528c224d456992bf17990a6e22589510f4a17ec0228a7107da10645f7840529aa0d349748bcd0e7a1cfc2298bf50b360b6433486610442121414d89a90876454a14dc439081e542414d8cc688a7112c20292e90e762544a6a8bcd08322fbc0228a710bf61a4c25e9153140626a220cc453135210e420c844b0f4a101411c834d094a1b341b38bf488a7114c5e6804514e2049422589510bf61aa41a64453a9aa112a20cc04514e2114c50b841924922fba20cc41913520114538844b12a217ec977873b08b62ed4a68869325462f3222dc44b083226a4a6a8bcd1d160d3220cc44b080625442fd87a5087211745f7840f176a116c5fa8367083258aa22ec04514e2114c9248a1688b713ecaa844538896100c3d2896d240a2fd4110844b12a217ecaa88663176a3d2c242444b800a10f40208bee887b00140228a71107e0d14569443b898a14fc5da427984f2228220dc0e50ade096220ac75b0dc61afc3368ea308361a9a209c433147910465988411169a166ca808b468823104c5a7841116961d6c7978774882710445a5875b082a104c9288c2088270114a308a9f0826097c51f89e704ca482c5a444158c822d1a209d11f147d104616b8b4f107e3cbca94440d8e765cb2205cadf07f3447c53e43f5886606b46a386311095013e12f804e876f0edc1eaced725e90ede06283b713450f0e49c9274876f2d3c1159159076e497c5ec43b7970e0edc2c9853f175d0ede5c3950117a10036006845a863b003418e43a7801a387206fc00d01bd0d5e00683f8866700348824329801a2fa205cc00d01710c3e006908e8603003483d42ff801a3c6217cc00d19490bde00688c285df0034813429f801a429200bc00d002d0a1e00687ae84e700343e9426d801a1f5a12cc00d0fb5095600690a2848f003485e4235801a41e2039c67d00e50876a8a8a5e842b165ca72920b0dc2097c1ea41f1ad9600120efc14b2eb1077643084c71cb9076e518800483ab132481d8ace837f0ae482a41a78ec20c020bcc609264d05b631a890482cf059c17882f318a9059e62182ef1889045e75f88cf05e23b12074c0f5224d03367bf86a11ed502c6170867b02520edcacd40af86de0d5a051d3191ffa5112040d27b12e247ba03fd27b0e5e4ada03ec11d00c5008e3709686801b003441f8023001a418c4644023801a55a401140258112210a011c023004a01fc03e80a300190096012800d004601fc020894880ff009403f800d20de0114458800d02ea482ca1688d080ff01fc01192f51ffa46e2012c00d01021c043b986d11aee008c00680810eca34043b986d1008a0094047c34506f5009601288ac81031d4c006407f801a02bc03f9063126d01fe006807f278213aa03fc00d004601f468080af00fe24c42058d7680ff008c03f804524160a0c13886732c7e0204316842d0d2639f49a79351036a11746d34081a41609c41418673085a1a4c989862f09aa1374a0b93510b065d6203fc07d008a01fc040808f113622741bc8412804b482c12f827d004a220a047c04500fa00340118d01011e01fc0409203068a22e2057c00d107e008c057924d25ea567c90591b91baa27cc93e9157046902be00680230147340418f88cd0eb2028c3648dd509d5028e3b9800c80fb20fc006404f82ea241a012c07d01020be2011c00d004618144794023801a3fac3bb8175117500360228025009e028c011893506d623ec27586e3001a23d4a7a88f2801b0094022804f00461844006807f00fa52bc92e4025a3f2003600680b110d6028c437802510ca008ca3080ae816300340228867004a219488f825f04ca482c43d40afa4aa21fa027c00d014601fc03e886f009e227a012c025001a01fc057861b10f102be8fc8025014601fc30d88f4809f485447740258a7e0094051804f022e23ea027c0a3001a0094437804f00461d2403f807d0f465afc82188ef11da36e447b920b050e485444f4025a3f20092056c621247d0096006807d004a14fc43980ad23f621fa056c00d0a7e21cc044887b00461d2403e87a32442367429d404f887610c402791f90049013e05180cc804b0034051807f010221b492b886e8047028c47e800d23f2))) (q (ReplayFast.packedGroup 6 0x18c1758ea31a9e1e743cd826304120ffc386805f064605b420d80af21060a4a040c0632b3e0c7a00ac0170f461d6c031896d002a0d7461094610dc21bd404080170e9248848978565069502062fa879c80c7005c0408063007a265c3ad86e3278e41c4b1984430cea1a1400b8749008a52b41bd8229241646e451b876907e20e0c7a4928c80c70c7c0918889011e020400b8103139e51844cb81f700c61b8c38692930dca0d0c20a845121060962081c75b0cda119c9e492d3089a491c9b0847921ba040c37686eb0be20bda091c31f011e1a6c00b8a4904ca048c3d1819f0dc21a7434f871d067a4bec16686df0e7649f482a81bf05663af20cfc75b11461e6a047c081008a270c047899703ee0f7a047c04508e6005c3d19461272228bc83886e1293a1c72040c0810032023c0cf8a4b03a60c7c00c801708061d6c4a885fb0f4a0fb4517834d0b62488c1bc8a37085a3aa20e9c0810032023c00b819f149625442fd92ef0e761a4c168834c833f02040ced4d5002d023e00b808112a217ec3d2834d033a0c7c824808e833b005c01e947d132d023e4cb8081011e22240fb816d8dc61d6c3ce870b0f3608241ff870d06460c02047c08f002e048c18f837b081a4bba091c1f71491023e00b8951080617ec3d2869b28c20d9c1de872300f61634ae086610a7e2e22040c01713c6020418f80451476292413281f728c24ec2040c49d0d0a023a031c66d0dc61d6c35285731fa1005e031831f002e02040f540b1827e39ba04ac433084a108c69c81a50a19020641f801680c7005c41f8017008a1a1411487590eea1a14114834507b1005e0ce801700c62cec4cb80811332025421f80af15723a8409140afa776003204ac01700c6265c057831f13fe0e141328094815f02044cc8063167602bc21f80b102472c2c12d8482815f27fc0318017132e0e149328095802e265c040899900c62cec86492a705ea2c2c22182cd015e0e4a040c08100c60d92040cb0b012a27fc0408ab900c62cec080c679209502c6040838f033d02560318b3b002e265c13a8081071e138a040c01700c6265c59d8081070a4372040c2e10ebe018c59d8017132e4eec9e380050dc25b2a031c06313fe006452b8095161602040e940958032295c058831f012a006414a40b18032295c00b899700c627fc924944719464a7455c406380c6266400b8997069a228c3ae8011161651f40ed879a80c7020418f80631616005c4cb801914ae064455c80b1288e27fa058c43905c20d7cacb825f01623a8c00240818032040452b40638032295c03180810203011c04ac345157102060e989fe80c7006452b8373002e10e41ac83952192047412f8063267e0c245bd81390106025416f920b0aaa12f40b683a2802f0204080911902022cec04083830692266423d89ff16760d244cc8017173204040228a57075e244431f84e3023f08ac132904b0cca0e641c98451089e048c08f872d0e520dd423e868f0f360d5c1944349802e2e64080804514ae02041c18433069227fc062863f063e09941c9872f0e52186491e94da8693040474e8080850b4354a6d41019572040400b8b990ebe18fcaab879a8203005c5cc863f099d02065858081020227fc00b836113320a141a4436196162e64b28834c8693096c59d8b0b008a295c08089ff0dae42244cc4101808a295c585810103a738c418f410182020ebc022819f8d0a138a080cb0b0103005c5cc895b1571005e0ce808113fe18541c781d3038218c41a4831f04ca0d84204853f086606b42a2806704ba005c2dd8e631e2d005e18f8911170e0e8c270868f284238e4338866f0202049c0cf9097002d0d8604089ff06920c7c13293c2869303140e9c34915720d140e9434983a61a141c78295875e138a0e9c999010227fc18f946327ee2e1a040c19d03a602044cc8b0b06e649ec5c3908910822cea0e9c43f01022c2c1b990c904be0d74184837d059a4f6459d87a703a50206218853f05c2020459d87a706c202261bf941e810314fc044831f08e60a544cc8081170e485c2dd862d24750a163d383610a05091e10385f3048d09e6072823484bb212c14640678712019a05dcd2b0519009605d802484a717fca4a424d8c7a4aa4698905e82c3182c0b041e19652099451c41179d7e045c6bc8d9483a70a14243415b8dda0bda01ec3e1007903662f586428153030c0a28279195900f6054853f0f4600f406c82b90f061cec34980a90506074ca56815b05f2176c989415b807a51841b3834881b300f406c94ad06aa518412682ab080e0b1a06cc7a305760afc8e040a98f46093403b80a9007a101c68c873b0d2a0aec7b5803d17121e8c0e98d190e761a4c7fe8440815352b401e835528c2093415587a303a6056cb11803d06ce51843d181d302b60ae410f878306aa0da43a580a90a0a59648ec9150815300f41b394610f46074c0ad82b9043e1e0c39e82bb295a0d5412682ab06d2567c3b7874b0d0a1c0405481e101b205ec1cd933d047e06bc26e421f841e561a0f0c74b03c23d1a054c03d2b3e1e8c15c87830e761a4c0e9815b06ce02a4858943c815302a4129906083a724fc15c901082b718440ad87a31a321cec3a8869504be4c4c29f804528c2110c126868503a6447c114821f09ea55ba10fc4850f3d074ea87879e82b7101c0ad40d989da) (q (ReplayFast.packedGroup 6 0x30642928c1c80ab048c02a807518fa047c6454075824601540ce874b0e9a00c403b93ef22a90156ae28031037d00d63a587490e9a5b9c5ef4031806a048c03b874b0e921d3c0188c611916014c1018055045a01d413282ed1812315c1a08fdf07d22d9a03ac077024600d40188c8b00aa0abc3c9816d00ea0c2202ac12318de00c601a8031020e015403a874b0e921d3c0e980530406001412c83ef223e036a12cc2030e9e1d2c3a4805300ee1cd41328c090e121c0c5788c6683a701dc6328c4b05da316a02ac107006a015403ac3ef1fbd0156018807702460154b8180350f260c240b68c651896316c03a92a1192105b63a58749040643a2083c03100ee0b2a045c74b0e921d3c0b68b668063015401a812300ee0abc0458c5d055e31d410195c504961c2412c82eb03a6041c1818c69185a0c6401842598e921d2c60487910e9a1d3c5008e5518d615a45d541078e921d2c6048bdb0e9e014c12f87910f264324596841f05c228ac12e9463020d074e15187352c0d022e01a87351fbe27cc36f405580aa0abc6094055806a307410187490e9601dc608812318321c24604874f0f26303c0e995811ae60c4201ac25900aa048c149825b0d5e322c648803518960abc63a40358e0e0c6c3a5874d006a149c64084e119c215240458c32806b00d43a4874f0e0e0ff418d874b0e9a28141328c0917ba1d4c48a425b8246015412d429380aa307212dca850029096602a807718c9015603b80551822048c63082498a66005202ac123049201543828709191a1abc091808f19050156124812300a908b662382af18dd01563a5874d002a047c2908533190631f48aa86af09c2338402a8c8d0a9230c41168c468493048c3a5874d18321c2400a811f0a32305460b84e119c245543578549181a015460f8c0f045b0c6c0454229854a033a101c73502ea115c89c41239132048c00a8203045a155c114422d8a5214b460d4229982a14d463f42038e96005444c874d09c2407c42f41d3981e1a2460a416780ee059c6158c2705da30a2091c123113230746258c8f03a6005403b874b0e9a14ac28f8c7b18be13842b18549094e30ba0edc0150c1e5b7a0e9c57b002a45ec11241bf80ee0b120b6c265148d048e0b680550245036e3a5874901b5067e95986de82db005480f81da82471d2c3a684ad0aae13a2047c521002901fe296801480ef407c03f816d00ee074c3a587350e661d2435c806d0e2e023c60b82bb0245023e03b874b0e9205b4036871703a6005428c819f183101fe0e9807e80ef074c03b807f856a0acc609407784061d2c3c5874900fe0afc047807700da31d2047c203011e00543a5874902da01b4627835d000a1b3c512416d82da01fe0e98c1d03a6407c60b80150e961d3428c81bf00fe3062101d01f2909074e80f806b011e00543a5874d03a613842a48203150a158c1d28c3284071d2c3a684e10a92023c00a85330a42320c2b183a5185d074e03581d30405023e00a874b0e6a1ccc3a6874f05d6023c02d82bb291a0ab4a78850903b5089629a96f2842331fc2968c8e83b708440e9c1bf1b5e305a0dfc5130a4230520cfc2bf18dd067664185211915047e29685251831023e08f819d011e407c091c0150e961d3464185250a6631ec0918c16811f00543a4874d203e023c63d852922e5067608f901f190d047e00a84ed023e01ac2908515150a023c640411f823e30740b6c2bf18e9047e00a874b0e9a144c28c811f18fa3064091d14502b20124985411f802a147428987490e9a023c3098c7e811f1d2c3a6807f8aae138203acc8b183a005454285070a4e3202031c2db2c020c3200ac063002a361c00b4015824601d4031801700fe023c5bf863f19de011452583af002a005c208811f132e0fc41539015001217ec9c192eb0cc619844c78b6f045a08942c886ef089e095208fd459002d023e047806280ff01fc03a8063008a047c0478a4a823f0c7c00b808f120227d45bf82650c7e43241f68aff072610441c1872f0e52047c30c94db131e065c38c408f875e023a091c063075e005409140818892120a03fc01500fe018c0228a53075e1a141bd407f80c60a2c00b407580c6005c1f88015010201fc03a8b83166e08aca08834c80eb005c031808100fe01d40318045002e28ec82584431c6a0c1203fc081008a005c4a885fb002a33bc529807f1705020600a80170e9202043d28cef0d2e2652040c063075e005404081239706023e06f834c8103018c00b808100eb0ebc00a945b054e40543c6800907ce092414b90930f7617ec031801728c2265c1a686410eba539c0b9966f00ea33f2040c063002e011400a8a5312c633bc1538eff0782011418287fc80c7005c0318cef00c602041a6864115361d7c00b879b0dc21762040c8bf00c6005c1b5834d01be2ab2031c015156a018c59b804505b2294a031c015156a067400b87a5002a0064529834d0ebe2e0c03192ff1329018e00b80150e921a5c21c8289151e2e5200ac015132e005c3a4808f12a21e9400c85fb0102018c0918697121e293c10e94c28247006451b896300220d32031c081011e00544cb86e30eb6018c34d812327560c4a091c019002e1e944cb87490d2e537c527408f810200544cb86e30eb6018c0228a3b27761e7451784431b9a0c12040c015010207dc4cb86e30eb6) (ReplayFast.packedGroup 6 0xd401280db024a064a081c10305b1064e82589352811036e01a92d30456072c0cb93a5209640b41ca94e10886036a01ac143004a24d401a8411006a26240228a43024a48cc5a8416d828651840124143806a050c5b08035002a183c7f5883f1545050e0838015136a08aca828bec826b4c345194107a5fa0052012c025020e2c9401a8b5f23b626ca083c035004a041c57a898900222d42083c025006a04d44bf8143136a041c2348449134e19342038f54820f009409a814312fe112401a89a70c9a041c7aa80150afa45f42cd936a8287009409a897f089250744d24135826a51c411591bd13ba567c59041358456040623c80150b361b340e840a7a8de29b2018d3eb26c100960808025006200d402280a72856290a053c03506e250ac5af927b08220dac5ae947d16a100960808025008a28cc01a8aa315ba08ac825947108862754904847d06de0cf41004031806a01140808025014e2b74601803126e9029e01a8045014e290c5b080311545029ea158adf28e2167c4ea80a715b100c61a28030820300944b9804512ca00d44c480af136500961c1883f004a26d43b48101020e0f6c9dc8c6d084904062218025006a26240a18101254e2572080c00108ca118c2218035070648fc0c98fef003600a43989293136100960008143006a20fc1c18135004a2d844f5816d0886118c232923f03263fbc00d80290e624a4c5ae4025907e050c09a8383020200940df416d87064d4c9dc816c837f288c0df844325260a2c50f41bf8ed20e0ca2d83f10f1e174c1ed4101845604045118a1d0ed211e422183f11c6a35ac50f828f0eb61afc4ed416d8ed20fc41ed4135806a011409a9471148504d601a81bf02da04d20dfd47116c104d66c39471006a2d6c09a841082db49240b3c6cd0029050e01a8b5f136608acaa68beb2a060052083c3f1136900d608381430ea61d9401a414382ce00d40228a7d136a05b459381bf18061e9c21b83eb0796110c9648bd922fe0b348908142837f00445f6416d82ce5bdc01a4167806a059c6019119006a2c9c0b6819d944606560228e3114f9059e511804514fa00d40b3816d808e2ffa0b3c2651d464324002929d164d00d6022810702ce29f456f816d17fe531c0b3810717da2b7c3af8035136a57a4a3e80110f3600145188b2682e3011453e9249144505b6083816702da2eec0228a7d15be26d4a5a8bd9024a0dc4932839682db059c083817082cf015401a41238da2005201ac107024600d4601859f17f900d609181670b3e41bc6ea803517f5059e0918167020e2ffc50381072991048e0838123180605b40838bbb02e300547878bec8247059c0b885c904be567c88f897313aa048c55f4183868a2b720b8c16d15ba46e426c8bd728ba00520b6c67529a20f520b3c045020e28cc53e804527ca29b2091c0150b260f0a083c015008a53540838a6d0246107453d412394ca00f49a68a76820f0054083812302ce05b401e8beb25fe26ca0b6c015020e048c5f392ff135d059e00a81070246101498187ff1dee0512091d4d517a62f2401e8166820f53542028015020e2f240918167883a2f5a091d30317aa1b0c524896d141d041e00a84c9284640ec4d240db86de2a4c9a989d481172f9c01e8bea80ef1e74694806880630ebc2cf803112ed01d601382e70712019c29f940080ab095c00a40318eb21dcc1d7807500aa01dca27828f01161bc488f825f00620052045c44d075e167ca0e94ab17dd01de1d7859f008a50ac4b34055a1ba3fac2268055075e167c022844d0ede0ff41b8832117e101d696f80358d920052018d20b0b3e1b249f18ae0800300c43a5874d006a0004036c0492e81000606d800100621d2c39a87330e9201d4045806c80eb036c0188077002a01d400087350e6632042888c87011638ca03bc0db000200c439a873300ee49f4045c2b70d6901de00080770f161c8400a80750e961d24a42806d190e145c6454075800200c43a587350e661d2444c8035191e01b435a82b718e100d603a800181b600c401a80770f260004188818902da022cb68874d0e921d2c5ef80771892323cb6d86892e12048c63f408b81b600c401a80770f260004188840107de0adc073830905d605f40b88189030600540b687910e961d243a687372da231046318c3b18a2209463c8f1124f218acb5d81952bca523a01ac2bd0061000601880db031200540b680770e961d243a68001006a289c50984c92da2323c63f8a2d02465c2201ac1830062036c0be87910f2600043dc81ed08020fbc0c4816d020e022c0ed807718c60674176927918b1000601880db02fa06240c1816d0f221e4c0f981bf02ce000408387930062036c0be81830f2207cc0b68035031206fc3a4874f04ca0fbc2008969148e309493c96d10339000603b8c35186e0bcc00041bf802a1d243a6874f1426076461c85ff1435060e06d81830061067603b8c7918c611d4620416dada248c2091c74b0e9a5bba08fc523002901d603b96e080631d243a68075002a22640189159190a148441740319132005403a8031044a0842018d1890061041eb688c4881b71d243a691590e921d343098c7080eb1d243a6889922b2306a018c03100ee5c2202ac70508d500c600a803100ee0b143a5874d00aa01d460a8123183252342558c170a32307203ac12300aa))))) (q (q (q (ReplayFast.packedGroup 6 0x407c01881b1006a559c23840358a7e57dc0dd878d241639f47598031036219d40cd94ad004a05342a18f1300461ea489b849b030a08f411482c88063482c33a819b0a7e57dc73e83f7295a3acc012901f0a863c4c011878d237223c40189359055a207c64a87a880631e344789013002a1bdc3d48655103e086c24d80c7057612ba012c78f0f1a4ae414c9416804752b433a853f2626151433a831d073d001e01a802316a2001c20887ff0029001e01a8023000e00c401e8b5f002a009430893e929b204fc5a884d905fa0f4c30185a30b3610d45ae4031806a008c5ad803116be001c01a8015004624d40538b50806300d40118b5b16a2018c5ae8007006a00540118030814f4d342084063806a005401181e516a100d60038025087200d4a6a828926e62f2201ac063000e1e940128439006a005411c8405094a0cf40538cef106205145f586c71a45029e031952b0029018e0318007121e0092045d5d10029018e0318035157e2c448408bb080c7000401280070f4a4cf421c8bb126e60a2201ac00707da008c5a8800707e21da482a8b5f083a0052018d34d06d61042011c045004629b4018946f146500c601a80450062008c519800728c229ec03186e10dc65a1c53c4063804600c4519800728c229ecaa58014809f18048ad920f00c61bfa018c023008a029a011c023020600c2011c007009e51840278023006200540038d8717ae4d345f540238062059c0278031016a022c1a08ced04be005407d81230d161caca488bd500464bb2091c025097a131c2648ba91962283a07dc6e325d902d600383f31f160092045c0070062013c1f9847d08ee1c4438680e3089e11443cc86e30dce09540048ced04ce0ccc3268f31056a33ea027c031000e013c56e8935002a0754563404f800e013c56d836b0169013e7e88641159d00c6012808b027e001ca6c93e90c2200d407d8acf009e00c401e84d905fa00542cd85a315b65634301843481f7022c00380af223e4d8412f93eb239e5532045c0fb015e001c07d946f011503ee01a80b5958e037c56740558d8e0052027c03515b1010622486d6806b001c020803528c22ff201ac041006a001c01e959f1441010601a80552b3e005420e8a14806b00d4020804f00ab00542cd950117cd013e00a80010682001c3b48025009e1b1c23b844308920fc41458b2307064f846b591b9241606a407d404f86820bac003847307e23ccc14588c71f061b8c1d54041806a2ff400394ad074200045fe80070ed200941c186752372066c258808b26e63cda01ad461000f009401a80070082013c062805516b655a456c4055800e07ac027c83f000d00d6003883f000e013c01a8bfd09e2013c0208add16be011416c8a7a809f060c0038175006a1b2c56c804514ee01040578b5a806b0114020800700aa290c905804f00690156003805502e220fc56e4055808a01541a28a7a80ab1134acf8045068a4a9c4e2404180aa02d40208b21000e060c0ba907c8083010400340b5816a0154003802503c62fec0c186c514062ff205ac00720de001c02a929d1a0237540918bfc80ab001c0128045016a031402a8a7a816b02d40b8c171030741bc00341718246001a05ac025018a011c0c14007832600540b880b517fe300c00382e9177505c60038bbb016a2ffc263825f004a05c421f835d0622020c2c985548327064c56f804507f1064e0228a7d21922c9c0b880251d42011453e90c9164e05c474e802482e3011453e8007177602d45ff8a2304ca0e4c396868f02db131c00a40b5816a300c0038bbb1272214a05ac0c50049001e0128007180602d40628bfe816b00040038c03004a18dc91580b5164e2d84224802502e2288c36a816c82e302d40ca8b26816b001c6018025018a2ffca498a23008a29f413280b517b20e4c3979491002902d60128007180603145ff94931446011453e826508160e0c04a846508c64ebc29e94bd1e2e0fec3418e2f0dbe00143708bed034e0052037c4330706450c211957b27c1001e0038bff2372001c5ff84d917b212f400a825317d9001e0b38025000e05c46588ca704be163438581d105b6206408e806f19b229f2003c007164e06740038b27004a0c54022819314f9001e01281bf000e02d404d8a23097a4d940b6c04514f902d6003816d004a1c0431b81d30a7202d417280cf03ae1ea205ac7f314460744386833d0169074e0b68701004a02fc0e982e70d060e24a53960683a71ea4219903f047606a499b8496800f009421986371962288c0e982e705ca14f429c80070b1a156c7f18b61008a29f40eb90a72a32125c08e8d6083af10cc11993ac800f05b4012865720d2001c8a18adf008a511c53e41d382da009429e81d10e1654bc2c68b610cae41a404b853915d9074637086e303e106fe01284330c6e06fc00e801b1a5644ac425858d03ae069438590a70dc21b8c17281f0837f00942198685037e288c7cd853d08264ae42218429252606a40028db10dc21e74a97875f16c24a7456f41bf804a026c170912f0a7a0cf495c870d247e1b84688419380fa40b20b6c001267a00920a1c595002904d62ff801481b7132400a4035868a2a8a018cad9007a2b72012c045006a00944b2822b02da04d2012c035004a050c01e80db28c200c456c40db804a050ca30803501b6040c4b940db8286) (ReplayFast.packedGroup 6 0x5225bc50f002912c628c8014895f145c00a44a98a2a0052253c51b002912862938014893b14ac00a44978a5e0052247c51d0029123626080148913149400a44878a260052242c59b002911fe288801488f714a400a447189ea0052236c603002911ae3048014800f18ac00344678a6e001a232c543000d06ce0d9800688bb1514003445b8c42001a0dac1b5000d06b60d6800688a718c4003444b8c5a001a123c573048d02c631a80b0888f03543e743b7885a1232010c0c9004100ee01e83b6802700ec009421f8912087a220c03d018910f605f8a8c802f169c00b41c785d6071a21bc4311f11107e21889d2881f139c270414188620502174c2e907fa103c370841f015a3f6220fc2e907fa281c20f440f887a0ba41fe8a07081e0c02174c4370a7e567c083831d05d2005221ec75d069110eeb438004886f001c21acfdd0691103e207879c883f0bf420ec3d1060110561fe84150449106e00a86cd29a2041a20ac4150029106629f937f000d10562cd8c050691103e221844927920bf46e682f8881b00546e986cd020d102e969831c878b0994a9786e1078a5b2a040c08105110ffe181822b05a1036606c840b07fe388a205c69d091d036606c8e230bda3efa204d16d01510ffe3e285ed0d3e3ef21fdc63900290b4e169801487f30dcc1b8829887ef01dc1a6909b06950fd618e8265063d080ea1781b882ab10c403a80990abe00b4101810b02a902b61708431015a50a21f5c593002902b617084431c5e00143ad879f0f3a18ec37090a9241e001c3a18681015a505c75841cf88860e0c2148477032e0a2c1be81ce87cf567c08343e58822412c12943e181ee031411f411b823640021ecd501002906ae0d5800687a7436c1a543d1a6be0d220ffc43f03fe0d24040834a83ff07fc1e5c10326be0a621e4c315063251bc19041ffa6be0bf20f1c22b03fd041e08381e283a3041c0e84277820e09da1dbc107076d04b6083812c83c3041c0f043c3820e57620ccc10703310f0608384d0848b041c1224147820e051a109c1070425071e08381c682cb041c0b241d9820e0762038c10700e10d3e083834e800b041c00243bf820e56021d5c107253d0e8e08397048273041c09c43a1820e29721cfc10721290e7608390aa870b041c689437f820e12821bec1071c410dee08395a486f3041cae94375820e52621b5c10728e50d9608388b286c3041c4a9435f820e2f421abc10717f10d360838ad68697041c58f4349820e29d21a2c10715f50cce0838b6c8653041c5d74321820e2b0a18fc10714150c760838a608633041c5dc4315820e2d12189c107178d0c36083899c860b041c4e04303820e2582180c107148d0bf60838a3885f3041c51a42f7820e29aa176c10715510b7e0838acc85b7041c50942d7820e28aa168c10713e10b160838b14857f041c4f042a9820e2cb214cc10715310a5e0838b18852b041c4eb4293820e2baa145c10713150a2608389848507041c50d425d820e272212dc10712d1096608389ac84af041c4bc4253820e268a127c10717c90906a7d9046847b1b0c00a423b883e4f7a11ad1e1000d08b62dd800684530e0c06341a184be0682112c53f000d068688f90c90341086e33d80bf01920b946af4175818e456caf5843105c205d20d8c10f088616b41df879c820b04140d842119a3e001a101c6331209080631994ba83e7251400341f1867e111a0f5c31b04690796262801483c72fcc0f285b903c507960f281e3800e14fc0f141e5a7ea2fca0f1cbc117e6076e787801483af1e9c07d41d5993a43220e9c11b244906fe4e38125142105e61e480148113090400a4077837e05e45ab946115421d7c0228a4100ee074c5a9944713d23084370879b0a7e53e203bc1bf02f22d5c3d181d513d20b5c0a2946106ba308455086e10ec601dc3cd843105c20224a7c41d5837e05e45ab81d528c22a820eac1d316a60114a238a4082f300542cd81d316a61b340df817908220dac6a7814483a706fc0e98015007a2d5c29f859b29f23bdc33081450bf6541a0e9cb3f008a29040e989872416097c0df803d16ae07542cb871507322bcc08e843307ea001ca7c937f038610420eacdf921922bca0e9d20b04be011452081bf23de104488f8d87154106fe0838b5880fb4324816825f00f900060009338837b000435841bb80023fe20d8c0010e61069e000847e833b0004649419580021aaa0c9c0010551060e000935a82eb0004a33417180025a920a6c001232904fe00095a282670004ab1412380024cf2082c001251503ee0008796818f00043a340b596265a1a053c62f000d028e200924d0f4e4bd41b3857f222e5704a6281052ac90096138827d05061bc478984bb261652ac69a901f004a028a031d0e705da4f6201ad1cd211500c63b487828047001c01894ad004619d40cd930b2371008e000853f037619d43c68035241646e4315824f00461db4000853f004e06ec3c68035237219d40cd82f9241618ac127806302220f5c02381bc80c719d484583d1235e043c5df40358a8600d403186ff01921952031c5430a7e0e7201ad59f0a8646e429f9037004e06ec33a80230dbe00d408789030b5900d633a86df237240dc3d48047000200a401381330eda195440f81af07c900c6003963f241619d40cd853f2bee39f41fb8eb3004a)) (q (ReplayFast.packedGroup 6 0xb7c1d1832103ae029c2d9836b0ba10e8e14a88e726f90e7e12b80af05150dfe194812506190dd67a684a91e9d0cc6242829285bb121416b42d5820e4c546ea8004846705b498a420f808a0be49b0830083830c0417295590395061e08383bf09a60ff20a4c187071e0b5c0a4810704ca43241548067073e083c42e9451038239ca107c2d706260c1404282d507de08ca0e0c3ef084105260e081490609070633a818706660c4c16b81c1010a478c10797290272168c64f9275093a4eda107c313010a0b520c3c31305ae061c1828085041e478c20082d58272168c6cf420f85ae041c10782a9032208ca107c2d7039b38c40834187830e0524083418780060aa471882d68293000c38a82a882670ff412e8019245e0c02073c2d52bbd0306144829725fe0d2a058c289024a0a5a04ac453012a471431a80950006114c14b8411089202863cf87270c2d025e03b8357254e0a0a04ac63f08a502460628066800702840339265008a024431a80670882000c0cb80e70c7e4f3416e83488123061c03384410f51019e2408433020e019c04880e7008a028404a81492a9e18fc0a486350c32065c4268065044253348eb40958292041c1fa863f07d6070a048c067008a039c04a809101410256013802b041d024608380eb01223fa4abc4091886a039a033c0c10a7204cc09187a90866025400e868300ce0b9c0d2848b294a2bbc04880b0812b14f409981230f5210cc7258f170e821d1404b8095087a02c2099c3310266039c05081cd081a13320e6c331039a0284240838f06ea016c6ed842f082602445cb437581ce03ac0e6863f020e05741328edc86630dd4240819106620c841a682930b2e539caa395a886eb1dc40504331820e03aca2381cd8662073424081912a8d07361988107008a44041a483a303990cc6099801980321052172c2f9089a0c02119d4470525086e3718004841f00b41738db10b0a3312029c3fd000a014c1ef41ef808a0c020d6c045069106a69058106834f079481c40eb81d60cc40d340eb835a120407381a905b6069c1bf863701d506b607394c3090228340d4c481034e0644aa38481034e1dc416b863503220a5421980e7000618fc0d4875f29be1e6c00286e10cf6086c29c8bc3046632f20d3c1ad0f52039c38081a7070607bc3b5867b2996031a0f7c383075e18fc2408433000a42a42218425032e41341c241a78902031408381a705a106b60c380a0834f0a540818179808a097207dc4cb12350286073863f0141030631b80fb018204cc00140c182461ea4062810701f603040bc937f01cd05e624080e708660b6ca2a836f0e522a3c21240fb89ca039a075d5250005039e0d680fa8183011417b80c1032e47d40d640c181f6011431f91c505ed000e24084330006030411c8539263502861ba8616800710cc24082e5046607bc426926b0006039c07d8091198a03aca1c80a1034e110c31f91c51a5e436c1af40a1886607bc93584ad096605e4906849a800710cc033800301420edc1c584fe81f710cc22980fb05ca119410742e588660b9421484270e865c32107c45308ba10cc033820f109a3cdc95c802d085208d48a4899e841f08cc3d4823308a610cc10780f501ee02f42198495153a469224aca9d084d083e0678495041e596c00342338466293210ac295042a0a4a210c29307fa0efc88f421585da085419042dd832e43bc0d640018c6e0b742199381225610840008f3689d7000475844e98822093c05782de8903120422981ad08660b840dd842708ca02b433387a8890310cc27282e1247e109c3a18443241e1b8424044e5832e186a26fc04505d1136606d810689ab12242438de51c66378a179c0db20710b5616681d125c1050e1fe81430639030e6cf8f2d05e63b32012cf27004a0b5406144d3a7ae0a4a012c0251e4d13367ee8356804b15e401284df020e136c26680c30b4a134ca9886f12189134e022858d097a11be237854d07e900962ab80c309a6041c012938689a71a14b4e917726151336061863509a6007c26d81490fb2133478981ad086654e2269c0c309a60a9415084ad0882139401685632b664eba269d18910d2030a237c91b063a043e12e927504b5030e061810f09a2136413484bd08de134418a80a3808e028a237c58d0a990f8612f933e821f043c23980c3000a194426884d904d257f406283e108de0f0419083ef063211c4748446f8186134413480c52b3e043c00284bd00aa16341ec825924ea0e12087c3af08e6030c26884d904d23e1cafe846f021d030e49a94d50b4618cc894826909aa0ebc269865109d2138c308916d1bde030c27344e989a609a4274844d09a913a65b4823d16c9139e0a2823d17e1138eac9814b0b55135626984d5126a361c134823d15c50ef620183bc89ab134c6c3893515cd134e0b3861109a61c0402a85a309b2414c57044d38e02168c26c84d309b618440b38055008a29fc4a88b630ebe1134969811d1c1e536c11644d1800a08f408344cf894e3dd2266c5791989132602284c702da1a2a263c31d24920c7a25fc64108da4e0a0e6d03905ed072e12d822b097e07340e5811d044a18fc92f91f50c3217ec2d082f6839b096c174825d039a0c72262d315000912fe12d822b032e12fc0f984c1869244049b144bf84b60d2423693b2802b13bc00a44b989e6) (q (ReplayFast.packedGroup 6 0x36c056407d8686089c23e40638822013c129908905ed013e022809f009e03ac031807d012a0afc16d825d02ca0dcc23b8479072a432419f81270fe20eec8bf8121088e4b9c3849170812b01f402780eb00c6025414b8129000a47fc1f341298696044409a940e822358fc0834095812a0ba421f8105013d01f604f804f01d601f404a831d058a0c7c21f81058892183204fc04f00760b44048c0950f5206ea027c003009e07bc1a280932191013e0018063009e024403e834108ee11241bc82c5068211dc224809f24ca0d0423b844307260dbca2b8110813f0e3c08381e101f502460318003245e024203ec063013e011403e8105060248bc12e4105820a19d42b0809e82430b440f8880927b1041604f807d00c6041c082826505b60b441dd816701b61a2a082d0c9013d01f6022809f00fa0ba204fc0450076018c027809f02090446002805507bd041600182bf00060d1417e81051df2041c1d083c4820b0014371822529ea0d2a04fc0632b3e041c04f800519461b8c751825f2612252a04fc00305fa0a5c1a28161013610fc00182fd068a013c04a825f243a585c952811d2472515a031c03b038a00ec19980030552091403183132192097c04f406385520dcc36a93d9219257cc16b404f8006013c01d84e906f600ec082804f0242018c0948111052504a601d804f020a04c4094937f025904a6082803b009e0dec0908131052a0c84abf812882630dec057806386660bb43af806304361e72094c79d0dc245fc166965f020e132c903936482430dec01d8105009e048419982ed0ebe1e7437086e322fe25ec002412186f60414027843f012a1832088c1d505ad0416027803b05520d140578298809f013c0018091808a0bf2027c045009d018e3af941a809f0ba418082f900760ff422292a704b900ee022819d0076013c04883d105f9013e12d822b098100ee0ce804f022200ec1b990c9020a018c16d4105a1920dcc082903900c62832082c0630505013e0ce804f012204a414b404f833a00ec0278105284609640989038820b04141af404f833a00ec027825306be08ac3ae86410f361994a26847c809f0ebca11804e8223067401d804b0352044409081b328460a22090c17505320dec9b093c925a6491c16c90dd08f21914090815a8367012c0b0825f27f2031423584d12556041a088c1a9022206720d4c04b033a0a5c1bc804107c90676208803b00ee04662d89316807700ec08c82d10352104208cc03b008a0c0425e811901220d140ce90c88233011401d841106fa48cc03b403b808a046404881b3052e0bdc02082db052e00ec0e641b3836604620e7d08101bd06ce06d80c5020d06a6acf84d8833b097c1328699020d0586864812982ea0d2a08cc119025205841ff941105050586022816101a7034c12c8175a8de037a0b0c25b039608ac31d846b0cc5050679d81068253094c25f835e8233011402582e902320a5c84482528233012c02282e9022202c605892330695044602282e9205a0494224839d0905043666b8004820b51bc16f40d3824a078a05fd0c901620e6205ec32902c20dfc82f40ad82ce4aaa04fc24f06ae3fb4a079039065e041a04cc22b0511024e12f8265035102362388004810f0fcca2d87a3010e33f480f8f6d095201647938f62810f0fcc0438059011a407c67a408d87e6092480f8f66810f516c3d183f30b46021c80f8cf500fe155c7ad4087a8b61e8c2d183f3090e023c2ab8cf280b3016404784b119ed01662678cfc80a359ec025404f81be0962026c3eb29cd012e00b80ad090210c41708dcd1fb24824213838b0096013405e808706ba5582026cfd90de61b4c1a882cf225d012e37982e108620c2454887f306c6067404f845a802f120400b8383247e012c3f9804d02160144027404d809644bc3f982b9009644bc1708431002e52943f982bb070601340c580f510260ab4b23404d80961fcc00b8383247e1204088827b009d012e00b82e1086237342408083009a012ca328059013202341019561067a073a02cc481002e012c0268383247e0b8421894a5009e046408881052c0e591c02c8093017e0a6c0c540bf856a0ac43aa4059993601640c5404f870648fc1708431294a5014800960701a60412025c383247e0b8421894a502160504025802d200201d4b03876b02e901361f78017aafe043402795930902567c05f82e1020e10c409487552ac2097c02680750a7a4ae4016923f083e042c00287e10abe005cafc82e91d460c1414992bf049d005e15e801682530434027814b08860b8440b87430d5904360278481017e0b843f9912f043e561c669821905760ae4086818a809f120417084311fb2465c21386d90b0a013c170919707120e2c7ec85850862109c16781290366027c04c8958813f027c00f8cc482530b848cb838b1fb21614218842702525a9c80382252ac10b3e1709197071610c41b58426817f0b8421880bf07160e8c213835b059e0dae05e808d2d4e117495c435b85c21d0c36f915b009f10c43f9912f055a401c1ad804f02520dac0d943a385c202fc3a186df22b610c4ac98bbd10ae45ac0f982cf0fe644bc156804f06d71a1c67542cf82aa080a05fc2e108620b3c9048cd3017e561cab0912f02ab14f40aa4285871e0dfc20541d7885a075c053875f050906661c7819904ae) (ReplayFast.packedGroup 6 0x99c03e8377061d007e27680190096007c002805700e3110c1bd83ef2e41015e276801f000a005c0388f5705d6152402b80831a1612a425383a51b5a3e347a28f9e810718cc0c4817d0211015e17586330a920a8415b82af1a16015c25383a51fd23e7c0c08dac80e30064025972508d1007e00c804b08e201c41a581ad0032422403b4019816e007c00c808312b60d32041c0b70032007c056863f017a12144ad82928033007c31f8019015a0aa41a584850179007e1128083003201140608017016e02b400f81390162024c05183f900ea12f410880d30722538a041c225016e005c0568139045a370c25e801901621554041842e8183007c0888019016e02b411280b1027205b4049855502ce1a4404183e0803302b400f801700060064060867b05c2456c4f6853d25124ae40aa85ab0401030600c801f2c961b8400b8003037202dcabf80170f361e7431f8443089608b422e9209293e4ae200cc01901d501d61ec82130aa9006603a873f008a02b423980c1020e006486d8d2908da4d8c1ec844303f60b74242911106c20efc16680b905e9006605680450182041c03a873b085a02dc00b834906ae0a0c132841b0d22006425e811d021d030600b94eb003d01d602280ad016e03140758075023a061c00c848501cd01d605680b7085a007c075801700063f2408784db0cf601d40604019808a02b408380b7030e059c6b08018821f005c1d88c3d042216bc3a285fb0c7e0904198866081d7031400180ea81f7041c13283f50286043a075c0ad020e04e4073805501a605b4a18830481a7011408380b701ce034c18e94470641034e0228107016e039c069825b288e095a073c3d90505034e083816d1605031600f80ad002e19cca758693027212f42a6805481833fa495c80c6816f064405b40bd88da198205bc0ad016e04e400b801f016e0fa405e80c10ed60a9c23092c7018a54440f940c5845a112c45781b70bce2b2421740bd87d202b405b85a301790306a1b801e817f08b40c140bd8c7e05747b940b7803e19ec29e962081630c6419090810589028e0518348815b375400f40a5863a0fd448d405587b20c62028c44b045a55aa027d4b5002d007e027801700a2281ca5a84d1020e1c0400f8509000a0114112863f02ba01541d783e91ed611c41a48a490709028e17c908105f9015600b804f00a252e41128277000a11c40ae863f003e14242008f6a80a3013c00b801f0a12001420094b509a23db42388357090a1344083800500a245248078fb908e20f1c1ab405189a20014112863f1f8211c47e88356809f013c09c800500a20154049c3d906ad0146027801f0a1204e42d180051f7211c46a78356809f028c08384d1000a19b450384c8803f12b4028853d08ba057431f801f140e46dc09c8dbe803f12b400b85bd1b86100429e845d02ba18fc93e801f000a0294027405180a214f400280450b4612ec083866d09a20b54346816d07e9014629e8a070b45013e7b58da108e2084a023c0c9209d00fe3208282802f005c022804f069200fc38082f72202000ca74825b028609341124017809e011417b83490b6200fc380805105fa005c0838133063a04d49724017808a013c17e803f002e011c07382f880a3137c027c04f00a202dc0604051809e024c01f82e103a234a41af8259024a4a040284093815a024c058804f007e005c05f825306be51f4002929d05be0dc41cb80bd1fba089205ec04f071e00fc0e391fb017902fe02791ef04b2447c06f40b1816e0a5c02780b0816f013c1b980b7039e49ec12c40b7807e094c008835e815b013c1c7812105b5013e0278481015a005c1ac84010472126c22183d2815b5b5c027801706b210e418482cd22fe480c2218197047210e405b878d08bd018e02a8d4e809f013c93290c9007e000c14b846b090a0f0c330404f809e00fc083816719d9013e033810704ca0afc16d81cf050500fe01f8401002d00fe027803f015a018c12f80be809f013c00b803f140e031408380ad00c6097c216911928ea0664abf844303ae0a1407d90d906bd031600b83d5009d02b600b8a03009d018e00b804f1baa018c002803f04be041c268921e80c7013c02282f7002e281c12e80c504b64dfc112831d03ca50c201fc017009e482c0838045007e0bdc50382db04ca45643098ece807f482c08380db22b240e402780172416041c06d8a07140601141b385d503b2172c2e792ab007e099413087270e5e16d42db84d106ca0a1c161894f0fda0a3c1dc82f8809f013c001824f002e0d5c919811d10b20d3a027c24f0552073c1ab403b808a0efa00bc03b00c60714056804f0076018c1d5902d002e0aa2056c03b00c6071405681070076018c02782d7060a518c12740ad809e018c01d8305049e47bc027806300760eac1a3824e80c7018c06982d1015a013c14584112846518c8f784bd0281034e056838f009e018c1be803b205a005c1a24063809e02b40758063009602fa031c04f01d602b403191ef01a60c0a075c063009e02b41c7825f01d64994083826502430764919828281d702b4027804b01d602061ce808081d702b40318125220612f434c84d880c7018c02782530076005ca3882da80c702b41c78063052d02b60f78045009e072c31d82e904ba3f449b0800505f24a9c917844329520bf204fc46b012b)))) (q (q (ReplayFast.packedGroup 6 0x10400c8025020e05b4026804b03b61a3c1dd834a8023019c00884d1020e059c02a8045007e0fac7898092807f007c01f82c480ab015400884d1020e059c00f80190626335c1e44041802213440838167004a007c00c825f00820c64189846d0c8201149c183f5061a012c9fc81fe80830104033810700221a2401d83eb00aa01140ed855506960a0c1a482f122fd015602280670076009417481db0dae0d2a020c1070022097c268816700320fac026804b03b6024c12c93f907ed00ee02080190076019c00f831900a30f040384041808200ec033804c80830064025803b807600940ed80808077009400f84490589004600c80510096009402b8081020e011401d805505d2005c31f80110d16496c966811d0bf624a4020405780aa00ec31f81070d161c943cf405580a20064025803b003e0094083816d063236641624051808a007c01d863f02ba009408384c702da08cc348800526c2051c66b82a70b4604e41df8f070aaa090c388403b8032007c083803b0096019c02284c7009b041c0b6801f07d601d201dc045009a005c116844b020e00ec17e956d057d00ee0268017045a01546e184bd007500fe00f8107063a0fd4864403b803e009408393150d161a44002872500a211243cf813900763f8c01f4055803e009408384c702da08cc3458691000a1c9402884490f3e03ec01f404d80aa013400f8017045a370cb4e91770fb24c2a02ac04505d2009400f8107009a01440028233061a422416240518022006466b837b08d2407c7cb404d803e041c09c805502da1532012c019004a012c1a2804506020144145801f009a0c52028c019002e01dc320801f062a009421f863500960d1402283011a521b84816811d038606ec2c684a2804b041c00c82d1004a019c1a280451c620c02012c1070032007c18a801905160b4403b8d290dc200942c6859706660114180826528960bea012c01905160b440428550803f004400c8225003e01dc7ea85f6803f009400f805104b2020c1814051804a011402b82250c7e041c25f80508107011402b82250c7e0044083807d84ca492448d839308f64dea028c283249208ac9c184970cc9009600f801900960094028808100fa1124144408188920d2a03ec4bf00a3089431f8011003201dc7ea864a804b0064025801f008a015c112802508f2014404c8d9904b101c6236936280af007c00c825b060212fc1a4405188f2014c04c40418032012c01280511fba42241a54025803201dc14596510689007e112901f0c7e0574033801100323dac1f7837b08d23e52008c02500e2015c008801900ce007c08383cb21020bb2012c04119ae00640088091004901c600c80570022009421f801f002e18d408280768083006402b8011004a007c0028471008201da02bc01100ce0d2c0388057011901c6008806700320d2c1bd90da80af13b4b924025820e007c012826519da121c48d40258032004403382d1057e4d7c141401f808a004403382fd00321072008c045004a0064025801f05d200441458315068a01361b98019002e01dc1ca9651023a112c11685e30bf60132008c02505d200640258081004a0ba4844802505d2004400c804b020e0bac380834b00ae110c0818299069601c404640578eba018423b84790f3a088c113857503d5004600c80250096041c008804505d2014484482a90696040c3ae829900ae1e7494986e10875015e0838443089e114402b8071854e13b4675945680a7126423c40518032012c04040118032012c03b828b066600441a24025803e041c00c8017004a01c403e805300ee0a2c1998315008a0c04924826500a20bec38294f480a7011400c8443020e014c182825b089249241cf82892952328a029c10700a609d40a440538892006422182e505fa52a4029407d803201c40128443020e0b440b2828305ae0c0c2278451089a0a54022825d2952015e0308005194613e427b805680e3009400f8019020e01c4168844f08a2011400c831f05a21c040b6807d07fe11f203ec46f00c215b413c4071820e005c0388259008a096c1328fdd00a101c600f810700e201f402280a480fb007c0838045090e131a038c07d020d009600f80250032041c038828b062a01f6042816d0aa501c60838017209609649f88045089608b4ab6825a804b0064168904b0605007e00f82250c7e028200fc01f0032009403884b700fa02b4083801926ca4c5400280450de25a1c172407d80e212dc2b68025003e018408380190d1619bc03e82d105ae0c0c2278451010501f60839315000a1a4400c92490076011417280b5060101c6012801f00fa11fc038847f09da041c26285fb002e006471786f129020b9c0c9837a80fb01f40128019003e041c0519249015b0b44141844d08e2043414a40a3808a006412d93b7060101f6012801f020e01f416b9249038901f6083801f00320094038848d00c201f416882830606113c22884b90107015c0bc407d8032041c6a7870b2492001437087992d0e083a038c1070d161a4401d872b0e161e6430b8224804b007c276810702ce023c2438025008a07141df891a804b134401286f110d20894a6782b302ba18fc67d4025802e1344378822510d21c7c0ae863f004a345415b8f60803f13b400c804b003e134424784b100e2436c00c8077276e096202bcced04c6) (q (ReplayFast.packedGroup 6 0x3ddc8bd918d02963dcc3cc8f5080fb000c1588087056209440084015802a002202cd01f00fa0a3c04180158006015c80f8f670c223dd402c80810d42121c0b9817f030a01e46cf81451eba38346f28e9324ce12e400a85490521020e9b4800280fb000c7668057008a0024038817302fe061415a8e0d1bca3a4c7968f7500fa1d9c68c878f0102367c06180b30622054c0e491e912ae0dc41da407d80e20ad47968057030a3a4c0b98e0d02fe37947ba8ecd00fa0ebc73b87ed0f9212446cf80818006015c3089269203e3d742438f6680fb000c7668f7500ae18441288f67090e3d740ac92691a6e367c0a98f5080e333dc80f801080af000c80a80571ee256347ae847b1ee9015e7b88f67091e3dd202ac46b03ca454a002c0052b1a12d2029c0ef05a500e601c8025097e1042028c02502061042021c025082208ac01c80030c8253348294039804a000c01c841100862f2c562905328b60fc42fd822b24be008a021c0252856104201cc025007210441158101179d00ee0128411179e2b140578a62807300e4012841104564c345624039a8c2000a012c0030806009401d804300720884029804d80e22f3a01dc003009a015c01c8221008601c40018685007601544a885fb13564a8c0284057800600e41108043010200ec02a89510bf6014c02b8145012601f45f884e724be08cc04c8bb680af000c01c822112a217ec9b1404d807208844a885fb010500e60218039097a013406d805300a300ec02a805713724bfc5f8404d80a6000c0128043007212f43d29205010201545e78be1142202342448a4900ae2f7201cc0030f4a4814021802501020154026805317c2284401c8bdd047a292201cc00300a6009402680430f4a48140408bcf011a0fac5d6803900a219d4a56803505920d4c6ec842d2882127caae80a680a70204242808900061214042404d8006010c01d89510bf6013402990391355014e040848500a60226031814480a7014c001404d800601544a885fb22a5010e001805100864bd4216804c80fb2fc450c84e71ac100e600187a5240a020401d80550072027c24292e90e76028424d836705761a5403e895f137a022452489b880fb00ec0498641004a020402a8045024a06fc171807d17b9028600180390b1a027c242803b0f4a48143dc80510102011401280a301423f7c15a82b1022e1c8c0df895e8147000c3d28485007625442fd842d2a7a3aa404940a180a2020401d90bb0a1602841b38353200e435c0198d6d13790286028803b00aa011401281a10585027e001803912a205fc0408de909aa12c46f0958d1bc500e600180810f4a00e40268e33085a129424f82b504d6110c01990db028900e6001803b0f4a48143dc895102e605fc2fd84731bca3a4c7068d9f01fe07e40e4803901aa08bc40188010fc61fbc3e4812b2c86069c4904099814e4f9a049c02500aa26ac0928bce809b0134110858d000625442fd8668809b000c049836725de013424d87510886536c11240938006024c3b48ea701f213f2049d2e9000502463ad875d028900ee11c803a81071214334403b9406020c2d1800308721e94252808301260aec0128059012202648bc803a8133407c0454093800610e43d284a506b2000c04187a50872127c252832d1406254404995cb01e205fc0f480ab19de033c1f68079217647cc70c8e608127000c0128cef01260fb4195809782b252fa049c0031406020c2d18cef004a138493e808a8123000c00d87a50872127c09d818b07da573a041c90f000501560018055008a33bc026821d010605140318a728107000c0228055004a25442fd8083012240e452c404d80061e941b39419009902461f5808d800602164a885fb29cd020e001804500aa25442fd8083007a0874a73408380aa011401281dd10c50206677800280eb11c4b274055800601544a885fb008a009420c8a6314ce00f45348067890a539a02bc00325de1cec34940558006254402a840525de0134a3083670e7a1d440c292f5249a010c24d8eb920a20cec216844321ae536c0034055800625442fd8045004a0154242809f29ce298a02ac045004a29a406d8003004a01145348a7300a7260c4a8404d80065184026405187da000a027c0271d5e0caa026c00319de0ef2025c04b049212242588d0e8097012c68b84b71a41012e25084a71f5901067b28f77096e3dba01fc0590077004467a4025a9aa000a008c05900223db200fc0030ece0f3498c40198c82051200bd129027a2602008c2491ecd0016001878d1aa5000e001959f0021000e02280110032000c002804f0629001600c800303b601da001c02500060d240ed831c8007000c0128005003e0044a568017089657bc116846524163acc12f83930e5206c40da81af0caa07ca00fc011023a49941cc4005804a04e401280170006112c116801f0032004401d80050ce639f48f280bf2afe070404980af042900ee012803b069251f41fe403b80c6052200fc0112416005c001822d0022007c26b8dc2803f000c012803b003e06ac11a8583103e07a48a495948077005c09b801f9d660042001c01f004a18fc001803b0632096411583eb0cc900ee00f8003004a00640ed8050804b013c008401f803e3f741a5401f803200442248d990692025c029844104b1004601d801f0022436c18c40118022) (ReplayFast.packedGroup 6 0xe342754095813e05ec99a88192906053202cc10900161154006901f02563a9c02280f301ee368c0c5400d81f20202003c109000a17ec022800700b2021400680a3002a036c81c8a7322a626aa006c0450212021434d80050bf602540528669001a0342052c3d900ed0036115800d12e9016600284850146015c02c40a38146020a02cc485002a029450c80592826257a052c0db000a17ec02285cf0b9616c4132970a800f001402b8109000e121420c8014800f001c0054095800a17ec02280950cc2190401d40078212043404f807d0f1e011433d93470b5603cc88a818b04f6001a051cae328de2fc2047c0450b4608740054089890a2822042c057000901fe7b18f5b011e33ca039c4b11ead01c61ba8cf0800f04fc0a74005817a0014003800b01ce01dc894916d08da349a002c0050162001c00580fb016d014e7a68f2908ea3a3a002c00700160294719800500a6124c74a848f1d31014e003800b01f215e405b404f806e12142268ae6806f121403f4023808e153a003c0a5000e56340118497095e3db2011c0a5000e56347b484b11ef5001e05e80a5000e3d7c25b8f690a1646442c480fb1ef9001e05e80a5023e12bc7ad850b01f612bc7ad85890b0e3b02002c0a501ce001416980f71d4d00160388037017a028c3c7873f000e008c077804f08da02f400280a501ce3a9c005901f017e030c0608127047a3ef2027c037017a028c3c780710e7e001c01180e700d23a9c005901f017d00de05e80a30f1e01c439f80072412008e04480b101f64acc10f81051cca0482003c0710e7602f40118007016203ec0cf4007804601c439f80a30f1e02f400280a501ce001c21184251fbe49fc1058037058600e407440378b3a3e6a011c0710e761cf4051878d017a001405280e7008a040c22b867d05860b2402d8eaf00f205dc9a4802d0bc603642c285aa800f02f400280a501ce001c080803901ea448c40f80230a1602a2011c04502d6013c0b14007817a001402280071d5e0834022800500b601c439e80a30f1a02f405280e70b3a0a3412582c901de05dc28485e30152403c06c400780e21cec37c82c2800b028ca5680a5017a01c439f878f000a203c0738007084a008c02991291b2e082c01b4023817a01c439f80a30f1e0014003842524fe03ac21180a5203e52b4407873b0d2612f48d7869501ce011419a80730206350c2a782d3004602bc0c7810b269e021424980770232024a057c0a3004615ac005927f02ee021409b89131f763c0470f8f3f1bea082419180e5074d021600584af096218fc7e64053800e029403880050e76066c34994ad01ce02bc07e810d00a6021207ec4ad1e6d02be05e80710e7e028c3c78005000e109493f94ad0e761a4c34a818f02164dba01bd01f00e21cec34a800b05a60aec05784b1006d02be249807708da3efc7de8fbb1e021a7c00c4007800a01c439f80a30f1e02f4003821924fe02ba003c0a300e21cec34a80a5203e039c05e812905a61a4c00591af01f645ac087878f0e7e0014a56880f0e7a1e340968007085202bc42881f5095a4dbc662855f01fa04cc09a8137892e3db209ac63f1f7504ce25784b10ada3c347148d751f9e3f3419285f3053d04b693b965e81d7028c052901f295a02f4038873f0f1e0014407873b0d26039c21280bf24fe002c0399129081102fe05f8497095e3e5a05fcfa309623e4a002c0bd011201c439d819b0d2652b405280e7017e0f8c0028269001604b41f580ea817f02f404480a300e21cec34980a5004649f42c5800b025a02fc0938f68825b3d3c2578f528153022405440d9825a0fea015c02b003a104a054c0a9018201a406c8f0282630fac242899a825b025c8ea40bf88d602fa04bc271012d04ae04f9526804b02fc06d80c2802f009400b4129804a138a043c0250d79000e0438002806300c40014127804a0e6a090c025053500f601e8002823b00942be4111804a08ea087c02503bd0436012813c8213079c0014107804a09fa082c025086d040e01288c6820300947da40fb804a052a034c02500d103c682a800281d700940c640e7a23a000a06ac0252011034e01290ea81a3009452240c59842000a061c02513b1030601289cc817f00941d640bda0a6000a05bc82b000502d601293dc81630094ac940af804a21f2056d3a7000502ae012922c814f009440540a5a02a000a051d011000502863b48002813f1d9c00140998f46000a03bc02500ed024e0128410811b00945a14089804a11a2042c025047d020e0128b64810300941b6407f804a2da203ec783000501c63c3800280b300944f740578c22000a01cc0252069005601c89a08023101c001400b800600540438003004a407c7b380111e5a01f40058009062e00543b483af00b2015c0b9817f1c1a0ea41ee8de501fe091c1c190591ee50056001800b0012015c008808100e205cc0bf81851c1a379474980150d36079c0688f51203e000c3b386b72ace474200ac00b00290046001800b00b2015c30882bb19ee3dd4008807f1eba5634255801f29190206012856b1e5a02040a58f50810301f40058009062e017c02b808104e609b43dd83b31c1a05cc0b4816f19ee37948728e928103015c10281fb1c1a05bc749407d80ae037407081851d25002e0128059056233dc03e82a71eea004403f800b1eba))) (q (ReplayFast.packedGroup 6 0x11641238077067e139a006d20b0002003467d82c119d2004c1e7879919e1004e00080a101e2001402b8cb5002649f4000820700ba15dc1d7808b19ea17cc0ab87ef218249ac64c4013840e017418d857700020ebcac684e119ea17cc0ab87ef218209b464c856301b900369058013001a00543aa82eb00f6001403c817300020284078901f002e0074935800a803b006c00e81f505fe3ccc2588f2a803b000405080ab202e0f6c2a092d0803701740308e0a80333ccc2448f28802f000400483d700be044493580d718a6002c17f8f29096e3caa00ac013001a0004ad88030801b01ec00281732b961ee400a82c30c6e00140c2817f00f205cc00082a30062003400b80b52c4a1b7a00bc4171b61005600080151cce14e4037401580020284b23853107ae08a40b8401380f600140c2817f00020284078805700260bac08b80190016005400b801e802b01ec03c800502e60004050801a802701ec9058001014203c4009801507023a9c00a8005030a05fc00080a101e2015c005801d003e02cc0dd401f808a0874000813100862a5409281111bbd00760368568802b01ec002807902e6000405080f1002a006e00d8e670a7a4b1c140401b800202841c187b307b6118c29c80ce8033000405080f11d4d004e00080a101e20c2c0098014802f02cc01840158b46002c1f580888027000400982a30585004e03d800502fe01e40b98001014203c4b039625023614e4a3f400d8f1a4722003ce911d2e17cc7004001802a0014000803d02a217ec00b80070032004c0068ad08033005400285fb00a1004e2268017000e001400a810901e21d4402b803d008a436c3cf801314dd005e002801500ae00f401d8092800f036c00a8001000a49fc02b816f02d205cc084803d013205442fd8045001a0514336823d000e07a400b82c9058e00641aa826f00b6029c091948d0035005e000800502d205bc93f81e9002a015c084803d002e0d5415580a723aa00ac00dc0691f19005e00a8001000a05cc084803d008a37dc165829d0672031472a4007802a03c439f8001000a015c0b7816902e60424003803d008a005c00d8df70596032419c8163018a3aba00dcfdf24fe00f41ae836906aa0aac053801d23aa10ac04e80871f19005e98282c6802b006c8948455002e005416480f9214d006e000801b000e005401f401b802e027c80f918e802f000400b8337014d005e00f809f000a00040b7816924fe005403e878d0f1e07b400d8017203e00fa00dc001000a007c04f807d0f1e015c00a8027003600a408981152cda06540638673228a01fc0128070803f000400a8251003e058c01382ab08aa00fa00fc00500ae005406491290556002c04b91d50095006618382c8802b00040b98004801b1d742d886410bf1001e284850b0052032c0b14001802a000401e8007013e19cc00f82a5056200342d19129203e40c405680351d65003680f8001000e005400f82b1007d001e0008015000e00f4002800d05760ac40c2901f005a11540058049001200e42b78018805b003403d8005000200540c282b10576001c004802d001600e42b7804900330064238802f1c163a141d982ee809300e400a800d0562000401e80fb22d600cc00c40398072043c7bf84b11ed500e60028001002a00340c282b1057600f401c8023006600dc0278073092500e600a800d05620024000803d1eaa0334027402d807a44a4853400d805a00fc000801504fa00f422a800c805b000400a827d007a09442858039059100560028001270e52b4195817f0d2a1a64024803d00ae074c0cb9225097a001c00a90ef0355005600285fb2072019c00a4007800e01da006c00d1bed001e0008007270e19cc349809f007a00b41e682a50562121400585a32252407c26e80ad006b04fc99a818a805b0004003938704be00f40228ad5223e29ca003c145000200f40038ad527921b8401a80ec800f12140314001800200b40268007028a01dc0298bf115a21b8c242844d001611540948f791eb1014e0a280db03ee4c52003c04d005a00040488053000a17ec3208075000e51bc5704053800a17ec03382f30105013600285fb009a014603b809920910136002802d009a036c04280010bf640e40a2823d15fa1064016404d805a013406f8ad0809b0114026946f14dd0136016808500024d84009c44d012218fc320822509c22ecc1f5805503ca155488f90dd0f3a004c7b1402d810a024c016803b809a00eca378bca809b026400285fb20922b1201dc093008a0144a378a62805b02140498001000a024402285fb0076190403394071595008624984b700a5001e00285fb05e50006084869b0002168c047800b07d6121404682d9158100060028057000e00042c68485009a0114084809f00fa1e343c780050bf600845d0901f02560a3402c8065059605fc03d81ed032e020406781a3034a06f4016408188ce47d43878bce80cb041c040812f261641a202cc2a5272e1ada010c09f021200140228185046e08c402c803901aa448c01082c70cfe02ea02cc04505920b2c15080ba809b027c03e878f0f1a042465391d5228a12b49b78e83081e573488a806504424a440cb846723ea0132000c0070212002c89484550252016480f80010a724e2a000c09b013e01f43c78005008a252c98784c304f602549318001025e) (q (ReplayFast.packedGroup 3 0x8405c400980020ebc67f8ccb19e232d4661857101c60c9c42440078002001c001800500020284078817300120034151800e801b000405080f10586591c29883d7200e08a406580d28013000405080f121e60ea2003c001014203c400283af001a004c0b983a90562061403d96470a620024114811d0a1616ac019800b028a11640038f85064a038c12a81fd03f23842009c00300010036000800d00060cf400080a101e200140b982b52c8e14c41eb82290886034c08e91290a16002c0198477006d003600080a101e20014905800d19fe3cd40b9817f030a384c6f58e9b01fe03847c1901f0002384c7c083af1ede) (ReplayFast.packedGroup 2 0x110002000c002800702e6000405082a72c8e53c42599424800f0004003806b0005001e00391910002028407880230b06000405080f12292403c0058047019e207cbac81f502be085c1ed965700360e1c0048079056a0a0425680410032)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36947 : (runProg 6 (evenMask 217) (s36947,get4 s36947 0) p36947).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1.H2 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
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
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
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
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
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
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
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
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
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
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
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
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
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
  have Z2719 := (m.sepC 52 (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4265 := (m.poolC true [25, 35] [2] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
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
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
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
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h48 h54 h58 h61 h63 h64 h76 h84 h100 h101 h107 h112 h116 h117 h118 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u101 := posOk (f:=f) (i:=101) ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mpr h101)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u20 := (R u84 Z970 84)
  have u37 := (R u101 Z1871 101)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3882 u208 208)
  have u69 := (R u101 (R u71 (R u65 Z233 65) 71) 101)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s36947 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3470,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u7 Z719 7),Z5258,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u84 (R u76 Z1437 76) 84),Z5830,(R u84 (R u76 Z1437 76) 84),(R u84 (R u76 Z1437 76) 84)⟩,⟨Z2245,(R Z7192 u28 28),Z2245,Z2245⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4115,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z905 84),Z5405,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1635,(R Z6622 u116 116),Z1635,Z1635⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7427,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4473 u100 100),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1107,(R (R Z5523 u100 100) u107 107),Z1107,Z1107⟩,⟨Z1791,Z6848,Z1791,Z1791⟩,⟨Z2878,Z7614,Z2878,Z2878⟩⟩,⟨⟨(R u76 Z588 76),Z4973,(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R u121 Z1271 121),(R Z5666 u100 100),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u101 (R u71 Z2016 71) 101),Z6959,(R u101 (R u71 Z2016 71) 101),(R u101 (R u71 Z2016 71) 101)⟩,⟨(R Z3118 u116 116),(R Z7767 u28 28),(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3524,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z758,Z5289,Z758,Z758⟩,⟨Z1490,Z6030,Z1490,Z1490⟩,⟨(R u101 Z2330 101),(R Z7276 u116 116),(R u101 Z2330 101),(R u101 Z2330 101)⟩⟩,⟨⟨(R Z296 u69 69),(R Z4265 u100 100),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u84 Z947 84),(R Z5434 u107 107),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1656,Z6727,Z1656,Z1656⟩,⟨Z2623,Z7457,Z2623,Z2623⟩⟩,⟨⟨Z450,(R Z4554 u107 107),Z450,Z450⟩,⟨(R u7 Z1145 7),Z5560,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1828,(R Z6867 u116 116),Z1828,Z1828⟩,⟨(R Z2928 u118 118),(R Z7658 u116 116),(R Z2928 u118 118),(R Z2928 u118 118)⟩⟩,⟨⟨Z625,Z5018,Z625,Z625⟩,⟨Z1328,(R Z5699 u100 100),Z1328,Z1328⟩,⟨Z2072,(R Z6998 u28 28),Z2072,Z2072⟩,⟨(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191),Z7791,(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191),(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3647,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z811,(R Z5343 u107 107),Z811,Z811⟩,⟨Z1547,Z6334,Z1547,Z1547⟩,⟨(R u63 (R u48 Z2407 48) 63),(R Z7333 u28 28),(R u63 (R u48 Z2407 48) 63),(R u63 (R u48 Z2407 48) 63)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4323 u100 100),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u84 Z1017 84),Z5461,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1715,Z6764,Z1715,Z1715⟩,⟨Z2668,Z7508,Z2668,Z2668⟩⟩,⟨⟨(R u76 Z480 76),Z4639,(R u76 Z480 76),(R u76 Z480 76)⟩,⟨Z1197,Z5602,Z1197,Z1197⟩,⟨(R u117 (R u101 Z1909 101) 117),Z6892,(R u117 (R u101 Z1909 101) 117),(R u117 (R u101 Z1909 101) 117)⟩,⟨(R u121 Z2961 121),(R Z7716 u116 116),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z652,Z5054,Z652,Z652⟩,⟨Z1372,Z5741,Z1372,Z1372⟩,⟨(R u121 Z2126 121),Z7028,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3355,(R Z7830 u116 116),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z3939 u107 107),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z871,Z5371,Z871,Z871⟩,⟨Z1585,Z6514,Z1585,Z1585⟩,⟨(R (R (R u48 (R Z2475 u46 46) 48) u64 64) u176 176),Z7366,(R (R (R u48 (R Z2475 u46 46) 48) u64 64) u176 176),(R (R (R u48 (R Z2475 u46 46) 48) u64 64) u176 176)⟩⟩,⟨⟨(R u7 Z342 7),Z4399,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u117 Z1058 117),Z5494,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R Z1759 u100 100),Z6813,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2825,(R Z7578 u28 28),Z2825,Z2825⟩⟩,⟨⟨Z531,Z4935,Z531,Z531⟩,⟨Z1223,Z5630,Z1223,Z1223⟩,⟨Z1961,Z6925,Z1961,Z1961⟩,⟨(R u57 Z3032 57),(R Z7745 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z692,Z5233,Z692,Z692⟩,⟨Z1393,Z5780,Z1393,Z1393⟩,⟨Z2183,(R Z7129 u28 28),Z2183,Z2183⟩,Z3413⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3491,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u7 Z725 7),Z5265,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1447,Z5860,Z1447,Z1447⟩,⟨(R u48 Z2253 48),Z7220,(R u48 Z2253 48),(R u48 Z2253 48)⟩⟩,⟨⟨Z269,(R Z4205 u100 100),Z269,Z269⟩,⟨Z909,Z5415,Z909,Z909⟩,⟨Z1640,Z6650,Z1640,Z1640⟩,⟨Z2576,(R Z7442 u116 116),Z2576,Z2576⟩⟩,⟨⟨(R u65 Z415 65),(R Z4483 u100 100),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1124 u118 118),(R Z5529 u100 100),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R (R Z1815 u100 100) u107 107),Z6853,(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨Z2897,(R Z7625 u116 116),Z2897,Z2897⟩⟩,⟨⟨(R u76 Z592 76),Z4983,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R u121 Z1279 121),(R (R Z5672 u100 100) u107 107),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u71 Z2022 71),Z6970,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R Z3123 u116 116),Z7772,(R Z3123 u116 116),(R Z3123 u116 116)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3550,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u48 Z773 48),Z5305,(R u48 Z773 48),(R u48 Z773 48)⟩,⟨(R Z1498 u125 125),Z6054,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u101 Z2339 101),(R Z7288 u116 116),(R u101 Z2339 101),(R u101 Z2339 101)⟩⟩,⟨⟨(R u7 Z305 7),Z4275,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z958,Z5441,Z958,Z958⟩,⟨(R u1 Z1663 1),(R Z6738 u28 28),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2652,Z7469,Z2652,Z2652⟩⟩,⟨⟨(R Z461 u12 12),Z4571,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u71 Z1158 71),Z5575,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1832,Z6878,Z1832,Z1832⟩,⟨(R u57 Z2941 57),(R Z7689 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z631,(R Z5024 u107 107),Z631,Z631⟩,⟨Z1338,Z5709,Z1338,Z1338⟩,⟨(R Z2080 u112 112),Z7005,(R Z2080 u112 112),(R Z2080 u112 112)⟩,⟨(R (R Z3315 u112 112) u127 127),Z7798,(R (R Z3315 u112 112) u127 127),(R (R Z3315 u112 112) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3696,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u1 Z825 1),(R Z5352 u100 100),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u63 Z1557 63),Z6386,(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨Z2412,Z7340,Z2412,Z2412⟩⟩,⟨⟨(R u71 Z330 71),(R Z4335 u107 107),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R u84 Z1021 84) u116 116),Z5467,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1726,(R Z6777 u116 116),Z1726,Z1726⟩,⟨Z2674,(R Z7520 u116 116),Z2674,Z2674⟩⟩,⟨⟨Z484,Z4683,Z484,Z484⟩,⟨Z1206,Z5611,Z1206,Z1206⟩,⟨Z1924,Z6897,Z1924,Z1924⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7728 u116 116),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z663,Z5206,Z663,Z663⟩,⟨Z1376,(R Z5753 u107 107),Z1376,Z1376⟩,⟨Z2140,(R Z7036 u116 116),Z2140,Z2140⟩,⟨Z3373,Z7845,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4062,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z885 u20 20),Z5379,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R Z1601 u127 127),(R Z6534 u28 28),(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨(R (R (R u48 (R Z2480 u46 46) 48) u64 64) u176 176),Z7389,(R (R (R u48 (R Z2480 u46 46) 48) u64 64) u176 176),(R (R (R u48 (R Z2480 u46 46) 48) u64 64) u176 176)⟩⟩,⟨⟨(R u71 Z362 71),Z4415,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1070 u69 69),Z5501,(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨Z1763,(R Z6829 u28 28),Z1763,Z1763⟩,⟨(R u63 Z2834 63),(R Z7592 u28 28),(R u63 Z2834 63),(R u63 Z2834 63)⟩⟩,⟨⟨(R u76 Z576 76),Z4950,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u84 Z1227 84),Z5644,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R Z1976 u118 118),Z6931,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u121 Z3048 121),(R Z7750 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z699,(R Z5238 u107 107),Z699,Z699⟩,⟨(R u84 Z1425 84),(R Z5791 u107 107),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2188,(R (R Z7135 u28 28) u116 116),Z2188,Z2188⟩,Z3420⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3501,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u71 Z740 71),Z5274,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),Z5986,(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,⟨(R u76 Z2284 76),(R Z7254 u28 28),(R u76 Z2284 76),(R u76 Z2284 76)⟩⟩,⟨⟨Z288,Z4235,Z288,Z288⟩,⟨Z928,(R Z5422 u107 107),Z928,Z928⟩,⟨Z1644,(R Z6710 u116 116),Z1644,Z1644⟩,⟨(R (R (R Z2586 u54 54) u58 58) u178 178),(R Z7446 u28 28),(R (R (R Z2586 u54 54) u58 58) u178 178),(R (R (R Z2586 u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4505 u100 100),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1128 u118 118),Z5534,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z1820,Z6858,Z1820,Z1820⟩,⟨(R (R (R Z2904 u54 54) u64 64) u184 184),Z7631,(R (R (R Z2904 u54 54) u64 64) u184 184),(R (R (R Z2904 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u76 Z596 76),(R (R Z4993 u100 100) u107 107),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R (R (R Z1309 u28 28) u30 30) u154 154),(R (R Z5678 u100 100) u107 107),(R (R (R Z1309 u28 28) u30 30) u154 154),(R (R (R Z1309 u28 28) u30 30) u154 154)⟩,⟨(R u48 Z2038 48),(R Z6980 u116 116),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u126 Z3205 126),Z7777,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3613,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u76 Z785 76),(R Z5318 u107 107),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R u126 Z1535 126),Z6082,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u126 Z2384 126),Z7298,(R u126 Z2384 126),(R u126 Z2384 126)⟩⟩,⟨⟨(R u7 Z310 7),Z4303,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u84 Z999 84),(R Z5446 u100 100),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u65 Z1695 65),Z6744,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2659,Z7482,Z2659,Z2659⟩⟩,⟨⟨(R u76 Z469 76),(R Z4599 u107 107),(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R u71 Z1167 71),(R Z5588 u100 100),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z1836,Z6884,Z1836,Z1836⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R Z7694 u28 28),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩⟩,⟨⟨Z638,Z5031,Z638,Z638⟩,⟨Z1355,(R Z5717 u107 107),Z1355,Z1355⟩,⟨(R u57 Z2086 57),Z7011,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3321,(R Z7810 u116 116),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3800,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u65 Z847 65),(R Z5357 u100 100),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u63 Z1563 63),Z6434,(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨(R (R (R Z2450 u107 107) u112 112) u127 127),Z7350,(R (R (R Z2450 u107 107) u112 112) u127 127),(R (R (R Z2450 u107 107) u112 112) u127 127)⟩⟩,⟨⟨Z334,Z4359,Z334,Z334⟩,⟨Z1044,(R Z5475 u107 107),Z1044,Z1044⟩,⟨Z1738,Z6788,Z1738,Z1738⟩,⟨Z2683,(R Z7528 u28 28),Z2683,Z2683⟩⟩,⟨⟨Z493,Z4703,Z493,Z493⟩,⟨Z1212,(R Z5617 u107 107),Z1212,Z1212⟩,⟨(R (R (R (R Z1948 u37 37) u46 46) u54 54) u166 166),Z6912,(R (R (R (R Z1948 u37 37) u46 46) u54 54) u166 166),(R (R (R (R Z1948 u37 37) u46 46) u54 54) u166 166)⟩,⟨Z3018,(R Z7736 u28 28),Z3018,Z3018⟩⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),Z5211,(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨Z1385,(R Z5759 u107 107),Z1385,Z1385⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),Z7060,(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,⟨Z3380,(R Z7852 u116 116),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4075 u100 100),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u84 Z894 84),(R Z5385 u107 107),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R Z1605 u127 127),(R Z6554 u28 28),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R u57 Z2516 57),Z7396,(R u57 Z2516 57),(R u57 Z2516 57)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4434 u107 107),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1082,Z5511,Z1082,Z1082⟩,⟨Z1768,(R Z6839 u28 28),Z1768,Z1768⟩,⟨(R u117 Z2852 117),(R Z7596 u28 28),(R u117 Z2852 117),(R u117 Z2852 117)⟩⟩,⟨⟨(R u76 Z580 76),(R Z4957 u107 107),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R u57 Z1239 57),(R (R Z5654 u100 100) u107 107),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u7 Z1987 7),Z6938,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R (R Z3092 u58 58) u64 64) u188 188),(R Z7759 u28 28),(R (R (R Z3092 u58 58) u64 64) u188 188),(R (R (R Z3092 u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z703,Z5245,Z703,Z703⟩,⟨(R u84 Z1429 84),(R Z5804 u107 107),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2202,(R Z7150 u116 116),Z2202,Z2202⟩,Z3427⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3517,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u71 Z748 71),(R Z5282 u107 107),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1479,Z6010,Z1479,Z1479⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),Z7262,(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩⟩,⟨⟨Z292,Z4254,Z292,Z292⟩,⟨(R Z942 u20 20),Z5429,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1652,(R Z6721 u28 28),Z1652,Z1652⟩,⟨(R (R Z2612 u116 116) u118 118),(R (R Z7451 u28 28) u116 116),(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩⟩,⟨⟨(R u65 Z431 65),Z4523,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u7 Z1137 7),Z5549,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1824,Z6862,Z1824,Z1824⟩,⟨Z2924,(R Z7641 u116 116),Z2924,Z2924⟩⟩,⟨⟨Z609,(R Z5000 u100 100),Z609,Z609⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R Z5685 u100 100),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u48 Z2045 48),(R Z6990 u116 116),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u63 Z3231 63),Z7781,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3641,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u76 Z796 76),Z5338,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R u126 Z1542 126),Z6154,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R Z2396 u112 112),Z7312,(R Z2396 u112 112),(R Z2396 u112 112)⟩⟩,⟨⟨(R u7 Z317 7),Z4315,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u84 Z1007 84),(R Z5452 u100 100),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z6757,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R Z2663 u116 116),(R Z7488 u116 116),(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨Z476,(R Z4614 u107 107),Z476,Z476⟩,⟨(R u71 Z1174 71),(R Z5595 u100 100),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u117 (R u101 Z1900 101) 117),Z6888,(R u117 (R u101 Z1900 101) 117),(R u117 (R u101 Z1900 101) 117)⟩,⟨(R u121 Z2953 121),Z7702,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R Z647 u69 69),Z5044,(R Z647 u69 69),(R Z647 u69 69)⟩,⟨(R (R Z1365 u28 28) u155 155),(R Z5723 u107 107),(R (R Z1365 u28 28) u155 155),(R (R Z1365 u28 28) u155 155)⟩,⟨(R u57 Z2095 57),Z7018,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3326,(R Z7825 u116 116),Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z88,Z3825,Z88,Z88⟩,⟨(R u65 Z854 65),Z5363,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1580,Z6478,Z1580,Z1580⟩,⟨(R u48 Z2459 48),(R Z7359 u28 28),(R u48 Z2459 48),(R u48 Z2459 48)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4375 u100 100),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1051,Z5482,Z1051,Z1051⟩,⟨Z1755,(R Z6804 u116 116),Z1755,Z1755⟩,⟨(R u117 (R u101 Z2757 101) 117),Z7547,(R u117 (R u101 Z2757 101) 117),(R u117 (R u101 Z2757 101) 117)⟩⟩,⟨⟨Z519,Z4924,Z519,Z519⟩,⟨(R u84 Z1219 84),(R Z5623 u107 107),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u101 Z1952 101),Z6921,(R u101 Z1952 101),(R u101 Z1952 101)⟩,⟨(R u57 Z3022 57),(R Z7740 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z682,Z5222,Z682,Z682⟩,⟨Z1389,Z5766,Z1389,Z1389⟩,⟨Z2171,Z7074,Z2171,Z2171⟩,Z3386⟩⟩,⟨⟨⟨(R u84 (R u76 Z181 76) 84),Z4091,(R u84 (R u76 Z181 76) 84),(R u84 (R u76 Z181 76) 84)⟩,⟨(R u84 Z901 84),Z5392,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z6586,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u121 Z2542 121),(R Z7413 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u71 Z370 71),Z4451,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),Z5516,(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨Z1782,(R Z6844 u28 28),Z1782,Z1782⟩,⟨Z2858,Z7604,Z2858,Z2858⟩⟩,⟨⟨(R u76 Z584 76),Z4964,(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R u57 Z1248 57),(R Z5660 u100 100),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u101 (R u71 Z2007 71) 101),(R Z6949 u28 28),(R u101 (R u71 Z2007 71) 101),(R u101 (R u71 Z2007 71) 101)⟩,⟨Z3103,(R Z7763 u28 28),Z3103,Z3103⟩⟩,⟨⟨(R u7 Z710 7),(R Z5250 u100 100),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1433,(R Z5814 u107 107),Z1433,Z1433⟩,⟨(R Z2212 u171 171),(R Z7165 u116 116),(R Z2212 u171 171),(R Z2212 u171 171)⟩,Z3443⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3471,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u7 Z720 7),(R Z5259 u107 107),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u84 Z1438 84),Z5835,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u48 Z2247 48),Z7195,(R u48 Z2247 48),(R u48 Z2247 48)⟩⟩,⟨⟨Z247,Z4191,Z247,Z247⟩,⟨(R u84 Z906 84),Z5406,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1637,Z6634,Z1637,Z1637⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7432 u116 116),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4474 u100 100),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1108,(R Z5524 u100 100),Z1108,Z1108⟩,⟨Z1803,Z6849,Z1803,Z1803⟩,⟨Z2884,Z7615,Z2884,Z2884⟩⟩,⟨⟨(R u76 Z589 76),Z4976,(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R u121 Z1274 121),(R Z5667 u100 100),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u101 (R u71 Z2018 71) 101),(R Z6961 u28 28),(R u101 (R u71 Z2018 71) 101),(R u101 (R u71 Z2018 71) 101)⟩,⟨(R Z3119 u116 116),(R (R Z7768 u28 28) u116 116),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3545,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z761,Z5290,Z761,Z761⟩,⟨(R Z1495 u125 125),Z6038,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u101 Z2332 101),Z7277,(R u101 Z2332 101),(R u101 Z2332 101)⟩⟩,⟨⟨(R Z297 u69 69),(R Z4266 u100 100),(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u84 Z948 84),Z5435,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1657,(R Z6729 u116 116),Z1657,Z1657⟩,⟨Z2632,(R Z7459 u116 116),Z2632,Z2632⟩⟩,⟨⟨Z457,(R Z4555 u107 107),Z457,Z457⟩,⟨(R u7 Z1146 7),Z5561,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1829,Z6874,Z1829,Z1829⟩,⟨(R (R Z2930 u116 116) u118 118),Z7668,(R (R Z2930 u116 116) u118 118),(R (R Z2930 u116 116) u118 118)⟩⟩,⟨⟨Z626,Z5019,Z626,Z626⟩,⟨Z1331,(R Z5700 u100 100),Z1331,Z1331⟩,⟨(R (R Z2077 u100 100) u112 112),(R (R Z6999 u28 28) u116 116),(R (R Z2077 u100 100) u112 112),(R (R Z2077 u100 100) u112 112)⟩,⟨(R u126 Z3301 126),(R Z7792 u116 116),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3649,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u1 Z814 1),Z5344,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1553,Z6354,Z1553,Z1553⟩,⟨(R u48 Z2408 48),Z7334,(R u48 Z2408 48),(R u48 Z2408 48)⟩⟩,⟨⟨(R u71 Z327 71),Z4330,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R u84 Z1018 84) u116 116),Z5462,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1718,(R Z6769 u28 28),Z1718,Z1718⟩,⟨Z2669,(R Z7510 u116 116),Z2669,Z2669⟩⟩,⟨⟨(R u76 Z481 76),Z4643,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1202,Z5605,Z1202,Z1202⟩,⟨(R u117 (R u101 Z1911 101) 117),Z6893,(R u117 (R u101 Z1911 101) 117),(R u117 (R u101 Z1911 101) 117)⟩,⟨(R u121 Z2962 121),Z7723,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z653,(R Z5196 u100 100),Z653,Z653⟩,⟨Z1373,Z5744,Z1373,Z1373⟩,⟨(R u121 Z2128 121),(R Z7029 u116 116),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3357,Z7831,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3955,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z873,(R Z5373 u107 107),Z873,Z873⟩,⟨Z1590,Z6518,Z1590,Z1590⟩,⟨(R (R (R u48 (R Z2477 u46 46) 48) u64 64) u176 176),Z7367,(R (R (R u48 (R Z2477 u46 46) 48) u64 64) u176 176),(R (R (R u48 (R Z2477 u46 46) 48) u64 64) u176 176)⟩⟩,⟨⟨(R u7 Z343 7),Z4403,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u117 Z1062 117),Z5496,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R Z1760 u100 100),Z6814,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u63 Z2830 63),(R Z7588 u28 28),(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨(R Z545 u107 107),(R Z4940 u100 100),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1224,Z5638,Z1224,Z1224⟩,⟨Z1963,Z6927,Z1963,Z1963⟩,⟨(R u57 Z3033 57),(R (R Z7746 u28 28) u116 116),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z693,(R Z5235 u100 100),Z693,Z693⟩,⟨Z1421,Z5781,Z1421,Z1421⟩,⟨Z2185,(R Z7130 u28 28),Z2185,Z2185⟩,Z3415⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3495,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u71 Z733 71),Z5266,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1461,Z5866,Z1461,Z1461⟩,⟨(R u48 Z2254 48),(R Z7250 u28 28),(R u48 Z2254 48),(R u48 Z2254 48)⟩⟩,⟨⟨Z270,Z4211,Z270,Z270⟩,⟨Z910,(R Z5419 u100 100),Z910,Z910⟩,⟨Z1641,(R Z6682 u116 116),Z1641,Z1641⟩,⟨(R (R (R Z2581 u54 54) u58 58) u178 178),Z7443,(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R (R Z2581 u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4491 u100 100),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1125 u118 118),(R Z5530 u100 100),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R (R Z1816 u100 100) u107 107),(R Z6854 u116 116),(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨(R (R (R Z2899 u54 54) u64 64) u184 184),Z7627,(R (R (R Z2899 u54 54) u64 64) u184 184),(R (R (R Z2899 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u76 Z593 76),Z4989,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u121 Z1280 121),(R (R Z5674 u100 100) u107 107),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u71 Z2023 71),(R Z6972 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 Z3200 126),Z7773,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3551,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u48 Z774 48),Z5310,(R u48 Z774 48),(R u48 Z774 48)⟩,⟨(R Z1499 u125 125),Z6058,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R Z2344 u125 125),Z7289,(R Z2344 u125 125),(R Z2344 u125 125)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4279 u107 107),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z969,(R Z5443 u100 100),Z969,Z969⟩,⟨(R u65 Z1689 65),Z6740,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2655,Z7470,Z2655,Z2655⟩⟩,⟨⟨(R Z462 u12 12),Z4579,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u71 Z1161 71),Z5579,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1833,(R Z6879 u116 116),Z1833,Z1833⟩,⟨(R u57 Z2945 57),(R Z7690 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z632,(R Z5026 u107 107),Z632,Z632⟩,⟨Z1339,Z5712,Z1339,Z1339⟩,⟨(R (R Z2081 u100 100) u112 112),Z7006,(R (R Z2081 u100 100) u112 112),(R (R Z2081 u100 100) u112 112)⟩,⟨Z3317,Z7799,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3756,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u65 Z840 65),(R Z5353 u100 100),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1558,(R Z6394 u116 116),Z1558,Z1558⟩,⟨(R u63 Z2413 63),(R Z7341 u116 116),(R u63 Z2413 63),(R u63 Z2413 63)⟩⟩,⟨⟨(R u71 Z331 71),Z4339,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R u84 Z1022 84) u116 116),Z5470,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z1729,(R Z6783 u28 28),Z1729,Z1729⟩,⟨Z2677,(R Z7522 u28 28),Z2677,Z2677⟩⟩,⟨⟨Z485,Z4686,Z485,Z485⟩,⟨(R Z1207 u20 20),Z5612,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z1937,Z6898,Z1937,Z1937⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7729,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),Z5208,(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨Z1377,(R Z5755 u107 107),Z1377,Z1377⟩,⟨Z2145,Z7048,Z2145,Z2145⟩,⟨Z3375,(R Z7846 u116 116),Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z141,Z4063,Z141,Z141⟩,⟨(R Z887 u20 20),Z5380,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R Z1602 u127 127),(R Z6538 u28 28),(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨Z2507,(R Z7390 u116 116),Z2507,Z2507⟩⟩,⟨⟨(R u71 Z363 71),(R Z4422 u100 100),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1076,Z5506,Z1076,Z1076⟩,⟨(R Z1764 u100 100),Z6831,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R u63 Z2842 63),(R Z7593 u28 28),(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨(R u76 Z577 76),Z4952,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1228,Z5645,Z1228,Z1228⟩,⟨Z1977,Z6935,Z1977,Z1977⟩,⟨(R u121 Z3059 121),(R Z7751 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z700,Z5239,Z700,Z700⟩,⟨(R u76 Z1426 76),(R Z5793 u107 107),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2194,(R Z7136 u28 28),Z2194,Z2194⟩,Z3422⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3503,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u71 Z742 71),Z5275,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),(R Z5990 u28 28),(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨(R (R (R Z2289 u100 100) u107 107) u112 112),(R Z7256 u28 28),(R (R (R Z2289 u100 100) u107 107) u112 112),(R (R (R Z2289 u100 100) u107 107) u112 112)⟩⟩,⟨⟨Z289,Z4243,Z289,Z289⟩,⟨(R Z938 u20 20),Z5423,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1646,Z6713,Z1646,Z1646⟩,⟨(R (R Z2607 u116 116) u118 118),(R Z7448 u28 28),(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4506 u100 100),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1129,Z5536,Z1129,Z1129⟩,⟨Z1821,Z6859,Z1821,Z1821⟩,⟨Z2912,(R Z7633 u28 28),Z2912,Z2912⟩⟩,⟨⟨(R u76 Z597 76),(R Z4996 u100 100),(R u76 Z597 76),(R u76 Z597 76)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R Z5681 u100 100),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u48 Z2041 48),Z6981,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u126 Z3206 126),Z7778,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3632,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z787,Z5319,Z787,Z787⟩,⟨(R u126 Z1536 126),(R Z6094 u116 116),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u126 Z2391 126),Z7299,(R u126 Z2391 126),(R u126 Z2391 126)⟩⟩,⟨⟨(R u7 Z314 7),Z4305,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u84 Z1001 84),(R Z5448 u100 100),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z6746 u116 116),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R Z2660 u116 116),Z7483,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u76 Z470 76),(R Z4602 u107 107),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u71 Z1169 71),(R (R Z5589 u100 100) u107 107),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z1837,Z6885,Z1837,Z1837⟩,⟨(R u121 Z2949 121),(R (R Z7695 u28 28) u116 116),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z641,Z5033,Z641,Z641⟩,⟨Z1358,(R Z5719 u107 107),Z1358,Z1358⟩,⟨(R u57 Z2089 57),Z7012,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3322,Z7812,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3818,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u65 Z849 65),(R Z5358 u100 100),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u63 Z1566 63),Z6446,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R (R Z2451 u112 112) u127 127),(R Z7353 u28 28),(R (R Z2451 u112 112) u127 127),(R (R Z2451 u112 112) u127 127)⟩⟩,⟨⟨(R u7 Z335 7),Z4363,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1046 u53 53),(R Z5476 u107 107),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1743,(R Z6791 u116 116),Z1743,Z1743⟩,⟨(R Z2689 u20 20),(R Z7530 u28 28),(R Z2689 u20 20),(R Z2689 u20 20)⟩⟩,⟨⟨(R Z514 u12 12),Z4721,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u84 Z1213 84),(R Z5619 u107 107),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R (R (R (R Z1949 u37 37) u46 46) u54 54) u166 166),(R Z6915 u116 116),(R (R (R (R Z1949 u37 37) u46 46) u54 54) u166 166),(R (R (R (R Z1949 u37 37) u46 46) u54 54) u166 166)⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z7737 u28 28),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨Z679,(R Z5213 u107 107),Z679,Z679⟩,⟨Z1386,Z5762,Z1386,Z1386⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),Z7061,(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,Z3382⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z4079,(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨Z895,(R Z5387 u107 107),Z895,Z895⟩,⟨Z1606,(R Z6558 u28 28),Z1606,Z1606⟩,⟨(R u121 Z2535 121),(R Z7401 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4435 u107 107),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1088,(R Z5512 u107 107),Z1088,Z1088⟩,⟨Z1770,(R Z6840 u28 28),Z1770,Z1770⟩,⟨(R u117 Z2854 117),Z7597,(R u117 Z2854 117),(R u117 Z2854 117)⟩⟩,⟨⟨(R u76 Z581 76),Z4958,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u57 Z1242 57),(R Z5655 u100 100),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u7 Z1995 7),Z6939,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R Z7760 u28 28),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z704,(R Z5247 u100 100),Z704,Z704⟩,⟨(R u76 Z1430 76),(R Z5805 u107 107),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2207,Z7153,Z2207,Z2207⟩,Z3428⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3519,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u71 Z749 71),(R Z5283 u107 107),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1484,Z6014,Z1484,Z1484⟩,⟨(R (R (R (R Z2319 u37 37) u46 46) u61 61) u173 173),(R Z7270 u116 116),(R (R (R (R Z2319 u37 37) u46 46) u61 61) u173 173),(R (R (R (R Z2319 u37 37) u46 46) u61 61) u173 173)⟩⟩,⟨⟨Z293,Z4255,Z293,Z293⟩,⟨Z943,(R Z5431 u100 100),Z943,Z943⟩,⟨Z1653,Z6723,Z1653,Z1653⟩,⟨Z2613,(R Z7452 u28 28),Z2613,Z2613⟩⟩,⟨⟨Z436,Z4535,Z436,Z436⟩,⟨(R u7 Z1139 7),(R Z5553 u107 107),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1825,Z6864,Z1825,Z1825⟩,⟨(R (R Z2925 u116 116) u118 118),(R Z7647 u28 28),(R (R Z2925 u116 116) u118 118),(R (R Z2925 u116 116) u118 118)⟩⟩,⟨⟨Z620,Z5009,Z620,Z620⟩,⟨Z1319,(R Z5693 u100 100),Z1319,Z1319⟩,⟨(R u48 Z2047 48),(R Z6992 u28 28),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191),Z7787,(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191),(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3642,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z798,(R Z5340 u100 100),Z798,Z798⟩,⟨(R u126 Z1544 126),Z6218,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2401,Z7320,Z2401,Z2401⟩⟩,⟨⟨(R u71 Z319 71),Z4319,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u84 Z1008 84),Z5454,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z6759,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R Z2664 u116 116),(R Z7491 u28 28),(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u76 Z477 76),(R Z4615 u107 107),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u71 Z1175 71),(R Z5596 u100 100),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u101 Z1902 101),Z6889,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R u121 Z2955 121),(R Z7703 u116 116),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R Z649 u69 69),Z5045,(R Z649 u69 69),(R Z649 u69 69)⟩,⟨Z1368,Z5730,Z1368,Z1368⟩,⟨(R u121 Z2115 121),(R Z7020 u116 116),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3351,Z7827,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3854,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u65 Z856 65),(R Z5364 u107 107),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1581,(R Z6486 u116 116),Z1581,Z1581⟩,⟨(R u48 Z2461 48),(R Z7361 u28 28),(R u48 Z2461 48),(R u48 Z2461 48)⟩⟩,⟨⟨(R u7 Z339 7),Z4379,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u117 Z1053 117),Z5483,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1756,(R Z6808 u28 28),Z1756,Z1756⟩,⟨(R u117 (R u101 Z2761 101) 117),(R Z7559 u116 116),(R u117 (R u101 Z2761 101) 117),(R u117 (R u101 Z2761 101) 117)⟩⟩,⟨⟨(R u76 Z520 76),(R Z4925 u100 100),(R u76 Z520 76),(R u76 Z520 76)⟩,⟨(R u84 Z1220 84),Z5626,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u101 Z1954 101),(R Z6922 u28 28),(R u101 Z1954 101),(R u101 Z1954 101)⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z7741 u28 28),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨Z683,(R Z5223 u100 100),Z683,Z683⟩,⟨Z1390,Z5774,Z1390,Z1390⟩,⟨Z2173,Z7075,Z2173,Z2173⟩,Z3388⟩⟩,⟨⟨⟨(R u84 (R u76 Z184 76) 84),Z4099,(R u84 (R u76 Z184 76) 84),(R u84 (R u76 Z184 76) 84)⟩,⟨(R u84 Z902 84),Z5394,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R (R (R Z1630 u30 30) u64 64) u160 160),Z6602,(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R (R Z1630 u30 30) u64 64) u160 160)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7416,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨Z386,Z4459,Z386,Z386⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),Z5519,(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨Z1787,(R Z6845 u28 28),Z1787,Z1787⟩,⟨(R u117 Z2863 117),Z7607,(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R u76 Z585 76),Z4966,(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R u121 Z1265 121),(R Z5661 u100 100),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u71 Z2010 71),Z6954,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3104,(R (R Z7764 u28 28) u116 116),Z3104,Z3104⟩⟩,⟨⟨(R u7 Z713 7),(R Z5252 u100 100),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u84 (R u76 Z1434 76) 84),Z5823,(R u84 (R u76 Z1434 76) 84),(R u84 (R u76 Z1434 76) 84)⟩,⟨Z2242,Z7176,Z2242,Z2242⟩,Z3445⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3472,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u7 Z722 7),Z5262,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u76 Z1439 76),Z5854,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u48 Z2248 48),(R Z7200 u116 116),(R u48 Z2248 48),(R u48 Z2248 48)⟩⟩,⟨⟨Z267,Z4199,Z267,Z267⟩,⟨Z907,Z5409,Z907,Z907⟩,⟨Z1638,Z6638,Z1638,Z1638⟩,⟨Z2560,Z7437,Z2560,Z2560⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4478 u100 100) u107 107),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1113,(R Z5526 u100 100),Z1113,Z1113⟩,⟨(R (R Z1813 u100 100) u107 107),Z6851,(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨Z2885,(R Z7616 u116 116),Z2885,Z2885⟩⟩,⟨⟨(R u76 Z590 76),Z4977,(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R u121 Z1276 121),(R Z5669 u100 100),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u101 (R u71 Z2019 71) 101),Z6964,(R u101 (R u71 Z2019 71) 101),(R u101 (R u71 Z2019 71) 101)⟩,⟨Z3120,Z7769,Z3120,Z3120⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3546,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u48 Z768 48),Z5298,(R u48 Z768 48),(R u48 Z768 48)⟩,⟨(R Z1496 u125 125),Z6042,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2334,Z7284,Z2334,Z2334⟩⟩,⟨⟨(R Z298 u69 69),(R Z4267 u100 100),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u84 Z950 84),Z5437,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1658,Z6732,Z1658,Z1658⟩,⟨(R Z2634 u179 179),Z7461,(R Z2634 u179 179),(R Z2634 u179 179)⟩⟩,⟨⟨Z459,Z4559,Z459,Z459⟩,⟨(R u7 Z1148 7),Z5563,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1830,Z6875,Z1830,Z1830⟩,⟨(R u57 Z2939 57),(R Z7671 u116 116),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z628,(R Z5021 u107 107),Z628,Z628⟩,⟨Z1336,(R Z5705 u100 100),Z1336,Z1336⟩,⟨(R (R Z2078 u100 100) u112 112),(R Z7000 u28 28),(R (R Z2078 u100 100) u112 112),(R (R Z2078 u100 100) u112 112)⟩,⟨(R u126 Z3303 126),(R Z7794 u116 116),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3651,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u1 Z817 1),Z5346,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1554,Z6358,Z1554,Z1554⟩,⟨(R u63 (R u48 Z2409 48) 63),Z7338,(R u63 (R u48 Z2409 48) 63),(R u63 (R u48 Z2409 48) 63)⟩⟩,⟨⟨(R u71 Z328 71),Z4331,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z5464 u107 107),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1723,Z6772,Z1723,Z1723⟩,⟨Z2671,(R Z7512 u28 28),Z2671,Z2671⟩⟩,⟨⟨(R u76 Z482 76),Z4674,(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R Z1203 u20 20),Z5606,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u117 (R u101 Z1914 101) 117),Z6894,(R u117 (R u101 Z1914 101) 117),(R u117 (R u101 Z1914 101) 117)⟩,⟨(R u121 Z2963 121),(R Z7725 u116 116),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z654,Z5200,Z654,Z654⟩,⟨Z1374,Z5745,Z1374,Z1374⟩,⟨(R Z2131 u107 107),Z7031,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3359,Z7843,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4055,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z882,Z5374,Z882,Z882⟩,⟨Z1591,(R Z6526 u116 116),Z1591,Z1591⟩,⟨(R (R (R u48 (R Z2478 u46 46) 48) u64 64) u176 176),Z7378,(R (R (R u48 (R Z2478 u46 46) 48) u64 64) u176 176),(R (R (R u48 (R Z2478 u46 46) 48) u64 64) u176 176)⟩⟩,⟨⟨(R u7 Z344 7),Z4411,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u117 Z1064 117),Z5497,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R Z1761 u100 100),(R Z6816 u116 116),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2832,(R Z7589 u28 28),Z2832,Z2832⟩⟩,⟨⟨(R u76 Z573 76),Z4944,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R u84 Z1225 84),Z5640,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z1965,Z6929,Z1965,Z1965⟩,⟨(R u57 Z3034 57),(R Z7747 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z695,Z5236,Z695,Z695⟩,⟨(R u84 Z1422 84),Z5786,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2186,(R Z7132 u28 28),Z2186,Z2186⟩,Z3417⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3498,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u71 Z736 71),(R Z5268 u107 107),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),Z5954,(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨Z2256,(R Z7252 u28 28),Z2256,Z2256⟩⟩,⟨⟨Z285,(R Z4219 u107 107),Z285,Z285⟩,⟨Z915,Z5420,Z915,Z915⟩,⟨Z1642,Z6686,Z1642,Z1642⟩,⟨(R (R (R Z2582 u54 54) u58 58) u178 178),(R Z7444 u28 28),(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R (R Z2582 u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4494 u100 100),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1126 u118 118),Z5532,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R Z1817 u107 107),Z6855,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R (R (R Z2900 u54 54) u64 64) u184 184),(R Z7628 u116 116),(R (R (R Z2900 u54 54) u64 64) u184 184),(R (R (R Z2900 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u76 Z594 76),(R Z4991 u100 100),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1282,(R (R Z5675 u100 100) u107 107),Z1282,Z1282⟩,⟨Z2030,Z6975,Z2030,Z2030⟩,⟨(R u126 Z3202 126),(R Z7774 u116 116),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3609,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u48 Z778 48),Z5313,(R u48 Z778 48),(R u48 Z778 48)⟩,⟨(R u126 Z1530 126),(R Z6062 u28 28),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u126 Z2380 126),Z7295,(R u126 Z2380 126),(R u126 Z2380 126)⟩⟩,⟨⟨(R u7 Z308 7),Z4291,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u84 Z997 84),(R Z5444 u100 100),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z6741,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2657,(R Z7472 u116 116),Z2657,Z2657⟩⟩,⟨⟨(R Z464 u12 12),Z4583,(R Z464 u12 12),(R Z464 u12 12)⟩,⟨(R u71 Z1163 71),Z5584,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1834,(R Z6881 u116 116),Z1834,Z1834⟩,⟨(R u57 Z2946 57),(R Z7692 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z635,(R Z5027 u107 107),Z635,Z635⟩,⟨Z1340,Z5714,Z1340,Z1340⟩,⟨(R (R Z2082 u100 100) u112 112),(R Z7007 u116 116),(R (R Z2082 u100 100) u112 112),(R (R Z2082 u100 100) u112 112)⟩,⟨Z3318,(R Z7801 u116 116),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3795,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u65 Z843 65),(R (R Z5354 u100 100) u107 107),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u63 Z1560 63),(R Z6410 u28 28),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R (R (R Z2448 u107 107) u112 112) u127 127),(R Z7343 u28 28),(R (R (R Z2448 u107 107) u112 112) u127 127),(R (R (R Z2448 u107 107) u112 112) u127 127)⟩⟩,⟨⟨(R u71 Z332 71),Z4347,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1023,Z5471,Z1023,Z1023⟩,⟨Z1734,Z6785,Z1734,Z1734⟩,⟨Z2678,(R Z7526 u28 28),Z2678,Z2678⟩⟩,⟨⟨Z486,Z4687,Z486,Z486⟩,⟨(R u84 Z1209 84),Z5614,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R (R (R (R Z1945 u37 37) u46 46) u54 54) u166 166),(R Z6899 u116 116),(R (R (R (R Z1945 u37 37) u46 46) u54 54) u166 166),(R (R (R (R Z1945 u37 37) u46 46) u54 54) u166 166)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7733 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),Z5209,(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨Z1378,(R Z5756 u107 107),Z1378,Z1378⟩,⟨Z2151,(R Z7058 u28 28),Z2151,Z2151⟩,⟨Z3376,(R Z7849 u116 116),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z4067,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨(R u84 Z891 84),(R Z5382 u107 107),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R Z1603 u127 127),(R Z6542 u28 28),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R u57 Z2509 57),Z7391,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u71 Z364 71),Z4427,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1077,(R Z5509 u100 100),Z1077,Z1077⟩,⟨Z1765,Z6832,Z1765,Z1765⟩,⟨(R u63 Z2843 63),(R Z7594 u28 28),(R u63 Z2843 63),(R u63 Z2843 63)⟩⟩,⟨⟨(R u76 Z578 76),Z4953,(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1232,Z5650,Z1232,Z1232⟩,⟨(R u7 Z1984 7),(R Z6936 u28 28),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R Z3069 u107 107) u127 127),(R (R Z7752 u28 28) u116 116),(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩⟩,⟨⟨Z701,Z5242,Z701,Z701⟩,⟨Z1427,(R Z5794 u107 107),Z1427,Z1427⟩,⟨Z2196,Z7142,Z2196,Z2196⟩,Z3424⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3505,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u71 Z745 71),(R Z5277 u107 107),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1475,Z5998,Z1475,Z1475⟩,⟨Z2295,Z7258,Z2295,Z2295⟩⟩,⟨⟨Z290,Z4246,Z290,Z290⟩,⟨(R Z940 u20 20),Z5425,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1649,Z6715,Z1649,Z1649⟩,⟨(R (R Z2608 u116 116) u118 118),(R Z7449 u28 28),(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4518 u107 107),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u7 Z1132 7),Z5540,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1822,Z6860,Z1822,Z1822⟩,⟨Z2913,Z7636,Z2913,Z2913⟩⟩,⟨⟨(R u76 Z598 76),(R Z4997 u100 100),(R u76 Z598 76),(R u76 Z598 76)⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R Z5682 u100 100),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2042,(R Z6982 u28 28),Z2042,Z2042⟩,⟨(R u126 Z3209 126),Z7779,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3633,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u76 Z790 76),Z5325,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R u126 Z1539 126),Z6114,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u126 Z2393 126),Z7300,(R u126 Z2393 126),(R u126 Z2393 126)⟩⟩,⟨⟨(R u7 Z315 7),Z4306,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u84 Z1002 84),(R Z5449 u100 100),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u65 Z1700 65),(R Z6754 u28 28),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2661 u116 116),(R Z7484 u116 116),(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨Z472,(R Z4603 u107 107),Z472,Z472⟩,⟨(R u71 Z1171 71),(R Z5592 u100 100),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z1838,Z6886,Z1838,Z1838⟩,⟨(R u121 Z2951 121),(R Z7696 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z644,Z5034,Z644,Z644⟩,⟨(R (R Z1363 u28 28) u155 155),(R Z5720 u107 107),(R (R Z1363 u28 28) u155 155),(R (R Z1363 u28 28) u155 155)⟩,⟨(R u57 Z2091 57),Z7013,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3323,(R Z7813 u116 116),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3823,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u65 Z851 65),(R Z5360 u100 100),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u63 Z1569 63),Z6450,(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨(R (R (R Z2452 u107 107) u112 112) u127 127),(R Z7355 u28 28),(R (R (R Z2452 u107 107) u112 112) u127 127),(R (R (R Z2452 u107 107) u112 112) u127 127)⟩⟩,⟨⟨(R u7 Z336 7),Z4371,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1047 u53 53),(R Z5478 u107 107),(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨Z1744,Z6798,Z1744,Z1744⟩,⟨(R Z2691 u20 20),Z7531,(R Z2691 u20 20),(R Z2691 u20 20)⟩⟩,⟨⟨(R Z515 u12 12),Z4723,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u84 Z1215 84),(R Z5620 u107 107),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R (R (R Z1950 u46 46) u54 54) u166 166),Z6919,(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z1950 u46 46) u54 54) u166 166)⟩,⟨(R u57 Z3020 57),(R Z7738 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z680,Z5214,Z680,Z680⟩,⟨Z1387,Z5763,Z1387,Z1387⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),(R Z7072 u28 28),(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,Z3384⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),Z4083,(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨Z897,(R Z5388 u107 107),Z897,Z897⟩,⟨Z1614,(R (R Z6562 u28 28) u116 116),Z1614,Z1614⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7404,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u71 Z368 71),Z4439,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),Z5513,(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨Z1773,(R Z6841 u28 28),Z1773,Z1773⟩,⟨(R u117 Z2855 117),Z7598,(R u117 Z2855 117),(R u117 Z2855 117)⟩⟩,⟨⟨(R u76 Z582 76),Z4960,(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R u57 Z1244 57),(R Z5657 u100 100),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u7 Z1996 7),Z6942,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R (R Z7761 u28 28) u116 116),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z705,(R Z5248 u100 100),Z705,Z705⟩,⟨(R u84 Z1431 84),(R Z5808 u107 107),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2209,Z7154,Z2209,Z2209⟩,Z3430⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3521,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u71 Z751 71),Z5286,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1485,(R Z6022 u116 116),Z1485,Z1485⟩,⟨(R (R (R (R Z2320 u37 37) u46 46) u61 61) u173 173),Z7273,(R (R (R (R Z2320 u37 37) u46 46) u61 61) u173 173),(R (R (R (R Z2320 u37 37) u46 46) u61 61) u173 173)⟩⟩,⟨⟨(R Z294 u69 69),Z4259,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u84 Z944 84),Z5432,(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1654,Z6724,Z1654,Z1654⟩,⟨Z2619,Z7453,Z2619,Z2619⟩⟩,⟨⟨Z440,Z4543,Z440,Z440⟩,⟨(R u7 Z1141 7),(R Z5554 u107 107),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1826,Z6865,Z1826,Z1826⟩,⟨(R (R Z2926 u116 116) u118 118),(R Z7649 u28 28),(R (R Z2926 u116 116) u118 118),(R (R Z2926 u116 116) u118 118)⟩⟩,⟨⟨Z621,Z5010,Z621,Z621⟩,⟨Z1322,(R Z5695 u100 100),Z1322,Z1322⟩,⟨Z2053,(R Z6994 u28 28),Z2053,Z2053⟩,⟨(R (R (R u63 (R Z3233 u61 61) 63) u64 64) u191 191),Z7788,(R (R (R u63 (R Z3233 u61 61) 63) u64 64) u191 191),(R (R (R u63 (R Z3233 u61 61) 63) u64 64) u191 191)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3644,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u76 Z801 76),Z5341,(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R u126 Z1545 126),Z6234,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u48 Z2402 48),(R Z7322 u28 28),(R u48 Z2402 48),(R u48 Z2402 48)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4321 u100 100),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u84 Z1010 84),(R Z5455 u107 107),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1712,Z6760,Z1712,Z1712⟩,⟨Z2665,Z7494,Z2665,Z2665⟩⟩,⟨⟨(R u76 Z478 76),Z4627,(R u76 Z478 76),(R u76 Z478 76)⟩,⟨Z1182,Z5598,Z1182,Z1182⟩,⟨(R u117 (R u101 Z1903 101) 117),Z6890,(R u117 (R u101 Z1903 101) 117),(R u117 (R u101 Z1903 101) 117)⟩,⟨(R u121 Z2956 121),Z7713,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R Z650 u69 69),Z5048,(R Z650 u69 69),(R Z650 u69 69)⟩,⟨Z1369,Z5738,Z1369,Z1369⟩,⟨(R u121 Z2117 121),Z7021,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3352,(R Z7828 u116 116),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3866,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z859,Z5367,Z859,Z859⟩,⟨Z1582,(R Z6494 u28 28),Z1582,Z1582⟩,⟨(R u48 Z2463 48),Z7362,(R u48 Z2463 48),(R u48 Z2463 48)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4387 u107 107),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1054,Z5485,Z1054,Z1054⟩,⟨Z1757,Z6810,Z1757,Z1757⟩,⟨(R u117 (R u101 Z2764 101) 117),(R Z7564 u116 116),(R u117 (R u101 Z2764 101) 117),(R u117 (R u101 Z2764 101) 117)⟩⟩,⟨⟨(R u76 Z522 76),Z4929,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u84 Z1221 84),Z5627,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u101 Z1955 101),Z6923,(R u101 Z1955 101),(R u101 Z1955 101)⟩,⟨(R u63 (R u57 Z3030 57) 63),(R Z7743 u28 28),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨Z686,Z5227,Z686,Z686⟩,⟨Z1391,Z5776,Z1391,Z1391⟩,⟨Z2177,(R Z7097 u28 28),Z2177,Z2177⟩,Z3390⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4103,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z903 84),Z5395,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z6610,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u121 Z2547 121),(R Z7421 u116 116),(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨Z387,Z4463,Z387,Z387⟩,⟨Z1103,(R Z5521 u100 100),Z1103,Z1103⟩,⟨Z1788,(R (R Z6846 u28 28) u116 116),Z1788,Z1788⟩,⟨(R u117 Z2864 117),(R Z7610 u116 116),(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R u76 Z586 76),(R Z4967 u100 100),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R u121 Z1268 121),(R (R Z5663 u100 100) u107 107),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u71 Z2012 71),Z6955,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3107,(R Z7765 u28 28),Z3107,Z3107⟩⟩,⟨⟨(R u7 Z714 7),(R Z5253 u100 100),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u84 Z1435 84),Z5825,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u48 Z2243 48),(R Z7178 u28 28),(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3446⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3489,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u7 Z723 7),Z5263,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u84 (R u76 Z1440 76) 84),Z5855,(R u84 (R u76 Z1440 76) 84),(R u84 (R u76 Z1440 76) 84)⟩,⟨Z2250,(R Z7217 u28 28),Z2250,Z2250⟩⟩,⟨⟨Z268,Z4203,Z268,Z268⟩,⟨Z908,Z5410,Z908,Z908⟩,⟨Z1639,(R Z6646 u116 116),Z1639,Z1639⟩,⟨Z2564,Z7439,Z2564,Z2564⟩⟩,⟨⟨(R u1 Z401 1),(R Z4482 u100 100),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1114,(R Z5527 u100 100),Z1114,Z1114⟩,⟨(R Z1814 u100 100),Z6852,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2888,Z7624,Z2888,Z2888⟩⟩,⟨⟨(R u76 Z591 76),(R Z4982 u107 107),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨(R u121 Z1277 121),(R Z5670 u100 100),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u71 Z2021 71),(R Z6969 u116 116),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R Z3121 u116 116),Z7771,(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3547,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z772,Z5301,Z772,Z772⟩,⟨(R Z1497 u125 125),Z6046,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u101 Z2336 101),(R Z7285 u116 116),(R u101 Z2336 101),(R u101 Z2336 101)⟩⟩,⟨⟨(R u7 Z304 7),Z4271,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u84 Z952 84),Z5438,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1659,Z6733,Z1659,Z1659⟩,⟨(R Z2635 u179 179),(R Z7466 u116 116),(R Z2635 u179 179),(R Z2635 u179 179)⟩⟩,⟨⟨Z460,Z4567,Z460,Z460⟩,⟨(R u7 Z1149 7),Z5564,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1831,(R Z6876 u116 116),Z1831,Z1831⟩,⟨(R u57 Z2940 57),Z7678,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z629,(R Z5023 u107 107),Z629,Z629⟩,⟨Z1337,(R Z5708 u107 107),Z1337,Z1337⟩,⟨(R Z2079 u100 100),Z7001,(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨(R u126 Z3305 126),(R Z7796 u116 116),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3689,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u1 Z823 1),Z5350,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1555,Z6382,Z1555,Z1555⟩,⟨(R u63 (R u48 Z2411 48) 63),Z7339,(R u63 (R u48 Z2411 48) 63),(R u63 (R u48 Z2411 48) 63)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4334 u107 107),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R u84 Z1020 84) u116 116),Z5465,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1724,Z6774,Z1724,Z1724⟩,⟨Z2672,Z7518,Z2672,Z2672⟩⟩,⟨⟨Z483,Z4675,Z483,Z483⟩,⟨(R Z1205 u20 20),(R Z5608 u107 107),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u101 (R Z1919 u69 69) 101),Z6896,(R u101 (R Z1919 u69 69) 101),(R u101 (R Z1919 u69 69) 101)⟩,⟨(R (R u121 Z2964 121) u125 125),Z7727,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z657,Z5205,Z657,Z657⟩,⟨Z1375,Z5750,Z1375,Z1375⟩,⟨Z2136,(R Z7034 u116 116),Z2136,Z2136⟩,⟨Z3372,(R Z7844 u116 116),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4059,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z884,Z5376,Z884,Z884⟩,⟨Z1600,Z6530,Z1600,Z1600⟩,⟨(R (R (R u48 Z2479 48) u64 64) u176 176),(R Z7381 u116 116),(R (R (R u48 Z2479 48) u64 64) u176 176),(R (R (R u48 Z2479 48) u64 64) u176 176)⟩⟩,⟨⟨(R u71 Z361 71),Z4414,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u117 Z1067 117),Z5500,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z1762 u100 100),Z6822,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u63 Z2833 63),(R Z7590 u28 28),(R u63 Z2833 63),(R u63 Z2833 63)⟩⟩,⟨⟨(R u76 Z574 76),Z4946,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u84 Z1226 84),Z5641,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z1968,(R Z6930 u116 116),Z1968,Z1968⟩,⟨(R u121 Z3046 121),(R Z7749 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z696,Z5237,Z696,Z696⟩,⟨(R u76 Z1423 76),(R Z5790 u107 107),(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨Z2187,(R Z7134 u28 28),Z2187,Z2187⟩,Z3418⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3500,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u71 Z739 71),Z5269,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),Z5974,(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨(R u48 Z2259 48),(R Z7253 u28 28),(R u48 Z2259 48),(R u48 Z2259 48)⟩⟩,⟨⟨Z287,Z4223,Z287,Z287⟩,⟨Z917,Z5421,Z917,Z917⟩,⟨Z1643,(R Z6694 u116 116),Z1643,Z1643⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),(R Z7445 u28 28),(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4495 u100 100),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1127 u118 118),(R Z5533 u107 107),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z1819,Z6856,Z1819,Z1819⟩,⟨(R (R (R Z2902 u54 54) u64 64) u184 184),(R Z7630 u116 116),(R (R (R Z2902 u54 54) u64 64) u184 184),(R (R (R Z2902 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u76 Z595 76),(R Z4992 u100 100),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1288,(R (R Z5677 u100 100) u107 107),Z1288,Z1288⟩,⟨(R u48 Z2032 48),Z6978,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u126 Z3203 126),Z7775,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩⟩,⟨⟨⟨Z35,Z3611,Z35,Z35⟩,⟨(R Z779 u12 12),(R Z5315 u100 100),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u126 Z1533 126),Z6074,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R u126 Z2382 126),(R Z7297 u28 28),(R u126 Z2382 126),(R u126 Z2382 126)⟩⟩,⟨⟨(R u7 Z309 7),Z4295,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u84 Z998 84),(R (R Z5445 u100 100) u107 107),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u65 Z1694 65),Z6743,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2658,(R Z7481 u116 116),Z2658,Z2658⟩⟩,⟨⟨(R u76 Z467 76),(R Z4591 u107 107),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u71 Z1165 71),(R Z5587 u100 100),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z1835,(R Z6883 u116 116),Z1835,Z1835⟩,⟨(R u57 Z2947 57),(R Z7693 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z637,Z5030,Z637,Z637⟩,⟨Z1341,Z5715,Z1341,Z1341⟩,⟨Z2083,Z7009,Z2083,Z2083⟩,⟨Z3319,Z7808,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3799,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u65 Z845 65),(R Z5355 u100 100),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u63 Z1562 63),Z6422,(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨(R (R Z2449 u107 107) u112 112),Z7348,(R (R Z2449 u107 107) u112 112),(R (R Z2449 u107 107) u112 112)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4350,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨Z1028,(R Z5473 u107 107),Z1028,Z1028⟩,⟨Z1735,Z6786,Z1735,Z1735⟩,⟨Z2680,(R Z7527 u28 28),Z2680,Z2680⟩⟩,⟨⟨Z491,Z4699,Z491,Z491⟩,⟨Z1210,Z5615,Z1210,Z1210⟩,⟨(R (R (R Z1946 u37 37) u46 46) u166 166),Z6900,(R (R (R Z1946 u37 37) u46 46) u166 166),(R (R (R Z1946 u37 37) u46 46) u166 166)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z7734 u28 28),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),(R Z5210 u100 100),(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨Z1384,(R Z5758 u107 107),Z1384,Z1384⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),Z7059,(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,⟨Z3378,(R Z7851 u116 116),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4071,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u84 Z892 84),(R Z5384 u107 107),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R Z1604 u127 127),(R Z6550 u28 28),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u57 Z2515 57),Z7392,(R u57 Z2515 57),(R u57 Z2515 57)⟩⟩,⟨⟨(R u71 Z365 71),Z4431,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1079,Z5510,Z1079,Z1079⟩,⟨Z1767,Z6834,Z1767,Z1767⟩,⟨(R Z2848 u53 53),(R (R Z7595 u28 28) u116 116),(R Z2848 u53 53),(R Z2848 u53 53)⟩⟩,⟨⟨(R u76 Z579 76),(R Z4954 u100 100),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1235,(R Z5653 u100 100),Z1235,Z1235⟩,⟨(R u7 Z1986 7),Z6937,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3071,(R Z7753 u28 28),Z3071,Z3071⟩⟩,⟨⟨Z702,Z5244,Z702,Z702⟩,⟨(R u84 (R u76 Z1428 76) 84),(R Z5802 u107 107),(R u84 (R u76 Z1428 76) 84),(R u84 (R u76 Z1428 76) 84)⟩,⟨Z2198,Z7145,Z2198,Z2198⟩,Z3425⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3506,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u71 Z746 71),(R Z5280 u107 107),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1476,Z6002,Z1476,Z1476⟩,⟨(R (R (R (R Z2316 u37 37) u46 46) u61 61) u173 173),Z7261,(R (R (R (R Z2316 u37 37) u46 46) u61 61) u173 173),(R (R (R (R Z2316 u37 37) u46 46) u61 61) u173 173)⟩⟩,⟨⟨Z291,Z4247,Z291,Z291⟩,⟨(R Z941 u20 20),Z5426,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1650,Z6716,Z1650,Z1650⟩,⟨(R Z2611 u118 118),(R Z7450 u28 28),(R Z2611 u118 118),(R Z2611 u118 118)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4519 u107 107),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u7 Z1135 7),Z5545,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1823,(R Z6861 u116 116),Z1823,Z1823⟩,⟨Z2914,Z7639,Z2914,Z2914⟩⟩,⟨⟨Z599,(R Z4999 u100 100),Z599,Z599⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R Z5684 u100 100),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨(R u48 Z2044 48),Z6988,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u126 (R (R Z3210 u118 118) u125 125) 126),(R Z7780 u116 116),(R u126 (R (R Z3210 u118 118) u125 125) 126),(R u126 (R (R Z3210 u118 118) u125 125) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3635,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u76 Z795 76),(R Z5328 u100 100),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R u126 Z1541 126),Z6126,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u126 Z2394 126),(R Z7305 u116 116),(R u126 Z2394 126),(R u126 Z2394 126)⟩⟩,⟨⟨(R u7 Z316 7),Z4307,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u84 Z1004 84),(R Z5451 u100 100),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u65 Z1701 65),Z6756,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2662 u116 116),(R Z7486 u116 116),(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨Z473,(R Z4611 u107 107),Z473,Z473⟩,⟨(R u71 Z1172 71),(R Z5593 u100 100),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u101 Z1899 101),Z6887,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u121 Z2952 121),Z7698,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R Z646 u69 69),Z5042,(R Z646 u69 69),(R Z646 u69 69)⟩,⟨(R (R Z1364 u28 28) u155 155),(R Z5722 u107 107),(R (R Z1364 u28 28) u155 155),(R (R Z1364 u28 28) u155 155)⟩,⟨(R u57 Z2093 57),Z7017,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3325,Z7823,Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z87,Z3824,Z87,Z87⟩,⟨(R u65 Z853 65),(R Z5361 u100 100),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1574,Z6474,Z1574,Z1574⟩,⟨(R (R Z2453 u107 107) u127 127),(R Z7357 u28 28),(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4374 u100 100),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1049 u53 53),(R Z5479 u107 107),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z1746,Z6799,Z1746,Z1746⟩,⟨(R Z2692 u20 20),Z7536,(R Z2692 u20 20),(R Z2692 u20 20)⟩⟩,⟨⟨(R Z518 u12 12),Z4921,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1217,(R Z5622 u107 107),Z1217,Z1217⟩,⟨(R u101 Z1951 101),Z6920,(R u101 Z1951 101),(R u101 Z1951 101)⟩,⟨(R u57 Z3021 57),(R (R Z7739 u28 28) u116 116),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z681,Z5220,Z681,Z681⟩,⟨Z1388,Z5765,Z1388,Z1388⟩,⟨Z2164,Z7073,Z2164,Z2164⟩,Z3385⟩⟩,⟨⟨⟨(R u84 Z179 84),(R Z4087 u107 107),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z899,Z5391,Z899,Z899⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R Z6566 u28 28),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u121 Z2541 121),(R Z7409 u116 116),(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u71 Z369 71),Z4447,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),Z5515,(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨Z1779,(R Z6843 u28 28),Z1779,Z1779⟩,⟨Z2857,(R Z7603 u116 116),Z2857,Z2857⟩⟩,⟨⟨(R u76 Z583 76),Z4963,(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R u57 Z1245 57),(R Z5658 u100 100),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u7 Z1997 7),(R Z6944 u116 116),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),(R Z7762 u28 28),(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z5249 u100 100) u107 107),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u76 Z1432 76),(R Z5809 u107 107),(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨(R Z2210 u171 171),(R Z7156 u116 116),(R Z2210 u171 171),(R Z2210 u171 171)⟩,Z3441⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3522,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z754,Z5287,Z754,Z754⟩,⟨Z1487,Z6026,Z1487,Z1487⟩,⟨(R u101 Z2323 101),Z7274,(R u101 Z2323 101),(R u101 Z2323 101)⟩⟩,⟨⟨(R Z295 u69 69),Z4263,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u84 Z945 84),Z5433,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1655,Z6726,Z1655,Z1655⟩,⟨Z2620,Z7454,Z2620,Z2620⟩⟩,⟨⟨Z446,Z4547,Z446,Z446⟩,⟨(R u7 Z1143 7),(R Z5557 u107 107),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1827,Z6866,Z1827,Z1827⟩,⟨(R (R Z2927 u116 116) u118 118),Z7657,(R (R Z2927 u116 116) u118 118),(R (R Z2927 u116 116) u118 118)⟩⟩,⟨⟨Z624,(R Z5012 u107 107),Z624,Z624⟩,⟨Z1325,(R Z5696 u100 100),Z1325,Z1325⟩,⟨Z2059,(R Z6996 u28 28),Z2059,Z2059⟩,⟨(R (R (R u63 (R Z3234 u61 61) 63) u64 64) u191 191),(R Z7789 u116 116),(R (R (R u63 (R Z3234 u61 61) 63) u64 64) u191 191),(R (R (R u63 (R Z3234 u61 61) 63) u64 64) u191 191)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3645,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z808 u112 112),Z5342,(R Z808 u112 112),(R Z808 u112 112)⟩,⟨(R u126 Z1546 126),Z6246,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u63 (R u48 Z2404 48) 63),Z7332,(R u63 (R u48 Z2404 48) 63),(R u63 (R u48 Z2404 48) 63)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4322 u100 100),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u84 Z1013 84),Z5456,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1713,(R Z6762 u116 116),Z1713,Z1713⟩,⟨Z2667,(R Z7502 u28 28),Z2667,Z2667⟩⟩,⟨⟨(R u76 Z479 76),Z4631,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1191,(R Z5599 u107 107),Z1191,Z1191⟩,⟨(R u117 (R u101 Z1905 101) 117),(R Z6891 u28 28),(R u117 (R u101 Z1905 101) 117),(R u117 (R u101 Z1905 101) 117)⟩,⟨(R u121 Z2957 121),Z7714,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R Z651 u69 69),Z5049,(R Z651 u69 69),(R Z651 u69 69)⟩,⟨Z1370,Z5740,Z1370,Z1370⟩,⟨(R u121 Z2119 121),Z7027,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3353,Z7829,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3868,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z864,Z5370,Z864,Z864⟩,⟨Z1584,Z6506,Z1584,Z1584⟩,⟨(R u48 Z2472 48),Z7365,(R u48 Z2472 48),(R u48 Z2472 48)⟩⟩,⟨⟨(R u7 Z341 7),Z4391,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u117 Z1056 117),Z5486,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1758,Z6811,Z1758,Z1758⟩,⟨(R (R (R u117 Z2767 117) u118 118) u125 125),(R Z7568 u28 28),(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R u117 Z2767 117) u118 118) u125 125)⟩⟩,⟨⟨(R u76 Z525 76),Z4934,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1222,Z5629,Z1222,Z1222⟩,⟨(R u101 Z1957 101),Z6924,(R u101 Z1957 101),(R u101 Z1957 101)⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z7744 u28 28),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨Z687,Z5229,Z687,Z687⟩,⟨Z1392,Z5777,Z1392,Z1392⟩,⟨Z2180,(R Z7128 u28 28),Z2180,Z2180⟩,Z3412⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4111,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z904 84),Z5403,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1633,Z6614,Z1633,Z1633⟩,⟨(R u121 Z2548 121),(R Z7424 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4471 u100 100),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1105,(R Z5522 u100 100),Z1105,Z1105⟩,⟨Z1790,(R Z6847 u28 28),Z1790,Z1790⟩,⟨(R Z2876 u127 127),Z7613,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u76 Z587 76),Z4971,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u121 Z1270 121),(R Z5664 u100 100),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u71 Z2013 71),(R Z6957 u116 116),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3116,(R (R Z7766 u28 28) u116 116),Z3116,Z3116⟩⟩,⟨⟨(R u7 Z716 7),(R Z5256 u100 100),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u76 Z1436 76),Z5826,(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨Z2244,Z7183,Z2244,Z2244⟩,Z3469⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36947 ok36947)
