import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s36700 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1105931) (lf 7969885249331675054128) (lf 57349)) (node (lf 1859747) (lf 126454307012636) (lf 1859747) (lf 1859747)) (node (lf 55531042054213) (lf 8486529206778466173004) (lf 55531042054213) (lf 55531042054213)) (node (lf 61029808136231) (lf 1130525565549002822) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1155085) (lf 5771952139) (lf 1155085) (lf 1155085)) (node (lf 128655344107682) (lf 100067638165556) (lf 128655344107682) (lf 128655344107682)) (node (lf 981897982156300482) (lf 131956025983066) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 1080995317913796814) (lf 7305658325498614562824) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 14161240211) (lf 85772107743256) (lf 14161240211) (lf 14161240211)) (node (lf 12148170915) (lf 9150503894947532996662) (lf 12148170915) (lf 12148170915)) (node (lf 48933972254741) (lf 1130500272888872972) (lf 48933972254741) (lf 48933972254741)) (node (lf 9445854497302812229816) (lf 7305766414088694906892) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 120409073901723) (lf 131951596797976) (lf 120409073901723) (lf 120409073901723)) (node (lf 34638576115739) (lf 1116998268757917760) (lf 34638576115739) (lf 34638576115739)) (node (lf 120410684874907) (lf 1130494776941264932) (lf 120410684874907) (lf 120410684874907)) (node (lf 3326241) (lf 8191246163922941165590) (lf 3326241) (lf 3326241)))) (node (node (node (lf 1335429) (lf 810733703893778460) (lf 999907981276201030) (lf 1335429)) (node (lf 15369281669) (lf 8855256905078282829868) (lf 15369281669) (lf 15369281669)) (node (lf 1026937276495052932) (lf 1053958868151484500) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 9076870067985174806694) (lf 7969624018563054534664) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 918828891648401540) (lf 1026937272333533268) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 3288719399) (lf 8412634130898297126964) (lf 3288719399) (lf 3288719399)) (node (lf 112713499443340) (lf 9150639028225121796196) (lf 112713499443340) (lf 112713499443340)) (node (lf 974899) (lf 999900281473581064) (lf 974899) (lf 974899))) (node (node (lf 84023517438318590189256710) (lf 102264782405656) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 134152768102564) (lf 123157516910646) (lf 134152768102564) (lf 134152768102564)) (node (lf 65426780905495) (lf 134701985955860) (lf 65426780905495) (lf 65426780905495)) (node (lf 1157561459784024256) (lf 107756703186964) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 10537353356) (lf 98966515908636) (lf 10537353356) (lf 10537353356)) (node (lf 11732417495893667069982) (lf 1117004865827602504) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 1008928926708908190) (lf 1130500274633703462) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3277119) (lf 101166075904032) (lf 3277119) (lf 3277119)))) (node (node (node (lf 4630618117) (lf 1053936877918584843) (lf 8781623061066245931070) (lf 4630618117)) (node (lf 15503646887) (lf 8634031084182186917932) (lf 15503646887) (lf 15503646887)) (node (lf 126457663250566) (lf 8634112170965712289876) (lf 126457663250566) (lf 126457663250566)) (node (lf 7181451338) (lf 6493929528659879837704) (lf 7181451338) (lf 7181451338))) (node (node (lf 1695889) (lf 14630838362) (lf 1695889) (lf 1695889)) (node (lf 62126769446959) (lf 1116991671688151092) (lf 62126769446959) (lf 62126769446959)) (node (lf 14966972619) (lf 134699301470216) (lf 14966972619) (lf 14966972619)) (node (lf 2056371) (lf 675616911396077580) (lf 2056371) (lf 2056371))) (node (node (lf 48929945346057) (lf 8265060162915189489688) (lf 48929945346057) (lf 48929945346057)) (node (lf 100617327796375) (lf 112162668904506) (lf 100617327796375) (lf 100617327796375)) (node (lf 66526963769429) (lf 1130500273559961622) (lf 66526963769429) (lf 66526963769429)) (node (lf 3326217) (lf 130854232637460) (lf 3326217) (lf 3326217))) (node (node (lf 10671579287) (lf 918820090991411228) (lf 10671579287) (lf 10671579287)) (node (lf 35738356162593) (lf 1117012562409111624) (lf 35738356162593) (lf 35738356162593)) (node (lf 17181712600) (lf 1103490772168654896) (lf 17181712600) (lf 17181712600)) (node (lf 3244363) (lf 972886377069330464) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1122439) (lf 12080701492) (lf 1122439) (lf 1122439)) (node (lf 12416589961) (lf 9150593961442522431532) (lf 12416589961) (lf 12416589961)) (node (lf 58829979607107) (lf 1080989262411497558) (lf 58829979607107) (lf 58829979607107)) (node (lf 8855504637150434525356) (lf 792708304429383688) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 3288604689) (lf 15436144742) (lf 3288604689) (lf 3288604689)) (node (lf 132504104607917) (lf 128654940913716) (lf 132504104607917) (lf 132504104607917)) (node (lf 12396716463577138528272) (lf 1130514566271811592) (lf 12396716463577138528272) (lf 12396716463577138528272)) (node (lf 16712130791) (lf 7010456379322219577356) (lf 16712130791) (lf 16712130791))) (node (node (lf 50029725442067) (lf 8486484142194890063896) (lf 50029725442067) (lf 50029725442067)) (node (lf 106115288719513) (lf 9150639005135377612858) (lf 106115288719513) (lf 106115288719513)) (node (lf 136354476007636) (lf 1130514567479771162) (lf 136354476007636) (lf 136354476007636)) (node (lf 3277077) (lf 7305658333195195957270) (lf 3277077) (lf 3277077))) (node (node (lf 87046201075363972919820312) (lf 1026906483659030556) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 5033746499) (lf 16107044936) (lf 5033746499) (lf 5033746499)) (node (lf 1876069) (lf 134706147819630) (lf 1876069) (lf 1876069)) (node (lf 3318163) (lf 891813892429758502) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 548869) (lf 83571943997464) (lf 891817192172601406) (lf 548869)) (node (lf 10773132750418740527108) (lf 131951865233436) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 97926681079912863791333380) (lf 8634112166567665778764) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15504007367) (lf 1130525566756962392) (lf 15504007367) (lf 15504007367))) (node (node (lf 81000834017446539126980612) (lf 128651921014856) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3221594148) (lf 102266661453876) (lf 3221594148) (lf 3221594148)) (node (lf 1053962173398212802) (lf 8855464099248444571744) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1080995317645164718) (lf 8781397851398063046664) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 46732801155093) (lf 8855211858086892765208) (lf 46732801155093) (lf 46732801155093)) (node (lf 12282388627) (lf 8486457137089800208438) (lf 12282388627) (lf 12282388627)) (node (lf 48384216432660) (lf 1103490769752735756) (lf 48384216432660) (lf 48384216432660)) (node (lf 2105595) (lf 8781623033578455236620) (lf 2105595) (lf 2105595))) (node (node (lf 981886983952629915) (lf 8412490002516081475612) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 12819325107) (lf 8412724209487914467392) (lf 12819325107) (lf 12819325107)) (node (lf 1126020317460381850) (lf 138001058660388) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3162407) (lf 891797393312579610) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1597575) (lf 954848888546885643) (lf 1071967774337515594) (lf 1597575)) (node (lf 125906229436549) (lf 954857684640268332) (lf 125906229436549) (lf 125906229436549)) (node (lf 47833655337027) (lf 8486484175180238897236) (lf 47833655337027) (lf 47833655337027)) (node (lf 16712081639) (lf 74768938336264) (lf 16712081639) (lf 16712081639))) (node (node (lf 385041) (lf 1117009264881107028) (lf 385041) (lf 385041)) (node (lf 7449468967) (lf 112162266251316) (lf 7449468967) (lf 7449468967)) (node (lf 1695823) (lf 128658296356966) (lf 1695823) (lf 1695823)) (node (lf 64877763379250) (lf 7453340364479616499720) (lf 64877763379250) (lf 64877763379250))) (node (node (lf 100615985504407) (lf 105563317338136) (lf 100615985504407) (lf 100615985504407)) (node (lf 30239992635415) (lf 9150611981338590085174) (lf 30239992635415) (lf 30239992635415)) (node (lf 1777753) (lf 138001460477972) (lf 1777753) (lf 1777753)) (node (lf 3227907) (lf 891802890870751252) (lf 3227907) (lf 3227907))) (node (node (lf 1286284) (lf 8855256896282189807644) (lf 1286284) (lf 1286284)) (node (lf 106115691405471) (lf 1035944469373550664) (lf 106115691405471) (lf 106115691405471)) (node (lf 122610177917086) (lf 1103489671985922086) (lf 122610177917086) (lf 122610177917086)) (node (lf 3195205) (lf 101166881308704) (lf 3195205) (lf 3195205)))) (node (node (node (lf 9463472261) (lf 864790093561856052) (lf 8191327254005001420868) (lf 9463472261)) (node (lf 12416589991) (lf 981879282807259180) (lf 12416589991) (lf 12416589991)) (node (lf 40136939708425) (lf 8855491114249139077204) (lf 40136939708425) (lf 40136939708425)) (node (lf 15772442827) (lf 7453160220494521352200) (lf 15772442827) (lf 15772442827))) (node (node (lf 1433759) (lf 1035951068658057312) (lf 1433759) (lf 1433759)) (node (lf 11216124826914795126800) (lf 8634058110177997701172) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 16040845519) (lf 1103473177297993736) (lf 16040845519) (lf 16040845519)) (node (lf 9224480056518695862450) (lf 747674506507747340) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 48930482233353) (lf 954846689658306584) (lf 48930482233353) (lf 48930482233353)) (node (lf 135801968320663) (lf 9150539925943575281722) (lf 135801968320663) (lf 135801968320663)) (node (lf 66526426865689) (lf 1130512368188047382) (lf 66526426865689) (lf 66526426865689)) (node (lf 3260685) (lf 909835981346619412) (lf 3260685) (lf 3260685))) (node (node (lf 14966579351) (lf 1116978477548503068) (lf 14966579351) (lf 14966579351)) (node (lf 106115691389105) (lf 15033172040) (lf 106115691389105) (lf 106115691389105)) (node (lf 6778806339) (lf 1130525564072607792) (lf 6778806339) (lf 6778806339)) (node (lf 3244369) (lf 7305658340891777351716) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1122313) (lf 12214255627) (lf 1122313) (lf 1122313)) (node (lf 828759099600830600) (lf 8634112148975479734316) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 99740291233316286277107722) (lf 1117021358502264918) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 62129856929839) (lf 909801896485847048) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 11879456909) (lf 1117024658043895920) (lf 11879456909) (lf 11879456909)) (node (lf 16174686353) (lf 102266795671606) (lf 16174686353) (lf 16174686353)) (node (lf 5839167571) (lf 1130525561388253192) (lf 5839167571) (lf 5839167571)) (node (lf 2039929) (lf 855760899175350284) (lf 2039929) (lf 2039929))) (node (node (lf 50031738707987) (lf 8855446045267516456984) (lf 50031738707987) (lf 50031738707987)) (node (lf 136901614297241) (lf 954868679756546112) (lf 136901614297241) (lf 136901614297241)) (node (lf 136354476007576) (lf 137999849668640) (lf 136354476007576) (lf 136354476007576)) (node (lf 3277079) (lf 891813891356016662) (lf 3277079) (lf 3277079))) (node (node (lf 1335331) (lf 8634058096983858167836) (lf 1335331) (lf 1335331)) (node (lf 15235326147) (lf 8855392030659290234956) (lf 15235326147) (lf 15235326147)) (node (lf 55531914428452) (lf 1130512370872401982) (lf 55531914428452) (lf 55531914428452)) (node (lf 3309935) (lf 1071957877524906022) (lf 3309935) (lf 3309935))))) (node (node (node (node (lf 286731) (lf 83571944112152) (lf 1071961177267748926) (lf 286731)) (node (lf 15369281699) (lf 8633886968994110799916) (lf 15369281699) (lf 15369281699)) (node (lf 125908377182403) (lf 9150639015030982262860) (lf 125908377182403) (lf 125908377182403)) (node (lf 16577781959) (lf 5534653800828964536328) (lf 16577781959) (lf 16577781959))) (node (node (lf 112710479126669) (lf 112159246434380) (lf 112710479126669) (lf 112710479126669)) (node (lf 11879686309) (lf 918833285130944564) (lf 11879686309) (lf 11879686309)) (node (lf 42336231399437) (lf 126458870415456) (lf 42336231399437) (lf 42336231399437)) (node (lf 7584202800) (lf 7453277314084833198088) (lf 7584202800) (lf 7584202800))) (node (node (lf 83417800140907063963435012) (lf 810731501582188568) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1482805) (lf 116560447045686) (lf 1482805) (lf 1482805)) (node (lf 134154714497220) (lf 1130534357749841932) (lf 134154714497220) (lf 134154714497220)) (node (lf 2007277) (lf 909809593067159572) (lf 2007277) (lf 2007277))) (node (node (lf 18143888236565) (lf 94568469331996) (lf 18143888236565) (lf 18143888236565)) (node (lf 1126004372998078618) (lf 128655746220096) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 53332690001999) (lf 1130512369127571492) (lf 53332690001999) (lf 53332690001999)) (node (lf 3309863) (lf 7305703371390492999706) (lf 3309863) (lf 3309863)))) (node (node (node (lf 873787397950718084) (lf 10470088732) (lf 7305793463174249873470) (lf 873787397950718084)) (node (lf 56628540203047) (lf 11543314476) (lf 56628540203047) (lf 56628540203047)) (node (lf 56630687883331) (lf 8412724220483030745172) (lf 56630687883331) (lf 56630687883331)) (node (lf 2040037) (lf 882780298318872584) (lf 2040037) (lf 2040037))) (node (node (lf 385031) (lf 123154362794070) (lf 385031) (lf 385031)) (node (lf 16040468655) (lf 8486457135990288580660) (lf 16040468655) (lf 16040468655)) (node (lf 909391) (lf 136355146301546) (lf 909391) (lf 909391)) (node (lf 2007251) (lf 7305793433487435923464) (lf 2007251) (lf 2007251))) (node (node (lf 819742003801809030) (lf 1008889885857742872) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 65424633159703) (lf 128655075131446) (lf 65424633159703) (lf 65424633159703)) (node (lf 48934106603545) (lf 138002265882644) (lf 48934106603545) (lf 48934106603545)) (node (lf 3318163) (lf 101166881308692) (lf 3318163) (lf 3318163))) (node (node (lf 4228128799) (lf 8633913981795782049820) (lf 4228128799) (lf 4228128799)) (node (lf 105015911309471) (lf 14227767368) (lf 105015911309471) (lf 105015911309471)) (node (lf 6510338081) (lf 1130514568285077542) (lf 6510338081) (lf 6510338081)) (node (lf 3162439) (lf 108863999754272) (lf 3162439) (lf 3162439)))) (node (node (node (lf 13221601413) (lf 954862086109429812) (lf 8191327255104513048646) (lf 13221601413)) (node (lf 1515687) (lf 11543429164) (lf 1515687) (lf 1515687)) (node (lf 5973286981) (lf 136353669906516) (lf 5973286981) (lf 5973286981)) (node (lf 15906726093) (lf 693629111553441800) (lf 15906726093) (lf 15906726093))) (node (node (lf 1187857) (lf 1080987064931844192) (lf 1187857) (lf 1187857)) (node (lf 132503030849709) (lf 123157382692916) (lf 132503030849709) (lf 132503030849709)) (node (lf 7584096335) (lf 134702523547656) (lf 7584096335) (lf 7584096335)) (node (lf 2007221) (lf 882782497342128140) (lf 2007221) (lf 2007221))) (node (node (lf 119309428007063) (lf 9150539907251877609496) (lf 119309428007063) (lf 119309428007063)) (node (lf 9076626847213796245654) (lf 8412697184591615311930) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 66526426767385) (lf 137999044313114) (lf 66526426767385) (lf 66526426767385)) (node (lf 3211535) (lf 999917870841004052) (lf 3211535) (lf 3211535))) (node (node (lf 53330676293663) (lf 9150503880653881835548) (lf 53330676293663) (lf 53330676293663)) (node (lf 106115624272048) (lf 1117018059967332424) (lf 106115624272048) (lf 106115624272048)) (node (lf 15369789635) (lf 138001461477438) (lf 15369789635) (lf 15369789635)) (node (lf 3178841) (lf 999900283352629284) (lf 3178841) (lf 3178841)))) (node (node (node (lf 9740205143287027277830) (lf 954868683179196480) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 15772000419) (lf 128654404042796) (lf 15772000419) (lf 15772000419)) (node (lf 129206509478091) (lf 16643981398) (lf 129206509478091) (lf 129206509478091)) (node (lf 110620845065368920025317422) (lf 828752500516749320) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1543675923) (lf 16643981323) (lf 1543675923) (lf 1543675923)) (node (lf 3691421747) (lf 981884780365283382) (lf 3691421747) (lf 3691421747)) (node (lf 14698586323) (lf 137998104690700) (lf 14698586323) (lf 14698586323)) (node (lf 991320) (lf 7305658327697637818380) (lf 991320) (lf 991320))) (node (node (lf 85232590957989897410068490) (lf 8855464059666025971736) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12416622745) (lf 7822338327135587500096) (lf 12416622745) (lf 12416622745)) (node (lf 52232909840411) (lf 138001460477984) (lf 52232909840411) (lf 52232909840411)) (node (lf 3195163) (lf 1071957876451164182) (lf 3195163) (lf 3195163))) (node (node (lf 11208532131) (lf 8634085118581622439964) (lf 11208532131) (lf 11208532131)) (node (lf 14161633475) (lf 1117004865827684428) (lf 14161633475) (lf 14161633475)) (node (lf 15906676933) (lf 1130534361105285182) (lf 15906676933) (lf 15906676933)) (node (lf 3219847) (lf 7969885243834116915238) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 548899) (lf 1080947482513244184) (lf 999906881764573252) (lf 548899)) (node (lf 11611185285) (lf 819749695013699628) (lf 11611185285) (lf 11611185285)) (node (lf 125908377182341) (lf 136353133035596) (lf 125908377182341) (lf 125908377182341)) (node (lf 127008828350631) (lf 6493884492663606050824) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 112711552835717) (lf 116557292945492) (lf 112711552835717) (lf 112711552835717)) (node (lf 130304007577741) (lf 1116991671688036404) (lf 130304007577741) (lf 130304007577741)) (node (lf 112713566560397) (lf 136354475212896) (lf 112713566560397) (lf 112713566560397)) (node (lf 17248952497) (lf 882806691161735176) (lf 17248952497) (lf 17248952497))) (node (node (lf 30238650343447) (lf 98966247473176) (lf 30238650343447) (lf 30238650343447)) (node (lf 3557064724) (lf 8634058111277509328950) (lf 3557064724) (lf 3557064724)) (node (lf 48934106488855) (lf 16844587028) (lf 48934106488855) (lf 48934106488855)) (node (lf 17249018049) (lf 891797393312530452) (lf 17249018049) (lf 17249018049))) (node (node (lf 17594132414484) (lf 8486313007608072929308) (lf 17594132414484) (lf 17594132414484)) (node (lf 35738356244511) (lf 1008918473160097864) (lf 35738356244511) (lf 35738356244511)) (node (lf 12913153249393488019486) (lf 1130525563267301412) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3244337) (lf 8191210137324945391642) (lf 3244337) (lf 3244337)))) (node (node (node (lf 2483101701) (lf 954857684640038923) (lf 7969885257028256448574) (lf 2483101701)) (node (lf 10847144912193109417990) (lf 9150503889449974857772) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 98531217821735768159698950) (lf 8634103163766457532500) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 61030076801099) (lf 999873890375335944) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 81605370723245044590002182) (lf 136348502523990) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12819226791) (lf 116560312827956) (lf 12819226791) (lf 12819226791)) (node (lf 6375989319) (lf 137997836255240) (lf 6375989319) (lf 6375989319)) (node (lf 2023635) (lf 8191246156226359771144) (lf 2023635) (lf 2023635))) (node (node (lf 13745439023113) (lf 1080947480969412632) (lf 13745439023113) (lf 13745439023113)) (node (lf 101717107859607) (lf 8633941019886220738618) (lf 101717107859607) (lf 101717107859607)) (node (lf 66526426882121) (lf 137998775877654) (lf 66526426882121) (lf 66526426882121)) (node (lf 3211529) (lf 107764488110100) (lf 3211529) (lf 3211529))) (node (node (lf 6375596059) (lf 864776895194464284) (lf 6375596059) (lf 6375596059)) (node (lf 864796144299262110) (lf 131948912230472) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 140752589668568) (lf 134702523875376) (lf 140752589668568) (lf 140752589668568)) (node (lf 3293511) (lf 891817184522125344) (lf 3293511) (lf 3293511)))) (node (node (node (lf 73735) (lf 1026919677798285323) (lf 73735) (lf 73735)) (node (lf 1450149) (lf 8412724198492798189612) (lf 1450149) (lf 1450149)) (node (lf 1663051) (lf 1053965465221333078) (lf 1663051) (lf 1663051)) (node (lf 16175177901) (lf 7305604282303086018568) (lf 16175177901) (lf 16175177901))) (node (node (lf 139277) (lf 15033171979) (lf 139277) (lf 139277)) (node (lf 12953460909) (lf 8855473082258443518004) (lf 12953460909) (lf 12953460909)) (node (lf 7584096329) (lf 1103489669972656136) (lf 7584096329) (lf 7584096329)) (node (lf 8121147447) (lf 999876089398591500) (lf 8121147447) (lf 8121147447))) (node (node (lf 118759605084310) (lf 1035911484024733720) (lf 118759605084310) (lf 118759605084310)) (node (lf 12416639157) (lf 123157785346106) (lf 12416639157) (lf 12416639157)) (node (lf 136904298930389) (lf 138001058578458) (lf 136904298930389) (lf 136904298930389)) (node (lf 3326223) (lf 891795194289324054) (lf 3326223) (lf 3326223))) (node (node (lf 35736342700049) (lf 8634031075386093895708) (lf 35736342700049) (lf 35736342700049)) (node (lf 140750441873584) (lf 1080992560946430024) (lf 140750441873584) (lf 140750441873584)) (node (lf 15504007331) (lf 138002266783818) (lf 15504007331) (lf 15504007331)) (node (lf 3342681) (lf 828759099599880230) (lf 3342681) (lf 3342681)))) (node (node (node (lf 684626317392527492) (lf 112159246352456) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 15772115107) (lf 819754093060210740) (lf 15772115107) (lf 15772115107)) (node (lf 120410416439491) (lf 125358956118106) (lf 120410416439491) (lf 120410416439491)) (node (lf 132507192090831) (lf 6494001586253917896712) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 10403111059) (lf 8412417942723020161048) (lf 10403111059) (lf 10403111059)) (node (lf 3959873587) (lf 12214403126) (lf 3959873587) (lf 3959873587)) (node (lf 14698569875) (lf 1103472078054785036) (lf 14698569875) (lf 14698569875)) (node (lf 17249018073) (lf 891813890684928012) (lf 17249018073) (lf 17249018073))) (node (node (lf 102814874558611) (lf 126454038577176) (lf 102814874558611) (lf 102814874558611)) (node (lf 16711688377) (lf 8412670166292385923136) (lf 16711688377) (lf 16711688377)) (node (lf 50033282596890) (lf 138002265882656) (lf 50033282596890) (lf 50033282596890)) (node (lf 3178785) (lf 7305793441184017317910) (lf 3178785) (lf 3178785))) (node (node (lf 1368227) (lf 8855464061865049227292) (lf 1368227) (lf 1368227)) (node (lf 55530505150531) (lf 119860458373196) (lf 55530505150531) (lf 55530505150531)) (node (lf 1892455) (lf 1130534361507938372) (lf 1892455) (lf 1892455)) (node (lf 112159246352395) (lf 999900284157935664) (lf 112159246352395) (lf 112159246352395)))))) (node (node (node (node (node (lf 90117) (lf 702645113813434392) (lf 8191246178216592326704) (lf 90117)) (node (lf 1351717) (lf 9150638988642703196188) (lf 1351717) (lf 1351717)) (node (lf 55531042086981) (lf 8855464088253328293964) (lf 55531042086981) (lf 55531042086981)) (node (lf 531485236082262086) (lf 1130534361642156102) (lf 531485236082262086) (lf 531485236082262086))) (node (node (lf 42334217805837) (lf 119855827861576) (lf 42334217805837) (lf 42334217805837)) (node (lf 128655344124066) (lf 8264979113515059462196) (lf 128655344124066) (lf 128655344124066)) (node (lf 1053955576194228418) (lf 136354072559706) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 1080995317913796782) (lf 7453232278088559411208) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 29139004465171) (lf 6641602569237720039448) (lf 29139004465171) (lf 29139004465171)) (node (lf 12148170899) (lf 112162400469046) (lf 12148170899) (lf 12148170899)) (node (lf 48384216547396) (lf 134702523580428) (lf 48384216547396) (lf 48384216547396)) (node (lf 2056427) (lf 8191210129628363997196) (lf 2056427) (lf 2056427))) (node (node (lf 120409073868947) (lf 136349643374616) (lf 120409073868947) (lf 120409073868947)) (node (lf 4161232946) (lf 12885606464) (lf 4161232946) (lf 4161232946)) (node (lf 1126021967331868874) (lf 1103478676735262756) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3178789) (lf 7969903249436533407766) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1597573) (lf 85770967253020) (lf 1071965575314260038) (lf 1597573)) (node (lf 99517413499013) (lf 9150404810258172526636) (lf 99517413499013) (lf 99517413499013)) (node (lf 8412670172895966150788) (lf 1117009263874195540) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16175128805) (lf 8190984947447971807240) (lf 16175128805) (lf 16175128805))) (node (node (lf 918828892453732493) (lf 1026937269984591883) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 4228259887) (lf 8633995059783214399540) (lf 4228259887) (lf 4228259887)) (node (lf 129756131049612) (lf 128658162139236) (lf 129756131049612) (lf 129756131049612)) (node (lf 811091) (lf 1071957875511640072) (lf 811091) (lf 811091))) (node (node (lf 84023517546408279848181766) (lf 7822284261949826400280) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 1499191) (lf 8486529194683838267446) (lf 1499191) (lf 1499191)) (node (lf 4353854988144777773126) (lf 138000520839188) (lf 4353854988144777773126) (lf 4353854988144777773126)) (node (lf 3162371) (lf 108856349032468) (lf 3162371) (lf 3162371))) (node (node (lf 1286298) (lf 8043600157037493141532) (lf 1286298) (lf 1286298)) (node (lf 11732412989545260630046) (lf 13690830920) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 123160269373598) (lf 134702523793446) (lf 123160269373598) (lf 123160269373598)) (node (lf 3309887) (lf 891802890870751264) (lf 3309887) (lf 3309887)))) (node (node (node (lf 2483200005) (lf 1080958476085461003) (lf 8781650082664010203198) (lf 2483200005)) (node (lf 8486322024707295297670) (lf 8855392013067104190508) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1035941177349128326) (lf 8855473099850629562452) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 131407411962059) (lf 828744803935240200) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 1302663) (lf 14630469643) (lf 1302663) (lf 1302663)) (node (lf 62126769446957) (lf 12080300084) (lf 62126769446957) (lf 62126769446957)) (node (lf 16040714443) (lf 137997836353544) (lf 16040714443) (lf 16040714443)) (node (lf 1859795) (lf 693631310173995020) (lf 1859795) (lf 1859795))) (node (node (lf 18143619751945) (lf 8412634115505134338072) (lf 18143619751945) (lf 18143619751945)) (node (lf 105015642742935) (lf 8265096210403906191418) (lf 105015642742935) (lf 105015642742935)) (node (lf 53332287332377) (lf 134702523662358) (lf 53332287332377) (lf 53332287332377)) (node (lf 3178765) (lf 972881979022753812) (lf 3178765) (lf 3178765))) (node (node (lf 12819095707) (lf 954848888547246108) (lf 12819095707) (lf 12819095707)) (node (lf 4362584112) (lf 14630469704) (lf 4362584112) (lf 4362584112)) (node (lf 1859683) (lf 1130512369932877872) (lf 1859683) (lf 1859683)) (node (lf 3342667) (lf 999907975236206624) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1237127) (lf 12080021515) (lf 1237127) (lf 1237127)) (node (lf 1515697) (lf 123156845821996) (lf 1515697) (lf 1515697)) (node (lf 99739700883462732043010058) (lf 1117018059967332438) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1957999) (lf 101164196823048) (lf 1957999) (lf 1957999))) (node (node (lf 270353) (lf 15435874315) (lf 270353) (lf 270353)) (node (lf 132503030833297) (lf 131953475846196) (lf 132503030833297) (lf 132503030833297)) (node (lf 12396716473472877428752) (lf 1103500665089097736) (lf 12396716473472877428752) (lf 12396716473472877428752)) (node (lf 16712130743) (lf 7305604284502109274124) (lf 16712130743) (lf 16712130743))) (node (node (lf 50031738724379) (lf 9150566928849641881624) (lf 50031738724379) (lf 50031738724379)) (node (lf 136902151184567) (lf 128655343566906) (lf 136902151184567) (lf 136902151184567)) (node (lf 123159866671256) (lf 1130525562596212762) (lf 123159866671256) (lf 123159866671256)) (node (lf 3326229) (lf 7305703369191469744150) (lf 3326229) (lf 3326229))) (node (node (lf 87046201075363972919820304) (lf 1053928081825906716) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 13356277955) (lf 16643981384) (lf 13356277955) (lf 13356277955)) (node (lf 55531981545509) (lf 138004682702958) (lf 55531981545509) (lf 55531981545509)) (node (lf 3342687) (lf 909828290939273254) (lf 3342687) (lf 3342687))))) (node (node (node (node (lf 155655) (lf 918817895927611416) (lf 909831590682116158) (lf 155655)) (node (lf 10773348923200854310916) (lf 136349911810076) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 97926681115943860034904068) (lf 9150621000632472748108) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 16577847527) (lf 1130534362850115672) (lf 16577847527) (lf 16577847527))) (node (node (lf 81000834017453136398098442) (lf 128649974579211) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 3221594124) (lf 864790089333997620) (lf 3221594124) (lf 3221594124)) (node (lf 1679437) (lf 9150612004428334268512) (lf 1679437) (lf 1679437)) (node (lf 1076488969238724782) (lf 828759097586614280) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 29139004465157) (lf 9150359763266782461976) (lf 29139004465157) (lf 29139004465157)) (node (lf 12550824099) (lf 8634031089679745056822) (lf 12550824099) (lf 12550824099)) (node (lf 119311307530437) (lf 1130512367516958732) (lf 119311307530437) (lf 119311307530437)) (node (lf 2056429) (lf 82465519747092) (lf 2056429) (lf 2056429))) (node (node (lf 981886983818403986) (lf 8633850931400998748188) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 105015911276699) (lf 123158187999296) (lf 105015911276699) (lf 105015911276699)) (node (lf 9224371956382669815962) (lf 1130507971080994852) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3211559) (lf 972862187813208090) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1335443) (lf 1008892087498440732) (lf 999917876880851032) (lf 1335443)) (node (lf 8412526040113556504708) (lf 94563771940908) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 47834058006599) (lf 8634058127770183745620) (lf 47834058006599) (lf 47834058006599)) (node (lf 1974503) (lf 747672307484491784) (lf 1974503) (lf 1974503))) (node (node (lf 647185) (lf 1117009263874179083) (lf 647185) (lf 647185)) (node (lf 7449600047) (lf 954862082821095476) (lf 7449600047) (lf 7449600047)) (node (lf 647243) (lf 131956831289446) (lf 647243) (lf 647243)) (node (lf 2023669) (lf 7969849198544423469064) (lf 2023669) (lf 2023669))) (node (node (lf 6715326495144419672198) (lf 918817891968155672) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 34638307581975) (lf 125356540198966) (lf 34638307581975) (lf 34638307581975)) (node (lf 53332287348821) (lf 134703462531092) (lf 53332287348821) (lf 53332287348821)) (node (lf 3252619) (lf 101166210138132) (lf 3252619) (lf 3252619))) (node (node (lf 1302559) (lf 100066027552796) (lf 1302559) (lf 1302559)) (node (lf 106115691372719) (lf 1053958868151468104) (lf 106115691372719) (lf 106115691372719)) (node (lf 1843297) (lf 1130511269750145062) (lf 1843297) (lf 1843297)) (node (lf 3227973) (lf 891809487940616224) (lf 3227973) (lf 3227973)))) (node (node (node (lf 11074084997) (lf 98965106786356) (lf 7969903275824812474438) (lf 11074084997)) (node (lf 11879637129) (lf 1026915279752052780) (lf 11879637129) (lf 11879637129)) (node (lf 5973286983) (lf 9150639019429028773972) (lf 5973286983) (lf 5973286983)) (node (lf 9224444023324234498250) (lf 7969669054559328321544) (lf 9224444023324234498250) (lf 9224444023324234498250))) (node (node (lf 1695903) (lf 1053965467167572064) (lf 1695903) (lf 1695903)) (node (lf 91882494649641645491191824) (lf 119858847760436) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 1071978770998051014) (lf 1130494775062216712) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 2040053) (lf 792710503452540940) (lf 2040053) (lf 2040053))) (node (node (lf 396334361072549908) (lf 8265096191712208519192) (lf 396334361072549908) (lf 396334361072549908)) (node (lf 7010591510958326464662) (lf 116560715481146) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 66526963769417) (lf 1130514567211335702) (lf 66526963769417) (lf 66526963769417)) (node (lf 3293453) (lf 972886377069330452) (lf 3293453) (lf 3293453))) (node (node (lf 14966841503) (lf 10469572636) (lf 14966841503) (lf 14966841503)) (node (lf 141300197744825) (lf 1035953265466703944) (lf 141300197744825) (lf 141300197744825)) (node (lf 7181492323) (lf 1103512762401538096) (lf 7181492323) (lf 7181492323)) (node (lf 3260753) (lf 882806693040783396) (lf 3260753) (lf 3260753)))) (node (node (node (lf 9739988966106397196292) (lf 981886979388424203) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 12550791341) (lf 9150620983040286703660) (lf 12550791341) (lf 12550791341)) (node (lf 99740291233317385788735498) (lf 15704342614) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 62129856897103) (lf 972852292208558088) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 11879456905) (lf 16107044875) (lf 11879456905) (lf 11879456905)) (node (lf 132504104607889) (lf 864791188845625398) (lf 132504104607889) (lf 132504104607889)) (node (lf 6107603027) (lf 1103512759717183496) (lf 6107603027) (lf 6107603027)) (node (lf 8121139288) (lf 891789696731185164) (lf 8121139288) (lf 8121139288))) (node (node (lf 85231410240267290920763402) (lf 9150593950447406153752) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12953526453) (lf 105558888218688) (lf 12953526453) (lf 12953526453)) (node (lf 1117015867454554264) (lf 138000520839200) (lf 1117015867454554264) (lf 1117015867454554264)) (node (lf 3293463) (lf 909828289865531414) (lf 3293463) (lf 3293463))) (node (node (lf 2617548835) (lf 119857237147676) (lf 2617548835) (lf 2617548835)) (node (lf 13624729795) (lf 9150539935839179931724) (lf 13624729795) (lf 13624729795)) (node (lf 6778552356) (lf 1103492972131467326) (lf 6778552356) (lf 6778552356)) (node (lf 3342703) (lf 7305766428382346068006) (lf 3342703) (lf 3342703))))) (node (node (node (node (lf 548875) (lf 981868287690473483) (lf 891820490707484740) (lf 548875)) (node (lf 125905692565667) (lf 8855247897879028072492) (lf 125905692565667) (lf 125905692565667)) (node (lf 125908377247941) (lf 128656551526476) (lf 125908377247941) (lf 125908377247941)) (node (lf 15503777959) (lf 5682227753418909384712) (lf 15503777959) (lf 15503777959))) (node (node (lf 112711552868493) (lf 1008918475777507404) (lf 112711552868493) (lf 112711552868493)) (node (lf 11879686285) (lf 98961818452020) (lf 11879686285) (lf 11879686285)) (node (lf 5167947789) (lf 128657893703776) (lf 5167947789) (lf 5167947789)) (node (lf 16175194349) (lf 7969786148149640167432) (lf 16175194349) (lf 16175194349))) (node (node (lf 83418980732527781374738436) (lf 8412526029114077249560) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 3557179428) (lf 1008906378532274230) (lf 3557179428) (lf 3557179428)) (node (lf 134154915848388) (lf 137998775795732) (lf 134154915848388) (lf 134154915848388)) (node (lf 140754267570412) (lf 972859988789870612) (lf 140754267570412) (lf 140754267570412))) (node (node (lf 18143888236557) (lf 810733699665920028) (lf 18143888236557) (lf 18143888236557)) (node (lf 1564735) (lf 131954281152576) (lf 1564735) (lf 1564735)) (node (lf 52232909938719) (lf 1130514568150859812) (lf 52232909938719) (lf 52232909938719)) (node (lf 3326247) (lf 855785094605422618) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1089541) (lf 10469212171) (lf 7969876249829001691198) (lf 1089541)) (node (lf 10846928735012479320070) (lf 8265060173910305767468) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 98530627489893313900199942) (lf 8634085149367948017748) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 2040049) (lf 891787497707831304) (lf 2040049) (lf 2040049))) (node (node (lf 385055) (lf 123151745466379) (lf 385055) (lf 385055)) (node (lf 1433767) (lf 8634031088580233429044) (lf 1433767) (lf 1433767)) (node (lf 5302214727) (lf 136355548954736) (lf 5302214727) (lf 5302214727)) (node (lf 2007219) (lf 7969876220142187741192) (lf 2007219) (lf 2007219))) (node (node (lf 819742003734659206) (lf 1026904284635660312) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 531458844581576726) (lf 131953610063926) (lf 531458844581576726) (lf 531458844581576726)) (node (lf 53332287348809) (lf 138003608223764) (lf 53332287348809) (lf 53332287348809)) (node (lf 3326211) (lf 891809487940616212) (lf 3326211) (lf 3326211))) (node (node (lf 6375612447) (lf 8855274910680699322396) (lf 6375612447) (lf 6375612447)) (node (lf 7084410014100092207262) (lf 123151745466440) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 6510288929) (lf 1130525563401519142) (lf 6510288929) (lf 6510288929)) (node (lf 3211591) (lf 118759604551712) (lf 3211591) (lf 3211591)))) (node (node (node (lf 13221798021) (lf 954862082686615563) (lf 13221798021) (lf 13221798021)) (node (lf 1368201) (lf 8265123224305089069100) (lf 1368201) (lf 1368201)) (node (lf 4899512329) (lf 1117012562409111638) (lf 4899512329) (lf 4899512329)) (node (lf 15906726061) (lf 6125012661583527231496) (lf 15906726061) (lf 15906726061))) (node (node (lf 1140957193) (lf 1117015861950873696) (lf 1140957193) (lf 1140957193)) (node (lf 12953460911) (lf 8634103146174271488052) (lf 12953460911) (lf 12953460911)) (node (lf 6510190665) (lf 138001058430984) (lf 6510190665) (lf 6510190665)) (node (lf 2023543) (lf 891789696731086860) (lf 2023543) (lf 2023543))) (node (node (lf 119309428007049) (lf 116558433779736) (lf 119309428007049) (lf 119309428007049)) (node (lf 9076653869361651826838) (lf 8634058113476532584506) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 103971162662587912732344344) (lf 1130493676758532122) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3244303) (lf 7305604289999667413014) (lf 3244303) (lf 3244303))) (node (node (lf 35736342732825) (lf 112160655638556) (lf 35736342732825) (lf 35736342732825)) (node (lf 1153027620231119024) (lf 15301640264) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 15369789603) (lf 134703329247300) (lf 15369789603) (lf 15369789603)) (node (lf 3211609) (lf 1071957877390688292) (lf 3211609) (lf 3211609)))) (node (node (node (lf 9731907717) (lf 105562176667712) (lf 9731907717) (lf 9731907717)) (node (lf 15772115117) (lf 9150666019036560490540) (lf 15772115117) (lf 15772115117)) (node (lf 120410282221763) (lf 8486511200076538052698) (lf 120410282221763) (lf 120410282221763)) (node (lf 13503521126143398363182) (lf 7231862342004387381256) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 1812111379) (lf 6346382606463792283672) (lf 1812111379) (lf 1812111379)) (node (lf 3959857203) (lf 1008906378532159542) (lf 3959857203) (lf 3959857203)) (node (lf 14295916739) (lf 1130485979237498892) (lf 14295916739) (lf 14295916739)) (node (lf 17249018103) (lf 7969741114352389636108) (lf 17249018103) (lf 17249018103))) (node (node (lf 87421711769747) (lf 9150611964845915668504) (lf 87421711769747) (lf 87421711769747)) (node (lf 16711622837) (lf 9150503900445091135552) (lf 16711622837) (lf 16711622837)) (node (lf 50033349713947) (lf 134703462531104) (lf 50033349713947) (lf 50033349713947)) (node (lf 3244315) (lf 7305766419586253045782) (lf 3244315) (lf 3244315))) (node (node (lf 1351843) (lf 9150593952646429409308) (lf 1351843) (lf 1351843)) (node (lf 15235375299) (lf 13690912844) (lf 15235375299) (lf 15235375299)) (node (lf 15906676901) (lf 1103490773510832196) (lf 15906676901) (lf 15906676901)) (node (lf 83571943604235) (lf 8191246172719034187814) (lf 83571943604235) (lf 83571943604235))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1116976279532273688) (lf 1071964475802632260) (lf 77978150488493595035746308)) (node (lf 15369347237) (lf 8043600165833586163756) (lf 15369347237) (lf 15369347237)) (node (lf 1026937276964839618) (lf 1008922871206690900) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 135805726941383) (lf 828739306377019400) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 112711552966797) (lf 116554004594699) (lf 112711552966797) (lf 112711552966797)) (node (lf 130303739076749) (lf 12080185396) (lf 130303739076749) (lf 130303739076749)) (node (lf 130305886871693) (lf 8634112179761805312100) (lf 130305886871693) (lf 130305886871693)) (node (lf 1153054011731837104) (lf 891813890416492552) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 47830836387863) (lf 7084369463003828371480) (lf 47830836387863) (lf 47830836387863)) (node (lf 1098979476296319140) (lf 119858981978166) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 47834326425623) (lf 134701180551188) (lf 47834326425623) (lf 47834326425623)) (node (lf 17248952545) (lf 972862187813158932) (lf 17248952545) (lf 17248952545))) (node (node (lf 17594132414476) (lf 8633886960198017777692) (lf 17594132414476) (lf 17594132414476)) (node (lf 35738356211759) (lf 1035940071326974024) (lf 35738356211759) (lf 35738356211759)) (node (lf 123710025195727) (lf 1103512761596231716) (lf 123710025195727) (lf 123710025195727)) (node (lf 3260721) (lf 7305793443383040573466) (lf 3260721) (lf 3260721)))) (node (node (node (lf 4630585349) (lf 94567060389932) (lf 8191246185913173721150) (lf 4630585349)) (node (lf 88859811120685952352403462) (lf 112161729380396) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 113263053914246) (lf 8855464092651374805076) (lf 113263053914246) (lf 113263053914246)) (node (lf 60480320979018) (lf 675614713043927048) (lf 60480320979018) (lf 60480320979018))) (node (node (lf 1187975) (lf 1106006) (lf 1187975) (lf 1187975)) (node (lf 16040452263) (lf 1026919677798563892) (lf 16040452263) (lf 16040452263)) (node (lf 7449731143) (lf 1103464381204840456) (lf 7449731143) (lf 7449731143)) (node (lf 2023603) (lf 8191264170624869285896) (lf 2023603) (lf 2023603))) (node (node (lf 48929945346069) (lf 1116976278525247512) (lf 48929945346069) (lf 48929945346069)) (node (lf 135802102669463) (lf 105565599039546) (lf 135802102669463) (lf 135802102669463)) (node (lf 48934106505241) (lf 1103472078725873686) (lf 48934106505241) (lf 48934106505241)) (node (lf 3227913) (lf 108863999754260) (lf 3227913) (lf 3227913))) (node (node (lf 4228112407) (lf 8412580074508629049372) (lf 4228112407) (lf 4228112407)) (node (lf 864796144030826654) (lf 136347495612488) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 15101313240) (lf 138001058758704) (lf 15101313240) (lf 15101313240)) (node (lf 3342663) (lf 972881979022753824) (lf 3342663) (lf 3342663)))) (node (node (node (lf 188423) (lf 1053941275965161483) (lf 188423) (lf 188423)) (node (lf 12416491657) (lf 8486511174787770613804) (lf 12416491657) (lf 12416491657)) (node (lf 50032947060803) (lf 1117015860944044118) (lf 50032947060803) (lf 50032947060803)) (node (lf 15906676941) (lf 8191047997842755108872) (lf 15906676941) (lf 15906676941))) (node (node (lf 2214731785) (lf 1053967664244621323) (lf 2214731785) (lf 2214731785)) (node (lf 11879686289) (lf 9150620987438333214772) (lf 11879686289) (lf 11879686289)) (node (lf 6510157841) (lf 1103490769484300296) (lf 6510157841) (lf 6510157841)) (node (lf 7986798679) (lf 1071933684510261260) (lf 7986798679) (lf 7986798679))) (node (node (lf 972878684850667656) (lf 1116976278525362200) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 101717107974297) (lf 9150611983537613340730) (lf 101717107974297) (lf 101717107974297)) (node (lf 123709622493337) (lf 1130507970409906202) (lf 123709622493337) (lf 123709622493337)) (node (lf 3178773) (lf 972859988789952534) (lf 3178773) (lf 3178773))) (node (node (lf 53330676293657) (lf 8855392004271011168284) (lf 53330676293657) (lf 53330676293657)) (node (lf 1597507) (lf 1117021358502264904) (lf 1597507) (lf 1597507)) (node (lf 15772442819) (lf 134704671424600) (lf 15772442819) (lf 15772442819)) (node (lf 3162463) (lf 7305703377987562766374) (lf 3162463) (lf 3162463)))) (node (node (node (lf 106507) (lf 116557292929096) (lf 106507) (lf 106507)) (node (lf 102266259734690) (lf 7822239241346715402292) (lf 102266259734690) (lf 102266259734690)) (node (lf 129206509461699) (lf 126458467762266) (lf 129206509461699) (lf 129206509461699)) (node (lf 132507192090799) (lf 828753600028393480) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 12013723795) (lf 8486204919017992585240) (lf 12013723795) (lf 12013723795)) (node (lf 3691405331) (lf 7822338321638029361206) (lf 3691405331) (lf 3691405331)) (node (lf 981901281160872082) (lf 1130493675819008012) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 17249018041) (lf 909828289194442764) (lf 17249018041) (lf 17249018041))) (node (node (lf 120407060603027) (lf 9150638986443679940632) (lf 120407060603027) (lf 120407060603027)) (node (lf 136902151184537) (lf 9150539929242110165056) (lf 136902151184537) (lf 136902151184537)) (node (lf 122610245066955) (lf 138003608223776) (lf 122610245066955) (lf 122610245066955)) (node (lf 3211553) (lf 7969876227838769135638) (lf 3211553) (lf 3211553))) (node (node (lf 12013854883) (lf 9150611967044938924060) (lf 12013854883) (lf 12013854883)) (node (lf 55531042021443) (lf 8634085144969901506636) (lf 55531042021443) (lf 55531042021443)) (node (lf 61029808365607) (lf 1103492972668338246) (lf 61029808365607) (lf 61029808365607)) (node (lf 9060401163) (lf 1071957878195994672) (lf 9060401163) (lf 9060401163)))))) (node (node (node (node (node (lf 155653) (lf 774702707851493400) (lf 8191327243009885143088) (lf 155653)) (node (lf 55528894275619) (lf 128653330300956) (lf 55528894275619) (lf 55528894275619)) (node (lf 55531042021381) (lf 9150611993433217990732) (lf 55531042021381) (lf 55531042021381)) (node (lf 531485236082262054) (lf 1130525565817438282) (lf 531485236082262054) (lf 531485236082262054))) (node (node (lf 80999653353768227677749252) (lf 123154362794056) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1417261) (lf 8412553066105004310580) (lf 1417261) (lf 1417261)) (node (lf 1053962173398221003) (lf 8486529217773582450784) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 8855513644349823500462) (lf 7969741112153366380552) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 29139004497941) (lf 7822194189957278826520) (lf 29139004497941) (lf 29139004497941)) (node (lf 12550856883) (lf 8265096208204882935862) (lf 12550856883) (lf 12550856883)) (node (lf 48384216547348) (lf 138001058463756) (lf 48384216547348) (lf 48384216547348)) (node (lf 2056411) (lf 7969885229540465754124) (lf 2056411) (lf 2056411))) (node (node (lf 837756402579759250) (lf 6641602571436743295004) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 34088820293658) (lf 8265123235300205346880) (lf 34088820293658) (lf 34088820293658)) (node (lf 1126021967331868826) (lf 1130500274499485732) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3195173) (lf 101165404782618) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1204359) (lf 918820090991050763) (lf 972888582535184458) (lf 1204359)) (node (lf 125906229502117) (lf 100067101294636) (lf 125906229502117) (lf 125906229502117)) (node (lf 1026937276964839556) (lf 14227783764) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 16711999717) (lf 675614712372822024) (lf 16711999717) (lf 16711999717))) (node (node (lf 918828892453707908) (lf 1035944471588290644) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 7449485359) (lf 8855355988668131672116) (lf 7449485359) (lf 7449485359)) (node (lf 1062962225558880396) (lf 131956697071716) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 811059) (lf 7231979435594699227144) (lf 811059) (lf 811059))) (node (node (lf 84023517546408279781031942) (lf 8412580072309605793816) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 34638307680295) (lf 8634103147273783115830) (lf 34638307680295) (lf 34638307680295)) (node (lf 4353854988144777773078) (lf 16845832212) (lf 4353854988144777773078) (lf 4353854988144777773078)) (node (lf 3187075) (lf 118753161642004) (lf 3187075) (lf 3187075))) (node (node (lf 10537353356) (lf 8412535038512355262492) (lf 10537353356) (lf 10537353356)) (node (lf 106115691405495) (lf 116554004594760) (lf 106115691405495) (lf 106115691405495)) (node (lf 1008928926708908190) (lf 138001058676774) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3350935) (lf 101166210138144) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630683653) (lf 1116987274648551468) (lf 7969885260326791331908) (lf 4630683653)) (node (lf 11879637157) (lf 9150539918246993887276) (lf 11879637157) (lf 11879637157)) (node (lf 4899528773) (lf 9150621005030519259220) (lf 4899528773) (lf 4899528773)) (node (lf 16040943843) (lf 7231799291609604079624) (lf 16040943843) (lf 16040943843))) (node (node (lf 1433735) (lf 1026943869403299936) (lf 1433735) (lf 1433735)) (node (lf 62126769446929) (lf 8265123228703135580212) (lf 62126769446929) (lf 62126769446929)) (node (lf 14966972615) (lf 1103472077786349576) (lf 14966972615) (lf 14966972615)) (node (lf 1859763) (lf 76967961591820) (lf 1859763) (lf 1859763))) (node (node (lf 48930482233365) (lf 8855355973274968883224) (lf 48930482233365) (lf 48930482233365)) (node (lf 135802505322663) (lf 8412670162993851039802) (lf 135802505322663) (lf 135802505322663)) (node (lf 66526426865737) (lf 138001058545686) (lf 66526426865737) (lf 66526426865737)) (node (lf 3195149) (lf 999903577189629972) (lf 3195149) (lf 3195149))) (node (node (lf 14966579355) (lf 1026906483658915868) (lf 14966579355) (lf 14966579355)) (node (lf 4362584096) (lf 1026943867054456904) (lf 4362584096) (lf 4362584096)) (node (lf 6913040483) (lf 1103492971191943216) (lf 6913040483) (lf 6913040483)) (node (lf 3178833) (lf 999917870841004064) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1368199) (lf 864791188308672523) (lf 1368199) (lf 1368199)) (node (lf 1450121) (lf 8634103141776224976940) (lf 1450121) (lf 1450121)) (node (lf 99740291179273090748661770) (lf 15301640278) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 62129856929895) (lf 882780298318970888) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 401425) (lf 1080992560946429963) (lf 401425) (lf 401425)) (node (lf 12953460881) (lf 136351522422836) (lf 12953460881) (lf 12953460881)) (node (lf 12396716473472877395984) (lf 1130522262853320712) (lf 12396716473472877395984) (lf 12396716473472877395984)) (node (lf 16577781943) (lf 7969687071156861091852) (lf 16577781943) (lf 16577781943))) (node (node (lf 50029859659795) (lf 119856968712216) (lf 50029859659795) (lf 50029859659795)) (node (lf 12416639129) (lf 131953878499386) (lf 12416639129) (lf 12416639129)) (node (lf 1117015867454554264) (lf 1130534358689366042) (lf 1117015867454554264) (lf 1117015867454554264)) (node (lf 3162391) (lf 855785094336987158) (lf 3162391) (lf 3162391))) (node (node (lf 87046201075363972919787536) (lf 1116978477548617756) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 13624713411) (lf 8486457149184428113996) (lf 13624713411) (lf 13624713411)) (node (lf 6778798148) (lf 1130511271360757822) (lf 6778798148) (lf 6778798148)) (node (lf 3162479) (lf 972878685722574886) (lf 3162479) (lf 3162479))))) (node (node (node (node (lf 548871) (lf 954846692946640920) (lf 972881985465417790) (lf 548871)) (node (lf 11611185315) (lf 7822230229749414133804) (lf 11611185315) (lf 11611185315)) (node (lf 117111747289283) (lf 126457528238156) (lf 117111747289283) (lf 117111747289283)) (node (lf 16040911047) (lf 1130534363252768862) (lf 16040911047) (lf 16040911047))) (node (node (lf 112709673787525) (lf 136347495497739) (lf 112709673787525) (lf 112709673787525)) (node (lf 3020193804) (lf 8633941016587685855284) (lf 3020193804) (lf 3020193804)) (node (lf 5167996997) (lf 125359358771296) (lf 5167996997) (lf 5167996997)) (node (lf 1974385) (lf 7231916385199915925512) (lf 1974385) (lf 1974385))) (node (node (lf 46731190509573) (lf 94568200896536) (lf 46731190509573) (lf 46731190509573)) (node (lf 12550824083) (lf 8855392018564662329398) (lf 12550824083) (lf 12550824083)) (node (lf 1098997070630109380) (lf 1130514566540247052) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 2105589) (lf 101165136265236) (lf 2105589) (lf 2105589))) (node (node (lf 981886983952621714) (lf 8855211860285916020764) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 12819325083) (lf 125357211287616) (lf 12819325083) (lf 12819325083)) (node (lf 1826911) (lf 1103489671851704356) (lf 1826911) (lf 1826911)) (node (lf 3227943) (lf 828753601236353050) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1597587) (lf 1026906486007955484) (lf 1071975470918910040) (lf 1597587)) (node (lf 1368103) (lf 1053936877918814252) (lf 1368103) (lf 1368103)) (node (lf 56630151028807) (lf 8855419056655101018196) (lf 56630151028807) (lf 56630151028807)) (node (lf 2040039) (lf 792708304429285384) (lf 2040039) (lf 2040039))) (node (node (lf 253963) (lf 14228185172) (lf 253963) (lf 253963)) (node (lf 1450159) (lf 8265096207105371308084) (lf 1450159) (lf 1450159)) (node (lf 647239) (lf 136354877866086) (lf 647239) (lf 647239)) (node (lf 2056437) (lf 8191210127429340741640) (lf 2056437) (lf 2056437))) (node (node (lf 711652314142883974) (lf 954846689523990552) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 65425170161703) (lf 126456051843126) (lf 65425170161703) (lf 65425170161703)) (node (lf 48934106603593) (lf 138001997414420) (lf 48934106603593) (lf 48934106603593)) (node (lf 3285391) (lf 891803990382395412) (lf 3285391) (lf 3285391))) (node (node (lf 2214846491) (lf 8264979100320919928860) (lf 2214846491) (lf 2214846491)) (node (lf 106115691372703) (lf 1080980466318344264) (lf 106115691372703) (lf 106115691372703)) (node (lf 6510338137) (lf 1103490771497566246) (lf 6510338137) (lf 6510338137)) (node (lf 3260741) (lf 104465953177632) (lf 3260741) (lf 3260741)))) (node (node (node (lf 13221568645) (lf 98960878764043) (lf 8191264204709729747014) (lf 13221568645)) (node (lf 1450151) (lf 1053936877918928940) (lf 1450151) (lf 1450151)) (node (lf 4899528713) (lf 128657088397396) (lf 4899528713) (lf 4899528713)) (node (lf 16175177963) (lf 8191029983444245594120) (lf 16175177963) (lf 16175177963))) (node (node (lf 1695919) (lf 1053965465221333003) (lf 1695919) (lf 1695919)) (node (lf 11216124835161333678096) (lf 8412724202890844700724) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 6510207049) (lf 1103478674856214536) (lf 6510207049) (lf 6510207049)) (node (lf 2007269) (lf 101164465160204) (lf 2007269) (lf 2007269))) (node (node (lf 101715094462601) (lf 8412670144302153367576) (lf 101715094462601) (lf 101715094462601)) (node (lf 9076653869361651925158) (lf 1008908577555529786) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 53332287234073) (lf 1130525562327777302) (lf 53332287234073) (lf 53332287234073)) (node (lf 3326221) (lf 999907975236206612) (lf 3326221) (lf 3326221))) (node (node (lf 999903581552459926) (lf 7822338307344378200092) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 141300197744817) (lf 1053967664244621384) (lf 141300197744817) (lf 141300197744817)) (node (lf 15504023779) (lf 1130534360165761072) (lf 15504023779) (lf 15504023779)) (node (lf 3293521) (lf 891813892295540772) (lf 3293521) (lf 3293521)))) (node (node (node (lf 79791760533807327459983364) (lf 105562176553024) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 15772016813) (lf 126455380754476) (lf 15772016813) (lf 15772016813)) (node (lf 113813212455107) (lf 1117024657037197398) (lf 113813212455107) (lf 113813212455107)) (node (lf 62129856897071) (lf 999873890375434248) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 96766755176584) (lf 16643981319) (lf 96766755176584) (lf 96766755176584)) (node (lf 8855301943827497320592) (lf 105565330604086) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 6107619411) (lf 1130534357481406472) (lf 6107619411) (lf 6107619411)) (node (lf 991350) (lf 972854491231813644) (lf 991350) (lf 991350))) (node (node (lf 85232590831888008332066826) (lf 123155503644696) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 106115288703129) (lf 1008911876090298432) (lf 106115288703129) (lf 106115288703129)) (node (lf 1794139) (lf 16443179040) (lf 1794139) (lf 1794139)) (node (lf 3326231) (lf 972878684648833046) (lf 3326231) (lf 3326231))) (node (node (lf 3422871587) (lf 8412724189696705167388) (lf 3422871587) (lf 3422871587)) (node (lf 14161600707) (lf 116561923440716) (lf 14161600707) (lf 14161600707)) (node (lf 15369789637) (lf 1130514569895690302) (lf 15369789637) (lf 15369789637)) (node (lf 3252619) (lf 7305793449980110340134) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 286739) (lf 1008889888475185176) (lf 909834889216999492) (lf 286739)) (node (lf 125906229436579) (lf 9150395803058917769260) (lf 125906229436579) (lf 125906229436579)) (node (lf 117111747289221) (lf 9150666036628746534988) (lf 117111747289221) (lf 117111747289221)) (node (lf 131407143526599) (lf 630578716770140168) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 95118293049477) (lf 1053954470104891403) (lf 95118293049477) (lf 95118293049477)) (node (lf 11611185293) (lf 1053941275965325364) (lf 11611185293) (lf 11611185293)) (node (lf 42336164282380) (lf 9150666047623862812768) (lf 42336164282380) (lf 42336164282380)) (node (lf 17248952559) (lf 8191147077034557440008) (lf 17248952559) (lf 17248952559))) (node (node (lf 83418980840614172431630340) (lf 8486313005409049673752) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 3557179412) (lf 1026920777310191670) (lf 3557179412) (lf 3557179412)) (node (lf 52232775721031) (lf 137999044263956) (lf 52232775721031) (lf 52232775721031)) (node (lf 17249018097) (lf 101165404733460) (lf 17249018097) (lf 17249018097))) (node (node (lf 15944730714125) (lf 7527082315773431414812) (lf 15944730714125) (lf 15944730714125)) (node (lf 35738356244535) (lf 136352327729216) (lf 35738356244535) (lf 35738356244535)) (node (lf 105784551419033653416149022) (lf 1103500666968145956) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3178801) (lf 891813891624452122) (lf 3178801) (lf 3178801)))) (node (node (node (lf 872488965) (lf 918828891043889196) (lf 8781532989073698357310) (lf 872488965)) (node (lf 10847144907794593103878) (lf 8633995055385167888428) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 98531217785703672605851654) (lf 9150593983432754987092) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 136355549855972) (lf 909801896485748744) (lf 136355549855972) (lf 136355549855972))) (node (node (lf 647199) (lf 126450683002891) (lf 647199) (lf 647199)) (node (lf 1564847) (lf 8855392017465150701620) (lf 1564847) (lf 1564847)) (node (lf 6375989323) (lf 1103458883646619656) (lf 6375989323) (lf 6375989323)) (node (lf 2056439) (lf 8191237149027105013768) (lf 2056439) (lf 2056439))) (node (node (lf 1253401) (lf 1035911484024619032) (lf 1253401) (lf 1253401)) (node (lf 105015777091751) (lf 136351656640566) (lf 105015777091751) (lf 105015777091751)) (node (lf 66526963769431) (lf 138004682096660) (lf 66526963769431) (lf 66526963769431)) (node (lf 3350935) (lf 972874282441244692) (lf 3350935) (lf 3350935))) (node (node (lf 2080595991) (lf 9150422815860589019164) (lf 2080595991) (lf 2080595991)) (node (lf 864796144299327662) (lf 125351037157448) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 53332622901280) (lf 1103512761730449446) (lf 53332622901280) (lf 53332622901280)) (node (lf 3227975) (lf 122058139484192) (lf 3227975) (lf 3227975)))) (node (node (node (lf 882795696314450053) (lf 981883680853491723) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 12416589989) (lf 8634058105779951190060) (lf 12416589989) (lf 12416589989)) (node (lf 48933166948361) (lf 14630469718) (lf 48933166948361) (lf 48933166948361)) (node (lf 16175177957) (lf 828747002958528520) (lf 16175177957) (lf 16175177957))) (node (node (lf 2214731789) (lf 15033171975) (lf 2214731789) (lf 2214731789)) (node (lf 16174686383) (lf 9150611980239078457396) (lf 16174686383) (lf 16174686383)) (node (lf 7583932489) (lf 1103486371437723656) (lf 7583932489) (lf 7583932489)) (node (lf 8121147495) (lf 909804095509004300) (lf 8121147495) (lf 8121147495))) (node (node (lf 101165338640520) (lf 1008889885857857560) (lf 101165338640520) (lf 101165338640520)) (node (lf 9076653868811560468630) (lf 119859250413626) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 103972048137830297584074776) (lf 1130494776270176282) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 3260687) (lf 101165136347158) (lf 3260687) (lf 3260687))) (node (node (lf 53328528777241) (lf 8412670146501176623132) (lf 53328528777241) (lf 53328528777241)) (node (lf 140750441922744) (lf 1117019159478976584) (lf 140750441922744) (lf 140750441922744)) (node (lf 15772475619) (lf 134703463465030) (lf 15772475619) (lf 15772475619)) (node (lf 3227993) (lf 7969885242734605287460) (lf 3227993) (lf 3227993)))) (node (node (node (lf 10268778629) (lf 981890277923356679) (lf 10268778629) (lf 10268778629)) (node (lf 12550791331) (lf 131952938975276) (lf 12550791331) (lf 12550791331)) (node (lf 129206375243971) (lf 123159932829786) (lf 129206375243971) (lf 129206375243971)) (node (lf 13503516619794991923246) (lf 7453223270889304653832) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 3422724115) (lf 702645109585575960) (lf 3422724115) (lf 3422724115)) (node (lf 3557187619) (lf 1026920777310076982) (lf 3557187619) (lf 3557187619)) (node (lf 14295916691) (lf 1130488178260787212) (lf 14295916691) (lf 14295916691)) (node (lf 16712130777) (lf 7969786150348663422988) (lf 16712130777) (lf 16712130777))) (node (node (lf 102815008792731) (lf 125354526933016) (lf 102815008792731) (lf 102815008792731)) (node (lf 136901614280857) (lf 112163071557696) (lf 136901614280857) (lf 136901614280857)) (node (lf 51683154083914) (lf 138001997414432) (lf 51683154083914) (lf 51683154083914)) (node (lf 3277083) (lf 7969849206241004863510) (lf 3277083) (lf 3277083))) (node (node (lf 12013838499) (lf 123155772080156) (lf 12013838499) (lf 12013838499)) (node (lf 8338874188302428700867) (lf 8265123241897275113548) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15369543845) (lf 1103500669115629636) (lf 15369543845) (lf 15369543845)) (node (lf 105562176487435) (lf 891813893100847152) (lf 105562176487435) (lf 105562176487435))))) (node (node (node (node (lf 1106053) (lf 10201653272) (lf 909835988728627270) (lf 1106053)) (node (lf 12148056197) (lf 8264961094718503436332) (lf 12148056197) (lf 12148056197)) (node (lf 954875284410613892) (lf 1026937269984608340) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 135805726941351) (lf 7305541231908302716936) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 774704907479523460) (lf 981901273039798283) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 1062946280693858444) (lf 7822338320538517733428) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 130305886822541) (lf 8855473108646722584676) (lf 130305886822541) (lf 130305886822541)) (node (lf 974947) (lf 909828288926007304) (lf 974947) (lf 974947))) (node (node (lf 47832447000599) (lf 100065759117336) (lf 47832447000599) (lf 47832447000599)) (node (lf 134152768102578) (lf 8634085132875273601078) (lf 134152768102578) (lf 134152768102578)) (node (lf 52232641372183) (lf 137999715434516) (lf 52232641372183) (lf 52232641372183)) (node (lf 17248952513) (lf 12348293140) (lf 17248952513) (lf 17248952513))) (node (node (lf 15944663597068) (lf 8855247889082935050268) (lf 15944663597068) (lf 15944663597068)) (node (lf 34638576148527) (lf 1053954470104891464) (lf 34638576148527) (lf 34638576148527)) (node (lf 123710025195679) (lf 1130534359360454692) (lf 123710025195679) (lf 123710025195679)) (node (lf 3309873) (lf 7453376403172240179226) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1409392645) (lf 1008900883591462956) (lf 8781541996272953114686) (lf 1409392645)) (node (lf 12282290339) (lf 954857684774584364) (lf 12282290339) (lf 12282290339)) (node (lf 1035941177349128326) (lf 9150611997831264501844) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7382851682) (lf 6051207670890045292552) (lf 7382851682) (lf 7382851682))) (node (node (lf 1302673) (lf 704523) (lf 1302673) (lf 1302673)) (node (lf 16040583343) (lf 1053941275965440052) (lf 16040583343) (lf 16040583343)) (node (lf 7449862223) (lf 1130485978969063432) (lf 7449862223) (lf 7449862223)) (node (lf 2056419) (lf 8191327221019652587528) (lf 2056419) (lf 2056419))) (node (node (lf 18143619768329) (lf 10201137176) (lf 18143619768329) (lf 18143619768329)) (node (lf 105015642841255) (lf 12482838586) (lf 105015642841255) (lf 105015642841255)) (node (lf 66526426882073) (lf 1130493676490096662) (lf 66526426882073) (lf 66526426882073)) (node (lf 3260681) (lf 118759604551700) (lf 3260681) (lf 3260681))) (node (node (lf 6375596055) (lf 8486367050803601473564) (lf 6375596055) (lf 6375596055)) (node (lf 860289795624386718) (lf 704584) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 140752589668568) (lf 1130507971886301232) (lf 140752589668568) (lf 140752589668568)) (node (lf 3162443) (lf 999903577189629984) (lf 3162443) (lf 3162443)))) (node (node (node (lf 319495) (lf 1080962874132037643) (lf 319495) (lf 319495)) (node (lf 1515685) (lf 8634085127377715462188) (lf 1515685) (lf 1515685)) (node (lf 58829979623499) (lf 15033172054) (lf 58829979623499) (lf 58829979623499)) (node (lf 15906676909) (lf 738665108095631368) (lf 15906676909) (lf 15906676909))) (node (node (lf 3288473609) (lf 1080989262411497483) (lf 3288473609) (lf 3288473609)) (node (lf 16174686381) (lf 126455917625396) (lf 16174686381) (lf 16174686381)) (node (lf 7583899665) (lf 1130512367248523272) (lf 7583899665) (lf 7583899665)) (node (lf 7986798647) (lf 7305586270103599759372) (lf 7986798647) (lf 7986798647))) (node (node (lf 118759605084296) (lf 10201251864) (lf 118759605084296) (lf 118759605084296)) (node (lf 136901614297269) (lf 125356808634426) (lf 136901614297269) (lf 136901614297269)) (node (lf 136903762026649) (lf 1130511268944838682) (lf 136903762026649) (lf 136903762026649)) (node (lf 3195157) (lf 7305649325995941199894) (lf 3195157) (lf 3195157))) (node (node (lf 87045020344130017658339344) (lf 9150539909450900865052) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 4765294659) (lf 15704342600) (lf 4765294659) (lf 4765294659)) (node (lf 15772442787) (lf 134705074077790) (lf 15772442787) (lf 15772442787)) (node (lf 3244383) (lf 855785095410728998) (lf 3244383) (lf 3244383)))) (node (node (node (lf 221195) (lf 116553870278667) (lf 221195) (lf 221195)) (node (lf 128654538801314) (lf 8264961099116549947444) (lf 128654538801314) (lf 128654538801314)) (node (lf 129207314800843) (lf 9150639022727563657306) (lf 129207314800843) (lf 129207314800843)) (node (lf 131407411994831) (lf 7010510420318724866056) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 14161207443) (lf 8855139800492854706200) (lf 14161207443) (lf 14161207443)) (node (lf 12282405043) (lf 918834385313693750) (lf 12282405043) (lf 12282405043)) (node (lf 1744981) (lf 1103473177566429196) (lf 1744981) (lf 1744981)) (node (lf 141303956054201) (lf 972878683977744396) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 120409073885339) (lf 128653061865496) (lf 120409073885339) (lf 120409073885339)) (node (lf 16711622809) (lf 116561118134336) (lf 16711622809) (lf 16711622809)) (node (lf 122610245066907) (lf 138004682096672) (lf 122610245066907) (lf 122610245066907)) (node (lf 3244321) (lf 7453376400973216923670) (lf 3244321) (lf 3244321))) (node (node (lf 15235080355) (lf 125354795368476) (lf 15235080355) (lf 15235080355)) (node (lf 46734412161093) (lf 9150593979034708475980) (lf 46734412161093) (lf 46734412161093)) (node (lf 65428391780423) (lf 1130514570432561222) (lf 65428391780423) (lf 65428391780423)) (node (lf 123154362793995) (lf 7305766433879904206896) (lf 123154362793995) (lf 123154362793995)))))) (node (node (node (node (node (lf 286725) (lf 810731504870522904) (lf 882809992917844030) (lf 286725)) (node (lf 55528894341157) (lf 9150666010240467468316) (lf 55528894341157) (lf 55528894341157)) (node (lf 97926090784102505085681668) (lf 125358016593996) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16040911075) (lf 1130534361910591562) (lf 16040911075) (lf 16040911075))) (node (node (lf 81000833945388945089052676) (lf 125351037042699) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 26941055082509) (lf 8633913994989921583156) (lf 26941055082509) (lf 26941055082509)) (node (lf 1053962173263995074) (lf 8634103170363527299168) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 1080995317913600174) (lf 8191102041038283653128) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 46731190542357) (lf 8264916047727113371672) (lf 46731190542357) (lf 46731190542357)) (node (lf 12282388643) (lf 8412670160794827784246) (lf 12282388643) (lf 12282388643)) (node (lf 46734747664404) (lf 1130507969470382092) (lf 46734747664404) (lf 46734747664404)) (node (lf 2056379) (lf 8191246158425383026700) (lf 2056379) (lf 2056379))) (node (node (lf 981871590655615122) (lf 7822194192156302082076) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 3959832602) (lf 119859653066816) (lf 3959832602) (lf 3959832602)) (node (lf 1126021967331803290) (lf 134702523777060) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3309861) (lf 855768595756744730) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1335431) (lf 954848891969896476) (lf 999910180299456586) (lf 1335431)) (node (lf 125905692565637) (lf 9150422824656682041388) (lf 125905692565637) (lf 125905692565637)) (node (lf 1630279) (lf 8412697198885266473044) (lf 1630279) (lf 1630279)) (node (lf 1892581) (lf 693629111150739464) (lf 1892581) (lf 1892581))) (node (node (lf 253969) (lf 1053958870097805396) (lf 253969) (lf 253969)) (node (lf 4228243495) (lf 9150503893848021368884) (lf 4228243495) (lf 4228243495)) (node (lf 129756131000460) (lf 136354743648356) (lf 129756131000460) (lf 129756131000460)) (node (lf 679987) (lf 7305766411889671651336) (lf 679987) (lf 679987))) (node (node (lf 100615582834835) (lf 8855301930079440338968) (lf 100615582834835) (lf 100615582834835)) (node (lf 34638307680279) (lf 8855464076158700388406) (lf 34638307680279) (lf 34638307680279)) (node (lf 4353827965996922093590) (lf 134702925594644) (lf 4353827965996922093590) (lf 4353827965996922093590)) (node (lf 3195139) (lf 101166075904020) (lf 3195139) (lf 3195139))) (node (node (lf 10537353356) (lf 8633895967397272535068) (lf 10537353356) (lf 10537353356)) (node (lf 106115691405487) (lf 1008922871206674504) (lf 106115691405487) (lf 106115691405487)) (node (lf 123160269275294) (lf 1130507971215212582) (lf 123160269275294) (lf 123160269275294)) (node (lf 3178821) (lf 891803990382395424) (lf 3178821) (lf 3178821)))) (node (node (node (lf 4630814725) (lf 11543085067) (lf 8191246189211708604484) (lf 4630814725)) (node (lf 1368229) (lf 116559775957036) (lf 1368229) (lf 1368229)) (node (lf 48933166964805) (lf 126458065109076) (lf 48933166964805) (lf 48933166964805)) (node (lf 16040943819) (lf 7305586267904576503816) (lf 16040943819) (lf 16040943819))) (node (node (lf 1695879) (lf 1026943867054456843) (lf 1695879) (lf 1695879)) (node (lf 11215908654132681342992) (lf 8412697181293080428596) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 16040714439) (lf 1130493675550572552) (lf 16040714439) (lf 16040714439)) (node (lf 1728691) (lf 738667307118788620) (lf 1728691) (lf 1728691))) (node (node (lf 48929945329673) (lf 112160387203096) (lf 48929945329673) (lf 48929945329673)) (node (lf 135802505322647) (lf 8634031091878768312378) (lf 135802505322647) (lf 135802505322647)) (node (lf 48933972287513) (lf 1130507970141470742) (lf 48933972287513) (lf 48933972287513)) (node (lf 3244301) (lf 891820483057057812) (lf 3244301) (lf 3244301))) (node (node (lf 12819095703) (lf 1080949679992668188) (lf 12819095703) (lf 12819095703)) (node (lf 4362469408) (lf 1117015860944044104) (lf 4362469408) (lf 4362469408)) (node (lf 7181475939) (lf 1130514568956166192) (lf 7181475939) (lf 7181475939)) (node (lf 3211601) (lf 828753601907441700) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1630343) (lf 100064618414134) (lf 1630343) (lf 1630343)) (node (lf 1515657) (lf 125355869110316) (lf 1515657) (lf 1515657)) (node (lf 99740291233317385855918090) (lf 15435874390) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 62129856929871) (lf 891787497707929608) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 9731940489) (lf 15704580202) (lf 9731940489) (lf 9731940489)) (node (lf 16174817457) (lf 9150422830154240180278) (lf 16174817457) (lf 16174817457)) (node (lf 1728595) (lf 1103503963624030216) (lf 1728595) (lf 1728595)) (node (lf 136356019617974) (lf 101164465258508) (lf 136356019617974) (lf 136356019617974))) (node (node (lf 50031738740763) (lf 8412724187497681911832) (lf 50031738740763) (lf 50031738740763)) (node (lf 16711622839) (lf 136351925076026) (lf 16711622839) (lf 16711622839)) (node (lf 136354006204568) (lf 137999715434528) (lf 136354006204568) (lf 136354006204568)) (node (lf 3227927) (lf 882806692101259286) (lf 3227927) (lf 3227927))) (node (node (lf 87046201075363972785569808) (lf 8412697168098940895260) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 14161584323) (lf 8634031101774372962380) (lf 14161584323) (lf 14161584323)) (node (lf 6778798116) (lf 1103490773108179006) (lf 6778798116) (lf 6778798116)) (node (lf 3285391) (lf 999900283486847014) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 155659) (lf 954846689523597323) (lf 999903583229689918) (lf 155659)) (node (lf 12148056227) (lf 8412526040109193527340) (lf 12148056227) (lf 12148056227)) (node (lf 125907840311491) (lf 8855491109851092566092) (lf 125907840311491) (lf 125907840311491)) (node (lf 16040911015) (lf 630578715964833800) (lf 16040911015) (lf 16040911015))) (node (node (lf 95118293082253) (lf 1105992) (lf 95118293082253) (lf 95118293082253)) (node (lf 26391299260428) (lf 105565196386356) (lf 26391299260428) (lf 26391299260428)) (node (lf 5167996941) (lf 8634112177562782056544) (lf 5167996941) (lf 5167996941)) (node (lf 7584210993) (lf 7305703361494888349704) (lf 7584210993) (lf 7584210993))) (node (node (lf 46732801187861) (lf 7822230218754297856024) (lf 46732801187861) (lf 46732801187861)) (node (lf 6863008549520194945170) (lf 9150539923744552026166) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 134154915848402) (lf 1130525561656688652) (lf 134154915848402) (lf 134154915848402)) (node (lf 2105581) (lf 891795194289242132) (lf 2105581) (lf 2105581))) (node (node (lf 1286173) (lf 9150359765465805717532) (lf 1286173) (lf 1286173)) (node (lf 12550824091) (lf 126456722931776) (lf 12550824091) (lf 12550824091)) (node (lf 53332690034775) (lf 1103490771363348516) (lf 53332690034775) (lf 53332690034775)) (node (lf 3260711) (lf 7305658335394219212826) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1597603) (lf 1053928083772227612) (lf 1071978769453793374) (lf 1597603)) (node (lf 30239724199971) (lf 1116987273641525292) (lf 30239724199971) (lf 30239724199971)) (node (lf 56630687899719) (lf 119860995244116) (lf 56630687899719) (lf 56630687899719)) (node (lf 1974501) (lf 101164196724744) (lf 1974501) (lf 1974501))) (node (node (lf 385035) (lf 119852807929867) (lf 385035) (lf 385035)) (node (lf 12819243183) (lf 8412670159695316156468) (lf 12819243183) (lf 12819243183)) (node (lf 778319) (lf 131957099724906) (lf 778319) (lf 778319)) (node (lf 2007267) (lf 8781505937789120135176) (lf 2007267) (lf 2007267))) (node (node (lf 819738705199775878) (lf 83568655663128) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 65425170161687) (lf 9150639002936354357302) (lf 65425170161687) (lf 65425170161687)) (node (lf 66526426882133) (lf 134703730999316) (lf 66526426882133) (lf 66526426882133)) (node (lf 3293443) (lf 972868784883023892) (lf 3293443) (lf 3293443))) (node (node (lf 2214846487) (lf 8412553052910864777244) (lf 2214846487) (lf 2214846487)) (node (lf 105015911309487) (lf 1117009263874179144) (lf 105015911309487) (lf 105015911309487)) (node (lf 53332690018337) (lf 1130512369261789222) (lf 53332690018337) (lf 53332690018337)) (node (lf 3342661) (lf 107764488110112) (lf 3342661) (lf 3342661)))) (node (node (node (lf 11074117765) (lf 918833285130780683) (lf 8781560015069509140550) (lf 11074117765)) (node (lf 12416508041) (lf 1080958476085805100) (lf 12416508041) (lf 12416508041)) (node (lf 48933166964745) (lf 131955623329876) (lf 48933166964745) (lf 48933166964745)) (node (lf 15906726117) (lf 8781325793804024987656) (lf 15906726117) (lf 15906726117))) (node (node (lf 927837191354318982) (lf 1080987063388209159) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 11879702701) (lf 8634085131775761973300) (lf 11879702701) (lf 11879702701)) (node (lf 7583948873) (lf 1130500272620437512) (lf 7583948873) (lf 7583948873)) (node (lf 2007253) (lf 855760899175251980) (lf 2007253) (lf 2007253))) (node (node (lf 119307280507017) (lf 8486457120597125791768) (lf 119307280507017) (lf 119307280507017)) (node (lf 9076653869361651925142) (lf 12482953274) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 66526963769369) (lf 1130534358420930582) (lf 66526963769369) (lf 66526963769369)) (node (lf 3162383) (lf 972888576092618772) (lf 3162383) (lf 3162383))) (node (node (lf 35736342749213) (lf 8633995046589074866204) (lf 35736342749213) (lf 35736342749213)) (node (lf 141300197695665) (lf 1080989262411497544) (lf 141300197695665) (lf 141300197695665)) (node (lf 15772459235) (lf 134702926594110) (lf 15772459235) (lf 15772459235)) (node (lf 3342673) (lf 972878685588357156) (lf 3342673) (lf 3342673)))) (node (node (node (lf 9740205138888510980100) (lf 105557948629003) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 12550774947) (lf 9150638997438796218412) (lf 12550774947) (lf 12550774947)) (node (lf 120410416455883) (lf 16107044950) (lf 120410416455883) (lf 120410416455883)) (node (lf 61030076833871) (lf 1071931485487104008) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 1204243) (lf 16644104312) (lf 1204243) (lf 1204243)) (node (lf 1466419) (lf 100061330079798) (lf 1466419) (lf 1466419)) (node (lf 5839151123) (lf 134699569807372) (lf 5839151123) (lf 5839151123)) (node (lf 8121139288) (lf 828753600296828940) (lf 8121139288) (lf 8121139288))) (node (node (lf 85232590957989897477251082) (lf 8486529178191163850776) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 136902151184565) (lf 12885491776) (lf 136902151184565) (lf 136902151184565)) (node (lf 52232909905947) (lf 16845832224) (lf 52232909905947) (lf 52232909905947)) (node (lf 3162395) (lf 999900282413105174) (lf 3162395) (lf 3162395))) (node (node (lf 6644097059) (lf 8486511165991677591580) (lf 6644097059) (lf 6644097059)) (node (lf 15235342531) (lf 981896874993303628) (lf 15235342531) (lf 15235342531)) (node (lf 125909316706469) (lf 1130525565012131902) (lf 125909316706469) (lf 125909316706469)) (node (lf 3187075) (lf 7453376409769309945894) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 548883) (lf 1035911486239457304) (lf 972885284000301124) (lf 548883)) (node (lf 12148121765) (lf 98967589650476) (lf 12148121765) (lf 12148121765)) (node (lf 125907840311429) (lf 131955086458956) (lf 125907840311429) (lf 125907840311429)) (node (lf 131407143526567) (lf 6124949611188743929864) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 112710479093893) (lf 13690830859) (lf 112710479093893) (lf 112710479093893)) (node (lf 97318390243469) (lf 1080962874132201524) (lf 97318390243469) (lf 97318390243469)) (node (lf 130305886871749) (lf 131956428636256) (lf 130305886871749) (lf 130305886871749)) (node (lf 16175194289) (lf 855785093397463048) (lf 16175194289) (lf 16175194289))) (node (node (lf 1237015) (lf 9150395792063801491480) (lf 1237015) (lf 1237015)) (node (lf 29140413874196) (lf 12214517814) (lf 29140413874196) (lf 29140413874196)) (node (lf 52232775720983) (lf 16441933844) (lf 52232775720983) (lf 52232775720983)) (node (lf 17249018081) (lf 855768595756695572) (lf 17249018081) (lf 17249018081))) (node (node (lf 18143888187405) (lf 8412526031313100505116) (lf 18143888187405) (lf 18143888187405)) (node (lf 35738356244527) (lf 112155958018120) (lf 35738356244527) (lf 35738356244527)) (node (lf 12913153249393756454942) (lf 1103503965503078436) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3211569) (lf 999900282681540634) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1409359877) (lf 918828887084204043) (lf 7453376422963449479230) (lf 1409359877)) (node (lf 10847144912192639614982) (lf 8855355984270085161004) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 98531217821735768226848774) (lf 123159530176596) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1925227) (lf 972852292208459784) (lf 1925227) (lf 1925227))) (node (node (lf 647215) (lf 131950455947350) (lf 647215) (lf 647215)) (node (lf 1958063) (lf 9150539922645040398388) (lf 1958063) (lf 1958063)) (node (lf 7449731147) (lf 1130480481410842632) (lf 7449731147) (lf 7449731147)) (node (lf 2023651) (lf 7969885227341442498568) (lf 2023651) (lf 2023651))) (node (node (lf 18143619768341) (lf 1053925882802536472) (lf 18143619768341) (lf 18143619768341)) (node (lf 105015777091735) (lf 864793387868880954) (lf 105015777091735) (lf 105015777091735)) (node (lf 53332287348761) (lf 1130488178931875862) (lf 53332287348761) (lf 53332287348761)) (node (lf 3178761) (lf 104465953177620) (lf 3178761) (lf 3178761))) (node (node (lf 4228112411) (lf 102265050841116) (lf 4228112411) (lf 4228112411)) (node (lf 864796144299327646) (lf 128649974693960) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 141302345490649) (lf 1130534359494672422) (lf 141302345490649) (lf 141302345490649)) (node (lf 3260743) (lf 130854232637472) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1105927) (lf 1008905281637974068) (lf 1105927) (lf 1105927)) (node (lf 11879620745) (lf 119858310889516) (lf 11879620745) (lf 11879620745)) (node (lf 5973286921) (lf 1026943867054456918) (lf 5973286921) (lf 5973286921)) (node (lf 16175177933) (lf 7231817306008113594376) (lf 16175177933) (lf 16175177933))) (node (node (lf 3288473613) (lf 15033491552) (lf 3288473613) (lf 3288473613)) (node (lf 132504104607919) (lf 125356405981236) (lf 132504104607919) (lf 132504104607919)) (node (lf 7584096333) (lf 1130507969201946632) (lf 7584096333) (lf 7584096333)) (node (lf 8121147479) (lf 972854491231715340) (lf 8121147479) (lf 8121147479))) (node (node (lf 118757524684936) (lf 1026904284635775000) (lf 118757524684936) (lf 118757524684936)) (node (lf 106115288719541) (lf 8634085135074296856634) (lf 106115288719541) (lf 106115288719541)) (node (lf 103972048137830297449857048) (lf 1130500273828397082) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 3293455) (lf 882787994900365334) (lf 3293455) (lf 3293455))) (node (node (lf 53330676293661) (lf 8486457122796149047324) (lf 53330676293661) (lf 53330676293661)) (node (lf 140750441922736) (lf 15435874376) (lf 140750441922736) (lf 140750441922736)) (node (lf 15504007363) (lf 138001998348358) (lf 15504007363) (lf 15504007363)) (node (lf 3277145) (lf 8191246171619522560036) (lf 3277145) (lf 3277145)))) (node (node (node (lf 10268844169) (lf 12885426187) (lf 10268844169) (lf 10268844169)) (node (lf 15772115119) (lf 136350985551916) (lf 15772115119) (lf 15772115119)) (node (lf 129207314784459) (lf 8634103167064992415834) (lf 129207314784459) (lf 129207314784459)) (node (lf 132507192090855) (lf 7969732104954111623176) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 1812127763) (lf 7822122132363240767512) (lf 1812127763) (lf 1812127763)) (node (lf 3557187603) (lf 1053942375476953142) (lf 3557187603) (lf 3557187603)) (node (lf 14698569923) (lf 137998104789004) (lf 14698569923) (lf 14698569923)) (node (lf 16712130745) (lf 882806691430170636) (lf 16712130745) (lf 16712130745))) (node (node (lf 120407194837147) (lf 9150620972045170425880) (lf 120407194837147) (lf 120407194837147)) (node (lf 12953526425) (lf 954868679890862144) (lf 12953526425) (lf 12953526425)) (node (lf 51683154083866) (lf 134703730999328) (lf 51683154083866) (lf 51683154083866)) (node (lf 3326235) (lf 8191210135125922136086) (lf 3326235) (lf 3326235))) (node (node (lf 15235063971) (lf 8634103132980131954716) (lf 15235063971) (lf 15235063971)) (node (lf 1613893) (lf 9150566957436944203852) (lf 1613893) (lf 1613893)) (node (lf 9003074083391570215076) (lf 1130525565414785092) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 9060286475) (lf 972878686393663536) (lf 9060286475) (lf 9060286475))))) (node (node (node (node (lf 1204357) (lf 774704900767711243) (lf 972886383511928902) (lf 1204357)) (node (lf 15369412773) (lf 8412535047308448284716) (lf 15369412773) (lf 15369412773)) (node (lf 1026932878448541828) (lf 1035944469373567060) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 135805189808295) (lf 7453115184498247565320) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 918820095555379332) (lf 1008922873824018516) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 1433647) (lf 918833285802065972) (lf 1433647) (lf 1433647)) (node (lf 129756131049668) (lf 126459138850916) (lf 129756131049668) (lf 129756131049668)) (node (lf 974931) (lf 972878683709308936) (lf 974931) (lf 974931))) (node (node (lf 84022336846697872777953286) (lf 9150422813661565763608) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 134152566751396) (lf 8855446061760190873654) (lf 134152566751396) (lf 134152566751396)) (node (lf 65427317907479) (lf 137999849668628) (lf 65427317907479) (lf 65427317907479)) (node (lf 17248821441) (lf 104457765650452) (lf 17248821441) (lf 17248821441))) (node (node (lf 17594132365324) (lf 9150395794262824747036) (lf 17594132365324) (lf 17594132365324)) (node (lf 96111964126363120197550110) (lf 1080976068271767624) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 123160269373646) (lf 1103478676869480486) (lf 123160269373646) (lf 123160269373646)) (node (lf 3244351) (lf 8191246166121964421146) (lf 3244351) (lf 3244351)))) (node (node (node (lf 2483134469) (lf 1008900880973791243) (lf 8191327250706466537534) (lf 2483134469)) (node (lf 12282355879) (lf 8265096202707324796972) (lf 12282355879) (lf 12282355879)) (node (lf 126457193447558) (lf 125358553464916) (lf 126457193447558) (lf 126457193447558)) (node (lf 7382851658) (lf 6124994647185017716744) (lf 7382851658) (lf 7382851658))) (node (node (lf 1433745) (lf 1008926169741606923) (lf 1433745) (lf 1433745)) (node (lf 1450033) (lf 1080962874132316212) (lf 1450033) (lf 1450033)) (node (lf 13893198023) (lf 1130488177992351752) (lf 13893198023) (lf 13893198023)) (node (lf 2056403) (lf 8781650052977196253192) (lf 2056403) (lf 2056403))) (node (node (lf 48930482233367) (lf 7822338305145354944536) (lf 48930482233367) (lf 48930482233367)) (node (lf 105015642841239) (lf 7822338323837052616762) (lf 105015642841239) (lf 105015642841239)) (node (lf 53332287332425) (lf 1130494776001740822) (lf 53332287332425) (lf 53332287332425)) (node (lf 3293449) (lf 122058139484180) (lf 3293449) (lf 3293449))) (node (node (lf 6375858207) (lf 105563585773596) (lf 6375858207) (lf 6375858207)) (node (lf 1581121) (lf 1080983764853276744) (lf 1581121) (lf 1581121)) (node (lf 17181712606) (lf 1103489672657010736) (lf 17181712606) (lf 17181712606)) (node (lf 3195211) (lf 891820483057057824) (lf 3195211) (lf 3195211)))) (node (node (node (lf 581639) (lf 12080021511) (lf 581639) (lf 581639)) (node (lf 1351817) (lf 8855446056262632734764) (lf 1351817) (lf 1351817)) (node (lf 58829979639883) (lf 1053967664244621398) (lf 58829979639883) (lf 58829979639883)) (node (lf 15906480301) (lf 747672307484590088) (lf 15906480301) (lf 15906480301))) (node (node (lf 139273) (lf 15301640203) (lf 139273) (lf 139273)) (node (lf 106114751766673) (lf 9150639001836842729524) (lf 106114751766673) (lf 106114751766673)) (node (lf 12396644405983100600336) (lf 1103492968507588616) (lf 12396644405983100600336) (lf 12396644405983100600336)) (node (lf 7986667575) (lf 828747003226963980) (lf 7986667575) (lf 7986667575))) (node (node (lf 1269787) (lf 8412697165899917639704) (lf 1269787) (lf 1269787)) (node (lf 12953526455) (lf 126456320278586) (lf 12953526455) (lf 12953526455)) (node (lf 136904298930329) (lf 1130512368456482842) (lf 136904298930329) (lf 136904298930329)) (node (lf 3227925) (lf 828753600967917590) (lf 3227925) (lf 3227925))) (node (node (lf 87046200935750735069642768) (lf 116558702215196) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 5033730115) (lf 1117024657037197384) (lf 5033730115) (lf 5033730115)) (node (lf 8634112179769926238370) (lf 138003608961118) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3277151) (lf 882806693175001126) (lf 3277151) (lf 3277151)))) (node (node (node (lf 614411) (lf 9060401224) (lf 614411) (lf 614411)) (node (lf 128655344124076) (lf 9150404814656219037748) (lf 128655344124076) (lf 128655344124076)) (node (lf 129207314768067) (lf 128657491050586) (lf 129207314768067) (lf 129207314768067)) (node (lf 131407411994799) (lf 7231871349203642138632) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 12013756563) (lf 9150287705672744402968) (lf 12013756563) (lf 12013756563)) (node (lf 12550840499) (lf 8855355989767643299894) (lf 12550840499) (lf 12550840499)) (node (lf 46734814781461) (lf 1130494775330652172) (lf 46734814781461) (lf 46734814781461)) (node (lf 16711884985) (lf 999900281742016524) (lf 16711884985) (lf 16711884985))) (node (node (lf 120407194820755) (lf 9150666008041444212760) (lf 120407194820755) (lf 120407194820755)) (node (lf 1531963) (lf 1008911876090413120) (lf 1531963) (lf 1531963)) (node (lf 122610245001371) (lf 1103473179177041956) (lf 122610245001371) (lf 122610245001371)) (node (lf 3277089) (lf 7969885235038023893014) (lf 3277089) (lf 3277089))) (node (node (lf 1466531) (lf 8634112140179386712092) (lf 1466531) (lf 1466531)) (node (lf 55530505183301) (lf 123158993305676) (lf 55530505183301) (lf 55530505183301)) (node (lf 65428391780391) (lf 1103500669249847366) (lf 65428391780391) (lf 65428391780391)) (node (lf 126452897726475) (lf 7305793455477668479024) (lf 126452897726475) (lf 126452897726475)))))))
set_option maxRecDepth 524288 in
private def p36700 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4404142918d2316461c86d84b700fe440c3838703056a0a0c01581e92226463c89a80e101ba099c661518f835e06d46a8518da30e436c25b807f2252440c3838703056a09fc1418285005607a469c911301c234dc0d69134a31744dc894915ea31300dc0355187a1b644dc88191291a7e12dc03f82a50e0e1c0c15a827f050600ac10691131b0235540da915f1ad244cc1338ccaa25344dc89451859b6218046fe51838fe21d12874d0e90591460638287031aaa358430090991abd45fe3328c7ea2fb013c04e5129a252071c384870704ce0ad486b513fa27e1e328bdc4c522a545e61ff85eaa2ef06b40c980b9010e45ae3a787ef0e8544a63838703056a09fc8b59128a2eb035c14382c8a2e7012404e51718e0e2d7a3d8c049034d1c9601a873100de08d439b80190e4a1ec421a516f896e12ec6fe513b8f761cd605c87350eb11cc63c487910e4a1cc439b87b9227545b63a980b8a2d7071c3838703056a09fc1de8295066e09a2395c0b90e9e1d4c392872b0e6e1ed489dd13b00dd45a63f687b4a2cf0a5413f516580ba017c6d75163846a45860f482829b7736ec66780db1ad536ee1338dbaa2bf1c2438386c10d6a0d448a8c3d90769440e86d9157226e368415491030356071c0e18d5700fa4542881c7090e0e0ad4881515d856a456e0158282a2a336ec12e826722a1456615a8282a2af1c1438184b7097645566e390991b85454e38285a8a2a335ac6c28ccf226635028a7d0991c0145366af90991ac1452e07b913ca29301ac002811ea28f021416391458e8a1fc43cb513da27a02e28a1c7ed0ecd45063b3913f8fda1d4a89ec755211a047a3cec7310f3944ee0048434a2731fbc3b25137857243c2899c05b0072036c09e912f80d6439605c90e50e6d1dd63f38774a1e31c1c38190f0a1b71c1c38190db057243c60fc8282a1b743c486d50ef86460efc89750dba1de440486d82931b99436e8998d9d1b6e07ac88082850e0e1c0c15a82830056444c6b2807d21b644d40708d7ca1b71c1c15a87030506009c86d84a921be033c0e58e0ca26b0a8402e8707017243ac3a983bf0e560ed43c68323046544ce8778295220144268848788a26306d408f512f858e424c119512d8fde1e22895c7090e0e440e1de9103077144163f88770a1df344488091291afa035487782af00f60a1438387050e060a441418d9d005600bc01f91131aca064c04287430e4a1dbc88283b90196072c0e384891c1a353c70380f70ae205b2882d101220a44a638587070e060a7415a9124a1b7440438587070e0602f405f83b905be436c893c29d224b07cc14150dba2021c1c05e80bf07720b7c6e683bf21b6030414287090e0a1c0c04980e7090a35f41ec8ced1c0e43bc19a805900fe36dc15090e2a247122c3828703213212647018df907ba111488e8e0d224313042d4511f8fde1ec288ec4ad00be06e405c874f0ea61c9439587c50f6a137c2c78432a2371fc43a851198ef2077a86cc7090e0e436288bd0e50ef1445638387050311444e0e190d28e5b0384877805d03ba1de43be877f0e4a1cac396874f0e761e6c05c8071099e0b32888c233221f1da43f3878ea21b047c035910b8eca44263f78736a20f1dec3aec7f10eb944161e48de2a2070d7c1ec51018e0e1c0c87950ff819a16a287ec7310f2143ee2e3863aa1f3038c0ee50f78f2202e43988756a1eb1c1c38290eca1e70ad413f50f19afa43be0d587070e0a06b40d78d651a9e43b607c818ca1d70b1c874c0b921cf1e54872c7ef0e9d438e382870301ca0b1c3ca87250e9e02e425584ad21b9438612c83d8a1bf1c1438184b9096a437670190991c0d436e38380bd017e0ef286cc0bf01d6435e1ec83b8a1ab14a43755097843e425a869c7070e0a0632868c4c50b51433e36a86ec876f14e452843b5876e03241da50cd8e0e1c0c15e868b03fb032c1dc41fb83f607f436450cb85ca0f62864c6d50dd5431636890c48ddf14d437750c789d21412862c2fd063942f629b90bca187072c1dc90c1819a169a85fc6e30d961c641b18700a17b076c2da50bb83ea00c285cc6cb05fe0dd418e50b783ae0f1285ac3710d9e0bfc18e50b38e0e0e44185827c85d742c436442d785d60b5c06746938d261c4a858c02b005a177a857c091034942b636f8537023a1492855c6bd0d5e1c4a854c2b504f5429e159827ca14b196c209849ea147194423b849ea14314b484fc4e90a0542761c881f321370ad413e507587d641d284cc4bf07d6122284bc6d106d60c6a84ac2c921271e243f78794a12302f406085a0a11f019c21d508d8fce1da2845c6090c221b22844c2ff063507de063803083eb07d40fb86c8a10f019c25f843aa10b130424450838992033a840c4ab09c51f6e3f787daa0ff1c0c3838b62a0fb137c83dc7b120f31fbc3e2507785621a2283ac4bf090141ce670857119d1168e38f87128b3f168c065859ea0e31b642a786eea0df1ac4389457588ba15d2836c2b704fd41ae0fc827aa0d3197c389506788ba15e2832c1010345418e0808186a0c31b64377505f89e613d4018505d8dde1a84189505b8cce19a405c505985f20e541c1505783f20acc12150558b1e2dfe276857496db2dfc29a853916d92dfe5b5854b16fd2bce5798aef0a962c4a579c5350a722bca144c2c30511414e26a84d917f9) (ReplayFast.packedGroup 6 0x219687a81c310d2351c1538d3901b6344c36086b5045a0d5402c870907ae35041e08865243921a643491b923c7036c0728d6aa373344c87a81ab244e0a9c88691e3027a34628afc0c92371443602c91490fc21e441198015000e4432434cd13038a06ac06480590e061c1c91382a7245621a46bd813d22921f843c8915ea293016439f876b229148ae06480db01a6481c67b4869a44e0a9c68981ab0196032402c870310d21f9c3aa878f046608e400885f901721a2c914c4bd21bd21a691382a71a2643d40e186c10d6a08b41aa815f0d5a06ac06580c900b21c0c914921f10d2470416e8687166635f4332905b227f44fc11c52299a2643d40e186c10d6a08b41aa9222a44f344c87a81c30d821ad41168355038a016438291bf1ae237bc06d813d00d61cf43f3921f1635489634b8d7ca4471c1458d52219af242646ba521f8efe1da40d580590e0a1c1c09e811f024603bc2c7818b031e077a908d1f91acd344e9088d12a22f02e488b81e49a27070c87a80590e1234e46a380db054e344c1eb920f078221dc90ed0f51a72070c6a383c1038a353490981ab243743ac90cc2852381344e87a81c51a9a484c0e18d47054e34e406d81ab00b2032490b80b90e9e1fbc39b8d13006e050c035521780f648569038cf2a4271c1438184b50972352c84c8d48a423070c06480590e0a1c0c383832b237e35c406d813d00d61cdc39c87ef0fe21d3c3b28745242202bc1508dbd2382481c14182851a0e00ac042818f031548460e18d71027a036c0e28def0356016438287031a5203c4090851d1bd242646f6807f096a02e2907cdbd06563502906c707055e472a88dc01b0172446c39351258e061c1c8928d84a4170cdc8eb51f983e647e2904c063039204b23d5c7ed0f551eee3d287baa40f1c0c383829304fd481615892038d2e1a1a900d16b017147fe3a880b8a0f302e427290790e9d47f606d8d68a3f703cc0788d5521ea34fa8fcc7030e0e0a4414051e38272478a8fbd1a303b947d602c80d323e9347601a80371a3a33c414b8d22a3eb021403691f3a3421d1a8f8c0f7023d47be276858f0aed47b638381c323d70abc1dc51e98e061c1c8ef51e780b2036c0d781dd023e47968a1877ca3c7050c69c51e18a5216f28bec7cf0f4a1d3214bc0e9052e45f239ac7350f9d477e0fc82b3050547763f0872ea3b31f9c3aa51d78e0e0f241da51d38eae02e2878cd5b21ea351a86bd0f51ab1433617983148d5b1c1438187070d5a433486b90f523a636f46a38d71035e476406480cb038a37bc14190f1005e07cc6d384891b160a846f6807f096a475a8ecd1d31ae21c14383818d031200ac8ec81a8a3b718ac34551d9a1ea351c0d787050e061c1c8e08283052a026c066829f056e362c2428df11bda01fc25b91d7a26647566e8826719ad474e87a870923aa474c1eb8b38a3a71b0435a91d2a3ab1b0435a91d123a70d5411f90f0a3a30efc8e8907e96731c0c3838b38a39f0bcc1c350d7a19a1ab438483d721ad2ce68e88b38a1af435c6a851c980ba46e6381870722bf458411950d78d5a355c8668d5b0e060f045c850cd8d5a433486b8d56a19b46e436086b521ea47340e1915f219a0d42356c6ad239246e436086b50e061c1c53882d9076a0ee40e38263049a0d428e4d07f0d821ad48e78d5b23a60b648e882632391474e3818a70a3a31c0c8e88395172147463818b30a39f098c87a8703239e0b6453851cf8e062e4436086b5069e41fc3818dd1072a2cc2356c6ad20fd0916122834ca3831c0c38391c0a39b1c1c8dc91cb83860ef28e0c28104fe00ac06490d28d5b1ab41c9838705f2472c87a91c0a3970a14384870b0e061c1c13f82ad056e355c6b2869b0d1e32ba8e4c24d0699471e12e8d58a38b098c6ac51c384c60f5a8e0c6c10d6a1c0c598834f04a20d52356c6ad0d821c0c1c282f905e62cc45708359063943d60e090f4a37f00dc69451b9857a0abc88151b185e60e128a8c4eb0d51436605e90d8a0e741cc65f50d7a3620afc384870722a246c48dc82bf22060af436086b50e121c1c1a881c721ad46f6306868aa35b1c0c8d651bb899216928dcc2bf219b440c38483d9219946de1f0801aa19b1c1c1da82412199466625c84b5233146d638381c7066e0ef28b9c0e722e546ce38391b2a36346c48d551b3877a0d841dc51b1857a1c0c8af91af819646b6345862b0d0d457e383915ea3570afc88151a985e60c4a8c7d18f1a6e06b469c5135856a1c1c381827f05060a140f49134a34f1fb43c651a58272047a8d1c77d23431fb439d519f8e0a1c0c670909919b9462602e9188a33b04f40ee519b8e0a1c0c25b84bb233336c484c8daea323016c05c91410249461e382851d0b5236ca8afc3b906be0ef289bc3e5094d44a611a844d0e61440e89b9103230e44a486d87070e06457c6d882b504fe0a0c1dc828503d235e40d581cb038603847028d61097a01f489a515f856a1c0c382870705060ee401780cb091144a68c39129226e1c1c38287032322457c6a55191a30e44a4881913721b61c1c38287032322457e15a8283005e457c244835f232f032c1de51958196464e244802f0505464638387031b620ad413f8283050a00ac0f4915f1af2444c1af80e1035e35841de807d039644d425e8e04a31b1c0c5c8518b8e0e0ddc1b283b4a30f)) (q (ReplayFast.packedGroup 6 0x1e348b1473b8cc6440a08bc07110ca1cec3c781171aa11e3e0e58d70822f032408b80710e7635ec1df866b01961b0435a87030e0e1cb41aa8d331aea0a84154878f241d35d691c80f700fa06ac06580c901860164382870301be12bc05c87510ea61fc43f687270ee21efc3c682350bf21a2c6f886011bd242646f6857102da063c6ba83db087935d605e80590036118c01980350916027c6834d33a47203dc0d580590e0a1c0c69982330f221f843b581250a3a37a484c8ded0ae22c6a699c0cb01921c0c38382a1055236f43c7cdf10f1e09fa396c66b00e2032c06487030e0e0ed4191872d05420aa46b58d7d22021e3e16e86868e5b01643b48d79096a01f40d5872c8ed3032c06487050e061c1c8c9473b8cd601c408b88650d821ad41c9832b06aa488c8e8873b1aa11d961318dde8e770cac153807d0e7635d40d5805901be12b48dc473b80fa06ac02c87050e0642646bc845f0e5b037c8dc466b80e235a211bc7050e0e488c1ca8b54839b1c145c3407180e2073411b866b0e5a0c8c8eb8da48e5b01c40e68237039636cc4328d55027a036c0d5805923e21d943f787791b5519ae0e681cb00e208dc06580c90e06440c3458db30e1218342df8daf0b6214742268bb2846f04f406d80591b12485c11b877d0efe1fb43f3873b0f1a1d543cd806b027a03248928035000e000c01980db0356032c06480590e060a8469982cd017208d40c7868d0cd61a1c39642379b12072c09e80db035601640f281dd031e08dc3b287690fde1f9c39b87950eaa1e3c03580330006001c01a8d330b623722699c1ab019602f4064870305420b1c16680b9046a0a14346866b013a1a1c68842378356036c09e81dd03ca1c24383823706460ed46c483d90396219402c8d331ac6462c09080f11a29485e3848707046e0c8c1da8d8907b204f406d88650356032402c870308761cdc39d87ef0fda1d943be879903ca07746998d5705420b1c8fdc28504fd34ce0e581ab01ee06440908d3323171c142c7918b12c9362611b8323039604f406d81ab23ae377c8fc8d8908761cec3f6877d1b5716c40f24d8b895e02e221dc059242d0736038813d01b621940d58059039a10ec9158dab1ab636f407b91f123ce1d940c781930fde48f4683873700da0a5c01c8d8a9b5706ac0e6843b027a036c153910c887707344328071027a355407b91fb23cd073608b8865039a01c421d8d551b4e47ec90f8cff10ca3554038813d01b606ac06487030e0e07746d5877f073a1f9c3cd827f240e0a141638da0a43f21946aa807d00e204f406d81ab01921c0c383819303ba1dfc3f3874904fe0a1401a80849b5703dc03e923102d510ee43280c90e1210ec0d29237240e0f5a21dc8650656356c03e923901b6045c0d580bd00b248f421d8033006a00e401d8d071b16379404e809f052e0a1424c920f1bda0a8425590ea80e304f406d811710ca06ac05e80590e0e0efc6d58323076a487c1958d5b00fa48dc91e9239087600cc01a80390076341c6c58de5013e0a5c24c920f1bda0a8425590e500e110ee4328d5b01ee01f409e80db0196030c02c87050e0601b439b87ef0e46006c1ed84891bda0f8421d8de8a4730324381870722c148de3838323076a0cac09e80db0356063c91c81df0efa1fb439d9237247b032c061844d08a637a46f2923b87c610ea91cc8650e0e0c8c1da8117039a1c149175237827a48d606d923380b201c2918c7050ee21fc43bd81df245f16ac2cf521f877e1c1c6d58323076a21946d38395034621946aa8707136e47ee0c88d1e9b5704f406d8865035601646d582371aaa47c43b287ef0e6e47ec6c09217807201aa8fdc0db017a01640358033006a33fc8a4c2950139340601a9216846f21940d5922b1a02355c11b91f91aa508de09e80db10ca06ac06580c900b21c0c0f5910d22920aa43f08d650f2208da680c1ab245647ec09e80db00b247c43b287ef0e6e487c680803500d548ae09e80db0542443290fc059027a06ac8f887690fce1e3c3b287ef0e6e036c06580c90e06443403582a9000e00e48fe8237846e17e43455217832602128fed1f91b3936ae6d58865034a47ee02c813d035647ec8f887650fde1cdc09e80db0356032402c910d00d60a8401c9207224947ee09e80db10ca06ac064910d0542481c6ab4dab90ca06940c7813d01b6045c0d580cb00b21c143818d5500fa03dc8f887650ed21d9c3f787e70fda1cdc3aa877302d605b48fd8db12132121424c8daf1b56113401d806ca3f701f40d586c10d6a15c46d981cb06aa369c8e8839708be02e2432c0cb01921c1436086b50e061c1c87a81c3038a219490b922b23d20d548fe8da71b6635a491391c105060a14015802f031612240c78db100fe47ec1e092231b42487c90387e719fe1d2404251fb827a479c8fd8d1ea45b0164897522b90ca071491591e91b6548ae90b8865038606ac06580c900b21c14381870723d247f46d38d69027a466491391c105060a14015802f031612240c78db100fe48ac3f88745010a33fc9038da107820a8c875522b8ea21dec05c839b03b9489e01b8d1ea3331c143819198a43b0f04166521790ca43d48f48d3e9a2716c427248698c1e1a2a432c1c5038643d40d580c900b2344c4348d391a8e353406d82a72426219490b91b981721d4c3f6878d22bd) (q (ReplayFast.packedGroup 6 0x46d46ef51f1895601f4381870704fe44d416c8dc8a36f01f4381870723d20adc8e482831b6638140f481f3054e366401c80590e06037c255866f017217e43a8868b0fe2131c39391b71c01479e2b8919323cd475e6f682bd23ad479e8e48ded056a475e8da8dd8a32715c40b3807d0e061c1c8c991e9056e0a0c0f491b923931c1c38182b7050600bc38284c3091146e602c87031bfa36c426380df095e0a9c34591998bf219ba8c9c167097215c403e87050e06463426184850912122c01783db232601f488ec0df089a44728c9c7030e0e0a7c141518d80b21c0c3838d7901b647a415b8283089a36c40f982a71b2643de05c803921ed462e706851d1a9d1d663ac80b8a2df35342b88d4aa29f1fb439450dd8e0a1c0c86e514d8e0a1c0c6f48def213215c46f65125817243de3a787ef0e6e01ba873c1390241437e02c813d024141e6382870716aa2d3c2b8851d1a95382e1ca81dc9b131c142b889ea90cb00ec224806e8f1f16c483c472ba3421f22197c0590e550c9e19783270d511da609e91e680e347a4038466ba2de380c2598e06822f1d3c05c407190ca06ac06580c900b21c0c08b866b038e1da4343868d1b1201c46aa8d691b4e36cc8cc807d01b602e43a787ef0f2a1e3c90e8da08f1f35d43b4407181921c0c3b4811700b21c1c0388e0b1af6036c6ba878f1b91382e6c480cb01921c0c3b4868b0bf221940d580590e0a1c1c7058d5101b6437c141802f03d21224337807f1ac1437e3828703096a12e48a64e0b9b12032c06487030ed21a2c2fc81ab00b21c1403e8e0b2472037c33784b509724882705c0db00fa01c46c480cb0e0603243b486870d1a06ac02c8d7521be382c05c83c121ce0b3286fc0cb01921c0c34587070972416c3c7c3c122c21e3a82dc60d1b85382e432876921be01f433180cb0e060324343905b1b1206ac02c87351c15437e6ba8d56a0b748946b54e0b81961c0c06487690d0e1a343458d750c1a370c2d8844d09c901c66c480cb01921c0c3b4868b0bf219ac0e3811700e206ac02c90f11ae248e46f7807d01b612bc3374d8981961c0c06487690d0e19ac0e387071b120a9c1508d451b793626065870301921da4343866b038e1c1c6d382a31b42351616e827e8ed319ac0e387691a03340415482ab1b4d34066db82a71be11da606f866b038e045c43281ab0196032402c87050e121c0c38387691b6e35946be8df11c1a437c03e80b90e9e1d4c3f787ed0e6e1e0c3c6828304fe00bc0f481f3050a12246ce8e07007210ec2b8866f0466082c0a485f9064617846f18e0b046e1bfc0e6863505ce0f5a3b4c0df022e1da46808db29a67453c7024d0190ca358c03e81ab0196032406180590e0a1c0c3838283005e07a42448e05096e19bc2fc8601087a38023b4c0df0cd6071c38287091a020f5c6a287691a6635a46d38db11b1236826d5c3c1170d34ce91c8d329b130f042b88b869a6712f40d5805900fa02e43a987ed0f1a1c240e383d70cde08cc30083231b5636246998d790ae208da6d5c5f90196032406187030e0e37a4141802f0885362669983c11b1208da699c07d097a1c145c38d331b1315c46e34d458e1219ac0e383d7097a21940d580c90e061c1c6aa8d5b1aa2355c1e0828310ee07a46994d01897a037c4328d011aaa21940d580cb0192030c02c87030e0e0a0c903802f03d233d403d866f0bf2180421e8d5e9a0312f406f866b0356032406180590e061c1c03e80b90e9e1d4c3f787ed0e6e1e346808d6924220a0c21d802b22be04d4191812e9a0312f406f81ab00b201f405c87690eaa1f9c3ef874f0fde1d0c06487030e0e35142b8827f240e0a146808d0c9a8b06ac2d885968e5b0c94354466b822e01c443281ab0192016438187071a6e34fc6a6807d2472484c141802f0cd6353c154872d0cde037406992151a811cb606580c30bf218042218d488cd701c44328d37022e353406587030e0e032469f827f242648e403e81ab00b21a2c34385f90cd619bc15082dd1a8119be87b82348cd7036c69c411780e207240e58d471a72045c6a283c104c6350208bc071039234fc91c88651a6e01f40e58d47054e34e406d86c10d6a0d540d580cb019201643828703022e08d42fc866f0d1635046a786011a9242646a584b701721d3c3f787430cd519be91c88651a6e01f469c80db1a8e06ac02c8709057e0f5c59c878f1a9e19bc699411780b201c40e481cb1a8e219469b8d3f1a72036c08b807d054e1b0435a83550356032c06487090e061e443c487e10fde1d5c3ca872d241e0f5c1668b390d1a416c3438d4e8e5b01c43c887e10e9619ae43281c91a6e01f469c80db01921c0c383827f240e0a146808cf2822f01f415381ab0196032438287030e0e457c3c887e10eae02e4141802f091212ac6a540718cd6045c39680708f3f1c1438184b709764882396c32b0e591cee39d82388e5b0a9c0d580c923921e343f6879f074101c639680711ae135d606587030192480a699c2a900b2037405c874f0ea61fbc3f687950f1a0b3411a866523191e3e15080cb01921c0c34586870bf21a3411a873ba1260b32396c0c900e21e3c6bd81170cd6219406587031aa21cb439d82a1055235ac6be910105c21a1a39dc0cb0192016438187071ade0f246b580dd0e7635f434586870bf21a3416687990fda) (ReplayFast.packedGroup 6 0x123c04387450fe21f1c67d416981be05a26cec45309bd3646381920485771c0c15d432f836e01f41974d8180b221a6004806e85770aec4344cfb8e0a113491784de82d3059467d816893730f044dc4cfb8e0a01c4890416982ca01c4396916323d205a23c1c07122a505a66ce816500e21c140b4878321a237f23c1c165036e01f467d85730f0533ee038870521a236ba3c1c2ab00b202e4038870521fe01c438287030e0e09fc141828503d207cc86887530fda1e343a787ef0f060aac02c8d910072082411a823305e246da0b4c2ab00fa06dc02c80b90ea61fb43c6874f0fde1cdc03887030e0e109c22d8db1230a08d411c81e9000e0c8c195828300d6352c062816888b701f402c80b900e21c141f0845b21fe1d443f8872700fa01643818707050607a40f98d810072006c0798d1e88b7016403887050e061c1c30085a9019a0a0c0f4866e82c301f402c80b902ca01c43818707055a47e41d1827f05060a140f4816122f637f43a887f10e4e1d3c3f7874300fa01646c88d0b0072116a0b0c07d00b202e43a887f10e4e1d3c3f7874319f600e48b38db119fe0f840b0516780b20cb267dc7510fe21c9c3a787ef0e8601f402c8d9319f60f8401a816182c202126cec1650e5a01c46ce9163a2f619aa6ced1e9072634040db807d00e2016438280b90e9e1fbc39b8d9d21a2380a6cec44d00e2016438287030e0e01bc01a80390b5234446ce80cd22cd45363a987ed0f1a1d3c3f7873723d236dc1c98d0100e20164381870723fa0ab40f5843b050608cc09a802700560c8c195812b1a9d448e195910ca0ff12b42558dfc9bbf0a8c1538da08f431c0c15b91bc8ecb016438187071b5e0adc8b1472d8e0a01c42b7c4c90b510cbe07b832b23210cb6300866e864b1c2438587070d1e1a6c5b24169826a04c20b2c16502d238343818705064a426470084bb00fa47a46d982a90c02037c1968def036e15bc381870521320cbc700456f8e061c1484c844d1c010c960b4832501ba1d946e443a3855a481a192c1691c0a0c946f7816502d2440c1c0c0710e0e0abc6ef83b8865b01f403880590e061c1c8f482b51b660a0c1de82a903d20c8c11987910fc21d5c05c81ad1af50c968f481691b66059470684b700fa06dc02c82ab01721d543f387a10ae60e041d1907f065a0c9431c86a8870301f40db82ab070246dc2b745ff8dbe1aa22fdc2ab01721d4c3f6878d0e061c1c8748285050207a433782330bfe17ec396445ba422021422d816182c2006a83ccde907720f246eb486584c6378a0b4d1e902ca21946f88169245206e403e87050e06448c066829f056a0ab4244914d1b4e36f41f2860101ba41e46f2512382ca21946f8816900e21c1c06f91231a020a9415483b91b420f246d251238e0a1c0c3838283005e121c245827f050a1ad484c86bd0c4248a40dc807d00b202e43a787ef0e8648448eb8499240e47c26f8d0db1be121968f481690e0a1c0c89180cd091200bc14f8707055a0a048f181650d6a1c0c382816921321af4310848907ca121491481b900fa016405c874f0fde1cdc43291f18e121c2c3818707094e1a6c04d91f102c62d8c5af866516c947c638191f090cb016470188651bf1448e06f91e902ca0e4c68086b50e061c140b490990d7a188491481b900fa0164384870b0e0e02e43a787ef0e86448c13f8283050a00bc243848b2406058c5b18b5f0cca2d9434d920723ae484601a8088a407122c142805901721d3c3f787430d6a1af431087090e161c0c04591d7240e026c34d91f1941228143328a00a3af33fc685844d23731804197512380fa01c438287030e0e09fc1418285005e07cc2438d9d0916448c01c80891a2115be05c87530fda1e34337823903de0cb4354416982ca15c42b78169245201f40dc80df00b20a7c05c87570fc21fa470387090e161c1c15a91e9055a37b46d8869b1b8e1a3c5b28673070246de2ff85fb0d5105a62b880df02ca381c91481b900fa05a46fbc0590e061c1c8f482831b62009c01781e9055219bc2fc843d230905a606f80c702ca15c47039229037201f403880590e061c1c8f482831b6200ac0f481f30552364c05c80390e9e1d4c3f787ed0e6e1e340358233026a0c8c09583bd22de0cac6f641658e0a1c0c0b481652132130c24284891c02122c1ed83e51bee00ec224807d00b2037c25691b7053e0af46f781b7224946de25680df0e061a1c345868d0bf2138483d91b482cb0adc0b291aca32712ac02c83e1232546d602c9193889a10d20b2c1691c0a131c70083e1089a464c0b28dee9bbf0f246ef416580e21c1c1dc80df00fa016438191e9050636cc0f481f31b3200e403787370fde1c8c00d816523e1464e0b484c71c02113425580df00fa06dc87bc0590e061c1c8f482831b6607cc15390f71b3144763e284e0a0f311241974169856e46b40b4911d0ae2131c2618dfd23ae41e288ec571037201f48e487030e0e12bc8f48283231a07a48dc416982ce058c0b491b5223a464c15e91b71bdd464e6a680710e0e46dc6f783bd07720c8c1df87691af544768c9807d0e0a1c0c90184c3090a122424583db24220a7c15e911d2299484690184c32359480e8c98571236a05a40b180710e0e45bc6f682bd077a0ee419183bf0ed235e28f3c027018a0a0a8dac16902ce479c8db8def057a)))) (q (q (ReplayFast.packedGroup 6 0x1e846f4476580fa016482d912b054602e43a987ed0f1a453438182b70f421a2c2fc8764a29b01f402c87030e0e033426484c7086236bc6f482a701721d4c3f6878d0eca17e4341868d227f47ec874512b870243fe6e184c70f4136263478d88a0b7113482d50798d1e32026fbcdc90a3a35026c4c705190136062e5863c9a8b16a42184d07898e375a67dd1e503c90e068f48380886306dc0dc8dee870301c41c084a9095a454c699438199f610c40389153070133ee67d84310e0e0abc03883b907920e048bd8dd68703351438485bf1a0e0e026a2c071055e1c1c1dc83c91add341e0b087051a0b16c463a4cfb886201c4157870707720f2467d81ad1add33ee67d843121b61c1c157807107720f246d2807108620abc38383bd064601f402c82a90c0233fe89f80b899f710c42638707055e01c41dc83c91bae10c42618707055e01c41dc83c9087a37641f091930e0e0abc03883b90792058403e87b30fe21efc231848f0746341267bc1931b1110f63818868886310c421e84a90f0510f621e8da7086201c438285a902c201f426284c9098237a46f88ded0c020f8467b919298e71ecc5fac7f10f7d10f621e84a9095a12c42558d9121b910f621880710e0a10f42d4473b855a033a21ec1b7086201f402c84c50992130468080b90e9e1fbc3e2843d1b5e36c46398cfa887b01f40db805901721d443f887bf0e9e1fbc3a184c1098a03340b087030e0e10f42268cff1bf910f603e81b700b202e43a887f10f7e1d3c3f78737099213142608161087a37f439d88c19b02118a21ec07d036e016405c91b9229910c60b0807d00b21c1438184311a0e34cc4608def1b4e37a40dc8067213237b46c88d0101721d443f887bf087a2fd2699c7050e0612bc2558d32918306dc683843102c201f403880591b22340405c87550fce1f7c46090790e061c1484c807d036e016405c8d451bee1d543f387df0ea21fc43df81b702c201f48954df780ce01f40db8059087b0f6c00c9199087935166a287030e0a426403387550fce1f7c3a887f10f7e06dc0b0807d00e2453487f8597055a37dc68e84632283135c64048c18e0a1af435a87031c06188463d8c7f1182199464082ad1a3943de02c80b90e9e1fbc39b806f000e19ba68ec7030e0e09fc685c2e3019d341e218816100fa01643828703019a12a46858def1bd206e484c84c71bda340405c874f0ea21fbc3f887430f7e2fd400487030e0e0e8c13f8d07050a123c0444d0b895210c40b0807d00b21c1438181b71a16340405c87510eaa1fc43f387bf0fbe347484c905b21ee44ae382870b21fe165c2698bf90746128a87fce0508c60e8c2478d0ea1ef10c402c81611a1612a403e81b71a0202e468e87550fce1f7c87b87530fda1e3406383db003210fc2fc8234a1ef06dc25490799b66165c2d88d68a0b71c140b08bc29a8b1d3c3f787371b01347606681610e0a1af435a87030e0e380c3108c7f18f619946a28c809a1706dc25480cd00fa1c0c38384c3098e37f46d782a701721d3c3a887ef0fe21d0c3df8cff8e76118c00483a304fe342c14280888e77123c1d18d0a8863058438286bd0d6a109c39d8d910c4210c46d3905b1be110c639d8d911a0212b403e8059036e10c405c4c73891e0e8c67f443180b212b422684271b221d4c3f687b51a3a1d443f887bf0ee21d3c3f787c50e6e06dc35a86bd0c4205843828703229a10c4242848909160f6c270917f236910c638485bf089a12b4213816100fa10c48da91850c0211ac6d98d690cca344a218c16100fa01643828009002e0f84218806d02da35e40ea8c729a3b109c219843707b60f840b391851c0d1cee21381610e0a1af435a873b1b4e34746f8862120b7180463d4d1d819a12b40b0807d0e06130c6f683e119ee21a48c94cf78f661fc43df8bf588c6123c3a2c3a31a0d1cee22684ad084e0afc03e8059036e1cec68084cb01721d3c3f7873717ea33dc063815f00e201643a2812d026a01b40d180391a3933de03e81b7019a1c0c383918b21ee0a0c28e81e922ce34fa5fac7530fda1ed43a887f10ee21d3c3f787c50e6e06dc22684ad02c201f402c87050e0610cc21b83db0012005c243806d02da122c26f914d03aa18046b4473b898606dc256816100fa016438287090e1616fc39d80b9054e46346d98d69074616c42518cff091e2fd239dc4c3019a12b438187530fda1ed439d91b510d317e434b86828e8b0334381870722b51cee0db807d07c246320b0c0df02c1116e6f882bd00e244aa192c0b9228204820b2c07100b21c0c38382bd07720ef4343868b077e0c8c34685f90c1a416c39d8dae82c30594382807102c216a20b4c0b90e9e1d4c3f787ed0e6e1ed4434843282cf1c14381848882c305a40b284c5099205846f4910300e20334383816902ca131483c8161a3d20594264816102d237c426084c50952033435e86b50e061c1c310827f050a116c0b391710c020c946d0445b8e8a01f402c845b1b8e2d0634790e88e8b0a941548da082c347a40b48165099237c426084c50d7a1ad4310874521fe2d041d18161035a33da5a0c70b0102123c2518b40a1ff46148b84b418e0e2d023a2c165095201f40b3816321fe1d141d1816182d205942648df1098212a40b08cfea1ff05a40b284c91be213042548db102c30aa40b04745806a) (ReplayFast.packedGroup 6 0x12dc22d47258066358403f913502c119ae0b0803300e21b0435a8707055e0ee41de83c921ae0d420b0c03300e21c14381870702c2356c0c6802d0cd637b424480cd118119ae0b0866b23d2369a335c03302c243c433581af1ae119ae39281611b7a00cc878870500e234a409c91e323121cdc3f7874f054201fc02c80b9095212d43ab4161a3d2058211bc68f09c105863828237006601c40b091210ee105863928ddf0e061c1411b909908b200cc33581611abe36bc06e90f50f6919ae39282370e061c1403887070cd606340168d11091119ae6ef91c908b200cc02c8d651aae35548c084bb01ba19ac0b383e51aba112487b8731002208d2335c0331aca12ec22c91811a5a355211bd1e90cd61d94392803300e21c1468087a121ea08dc0dd877121a2352211bc7250eca19ac68087a123c643d43df87651a021c9433587a121ea1b0435a835500661ab411b82bb096e117c3a84237a38201fc382870700e2063407791e321ea016405c874f0ea61fbc3f687370ece34d44348237244e34fc6a28d1e846f01fc02c80b90ea61fb43c6874f0fde1e543a1828500661ab416490eb0cca08dc337823908ba001c0f5832b011234f414a8cf290d301646a08d2310d236823d0c03300e235946ab8d611abe355403f84b70f4245ec3b847a181ba016405c874f0fde1cdc06e80331a2a46240a18d508cd747a4335478387820772335c7650e4a3404698866b1a221e82335c7250eca340469887050e0e01c40c6802b1a6616a43b28d010e4a34c487a91e30e0a1c1c038818d005603bc69984270cd6016445a80b90ea61fb43b387830eca1c946808d3121ea22d4382870700e2063407791e3084e19ac6c491c1050a353a45ac6b5084e1af4310807f1c0e352c70291850a3a22d26a7c4270d6a1af431080591a9e43ac3009171072a33fa6c4cdc7241e35046fb807f232134ce3818707019a0a0a698c4270cd600cc6b28d611aaa34c40d88d509a63180403f80331aae037402c866f03d6471c6a94d2d80b21c0c38380cd050607a489447b59a921ed469647bf9b62352c69887b5865604e488647a1806601c438285a90ee11e0e69f8d1f230e439a3b2c765056e46b23b2c72500e21c143818707019a1e0c01984c90ee2037c26384a9019a01643818d571ac2358c6af82a300fe1d9422680b90bf21d3c34187ef0d1a1f146898d508e4b1c9415688c08e4b47a43d0872500e21efc01980710e061c1c6af8067055a09fc16d80ce8f431c9403887050b521ad43d086bd084e18846808725006601c402c87050e061dc46998459091200b41ed83e521a635746b29181089212ec21a88e30f6a1fb43a980df0171353e382870700e2063407790f500661dc46a7918b1b6e0cac06f91909a671e8401987711a021c940388d330f7f0ab43df4d3381be109c33580331aca35546b086010ec91efe38287071b111c9612680330e4a1efc3b887a11a0234ca3dfc0cd00e245ec3df4d33819a01c438287030e0e1e0c6994d3580b2353c69a88691b6d34ce06f84a9019a00cc02c87050e061c1c6af90991ac247e41d1827f00fe354c67a8285017200e4247916b01111c963d087251a231c1c06687030e0a01c43c1486986564692392c24d00663594155844d01be12a46aa8601006601641d1872519e91e8601980710e0a1c1c15880df0f42356c88a818d004a34cc01990f11a5204e48df80590952130c26484c71bda37bc6f483e11a211e866c887a1098e0ac43df47a1a3d2130c15887a1056201c438287030e0e1e0c01984c90ee212a406f82b10e06355415388690ec9362688a818d004a34ce69980ce9a8b04e40354d3381d206a2688c44d0a3a01b42198d07a23e1cda460c03300e21c1438187070f06356a3dfc03300e21c1438187070f06357a3d0c03300e21c1438187071ac21e0e8ad818c8ee306ec0df8d4d21ea358a3b2c05900fe44ec8c9403381be00ca3abc5a91bdd073611b81cc8ea31c246f883d71afa1cb61e081cc87030d941a642bba2ae37320b2c4a923921e8483f4033806612b425884ab1a661cb486e41618e0a1c0c8aa40338702059488191e90f0601c43828d4502ca0aec1c087090e161a6c0b080331b1237c2019c16505760e04384870b0d360584382907902ca340403e805901721d3c3f7873702c2416c1c087090e161a6c15d875700ce1e0c86e8db7006601bc229923b1bf100ce03e805901721d443f887bf0ee205840198009000a001c01a846302da1d94688848b031e0a140524783a3d20aec1c087090e16059434d905b02c21d5c26284310e06059415d8d01019a01f402c87070f0637c4347913e8f0705840b283810e121c2c34d80cd0e061c1c141827f03d20a143b28d891b6d1d9603e805901721d4c3f6878d02c243ac1198323046d1d5e6c48e0285770e04384870b02ca1a6c82d81610e0a1c0c6de8dc31b9a42646e387650f06372415d81b700fa016415580b90eae1f843f487550fce1f7c3a887f10f7e1d3c3f7873702c2165c33984d909ae23023b2c38123d2368415581b702c201f402c87050e061c1c066828303d219bc15dcc7f0cca32020b2d05b00e21c1c3b282bd077a059415d83351a0d05961c090ff2256059415087a11b5d44ae03e84c9098e36bc70081b922691d968f4905b225601c4382914d1a8a416c895914d0eca)) (q (ReplayFast.packedGroup 6 0x10c46ef85750e0a1c1c0c680ef0ae635a46b38d19065607ac02182330bf7006c8ee87908ae706ec6ef90f5086215cc2188da11a46361490781eb2222092a2bad0f51a7235040d8857381c20f0490d40b980661c2466b8ccf05460f5c03f90f50066333c0728cbd1986016c0dd83c1197203c409b8573038a33a425a80b90e9e1d4c3f787ed0ef21d9c0f2811f02420c8c2c781cc8ae700cc87a8cbd00b601fc3829115031e07743bf87e70eaa02e425484b50b5233a2125c0f1026e047a038c03300e209241258cd2887b010c00d41618066334a038c03300e2076487a86c10d6a0d5413281608863016c02e8d3e82c3057c35690f500661c146658ce1198632f402e82a700fe06c4195816119da12dc8e091f907460a146638cb701aa00fc3ab845d1635058603f805d0e061c1c1588161095602e43a987ed0f1a10c48b0823a88630ac421e432d85e61aa20ecd1e903b235640198267197d07660ec803323a90c9e15b868a8577131431041d98ec210c46ef86c10d6a1c241eb832d03b236c46e38d7900ba0f0407087691c0a07241aa82bb1a95076619680c90e1210c41eb876100661c0c38381d90b1a072413f8771064e330c1338d6e864f0a1436086b506aa07342b98ddf036e01f42ba83c101c22ce422f879f0c7217ec69f832715d91e7e6db85fb80ba43aa2bac6c10d6a0d540e685730e0e36849078aed23a215d457481cd02c626ac04d8b0285770cac57641d98e1210c41eb8761006617ec6678da11ad60aec6e4805d03b10cb6384843107ae1d846ef81b700fa1c141968db11b8e35e402e83c101c21da470285a909521e823b4cd79036e01f43828707245202e45c38b3b0e9e058c3f787790e5b16c40f1432d8e1210c41eb87611bbe06dc03e8705065a17ec3968d691afa16a402e879f0e061c1c066827f050a03945a0472d9bbe0f043968db70e121c2c34d87688e5b03841e081b700fa1c1439684b70b521e8602e87030e0e033413f828521d51cb61e081b700fa1c142d4805d0e061c1c066827f050a438a2fdc70908620f5c3b087050fbe1cb41e085fb1b6e466c6d9857110ea0762396c7a11af517ee38483d710d21cb40708573096e01740db807d0d1e17ea434ce0d0ae21cb23efc0330e0a330c8398daa865b1c241eb8ddf036e01f40198705199e36846b582bb1b9a01740ec8dc9065a16a211ac05d04690cb602e8d6b0e061c1c06684c50506370c0f480e306591dc638587030e0e449c13f41d99bbe06dc03e87050d821ad42b88771039a2e1c1aa814d12ca076c0ec8597017247643ef47698d1e2e4a3b0c707056e1c0c13f82850862377c0db807d0ec236c46e38d7900ba0f04070816521d51d862188703056e46bc3858703056e1c1c13f828303e60a740f48027050a377c0db807d006605943b084c9019e039c45a8cce8ec31c241eb8ddf036e01f43828869116a039c06784c70b7e45943b48d690ec236ca3b4c07d036e377c3b487530fda1e343a787ef0f2a1c0c11a85f90d061a343d08d7b01c2487245ac0331996330c072805d078243aa434c7050e1235ac6e485710b7e34123dfc0e51b151ed63aa80b88f4315c413387718d821ad4384834d07a607323b4c4ab017203946dd4761878215c42d88b8488631c0c3838431019206ac3b08d5b1ac2355403f805d054e35d46b291f9074609fc25b8d5319ea0a1401f848f0eae03546a847618ec21da40198ce104c237623b4c7691a021b0435a877106aa47e41d181a504ca01f401987050e06332c65e8ced1986331c65b805d065612dc01f819301aa269c8bb845d13451dc621881c904ca00cc6748cc30746069467b8cb68ed335d4218476580ba0cac67f4761806601c2218d1c5006601c403e84310e0e1c0c156827f050a0e8c8fc81b704ca00cc670803319da12dc665805d0ec11d1627685748e4b13a435444318e0e1c0c1568283074600cc36086b50e16128c39284c9098e10c46b18d5f1ab6358465f8d5519ea1d9424783551a6e0cac28e8afc88631c9426384c90e160e8c25187070e060ab414180330e0a10c466b8ded0e8a37bc6f48765091e15c46a3851d17dd1c963838703055a0a0c0138d1d0d0d10c603e84310e060ab4383827f050a0a0c1d191f922ca1c9483f87690eca1dc46d88d4b1bfa343470282a7065603dc28e80d923211dc639286b50d820d548b2807d07461c1c38182ad050607a413f828523f21dc407b87a10ae20b640e647a19c02366468783e1007e123c06c80890036453c3a347718e16128c382916f19e6123c5fc476980661d8467047658056009c36086b504c20d3409947618066332c6638cb7054e00fc24780d90eaf480404444318862356c392877088631c94218466b85a6033a16ac2d5019d058601980e3198501c61328cd6806747a4019866b02c201c4881445b8fce1d82038c16100e21c1438382bd07720ef41df83230ade1c143838071031a03bc88a818f21ea116c3ab8769037a35ea3abcd3903663532019c66b08b6029c0598161006601c402c87030e0e35546ab9101056a0a0c14283b9077a07a487747258992364222dd1e908b619ac0b091c92205116e8f481610d821ad422d872521ea478c3a8d1ed241a0f241a8472581b600cc6a8445b82c201c438287030e0e116c8ae818c88b719ac0b083930066355c6b08d550e4a) (q (ReplayFast.packedGroup 6 0x1c4a88ac4c90d1144461bd8700a2130fac221510389d2141a87fc7050e2543c638a8712a1df01ec212c2070519106e20d80230849439e028849907ca1072871c6c50bed437e278850ea1bb0fdc24a50d789e21442868c2ff063d427604d81a8a1130db4190508788261442841c2e707a141fe2a086eaa0f3087c19050738e361c4a831c71b0b81416e20985f6a0af14bc2824f838b9e192a7b5c4770b053d3e0be85849e2301f403f8dc69c1b1c7417383d89c0f0ad41dc4e058a0a1a7e34f86ea9c070fdc2f24d0b89e2160a168c2d11a153806161828a9bfb043c0ce4df98a5e1baa6fbc37707b137c636687129bdf1b5c3754ded8d9e1c4a6f4c1f304f9377e03f8dc89bb30b641e94dd180fa01ec6e6c1d7033537262e386409b8f13ac2bc4dc3856a0e348e54dbd80ba1ee48b490fd22da004411a4dbb80fe12dc08b4db780a2027a6d9c485226e12226d8d1830f65341e21a8d0700dd36be01e805b01aa36ac12591390e8536ae0cb80849b4f1754325439f85460f048e9843d073d368601d8449086a3676683806c9b33012404f4d93838203e40c24d918cbe12926c5c57d20c534f60428d3d03bd36261e081b10ea536161b281329afb06ec195811e9af706140c481010b0517ee2fd82348e9f071c09645dd8bba1d3a30dc56d0b41185630a861b0d9135e62b685a89aeb177c3644d719ae204e40a38f829ae33c440a08f4e9ad70fbc1f686c89ad3442411a43a38746402a6b3c2651d390f3e1e787129ac707ac21d91090465357617e831a9ab712c42569029203a18342214d59895e045a6abc063038e033a6a9c03508a6124c0368d51a3e6021a6a7c5c50bd1353632b87129a9744143bd81dc9a930ea40674d47839634c26a2c5b309bd35061ee84328cf319e40674d3f83be021c69ed1830ef534e665b84209a6f132467a4d35868e0cfc3644d33898a110a698c2bd210534b626284409a531d7c3a34d23a346077a68fc3e31a3b131484745ef8bde1b2268cc493010d345620e84210cb6128a689c5b303bd344605f80bd0771343e1f1908e9a0b1bfc2b34d01822e446267fc117223933de280811299eb0af43444cf383961682676c3e3088533a61df83ba99cb071c0984ce183ea08aa66ed1a100dd335e1ee843499a70af41dc4ccf8f8a137a665c6510e25331e01580fb063a08aa661c5f5084132fe8d0806a997b06b40c880370ea532e61f18420996f0fa41f386c897df06e408b4b9380d6442c43a4b85857a0eea5a0c2f106252cee1508ae981ae00fc1438ae886a7469c119434b86961aec1a94b39850a122c050457381ca15ca574c07b228d1d5e03d87568cdf017433749a780ba33fa4d1c0d522ed1cc602f8730918306bc89948b581be36723f8c4af1a251fbe151921c865f0a9c19747ed80f647d23f5c7072139092e0d7824a8fd306bc86f47e7835e48aa3f2c4ad236901be02c806e80d70164035406d80b201b20b5c07d02d508ce02e8232811301ec044416d80fa05b20b8c07d02e110d602f8434810b01ec042446580fe1192219c05f086510e602f8438886f017c21b416f80fa05ba11dc05d047508e602e8238824b016c092412180b60482091c05b0245047e02d811e88c701fc231446780fe119a234c07f08d1021e03d8086811701ec045446b80fe11aa394c7ed0e511f563f687d48ebf1fb43af41178fde045a391c7ef0e451f8e3f787e48f7b1fbc3de47a58f4a1faa3f0c7a50fc51f663d287d88f9f1e943e747af8f4a1eba3ebc7e10fd11e1e3f087868f531f9c3eb477f8fce1dfa393c7f10e4d1e163f887a88e671fc43c2401b8e66006a394c72900351c9e393801a8e471c8c00d475381b601643a9487581ee016c8984751835a1d4218fc6d1063d090e032824287231c1c1c8450f8d9e143a2c2c7050b09161e38285868b131c142c445838e0a160a095c063025504ce031813280f3018403c412d80c604b22fbc6cd0bed144e36785128a1b1b3c28645118d9e1442325c7030c950c76368831c86431b44190431b8da20c6a380c6cb0e01162e382858a887f019c21f444180ce110205cc459017121a6019919e8fbf1b4484447c387d6421a3dfc06520ad1e8e0198ce88f4300cc672479f806633823c8c03319b91e360198cce8f1300cc66547718066330a3b7c03319791da60198cb88ecf00cc65f47618066335a3aac65b0e251d4e8fb806a8ea301f4079819102d51d3e2ed8030825f018c097472f81ba4622098c06302611ab615180e107820b1a2bac65f093d15ce3df84af0b621d3c3f787790f8a079416184e28887019c22144618dfe15a222fc0c10b4d10f63f087a287473f8c1958f6a817301c436086b5017243d43a841d98f4a1f0a05cc26502c202e40388707055e0f241dc81cb2416463c03f91f9074644041428261006632fc6619073198e32dc07b803f03260354042816d0e8607363f7876e817301c4905803304c232f2038c0b91bb202e46e891e903b202e4038816104be0732218c07b01ae0a1c01f80848173076403880b9006633841278db104b6364c0f58ded1bbe43d46a5805b065608cc3c487ef0f2a371c6bc80e10782486416340b984ce02e20e6c70907ae43d421886c10d6a0d5403f815f0d5a377c0e6845f08c215d43a985731ad2359c195923922be1e443f0872f1a3203c421e4753a1ea) (ReplayFast.packedGroup 6 0x396e2bf85a491d3197c04d84a68f471364433844b0f461bc447447f983d649323d1c445089a112c26684d309b6136443380c70186018c03080570f461c7434a86991cb649ec74485a71d7a3ad47268e950ad2158428581350b0638e473680f1035e1fe47568ebf054a44f2756c0c501860c8c1dd8eac8ff3018403d87f90932388a744c56d00ca018c03080571d0e38fc7448e790afe0a94741807f07c2118c0ec8759035e397a93dc4d909b61334225844d088a1e8c34a8e5b10ce031c06180610b4e3af475a85850a16158272dc0c7018a030c032806300c2015c01385a51d7a3a1c75a8e4d1d7e0aa4300927b1cb601f40da91ff0eb244143d286710c6e0a0c1bf8e390ea239b293dc06100ca031c06185a51d0e3afc15480631c9a219c02b8025030e15a409a81a91c7239b491780f1035e3aec03f913d0646370c75647a3888a113443380c7018601843d18eb524f6435c2d0527b80c21114226844b0ac23aca92bc3e108c546660da91989e8f13ac28147a3805200743d1862f08411e8e7a38ded018e030c03087050b4a1e8a92ace131c52383c0c98e269c27384c70a81951ca1384e0cb81911c25494e10385ea9e8f00a400e86570be2107a694c0871a52044a433c8670dfe49fc7a3855d24a6498492b8629102d494e2ae86ff24aa49ea7a3c06700c200a400e8f471d36494c93c4f4780c200a400e844d088a3d1a940d2791d3549fe43386ff250249fc404528190ce1bfc9304d078032001c683527f80c601840aa527d80c6055293dc63324ae20227a3d2531d3138c60338e31089a114c7a34e3180ce018471984451c614986031806124c149e62268453202536c66d88086a4ef00a400e85f1084149d632e8712a4b304242844867a4b2219c934d26b24cf019c0308ebd089a414292bc81509b22062433d26924b2018c404926706f20d9c92b88671eb6047443f5269a4b20df4934423188761cdc1188116a4b349bc1be926b24b249b422b888ea4b321fc22592589b430f746d0527380ce0194030844b08ae3a02938d2710a5614fc43f5271910a14b4458526fa4de49c4458854d10fd49c629b853b110949be40a88090a662042936c06700c6018475e8e4d0a323ae2935c0c70186169a933c0c70186018c93392690282169c7b75269818e030c2d3902aa4cf031c06180610b4e3a82932ce9f027e390a930d25f24c238bc031806124c704dc721526180c6497c0308e62a4bf497c09e81431e19497e78e81391ea9049611d910f0249497632784829d5b018c0308e4d06563ab292dd0210c0240ba92cc0672041495e442880903b621b2911c0f10649200e9118802a4ab019c03180611ed23a6c09e8fb0902f205c404842f1021089632e822521c7438c18d52538c621082928c1092269493e39e87b7089a10cc004806ca49b0a8433747318e6208d2925c305072149260e09247829e04b2922c3dd088e10ca921c1eb24830aa411a523f89be337666e87c8a47b01240738078a477008c014802f20be143291cc4ab091a118c20387ab0f8148de2638442a463030405f868aa45f1264915c3e5090115f62be818ca45315c40b8522780b606f48e9522587e61b22489c0fd0265190e261864307e6120a406c35f07a9201e403880d11f204244ea480d820a043c4a648079226265c0838aae9007200c406810f100d488e91188210212209a911c107020a2142910c7070e25487e28984f3083d487637183670e01486e20092198b8e17921adc35b2189485e1ff85e4a42b179c909c69d0dd9436e38190db057a1a0a908c6a309fe17a2252c4770949483e2e285e4a4170c0c18f52078cca172c31d520580a20292901d01b1d46112481151fd842e0c828fdc7190aba1c026b4cd6900dd47de2c791f6a3f3041c8e346dd8dba172c35451f7823a3dba8fac6d71bf147ce20185e4a3e3195438951ed88ba41528f2cf1d1e2a064c76651e382120c528eec6d90dd9475e17891d6a3b30bc418a51d7820a0c52339c4b70ce61f5c8e951d5840e46a28e8c5411c09472e22e863aa38f13a42988504a38b043c18a51bf88ba19028dec4eb0a86042428251b789e216228dac6070d913e1e17c91b69dd3171c2f34ee19dd23b8278fc6d906653ba68da8f1f032a3ba2770cee11f0d46e63688712a36f058c1c24f178a824182770cf17032e3b828dac19103263b3a776c1951dd946be885811ea35b014405051a58e1a1c248cfc1ff04021b228cdc4b707c2180421c519981ee0c928c7c07f096a045a8c6c2a7037e45b28c5c5ad0b31462607482930141461e0e1838d030946162299016a303131c220517f855a0a440f9827aa2f7012c03c517789d615da8b8c5c70bd145be247848d1da145ae16183c29b3b36742195167806a123c04351658ae2118a7bdc45708a63dea8a9c03f22a532fe65f8746a2c747cc0424cf7808a33da8b0c2b5019d457e06e806aa2bb03c407b8ec2a2b703fc0c6432580b60c928abc6e50d91455606080bf0d0d454e247828701124514164514f8d1e0b328a6c1c101f204ca884c4bf2211451e0e1838d056a0eca89fc38d215144ee371835d0e010a6614c80e9014144de15783bca0ef132483b513589d214ac28251338b8a179a898c2d907b144ae1b9831c86eb0dd418e5129842e0c6a893c36d0639448638c8712a23b0ad41dd51198c9a))))) (q (q (q (ReplayFast.packedGroup 6 0x7407181df031e065c0c88e1d1cb2027c04e81870cbe15b438985b71d7212bc2ca4e3180c2019c0318e4703da0cc473381af01e204dc09091430efa038c74081df031e065c7188e1c9d0316c43d14e3181c6018403380631c8e06bc078813702421dac3ce908d00ca3a0405d8057003a0274718829309b2133c74787fd05421ed2718c0bb003a0274142806500ce018474082931d1e0a8407082c89a0b065c6824e2b817600748a44d0581aa021a28fc06100ce018c723813b0a52055c408433183da018403380631c8e3a6c1988eb70276145c29c84511d723ac428f806700c2336c3c880c701861c4c71592768a3f018c03086fb02ae206a198c06100ce07b40318e47066204dc7334331866214a403080671c623a6c68285591fa90cc62948e310ab60cc403080671c62018c723855f0a5216dc75c851f11df1bac477433183da01840338e311cce336c3c880bb003a16fc389858d24ee3ac4198818f032e387404f865f01390cc60f6804500c2019c07180631c8e06bc71885ab01e20194740805703be1df43af91430226092c27483310a4549a632b90729e93065c69f4d29807a03546944f338d861442718c06100ce07b474d8e3106fa018403380631c8e3ccc7338f490b62147c933c6eb11a53d26033806100c6391c79988670f4637bc4694f338a2e14cc29c886711a538c6030806700c6391c9378eb70ad2219c73381370b6220520f6c1ed1c613cb603380611cca11147334e8d888a3a32794c2631cc13c3e8c38e549d7f1c3c2df4eb580c601842228e449cff111473f4e7786561f9a45bc13d0ed3348c0354573850e022226ec323134d07b63b48029003a137420e857303da018c03088b70ab6113471292851c5122de2b9844d116d22e637888b8916f1da473b86ff0ad21374030857303da16340318e250a3a22dc71ac71b0b7d22de44884d5116d38ce15086010ffe19ba716c06300c206cc0de8e3a8e6b019403080e31cbd13760f68573097239dc0318061089a389428e8e3300c238d493480631c4a06f4245805709ba16640728e2c8b331cd427144dd89ba166271ac07b00fe383c24c8e348b33018493480631c4a06f402b85990eb138ce2d88e288ae739dc3b481ed00ce15cc2d88f228ae7019c0308e331e661bfc0318f0f037a12bc06f80651e5a015c014801d0ae63ad48b68759234e1f3c75f841f0916138c34686350bf2097411a81eb1e513afe2fa8f2911823c8a2b9c06700c238cc79984af00c63c3c014801d1e4604f42b9841f24ce17d43fe88c11e5115ce03380631e1e0184719813d1e6606f406f858d00ae122c2b98ed309323d242c1918f09e21cdc661843b1e5115ce03380631e1e0184719813d1e6606f425780df00ae01ec01a87570ae63afa800c1eb04653cce03280671e5a0a8475fc2631e653ad6063806700f601fc769922f1e9139de03380611c5e113479d45998fc216623b4c1ed0b1a019403180611d6a20ec3b48ebf097240047498e4b1d0a0394150851d0ff609749138e7721fa07ac119832306563aac94390030b7140062258ebf80ce01842c680631d6e391c2d685170b7622c23b4c83b089a115c0338ebf0b1a018c8008f7f095e0a8412e87690b763f042d887fd1181400e06280c30e3e0eea75ac1ed00ce018c03082632006019c03180611d6a407c7b485170282056c4084eb580c601842278f6d0a3a056c75a88109077019c93f844d10754a262298df2a50f018c0308e6b1c964a162d8851d11614a0e1038318900b0a1c402842c9077115c80f4805900a046c41d527f80ce018474d844b1d3d400e74d8e431d3e398c0ad9002a4f71964389442d854207ac1438757011210b43a39273a34e08d2439c8b710e60b0c41d526b8052007436786cd084102e605c879ea08b14a46f74ff1889a3ec27dfc44d1f7d3f566f7881a8eab1b343aa4f9f9d6e114c8224f4d8d420c5275fc06700ca49cc7f8476988ae3f520f6cf9f03da019c0308e331e76115c7a586ff0ed238e64698def11611da60f6806700c238cc22b8f4b1c6234ac7a687690b6e38e403080671c66018c7878f4b1e4604f479d86ff1d7d499e03380611c66115c7a58e310052007420e841f0ab6202c26a862f103107b622681ec9c73156c7f94e2ba1be16a2713c627084107b60308e3900c2019471580631c4a38bc0638e291c6212b407188bb085e146c29081ed24d2499c03d807f00fa383c71a8e270afe48ba934c06100ca38ac1508e2d84c638b20f6c06100ca07b47155267835e19ba0f6c1ef03da1aa2801c13f0a3220427f9d2770e253f5e45888d31f8714843754f9f8b561e8a4d1c07d13453e2615391229f031c7491048458de22112783c035225d3ad67b6813d1f653a262a586f0998700a400e8cc28f471e8c030806302aa3ad23d1c7a300ce018c744926b1f013a263d180c70186019c74485a71e993a2643384db09a61e8c7448eb524ce158427e813508a6030c05d8067004a007401b80f124d63f0c823850b1a523c1c7c4818f0322027c7cf84990b06061a7c4c06500ce3fcc01b811308b61cf421d872f1fae09548014d29832e34a2771cee31f1206547754ee3832e0644771526788ae49a275fc6f110353ad6744845710ce031c06185690b4e499a756c06700c63d6409c8f229d2b11dc3254e898f460184033926b1d71) (ReplayFast.packedGroup 6 0x17ea00dc7f50fe61e8c2ad81ed01ea38c471587fd24ee157c2d58e5724d604d42948061117210bc28e85210a36006c085810d00fe33a475d410d81c606bc25680f100ae44f4194924d03de1aa2085c1ed01ea38c471587fd01c606bc256813501e2015c085807f085644f40f2832b0785042e03082631d21006e07a81ed01e21fcc29481351c621fd43d1855f005200742ad841d117210a407181af0b56015c05782a1055222443b687810496077c117801b021a042c1b88850912303d4071848b0b5612b43e7869109c5219e014801d083a122c25680f1018e031403080571cd201fc1f08cc31cba010c0f5801b0f7607648cd843908ca39bc2fc86370d151e8e07a81ed1c6238ac3fe84ad026a03c403088671cd201fc44887a309b606f428e832505423ca2448c7f31c6203d437f85291fad219e07a851f1162147429087f30a52147c43392668fff07ac2fd47fd8fea1fcc014801d0ffa107420f855b01ea1ffc44988910a3a1e8a3ffc4d309aa22c4468842f0c4623223feceb70fea12643f98e2b01ea0184014801d1c2e01ec70a851f0ffa156c21087fb085e189c3ff4e178fea12642458e2b1c6203d40f680c300c2009470b8e611c2a12b40728e19037a06d47368e510afe06a40c34e19807a01840328e5f0542015c3ab82871d09385e3fa8499091638ac09a81ed01e203d4061806500c2015c01281af1d1a385c70c84ad01c6147c1508e7f085614740ef8e23031e384c747c57f030d3a360d7813503da00f406a851f1e913a1612e8e5c9cff06bc07083249caf031406191b300e11fd607a8e2b1cfe018475b8e8d054238c479680e1035e04d40f680f100ae395c28f81e508560ddc3fa4e5780c238ac75b80f51d1a3cb41e083bf1cfe0a8407081af026a07b401284450a3e3a9474281df031e06448c38e569d0b06bc078806100ae1df4215914300fa092c72b8e818646451a215c77d0ef2450c08b842b024139fe03280611cfd33a62db87128fe703d422687f29177065c0c88ee48fe71fcc07a851911751fce07a806300c23a040ab87f3085620423f9ce8100c207b403181570fe639ac0328e851c6203d4747832306563aac0d7806500c23a1407880c70186015c1318e93054203843da83250efe147493685a7018a030c2d58ce89d1f1fcc0d7806101e2015c756913d01c23a3a75bc2631c613ab603280611d0a0a84747c2631d253a0603081ed026e39aa718d2611c6139662ad88109c6338ac03080f5095a07b40318e4301e2019473d80c50186015c0aa8e630fe606bc071851f1c62450c6be824b02423a5c19184291cb21ed43bf8ce999d2079272cc7f300c2018c72180f100ca39ec02b82a1045e3a2c394804304b239c2718c06100c6390c0d780651cf6015c012877d22da077c153818f03223c3c74b4e2b889a03d245bc1bd0a3a048241dd0df0839021614380848f2306f408f47698a521bc2397c25d063d0cc616183c681eb019c07a8fb10662098c7d544cd89fa1072198c1ed00ce018c07a8f5901e201947d383311d5a00943978737227235f47dc84cd031e1da48c38ee28ed307b419880f500ce13340c780631eb203c475680651f4e1cbc39b91391afa1cfc3ce82a101ba02ec00e809d050a0f1416344cd80ce018c7ac80f11d5a01947d3872f0e6e44e46be8fb90e721ccc3ae9183006e044c27e806500ce3e9c06e80bb0052007401384531f7e330c20e84211f46122c2f081eb010e082c7758285013a44fc0d140f583da0cc401b806700ca018c06d8143099a1e443b480b3016a06bc0d88f691ec23d8c22984570a3e1cbc7bc8f7f0e6e1ce439e87410dfe44b43ae87330efe1f3c0f3883b09fa044c00a80f504663c7c469855b103520ee031806700ca3d84014801d198610742108f5d091617840f584e30586082a3b4c33103da050c06d80370a3e1da23c8c4cd0662036c0f6803700ce018c28f8263116e3da228fc5ab1d0113360f68197031e0cc40a180db00ce02ec032806300ae00742298e31099a3da47b08edd1ef2027c04e8499050a098c7be8f631d1e01fc255872f0e6e1cfc08b879d039e0b1a266c025031e030c0f6833108a638c40c2819700ce02ec032801d099a3f847788fed013e098c24c8fdb1fde01fc2558e2b071a3f247f582a3118113360d781ed031e009419884531c62065c0a180db00ce133477c82631d1e448c8c38f00899b030c01281870662019c030879103da02ec031801d013e027432f84cd052e098c190883b1baa055428f92790e26200c2db84990a16160a266c4cd1d1e02ec00e809f013a197c0618025030e06bc229814301b6019c0308791093215fc9448fff208e1c4c3f385b1095e448c1918e592062400c3fe44cd9d1e02ec00e809f013a197c0618025035e061422b814301b6019c0308791093e49ac3898eb71cb212bc26684b10956133c826904f209616dc34a88d09d6f01fc1c69123206d3a3e033802505420a9c8c38ffc9cb306bc0a180db006e015c8974e318322063c0a180db00ce02ec032806300ae00747718f8f1f2a3d4c7cd809f035e12647ce826300fe12ac7c8872f0542439245bc1af116d147e19881ed0286018c03081551d022052198c06700c207b4198851f1d6e399c71885ab00c2019c0318e47035e03c409b812122861df43b687e119b61e4406180bb004a)) (q (ReplayFast.packedGroup 6 0x1aac35986cb230e218401881f904de364c6aac3551a7a2b946a9d061150134f62a08ae49a631bac5724d1981be48fa683c0d51a7934160e48132822b011408a47fb81be1fea02bc0e100ad042e06a810a99e7037c9274ce987be48e2661c3ff241d32f6072914e981b01748c64b85895e462a2b9c03f0ae506e60dc922891cb036468c48df807a36aa46ec0d91aa5236e0a18cbc8fe3038c3f847ef81c21fba3f6c0350fd91a0e25586828a3f071428f48d1838a3a3a194c0e90651233601e8d04918f0dec8fd48bb81f2492245cc1cb1709092e02d824a908301f4381870500fe358484c8d5f23d235548e48d650d7a1ad442048b18e0a1c1c0c5802d0e0606240658489038601c2451c64f1f0515f60e2857c912307146c54843856641aa41cc6590c9a195c41bc83711220282212c4250c9a20e432788dd109a194c4218207114522ae027822a914701ec1468842912b121424184f111270f9428848918042008c13e80cd0905222e3008730910f1a8c2bc485982fa161a41fc07d239d20de05f80c104fa00bc24144259072213403d883711ca20fc32a842511b520de426883910b220da440c4c910bb0adc067485980fe18ac471884f8b961902420c6010c42238a41bc8371082122c330807f0c82172c42c48418cba19646ef88dc907f239432c884090732134445870f109a20dc327807b00fe125442784d7107e135444086530b82221c42e88a3107222ac446c2072429220641b884f09ae20fc38788810b81222e427888b106d221e201888691171354445488789aa221a440c529106e156426a888d1bde220241fc07b119a194c327883f084a231a43ec17d0f0d213e4278ddf108e197446f485d8ab2221c201887c909f01fc31f807b0d1e0a2a41bc8370cb6225a41bc8df21de20dc329865f109d20de41b865110b921ce182834c90cf04248e3485d9bbe2102427cddf11292136426884e90b71564380484d909a216c26a885c90b3189c471484f909e196c328885890b7193432a885990b6377c42c41158a020452428c13d1f1121163638350907b442c0364835828600dc6c4481b85fe0e4240cc15d0261205e26182b70c8e1a12398cd070e6120562648cf2902322ec7768f8a9017497c74f48058dca10fa400cbd70cca2f72148c2910fd51ffe5eb83ff181917ee01a85fa8afb04042be47fd80c2039c69847fb88ae16cc27247f5a21e048a3f9c1eb054e08ca3d1c0e71b311e1e27885848e6b1b2465b85d900611a0e1ef848d08c51a0630692368c9307e485345fb81a6458c0354521a33e1b2432482828a3f130472d44618ca2176c23a864a885b1c6c93d442b806e457a214c1c707750d4e34080cd0d050ca6149822f80a202720f7c5310a6e14f461a41ed809a01e208cc119113e14d444c41198a8214bc45840f585e21aa2021c6012481006e021801b01ea113403180610896392a042c7170e25010e0318061003603d4021844d1c75010e02185291c62147c37f8e3880af065c04240438a52018c030801b1c6203d4014801d008638ac37f82631c82015c2f8841f093a197c12e8e111c7a0a1c422405780c6006c0308e2b1c621dbc07a804324d6098c72080651c7e097471e81eb0e260394256806100c6019471f871b0b6e393471680570bf22004926405780c2018c0328e3f018e03143448e331c9d010e2268eb4803703d4226804303da006c09b8f2c8037006c3f98e3100ae1bfc40d405780361fcc29480f51f862042021c01b01ea07b4014801d008604dc02b841f1016205c26a86231031042e01e8f4880af1fcc71886ff0036015c209856680af07b4021813700361fcc71886ff1036147c40a80f50a5200a400e84211f863962021c01b0fe638c4230810b01ea006c3f98e3103da12b4226926b017601940308029003a397c3b88e1504c6398407282a100ae107c05085e10be217d41428e5d0e26010c0f585b7041639b43c3851d0ff6489a02bc44d00c2015c0218e8480af01842268e15093239a41f0849d24d61bfc0788057214a159a086c78b0465015e03f806100ca397c3b882631cc20a84839806100ca397c02b86350bf209743ff8e5c821703d4226801b03da38c40628061004e020401e80d9021639a4247810d0946197c328827c821b01840328e5f00ae00a400e841f101617d472e81191e51042e0f680f51c62006c01e810d0216122c06c844d04c609740308e6100ca397c04080571cba0a74402410b821a042c07a8e31089a0074014841f010201842fa82631cba0a747308287107a134c41a410d818e00a400e849724ba107a085c7f301ea38c401480c701021134030801d021a107c24085f10bea07bc38f85b70e36098c0858e6c83df03d4226806103da02042df857f1c260684418410d889a00a40638167010249ac24b810d0e2504660f582a10ae610b43a3811906a50436030871f0b6e1c6c1318e6d04ba042e14e8e610a3a21ca00dc0f503da38c43f98e2b0fea1ff42568e5700ca018400d87351cbe3a0c28f807f0216098c73c410b80c2019472f81af026a03c4012810b02420c948a182a30efa39f40ef818f0322461c729410b80c2019493580c70186147474385a70ab616dc7f9401b83da03d471887f31c561fd43fe80f100c2015c3d1855b003639a4433807f07c2330c131842f1cba398402181eb0542) (q (ReplayFast.packedGroup 6 0x31fc275888e9197014c21048ad83ae16d2438c0e519fd20c627488ac85b7461474f417f8d9643c200ec01d013606940bf846f08e605ec0bb82da903320640ad42db813620c414e91e705b61cea418c1f3043220c22f7c6cb224105fe04d811982fa069200ec01d0b0a1ac435c86c309f205fc08c85ef189a11bc54691df08e611648478621189e18fc37ec665188d1a662c08c4c8bdf11cc22c8c4d21fe1c6c38a86990bde249441846999b921a6461e8c310ddf1b5c37746999b923072301c42f0c05046600e817f23be161427c86c30d721ac4273846f08e6116446581190d322a3437e85ef106207cc2fb83f7211e188443885072142043c4e5487198de481c63346fd91ce37246529207193d1a6623987050dfa17bc41881f30bee126434c87128dfb116487f8dc90e2a1c6c37e8ca7115a27f237ec9e118c621c462b4119a3be11bc239845902322a3437985ef10621bf4541c1f30bed1bf61fb908f0c421bf455f90a1152d26b637586d71585046623990ff08b21bcc2f78119124b07cc2fb84990d31235e20090a0919700742c284e715c2235c4658717111d232e4658ae091cf423c31048e185b20a7246bc6b121fd232e6358c93140a21ee087913490630a0c06280309057043c8e8417f8b0a13e436386c30d721ac427384730e0a116413783910e2620ac0bf871710f611cc22c888f106200c42f7889f913e47d4462cdc9194d22b60879056911f223c0878a04911f31ac82b8cb082ff09bc135846f02fe2a342398459111e21ee62685810bde21ea447c46f08e6116444788ad0bde00c403280670c4219042e588e0915b372447788a1913e44d408789fc913f3724632488f91ce00c404c888f13e2249408780cf0762476458e488f940a043c282853f0a562eda430c10f23b105fe38a846f08e605fc22c882f006245842f783b110c2372461f8ca7191a3c5c595486190c23132438c541021e1412430ccb119263c5c598482f8036223a415c58504de13e4361847308b2218401885ef104f2b84379cdc915ad17be20b82e3844e17da08cc5ef0061007622c815f003a0b8c08c86f3104e215c417411988b20462171c2e304de060c237847308b220ac418c8e7106222b442bc10f0c821a9418a482b905600c4049889e85c711bc239845910c220ac04984a7118a0fdc0cd85bb114214a4351850282ff02ec04982e30061046657086410d4a0e1c544401d82be116408c801d10ae235c0bf8871239e19044658b4291af11645418acf0c821a941c3485788e6215c46b88c584de060c0188417094d215e237845910ae231441588ef124b30cc4f8810f12490b8e17184a700a60a72492c89904060c62477cdc91919215e22c885691971a948e248c591963724462417fa39e2d5a00ec119003a05fa436c10f0631212e57186fda40e2b72379d1cf16c517be00d884a8b03372461f4521880245c200ec01d155e11bc4d68521094e160423987050dfa17bc43686f30d331a642fa829c90db21b416c83d090db1c341e7821b053917be38691a5050603141568031053a03fc2f7482383aa249237ecaaf08410076253846f08e6060c137801d189234c200ec01d0da609bc0c184a702be11cc37e8417006223bc00d884b10462b5443648ef8e3222a438c88ee8dfb129c23784731a610076137838f0306129c386858108de11cc38286c90b861bf400e8c49882e21ee0188803803621ea00ec45908420074029882b053a0b8c3208bab09b2312237ec26f0306129c23784731a62105c018806100c649c440185610ac61bf40aa480380c601840ab8803105934c6210801d00a622644154ad5821e2b360eb8198914319042f28ad282ff05fc4508aaf8042007c14180c9030926b605f80bd050600ac0c248a18e0a37c445048a98a7e15042958bba914f14fc295892e914b043c28448a18232129c239842082ff046423784730e0a060c137871302fe20ac018889f894e014c44cc2db053905fe93584a68233057c23784730102126404c8093023205fc4158ad1113237f44384899a39e2d0a438d1cf1359215e5668dc9159d20ae1358181019d05fe42b882b1bfa227a08cc2950102057c0bf81191572209e8e78b4a90430adc8ed4521856a461c0e18025019d066e5578dc9156504660af870508b2060c1378031114e209c6e488a10d9a17dc38985cd114a226436d81191b9a21c208cc71911520464375417f852a02040af870510421b342fb871302fe066c290482d9e4a16c47a845219bfa20ba0cdc5f70402170c22c818300621904473417f84021adc36285c30d9a16040af870508b22184018818301f205fc290916105662b54320819a904302044168820936314144d7c6a7062920be8e789b6905b057c22c882d1bfa473c4d88dc9135d20b60af845904d60604067882f1bfa3724416482f9bfa20ba546c2b70d0d2086040858102be1c14410802b004a060c07c817f01fe458414182b31a622b545478dcd1341066e4cd8a8d03ae066a56ac71915ca355456a419b8336266a6b0c6d91501357e32086a50b8e0e1c5424d558db21b4c1aa8a809a631c4c36586ab1aa920860408d5f0e1a20844308031233e1b4c56a86f38de61c8256ac7191a7a34c2410c70d02be116438e8715104200c48cf86d31a7a2b8437588498c82171c56a4821904237344244d5f8e26) (ReplayFast.packedGroup 6 0x144200ec6330039274e3658707060a1b8c36449af909e09f200ec01d18a200744d749cf89da308a4d7c62b219e311a0cdc4031e8d00760cd801d0cb2195c28348378b8e03d450e4507890a03342838486803b18cc00e4317880610045ce401d9c6a0c5c00e862f106d213e2e98a82906f328c5708a71196220dc649401d8c5e066c18b8ca3003a31fc6588c93182613ac2a08d98862f18cc317884f135e273c38d85b90a520c5a41cc4010a050c5e41c8317194d273e427871b033616e42948ad7159613ac2818401153526be427819b003a1c6c24282dd135d20e622c8838909f18bc427499b87fa14fc7a348c584823042427c459118a3724646854110731bac34e8640906f1504103905c8a0f00bc13e431793fe29da146c1071231066e146819b0cae195432c8119062e141c5f389d915462902283c317051a066c32a8c3f13fe1964523431795720a360cd86570caa196422c8119051a0c5c4fb899b1316278c4e743178cae195432c83171422043c941810f0a0d0c5e569810f18be44d471a8c86851b11646e4819b0caa196432b811913fa20dc18b89fb0336196432b8839084a020c08784591bfa057c0cf8585035a038c1f886490906213c145828d09521fe476448378336196432b8119106e195c4e94837862e27ec0cd86570caa043c41b49fb833638444fd8e129c2b0c141d286e306c619241a64e138cae196451d4e118caa196453346f38dc60d8c1a6431788b2066c32a86f2833718bc0cd8317157235546264e0582fa161436186c70fd617dc24c81a4862f18bc18b4ca18a7e215e2958bbc905714bc2a28bb2862f0c5c4158827140920ae18b84591b9227f4413c17d03450c5e0cd831710ae209c650882b18b3081c436482b8c6629ba413c10f10563814294852f104e316242bc857062d0ba60878c3285ab0ba416a438184820e026fcc2070625353e1038d4e994318cc6504df1809e02926c5cab91aab291c61f89ff840e3ba24f1c2070806278c50185e90b8a18a44ff49e38bd21a8c4f185029a63081c5a04a65840e4a0c378850122e128d61f892248a0f28d453284030a0e13a45264837a506301a08cc837023130e6837858495472a8c61c485788b2215a618c305074a0e42608c6e510e52a8e1038083051928465088ad31546100c041849495ab043c31f49fb8b8e47ca0cdc62f0335278638d9220935f130c34d483189f2060c2c2469988b2372231fc9af0a0d066e22c86990e0e05fc0cd801d1862116431f8dc9106227845018c1118d2043c201910293c314a44138d3090633724502810f1c0a304420185088c7f066c00e8c3108b218fc38d91e11062043c4fd8def13c120c670290c718c518fe4188ad51a6218fc64548319942317c41889f695ab2b544248c8b10f6318a56acad513d921260878e0483371c1c0bf8459003a066c4248d8b15a62af45518d551bbf13a46ccc4030a05362e6e4864115761a746fc4d5f87d612fc2414d318a8214bc62c8dc918ad30c60be858509f20fc4137848303ee02540d24bdb89da1aa24bdc97b0a762f6a615c6210c69259e0eb81d312cd309e36c8b16983b075c44f4893912600c25b1d05f0a1d208e41189ba96a7032c1dd4b5187ee14425a3cc8d18ca415463c4ac9882a1442563c35f06952a1e29a9060950b06340d249e7805600b414180cd091127560649194932f0ad4450c1c30771223e63f84591861212e0af91ce9093212456f40c7a1922b7200ed09d003900a601480c6810b1b2c04248278e3616e231fc52b18c516061fb9218818f031c244431788b2209a00ec01d062e11644258581111e22844cb89d5141218fc32089df0cca1a7450086251416362c4e549d5910e19040b186a5238a2d2a4cbcdc91a62221c0b18b5c914311644508641190630bc34e86eb0a8a2f0a450c8a10c4a3072450cdc918f1223e18b884b111e28144f48b62911f007418b88a11095160622c862f132e37244478581168a27a44ea45818c5e265c22c8dc9111e27f422c8dc90b022d72447cc2713ce223c5a849979142265c5a389d913d3058c8e749979142281422c858116c522865a989e91856223e08790cc910f221c320484b803a0c5c447862f08b22b84313884a911f11640cd888f1b92357c5428ac702c6265a447ca871592266c2c0c1631b8d0c5e4508459062e314462692130c810c5e6cc801d1142160422c8317111e190434e86a50dd615148e289ca9b5714bc2a28bb6862f116465886411416170c35186a5021e0c5a6cccab908b222845728ae10c821a7454d8d8b8a8a1baa6c4c34f1acb070407c8186862f0c5c283820307ee17da44fc58f0b691606450801d08b2359444f85809acb2b844478c4c93c714bc4f14d558a5e2af2698cdc913f92b566e4864115aa27ea624c5410de130ce7a686ec95ab1a7483f48a1803a2b5431888a091df415463748a18e2e1c6422c8c33094e020462486f311de16046e488a098932b846268b91140a324c08781d7033d30ce22c83f718921bcc2c08dc913fa30cc63c4c4995c231341fb8c7f140a30ce08784eb0a0d30c6649905518d530764278c7a96af1bfc7314b4389d603d258ec3b1069d2b563659220955f2814626887b18d52a267d485b11ff1229e08781091201150e2a188a6924b14d42a58ba491cf320c6568be318e210bc2c79050911f)))) (q (q (ReplayFast.packedGroup 6 0x17348ab4029989200765e48c75003a15147a3401d97fe0ff45e4401b8cb6006c05d801d02fa141c2d3802908de162427383f710f21bc42818c50805311bc24f401d8cb6381442c401b817621e42b084870cb61b3400d862f15a2395c390859f031e1c1c7a8811907960f3c81f82671069006e36986cd0cb617cc7c0859f003a105c20780bb018e068c0d481750122439c00d86e70c16184426580c51105006e2f6859f0176158413a80651c9a00a4401801b10f20ddc404882c818f007436986cd0cb617cc7c080bb0ac22014063406584ea393401284fb00c909d601584fb11dd031e05d81ef0bda167c2b08417081e068c06381a902ea05e48a6809121ce48f4405882b00ca182c30884cb103a03160138275019d019636688ef0e6a07dc0328067018a1a1c310482b8dce23bc40ec81d1c9907be41588a90a9e25440f78c22900b068c8a681588da717cc05d801d081e30c40ba81790c9221cc40288790da5220e7298e4c90f320ac454892518a120ae43c882b193121e660d8c350a722e9a369cc3102ea05e432488730dca1b4c43c859f0ac21bac4734879986205d40bc864910e61b4c3758c989013042440445f3890e18bc39041198b3e2b4472b902a8053234c86788c8803b167c05d801d023200a42f988a90a9e308c2998bae8be7167c00e81190be6121c390865b0ba217dc12e824704be189c05d80290ac200b432a812f0346202c0af887910ff1bac43ec6d90daa2cb22f9c65b094e025c2f9487992c647bc4ad40298b3e007408c84870e42196c014802d0ba217dc12e82470caa393c64c465598620e940ba8623825a0d2a014c65b094e025c014884f1c9900a6014849e8be726bc06282751c99046605d85610cb604642e885f704ba097c0ae4119890e1c8405d865b018e127c32d84a7111e025c0148e4d11de189c37340c7a0ca13ea00ec0bb0cb6007424f40bb8be6104c2088419018e0bfc18f82150175031e2f984130e0e031c32a81190c45031e2f9887d0832104420980c705fe0c7c10a8e4d003621e444488851106117482a887e90fb13c443e817d0b1213045ec40c7823217cc20980c70c472b4454b84d709b22a42063c11915a2397431180c69cbb39742a585331581397654c85351525396e27690ac9cb3172c332863c954b13042d34a97954a134c54b45f38c6217ca72bcacb0b1e2b0a729c0c504f917ce72985110d861b1c72b85130a5204642f9831f0de22b9272bc5f70352013c05080bf135d394e31784870e42394c2b48512818f031c5724e538cb614440d186c320b6097c447914d04ba0552447c361111d394618583908a9f153c29a854b125d393e71f8e329c9b0c2c0188e4182f22a0a71fce3f0a7a15445d94e3f926214e44aa40bb8352068c8d68179017600c271ec5ad0b663ef271ccfbb0b6240fa185c30b061a00c2719cb130dd520d675e8fc5106a4012589c6d70db22c4a715c113220e077a08cc11909e221f40be8c878b12130428385a697b3104c1f2848291df1b34383830b0ba61b2208cc8ef190e1c1c08c8bd917f2320c32a914097b338ac5ec8e3117e611746388c6f240e18946334e31a3de38b60af81a29c571c1c32a8c191962117482a8c70823304648524e038c62320a643ca050de1316626b84d317c1281629a854b177927c602d914a931714a428948ef992631d408c87071126326432a8c97214a2ffc22e92071315195632a817e87031b941c048939c2e3172439c3a5060a0d5443983610259223e1d289af055a0f4208cc1190982147c2d285078192072c859411986220462243c6cd0cb6488208cc89310fa04644f08459111e278408c88930a0e21f422c848720aa320c5438b1a890f21f44f0845918de481c243865b082628142fb82031682189c596450790fa1164283888f8c4a223c9038c7b20aa319a447c8ef1901141e283888e9127278443e811913e2141c22c88930c4a325c9038c90912732648ee8b208a0f224c2834a058d86421a449c4130cb600a46188179135e033413a848907e2224a4f8c87d0c62223a4c5c6251921223e36687070e421c4c32d848690f71b8c18283910c9205d40bc8e02892b15742894119911e046424a8c4d13e2281443d898a940b125408c888f189a328c103886d140927c652e89f118b2321a711c081034d293628086f0911f209c447487b90f62932557c393249504666498119092a2aba70cc2c30d21046644781190cb6381263bc20722651cd6383803106161cd2607c2870631125644784f1092a14441fb8ca324a629c224ac9e1111e21f4278845918ee12545eccbd909ae304a5eccc0f09a62f6263bc4f1210d2c6629a8c6a94ab295463b8d3116311da63b485129c2f1b5c37649e19c6a27820ccc1d50331278631989e097f71964910449597f627c424a8a5c9c2334c459749e193c238446494e13a4a629ba708ccb11d122f724f0c63313c1380e1aa887306d204b26ccc20714ed317e1038aa291272b244494a83a1360e424f0ca8313c20074243c48707ca0fc428849e18d322782608ce030a212d1e36b8c5493c300745a386570d9e27825a3ca8308b218bc5a34b518daa1b5c6334ad383ae0f1a551cb510bd10676082819c950718bc34c8ca7003a13c43b4850e892b020c5a884949423080c77449fb8dca1cd24fbc5290a1d278e27889d980a6) (ReplayFast.packedGroup 6 0x6c0be8a83215e009c067846f0b36216234cc401174114d639a8c5281eb171c07a437b89d6273a17dc6650c79006e17d801b191a26bc17d801b0dde319217dc37b05de0bfc17d8535159e37e452e453586f61b1c29a89f7135e0bec1bd83051c6514d629a8b03135e0bec1bd830511061a6451f8a1d14a61b6427588368d33222434c4535935e171c17d837b060a0bfc1778a7d155a1b64441915115890bee1bd86c705f627dc29a42fb85f60dec18282ff135e14d42a0865595662c2c6988a408a6b0dec18289af05f6418459843cb85de37e217dc3cb135e171c1bd83050d8e0bec62f86550a6a152c51542fb935e0dec18282ff05f639746a943cb879626bc1bd830513fe2a8c32a43cb935e0dec18282ff05f62aa453283ca9107220c1bdcb1906f6224a58cc2fb06f632624d6c40d0a210dee1bd89af16322c0a1bdc9af1606152c29a89ad06f628ac294820716eb2a548b84b058f9e1e02581c6f1135d26b64d685f305f639724d6c9af0be626b257bc35f21052aa629a8d3d15552a8e29a854114792a5e10383130d4a2a8a51dcae5147629da54ac3f70a252a4608e8f549423083c10e8030924b2cc46988ae08cab4184512437b86f631244d7437b86f626bc00d8c4d1b16449c32a8a1086f726bc1bd8c49124929966a9906114ca2892492ca4715222ae4103892520b92a466178a9102be47bc6124a918fd60c7a508cb1120e2254a1bdc9af189205f43f58a47189a0dec5888a11150f27fc55c437b989a05f4191837b082d26be17d801b135e329a53dc3771c1928ee6988b34935f0bec4d78a7691071b1c44149af85f632c417d89af145b27fc57248858cae129a32ac2ff224e221432a40bb85fe02ea508c3590fbd26be17d8cb11422434232ac3570c9219524cdd17d09bd258e7088ade91a71ef43a148c781ca1a3c15290e89113081c8b8850106311cd66ef8bf68dbb100c2008b9e86bb0d7418e42fb8dba0bec00d8c8c8dbb0bec64982fb0dba385439a89630dbb209c17d86dd18ea2ffc22e8dc88dbb0bec4cd86dc910b00ac72046dd8e0e05fc5c58a630dba372239aca63164234c456846dd95a2325c10388c88d53025c0d446999a622c121bdc5070d310bee4448e150036063c1bf82fb0e6a209c1df8c6518f2328c56b8b2b09da163c17886dd193e42b48f786e112ea28b44638c3e85f70bec4448e15104e0dec46986a918fe31ac59884cb12f91c963168c7a8d53171c354872509da217c4ff8a248e4b29446988b168d53295c6988b1a86f738541bf83bf031e0dec63f8c6b189a47bc2c7925114590dee38c83bf031e171c35484050e4a04d41bd83d9057e26bc8bb815f145a22145284a2d8a5644d42da8751035a038c6a549af984a200c58847258e4a13ac8de895d123a217e17885fe8e4b30945888e5b12a51aa62e384050b1e27fc528440598aa2c6c61783fb85e21b7c39242fb911238544d78ac315020bec7188aca85f72b0c36f8ae10b8e218c42f856d02fa220c27386c709e22a0c55c81e90a56140c6e486a908060fec20282fb0c7a1ca425b87c108c526be444896385fe0dbc18e47359112385400d90b906de1cd44b1817d0b3e31e46328b2b23ee25d24b1d14d025e00ac4a3c30d1505234e46386b9110d223e2c785229113209c00d8889111e31e46038ca323da3192447c889104e223c4cd88d312c523be2008bec91a723bc46989470c6632ba4a3c45d20aa27fc56148ef91de1b2c554894717e6304c51d820723de2d048b8815f16060fdc18286e3092a13ea4cdc2ff2255251e5f989470b1e42f24b1c88f104e22a63198c80911f2224413888f11de22a44b184d71552081c14448a9904e223c4548a56911f222441388ef217222244138955111e258e51d88d394e247b4528488f8d1a223c0af88d31035255626b8bf891df2dd45c18b8723da2e42473c1091361234e1c9916a91931164161828f010245c41fb84a09153232456548899112006c41381a302be31948f78c78911322240d1815f104e22a485c88d3159647bc56148d3919247bc4ff8c6a919327fc63f48898346057c383817f104e22a44478888915329448f78a56911f223c19881db12ca47bc4ae488f990247bc6374889970e47bc5c148878aba143a442c2071c460a3a0bfc65702fd1a6634c8586910705f46438f4e90e705f420b85070b0e1a9e24d81a48aef15dc3538312906b081c18986a50bcd18f62e3863c905b130c51a8488905705f48db481d8c661982405caf7145a34c454a480988023d1a402c6610e25200e17884ed0bfd13ee3838a83005600bc27d919e8e6b0bfc1b788028d3f1a7c5d2853712591b4e3698bb30a6224c200dc82700351cbe55285888be71cbc18e40c581fa04ba05dc359063900a61b8831c803b1304242401b8c62006c17f90970c6217cc05d8029186e00a4318801c805302ec39a863100522fe46418bc307fa152c06240298c6220144cd8029183120160148be290071fac18d473597da134c5d846d38a5a151c4aa469f8a6615344a444cb89da163c8564417a23a0e421e7c6651c310f2e53d8a87155509d638783d8818f0ddc0ae40c58d3e140a00ec01d1931006e00d80c5018d0466084893a818f02ec62881a302be031c5fb8bc107fa428462940c79b8e306422e8cb0818b02ec43c86f08123117444340658d9a)) (q (ReplayFast.packedGroup 6 0x80613f827b0402192a6a5c0f911a135261ee84470a02101a69ec647151934667f2832b20190cce17c833299e70e5c1e14cbd82be46c2292c365069513be07884ef0a49321e323848282c7058c8f74c5f81b607748d1806c82b70ddc0ad4c538d8a1adc1a84c499cf6180474d4057807a015a616c2a519792fde09b8bf69853026c6c84c218e3e16fa5ecc65b20b51ff60e587fc8ae7035c2b944a58ca2129246fc0d511bd29563838a5486d31b8c38b836917b108c602e82308ce701fc3394c1380b644f21cfc1b1073d303e2558d5a97ef06bc53747e988a600ec0364005827a33cc226908d0fd2005c0028d9c8097012c85d43c7981e0f1a1bac97b06e92f662af870097830c0c18e4bbf8ab6143a282c1070a092e9602881a0973f0324065868696ef049c1a84b7581ce02825b5cc7117c614b46284b69a20a1ce25a1c52f1779187630e86c89633072c1dc48c988322322585c4f109ea0632581ca1d00612bc6184818c947728ec5ca4adf806205e47284acf8452286a32ac6550a5e15145b54ac5a4be398c9318e2e957b104c2534ab38b623b9a20bc1cb072105ee0bd8416955b0ab413d4aa99f9e3bf41438ff69547070409648e580822392543c2ff063929f60e080f9025529e61f2803094e3033413d4a6594ca3c9471b813d1e2529be078812094cb297472581431eb5297609b81391cd52956017802b0e0a063488980cb02cf059c03841f18a22144c35c86c709ea417c2ad81f114a70d443a7834c8e6b02f439a4a49857a1a2a0b9c1730345290628e919894772d9c1ca8b34945b11cc24f4a259fe2398a0bbc1770b0928760bc81a28fcf3db474f8ff71fca1f9c7d94a1b92f60c7250cc03700d927de68281548a9f153c71f49cf86a226be07e86c892fb19ec13d497b86020c0c01848c9882223224a4c307061200c2497c58f184924962cf88890b4d2326905831f060200c2444c177034521ce04d84a2907340347fb83c11f651a7e1ca89208a87150c34f482792ca202e2c7895c8be72f842698c168a631b8c184834c882f13e42c243b796a21bb21d3c3a71a910d7632987030b4502ee1ae80bb0a8e14b44ae435d984a254c29d8bb081772ef4298893c804f009c2948873004e02ec49280270a52105c05d85f3060a0d744058adf0a260fdc709435d86ba0d6c4bd8c688177009c20b88390176209c1db4839804e14a420b8839101629da413c9ff104d20e641c8417145a252401348398176105a2f9c0270be6232441c8cb08be7009c20b85f3125e2224523852f14a1258e70b8c24925f009c20b892f14ee2526294880a925f105c01388c9145a17ce1ad887b0be5232601385291016105a2f9c529003617cc1ad84fa8be71c5c89d43b7876e28c220bc0270be6105c464892597ba14e463548c98a52224e2c08512904f2a6c29c8ac2882f17cc20b8893104e29c42e38a47142e289452b86d91685224e20b85f3004e2494444ca870a8a27fc54d487b90f622242a285511291222643d8bb10a9224ba43dc52f0a722ec241ccdab175614e4610465596d214e45bb45f3882e20e42f986549073009c294801b0e0e20e404244fb90f613ec441c5470a622ef243dcc2312a214ec5d744fb927614b44ad4417804e14a417f801b0b7613ec20b817d0b5203346f4831e90e7006c392c71f0b811a668a681a2804f1bc401345fb82fa1622283c2870bf5009e3928cb1004e1c94283869915ca36645ba48398e1e170241bc68f0b3120762c485a89017006c404c71724391c9600d87170d321702377c0bf017a0eea34cc027003615642838cb1003615642f9465592c629ba2ffc23d06a117ce5168a768a6b123468c452187c610fa283c2ff0be513ae1d2880c880b0dac70640278de2009a1fdca1106350f2e2018698804f009c1e5830505fe28ea1e5c40507960c1417f865507f6141c2758a548a0f1c9400d43fb860a0bfc1fd44eb89d6141a1fdcabd09d2141a1e5c01b060a0bfc17785350e4a0fec2ff83cb0ddd0fee2e38acb0a4229241fd8a1a8a43081c290820716822bc2392c707010a1b1c0be86a70b111bbe27585c71e8e1004515885f143117fe27585c710122a4c2ff8a788c071994301453585fe2a1c5234527a2fa138a283c5030802202a013c027080a3144413853503363062202c01b0e0e20740424027804e101227dc1750a0d10166388c5109d220e45f143a986de0f52013c01b004e0ea470a84fb080a31346358b3117ba25f427586df023a149c217862d195110161d4870702fe101227dc7170abe1702202c6ef0e4a1b84202921b09f51c9600d8725243620dc5de893d10ce2a6a377c01b1aaa20dc55c43a9804e0ea4626880917b9101690d8be087531c1c0bf8027080a0ea44048be0880b0ea490d84050dc213ee17d8bd6880b0ea42b686cb09f6057c90d8a31243613ac5b785791192080c103831f15350ea6383817f189e0ea437082fb188d0ea62b686cb09f6057c5238b7d184a13b42bc88c90406081c55c83730635009e383817f080a009c63f83a90dde486c5df48378e2e0dbc870831a8e6b03042d447258e2e157c88846ef85f61c921d4cc2d05f618b4614402782fa0e441d383a9004d1016383817f080a21ec1c983af0762009c5c38a5722d63202202c01b0e0e02144398c7f0b8e006c383808510e610148958aca804f) (q (ReplayFast.packedGroup 6 0x1b4004843497673eec76490b91d82071c76782a71d8a038c5d98e0f089a12b439886011db642e47608ec501c60704761807d03563eec764805d038e3b3c15381c91db22ecc707844d0f1e1a3406580c921652ece7dd8ec900ba42e47608ec501c612b40e08ec300fa06ac0e38ecf054e45b48d38bb3029e42bc1918e5e9a8311146a04bb3a1723b0476281c91db216c476b85bb089614545d950b9895a3eec764805d03563b1407190b90a3a3b640e581c51d9e3b0c8ae82a7065601f48b68c13234e04d409e8e0f215f3eec76480bd22f642ba85dc2671cd942e676284ad01c6001484b4ff99ff2383a859c5f90d1142be3f98ec6a15b04f476250a784b23b1a852c1c71d8a04f476050a1a33e0a0a84dcfbb1d9206ac0e481cb1d823b3c428c8511d89426606e9096866b0cd476750979e16383a849c3ed0a2141fe09e9071849e383a830c2a520c109261248ecca0df343c768506b838e04ca832c4ab07be1192830c24d1d95093e1278ecc84773b2c1318ecc824b06ec02d832b024a45b48c891a7002a08ea092c00f00220492438c68f10e126be07d89aea0bb3b548848ed291730f2445c50038a3a400a3c7c4af0f1d416e0e5881d8c8e207282bc6370505096e12d8ec68d2f17e434b8688a09f018407580cea09b06c41518116a09712b425584b11da63b5476d90478c1a442281bc2a1095a017c07280c10992130c76c8ed500fe3b140d985b1022e45b43e29169206e11142258ed11dae3f6c0f65037895a137c6aa916f0a3a14540f68ec1200b053c76b500382663b027ffc0df00dd3ff67658ff984c23b3219cc3391d9915ee260857a866b0cd47664ff380ba1d6433781d9003211aa7f8d1471d853fbe7ea8fc29fdb180425d9169234e10d47f5c01900853f6e0a98ecc9faf424c11c4fd581ca0aa4226888a9f930a8402e866f23a643a40f487d7050a19c489f90a90c6e0e245414fc39c1e096e12d8ecc9ad3000c0088d689f7f3b2c15280e5089a222c7decec91f7709447664fb9838e3eb60988ecd1f5705340a88e0f089e3b5a7aacec5035a45347614f0b84ce3b3259cc0e509621a3c2718b3905913ace30591b496bf023c0d44a0d888a113475945c98b9247924c3cb8f16be0e54596498596562e341ca8b5c8d3f247434f892882833ecc73181411ea9051e0a0814702923c2a482c0db2339240e146895291e723cc481898702122612481c105020e2832479c90511e6043c4814fa98926123476a4cdd81be33747184aa182122a827d3c15119a13e8e25685b308961392211c0510d9a1b3c1f284229c6312347184f9d81be115c272872b00d93ca68be84e09c17014479449d787ca10824ccc0170865229e47d89d702122662146c8a7051a26825a7c0ff03092d2e5888b4b072a2df243acb4f162e0e545c1416b81ee1d1c3a18749228607343bf88751c1605aa7cdc0211ecb00bc2104f0f8b96472a6c2c15d1b0a055a408c8111e1d3b9e7d6813d1ec93b8e7718ee69f23064c0ef430f805e00b41874f8f88263ccc5ec4f8b805a13dc743c5891d0e160a7c4c26f1ca300c40c18e5085c7197420c82e285ef174c1098bd882070bdc08183149f0b06cc3a94f838d9a1abc35586cb0c6a09343104f81852645ca6c7c44d1b1d3df6238864a9ef311346ff43138d4a0c4a7b1c17d1861244690985e48a9315244884f61849a0f4a7aec26507b1372e15482a11b953d6e0f58f59854208d27a9c25d19a1108e24c84229b6303646aa848f1b613d3625684329e93090c13447e981be1fa2796c6cb0d9e21e2794c6cd0d9e32e2791c917040e25ca4cfc9dd0212267a78fcac10212256a4bbc97702122b6a6a4c0451a91209e413896c86ab2a8c1aa457b87e215ec2444f1b869a0d440e389cf02593c06209850c90b311dc42c4417838a105a4fdc94913f50bd617a831495d30f041518ae89c5703c40d78e2a96eb01245ba4ef182ce0f940384edf89923bc22e4cf1b1e023b7a1fcc287003200243c591830e6615cc10585c907f2179233bc6771b4d3c6e0cb8ede911712ec4454f198362038c3ac4f17856e0a0a773cee71da53c3e76b8f1b03263c92773cf2303263c6276fcee703223b7a780c1951f093bc615e86868f371dfc3cd4eeda4ca052409e8f6c9dd7467c13d4ee5898215fc9154edd8ada165a75dc4c124553ade8cf90a89d6b1c7c1eb4ead8546445a749c3e1096610d2747c03500d93a3636c86d715dd39e600f8e789d1300b400f86510c9e107a743c1c503093a160e481309cf300b420f4e6f805e00b41878cb699f706bc7368cfb023d39b609b8ecc9cd317e40f582349cc31ebc3a649ef8ca602124dec9ef11f6076c4de4e3d8e2e1702689c0e31a2538e671e8e38954703e45514e5f826204bc05e8e5d803e01e272dcdbd086a004e0098e53803219ba727ce4f171624a40ea89be9c9f393c4fa81d312d9393e0ed81d7120135162258d449c9b12f433a4e41a47a09a271fc4770b1138ce1d3873b07a538c625584e09c47014c1154e1589821202709c7030ca217ba708c21f1b55381623f858286c30d841e84df986ae43126d5c3571ab936760298a789b33018c72880f9006108de07282369b2301648924d8b950e42a25b4c03701e6064406d816d16d201b2537c1bd0a2e29ba6adc4b92489355625983e10865354e07981ad02d9) (ReplayFast.packedGroup 6 0x490c76343c980223b4c25d814d1d8206d4054807d1f763b2430089a6873f0534760807d00b60e7c76240118c3200443098ec88023053476082ad029a3b0430a832b1d9e0ad419181211d9a004476583c90775004601686810152426482586190bf20534760861506563b3c1918edb0c8a3f24008807d077e3fc2322c68f1db5004684c8fc9059a004493987988c3300b421f4615805a10fc30a84c51db2053476084a9037a42e405484bf1daa01fc02d91d321fa17e430982391d911856016908e8c1f01bc003823285af3b04156c1af1d8909261958232829b05341248291856e3b6a124c14d04920ab4765424984923b24159814c84b7426430087f904b5092625890990492017407c8ec300fa02a48b6814d019a00b4090908f1da618047f689a706463eb2124c0f904923b0a0a6c0fd01f600b46788cef0c1e0534769908b088506e676a85f9221105360dc8edb004a048430780cf01a2053476786191d9203e476180a90c0212ec33841b981fa03ec6788cef0e5206e432286c88373183c30a86890d1a048407c814d1d9e1ca43238ed5004a033c0688ec3015203bc1a383bd07760dfc1df82d71d960b343cb910503720a4230accef19e203ec07e87290c8e3b542fc86150d163b4a394c60f029a3b3c07e80fb19e233bc7598a488d170094090860f019e03440a68ecf0c323b2407c8ec3015212cc338c24900fa269c72d83231f71187619b8ecc8c1f42e40a68ecf0c1e3b3419b8f548c1f12a430c8ec900ba03e4761807d0152007c3da91d322da1d643ba90fd22d2076426e8edb0c1e12fc76986011fd612a406084350fca112c707900500f1183e07c8ec300fa02a425486191d9201743da87750eb2076426e8edb22da45a4060814d1d9e03bc00f802b1daa183c141837f03723b642628ed30c020f848c984351c1e3ee409380788c1f3b5476d84a900fa02a402e875903b245b48b491d30fae18dc451860f0ae23b642628ed30c020f84338843509aa1192307c4a9005a007c235846707be122c20f8ed089bb12a4077802b098e13242618ed31db23b542b881b907c2183a0a6c6191d92017407c8ec300fa03ec054802b072606dc0a690b90c3a12a426384c909861d647698ed91daa07642b883e109ba11aa30ec14d217203e476181b707261864764807d01fa03ec054802b024233c4677868b0bf21854769861d0e5218dc3238ed91daa12e42b88ff28e53207430e468b829a03e41c980fb00561a2c76a86470c391a2e016814d0fc248dc76990b901f23b0c03e80a9036e1864764805d0e521d640ec83e10d16048431b8d7908d51f860a690b901f23b0c03e80a9036e1864764805d005a03ec07e87290eb207641c9802b1db22e1476a85710c3a18dc23583e10fc12e16323883d8b0a12223f0d2371da51ca691b861f895a3b4a0a6d0b90299137631b861c829b3b6c394814c896f394c21c414d81f23b0c03e80a9036e1864764805d096e474c3eb802d029a3b6426e8601087e3b4a26ec0a91c9a18dc30f414d896e00b46998ed31d9a1864764860100ba03e4761807d015206dc8b691a122d213747428135029a3eac8578e0e89bb1864764860101f23b0c03e80a9036e137225bc4bb096e4172394cedb0c323b2402e80f90c3e12c431b85f91db63b0c0db807d0152474c3eb86748c3f03e41c980fb005618761c882828c330ce407e80fb005633c467782430c3a3b4c30c861f0d9118766778cf101fa03ec0158243015e093e76d824f1c1e185e1268fbe8c1f11ac1bf9056849306b476240a9853e185c76d802b015209243078242866b047c83f8ec4849302a41248ecb05460cd230bd06101510b7e0dc8ed48163113484b40af8c2e1872054c29f004a00ac0908ec905520a8476d8ecb0152033c057827d05a24552057cec9054e3b3c057838d01520aa476d812101620a4676c80b7a0b613e42d440b19d920aa476d86471daa18dc1538ecf015e0e34761837f016e03bc016857103721ddc0ec846b07c21a0476940af9d920a847658121053e02a41538ecf004a033c01590a905be381a054cec905423b2c1538ecf05523b6c054829f01de00ac0908cf119de132476c80af077a0ee4141832306123b141df83c90c8a16c44e7834719f63b02057c2a91db6130c76a84c71da60f842648ed9004a0a8476582a71d9e02dc05880af01de00b400f837f06160e34761857103721dcc3bb81d908d618dc1488ec703d61ca401c8ff88f1f06cc762476d83661e3a3b2c0db029201b2090d09702422ecc76980cb08a641ba090c12109563b545d987c31da504860d590b31d8a20f470787651d9e071c0e181cb1d82457476c8d7d1fb63b5c28b81210eda1f845c24fdb907a383c7ed883d1c1e2ecc76980cb017a42926becd7d21723eec76481ab017a04d4736917b04c23b1c3fc8eca8ecb42e4859883d1c1e35f47628bb31da63eec764805d0356032c05e82a70f6a1dfc3b28ec103923b642d88ffd03ca04d4852d08f2137008c03c4ffd87823ff23b2cfbb1d9242e46be81ab054e1d926becbb31da6032c03f8ed507d6423a41ecec521723eec764909b00fa000c0078ec30382070c7608ecf027a20f46be509b9d8a42e48598fbb1d9206ac84d90f71db20a9c15085b11d9e4294919873d0efe0f0c0f250b981be425a859c5f917663b4c0658440a15f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4cc0968135064603447858e0f00c63b241538d63214d018e0088121067204ca003c0631da6053400384c50f1e3b62003c14d05ae02c40318ed300ce08ec7dd8ec905423c2c7078011024204cc19181b90e6e44b41198239000e17e48848ced019e3b5476882b702e23b6a0dcc0631da63c2c707816920dd053605880631da608ec7dd8ec905423c2c7079099029a3b4401d84531b2235a403f81b8829b018c76983e300c63b4c84780b100c63b4c11d8fbb1d92426426384bf1db63b54347807f087e17e40a68fc91d9d05a601d84531ffd0536058823b1f763b241508f0b1c1e426402c8011024219bc4d3800706460cac897814d1d8102c605884af1db102c60318ed31a3e02c476840b78c1a4602058cf0b1c1e00ec05a80631da608ec7dd8ec90956114c7ff8ed50e6e02dc8844063884e08ec7dd8ec905423c2c707909902423f54058844d095a3b6c39885f9056e033c0318ec105221fdc02c811722da36440b48737234e001c919811d04650a460dd8ecf19e233bc0de8ed91a6e098634a869284b70a14164424f889a3ffa0b8c4531f5233741ef8fff0cca1cdc3de8464829b04d40954125854a45b2080c4ad088a335a058ced31d9202c476381011db63f5484b40b18542017c85c84a9002204847f78edb0986132476a8ed900fe0f84058878f23a6045c8b690fd0e6e45a421990030646183c7e141018542130c76a84c91db202c403f90b9095240dc70780390f1e364205bc2a1213201642fc8d69022e12c43068eda815f173c2fb40a9a30e3b0a009c1b1002500961f18680803306cc8c7401387820792008c0111da612b401280131db605c485c801900223b4c0a68ec1015203bc76281af000a0c9485d8e0e8027004476980af1d92180485c8019029a3b0405482ad0025009600c80af1d920044769814d1d8202a485c82b71db6180409282b51d9d006685c814d1d820ab41488ecf056a093c0a68ec1004a047419182911d9e0044769805b015245b48d080b7015e3b2400c8ec3029a3b0402d80a9005619bc0f5838d227e451c763917f050a0efc8758eca816f10bc9199096804b0a44767814d1d8202dc76c80a901de0094080825b1db605c42648d471826098476286971cda099c076429180223b4c0a68ec1015e3b2402d80a90656040412d8edb02e245b48d091a704c210bc3f9860f1f863b1a130c0a9015e269c764425b820202bc76480111da602a430089a7049f02dc76c80191d860094090807f1daa13042bf8735019d040605b8ed900323b0c09080cd020201fc76a811b8afe16a2080c0af1d920534760805b015245b48d3829100223b4c0548601047102be15980191d86040407f814d1d8202a4077802b19e233bc85c811b049e3b6c057817104860c8c1569190849f094c70780110c2e3b4a08dc0111da6093c0a68ec104b6046c08e90b900b602a407781710f6a423419a425ba0e20044769814d1d8242e405480ef00560984156825a84c30044769844d016e3b6400c8ec3005a048403f80031daa01b4260857f09021d042d0848b0f9e16ac26f425b80b6304c3ac922d06461eec00482430bf21f9205bcfbd1d8a02dc76580111da6098476d8601029a3b040548ecd05be036c12d42df837a14740094261816e3b2c158817104c23b120b8c0191d8600b4015807f02e23b52130c0b71d9642e40a68ec1037a0044769851d015203bc192813d1cda096e1308e0e816f02dc84b42558c8e3c5a05bd099029a3b040de80111da6147400c8ec3015200b401580130c023b6c05b807f1daa0adc0b8c4c30c8e0a0c0c18488816f053476080a9037a0044769851d01de42b419240139b7a004c21c401980223b4c0a68ec100b602a403e81b51f763b2400c8ecb016e42642fc81711db2147425c87590f7612da0b8c0111da612b412d8ecf00323b2c12a80250242426416f80cf029a3b040da807d00b602a407791ff220a0e7c19183bd06fe0f240b8439f80fa3eec764814d1d8206d400c8ecb213202dc2fc80a9134d096e00c8ecb1f763b240a68ec10656096a00cc0191db63eec764814d1d8206d403e80111da602a40778121056242e416f904f1c1e3b1409e84ad1d9a29046098ed906460cac45c8ece85bf006476d814d1d8206d403e80111da6016c05484a9098613243ac8ed51db21eec16f40b780323b6c0a68ec1036a01f40088ed300b602a4765909908d61d643dd80b70986132476a8ed905bf0f8428e80b1086502de0a68ec10242057c00c8edb1d9609541cf83231f763b241958ecf016e3b6401280cf213206d4054807d00b611ac8ff910501de048491883bd0c8e0dfc16f40b7804a033c05b923088d7095400c8edb00223b4c0128121095212cc0678ed50c8e48c21cfc0111da612b4765825b1d9e426400c8edb029a3b040da807d00223b4c05480ef004a464428e8ed91a8e0cbe78580ec84b7095484c80191db63eec764814d1d8206d403e80111da6016c05480250056048412d91ff065e0e7c8828bf50a3a0dfc76c84dd0506033c31b86471daa0f8423583c98ada1cd212dc0110c3d09561488019a172004476984bb1f763b24300814d1d8206d403e805b0152474c3ac90fd0f760f2412a8ecb04b6010c7078019000e10e408e912e84ab05347608fbb1d923b340088ed3097606d4054807d00b6474c87e860104aa) (ReplayFast.packedGroup 6 0x13e627c84f700613006258868f09c92fbe2178ee287f304e41fc47f5908643cc1a642498986321a0ddc1bb06561fd41244be580fa2fba00cc4ab01c600646674b9b83860e2c5a749b797362f942008c00922f245c4db4cef8b1e2ef2676c9e11a153376561852f157121c6258887099af1c7c1e940c3969e19dc0618c0f12f5331e01b80db028601aa65cc25f064128fe2a78bc70a6e24ea004d02d1f9e407c0048fe48f1f1e3c51f4c2d8d8e13cc27a8a11063d306e2a7895b1776153462d4c118a2a145c7b94b47894608bc24f4ab78d161882481c573228a45d22a0c9f50a82277a2e6c5cd05ad04fe09f8e24851b0a3448189df020a2ae24dfc67f1b4d26ae19a82b91089267e02985f519710836106821900611e6e07082c70f36079248bc9ab137d23fe47f899f020e041455b48ff92a223fc087891693570e544d54a6185e6478a4fdcb4f05d60612493c1eb0412092247ec969124e075c47e488f8d761acc36086c721411a0607d906a8cef03fc0c544278a52148a054c5c71821019e3e1908f019a10fc340855d0ab614a436286bb0d821b1c367842713f6019c32586770ca602a477583050a46223c5e390531929223e53084ed0dbe223a530cbbb09b231b2291cdef184e1baa033c9fb0ab6157409a8523208a3174363806721aa1b6458b8bbd12922b242698bf28c2f1b3c6a645239962185c0338c7109da14a4213858f0a461b1c36f89491592298236fc6df166929868f68c1893f7423c3e184c51a1615746418b4721a90e8609389fa84b706b412d41bf837e0e8234cc79714c10a9e0d6869884930a9c1244c1381c63e8a607c4731f1508de2588236804f17840134be98966495a5ecc48d20c91af635786bc8c3b1c0c30e4bb3895a35025d3c37123f92e1632b849e93df1c0c4f74b6f81a63a3a537c4c31a7904ee09d8a6e96d314546ad4b5f8322354a33bc64d0ced01860e090ec8097018402549cf8612273a463c4b1118d2ce606b9152963b156c3924a5d8952303a471c01f198d21ee09d8a5c89f721ec27d485d87c6424a3ccc7c309450d2632584c710b9096e06a8f90845b00b409741d1805a04bc1a083491ad5010e02d81bb23a5002602180091df9010e0f58043225a1cdc01f824f1d3e08241328ff6801307ac02187930f7618040809017234e1e641548203045a0744812849900123fdc13480e50d1e096c5ba41d183d6010c3c987bb0c02040480b805111c6469c3cc87cf055212ec1f09193163a3a7c7fb80e701ca30b459c866f03a23eca471c1eb00861e4c3dd860100f601fc4718efd204a189c080901715e301441f28499083d00263009243225a1cdc58e8009049e2bc258ec60124861e4c3dd87e515e3099474f43a185560e821e6c3cd0e252a962bf9084908b1ae44224a0d954a112c5064aa59f3e114422b8eb08d7b1adc36286bd0c3129ce375869d242d1a46160866d0d210cce1ca833294c3245400d4a498d9a47c2520c5590a1d28f609683690265244e489850e8d0f1324343494b8b9a2f6248ac65f244124163669274918313a428243338dbe047419948b98cbe37b2453c6cf20e521ce20d842110a30144251481d995a32cc3328cb08fef3b9c74b43f980f601640698f06841307ac02e8287007e01ec3c583f923061ccc3938431020608222ecc5d50bb20a0a3f9c64b0da70adc34445438a861b4c5d3894b0a76306a3f0c30f1ad5052e08e814a827b3e947af813d1cf51f5e13482b904851f4618d86bb0e011e5e3289220815f193c057478f946214fc2998a3c8e6301042038e61010d1b7636e8bad07fe2fa21dec5a902fa0ef2002c4ad00091ca60d781de8de7051467b469982862da21d4c71907511a5e7a18f351e2638dc7928e771e5d1a4e01a803f008239ca345cd6b211d19ee453867b020e043c48a467b929e041455844338e3e488205ac36d063502ae2a987d10faa447c3be8433016a02ac0ef4679872a2dba338c1451a26441c67b4645896a459230fc3710a1e1b1c27984f507f5187632985ee829704140a546199ad610fa30bcc990aba25b230ac71b091116767278fb282ef16740bb460f8ca23a5226ec02f04f60a0415b8460896f0dc419044898e064462235c129060a2c721e4c67b0cf10d5e32f829c848b0bf46d58357048a0f4a1cfca7314c2135c51c437f8e1e0f4a19cc30515e10cd635c86c7069d0cbe38f83d4864b420c31a42df8e323d8437941419dda0502148c30505210b5e32e85f685671d7c08942ad8d320552148cf4f0bf6105c552423b8396169a118c2790061088e111831e8373197c439412581c204920b8c19715d105360e181a08243038c6ac40b18cbe129a056c05114f102a63288da680c712648d64007800e3ef2008d18716be44fa003cecd000e0a841318eca800f412c7de812100c63b047858e0f0022053476381710e7a1dfc00383bf1d8a06bc48288c1031e01f405440079e16383c0a68ec703d6001c068812102e21cdc8968233064602c411a80631d8202b48a38231036a3b0a0b8c14d1d8e3c2c707803900c63b0400380d1215a01aa0a6c25d1d9902b60318ec1000e03447858e0f00fa02b47618e81221904867de80631d823b3c0dd800701a23c2c4288e0e8163018c7608f0b215a383a031c063065e001a031c011024204cc031861d1d9d018e00380110242)) (q (ReplayFast.packedGroup 6 0x3b5e35d831c9cd737e41b7871907b20f5412c87df226e072c2df4b5796ae39aa75bc9710c0625ba720c55b1a890c7e18f85129c4b3e3c20982f7044e333a297cc3f0a5e319216ac2d50d35351632d84131e02213c76b4c278352025484e8bbf0ab6487a34ec69d0639300632d840f14592f9e1018f8e975723a453c81b8971331045f38cc317552c961a9902c96470b7432c87be962b14dc43f4acf81c627da10ac21f04291efe14e87bf1c8105ce0978173026126ee69685be92cf2c9c5918b250c062c52411c9bb12ce208c5c4469d8d8e1a72014c35b005126b60728c008dbf1b5c36f48c981c62b3a396c0e30e59001606d8004842b232410a41c383863892447c389111d1a0619f868086c713cc4d642df86c60b7a438c4c920b506de152887082d706dc0b54bfb81c24132090c1b302412f068808eb691170aa44454acf895a3512396c1b30e59180e36d860293db2b3c19049bb937623e40ed89ec96db1c6c5fd404b86d641e40254b4d84b235a259fcbc1025d229e32c88a69133197c0498898859f0b3c14e4aeb9ab20b3e1678282927f10041ff893e8a6f189c29b46eb88020ffc59f4551812e01522a5c54b15d514de29b82fd0dca0d641208337069914de7468551184e2d3429b804b0dd52d3685a86eb8dd6152e29c8545184914de61386eb0a7215142a585371849154674686f10a7215444ae4af3843a0c822a5cb6d15e614e42a590591699284624e81a88db32844190469d959225ea1b8c37114350fee1b586c709ea13cc1fd431f87ee1bb434e86d70db2179458a42ad984e1bb2114c3770559085618f8511045208527bac12f09ea143a7b9c371150d056e1b88d7d1032071c0ad4b7985b238aa5a2c179006106060c08b450b0e1b1c20b4b4583021622583cb45160e41645bc49478306251a7b0cb9b06393d56190821d14353d3e6f487de842b08547364f438e6a16fa25bc21f096d10b60e285a680530dc436880290d8210b279ac3fd180d3cbe1fa89489e2f0e941e84f1389f2160a785c2d91ad10ec609483b106953c1e74f8f3d02863eca77dc45f168d2bde1d28af69ddb007c0504337866e0d42773ce6d0d91117e05e845e8bb31b3c38284f10d910ad615a85d8875f0ebc1d880ce9db70d341a883af1aad0cde17e833706393b662878ed79cda10542894ed58b4e07142c44aab8946160c04684f8921f15445de45498a92243c29e8aaa8a9314bc2a449e389e2278a769c1cb019d362618283a51b1230c2768c3a507a92dde1848b768b37166c61049e38d9e1c144f18ce0918b0e941af88c49c570ddc6b449f7826e38aa216c303035210b49348b7513ee38d2616cc2d0a1d238616c8e4111c13b3e1b591fc96873a345f14aeb96862ec233fc1a300c2056233ec67d0cfe033a33ccecf0cf22baa59bc3b515f2403433ccecf0cf22cda767cb3d072a2be230fd19f050114de2ad861e8297075429b814a9d9b0fdc4c54e8d9d1a1bb2416c6cf0d9220b4285849e9d97014414c4ec99d92123c2468ef69d9340542498efa9d8f107c762c05103513b0e737841e9d832a8c0d14eb184be0ab2187c30f0d152ade36186c7156d3a5691e81a89d1f070c0d1466b85ca19aa740c0e901452bf60e9814a905f20bc57e4ccf905e333a440c82f1101321e4178c8689f320bc27c4c2d905e30b2106c82f04190e8641783a0869320bc1a442d5905e0b5230fc82f0c3d0f2641783c8815b20bc0564d9d905e367273bc82f1f1139464178e508cd720bc3354375905e0dd2719c82f1c65286e4178a1a95bf20bc56f4b03905e2c0a53cc82f14f107c641781f0959f20bc56743a7905e0e9a5b1c82f16c525ee417897a919320bc4644949905e2522508c82f14210c2e417830a8e7720bc39d4e73905e4582168c82f05a1351e4178d46819f20bc0674031905e00c2736c82f20bd2f1e201892a97432f7c5d084d7178d398648a8797004d396e08790c69af735ec2c34e578cbe17ba526ca4d1865394e43c86ea846310541184e058992169a4e2c82f09f2381401849939326081c4e24231905e107c71f81830461306e36485dd905e17723e0d1a10f810fee41783fa947f28fc60d4e378ca61c4a712c38d0311383e3728442935f26bc09646038b96180a703c299035137be1b58dbd84b20c826c8c3dd080d35f61b6832e96a32d443754d419a820c726b5c71d1bd935a638f83d883cf3e842d88fd083c3398c2d88ea0814f079c05381e09ab703dc6ad4d638ada12026adc56d02d90c7e18f86c70a21145e28b8f769ab3026c1ab4d538366077a68ccd191ed9353628886c70639322e2e284010bc91b86370870097a3183c3618f6a9627145c7ba4afd84f213e2577c6c9071e3baa025c3770d9e449c84486c70d821aec1818aef1422012c93e4aefa24e1b1c4d68d4d0aba156c5778afd191630142698bd095fb35342ae9089224e1b1c4d6820315fa45e460c4afd9a9a15745f14aef86ee449c36389ad1a9a156c8628d530dae1b645898aef09a62bf26a9d0d51a9b449c6a0c6c70a1d34f61238c2a911f0ad44474d138f4633ee2ba91729703395c5684b7b87c6030484746558caa2e042968b7a93e301f44f840198b62006221bc4bb086d309e36b8c2699e312ac24784df22fa0222667d05f0a21145e667851d0a2e40e2667d03b0a3240fa643c7050d92) (q (ReplayFast.packedGroup 6 0x1564190831d1a9a080c10f830307ee04bc1da86f114761fdc1fd422d93762562095d1fd150e08b44b58321063a097c10e830300960ed412c82470a6e04ac2a18838825729f409580bd013a24024b5c22d0ac524061da869f1dc22402116ca87045a012c319831d0d820bbc181896b025e27b24b5c2ad0d3e0e0c48f422d950e0c8412f8321041e087450d802d1cda012c1168363158a02944b590d714f23a1a116c22d14352c3e1da8b0e84af095c755436b8da2269491e80eb017e0daa587c6790fee24f24bdc2ff09ba25ea57ac25f141927b618e86bb0d8e2a1c3688ac5134a02fc77548e391c604ba373c62b0dcd25f66498e62923719344be864a907320e468c891a92ff00b449b4973819202f4176496b8d3e0ed40c58ee1128223d24b4c2ed1e91251653884409273303c018493788fe3a1a202c59f080921fe2cf8b5108091d9e3328c9e8e5f1cbc2c24405a0560dbe64c8c830b1e31c21b6c58f17e50dae14e86532141056e382870b0e0601c4778815a866f21fc59742fd835a06bc3b390f50edd095e2299032818f031c0acc4531289031e752844d206102d601684208097031c025826515e9012e1b580c7009635a412b83208097012c1b580c7016a37e4190831d04ae0c0c1e881a920d6056491e40c7818e0bf419b871906da0dbc2028563169a0dbc19044058d3a353219bc0b505fa1c641b7831d0d8246e45798e0715e90bf606380b50da20dac025871f1ad20cbc1b685671a9a43140d481a315e648342d1869d0531012e2b0804b0ad1031e7c480c6844b3dec72540c7844a0dac49b80c706d6101431a82fd167e05045a18725018e0cdc4bf84d912d524de2fa83208a6f04bc0a042db985a106a112c2db06d627b42e882250e1e087c2fb422585b60dac11289ed005e087c057893685b710141b5863505b61c3c17e8537093e1f0c5dc4537880a0b6c31a836b05fa144c38f85371d1a2e8216dc51306da13ec202863506d60bf416d8b42816b0dac05a49318b5238d230bc617083d24ae49c892b09ae24c24a2c4451d4d0fee2f58972852f30c41d280bb95460d2a05ac0b5052e02ec1fd43d38bd625d205dc04b0ad21c7c4ad83211bf23b3c543820f04b20f4c65780ba928325144b484d5128128fe3e19181114526fe5c88e7a85fb090417e493784fa0a0405f80c9019a38ca49ac935126d253e4a78a3e928b134c26c89448dc31c64370494f8a9e253a05ac36b0642097c05a43a788ea0dc205dc3a7215102d605d86d1016a122638e8488816b0dac05a83209183087c31a40b5843e02d46f78af50c6902d61b58321016a18b427d80bb1bf2189c1b5821d041e085c4df8b0f1d1a23024dfc41b08420f9432889bf150e09ea587c217041e02d43168567017637bc1b58a0d0f8618346d38d8b06fd02d65da8dab016a0c041b58bbb161e1c6431687d697772ed405a830106d61f7c556c2d915592ed612c8bb5161d2ee65068b42976b096457a4bada0a630542698c94972311347f04b61856e09ea57ac36f138d0db61b68af507a902ee20280ba8a6f21e416d432ba01e3dbc1958fe6817702ec1b5832081770efc18880bb043e14da43fca0316c23e1c63e4537866e2e420adc4a7090902ee05d86e902b613ec19b85371c2221fa58ac6110d15056e0ad836d01761ba458a8d5d0a6e099443e8e2b1ca52c5612f815a961f0db46b4856102b9148e32d840f21c5056e05d836d161e3574291815b0a522c52291c36d1aba1ba443c8522961f087c05d83378dd214dc31a42fd85fa1b941a682fd0dca0cda584cbc319de2f220cdcbb117a62e8c0cd8bc295eb0c743408154939300dc01a8006926b24d449c47d78fae0f4a4e3c71907b126968bd832092b71c7c86549599cd64a0234ec40d0d39253e4a7854d0a66256a4a7c96b0a76316a1fdc3fb0a1d20060f582091eb1180e32d8dec8a0b20045f042978e3236f41ec42458d8a0fd205dc29701761414460836b139214142b3871f164a189c30182fd0dca091412083368c072cfc7b68603129e308c08e8b0e8c07180c4a8494f929e0474631494fa4362ca2282c62d0a0a271c1b78df9167e0d4c4008f71100218c449a894f023a18f45da494f8c7a2bd249ac93505f624ca282c505138d180e90d89748a0b18b41a9863106de37e459f8603129e141490d8c648a0b18c42748959243614144d249598c6204747b886652436327a4a7cbad12b1180e1b7862d1bf22cfc4a78bb9161204743014bb986a61bf47b849599cb225625d6d21b1d6d2c263168e59183d180e3018b08929f18b472c894e938f2eec49c89c7177247e45d64bbb989e2eec318921b18c12eee5048c4f23f218c490d897093930dac4e448c191822eea4e4c9c90a86158c7d989831932075450549c98ac63dda460c9c9175e230449d43a992b6316c0ea89e4852f0a5c1d44c63a436318a14bcf611afa0db46b4829714153d861b68d690e3e0da42af87d104ae056a1d4c3a91ec22f8c3138c511f3f486c6534f9189a630527b0c36d0ac221e459243a9875227d41d48a0909b2272a1d4c36d075139ae93c84451d3132be066919687531c641d4829707b1324e2298fae97232e445704b25903a2c9214bc3211ec20a5c2e44c6991ae31a25c8cb91196232bc5ee8e6b09b2324a7c5c4010d47140c35185e49f130dbc7bbc7190e02) (ReplayFast.packedGroup 6 0xc82063c12b04c218b41f28d4d07e2030c02583b5018e44a410b8ba70d821aec1b585430ac6283433c85052081031e09582610c5a18c41f28d4d08b2030c02583b506360dd41e58cb9018d0f2e1da850517622f4c87d903508062e721bac04b0cf232e4506431b84c218c40618661005e18b41f28d4d00960ed436886f921fe12143758cb9019a0304063896904060f2c5e9426187ca0fcc09580c300960ab451d83b50636207481e9035088a2e82061c023005a00bc09580a50bb6030c325865304f602fc06480cd01422a142d389c483373b5c31040c386ea18b41f28261033632e46a68a0d0642080c061419b99720f9413083750a5218b46a6847f00960ed437580c703350dd61f28261025618d41f285db06373534313831b1a7a0c8218dc6bb06361584213412b82563d5210ec217174e2c8a095c12b043a131c3168440843b04ac1f18d4d07da08b402583b5055a28ec1fa821c84c3087c057422d87d63d52095c04b076a08b4095807104c2195c1ba43e98a1248442814261825608b4052826107d218b41a943e98c6210b4579869d084200bc01683e9175625fa216cc2909ba3d52130c04b076a04ac038822d0da21c844f691b9173e098424e80a502563d540d2802d07ce0fd40c642618a8a0c72095c22d02561b4418e86c104c10dd634a91b8825702947aa8475055a11cc0168353173e0dd4316804b076a28ec390812b23710dd60c686a682571b040958760845b08b4319837487eb160c2c48395899210b21bac22d0c6211b41ca8af3063a1b1c362888708360fd41ba4395a3fa08b431686fd014a0e5436cd1ad03510e5611686310c5a1bf44d2846d0a8a1b6418d8a0d04060e545e946fd817e030434446d99a9a158a2a2c6c70d8a1512213c2db084d15161fa8f54845b029411685379d620c82291c5db123511e615882ec845b012c2b48c2d03de2cdc65c804b076a08b429b446d9eaa00bc12a442795ea2d0a1d3c023005e28d4643870309090e0e62786fd1899030e5d88bd30bd644cc20189b6814b02947b980c2814b47f405243719d5e114c81a43378df246e217cc985169619e46458986843b158443c859f06de40fa107c6d9112a30f2052c20f0c6618bc10780a500960ed40618af30da2087493483830cae0dc43828071055a11b46d98a3b22e61d8210ec04b0186029419b82f91686106c1da83a7055a087451d84270db23794368831b0d8e1aec30f43a7814a083c368861485f318ac107421d855a28ec17c420f81862bcc10e820f043e148c1b8420f8186029410e8383066e012c10783a70abe20e410183cb08f22f2c5e68e59179d11e64b38b8d20b22d721e5cee90bd6179c5ee84010b8a31021d3c04b055a207453b8cb31c322e52107c62d0096030c10e820f055a029451d82f9066e0ab45a1832104063ba46348c4a841f2bcc1d385d50642083c4bf421da0f2030c0528af3043a11e42af8839041e151438b86d121fe0f2c33045458096261459589fd16ba3e1c63c4479843a329c8ee8b2a884f080c18bcee90bd60c5c5c443cb94360dc210ec21d084e02941e5883904060e52213c0c3014a157c1e5c21d0c690cde2ad8d40843b0cdc6a0862d16860c84101821d084e15141e585ea884f2c448ee8c50866f030c052855f1686156c29483210406087623c86d90bd5029619b8633066e18c40528bd3066e18c40528ca509b23232052c0a5084e0cdc02587ff0c5a0d4c1da83210406087443e859f120219e45848505208524068998c47243632a23ffc3370c62029419082030c6618b43ff8ca5191a135c60347ff8ffe3ba45ee47ff8bce44cc2e38c8f09a63022375c6eb0cf10296061838301490e562f591330ffd02967aa8337072a18c4213841b009600bc01680230bb60294190862d128a240423f84f707e9240610183b5031628044808bd294030ed48998ee114010e5621383370c62012c33c89850c5a0e521c1cafb06410be65ad8b2905f20e0a50dc02d08fe13e4743487d981e286a19bc321041e0a0419b8321043a083c061887d074e29cc48d487d90fa012c51d8427066e0c8410e83b514e62c3a43ec3370c5621f42138e52961f087c20d862b1686083c48d91091203097c063433780960c8410f8b43084e087410782ad161e32cc829831d14760bbc181833712012c3e15683211686030c5d68afb843a083c1d3897f14e7176c50d497f8ca22d8432549399832020c505489587fa100460246d987fe10045f5433792723e7c19b438387062d6a33bd053174111e65398f8b17d9109e02583b501860c8418e86c70606109c4438a3b0db20d8c23c8df10cee0dbc2cf8f991e8a3c0c0ca8a0a88f30d8c4bf8e8708f22252213c4271a810fee28290108257097c18d40c399722a1c061812b063a1aec1fd89378e2e1c021fdc04b07f6030c1da84fb055a28ec806490187062d22061d1fd018508b61568a3a8187012c29483fb076a04ac3688321063a080c107821f043a1b04181803112021c5c319812f0c5a2b1434f8b0f126e08b406183f7010a17ac24e8ee111f108b638b822c926f1b1c6f88afb126e198487f4afb8cee25d47708f8b11ed27b63818cca8dd726141cac9870b8a179466184010dd62bec1ca8b7092d728ec40e901092030fec2b348398e2e1f421fdc3fb1a8114de755844d20710fee095804b0a52)))) (q (q (ReplayFast.packedGroup 6 0x21263658a3d216234d22cdc71f0b351cbe3618c5315461cba0fbc363159207da41cc3a51bb202ea310c71f1c1a35a4197882d1da20b640d4866b100a308476f84c50c6a1c7c37282410c421b0c855849d0a2105de38f8d69219620b476882d3049a0fc43fb81768b3735a4416859b0cd520de2ac90be87df0fbc38f8ed10a722012416c3ad07a905ee7b1817b111229c42d348058e3e35a419790cb05a60eb42a383f08fff257449e88d712a51fde37186cb0fa31b0c3638f1a87972a8c1e587d08fd7085c90747df840e0b0c545479b88c223ba23cc6fd08f111b62f089b7080611b233bc677192a3e445ef460f84de00c21cacf6b0c1e0e5471f476da43217ac9078ae1040e29a22f1c79b0eda1e6c89985e314720ffc517479b8f36483c53545e3840e178c553921715311f46278872e8f7f1b3c56485228aa310542a8479ba4a6483c56d476d97aa0ffc605476988e20802375cab90d4f3e2c54d469d8132333a34ac7031c6d025604a81a88cff099412f8d58858f3f5c163433587720cd233cc02b060e08f4529464b84ca3a5a30fc72b246518560268420807f00fc06a8d3e8bb72d2c804428b8516192a2ebcc731d2515ae2eb86c30ad505ee0bd89c48bb31944238849e8baf11dc2fd45a58ca216948dd8f7c8ad711dc3078859030238122a4c5670e49151e278817687e3068c1f8818c846308c4851454587e6319229ec3f30a7a385c632453d8a7a00a42a289110a8e1524619810f17d9152654e91f5153d151e4ca8a4d1399151648883f70ed2244420189628a7b244476686f085d30ba41e986f088db0ffc5d4431f928625341fe8932842f24fc10b42e985d20c7c6d583f30a7a2c74236453d85d20c7c5bc8dab163a151c66e86f0863f0fd437842e985d20fcc3788529063d0ba61f9854516f214f42a38c3f05d227f22a3c88d1866291c08789908a8b00a42a28029051a30ca2a2c5490de114f60148d610dd914e636789ec8a6f1764416452f916227ea291c02919c114168e08aee896f038c3b641b5836a27c223fd219241e32a20bbc59b02ed11d66e181a487df1b3c1ae40a3a40a028c86b83ee88db27f456b8c3f0a5e2122230c40307fe2ec2216c2a5106d109e53c8f1286ab0c141aa839087f7036467843f587ea14f429c893c87eb243c4ae41fd819a07f21f9c627076d0f4e50283d317910dd627883750bb10fc677681a881770c141d2864901750fbe38f8f42843f1b94324827f20da087c30f43d38a7231721e5c1c90f0d0e8e32787030d9a168a1c3cbc909aa2ffa1bacb4f0e5d0dce23b860f04e61fcc26480cb1af50dc615183c10f350dae43a8679085e261a1acc4770c1e1bf45a343378e06306a0faccb703ea35d2195c9f313ba14ac4f2432191f225bc5f789568637008404e4317984631142178bae842b08f411f827a8053085486280288607250449543019e123bd47108f051faa3bca17cc039049d02ee05d839085b7228458c8584859f14e462a428b89921fca122c54f0de108561ac802906e60914156804b0429098679a8bd2848b00a412e90d08107020c145417782ee033a116c0cd0485087e0668ab6843b275c2514217925a2f1c499421596ce2e5482c8b3482b3431c4ab40c3922e19e443a8bef130d02962018b9680531b4405280c302b2185401482ff0fbe2db43f58f4f02ea05f406689308053030c05281590642087c10b802911c6012c31983b5055a28ec18e81a31d2a0bbc0af87f7070e247a0acca871eaa08540ac80c3014a1b4410e86310e2e098427b90ff045a47f418e866108e62844122422d845a34b42c14261843a030c05282610abe19fa130c0c3043a18c4016821500960ed40ac80a5025e47f4190831d0352080c36386c1247a290404282470cc20be424d849d048a110469680cb031a1fdc48e8f9307460cac2b8895f2266258210ec159042a0d4c02582ad076a25aa10ac31d014a05647aa802306021b1c0618321042e087c10a897b08fe087452089450836151212bcbf50ef508760ac88c10641085610b8303035225ec0d180a1017a06320acca87063a029429b8f550c5a0c0c02583b5025e05641f186131a9a13ec2b38d1903370ab459a41598c5a189c025832104be0c841018303025e2d0c1da8ac50d3e05641e9412b819a2d4a061ca8701863d52063cca7241e32b2061c0c3014a00bc0cd812b0502008c016802f08c2148c23f80c6833718ac10e40c784f602fc06480a11509030e06180a5005e04ac23084dd042e2baa061c12b018608b41f18d4d018e012c1da83ed0336085431882610dd60b3c1168071174e085c89486bb06d618c46a6856317a6095c61f854712e90b3e02580c307da0f8c6a6812b045a031c0cd82150c6209845d383b500e2085c89486bb06d600bc16d87d10e1e1efc14982ce85b71bac1da852907f60ed41b88f8b0705098609580c3045a0f8c063819b04c2012c1da812b042a18c46a686eb0642080c12f831717a63234583853f04ad098609580c3045a031c025819b042a18c433083b500e20cda0cdc3ef005e192c3298944818f18b45a182ad1759030e02583b5018e01c4061812b0da2066c10a863104c20b6c37c91fd10090986063824522520982122c6c704890986061802f0501085602582ad076a28ec31a881d042a12dc2b581ef2081066e2eb819b048e) (ReplayFast.packedGroup 6 0x74431986e30ac6062c1e589e318a609a44e9897306e9074635e844113a6033406583b90171062e2cf80970ad21b8c02a87f70c66158c05187bf04d211e40bbc21116120ad202ac0550dd215a42a78253049a074437485690a9e025c2ce405580aa18cc4a78569080a090408cc3ef203e437c18b8f3d023225dc2178f1e80ab05dc02a809704a608540c541d1814a3fda0c5c2530482062c2b185431e0e0c0a0c5c6350d96062c21f81d10e5d062e0c580a38b3e0c0c1088b091d423cfc0a18fb480ab025c12682471ab201542b185430b3901561238253047a028c34e8054814709041b186350dc61b2c11e84151cda00c428780a3017508467278a2482ef025c129824d048e05dc2b185431f9e3fdc10880a59d823db405281af1f6508467838f3d1f6623f440388f30fbe0b0c2364177848e094c11e82111cda05dc2a8821586063b04562417789e21b3c12086350dc61b1c30c8253012e08541108176842b08f473682410c6a105428986f90a721922108c2150422094c110c303060a2b14551834307210846120863513a608f41b185df0c6a194428786f91bd9062e1e5872e82ef167c0bb895916123a8479f8fb502860c0a0bbc3f71cf248140c585c902ee28944e541779046483c4de40bb86120baa051c6f90a71025e04b83f306be025c366832102b202ec318854906be025c366832102b202ec051895b11b502ee318835f0ad2253c313862f0cee101459285cf0729028e1af809706420c9431886030c4e18bc0bb80bb1416028c10882210bea333a051c35f0c4e18bc0bb80a304d21b340ac85110be20f341a58aa30b910c861298320864b18c42b48d450c5e19da190c0970c620d7c190856709f63cf4378863109f6159c11f823d06be23fc392862f05763d8c13d843305b2086c6ac432184820edc1af80970642180c12083251c1a05da192c35f012e0c84301823d049a0c9419e83450d9a091c7c780a300aa17b420c8ee680ab0154667432586be025c66b8321848218c41af8569129e437c43f42c78412400215dc59f2056209c5c08109185e24bc61b42b59d423ed47f3902f2042036c44541f79e46242a0acc6b90fa105061db881c81fb14a4378836e814b3db474f832302823cf421580f1235d025e04b826506be35a4052409782b20d7c0fb86e5014a1c7c12083ad056a19ac04b8c530b7e132415d409786be02940ac83ad012e0ad409680fd058e143c27d86f11e0e260a163c159075a04b41af80a50e3e44c407e8aa3012e159c3678511079a068c1fb8e79093a17244c889fd24a626820fbc0a5012e07da15ac35f1ad107de1af80d51ad10566052871f101903561738634814b025c4a7856906be0efc1918159247a3bf405283ab074a3ecc06a81f70bf21b9412086791fca09ec14282d91fee0a8416340a586be02941924159812e253c2b4835f02b207de706863482f70a3479e415986be376c19186e50482231433c80a5075a42a415a82d9135e1f9a052c35f0dca19e44628aad07a1025e1af8719226207dc37186cb0c5a20141d6835f02f6025c0f882df077e029491e826504be094c3fb852f051a3cc47958f151e4e001c78e81931675029616f863306be05ec04b81f70dc61b2c3168805075a20b40f890bf0a5219e442787f70a5e2b1449a832102b2110421f80c1004602742e480a511f10c86711841b0a4209a41e6849d064217242cd88f682b30d7c319862d06a607c485f852924060e0c14680a502b107de1af86e30cf20b7c402861d215102961af81f10c660a34052417b86be1b8c3168719217e1b2c2b1880507560eb442787f707e237b486580cf11b605ec416913106be1b8c1a883090c6642fc2b1867903ee19820bdc3ad217e158c1af86e30ca622240bd826887e30d7c42786e3100a0eb4365862d118220b416f90bf0ac60fc40c483bf106e099444348db83da1442460c61d05be0d7c37186792151221e2cf8ac5104e3a847da8f9711b63cfa427c24d106f0d7c4e3480586be221a32ec4c50b7d0b8e36182e31cd90cd64d583348c432f142178c848c07197410d86cd11c247a42d1443387e619da1f7cd2d221210fc1f6858285034424290849e83e31b8c42441778e3e3b44197863107de05da04bc7250866025c2b34177900a207486d86028177196c20980bb109e0a0420980af044207c204bc177012d10ce41b83ef0c4102ee36784330ca202ea450c4131f1e213c1108cce912b12fc1a448898dc619e445581a8910f1c641ea487d93fa21f456b4321864224ca43ec10f187d216e53c84a289cf139c5df4859948a043c4c748498e2e216a2cdcf8b11e911b67c5892287d310041f440978b36025a0bbc71f22621c0c7098176814b42fc2ac85290c5a00a4052846d1f16431c42c8bb713fe2a4a236c8492506291a052d0bf0a5211b443e8f8b218e029428448599f16431c515446da17e1564294862d0d9600a442c846d148e081c375487d8d96216638f89ec8233046454c484995c22ad417d8ab088db17ac2f385c508d920e64a88c3503aa2772416c9af216204b216fc305074a0b7a397cac506050fc6397837482f719e40d1824d15460d4419c817b1d8a435a05cc5310c45025e38f88390dc618b43658d69065e432c41682d9049a099433581a907e2025c61084c1098a02e42d187f7093a21246298f2f06a1)) (q (ReplayFast.packedGroup 6 0x3f9c1e58fe307c22fa4232856d0c6e205476f85ab0d1a42021e5c0eb1fb23e940738eef00f62fec7ee8da31b4a0ee21e3c14f1ebd0eae0758fd901ce3bbc7d2805707621d343e784ad01a216c4271868d07550ee6323888f0af63acc91843b18916123c7f183e50491015e02683ad091e3f8c1f280571e550eb62b9825f1f8d0eae256805f07560eb47f14057872a015c2fa8fc6875b01340738eef00f63e940758fd904be3f1c14383ad0e86237c79543ad87ca368c6d28bfb1fba09243238817092e223c30586070c4e14dc69c43ab81ce3bbc0758fd9095a030424783e104be3f1c2b987430f7a119431b8a8c874b39ec7d2839f86d62dba1cac41f0703122c1bac8cd1e550dce7d28e7b06d7050c79543639096069a1b0c56b00350bf617e877086b31c1c4ea90d2833f0f1c0cf42e586be44c2169c0db1a0107460e88b12844b15fc70a4221832a00f4079807d00be12ec15287b523fe1dd48c1816d010e15b42458480828f05dc290843f005a04bc11240a78a161082041c3770106029c12c824d04ca25f45128fa11cc6051c7d240a784ca0b940538d4706c60ddc172808312b20b6436c808306ee0b9c7c180a712b2058450883cc814f0ddc0418135031e0efc16984a9098a13241ac805901b608840d881dd0ea61de400181170556029a110c35905a613141bb822101050d661bb8e9705a613141df837706c213240718135031e06c487c877901763a8c74e8dbb05520aac1268e7c85a70ddc1978924814f3a8c22690228107029c041837704ca398a053c08306ee029c13283631d3508a63fe81a8814f029c0418377026a063c17282d305ce0efc1ac82391d2608a43db877f21f206c4325423984ca3a8c300824d1cf508a61bb80a70106063c1df8e930f6e1ee43bf90fd047209941144239826a43e419180b3035e08e41328e43068639ea1acd0770d0e0d6433e436386ee13141b1866a814f020c1b083771acd020e1b08377026a063c17282d3077e01a41b980df24661cf43bf837503ba06c4041900b1aae351c2629029203a222c11483431fc5020e09a836b01be48cc39e877f077e063c1ba80a70b5607740d681b10e6e1ef41b982d905ce020c2cf856d17d2135c5f040838b5601a41bb82290106169c26290091f2a37541a3857d17810dd61b5837507021324335438186ee3eda1bac37706d6037c1ba8fb1098a19aa1bac377111609347d2437380d20ddc0aa436b80d20ddc1b1c1c902a90d86260866b06b307140d142e982da0a5e2b6859e8107020c00d40fd806225242ff4083874a0d7c1978029074a1c0c1b08083186205d433580fd0106231457b8279074a0b7c3548adf0bb2103c31a40fd918a0edc16f8af70ced020e1d2835f07a20b7c07e835f04e630c41d2808305d20d6414b90271d023bfc2478c1886b309cc16f802905d20b9457b80fd118a41dc45182c70bc6329a174c25905d10b1e3288b4681070964041429786b203f41af88c515ee0a5c16342b590b22852041c2e5057e03f41af8af704e60e9416f83d50e1e2d1c74082e9073e020c49c8ab2810727cc0418bfc852f1b0c35b85831b1103f614b824d052e03f41af8c31074a0d8a14bc35f1e2d03f601483a50e060d84618817502f23d8c275871f0a3e2bdc537835f04f20b7c33584bf08f600c41268265052e3b144ac815d01fa0ad21b0c361012d0d8e14b834b0762359423e866a86b335941268ac686ab157c3924345839639ca19ec6ed0dae2ef219cc38106a90c962268324844f1bb436a8bd68427089c1098030865703c43c84325939201b2190c54106550c5e30084bb24990c3e02f807f096645b2184c2a1200109fe00d827e85d73a7416dcea10ae23952115c1f3005208aa163c65106e60d62122c20704890aee38f875485230c3c8474245805229fa11ac49320fa0402110c44d2011087e2a58b6a842b12ac24688b4842303948748cff050a122c5ba41f78716456a0a3c0df03d635b46b780251f6e0aa429085f90c12184411a912d0e6e10ec09a8147135e032c687414781be01a4562843a828b44e488f851d0972266445b413f94ca051c09f887b028a38ea09fc147027e38a20e8cc110a2d071e32e868a83171c1c1da807108b21d841b5886882f72f4c2308ba2816b007c05a4177888210fc060909a82b31b8c49b411990ba10fa05dc05900be3a6a05cc24500a9029615082c6814724f44bc842f12b9015602a809701460294316894f080a3cf486f88ff1d2a18b44a784051bb6056486f8f3d11fe0a4437286790c5618b46ed86770e4241a405c88ab1c46129410f40b99f9e3c1c0fb40a58146015404b80a5129e046420240a58dc61fdc380870f0a1e150c79e80a5247a099412f81a915520a7447940a58a1e150c79e82bb01723b04052829106963fdc15782da8173150c0bd40a38ad218b40518055012e15a42b187f70dc619e43658511009a01e437c80bd0172344418289d314a632dc2ef89ed1cf1028e04b80550ad2158c05186e30cf21fdc36585111d820d2c62983511d1e274c4e781a3218647ac19c8d0b1b3a09a2051c09700aa15a43fb856301461b8c1e5834b18a60d445cd89d321861612051c18b012e01542b487f703a21b8c33c86330d96158c2cf80a306c62b2401889490a6202ec1a881c704e60ee415e81768317025c02a85690fee) (q (ReplayFast.packedGroup 6 0x3acc38f882f19a5022e0f98fe5032639ec1248eef1f4a05242d980e91fb2000402b808b0fd21d043e789ad042a3fa47f183eb0c1a34ca15fc4ab1fc509267d281931cf600d40f98fe50002015c2d9876502921ce439e91830efe096c7c682bf1fbe0dd4245848f04910afe0c98e7b03e63f9401a80570eca1ce48c1849306e9064e0738eef1f4a064c110c1971e55064e0738eef04423f7c24981931fc203ac7ec805711ca1d343e78237046b02dc7f4422183262dec7f0419381ce3bbc03d8fa501d63f640f98fe5000203441108fdf046a122c2478fe307ca3aec112856d1f1a064c0d682bf16be3caa15fc4ad00be16cc3bb8775039a1f3c3da877918260b040f142359f4a039c77781f31fca0afc46442219f4a039c777849311921f243d58d491e5507ce000800d1fc207cc77782211fbe124c17c4221846a3e940758fd903e63bbc0068fe10002034406083810916123c7f183e5044a3e340d68f2b04420c9c7f4438183e63bbc0068fe100020be67d284ad00ae034422f85ab09be0afe3e3918306e908d600081f3001a3f847d2816f9dde39ec256852900ae03441cf80ed06e61d1c3b9877d0f920afc5b78737046a3f7c0b784df04b6122c24782559f1a09267728fe282df01ec256805f01a216ac848856d06ea123c7f1857f1f1a064c0d681dd02de33cc08b423596de1ce43c28737223e00d42498bb3119a431c6c841f380ae039c73d8fa506e648d4000800d1fc212b402b80d10e6e1d043e781f309ca16ac22f41f3a23e000400680e706e6022c7ef8fa501d23f6473d8fe1095a017c02b8da31b4a1a343478fe903863f7469b85f91d66464c28590e71fc5070e1c983c117f60f44437408b81d23f640738e7b1fc212b402b80d1018202fc01d8da100da17e439b874123421ef43e7808b0d1a1a3c7f486850c6e2f643238fe281173e940748fd9095a017c02b80d11b46369471884e51fc616ac28f8f8d00fa06b45fd81251fba0ee47f4400d800203046d18da5162a34b2000c00100073f9c2d88fa480033f9c0008fe100063bbc7d2800d00f6017c257805701a2022c09087c509be122c247849304923f8a045c00d095e015c11a8e7b01d63f641518fdd05f21f243e3916917ea460c0458fe307c2123c6aa864508c614747c6856d1ebe0e34030408b81a202fc32383270ae63f1c0f98de904aa0a141c681c301150c9e2458493049309241f28fde85f3015c06880c11b46137c272848b091e1a341938fe2846b06cc257805701a203041cf87c90fba137c245848f09263f8c7ef8edd24550036257805701a23fa40068fd901d63e9473d82351fc6123c26f839f0f9108d67f4800d1fb203ac73d8fa500be015c17c82350fe20e043e44235801a3f647d281b301d639ec257805701a2030433682351fbe0e7c3e487dd09be165c245856d24550e7e02b8381a3420e7a17ccfa500f6015c09087370749003603d805f00ae0a9434784b71f49000e0008fe100be3f9c02b80e91fb23e940018fe300fe00347f482a50d1e12da006cfe301ce39ec7f3805705f200347ef42f9895e00ec29a400d80a23f8c0738e7b001a0be414a85f504550be673d82f91f8d0036257805701a21cdc3a0911f0f9e464c27285f90d1a1bf2001c0e91fb212bc02b80d100061cdc3a0911f0f9e003426f89ad07b6122c1248fe8800703a47ec84af00ae03440608da30006137c27289ad09161a347f483278c86092440b860b074d003602b80e91fb226b47f484af01a2139434680e71cf61f942fc86fc80073e940738e7b00be12bc02b80d10f921f148b4800301d23f640738e7b01820a947f48647001a120c1ed87e50bf20c9a006c0e7080a39ea000cfe7000200347f183eb07023bbc07380e91cf63f6415283fb1fd21f2412491a1080b126420243819fce00040068fe300ae0e043a3874d23421f3c1fd8fd901d60e921c0cfe7000200347f183eb081e39ec0758fd91f4a0a947f483810491103e059805701a23e947958143032e348c5b741c383263e32006c4af001a1f243e391a117ea460c0e18fd901d23bbc7d2848f06e9070e1518fdd081e3bbc0e18b7b1fbd070e34188e50ada15c40c781c31f19103e0738e7b1f4a331c795440582d23f7a006c05701a2137c247848d1dde3f7c0748fd9054a0032000cfe700ae000477780e701d239ec7ec8405135a0fec7f48fe3004a08547ef44059cf601647d284af00ae03443e2800380062f9409a813d15463e32001c0590f921f148d08121000601b21fdc057135a411c7f4400180023e92006c0251fd1000603d8fe7095e015c05f84050f7a048402c8001001a39ec0758fd90f863f8c24783fb08ca0a1414386371bd23f1a202c05701a21f1426f848f07e31f0c7f140578182015c7f2845108963f7c1d6cd0f1fc10eae02d8f5e80af015c05b805701823fa41d58d0f1fbd0eae1d58fe7096203442298e7b01d6039c7ec8eef1f4a1a3c24983ad0b62149a1d5c4b100ae034406080bd1a3e1f0c7ef8fe3211e114c03f848d005a39ec07580e7248e3e947ec8eef1ebe0eb4152805b035e480202bc0d1137e3f8407580e700be12b42228fd91dde3e947ef807b00ae460c1d58fe9054a0fbe8ff83cb835a06bc1d8cf8d11763d7a1d5c0eb1fb2017c2568fa501ce3bbc03d80570e862fec7ee874d0f9e1ef406883b10756) (ReplayFast.packedGroup 6 0x3f1c00685071fb1085679581970b6200d20ffc00d05620af47ec8fdd03ef03843c141f38a3a070c5518f5e83c73d7c07888b680c73cac006800102e20f041b88eef03ca0a1403182490ef107761328fd901ca000412f8fc7009a01e402b8fe1095a16ac5de81c31fce07740f181f30bf2189c20d842109160f6c26f907b086907ce2d584ad1fb207cc34686d283e7039400084e50f961dfc0c9888083c73f647f4868f17c21c6c317869b0cae106a0eecfd9098213247f18fe90d1e0a945f08b390e3618bc777869b093a106a0e1c5150a3a0f1c7f241a58c4e148202bc05707c61f0c7f181a50a42423c26281c303ba106c1f986251831077675f879883870f8c0288e26834b122c247841d00a23bba0c9cf2b001a07240e28f5f1f4a3e340c8872880af16ac0068fdf00ae06940c981ab01963f7c2d58f2b001a00043e1908f1fc6008c03f84ab091a01e47d2814f01c6042c7af8eef00b6344c0c787291a021dec3c08bf50f9e2f6427186370cd21a345cf8fe8834b015c7ef85ab001a3e940c987c3034a3d7c45d814f000906967ef8fe3091a12ac03f80e30b563cac006800100b606bc0858eef1a26063c3948d010ef61e0414f8bf50f9e033c5ec84e3098e19a47f441939cf60fc40c2c7e90e56085202bcf2b1fbe01147f2850108a2015c7af80f11f4a16ec0d784c50ce206447c681c50309015e7ef8fe508a23cac28080450b7613140e48057034606162d4856d0afe33a47f140578b763e947ef8fe508a23cac280818502ba270c7958001032e06447778f8d0092027c6a58056830b3cac0068aa311ee06447c6403b80761d92069c48b09320afc26f403581a600345b780350e7a3f9c3bf8d5282932dbc0698d50827b0a7c067403581c6003401a8b6f0e721cf48c1877f010e459c12d848b04a904b6071800d0c3d0496262851f038a3f8c0d285a081ff000409282a31fd2351c7ee40f78c5a34b202bccfb094100360068fa4802303647948086801b00440068f5e8083124c3984011826a2a8c1b58e7b026a00160008e5d1e5600047c6819122f648f47e38eef04ca3f64574874f1fb900060208eef01ce0dcc0208eef01ce39ec02c80e91fb200147f38fa5036616c400884af0002015c06880bd01ee0a1491a83710e6e1cf43a08fdd0efe1f3c0fb81e50fe23e341608be481ef010477780e71cf601640748fd9000a3f9c7d281b30b6212bc00086c50d761b1c06880bf1b4607fc13d850507123e347ee807d07823ab2020cf2b000a3f9c7d285b1095e015c068803d032e03dc7ef80411336021a020c0110182122c247922b1fc5004600280010d8e15b42c28011031e000405e80ff071e0612008cfa500223bbc0028fe7095e000402b80d10b6206cc0208fdd0d023d7c07b8fdf025a16543ee914317ee3caa096c0051fce030428e83ac81ef124c4cd88e4808300147f381b30b62000406880bd0082077c396813507823f64075813d01f604b2020c0051fce06cc2d884af0ef2004e3ed8596802300147f384af0002015c07380e91cf63f647d2805900221a047ee83c10e5a070c3bc4011800a3f9c7d285b101ce03447af813d0e521df48d08148800b000402b80d11f4a02b40028fdf008239ec1b987e900761cdc39c873d039a460c3bf80131f1a064c4728c5f03be3bbc2d580e921223f642b683c102da3f7407b801083273e940098f8d03223caa009c0051fbe01041b98e7b0fd21cdc3de8013000202f407f818711a2064a0d2c56d0d0501067d280e71dde08840028fdf01ce3bbc00980011f4a02b44728743039a01043408b9b0e6a3d7c6ad8f8c808303ac009805702dd004e009804101ce0692020c0131f1a063c0028fdf00023e94056805701a239ec1b987e90076237439b873d18be3bbc0e6877f01d2077c7ec85ab078242447ee856d0d0205b407b8f5e8027063c0028fdf00021b1435d86c7017e368c0098e7b06e62374777808f0a09004e0c780051fbe00047d280ad0d8a1aec02b80d1017a368c6d280eb01ce3f647778041092623940f987490e961d343bf879d0f9e08dc7f482291fba0f0415181e303ba0b2c09a84d1135e0eac3ab4005800a39ec07381a91f4a001473d80e71dde0884075800100ae05bc3408f5f002601dc47a416f9fb23e947ee83d1137102b60d881af1fba00463408f5e800b3e9406082f91ebe00447f283ad0a320012045c2a71f1900467d280690002347c7f0816f03fe004403f807d1fc63e3407f80ac802300040348fa51a3e3f840b780e91fb2016417c8f5f035e12b41b9808b234207fc36383071fba04947f4888f10e203fc008430780d23e9468f8fe102de03a47ec84ad06e601645fd873702910be6034837300b23e94000805701a202f434080fb241204cc7ee83071e56057401b8d1f00da3f8439b84ad02de03a40568fd904933f8c03f8bfa832715b40c941f380021b1435d86c7017e368c142850483271a0c7f141499cf6022e02b923480273e94006c1371e5500060f98fe5032639ec1248eef1f4a05242d980e91fb200347f084ad00023fa43478f9d006e3caa000c1f31fca064c73d8fa50292015c91a800d1fc212b41248eef01163f7c02881f31fca064c73d8fa5029216cc0748fd9000203446d18da50e7a1d043bf87cf0ff61a3417c80131fb90be606080bd0e6a08ec67a8edf0b82))))) (q (q (q (ReplayFast.packedGroup 6 0x39ec2b68455054e3e92059c0611fbe022c7778001013e02ae0c78fa51e563f940078f8d01e606b43384061801e022c777800100a7068c6db400f81163bbc000800f1fce15fc0e28053031e23440c4801f005a02741398aa480a73f940458eef001e3f9c260857f245e3f7c7958501008a014c7af8fa50b662b3a029c00f1fce07142bf84c1000203e403080531a0a05741d7862280a7022c777800f1fce3e942bf8061098248bc7ef81c50002033c7f28053091602ac13b8aa4815711447958501008a0f6c1f584071fc21eac3e488c880a7022c777800f1fce15fc03084c116ea09cc242400f81163bbc7f284591e5600342d6801102923e940d980ab01c6077c3be877922861f5409d8f5f0382003c7ef84990216014c00080cf0166120a007c0e30b5a00340d981df0efa1f543af877908b23cac00084510de6002c0078053027a04820a4c08b1dde116400880491fca16b42578f2b001a00040c787a3091612647ef80450a0211440a484df0f9245a48a187ab0faa2da409d84070aae3f847af83db055a12fc6c98e0f12923b6a0a4c0e31f49004673d80df002102ce1368b74815716bc795800d07b60f941f58fdf1fc2140422385150155022e795808780063e92033cf2b0007065c00140358a22015a008cfe51fc63cac73d8037001a000422b85ad095e01b439b873d0e82447c89c87e30f521f3c09d84df1ebe122c02980351fbe2da47f08d5f20ea442431b856d0bf218340088fe9019e0a7c7264053a23e16b47f1800d097e130c7f08fe90a2a10dc2fe86ed0aa900d67f285ad1cf6115c257800d1e5600dc03687410f9e137c245873d0f5248ac86f841b0f863f841f985150aa9004679581c101163e92001c0671cf6004401a80531e56000c0798f8d01e23d7c00685f5010e1fb4142822a810f39ec0298da31b4a26fc22b83e3133e3f9421f8aa3229a142c1d0406784be00d601a8fc71e56000c0788f5f0022036401e800d000209940f68fd9029e0a1c2188fe51f4a1d2c2d98d0702e21e7405981b31fba0b247f38d4700cd00d61108e7b1e56000c0788f5f01e63e340e0801101b200f400680010e7601ac39c918322ce3f8c11484c11fce08547d2400380223cac01e800d00063f9401a810b010e39ec0a48b6f09161ce43ae811309fa106c1f9863102ba24ea043c0350f86021a092c3e5107641d2043c01100063f9401a810b1e5600f40068fe1010e122c09281130eb61d8c0e687d902d63f9c28a85ad0aa505ae1f28f2b044a0922092c08709160044026803507ca1332043cfe1095a000c7f2803502160364795803d001a021c3a3874d0ebe1f3c089885709bd042e22580418f863f8201ac0031fca004406c8f2b007a00347f1848f010e1d1c3a6875f0f9e044c01a8e7b0082112c29f8fe1210209940128fd900cf1a3c7f4404180220034795803d1fca3f8c24780351cf6013427e80d9010e1d343e784ab0102137c2958db11fc20f8c68a403588ae0522001c0d91e5600f400680031cf600d47f18cbf22cd00d60018e7b0a520364795803d010200343e18fe1137e0c9439b8739039a1d740898fa51e5600441fb8215006a3f9c2d5851f1e8e2d7c7c640038a5200441fb80d91e560034000804d03da3e940a78f5f00823f8425680671fc60f9400181af007a042c4fb848b0999000e00180d90b5616c47f384c10a3e3e3462c805b1e5600f40068001010e268c0b5829f1da63f72033c0d9007a123c0438d290e8e450c5fb851b0a0501060088fa5000207b40a78f5f035e3cac0068d1f1fce1f0c2d88fe3091e042a008c0031e5600f4040800d1fbe23744728e7b0e8e1d0c3af91430f7a004422284511fc23f9403380b70f86044c0888fe91fc6128427e84ff17b2015c31c8941029e3e947af824b10be2fda008cfdf11ca1d0c3de87470ebe003446e8e7b09263cac01e808100223f9402084fd00ce044411b8fe100ae1f0c5de8fe309421a0c5cc89c10b1e06840928fe6846f23943a387ab22d21d0c249807b00be0f7408084090e460816102913280cf3cac07880f30761010647287470ebe036401e8041002e044a008c8e50e8e1d7c06c850119ee005c020400381b23cac01e800d00063f940088fdf08a2140447280410e8e005c159401180063f9434680d91e5600f400883e300ce3f8c24784ab010e1d343e784e30c5616b46998fe680cf1f0c008c0031fca1a34795803d1fc2112c2568011091e3f8c1f28fa5095a3cac01e844b0022123c7f1848b01b200342d98c130f961dfc0ef825b03663e341128fe680071a3406c8f2b007a019c7f087c31fc6123c25580870e861d343de87cf09c608dc68f8002846f16ac3e18fe31fbe1a0c2b6859f0005019e3468f2b007a12b40338fdf09261114008406780ce3cac006800103da3e940a78f5f01e206bc11b8fe3091e042c69485ab09fa18cc2b042379e56019c00081ed029e3d7c0788fa5009a00f400683e50c5e0e54210874709fa0aca033c68d01b23cac01e800d1cf623747ef806716de052439b87410916123c0e687cf1fc61f0c7f084ad09ca16ac11b8fe70a3e092675d8f8d0ada2d7c7d242378fe23e92033c00d1cf623747ef868d01b2368c6d289bf0f860f8c7f18a5d22ce123c3a687cf09c616ac29086110c1218a41f185610ad2142c03386c884531f0c4df42219cf6) (ReplayFast.packedGroup 6 0x6c40078fe500063f8c03f8f2b0a0200ec73d804100b6002c02f8f5f1fc2014c022c48d00063f8c1ef8f2b008a003420387a70f5a1ef422d8463022615b40c781911aca3e32029c3f700a501060018fe300fe003c7f280351fba06c4155803b1cf60fdc02084471fc2014e7ee800f1fca3f9c13285131fb20f4469683c10c5a1952020c0031fc601fc0078fe5006a3f740d882ab007639ec020804f81c20052020c0031fc601fc0d882ab007639ec1ef8f2b0a020114006916d1b761eac3bc84070916124477780490f46063c0fb91891fb100ee02c845501b6439401d4035801e3f947f380031fc63cac006800100ce038c2d98eef1a8e3fa401a8e7b006e061422b87651f3a3f7c3a0868f00a21f3c7ec80d3231100d6132800f00ce3bbc0148fe701c63f942d98013006a3f8402f80011a8e3fa40018fe300fe3f644d682a50d1e08443e68be10f3a18cc16682c904be18bc1df81cf1f8e418c4c9859f218620ac43c40358002072c2628e7280273f94228844b1fbe347c7f0400f9fce000c7f1807f1e5600340078fe100be12cc0098067137e038c2228eef07963f7c91e826504be053c7ec8fc71ebe03c401a8fdd0ffa3fa4152868f1cfe10bc339403581c6000c7f1807f00c6136400ec7ef17f61e52009c00d1e563f9c00e8e7b006e036c03687410f9e1cdc0e691392342004c0018fe3001e3f84259805f00fe019c777805100823d7c07881af023e045c01a81c503963e347ee839d0ea101067f3801300ce3bbc0288bbd001e3f840018fe309660f840068f2b003a39ec01b80db00da1cdc88f84350db61d043e791a100be14a403f8da31b4a072401a81ad015a06c47c68fdd01f245341a38cb7006207a42778722806b000c7f184b307c2447c21a805f00fe000408b829f01fe033c7ec84c91fd219b402784e0803b004c0078fe11e56000403483cb00ce3bbc0208035031e06446db8f8d091607140018fe30b3e169c2b684c917d200742eb4041800207b42ad81dc806b019c77780130796000c7f1800f1fc212cc02f807f006a3e340e2804109923fa400a82a50d1e0842020c0e300d2000c7f183e10966017c03f800d00021684067856d053e47fc3ac87b51a022fd43dd877f08c610d40ff84d7047208447ec4035800207b40a7815f00a63cac7af80f100d2000c7f1848b1c5a00d400e87fd1f0205ba01ace930f664414174401d80063f8c02f807f1fd208e40db8fd88027000c7f1800f1fc212cc1f08fdf006a004c3e38739003a10d402f807f001a1fa40718e311cf60fbc34685f9053e19b488a8fe8806b3f7c0018fe3001e3f842598f2b001a16ac071848d030a137c73d87c70f96460c3bf88cd1dde344c91e818f029e1ca47af401d80063f8c0078fe109661ecc8b487c9002616ac071848d09bd004e0018fe317ea0a5c341400f9a3e131484783ed006a34b4316800e80233b542cf400f898a423c1f68d1f0a221582001cf2b1f4a003c0018eee801f01047d2801309163cac0088fdf001a003c7c6807d01e606b40c88061010e015c00e8001053e033c0e58fdd05560a8c7f48fd90c8e0a4c18d827c810f003c0d14061888a12b41ee805f01c6011408b916d22361d6c3d39169022210241028100801f015c009849b001e368c6d287130b6e147a02bc01300223f7c22284ad1f4a038c2458f2b001a3f9c02b81b30b62077c26f81910f9204b47c691691cf607cc5d9401d802600447ef8445095a3e94071848b1e560034260846f1fce015c0d985b103be137c0c781910f8a3e340a28d651ebd004e7d280111fbe3cac006800101c6007406584a909823f9c02b81b30b62077c0c781910f46027c7c68e7b003e1fa40098186803b0104030800f1b46021c73d87a316ea022c2db81a30d2a15fc00e408b810e39ec3d180610a3e068a043c0111fbe01842c68fa51e56116400687e90e6e447c0e68bb3010e16ac28f8f8d01e606b40c88b7f02d9021e00680111fbe1fa439e877f095a017c0308fa501c63cac0008193019e0a7c043811b1f19021e03e81ad03220b4a030cfa501c600447ef800d00023f9c25781b30b62015c0ef818f0f46027c73d80230fd21204009c7370ada004a02bc0410ef2015c00680111fbe1df48d087e91cf645a47f38fa5176607cc0e18145000b00147af405780223f7c2228040809f122c8c4401584ca3f62008cf2b0022021c7774011800212648d68051013e0f9420e8af10bc213f479580111cf600dc0c787c31fc20a14006844d01be01b439c875d0e66044c07780150426082c7e3401180a2000424c800f07ca07b420e8af10ab61574313862f076e19da007c08b1dde00440248061001e3f7c24c8124801f02ac030808b1dde0044024804f1fce003c7c68fe51e560034000809f0932144c7ef84510b5a140408585570dd2015c059832082173cac079800d0fa61d740598cf680c3013c7f38fe51fc214540858bbc8023013c7f384590021013e030808b1dde013c04d8f2b1fca12647ef850108a2144c0078f8d13863cac059c1911f49013e0458eef00c212642898fdf00023cac0078f8d01e6122c027809d031e00347f28cf70ec61ebc6a48040809f3cac7f28501008a11440068049009e39ec7e387e90e721e143ae840b022a081c51440619e5601847ef84c1001e3e340458eef1fca02cc01180490902)) (q (ReplayFast.packedGroup 6 0x81c29983e90a1a311a069c0d107ee031c3708631193e494c53640d18e3244c2063c0290dc22b7201dc7190c6600ec38086b90e4a143c61b80b397621364627403b89fa031c0848631016600ea063c7190e021aec18e8ac30c622a6c46b8ad681671c647ae815c815b385c1f9854b0a5231ac4498c64815743345ac40a79eae399409c8f20813300ac76c80b480ab1b8c37483670c620154384870081271c141ac408d87ce029a01cc0392459022e0828198810f018c5e9406d968a2a0a031c63100c5019e19e8be280c72f8c313822680c3242c50a81091489015e22c863a808b01145114053942a291415a863e809f471c92c83fd177901062b7869a803b17442fb400d801a00a400e8053008200841828a83009e15fc4f0404f80ae2e1200ec00d003a1c6c1b0804e80830074006871b06c2015c32b805300c62d1c00e871b00a60034030802906c218bc4f08023154a1c540108a8305de11641568ca71b920102031c08d1109014e014805700a5018602b90d680a7195c029849e80af003400e871b00ae10342788413046210541b08657005233b40298efa80af003400e871b06c2015c027c477009e117c16340578cae01844288061003a1c6c00680570c5e0d8432b8b470842030401784f70022109a030c029001a0074317871507ee11cc02989e100422a945418305055a18ac06340578056251a029c01d0e36278423b846f08e62a9411d830b0721013e32b847717a2060413c8aab07910076317801c808b0914594404194062b848e28c4a803b1c1432b801d08ee0104389804508de1acc20b865710420b52022c70518710106382857f0e261b444f0401d8cae1c14389865709461ac42fd8589030600348b9838d0cae1a342b6848b168e127c05f80d101d2023434d8025008218dc13c803107b60114027801d00b2331c6908d2f1a4e34ac22682a300fe12ac0d88cfe803b333466a8cdf19b601fc255805f0039013e39b873f0f7a1e742348dc50fde37aa022cd17198235dc6b98037049e1f0423440418d9e3d9413e400d8cae01040068181008a0b74027829d0126220434d404f801a195c14a84a280932e5464c81d714150116006871b0e1a011404c80490306026c0208181012609cc382817f0cae09bc1358003071e0a4c14a88810062033c6008a2d098a103465b80290dce158443c804f04a2099c1b2833b051a1a5a027c0b90012094c0ae40498b1209bc27c400d85ba00342398657041a012414e400d808211cc23786570056007c1868e51082e39cc1688093053a2214006871b0475003600f870514920032020c0411062160c27b80450093026430740458cae128a020c2730052278201dc7ff12e900d60e583bc8033057c557401581360d8a007cb33165a1994598400d8c2e232a005cc491d45001609a8542800300047d24003871a4562000cf2b001a000400581b300ce038c2d88eef002a3f7c001848b1b6e063c0ef877d228600147f0800f03c500160338eef002a3f7c001848b00a20f8c0d2841e8007019c77780151fbe002c2d8858d0006016c02c805f1ebe39ec7f0923d029e16ec13280251fb23fa434788cf0c561482001c00b0b62038c0018fe3096a06cc03f8f2b001a00d400c916d1a0216648a1818f03223e3401d8fe1001e26fc7af8005244500ee0338eef002a3f7c1f180411ebe00ec7f4868f06523f62020c00100ce3bbc00a8fdf00a202746b28d93071a39da01ac0671dde00547ef800b0b62038c0018fe3096a06cc00680351ebe010400780251fd20a947ec804506521a340c784e3160a077a007c0671dde3f8402489bf0896003c91e404980063f8c1f091a122d2038c795800d1e9a001450c8e7a8083019c77780151fbe014400585b101c606cc0018fe3001a00043be87c903be0794840818f058202741498fd8806b019c77780151fbe002c2d880e30366003401a8fd900821a340228fe90076450c3be81df031e0ca201dcf2b01e200547ef800b001a00ea022c29f00ce3bbc00a8fdf00a200046d18da505563f748c48293093a0f3417640419e5603c400a8fdf001616c407180031fc612d40d9800d09c61f243e591430efe047c45b81e506463f841df839b1a1e04ac7ee40359e5603c400a8fdf001616c407180031fc612d40d9807f001a10b47f4803509c61f248a1803b916e00947f040359e5603c400a8fdf001616c407181b3001a0b040f280250efa3f848a188b6802b019c777800b0b62038c0018fe3096a06cc03f800d091a061473d923d002a11442228fe51fc2053c1328f5f1fb2016c2168234802b0fdc07184df0f961dfc0ef818f1a25004e4698462800b002c0f9851d03860012007c14f1fc9002e0018fe30956003c7f3801300763fa40078fe51fce3cac000800b1cf600dc06d87650e7a1dfc44085b30325002e01a8fdd009e002c02082a30029002e0078fe51fce000c7f18f2b00b6002c02f8f5f1fc2347c7ef8501008901067f3803b1fd2132401a8fdd0362000c7f1807f1e5600048e9879d00ce3bbc0248041031e064404e8f8d050a071406782b10d5a3f62020c1b100063f8c03f81170ef200340fb8014807700ec0338eee8077003c7f3801300763f7c01a8fdd0556003c7f28fe71a3e3f8402f81b100063f8c03f800d0002038c2d98f191a021f3c0c780d31b6d00ee01a8fdd0556) (q (ReplayFast.packedGroup 6 0x112c1f0830f17d2119421c8ce30b2618dc67385671dbe054466a8043197506260db8f52828b06dc7a981b7088a336c36686cb0c6a183467584b10bf21144671806f01ca061c664810b04d233140c481a5028906de03781870d9a1b3c229844d036e36a46d6841b1c16267c012848b19fa35fc6da82a50d1e240a0dbc44d08a606dc12e8dd30d9e267c6ea41b780de0a8422b8453030e042c36686cb04d218d40db8d8f1b1a365470580251a3e062467c8d9b1b2e34ec68d84b1037a0fe20dbc5f9089a115c22980df0d961b3c7ad912d0e6e10ec09a81b70ace37d20dbc1350d961b3c0b485671bfd05a636786cd08361c440db406f830e042c36686cb0d9e33346cf80df00de1cdc896806308a611346df8dc1133e009431a8d831b9639a2037c10b02d201bc01b8d2082d3042c0b48dbf0d9a1b3c388844d083637040dbce0b0f31069665d81af1981061e0c386cd0d9618d20c3c19d0c2609440c341a18c8e19220cec25119a106660858dc11bce35cc5748d0883131b2c36781510acd042e08581890e221f0c0cc87991c16127a0ccc6cd0d9e106c1318dd30327114c031418984c6061e6ea817b889a018a085c26304ca334204bc48b1199021e6518665194901fe64d87671939019e014809680c7061c5eb808700c62f74033863305f62f82031c18904e600a454d806317a6062459e82f3241e0fdc085801500fe05ea085c0291536019c4e5810b238a24f424a8bb08313018c5e9818900522a6a0c8c7070109062663b8a30830f18b4033418583520204700418186ce02e2063c8cb018d020e0418df682ff07ac08d4173885236620b8cf8f0ac105be1bc8e0c803b104400e416d84de0b8a056c6f10a9600a437686d7158605b452883f30de202b429483f507a6309c29e82711db105b637686d7111a151209cc65b1579043609c810c82d71abc3668c2a8007000c18b4039800600e20aec0031a01010e001804282b7000c5fd4155800648b20a4c0031e31051e00188c6828b000c3fc413d8006166209dc003181904e60018726825b000c8ff4125800645b2090c00323a5046e001866e822f000c4d34115800643a2089c00321d5044656281551305042e4e58105219a09cc59e4101882a39b207fc0c121b2056a06cc12b0475025637f895881271564007407f812a144203ecbc30126320c07f80931906036403e807f185e0fdc24a40d981b2320c049c0930de1036606c8c2f00fa03fe3188c7881b303fc06c8c7506f2383426c8c8081ff03fc45440d98ab2036207fcb8701fe156426c8c7481ff1a340148acb18aa1b2c4b2809301b231d402a8b1b01fe0474199814b1a8a2d544f58c791cc205cc37d8f6c81b318b44048c5518f610bc4b280931636047406c40ff98ea25546404093812631e41678e028127024c4b2853b18a9024e04982cf19060da463a853318a9024e04985290c5a01f463d8c2f01372a549074093855a320a03fc07f1222320a03fc62d241e31ea03ec07d190647d462a407d8c6600a403f8c8309fa2b2c03e888d14ae2444201909d17f101fe03f8029159501fe6408bc3080217ac1038a5709b231d44f7921b18fd01f661789eb1596043c6198c8280f70c4c2f4400380061bb436b88bc80e30d4415c834e800701c403d807d10ee374446c831111e2000c092811080f7000c41940718052218a001c8f100fa01c40018877108e01ec3198e0111d5000e0d480030e2a026c46c889709ae23aa001c6cb0d2a000c080871280e3042c4f780ff000701fc03d87070e0a210400180931a19000e4208a550e0a1c1c04d8003050601c406684848217042c07fc029022101f607f88f1001e157c025807d1d2a044c03f89ef02221c1c38288410f3e024e4f3809280fb03fc478804b022e049403e884d0bdd01f60928115001e012c2af85290e3e01f472b8121023501f603e807b1bfa207a092c8b110810486365842521fe013c7888812809f0424027411b80fa01ec6fe8824822f03fc478800f0abe1564025807d00f6214c407819d1051045602582850227042c088c4250109042e8e0884081ff042c07f88f10052044403f905511790446457885502262154088881310ce227438c8707084a37b2088c1111185044e41f886a8223003c2ae807d00fe371c82a889a821703fc45f88b309da01f403f857881ff03fc47841018052109207fc029084a1c142f7409589ea13cc1388095006103e6066876881b315647ba81471efd02ae0558ad0811327445b981d717f9004e06c848f00260222079c63d196103c67fa900907823ec2077c6df18e10346448850e801f0de400740c7883610840288356807710fc290923a801f18cc014800f217e2a04007803b123218c40078a9b01a2031c26c8ad0818f003c56b8ac3163a235c55c403b801e031c01d86e1217e2b0c54d8135023a10bc29d81471e9503460148ae3001f18cc068800f0c623292068c00f007642fc077863301a24a0c510400f81de003a04cc0991cf1003e31890bf001e0fdc063920f1655003e38c87010d7242fc0778b17001e2cac57c88d701e1003e0778719217e2c5c34680c70e021ae43708af9085e003c29680f18a1a2c42007d01f230228fc007902c81df00ec8ec40d3887e1104017822c818f18c438c87010d721c9406980c70dc203bc8988a6c81df319c64f8c9117ae) (ReplayFast.packedGroup 6 0x39e07380fe842f178410b42bd90c2066a00ccacd003242da083c10706b60a8a15ccbbf05450ade0148210856b0f9430a42b39986018a158cfb10dfe3f02114c2f305e208a2085c4d300c50226139821d03860e4c0eb8063056218bc05685c70216485c04442b18386096e13980290019042e139810a811302241e2825a855b486410e41d783ae0b8438e86590d36198c31780f381e602b20a6c14d07ad0a4e118862f043a02b4085800d077e0a4c2e38063056214cc15642938b1a33b414942b1a42e09aa156c5b509a60222006c62f043a02b4006859f13c216042ba410ba13a042a153d21700c5042e317821d015a08e40859218815b02b46534111815a0442151c0ad130503be05680ee81e702b40794089815a0222022c0ad00890186056806080a702b40294049815a012214ec0ad19590a560568838852702b41b74291815a0ea2143c0ad06f50a0e05688ec84fb02b4636427b815a2b0213bc0ad160109c60568a3884db02b4553426b815a2fc212dc0ad16e509560568a06849f02b4522424b815a3252124c0ad172909160568cb2847302b460c4237815a2d9a11ac0ad18e108c60568c98845b02b4628422b815a289a114c0ad15cd089e0568b48844b02b44da4221815a282a013c0ad004e121c653421d815a32c210ac4d900c5084e0568a76842302b4572420f815a19da043c38d132d01fe043807e841b13c403e420b8e0e0c140ba40f784de23a420680f6840b160c03e41ff8f0e01f20d6c399078a06b41c24165858233ca04ac00f00c61c2c1aa815b1d2a02520a9c3fd00c5044e089870904ce44c2089c2d923d21c2414283bf0f1a1e2402e82a105fa0f5c07291ab02ca044a047cf0b06f21c7c17282ad03fe42740a9808f019a03042a3807d184216346588c19055a1d14638408f8e3e0b9416c8eb5040a023c23a420585b23ad41a28c2083ff3c2c5bc83790a9107ee2968062833f074c082819e82db1b0438187f481ef10545814065860a1c1c0b68064812b1c5c2df80f7012901ce91e8073043a129a0fbca0d00c507d603180231a3a02520f9c8f9241e23ea012c0251d8507a601281f483cb00943f041c7804a071a0f1c02505210776012869483af009424441cd804a0cda0e5c0250c31072601289ec838700945b641c1804a1e5a0dbc0250d3106ae0129268834b009473741a1804a2f020cec0251dd506660129068832f009469c4189804a168a0c3c02503f505fe012871282eb0094364416b8f36018a0b4c02513b2148a0adc0251422168a0a9c02506b9025e8c1809682a3256403141458e160a046eb413d8a9a018a08dc2410dca0c1419c410b87fe018a07ac305075e0e4413b8175019d03b627380f481bb135403140c78802018a036c64f1141017e012891480b3173c79985d10ba61064036402580be018c012844b08a237540b48dd2804b0164085870d0e221a6c06380250d9a1b2c31a826704a6097c2fc80ed029e376a063c0c701ba046c01286cd0d561acc36586cf0e22347c3e18063093e159c0a9825306a20ab41078dd282370164012810b0d9a1c3436587110d3618d4133825304be17e402c810b1b0e37846a18ddd1b72000415284bd037a03940bf40ed804a042c91e8d871b7200044008d0281bb0164085870d0e221a6c01286ab0d96094c0b540c7804a099c6ed405980b2017e133802480b3016402f80b71ba9017e36580630d9e112c2b08dda80b3018c0858db901ca016401286cd0d9618d4129825f0bf218340008d871baa0a8440081eb095a112c681811b1bb648f40a78d6d035e350a02cc70d00b2375430689ba80b3042c01280631b72039434685ab0d9a1b3c388805f095a11146e9841b009a10842458e351ada0f9427184a30f8a1ff40ad8dce8087114403140418896018a012c04100c6115c02080630086042c38687110d36112c2288cdb004a3362020c04100b2336c03180c7088a3362063c04119c6051436686cf016a031c65d8fa72411031e36686cf0836010402c8cdb00be042c66680430e1a1c44063805108461a6c21081511ea6061c66f84ab0216333406e802f028a122c021868d0d5e1acc26e82b7001a105c13e85a5198216ac0d7813c81bb0514021868d050a226408a81ab1101031e02086cd0d9e106c245810b199a010c3468cb5018e33ac15289031ea63312063ccb50d9a1b3c20d848b02163334021868d0e22128c1f288cb018e331448182a103423322020c04100b3010c085870d0e2202dc34d404180c61b3436586cf00820164378820e80b3018c36686cf08360622020c0630082114c0c48062808305ec6ff86cf0d961584021810b0e1a1c4434d86cf0d9a018c0a28d73008237ec1f28423119603b46848d2b1b1e351c0cb8198808305146b985ab0086042c38687111b82037436686cf0916016434684590956420443987c70f8a0f6c5fa815b08c6379c2b681cb008105160a2804302161c34388869b00c602dc0d28f790e1a1b2c367819c834b051438686cb0d9e338c0cec5bf0ac106266f9844d19b1061e150819d1991054608580df01ca33320a2c70d0a5216e4796406f93020424627404380c601bc0c3810b0d9a1aac36586cf036e332407282a1028a336420d848b031209a4662863503d617e47ac88010f161e4c8d390fd196a2fd43dd8e0b0846336c0b58cdf095a)))) (q (q (ReplayFast.packedGroup 6 0x11c0a080f280b305e400d404780b2193c0234059803601643818d6a8023083415f80110121016602c801b00da18d2048c2bf05c1016600d805901222c7402c820e8123011410740598c5e02b414e85c503ae09b2023c64d0c69009e06490c080370adc00d82210622011a00dc02700361c7c02280830b7d006e0868027048a075c04a80a700360adc048824f00b2089a048c2b7012209140138109050d024601482110122009c1af8095014e006c0e340a7804e025404880a706ee15940f78f25052a431c14840a7805202440138377051902560488217004d02461228e0d004d0226650807d818e1a8a013c027044200a4023c22d046a084410f8e5a804f011c013806581ba08e2023c02904220194179909d004e063c1168a6104920a0c10981ad06620594023407ba13a02b403d8207042501ee8d48065803a08da023c0e3042a0b540ae4027808e091200ec0270039014e15f865100fa0b1c361828a808f011c029822d046218bc65086a30159014e11680470052014c13d84e903f6140a029c04700a62b54110884b0345014e31780ad008e014c09b807b00ca08aa03dc62f015a1c6c0ee82ac80cb18bc0324053808e00a456a807b044a081c006805280cb494c05640598c5e05f2023c22d0c5e031c056403d857e1fca018c15f0b1a07fa00dc059014e006a00ccb570082399a009c2eb02f640847ca857120390036032800d0386011c0568273043a171c04480a7050a0884124823100320a4c17f881b044609bc0af8183006219045668dcd07b600f40094019805208c40ca822d0492029c1108019020e0252006c0650e0e00340d5825a801b00340af8273043a024411c400d84e608740328089008e02b4383881b2496084407688a7001a06e2076c065014e022440d821107220bbc04a831480cb09cc08180ef00ca091410e819b0052029c1108047015a08448eb82a301da043610a82308207011c05380ad04920884122821d064618f472c81410cce19a4120811b07260f0c1e282c503a6073c08b82a306ca0002032c029008e02b40538211045a0254063863e808f0adc02384fd0c5e0192023c0a7044218bc139821d03ea08b41228323021e47144368ad502060bd435286a10406011c1fb85cd04920a0c14e8141240e181434883df021907d6188819584d608b2032c22d005208441398245043a0c440ca80651cb20a720cac26b014e0844110822d03360bc411a8273043a07d45a082e504063894151823904e208a4276845d0b86419c16b819521b909c6383820d120a2efc390426b814e084415e8220842f0ddc0224095812a08b20c4c2cf1d35061e02082cf1c3906160c3826882fb47540564179963a011202cc1370c9e007638380590312085c00e822d0346057c135405980b209d41248185048901663178136803b068c053813702fa080c00e80590bee10640bc8277043a18bc313829d0282360202cc6c500b105f60148707051206240d1815f042e09c42bb8ad102fa09ea144c1370c5e09d4124828904890a1e53d82a2826f00a409b827484ef09e401840278e1e029c328802684eb029c109426b84e245da0e6c031039a0f9c2ec417d82be47bc0be41b98b8e372422e8277100609aa053c1b9034605f405380ad04e608742e380f704e906e613980a7015a068c0be8287043a057c83385c70c8211640dc823884eb46fc11c4229846a03bc5ed40a7842e18bc139821d213a189c053829c842f05f40d141778196030444a40d583f6431a022c061008a0d7c0cd802900c205dc10840459ad200a4030821100c20b6406a803523b200d486683190c4e02b40229283118a08aa0fad1d90335071e114831482ef00d48ec40d581aa01841738177038e0e8c0a041c7838e098c13285f11d46064c80d41c790ca06220bbd0771841035603080d4811f085c18f40618c620182039ce2f05a63cea030c62d06f200d40308f3900c6064c79d81771c5d01860498379006a18b420d85211e7605ec717826503da09d4039403580c200d4047835500520a32047c08f00c200a404a415b818e427a04ac211021e0882047c0350459018638f85bf0e3e023c03091c3065d023e38f8083011e0d7c03386b501fd018638f8083034647340c48095054629f404781a900c22dd409f80350acd01860c480950e3e020c1518029011e00d403081c90576009c0568211040e04248d48226812b1c7c041808f03520de400790cb012a48f405091ad03e904de0568111906a084201acb1d01260a8c01a82e9012606a458e923d03462a8c08840358e3e00d42df40a782823c3c11c403586ee00d41af8e84806b1c7c1bb8093054600d428886b90d7e1b1c0e38267026e029c0c980631ccd04de0a181371c8a018c723403584ce0ddc04982a305da06a40d180350ee204dc3b7403580a2023c38f8ded02b60a640508eb5017e03041af803485db024c1bb82a305d300a4172c211020a0882153c20d0a1d09c6118858f046909b601482a704da20d413842e1841a081203ec2bf00f9018e222806285bb136c03142d5899e018a169c44900c50b462278062859f115c03142cd8a76018a165c42f00c50b262998062831b15b40c6407d8b0e01f2163c58900f90b062c5807c857f11dc03e4183830601f20bec17d00f905b6382807c802712ac00940ff8e0e05b207cc65101f1) (q (ReplayFast.packedGroup 6 0x227c01840ad801a18b44bc40a981522574164896c81530b3405640a7801e393c2fc8119014e02a405182cb015b04f462e40a9801e393c2fc8119014e262c054800d001e14a40f68055017e02f407583bb04ce03c2054c2cf1ccd029e04482cb014331bc10a8c5c81130ac40064061801a018448c809303a62b0c0238add059a0b2c0444093801e2a3a030c00d0c5a0034030863115ad018656e85c501262b44006855d0bca0fdc28686b906fa0182049c01d042a2b8a044c11905610186424800c80b300d4012c025184a00340148ab916220164318837d187e18b462382cb1a62291c03082b317d90186006800f0e2e017c32f8281076a176a02cc00f16fa254c1668afc804b003c0068029006a0da41b38b7d157200944a94035801a30dc31980b2804b074c0828f1c80470d9c006400f801a0de40078059018e00d401280230052025443e913518c901660068719226200945238061008e00946238c7700b1003e006871922620074012804700b2003c0448c431486025463b8c3a8113085401a40618c6230fa007c035001a01640078529114a00343188023011227f201ac00d0c6200340308025186e00d4007852901aa14240638c56812314840c98f3881073f2c0c98e70806b00d40118059004a30dc08789f480cf3cfc696804a80cb031c9074045818e142201fcc7712e9008e006871907b20964006871907b20b64006871907b209940068631001a1c640488083026a011431683d90046063c01283bf083605448848ec9007e064c77b8faf20321a4c7c2403f9d4239c473181e11c3606cc01f4023801a03a405091ad00460192022c00d008a003438c83d507b20abc0338e1306aa09fa048c0450019019e00687190226066202cc0590052025456b406180c20032022c025008a003a030c35500c10166006802900b224641aa8ad1011200a40128ab880b30034012800f026a01160228562809738bc0bd8f3a804b00341bc800d0e3244c40068025001e012c2ae80a700b2024431980671212284c082898c81230034007855d012218cc4844091801a0094025809302de28845278a5f1426052c4c64059801a029c31680590c620034007855d0126024410a89068123003404880250096024c0548a59141e287c4c4814b149502a61fb8215241e296a02cc00d014e0094007855d00ce243402c81051321029e006809107ee0094007804b0aba029c16f86310c66019c05480af123224848ea89748153037405680a91231019e006800f0aba349403340dd93f226748ea89b2815f003431880ae80b30034025809300b1029e0068631001a029c0b7804b012218b429080250126037407680ef133a2b6455f81d505963ec2077c0ef164e27e40a58c6081df34c49418105135103b65688b1f1a62322206ec00d014e02be02580910c5a14840128093015e08544fa40af80b2041479d9283042a188462e40ad820a2b8a053c0a7001a003c2ae809107ee012c48c841324a625d2054d25312e1029e006800f0aba024c3198302812b18c40064091801a003c04882650dfe271a048c00d0c5a003c37f811902a10196316806480f711040a84025801a1c6400786ff00f637b42ae90cb004a48f446d826500f205341bf87b1071a2c2a012c00d0122003c01286ff0c5a1bd438c807b0096054421f81cb03ca0f541c581a281230034007807b0aba019a040cd2d02a101ee01286bf0a210096006800f0aba1c6401285ef0dfe432c0f68160804b0034316800f0dea1bfc385850b0aba1c64865806703da009403d81a914223b2a012c00d001e157438580670be218b437a86ff0a16012c38c816904320a6c30e88b91bb200940d3838b03d101ee0068719030a1f5a032c43f02a1015e405896c80933e6c0a840478c5a003200ec6330019006e0068559002338f4006c065046200a4008801d008e003411082370422015c00d4011803a004484e804880cb16ac008801d0036042c11c82f705c63c0410d8170803b00a4054801d00c901263178048803b0074008801b041a421a00ec01d00cb0194024401d80ca007410940658c5e004200ec06500f6006c13e801d04aa00446a28529183a092c7208095054501ee008801b082601ec101894b015e0a741e7821c80f70b0c008801b051e020409c4065802218bc11b8211048a0194008801b17ce46a202bc0a713d20832008c011015a015c315829d056608e2036c7c305c1015e008804981ba08e2008c05700f608d41108047001a0244008823102c608da008c029008e006c008800d0422083403680ac80230adc023809100f609241108231216e08d40488231059201ec0238049046e0884141824901da0a14008868d07320e5c2da8ad30b220b7408a40ed815a006c106806d952e084a008c01b02da024405680ed002201b410e40ed808e024439088b90035024615b809100f6015c023800d044227a411b409180ae006c0148211008e01ec006820d046e029c110407b80f60ada008c0910022132407c40dd81ba0912054c0470491029e00d82f3062a041415c409583a60cc40cf8ae280db08340544047803605e40238231042a091202cc21515a1015e056821300520442023c62b008e075c10980570c5e011a02bc029015a0a7463b8210808f011c02c820e808f011c0a0801b053a08742e5806d0826196c02b849e80db) (ReplayFast.packedGroup 6 0x1afc0b080e711b5003e04a8c9f000600a463282cb003a02e40a2806080070074004800f012a011c08d80b30006319c0448c9e8007000c04a8009001e02cc0238055006a054405a8133019603246828689001a007c000811b0136496a00fc0470006002400780d3016600d404a801f026603240248242803f0254004800f01a602cc01a80b502a1003e001914d0346000c097802d0262032c84780fb19ca059c00480c5022205d4742914d006a003c2ea883d0027004c160400f800604bc01681310196423c031801f00560324004817101f633940b380c5022205d406a914d001e02548588041016a3a246f6406380120354001812f005a339409880cb02ce007c05e809d013e197c6f680850ac500d600180350011015621f8441005a032c0994035829e397a001c09500aa000c00a803503b6018c548801d002a0854599406380060074050406180c2005201ac009006a3194294895d016601f461240358006005400480350166007410a8980806b000c01a80990006018c00a9135021e007410a84e90db600242948ca5141217141968ddf16ca03540db8c168133015400180090a5200a456b8a810132246405986ea8133005401481db15222b0a044c099018e022204cc0090a52427c044cc37042a310a031c063008e00242948c9f12f202cc623815b18cd018e02a804700062cb40318c6680f3031c92c4063802a076c5484055820e0024294805501d203cc059815b020901560758047000600a408e80dd01b6024c2658867020a083416580891ed101365198215146d000e0238009023602bc014804d051a0154004811b1e6e3c3409584411e763c740d78063247a097c1328253000e00747938f310002035c67a81eb00063d02031c0551e6e04ac220804a80ab00a400480af009a046c1468f0d00aa38bc04880290012046c057804d051a3c340258055a47a001c12f826504a63c9c79889270001013602380090086057c057804d012a106c014811b02222b14508891902de052c49081a5084232f45d2404d808e013408a89ba809b0544021c00902363a52020d00700c64022010c0272229002602a8095008e0074014804300221484010800900820b3c2d98e9b04ca094c7fa800100ba013407880d9204206cc03c812b19ea408a03cc68f01da051a026c0a9020d002602380430a42015404a801d203e03dc026825f04a63f3c004800103d61bf403c813501321b4c06584c9025604cc815900d1eda14740dd4043808e010c80b8fb300c6407c696902b0b76026e2d880148087011c02180412026110469685bb02810156023815901360154021804120260504220405581360154023817900ee025400e81390e1e405c031901f0076110488484c70d7a032c1a480a72059026e023817904a6000402e810d00aa2ddc03a825f04ca025400e81390e121c3c19185210042038c04d84ad00823fdc7e7800905420c241a991a7041217740928efd03662bc4145902a8137038c02e8159021a0c8c7fa8fcd05420c248d382091df22bc480e84ab024a06c40d981af201240847b4833f013505e60bc80f70a42062480f405582b200a402a417d809a48f442d417982f2010c1678e9882f3405c0c98e9e8217054c0858c368283010480984c5203216b400a40f7808205ec74f40c3805e05cc061814c81131f0c6968204805f00bc16780411d4d00be755817b207100867d980411f61006600c8279012a011c00c826f011200a405e802b004205f40998513027e0fdc3b68974804300bc0108019061602f4015810d004608f46c28a52817f04542de4089818200bc0238443012a022200cc019004200bc4a4810d004608f40a0834c803302f404a817902fa00ac09980bf01ee0304017804708860044153813f0c36052c00c417d815a20620bcc0c1005e011c22180899f3607da006c00d059e05ec044417382e63ae40208ebc82e70b3c0bd90508187163c00a401983a22572006c0190019003e00780c282e3003c0b9416f832200320b4c00f03f9021e007808681b3003c06c405580aa00320b2c00f0669058e0f8800c82bf003c0c5415982b200320aec00f08f104ae007812a829b003c43a414b801e1a7a0a4c9ef001905060078d10827b003c3774085810a003209cd21d001904de00790c28237157c00641198df6003208ac7170019044e37b800c82231bd4006410d8dc60032083c00f170504160078b7c8207003c1da40f7801e0eca079c00f125103be37f800c81d7003c57640e9801e2e3206ec00f171d036e0078b8a81ab1be400640b38aba0032057c5590019016602c89da815b0df400640ab80b223da01ec651007902a61648014814f01fc063838281370a5c1538196812f12740bf408b801a036c01b863100d6106c04b873880db094c0004061842a17ca018cd1f00d900560068633005200c40458095191a325c5688061070e0fdc2f5820714c603dc00a8b588117003c64b8095191a2e2c56888d50116298c1038e1905860cc41e182ab05aa05243d285e70b8a171c33a408b992e00c4474838680c3025461b8c8d018e0034316920f192100c656889f50062016408789b103f63172018c00f13ea2e2c018800d0c5a3244318800d0aba026c6464031801e018472780a7015a00c4648800d020a475c0558b210e0e18940c0403181520854637808b115a))) (q (ReplayFast.packedGroup 6 0xa9c0008015029a0b242c785ab052e3f147a88e09004600a40818ebd0286052c0ab89130196002200dc0150b56040c286820d00020a5c71c814d0592163c75e81932091005600d8014804f0db45ff400184ce0002012c1190001008e089800080430974000401f81de000200bce911cea3aa47418e1f124e3922009c2630001003612880008017061c180400983c6030a003c0ad0001000e0118001803a001c001800b012a00040048163001a046c0148013002e0424004852900521a8c28184e91575005e00680030012002c04a8163000200a408d80130a521a8c4ba4013811e031c0a98aa0800f002c001809502c6000420d80270019000601480090016046c0018163008e02540068013002e00040034017900e019433d40079c5e0244025400180520024005811b0006058c91e826504be094c000828d000d004e00580430016003408a8013018e072404a804706a601fc0c98ea28027004c04a80470052005c6558ca514ea353c5714017802600340058095008e002408d801702ba02dc010801f021225e401f890c803f011c0108095003e29b49078a66803f0254023928318ca327c00f80e8804300a40498add142e2b0c00fc2c305963fd200bc013001a002c0238009023600a400f801720363a8c29090231e82028c084814301260cc450b401f801a002c08a80090a5207047a3801301f2194400580470012046c15f803d00a608043628aa3003d005e04a80470055004e00581150042004c33f80168027002c023814906a6003404a8025002600ae23f807e80430034001800b012a058c004811b00520a34010841b004f3ce4012c0c704c10086001800b02c6002408d8029051a00340868679012a011c32f828100423ce405a817d0095008601480090236000c0b18095018e201c039923d04ca097c12980070001005e0b081988027000c0b181151bc6406c0cc841a801b000c005816300522ae400680030016045404a804702c6309461f8c47059605241a983831bc6408c0cc852102d6406a007c02513bd0036001800b02c602540238c3f148e31dc623400b808e002a003c00306463cc400380a51e4d002e00183230012003c09a80b3003a002c04a800d02f6037c009852108363da42458027204600841a99021005618dc25781bd00d6055439b829f22721ef4344811f0986005c232901c804f003c0058069001a004c29080270b1a00b401b8066805b003c00580030012025400680130a42009c14b84b10166106c245817b1ed2037c0c9801d026a0c8c0358b930e6e3e543de851f203a119c31b921900fd009e001817b1ed2037c09a8323204206f4013802b1726021c7ca402b80d200dc02540278962037c0bd8135000614948048247055600e47e6401381be064c0018069006604d408681511ece110405b81cb1a5a12a480d8305203205a40de8525200e091c155803901050036005803300d2000c086819301be00340a88f391f5e11040e58d2d198e12a41a0868120324684000813b200d00360058009001e05ec0018127025201a404a8033016604d4086852108360034025848b198e022c39b8ef90f7a014424c8421011a065c80e83db060a12ac23182970025002e00e8009001e02cc00582971a5a00840b68027098200ac74d80811d3a035404a841b09162fa40ec874d1c5e398c46680971c3500ae005800f0012000c086814f0056010409b402b8012003c0a7802d0005009e001845f004e04d4067823b02520714292825300060c8c7518e631d2e390c72a84b101c60aac0da400b803a003c0058353230218dc01580951c5e1b4c7508e6303663a6c25c8009016604d401484c302a2078474e80e308362b4461b83e10916043c232825703bd00ae001810d003a003c004814f04a6314c422834b041605a467a400b8056097c015800f026a3a847518095048e0964745800b1c8600d402480cd00f5002e0018001054201740868b771d463a8425e8161064604a473180e1036604b408b8bf500161f0c290843f03963a7474c83db060a1234231818d05b500ae0018323005609947388ea11d46093425e800100ba07ac1548233234e398c0d980e3024900ae0018009001e04d4191802b1d463fec8178fd3029e3dc47a0832b0ed643f4184806c80570254001810d064600ac0b08ea104d23a2c25e823f054a00d41a083431cc6072c74b80e1036602ec1e08121087a06fa01ac00302c2043400e8009001e02cc09a8e4300923a6405381510882072c35e817701960c143298034809306f402d82a5097a000c19185211d361474091914301ca0492015c02b00920a14001832304a60004154801503ce2a2480082dd042a4252024c00f00ee002403a814f16ea45cc001810d009207e44218649060a28740e680f48093000c0868c53108a0d2c10581a08057003c04a801d00560a14030807700ea00240a78003021a0122015c095001e00ac004801d0166018432f80b1056a128a015c077001201d40a78003021a0074059802b0093012442184dd16ee03f2024c003021a03fc00480b3060a11ac0cb834f06a2128473984710c910106182825306a100d6001810d01fe05940ce402d84a61492015c41b0056042c026402b80060c8c7b38f391dee36bc7d7401380260634102401f80060434038400f8012158c00f800f0bc2000c01480b8803f) (q (ReplayFast.packedGroup 4 0x400287a1001e002c5938b0d0b8a031c8f98d4f15fe0664510400b8016003c00280210026007404a800d002232946988079001201646ac8a4280230024006800b001e001400e8095002230ec0278c0280230024006801d001e1b740028007189e01bc284400b801e0074005400f800a0084009800d001e00240068095187e239c008400f8012000c032800f042a30da007c009001e34c45884005801a001444180650023025400389748017001c4c040058012025461f8c770012025461f80210026001c00780050f1e002c6ac87ea801f00240078a471ab205ac907400d8012001c04a891915ae2ae444186a6801702ac004c001003e0a9c289850f001202f4060801916c604040058d79017d002e00f82a70182143c2798d630a26014405e80470076001c0018f7500420034009801d0002186c0b98011027a1bf40138017091e002a008c001003e011c01d8173000e015a004c01f0a1e13cc28980950012009400a8011036e3b1a00bc01f1ae2005a00ac0150023007c0084015803e0a9c023803b000e000c7ba8001027e0054068805702e50056003801f00063dd4000813f0a260fdc023803b003a025400480250606017c11781f324aa3b8c16888108013000c00f801b002a16ac004810300460a5c71c4023820600c4000802e8013) (ReplayFast.packedGroup 1 0xa404a8047000600040024003800e00340008c9f000625e2002c009188d000e08488830089000600480950006003400f8025003a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36700 : (runProg 6 (evenMask 217) (s36700,get4 s36700 0) p36700).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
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
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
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
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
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
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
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
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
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
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4661 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4669 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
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
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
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
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  intro h28 h30 h40 h46 h54 h58 h61 h63 h64 h74 h80 h84 h85 h94 h100 h104 h107 h110 h116 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u21 := (R u85 Z1023 85)
  have u52 := (R u116 Z2666 116)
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
  have u69 := (R u85 (R u71 (R u65 Z232 65) 71) 85)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3433 u208 208)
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
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s36700 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z3971 u63 63) u127 127),Z7714,(R u1 Z3 1)⟩,⟨(R u85 (R u65 Z856 65) 85),(R (R Z5050 u63 63) u127 127),(R u85 (R u65 Z856 65) 85),(R u85 (R u65 Z856 65) 85)⟩,⟨Z1726,Z5738,Z1726,Z1726⟩,⟨Z2632,Z6644,Z2632,Z2632⟩⟩,⟨⟨Z247,(R (R Z4479 u100 100) u107 107),Z247,Z247⟩,⟨(R u85 (R Z1074 u69 69) 85),(R (R Z5326 u63 63) u127 127),(R u85 (R Z1074 u69 69) 85),(R u85 (R Z1074 u69 69) 85)⟩,⟨(R Z1919 u69 69),(R (R Z5836 u63 63) u127 127),(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R Z2872 u127 127),Z6811,(R Z2872 u127 127),(R Z2872 u127 127)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4750 u63 63) u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z1270 121),Z5462,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2151,Z6060,Z2151,Z2151⟩,⟨Z3120,Z7002,Z3120,Z3120⟩⟩,⟨⟨Z641,(R (R Z4902 u63 63) u127 127),Z641,Z641⟩,⟨Z1459,(R Z5623 u107 107),Z1459,Z1459⟩,⟨Z2339,Z6352,Z2339,Z2339⟩,⟨Z3475,Z7275,Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z4058,(R Z7751 u28 28),(R u65 Z22 65)⟩,⟨(R u84 Z906 84),Z5219,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R Z1762 u100 100),(R Z5757 u107 107),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2665,Z6727,Z2665,Z2665⟩⟩,⟨⟨(R Z296 u69 69),Z4566,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u7 Z1135 7),Z5367,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z1972 u104 104) u110 110),Z5858,(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,⟨(R u57 Z2941 57),(R Z6845 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z515,(R (R Z4825 u63 63) u127 127),Z515,Z515⟩,⟨(R (R Z1340 u74 74) u94 94),(R (R Z5493 u63 63) u127 127),(R (R Z1340 u74 74) u94 94),(R (R Z1340 u74 74) u94 94)⟩,⟨Z2209,(R Z6126 u74 74),Z2209,Z2209⟩,⟨(R Z3315 u127 127),(R (R Z7074 u74 74) u80 80),(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨(R (R (R Z699 u74 74) u80 80) u94 94),(R (R Z4951 u63 63) u127 127),(R (R (R Z699 u74 74) u80 80) u94 94),(R (R (R Z699 u74 74) u80 80) u94 94)⟩,⟨(R Z1578 u63 63),(R Z5661 u100 100),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R Z2449 u107 107),Z6408,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3610,(R (R Z7401 u28 28) u80 80),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4239,Z7793,(R u1 Z42 1)⟩,⟨(R u84 Z952 84),Z5273,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R (R Z1816 u100 100) u107 107),Z5779,(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨(R (R (R (R Z2744 u21 21) u54 54) u61 61) u181 181),Z6753,(R (R (R (R Z2744 u21 21) u54 54) u61 61) u181 181),(R (R (R (R Z2744 u21 21) u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4646 u63 63) u127 127),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1191,(R Z5388 u107 107),Z1191,Z1191⟩,⟨(R u71 Z2018 71),(R Z5970 u80 80),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2960 121),(R Z6884 u74 74),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z555,Z4852,Z555,Z555⟩,⟨Z1381,(R (R Z5541 u63 63) u127 127),Z1381,Z1381⟩,⟨Z2254,Z6192,Z2254,Z2254⟩,⟨Z3359,(R (R Z7136 u28 28) u74 74),Z3359,Z3359⟩⟩,⟨⟨(R u71 Z742 71),(R Z4991 u100 100),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1614,(R Z5685 u100 100),Z1614,Z1614⟩,⟨(R (R (R Z2506 u80 80) u104 104) u110 110),Z6506,(R (R (R Z2506 u80 80) u104 104) u110 110),(R (R (R Z2506 u80 80) u104 104) u110 110)⟩,⟨Z3665,(R Z7470 u80 80),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4310 u63 63) u127 127),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z1013 84),Z5296,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1888,(R Z5804 u107 107),Z1888,Z1888⟩,⟨Z2821,(R Z6782 u80 80),Z2821,Z2821⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4706 u63 63) u127 127),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1223,(R (R Z5414 u63 63) u127 127),Z1223,Z1223⟩,⟨(R u40 Z2053 40),Z6008,(R u40 Z2053 40),(R u40 Z2053 40)⟩,⟨(R u121 Z3046 121),Z6923,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z606,Z4878,Z606,Z606⟩,⟨Z1426,Z5582,Z1426,Z1426⟩,⟨(R (R Z2289 u100 100) u107 107),Z6272,(R (R Z2289 u100 100) u107 107),(R (R Z2289 u100 100) u107 107)⟩,⟨Z3417,Z7220,Z3417,Z3417⟩⟩,⟨⟨Z781,(R Z5023 u107 107),Z781,Z781⟩,⟨(R u1 Z1672 1),(R (R (R Z5706 u63 63) u100 100) u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2560,(R Z6566 u28 28),Z2560,Z2560⟩,⟨Z3756,(R Z7590 u28 28),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z4002 u100 100),(R Z7734 u28 28),(R u1 Z7 1)⟩,⟨(R Z885 u20 20),(R (R Z5055 u63 63) u127 127),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1735,Z5743,Z1735,Z1735⟩,⟨(R u116 Z2642 116),Z6692,(R u116 Z2642 116),(R u116 Z2642 116)⟩⟩,⟨⟨Z270,(R Z4498 u100 100),Z270,Z270⟩,⟨(R (R (R (R Z1098 u21 21) u30 30) u54 54) u150 150),(R (R Z5339 u63 63) u127 127),(R (R (R (R Z1098 u21 21) u30 30) u54 54) u150 150),(R (R (R (R Z1098 u21 21) u30 30) u54 54) u150 150)⟩,⟨(R Z1923 u69 69),Z5840,(R Z1923 u69 69),(R Z1923 u69 69)⟩,⟨(R Z2876 u127 127),Z6817,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨Z456,Z4781,Z456,Z456⟩,⟨(R u121 Z1277 121),Z5468,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),Z6074,(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,⟨(R u126 Z3195 126),Z7033,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R Z649 u69 69),Z4931,(R Z649 u69 69),(R Z649 u69 69)⟩,⟨(R u85 Z1484 85),Z5632,(R u85 Z1484 85),(R u85 Z1484 85)⟩,⟨(R Z2346 u110 110),(R Z6364 u28 28),(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3498,(R Z7300 u80 80),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4083,(R Z7758 u28 28),(R u65 Z27 65)⟩,⟨Z910,(R Z5248 u100 100),Z910,Z910⟩,⟨Z1767,Z5763,Z1767,Z1767⟩,⟨(R u116 Z2697 116),(R (R Z6733 u74 74) u80 80),(R u116 Z2697 116),(R u116 Z2697 116)⟩⟩,⟨⟨(R u7 Z305 7),Z4582,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u7 Z1148 7),(R (R Z5372 u63 63) u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1977,(R (R Z5865 u63 63) u127 127),Z1977,Z1977⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),Z6850,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩⟩,⟨⟨Z525,(R (R Z4837 u63 63) u127 127),Z525,Z525⟩,⟨Z1355,Z5497,Z1355,Z1355⟩,⟨Z2242,(R Z6136 u74 74),Z2242,Z2242⟩,⟨Z3321,(R Z7088 u74 74),Z3321,Z3321⟩⟩,⟨⟨(R (R (R (R Z704 u74 74) u80 80) u94 94) u110 110),Z4963,(R (R (R (R Z704 u74 74) u80 80) u94 94) u110 110),(R (R (R (R Z704 u74 74) u80 80) u94 94) u110 110)⟩,⟨Z1582,(R Z5667 u100 100),Z1582,Z1582⟩,⟨(R (R Z2453 u107 107) u127 127),Z6418,(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨Z3633,(R (R Z7434 u28 28) u80 80),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4262,Z7812,(R u65 Z62 65)⟩,⟨(R u84 Z1001 84),(R Z5277 u107 107),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1822,Z5783,Z1822,Z1822⟩,⟨(R u85 Z2764 85),Z6758,(R u85 Z2764 85),(R u85 Z2764 85)⟩⟩,⟨⟨(R u71 Z330 71),Z4654,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1205 u20 20),Z5393,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u71 Z2023 71),Z5978,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2964 121),(R Z6888 u74 74),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z564,(R Z4859 u107 107),Z564,Z564⟩,⟨Z1387,Z5549,Z1387,Z1387⟩,⟨Z2258,Z6208,Z2258,Z2258⟩,⟨Z3376,(R Z7152 u74 74),Z3376,Z3376⟩⟩,⟨⟨(R u71 Z749 71),(R Z5000 u100 100),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1637,(R (R (R Z5692 u63 63) u100 100) u127 127),Z1637,Z1637⟩,⟨(R u57 Z2515 57),Z6524,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3691,Z7494,Z3691,Z3691⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4367 u63 63) u127 127),Z141,Z141⟩,⟨(R u84 Z1017 84),Z5303,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1896,(R Z5812 u107 107),Z1896,Z1896⟩,⟨Z2829,(R Z6787 u80 80),Z2829,Z2829⟩⟩,⟨⟨(R u71 Z363 71),Z4722,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u84 Z1227 84),(R (R Z5430 u63 63) u127 127),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u57 Z2086 57),Z6020,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3071,(R Z6937 u80 80),Z3071,Z3071⟩⟩,⟨⟨Z618,Z4886,Z618,Z618⟩,⟨Z1430,(R Z5588 u100 100),Z1430,Z1430⟩,⟨(R (R Z2293 u100 100) u107 107),(R Z6300 u80 80),(R (R Z2293 u100 100) u107 107),(R (R Z2293 u100 100) u107 107)⟩,⟨Z3427,(R Z7250 u28 28),Z3427,Z3427⟩⟩,⟨⟨Z811,Z5032,Z811,Z811⟩,⟨(R u65 Z1695 65),Z5714,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),Z6576,(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩,⟨Z3824,(R Z7596 u28 28),Z3824,Z3824⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4014 u107 107),(R Z7740 u28 28),(R u1 Z13 1)⟩,⟨(R u84 Z894 84),Z5204,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1746,Z5748,Z1746,Z1746⟩,⟨(R u116 Z2647 116),Z6714,(R u116 Z2647 116),(R u116 Z2647 116)⟩⟩,⟨⟨Z288,(R Z4518 u107 107),Z288,Z288⟩,⟨(R u85 Z1103 85),(R Z5352 u100 100),(R u85 Z1103 85),(R u85 Z1103 85)⟩,⟨Z1931,(R (R Z5846 u63 63) u127 127),Z1931,Z1931⟩,⟨(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184),Z6833,(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184),(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184)⟩⟩,⟨⟨Z461,(R Z4790 u107 107),Z461,Z461⟩,⟨Z1288,(R (R Z5472 u63 63) u127 127),Z1288,Z1288⟩,⟨(R (R Z2187 u74 74) u110 110),Z6100,(R (R Z2187 u74 74) u110 110),(R (R Z2187 u74 74) u110 110)⟩,⟨(R u126 Z3204 126),(R Z7047 u74 74),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z653,(R (R Z4936 u63 63) u127 127),Z653,Z653⟩,⟨(R Z1496 u94 94),(R (R Z5649 u63 63) u127 127),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2406,Z6376,Z2406,Z2406⟩,⟨Z3505,Z7346,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R Z4118 u63 63) u127 127),Z7769,(R (R u65 Z34 65) u69 69)⟩,⟨Z935,(R (R (R Z5257 u63 63) u100 100) u127 127),Z935,Z935⟩,⟨Z1779,Z5768,Z1779,Z1779⟩,⟨(R u116 (R u84 Z2707 84) 116),(R Z6740 u74 74),(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩⟩,⟨⟨(R u7 Z312 7),(R Z4594 u107 107),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u71 Z1165 71),Z5377,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u40 (R u7 Z1987 7) 40),(R (R Z5871 u63 63) u127 127),(R u40 (R u7 Z1987 7) 40),(R u40 (R u7 Z1987 7) 40)⟩,⟨(R u121 Z2952 121),Z6856,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R Z544 u107 107),(R Z4842 u100 100),(R Z544 u107 107),(R Z544 u107 107)⟩,⟨Z1361,(R (R Z5505 u63 63) u127 127),Z1361,Z1361⟩,⟨Z2246,(R Z6148 u74 74),Z2246,Z2246⟩,⟨Z3326,(R (R Z7118 u28 28) u74 74),Z3326,Z3326⟩⟩,⟨⟨(R u7 Z713 7),Z4975,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1591,(R (R (R Z5671 u63 63) u100 100) u127 127),Z1591,Z1591⟩,⟨(R u40 Z2463 40),Z6428,(R u40 Z2463 40),(R u40 Z2463 40)⟩,⟨Z3642,(R (R Z7446 u28 28) u80 80),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4274,Z7827,(R u65 Z68 65)⟩,⟨(R u116 (R u84 Z1005 84) 116),(R (R (R Z5284 u63 63) u107 107) u127 127),(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨(R u40 Z1829 40),(R (R Z5788 u63 63) u127 127),(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨(R u126 Z2806 126),(R Z6764 u80 80),(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨Z334,Z4662,Z334,Z334⟩,⟨Z1212,(R (R Z5402 u63 63) u127 127),Z1212,Z1212⟩,⟨(R u40 Z2038 40),(R Z5990 u28 28),(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z6893 u74 74),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z582,Z4866,Z582,Z582⟩,⟨Z1391,Z5560,Z1391,Z1391⟩,⟨Z2262,(R Z6236 u80 80),Z2262,Z2262⟩,⟨Z3384,(R Z7167 u74 74),Z3384,Z3384⟩⟩,⟨⟨Z768,Z5010,Z768,Z768⟩,⟨(R (R Z1653 u80 80) u94 94),(R Z5696 u100 100),(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,⟨(R u121 Z2541 121),(R Z6536 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3725,(R Z7528 u28 28),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4430,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u85 Z1056 85),(R (R Z5309 u63 63) u127 127),(R u85 Z1056 85),(R u85 Z1056 85)⟩,⟨Z1900,(R (R (R Z5816 u63 63) u107 107) u127 127),Z1900,Z1900⟩,⟨Z2848,(R Z6796 u28 28),Z2848,Z2848⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4731 u63 63) u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u57 Z1239 57),(R Z5446 u100 100),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2115 121),(R Z6032 u74 74),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64) u188 188),Z6964,(R (R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64) u188 188),(R (R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z625,Z4891,Z625,Z625⟩,⟨(R u84 Z1434 84),Z5598,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨Z2310,(R Z6316 u80 80),Z2310,Z2310⟩,⟨Z3443,(R Z7256 u28 28),Z3443,Z3443⟩⟩,⟨⟨(R u65 Z840 65),Z5038,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1703 65),(R Z5723 u107 107),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u116 Z2598 116),Z6600,(R u116 Z2598 116),(R u116 Z2598 116)⟩,⟨Z3868,Z7614,Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4038,(R Z7745 u28 28),(R u1 Z17 1)⟩,⟨(R u84 Z902 84),(R Z5210 u100 100),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1758,(R (R Z5752 u63 63) u127 127),Z1758,Z1758⟩,⟨Z2655,Z6720,Z2655,Z2655⟩⟩,⟨⟨Z292,(R Z4554 u107 107),Z292,Z292⟩,⟨Z1118,(R Z5361 u100 100),Z1118,Z1118⟩,⟨Z1957,(R (R Z5852 u63 63) u127 127),Z1957,Z1957⟩,⟨(R u116 Z2922 116),(R Z6840 u28 28),(R u116 Z2922 116),(R u116 Z2922 116)⟩⟩,⟨⟨Z499,(R (R Z4798 u63 63) u127 127),Z499,Z499⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z5484,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2198,(R (R Z6112 u74 74) u80 80),Z2198,Z2198⟩,⟨(R u126 Z3303 126),(R Z7061 u74 74),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),Z4947,(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨Z1556,(R Z5656 u100 100),Z1556,Z1556⟩,⟨(R Z2426 u63 63),Z6392,(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3547,Z7367,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4215,Z7778,(R u1 Z38 1)⟩,⟨(R Z942 u20 20),Z5266,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1791,Z5775,Z1791,Z1791⟩,⟨Z2731,(R Z6745 u74 74),Z2731,Z2731⟩⟩,⟨⟨(R u7 Z317 7),(R Z4614 u107 107),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1172 71),(R (R Z5381 u63 63) u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u7 Z1995 7),(R Z5960 u74 74),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2956 121),Z6866,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z548,(R Z4846 u100 100),Z548,Z548⟩,⟨Z1375,Z5517,Z1375,Z1375⟩,⟨Z2250,(R Z6176 u80 80),Z2250,Z2250⟩,⟨Z3352,(R (R Z7129 u28 28) u74 74),Z3352,Z3352⟩⟩,⟨⟨(R u7 Z720 7),(R Z4979 u100 100),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1603 u127 127),(R (R Z5677 u100 100) u107 107),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R (R Z2501 u104 104) u110 110),(R Z6494 u28 28),(R (R Z2501 u104 104) u110 110),(R (R Z2501 u104 104) u110 110)⟩,⟨Z3649,(R Z7454 u80 80),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4291,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u116 (R u84 Z1009 84) 116),Z5292,(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨Z1871,(R Z5798 u107 107),Z1871,Z1871⟩,⟨(R u126 Z2813 126),Z6772,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u40 (R u7 Z338 7) 40),(R (R Z4671 u63 63) u127 127),(R u40 (R u7 Z338 7) 40),(R u40 (R u7 Z338 7) 40)⟩,⟨(R u84 Z1219 84),Z5409,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u40 Z2047 40),Z5998,(R u40 Z2047 40),(R u40 Z2047 40)⟩,⟨(R u57 Z3022 57),(R Z6898 u74 74),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R (R Z595 u74 74) u80 80),(R Z4871 u107 107),(R (R Z595 u74 74) u80 80),(R (R Z595 u74 74) u80 80)⟩,⟨(R u84 Z1422 84),(R (R Z5571 u63 63) u127 127),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2280,(R Z6256 u28 28),Z2280,Z2280⟩,⟨Z3390,(R Z7195 u80 80),Z3390,Z3390⟩⟩,⟨⟨Z775,Z5017,Z775,Z775⟩,⟨(R (R Z1658 u80 80) u94 94),(R Z5702 u100 100),(R (R Z1658 u80 80) u94 94),(R (R Z1658 u80 80) u94 94)⟩,⟨(R u121 Z2548 121),(R Z6548 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3732,(R Z7578 u28 28),Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R Z189 u100 100),(R Z4470 u100 100),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R u85 Z1067 85),(R Z5315 u100 100),(R u85 Z1067 85),(R u85 Z1067 85)⟩,⟨Z1908,(R (R Z5827 u63 63) u127 127),Z1908,Z1908⟩,⟨Z2854,Z6807,Z2854,Z2854⟩⟩,⟨⟨(R u65 Z424 65),Z4745,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u57 Z1248 57),(R (R (R Z5453 u63 63) u100 100) u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2128 121),Z6046,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u116 Z3114 116),(R Z6994 u28 28),(R u116 Z3114 116),(R u116 Z3114 116)⟩⟩,⟨⟨Z631,(R (R Z4897 u63 63) u127 127),Z631,Z631⟩,⟨(R u84 Z1438 84),Z5611,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),(R Z6328 u80 80),(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,⟨Z3469,Z7265,Z3469,Z3469⟩⟩,⟨⟨(R u85 (R u65 Z849 65) 85),Z5044,(R u85 (R u65 Z849 65) 85),(R u85 (R u65 Z849 65) 85)⟩,⟨Z1718,(R (R Z5731 u63 63) u127 127),Z1718,Z1718⟩,⟨Z2613,Z6628,Z2613,Z2613⟩,⟨Z3931,(R Z7694 u28 28),Z3931,Z3931⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3974,Z7715,(R u1 Z4 1)⟩,⟨Z864,Z5052,Z864,Z864⟩,⟨Z1729,Z5740,Z1729,Z1729⟩,⟨(R (R Z2634 u52 52) u179 179),Z6652,(R (R Z2634 u52 52) u179 179),(R (R Z2634 u52 52) u179 179)⟩⟩,⟨⟨Z267,(R Z4482 u100 100),Z267,Z267⟩,⟨(R u85 (R Z1075 u69 69) 85),Z5333,(R u85 (R Z1075 u69 69) 85),(R u85 (R Z1075 u69 69) 85)⟩,⟨(R Z1920 u69 69),(R (R Z5837 u63 63) u127 127),(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨(R Z2873 u127 127),Z6812,(R Z2873 u127 127),(R Z2873 u127 127)⟩⟩,⟨⟨Z446,Z4768,Z446,Z446⟩,⟨(R u121 Z1271 121),(R (R Z5463 u63 63) u127 127),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),(R Z6062 u28 28),(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,⟨(R u126 (R u121 Z3155 121) 126),Z7006,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨Z644,(R (R Z4903 u63 63) u127 127),Z644,Z644⟩,⟨(R (R (R (R Z1469 u21 21) u30 30) u61 61) u157 157),(R (R (R Z5624 u63 63) u107 107) u127 127),(R (R (R (R Z1469 u21 21) u30 30) u61 61) u157 157),(R (R (R (R Z1469 u21 21) u30 30) u61 61) u157 157)⟩,⟨(R Z2342 u110 110),Z6358,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3488,Z7279,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z4074 u100 100),(R Z7753 u28 28),(R u65 Z23 65)⟩,⟨Z907,Z5220,Z907,Z907⟩,⟨Z1763,(R Z5759 u107 107),Z1763,Z1763⟩,⟨(R u116 Z2693 116),Z6728,(R u116 Z2693 116),(R u116 Z2693 116)⟩⟩,⟨⟨(R Z297 u69 69),Z4567,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u7 Z1137 7),Z5369,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R Z1974 u104 104) u110 110),(R (R Z5859 u63 63) u127 127),(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,⟨(R u57 Z2945 57),(R Z6847 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z518,Z4828,Z518,Z518⟩,⟨Z1341,Z5494,Z1341,Z1341⟩,⟨(R Z2210 u171 171),(R Z6128 u74 74),(R Z2210 u171 171),(R Z2210 u171 171)⟩,⟨Z3317,(R (R Z7075 u74 74) u80 80),Z3317,Z3317⟩⟩,⟨⟨(R (R (R (R Z701 u74 74) u80 80) u94 94) u110 110),Z4958,(R (R (R (R Z701 u74 74) u80 80) u94 94) u110 110),(R (R (R (R Z701 u74 74) u80 80) u94 94) u110 110)⟩,⟨(R Z1579 u63 63),(R (R (R Z5662 u63 63) u100 100) u127 127),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R (R Z2450 u107 107) u127 127),(R Z6410 u28 28),(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,⟨Z3611,(R Z7404 u80 80),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4243,Z7795,(R u1 Z43 1)⟩,⟨Z969,Z5274,Z969,Z969⟩,⟨(R Z1817 u107 107),Z5780,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2757,(R Z6754 u28 28),Z2757,Z2757⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4647 u63 63) u127 127),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1197,(R (R (R Z5389 u63 63) u107 107) u127 127),Z1197,Z1197⟩,⟨(R u71 Z2019 71),(R Z5972 u80 80),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2961 121),(R Z6885 u74 74),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z557,Z4853,Z557,Z557⟩,⟨Z1384,Z5544,Z1384,Z1384⟩,⟨Z2255,(R Z6194 u28 28),Z2255,Z2255⟩,⟨Z3372,(R Z7141 u74 74),Z3372,Z3372⟩⟩,⟨⟨(R u71 Z745 71),(R Z4992 u100 100),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R Z5686 u63 63) u100 100) u127 127),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2507,Z6508,Z2507,Z2507⟩,⟨Z3670,(R Z7471 u80 80),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4311 u63 63) u127 127),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u116 (R u84 Z1014 84) 116),(R (R Z5297 u63 63) u127 127),(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨Z1893,(R Z5805 u107 107),Z1893,Z1893⟩,⟨Z2825,(R (R Z6783 u28 28) u80 80),Z2825,Z2825⟩⟩,⟨⟨(R u40 (R u7 Z343 7) 40),(R (R Z4707 u63 63) u127 127),(R u40 (R u7 Z343 7) 40),(R u40 (R u7 Z343 7) 40)⟩,⟨Z1224,(R (R Z5416 u63 63) u127 127),Z1224,Z1224⟩,⟨(R u40 Z2054 40),Z6014,(R u40 Z2054 40),(R u40 Z2054 40)⟩,⟨(R u121 Z3048 121),Z6925,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z609,Z4881,Z609,Z609⟩,⟨Z1427,(R (R Z5583 u63 63) u127 127),Z1427,Z1427⟩,⟨(R (R Z2290 u100 100) u107 107),Z6284,(R (R Z2290 u100 100) u107 107),(R (R Z2290 u100 100) u107 107)⟩,⟨Z3420,Z7241,Z3420,Z3420⟩⟩,⟨⟨Z782,(R Z5025 u107 107),Z782,Z782⟩,⟨(R u65 Z1689 65),(R (R (R Z5707 u63 63) u100 100) u127 127),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2570,(R Z6568 u28 28),Z2570,Z2570⟩,⟨Z3757,(R Z7591 u28 28),Z3757,Z3757⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4006,(R Z7735 u28 28),(R u1 Z9 1)⟩,⟨(R Z887 u20 20),(R (R Z5056 u63 63) u127 127),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1738,Z5745,Z1738,Z1738⟩,⟨(R u116 Z2644 116),Z6700,(R u116 Z2644 116),(R u116 Z2644 116)⟩⟩,⟨⟨Z271,(R Z4499 u100 100),Z271,Z271⟩,⟨(R (R (R (R Z1100 u21 21) u30 30) u54 54) u150 150),(R Z5340 u100 100),(R (R (R (R Z1100 u21 21) u30 30) u54 54) u150 150),(R (R (R (R Z1100 u21 21) u30 30) u54 54) u150 150)⟩,⟨Z1924,Z5841,Z1924,Z1924⟩,⟨(R Z2877 u127 127),(R Z6829 u28 28),(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨Z457,Z4782,Z457,Z457⟩,⟨(R u121 Z1279 121),Z5469,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2164,Z6076,Z2164,Z2164⟩,⟨(R u126 Z3197 126),(R (R Z7038 u74 74) u80 80),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R Z650 u69 69),Z4933,(R Z650 u69 69),(R Z650 u69 69)⟩,⟨Z1485,(R (R Z5637 u63 63) u127 127),Z1485,Z1485⟩,⟨Z2347,Z6368,Z2347,Z2347⟩,⟨Z3500,(R Z7303 u80 80),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4094,(R Z7763 u28 28),(R u65 Z31 65)⟩,⟨Z915,(R (R Z5249 u100 100) u107 107),Z915,Z915⟩,⟨Z1770,Z5764,Z1770,Z1770⟩,⟨(R u116 (R u84 Z2699 84) 116),(R Z6735 u74 74),(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩⟩,⟨⟨(R u7 Z306 7),Z4583,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1149 7),(R Z5373 u107 107),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u40 (R u7 Z1981 7) 40),(R (R Z5867 u63 63) u127 127),(R u40 (R u7 Z1981 7) 40),(R u40 (R u7 Z1981 7) 40)⟩,⟨(R u121 Z2949 121),Z6852,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z540,(R Z4838 u100 100),Z540,Z540⟩,⟨Z1358,(R (R Z5498 u63 63) u127 127),Z1358,Z1358⟩,⟨Z2243,(R Z6142 u74 74),Z2243,Z2243⟩,⟨Z3322,(R (R Z7097 u28 28) u74 74),Z3322,Z3322⟩⟩,⟨⟨Z705,(R (R Z4965 u63 63) u127 127),Z705,Z705⟩,⟨Z1584,(R Z5668 u100 100),Z1584,Z1584⟩,⟨Z2454,Z6420,Z2454,Z2454⟩,⟨Z3635,(R Z7437 u80 80),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4266 u100 100),Z7819,(R u65 Z64 65)⟩,⟨(R u84 Z1002 84),(R Z5279 u107 107),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u40 Z1823 40),Z5784,(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨Z2766,Z6760,Z2766,Z2766⟩⟩,⟨⟨(R u71 Z331 71),Z4658,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1206,(R (R Z5396 u63 63) u127 127),Z1206,Z1206⟩,⟨(R Z2024 u104 104),Z5980,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6890 u74 74),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R (R Z569 u28 28) u140 140),Z4861,(R (R Z569 u28 28) u140 140),(R (R Z569 u28 28) u140 140)⟩,⟨Z1388,(R (R Z5550 u63 63) u127 127),Z1388,Z1388⟩,⟨Z2259,Z6212,Z2259,Z2259⟩,⟨Z3378,(R Z7154 u74 74),Z3378,Z3378⟩⟩,⟨⟨(R u71 Z751 71),(R (R (R Z5001 u63 63) u100 100) u127 127),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1639,(R Z5693 u100 100),Z1639,Z1639⟩,⟨(R u57 Z2518 57),Z6530,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3692,(R Z7523 u28 28),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4391,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u85 Z1051 85),Z5305,(R u85 Z1051 85),(R u85 Z1051 85)⟩,⟨Z1897,(R (R (R Z5813 u63 63) u107 107) u127 127),Z1897,Z1897⟩,⟨Z2831,(R Z6789 u80 80),Z2831,Z2831⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4727 u63 63) u127 127),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1228,(R Z5431 u100 100),Z1228,Z1228⟩,⟨(R u57 Z2089 57),Z6026,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R (R (R Z3092 u52 52) u58 58) u64 64) u188 188),(R Z6939 u80 80),(R (R (R (R Z3092 u52 52) u58 58) u64 64) u188 188),(R (R (R (R Z3092 u52 52) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z620,Z4887,Z620,Z620⟩,⟨(R u84 Z1431 84),(R (R Z5589 u100 100) u107 107),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R Z2294 u100 100),(R Z6308 u80 80),(R Z2294 u100 100),(R Z2294 u100 100)⟩,⟨Z3428,(R Z7251 u28 28),Z3428,Z3428⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z5035 u63 63) u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1698 65),Z5715,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178),Z6578,(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178)⟩,⟨Z3825,Z7598,Z3825,Z3825⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4019,(R Z7741 u28 28),(R u1 Z14 1)⟩,⟨Z897,Z5205,Z897,Z897⟩,⟨Z1755,(R (R Z5749 u63 63) u127 127),Z1755,Z1755⟩,⟨(R u116 Z2649 116),Z6715,(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨Z289,Z4526,Z289,Z289⟩,⟨(R u85 Z1105 85),(R (R Z5354 u100 100) u107 107),(R u85 Z1105 85),(R u85 Z1105 85)⟩,⟨(R u40 Z1937 40),(R (R Z5849 u63 63) u127 127),(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R u116 Z2905 116),Z6835,(R u116 Z2905 116),(R u116 Z2905 116)⟩⟩,⟨⟨Z462,Z4793,Z462,Z462⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R Z5474 u107 107),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R (R Z2188 u74 74) u110 110),(R Z6104 u74 74),(R (R Z2188 u74 74) u110 110),(R (R Z2188 u74 74) u110 110)⟩,⟨(R u126 (R (R Z3210 u94 94) u110 110) 126),(R Z7049 u74 74),(R u126 (R (R Z3210 u94 94) u110 110) 126),(R u126 (R (R Z3210 u94 94) u110 110) 126)⟩⟩,⟨⟨Z654,(R Z4940 u100 100),Z654,Z654⟩,⟨Z1553,(R (R Z5651 u63 63) u127 127),Z1553,Z1553⟩,⟨Z2414,Z6380,Z2414,Z2414⟩,⟨Z3506,(R Z7353 u28 28),Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4119 u63 63) u127 127),Z7772,Z35⟩,⟨(R Z938 u20 20),Z5261,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1787,Z5770,Z1787,Z1787⟩,⟨(R u116 (R u84 Z2710 84) 116),(R Z6741 u74 74),(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4595 u107 107),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u85 (R u71 Z1167 71) 85),Z5378,(R u85 (R u71 Z1167 71) 85),(R u85 (R u71 Z1167 71) 85)⟩,⟨(R u7 Z1990 7),(R (R Z5872 u63 63) u127 127),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2953 121),Z6859,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R Z545 u107 107),(R Z4843 u100 100),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R (R Z1364 u28 28) u155 155),(R (R Z5507 u63 63) u127 127),(R (R Z1364 u28 28) u155 155),(R (R Z1364 u28 28) u155 155)⟩,⟨Z2247,(R Z6160 u74 74),Z2247,Z2247⟩,⟨Z3327,(R Z7121 u74 74),Z3327,Z3327⟩⟩,⟨⟨(R u7 Z714 7),Z4976,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1600,(R (R Z5673 u100 100) u107 107),Z1600,Z1600⟩,⟨(R u40 Z2472 40),Z6440,(R u40 Z2472 40),(R u40 Z2472 40)⟩,⟨Z3644,(R (R Z7449 u28 28) u80 80),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4275,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u116 (R u84 Z1006 84) 116),Z5285,(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨(R u40 Z1831 40),(R Z5794 u107 107),(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R u126 Z2807 126),Z6766,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u7 Z335 7),Z4666,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u84 Z1213 84),Z5404,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u40 Z2041 40),(R Z5992 u28 28),(R u40 Z2041 40),(R u40 Z2041 40)⟩,⟨Z3018,(R Z6894 u74 74),Z3018,Z3018⟩⟩,⟨⟨Z592,(R (R Z4867 u63 63) u127 127),Z592,Z592⟩,⟨Z1392,Z5562,Z1392,Z1392⟩,⟨Z2264,Z6240,Z2264,Z2264⟩,⟨Z3385,Z7181,Z3385,Z3385⟩⟩,⟨⟨Z770,(R (R Z5011 u63 63) u127 127),Z770,Z770⟩,⟨(R Z1654 u94 94),(R (R (R Z5697 u63 63) u100 100) u127 127),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R u121 Z2542 121),(R Z6538 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3726,(R Z7530 u28 28),Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u84 Z179 84),(R Z4434 u107 107),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u85 Z1058 85),Z5310,(R u85 Z1058 85),(R u85 Z1058 85)⟩,⟨Z1902,Z5818,Z1902,Z1902⟩,⟨(R Z2850 u63 63),Z6798,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R u1 Z392 1),Z4734,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u57 Z1242 57),(R Z5447 u100 100),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2117 121),Z6036,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u116 Z3102 116),Z6967,(R u116 Z3102 116),(R u116 Z3102 116)⟩⟩,⟨⟨Z626,Z4892,Z626,Z626⟩,⟨(R u84 Z1435 84),Z5606,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2313,(R Z6322 u80 80),Z2313,Z2313⟩,⟨Z3445,Z7258,Z3445,Z3445⟩⟩,⟨⟨(R u85 (R u65 Z843 65) 85),Z5040,(R u85 (R u65 Z843 65) 85),(R u85 (R u65 Z843 65) 85)⟩,⟨(R u65 Z1704 65),(R (R (R Z5724 u63 63) u107 107) u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u116 Z2599 116),Z6602,(R u116 Z2599 116),(R u116 Z2599 116)⟩,⟨Z3895,Z7615,Z3895,Z3895⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4042,(R Z7747 u28 28),(R u1 Z18 1)⟩,⟨(R u84 Z903 84),Z5214,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R Z1759 u100 100),(R Z5754 u107 107),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2656,(R Z6721 u28 28),Z2656,Z2656⟩⟩,⟨⟨Z293,(R Z4555 u107 107),Z293,Z293⟩,⟨Z1121,(R (R (R Z5362 u63 63) u100 100) u127 127),Z1121,Z1121⟩,⟨Z1960,Z5853,Z1960,Z1960⟩,⟨(R Z2928 u104 104),(R Z6841 u28 28),(R Z2928 u104 104),(R Z2928 u104 104)⟩⟩,⟨⟨Z500,Z4800,Z500,Z500⟩,⟨(R Z1336 u94 94),(R (R Z5487 u63 63) u127 127),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2204,(R Z6114 u74 74),Z2204,Z2204⟩,⟨(R u126 Z3304 126),(R Z7064 u74 74),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),Z4948,(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨Z1558,(R Z5658 u100 100),Z1558,Z1558⟩,⟨Z2429,Z6398,Z2429,Z2429⟩,⟨Z3548,Z7370,Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4218 u107 107),Z7779,(R u1 Z39 1)⟩,⟨Z943,(R (R Z5267 u63 63) u127 127),Z943,Z943⟩,⟨(R (R Z1813 u100 100) u107 107),Z5776,(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),(R Z6749 u80 80),(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u71 Z319 71),(R (R (R Z4618 u63 63) u107 107) u127 127),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1174 71),(R Z5384 u107 107),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u7 Z1996 7),Z5962,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2957 121),Z6871,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z550,(R Z4847 u100 100),Z550,Z550⟩,⟨Z1377,(R (R Z5520 u63 63) u127 127),Z1377,Z1377⟩,⟨Z2251,Z6178,Z2251,Z2251⟩,⟨Z3353,(R (R Z7130 u28 28) u74 74),Z3353,Z3353⟩⟩,⟨⟨(R u7 Z722 7),Z4985,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1604 u127 127),(R (R Z5678 u100 100) u107 107),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R (R (R Z2502 u80 80) u104 104) u110 110),(R Z6496 u28 28),(R (R (R Z2502 u80 80) u104 104) u110 110),(R (R (R Z2502 u80 80) u104 104) u110 110)⟩,⟨Z3651,(R Z7457 u80 80),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4299,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z1010 84),Z5293,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1876,(R Z5800 u107 107),Z1876,Z1876⟩,⟨(R u126 Z2815 126),Z6776,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u7 Z339 7),Z4679,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u84 Z1220 84),Z5410,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u40 Z2048 40),Z6002,(R u40 Z2048 40),(R u40 Z2048 40)⟩,⟨(R u57 Z3032 57),(R Z6900 u74 74),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R Z597 u80 80),(R Z4874 u107 107),(R Z597 u80 80),(R Z597 u80 80)⟩,⟨Z1423,Z5575,Z1423,Z1423⟩,⟨Z2281,Z6260,Z2281,Z2281⟩,⟨Z3412,(R Z7198 u80 80),Z3412,Z3412⟩⟩,⟨⟨Z777,Z5018,Z777,Z777⟩,⟨Z1659,(R Z5703 u100 100),Z1659,Z1659⟩,⟨(R u121 Z2550 121),(R Z6554 u28 28),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3750,Z7581,Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4474 u100 100),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u85 (R Z1070 u69 69) 85),Z5317,(R u85 (R Z1070 u69 69) 85),(R u85 (R Z1070 u69 69) 85)⟩,⟨Z1909,(R (R Z5831 u63 63) u127 127),Z1909,Z1909⟩,⟨Z2855,(R Z6808 u28 28),Z2855,Z2855⟩⟩,⟨⟨(R u65 Z427 65),Z4746,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u57 Z1251 57),Z5454,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R Z2131 u107 107),Z6048,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R u116 Z3115 116),(R Z6995 u28 28),(R u116 Z3115 116),(R u116 Z3115 116)⟩⟩,⟨⟨Z632,Z4899,Z632,Z632⟩,⟨Z1439,Z5615,Z1439,Z1439⟩,⟨Z2332,(R Z6340 u80 80),Z2332,Z2332⟩,⟨Z3470,Z7268,Z3470,Z3470⟩⟩,⟨⟨(R u65 Z851 65),Z5045,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1720,Z5734,Z1720,Z1720⟩,⟨Z2626,Z6630,Z2626,Z2626⟩,⟨(R Z3939 u107 107),(R Z7696 u28 28),(R Z3939 u107 107),(R Z3939 u107 107)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3982,Z7727,(R u1 Z5 1)⟩,⟨Z873,(R (R Z5053 u63 63) u127 127),Z873,Z873⟩,⟨Z1732,Z5741,Z1732,Z1732⟩,⟨(R (R Z2635 u52 52) u179 179),Z6664,(R (R Z2635 u52 52) u179 179),(R (R Z2635 u52 52) u179 179)⟩⟩,⟨⟨Z268,(R Z4486 u100 100),Z268,Z268⟩,⟨Z1076,Z5334,Z1076,Z1076⟩,⟨(R Z1921 u69 69),Z5838,(R Z1921 u69 69),(R Z1921 u69 69)⟩,⟨Z2874,Z6814,Z2874,Z2874⟩⟩,⟨⟨Z452,Z4774,Z452,Z452⟩,⟨(R u121 Z1274 121),Z5466,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),(R Z6064 u28 28),(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z7018,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R Z646 u69 69),Z4921,(R Z646 u69 69),(R Z646 u69 69)⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),Z5625,(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨(R Z2344 u110 110),Z6360,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3489,(R (R Z7297 u28 28) u80 80),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4079,(R Z7755 u28 28),(R u65 Z25 65)⟩,⟨Z908,(R (R Z5221 u63 63) u127 127),Z908,Z908⟩,⟨(R Z1764 u100 100),(R (R (R Z5760 u63 63) u107 107) u127 127),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R u116 Z2694 116),(R Z6731 u74 74),(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨(R Z298 u69 69),Z4570,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u7 Z1139 7),Z5370,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z1975 u110 110),(R (R Z5861 u63 63) u127 127),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u57 Z2946 57),Z6848,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z519,Z4832,Z519,Z519⟩,⟨Z1352,Z5495,Z1352,Z1352⟩,⟨(R Z2212 u171 171),(R (R Z6132 u28 28) u74 74),(R Z2212 u171 171),(R Z2212 u171 171)⟩,⟨Z3318,(R (R Z7078 u74 74) u80 80),Z3318,Z3318⟩⟩,⟨⟨(R (R (R Z702 u80 80) u94 94) u110 110),Z4960,(R (R (R Z702 u80 80) u94 94) u110 110),(R (R (R Z702 u80 80) u94 94) u110 110)⟩,⟨Z1580,(R (R Z5663 u100 100) u107 107),Z1580,Z1580⟩,⟨(R Z2451 u127 127),(R Z6412 u28 28),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3613,(R (R Z7413 u28 28) u80 80),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4246,Z7799,(R u1 Z44 1)⟩,⟨(R u84 Z997 84),Z5275,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u40 Z1819 40),Z5781,(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R u85 Z2758 85),Z6756,(R u85 Z2758 85),(R u85 Z2758 85)⟩⟩,⟨⟨(R u71 Z328 71),Z4650,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1202,Z5390,Z1202,Z1202⟩,⟨(R u71 Z2021 71),Z5974,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2962 121),(R (R Z6886 u74 74) u80 80),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z559,Z4856,Z559,Z559⟩,⟨Z1385,Z5545,Z1385,Z1385⟩,⟨Z2256,(R Z6196 u28 28),Z2256,Z2256⟩,⟨Z3373,(R Z7142 u74 74),Z3373,Z3373⟩⟩,⟨⟨(R u71 Z746 71),(R Z4996 u100 100),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R Z5687 u100 100),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u57 Z2509 57),Z6510,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3689,(R Z7483 u80 80),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4319,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u116 (R u84 Z1015 84) 116),Z5299,(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨Z1894,(R (R (R Z5806 u63 63) u107 107) u127 127),Z1894,Z1894⟩,⟨Z2826,(R Z6785 u80 80),Z2826,Z2826⟩⟩,⟨⟨(R u40 (R u7 Z344 7) 40),Z4711,(R u40 (R u7 Z344 7) 40),(R u40 (R u7 Z344 7) 40)⟩,⟨(R u84 Z1225 84),(R (R Z5417 u63 63) u127 127),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u40 Z2055 40),Z6016,(R u40 Z2055 40),(R u40 Z2055 40)⟩,⟨(R u121 Z3059 121),Z6928,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z612,(R (R Z4882 u63 63) u127 127),Z612,Z612⟩,⟨(R u84 Z1428 84),(R (R Z5585 u63 63) u127 127),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R Z2291 u107 107),Z6292,(R Z2291 u107 107),(R Z2291 u107 107)⟩,⟨Z3422,(R Z7248 u28 28),Z3422,Z3422⟩⟩,⟨⟨Z783,(R Z5027 u107 107),Z783,Z783⟩,⟨(R u65 Z1692 65),Z5712,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178),Z6572,(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178)⟩,⟨Z3818,(R Z7593 u28 28),Z3818,Z3818⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4010,(R Z7737 u28 28),(R u1 Z11 1)⟩,⟨(R u84 Z891 84),Z5198,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1743,(R (R Z5746 u63 63) u127 127),Z1743,Z1743⟩,⟨(R u116 Z2645 116),Z6708,(R u116 Z2645 116),(R u116 Z2645 116)⟩⟩,⟨⟨Z286,(R Z4507 u100 100),Z286,Z286⟩,⟨(R (R (R (R Z1101 u21 21) u30 30) u54 54) u150 150),Z5348,(R (R (R (R Z1101 u21 21) u30 30) u54 54) u150 150),(R (R (R (R Z1101 u21 21) u30 30) u54 54) u150 150)⟩,⟨(R u40 Z1925 40),(R (R Z5842 u63 63) u127 127),(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨Z2878,Z6831,Z2878,Z2878⟩⟩,⟨⟨Z458,(R (R Z4783 u63 63) u127 127),Z458,Z458⟩,⟨(R u121 Z1280 121),Z5470,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2183 u110 110),Z6080,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R u126 Z3200 126),(R (R Z7043 u28 28) u74 74),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R Z651 u69 69),Z4934,(R Z651 u69 69),(R Z651 u69 69)⟩,⟨(R u85 Z1487 85),(R (R Z5642 u63 63) u127 127),(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2401,Z6370,Z2401,Z2401⟩,⟨Z3501,(R Z7322 u28 28),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4098,(R Z7765 u28 28),(R u65 Z32 65)⟩,⟨Z917,(R Z5254 u100 100),Z917,Z917⟩,⟨Z1771,Z5765,Z1771,Z1771⟩,⟨(R u116 (R u84 Z2701 84) 116),(R Z6737 u74 74),(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z4586 u63 63) u127 127),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u85 (R u71 Z1158 71) 85),Z5375,(R u85 (R u71 Z1158 71) 85),(R u85 (R u71 Z1158 71) 85)⟩,⟨(R u40 (R u7 Z1984 7) 40),(R (R Z5868 u63 63) u127 127),(R u40 (R u7 Z1984 7) 40),(R u40 (R u7 Z1984 7) 40)⟩,⟨(R u121 Z2950 121),Z6853,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R Z541 u107 107),(R Z4839 u100 100),(R Z541 u107 107),(R Z541 u107 107)⟩,⟨Z1359,(R (R Z5502 u63 63) u127 127),Z1359,Z1359⟩,⟨Z2244,(R Z6144 u74 74),Z2244,Z2244⟩,⟨Z3324,(R Z7100 u74 74),Z3324,Z3324⟩⟩,⟨⟨(R u7 Z707 7),Z4972,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1585,(R Z5669 u100 100),Z1585,Z1585⟩,⟨(R u40 Z2459 40),Z6422,(R u40 Z2459 40),(R u40 Z2459 40)⟩,⟨Z3637,(R (R Z7444 u28 28) u80 80),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4267 u100 100),Z7820,(R u65 Z65 65)⟩,⟨(R u116 (R u84 Z1003 84) 116),(R Z5281 u107 107),(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨(R u40 Z1825 40),(R (R Z5785 u63 63) u127 127),(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R u126 Z2800 126),Z6761,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u71 Z332 71),Z4659,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1207 u20 20),Z5397,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u40 Z2035 40),Z5986,(R u40 Z2035 40),(R u40 Z2035 40)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R (R Z6891 u28 28) u74 74),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z580,Z4862,Z580,Z580⟩,⟨Z1389,(R Z5552 u107 107),Z1389,Z1389⟩,⟨Z2260,Z6224,Z2260,Z2260⟩,⟨Z3380,(R Z7155 u74 74),Z3380,Z3380⟩⟩,⟨⟨(R Z754 u80 80),Z5002,(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1641,(R Z5694 u100 100),Z1641,Z1641⟩,⟨(R u121 Z2535 121),Z6532,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3694,(R Z7524 u28 28),Z3694,Z3694⟩⟩⟩,⟨⟨⟨Z163,(R Z4422 u100 100),Z163,Z163⟩,⟨(R u85 Z1053 85),(R (R Z5306 u63 63) u127 127),(R u85 Z1053 85),(R u85 Z1053 85)⟩,⟨Z1898,(R Z5814 u107 107),Z1898,Z1898⟩,⟨Z2832,(R Z6790 u80 80),Z2832,Z2832⟩⟩,⟨⟨(R (R Z386 u80 80) u104 104),(R (R Z4729 u63 63) u127 127),(R (R Z386 u80 80) u104 104),(R (R Z386 u80 80) u104 104)⟩,⟨Z1232,(R (R Z5442 u63 63) u127 127),Z1232,Z1232⟩,⟨(R u57 Z2095 57),Z6028,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64) u188 188),(R Z6942 u80 80),(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64) u188 188),(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z621,(R (R Z4888 u63 63) u127 127),Z621,Z621⟩,⟨Z1432,(R Z5591 u100 100),Z1432,Z1432⟩,⟨Z2295,(R (R Z6310 u28 28) u80 80),Z2295,Z2295⟩,⟨Z3430,(R Z7253 u28 28),Z3430,Z3430⟩⟩,⟨⟨(R u1 Z825 1),Z5036,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u65 Z1700 65),(R (R Z5716 u63 63) u127 127),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u116 Z2589 116),Z6580,(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3854,Z7605,Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4022,(R Z7742 u28 28),(R u1 Z15 1)⟩,⟨Z899,Z5206,Z899,Z899⟩,⟨Z1756,Z5750,Z1756,Z1756⟩,⟨Z2651,(R Z6716 u80 80),Z2651,Z2651⟩⟩,⟨⟨Z290,Z4539,Z290,Z290⟩,⟨(R u85 Z1108 85),(R Z5359 u100 100),(R u85 Z1108 85),(R u85 Z1108 85)⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),Z5850,(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,⟨(R u116 Z2909 116),Z6836,(R u116 Z2909 116),(R u116 Z2909 116)⟩⟩,⟨⟨Z464,Z4794,Z464,Z464⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R Z5475 u107 107),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2194,(R Z6108 u74 74),Z2194,Z2194⟩,⟨(R u126 Z3301 126),(R (R Z7058 u28 28) u74 74),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨Z657,Z4941,Z657,Z657⟩,⟨Z1554,(R (R Z5652 u63 63) u127 127),Z1554,Z1554⟩,⟨Z2423,Z6386,Z2423,Z2423⟩,⟨Z3545,(R Z7355 u28 28),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4210,Z7775,(R u1 Z36 1)⟩,⟨(R Z940 u20 20),Z5264,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1788,Z5772,Z1788,Z1788⟩,⟨(R u116 (R Z2713 u100 100) 116),(R Z6742 u74 74),(R u116 (R Z2713 u100 100) 116),(R u116 (R Z2713 u100 100) 116)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4603 u107 107),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u85 (R u71 Z1169 71) 85),Z5379,(R u85 (R u71 Z1169 71) 85),(R u85 (R u71 Z1169 71) 85)⟩,⟨(R u7 Z1992 7),Z5954,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2954 121),Z6860,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z546,(R Z4844 u100 100),Z546,Z546⟩,⟨Z1372,(R (R Z5508 u63 63) u127 127),Z1372,Z1372⟩,⟨Z2248,(R Z6168 u74 74),Z2248,Z2248⟩,⟨Z3328,(R Z7124 u74 74),Z3328,Z3328⟩⟩,⟨⟨(R u7 Z716 7),Z4977,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1601 u127 127),(R (R Z5674 u100 100) u107 107),(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨(R (R (R Z2477 u46 46) u64 64) u176 176),Z6446,(R (R (R Z2477 u46 46) u64 64) u176 176),(R (R (R Z2477 u46 46) u64 64) u176 176)⟩,⟨Z3645,(R (R Z7450 u28 28) u80 80),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R Z87 u74 74),Z4283,(R Z87 u74 74),(R Z87 u74 74)⟩,⟨(R u84 Z1007 84),Z5288,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1833,(R (R (R Z5795 u63 63) u107 107) u127 127),Z1833,Z1833⟩,⟨(R u126 Z2809 126),(R Z6769 u28 28),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4669 u63 63) u127 127),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u84 Z1215 84),Z5406,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u40 Z2042 40),Z5994,(R u40 Z2042 40),(R u40 Z2042 40)⟩,⟨(R u57 Z3020 57),(R Z6895 u74 74),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R (R Z593 u74 74) u80 80),(R Z4869 u107 107),(R (R Z593 u74 74) u80 80),(R (R Z593 u74 74) u80 80)⟩,⟨Z1393,(R (R Z5565 u63 63) u127 127),Z1393,Z1393⟩,⟨Z2267,Z6244,Z2267,Z2267⟩,⟨Z3386,(R (R Z7192 u28 28) u80 80),Z3386,Z3386⟩⟩,⟨⟨Z771,Z5015,Z771,Z771⟩,⟨(R (R Z1655 u80 80) u94 94),(R Z5700 u100 100),(R (R Z1655 u80 80) u94 94),(R (R Z1655 u80 80) u94 94)⟩,⟨(R u121 Z2544 121),(R Z6542 u28 28),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3727,Z7548,Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4437,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u85 Z1060 85),(R (R Z5311 u63 63) u127 127),(R u85 Z1060 85),(R u85 Z1060 85)⟩,⟨Z1903,(R (R Z5822 u63 63) u127 127),Z1903,Z1903⟩,⟨(R Z2851 u63 63),Z6800,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R u1 Z395 1),(R Z4739 u100 100),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u57 Z1244 57),(R Z5448 u100 100),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u121 Z2119 121),Z6040,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u116 Z3105 116),Z6988,(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨Z628,(R (R Z4893 u63 63) u127 127),Z628,Z628⟩,⟨Z1436,(R (R Z5607 u63 63) u127 127),Z1436,Z1436⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),(R Z6324 u80 80),(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,⟨Z3446,Z7261,Z3446,Z3446⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z5041 u63 63) u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1706,Z5725,Z1706,Z1706⟩,⟨(R u116 Z2602 116),Z6614,(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3923,(R Z7690 u28 28),Z3923,Z3923⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4046 u63 63) u127 127),(R Z7748 u28 28),(R u65 Z19 65)⟩,⟨(R u84 Z904 84),Z5215,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R Z1760 u100 100),(R Z5755 u107 107),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2657,Z6724,Z2657,Z2657⟩⟩,⟨⟨(R Z294 u69 69),Z4559,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R Z1128 u94 94),Z5363,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z1969,Z5854,Z1969,Z1969⟩,⟨(R u57 Z2939 57),(R Z6842 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z503,(R (R Z4812 u63 63) u127 127),Z503,Z503⟩,⟨(R (R Z1337 u74 74) u94 94),Z5490,(R (R Z1337 u74 74) u94 94),(R (R Z1337 u74 74) u94 94)⟩,⟨Z2207,(R Z6116 u74 74),Z2207,Z2207⟩,⟨(R u126 Z3305 126),(R (R (R Z7072 u28 28) u74 74) u80 80),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),Z4949,(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨Z1564,(R Z5659 u100 100),Z1564,Z1564⟩,⟨Z2431,Z6400,Z2431,Z2431⟩,⟨Z3550,Z7377,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4226,Z7781,(R u1 Z40 1)⟩,⟨(R u84 Z945 84),(R Z5268 u107 107),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R Z1814 u100 100),Z5777,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R (R (R (R Z2741 u21 21) u54 54) u61 61) u181 181),Z6750,(R (R (R (R Z2741 u21 21) u54 54) u61 61) u181 181),(R (R (R (R Z2741 u21 21) u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u71 Z320 71),(R (R (R Z4619 u63 63) u107 107) u127 127),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1175 71),(R Z5386 u107 107),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u7 Z1997 7),Z5964,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2958 121),Z6878,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z551,(R (R (R Z4848 u63 63) u100 100) u127 127),Z551,Z551⟩,⟨Z1378,(R (R (R Z5531 u63 63) u100 100) u127 127),Z1378,Z1378⟩,⟨Z2252,Z6180,Z2252,Z2252⟩,⟨Z3355,(R (R Z7133 u28 28) u74 74),Z3355,Z3355⟩⟩,⟨⟨(R u7 Z723 7),Z4986,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1605 u127 127),(R (R (R (R Z5679 u63 63) u100 100) u107 107) u127 127),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R (R Z2503 u80 80) u110 110),Z6500,(R (R Z2503 u80 80) u110 110),(R (R Z2503 u80 80) u110 110)⟩,⟨Z3661,(R Z7458 u80 80),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4303,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u116 (R u84 Z1011 84) 116),Z5294,(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨Z1879,(R (R (R Z5801 u63 63) u107 107) u127 127),Z1879,Z1879⟩,⟨(R u126 Z2816 126),(R Z6779 u80 80),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u7 Z340 7),Z4683,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u84 Z1221 84),(R (R Z5411 u63 63) u127 127),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u40 Z2049 40),Z6004,(R u40 Z2049 40),(R u40 Z2049 40)⟩,⟨(R u57 Z3033 57),Z6910,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R (R Z598 u74 74) u80 80),(R (R (R Z4875 u63 63) u107 107) u127 127),(R (R Z598 u74 74) u80 80),(R (R Z598 u74 74) u80 80)⟩,⟨Z1424,(R (R Z5576 u63 63) u127 127),Z1424,Z1424⟩,⟨Z2284,Z6264,Z2284,Z2284⟩,⟨Z3413,Z7208,Z3413,Z3413⟩⟩,⟨⟨Z779,Z5019,Z779,Z779⟩,⟨(R u1 Z1663 1),(R (R (R Z5704 u63 63) u100 100) u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2551 121),(R Z6558 u28 28),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3753,(R Z7588 u28 28),Z3753,Z3753⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4475 u100 100),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u85 (R Z1072 u69 69) 85),Z5320,(R u85 (R Z1072 u69 69) 85),(R u85 (R Z1072 u69 69) 85)⟩,⟨Z1911,Z5833,Z1911,Z1911⟩,⟨Z2863,Z6809,Z2863,Z2863⟩⟩,⟨⟨(R u65 Z428 65),Z4748,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1265 121),(R Z5455 u107 107),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2136,Z6050,Z2136,Z2136⟩,⟨Z3116,(R Z6997 u28 28),Z3116,Z3116⟩⟩,⟨⟨Z635,(R (R Z4900 u63 63) u127 127),Z635,Z635⟩,⟨(R u84 Z1440 84),(R (R Z5616 u63 63) u127 127),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨Z2334,(R Z6348 u80 80),Z2334,Z2334⟩,⟨Z3471,Z7272,Z3471,Z3471⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z5046 u63 63) u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1723,Z5736,Z1723,Z1723⟩,⟨Z2630,Z6632,Z2630,Z2630⟩,⟨Z3947,Z7698,Z3947,Z3947⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3986,(R Z7733 u28 28),(R u1 Z6 1)⟩,⟨Z882,Z5054,Z882,Z882⟩,⟨Z1734,(R (R Z5742 u63 63) u127 127),Z1734,Z1734⟩,⟨(R u116 Z2640 116),Z6672,(R u116 Z2640 116),(R u116 Z2640 116)⟩⟩,⟨⟨Z269,(R Z4491 u100 100),Z269,Z269⟩,⟨Z1088,Z5336,Z1088,Z1088⟩,⟨(R Z1922 u69 69),Z5839,(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨(R Z2875 u127 127),Z6815,(R Z2875 u127 127),(R Z2875 u127 127)⟩⟩,⟨⟨Z453,Z4777,Z453,Z453⟩,⟨(R u121 Z1276 121),Z5467,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),Z6068,(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z7019,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R Z647 u69 69),Z4927,(R Z647 u69 69),(R Z647 u69 69)⟩,⟨(R (R (R (R Z1472 u21 21) u30 30) u61 61) u157 157),(R (R Z5631 u63 63) u127 127),(R (R (R (R Z1472 u21 21) u30 30) u61 61) u157 157),(R (R (R (R Z1472 u21 21) u30 30) u61 61) u157 157)⟩,⟨(R Z2345 u110 110),(R Z6362 u28 28),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3495,(R Z7298 u80 80),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4082,(R Z7756 u28 28),(R u65 Z26 65)⟩,⟨Z909,Z5233,Z909,Z909⟩,⟨Z1765,Z5762,Z1765,Z1765⟩,⟨(R u116 (R u84 Z2696 84) 116),(R Z6732 u74 74),(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩⟩,⟨⟨(R u7 Z304 7),Z4574,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1146 7),Z5371,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R Z1976 u104 104) u110 110),(R (R Z5862 u63 63) u127 127),(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,⟨(R u57 Z2947 57),Z6849,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z522,Z4835,Z522,Z522⟩,⟨Z1353,Z5496,Z1353,Z1353⟩,⟨(R Z2213 u171 171),(R Z6134 u74 74),(R Z2213 u171 171),(R Z2213 u171 171)⟩,⟨Z3319,(R (R Z7085 u28 28) u74 74),Z3319,Z3319⟩⟩,⟨⟨(R (R (R Z703 u74 74) u94 94) u110 110),Z4962,(R (R (R Z703 u74 74) u94 94) u110 110),(R (R (R Z703 u74 74) u94 94) u110 110)⟩,⟨Z1581,(R Z5665 u100 100),Z1581,Z1581⟩,⟨(R (R Z2452 u107 107) u127 127),Z6416,(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3632,(R Z7416 u80 80),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4251 u63 63) u127 127),Z7800,(R u1 Z45 1)⟩,⟨(R u116 (R u84 Z1000 84) 116),(R (R Z5276 u63 63) u127 127),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨Z1820,(R (R Z5782 u63 63) u127 127),Z1820,Z1820⟩,⟨(R u85 Z2761 85),Z6757,(R u85 Z2761 85),(R u85 Z2761 85)⟩⟩,⟨⟨(R u71 Z329 71),Z4651,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1203 u20 20),Z5391,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u71 Z2022 71),Z5976,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2963 121),(R Z6887 u74 74),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z561,(R (R Z4858 u63 63) u127 127),Z561,Z561⟩,⟨Z1386,Z5547,Z1386,Z1386⟩,⟨Z2257,Z6200,Z2257,Z2257⟩,⟨Z3375,(R Z7145 u74 74),Z3375,Z3375⟩⟩,⟨⟨(R u71 Z748 71),(R Z4999 u100 100),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R Z5691 u100 100),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u57 Z2512 57),Z6512,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3690,(R Z7491 u28 28),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4322 u100 100),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u116 (R u84 Z1016 84) 116),(R (R Z5302 u63 63) u127 127),(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨Z1895,(R (R (R Z5810 u63 63) u107 107) u127 127),Z1895,Z1895⟩,⟨Z2828,(R Z6786 u80 80),Z2828,Z2828⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4718 u63 63) u127 127),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u84 Z1226 84),Z5429,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2083,Z6018,Z2083,Z2083⟩,⟨(R (R Z3069 u107 107) u127 127),(R (R Z6936 u28 28) u80 80),(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩⟩,⟨⟨Z615,Z4883,Z615,Z615⟩,⟨(R u84 Z1429 84),(R (R Z5586 u63 63) u127 127),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R (R Z2292 u100 100) u107 107),(R Z6296 u80 80),(R (R Z2292 u100 100) u107 107),(R (R Z2292 u100 100) u107 107)⟩,⟨Z3425,(R Z7249 u28 28),Z3425,Z3425⟩⟩,⟨⟨Z784,Z5030,Z784,Z784⟩,⟨(R u65 Z1694 65),Z5713,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178),Z6574,(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178)⟩,⟨Z3823,(R Z7594 u28 28),Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4011,(R Z7738 u28 28),(R u1 Z12 1)⟩,⟨(R u84 Z892 84),Z5202,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1744,Z5747,Z1744,Z1744⟩,⟨(R u116 Z2646 116),(R Z6713 u74 74),(R u116 Z2646 116),(R u116 Z2646 116)⟩⟩,⟨⟨Z287,(R (R (R Z4510 u63 63) u100 100) u127 127),Z287,Z287⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R Z5351 u63 63) u127 127),(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨(R u40 Z1928 40),Z5843,(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨(R u40 Z2888 40),Z6832,(R u40 Z2888 40),(R u40 Z2888 40)⟩⟩,⟨⟨Z459,Z4789,Z459,Z459⟩,⟨Z1282,Z5471,Z1282,Z1282⟩,⟨(R (R Z2185 u74 74) u110 110),Z6092,(R (R Z2185 u74 74) u110 110),(R (R Z2185 u74 74) u110 110)⟩,⟨(R u126 Z3201 126),(R Z7046 u74 74),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z652,Z4935,Z652,Z652⟩,⟨(R u85 Z1490 85),(R (R Z5646 u63 63) u127 127),(R u85 Z1490 85),(R u85 Z1490 85)⟩,⟨Z2402,Z6374,Z2402,Z2402⟩,⟨Z3503,Z7325,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4106,(R Z7767 u28 28),(R u65 Z33 65)⟩,⟨Z928,(R Z5256 u100 100),Z928,Z928⟩,⟨Z1773,(R (R Z5767 u63 63) u127 127),Z1773,Z1773⟩,⟨(R u116 (R u84 Z2705 84) 116),(R (R Z6738 u28 28) u74 74),(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4591 u107 107),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u71 Z1163 71),Z5376,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u40 (R u7 Z1986 7) 40),(R (R Z5870 u63 63) u127 127),(R u40 (R u7 Z1986 7) 40),(R u40 (R u7 Z1986 7) 40)⟩,⟨(R u121 Z2951 121),Z6855,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R Z543 u107 107),(R (R Z4840 u100 100) u107 107),(R Z543 u107 107),(R Z543 u107 107)⟩,⟨Z1360,Z5504,Z1360,Z1360⟩,⟨Z2245,(R Z6146 u74 74),Z2245,Z2245⟩,⟨Z3325,(R Z7103 u74 74),Z3325,Z3325⟩⟩,⟨⟨(R u7 Z710 7),Z4973,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1590,(R Z5670 u100 100),Z1590,Z1590⟩,⟨Z2461,Z6424,Z2461,Z2461⟩,⟨Z3641,(R (R Z7445 u28 28) u80 80),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4271,Z7822,(R u65 Z67 65)⟩,⟨(R u84 Z1004 84),(R Z5282 u107 107),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1827,(R (R Z5787 u63 63) u127 127),Z1827,Z1827⟩,⟨(R u126 Z2803 126),Z6763,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4661,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R u84 Z1209 84),Z5399,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u40 Z2036 40),Z5988,(R u40 Z2036 40),(R u40 Z2036 40)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6892 u74 74),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z581,Z4863,Z581,Z581⟩,⟨Z1390,(R (R (R Z5558 u63 63) u107 107) u127 127),Z1390,Z1390⟩,⟨Z2261,Z6232,Z2261,Z2261⟩,⟨Z3382,(R Z7159 u74 74),Z3382,Z3382⟩⟩,⟨⟨Z761,Z5008,Z761,Z761⟩,⟨Z1650,(R Z5695 u100 100),Z1650,Z1650⟩,⟨(R u121 Z2538 121),(R Z6534 u28 28),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3696,(R Z7527 u28 28),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4423 u100 100),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u85 Z1054 85),Z5308,(R u85 Z1054 85),(R u85 Z1054 85)⟩,⟨Z1899,(R (R (R Z5815 u63 63) u107 107) u127 127),Z1899,Z1899⟩,⟨Z2837,(R Z6792 u80 80),Z2837,Z2837⟩⟩,⟨⟨Z387,(R (R Z4730 u63 63) u127 127),Z387,Z387⟩,⟨Z1235,(R (R Z5445 u100 100) u107 107),Z1235,Z1235⟩,⟨(R u57 Z2099 57),(R Z6030 u74 74),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R Z6961 u28 28),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z623,Z4889,Z623,Z623⟩,⟨Z1433,(R (R (R Z5597 u63 63) u100 100) u127 127),Z1433,Z1433⟩,⟨Z2308,(R (R Z6312 u28 28) u80 80),Z2308,Z2308⟩,⟨Z3441,(R Z7254 u28 28),Z3441,Z3441⟩⟩,⟨⟨(R u1 Z827 1),Z5037,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u65 Z1701 65),(R Z5717 u107 107),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2596,Z6592,Z2596,Z2596⟩,⟨Z3866,Z7612,Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4030,(R Z7744 u28 28),(R u1 Z16 1)⟩,⟨(R u84 Z901 84),(R (R Z5207 u63 63) u127 127),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1757,(R (R Z5751 u63 63) u127 127),Z1757,Z1757⟩,⟨Z2652,Z6718,Z2652,Z2652⟩⟩,⟨⟨Z291,(R (R Z4551 u63 63) u127 127),Z291,Z291⟩,⟨Z1114,(R Z5360 u100 100),Z1114,Z1114⟩,⟨Z1956,(R (R Z5851 u63 63) u127 127),Z1956,Z1956⟩,⟨(R u116 Z2911 116),(R Z6839 u28 28),(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨Z493,Z4797,Z493,Z493⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z5480 u63 63) u107 107) u127 127),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨Z2196,(R (R Z6110 u74 74) u80 80),Z2196,Z2196⟩,⟨(R u126 Z3302 126),(R Z7059 u74 74),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z663,Z4946,Z663,Z663⟩,⟨Z1555,(R (R Z5654 u100 100) u107 107),Z1555,Z1555⟩,⟨(R Z2425 u63 63),Z6390,(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3546,(R Z7359 u28 28),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4211,Z7776,(R u1 Z37 1)⟩,⟨(R Z941 u20 20),Z5265,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1790,(R (R Z5773 u63 63) u127 127),Z1790,Z1790⟩,⟨Z2719,(R Z6744 u74 74),Z2719,Z2719⟩⟩,⟨⟨(R u7 Z316 7),(R Z4610 u107 107),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u85 (R u71 Z1171 71) 85),Z5380,(R u85 (R u71 Z1171 71) 85),(R u85 (R u71 Z1171 71) 85)⟩,⟨(R u7 Z1993 7),Z5956,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2955 121),Z6865,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z547,(R Z4845 u100 100),Z547,Z547⟩,⟨Z1373,(R Z5509 u100 100),Z1373,Z1373⟩,⟨Z2249,Z6172,Z2249,Z2249⟩,⟨Z3351,(R (R Z7128 u28 28) u74 74),Z3351,Z3351⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4978 u63 63) u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1602 u127 127),(R (R Z5676 u100 100) u107 107),(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨Z2486,Z6448,Z2486,Z2486⟩,⟨Z3647,(R (R Z7452 u28 28) u80 80),Z3647,Z3647⟩⟩⟩,⟨⟨⟨Z88,Z4286,Z88,Z88⟩,⟨(R u84 Z1008 84),(R (R Z5291 u63 63) u127 127),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u40 Z1836 40),(R Z5796 u107 107),(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨(R u126 Z2812 126),Z6771,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4670 u63 63) u127 127),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1217,(R (R Z5407 u63 63) u127 127),Z1217,Z1217⟩,⟨(R u40 Z2044 40),Z5996,(R u40 Z2044 40),(R u40 Z2044 40)⟩,⟨(R u57 Z3021 57),(R Z6897 u74 74),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R (R Z594 u74 74) u80 80),(R Z4870 u107 107),(R (R Z594 u74 74) u80 80),(R (R Z594 u74 74) u80 80)⟩,⟨Z1421,Z5568,Z1421,Z1421⟩,⟨Z2268,Z6252,Z2268,Z2268⟩,⟨Z3388,(R Z7194 u80 80),Z3388,Z3388⟩⟩,⟨⟨Z774,Z5016,Z774,Z774⟩,⟨(R (R Z1656 u80 80) u94 94),(R (R (R Z5701 u63 63) u100 100) u127 127),(R (R Z1656 u80 80) u94 94),(R (R Z1656 u80 80) u94 94)⟩,⟨(R u121 Z2547 121),(R Z6544 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3729,Z7549,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u84 Z184 84),(R (R Z4467 u63 63) u127 127),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u85 Z1064 85),(R (R Z5312 u63 63) u127 127),(R u85 Z1064 85),(R u85 Z1064 85)⟩,⟨Z1905,Z5824,Z1905,Z1905⟩,⟨Z2852,Z6802,Z2852,Z2852⟩⟩,⟨⟨(R u1 Z398 1),Z4741,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u57 Z1245 57),(R Z5450 u100 100),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u121 Z2126 121),(R Z6044 u80 80),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u116 Z3106 116),(R Z6993 u28 28),(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨Z629,Z4896,Z629,Z629⟩,⟨(R u84 Z1437 84),(R Z5608 u107 107),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),(R Z6326 u80 80),(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,⟨Z3449,Z7262,Z3449,Z3449⟩⟩,⟨⟨(R u65 Z847 65),Z5043,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1712,Z5730,Z1712,Z1712⟩,⟨Z2611,Z6620,Z2611,Z2611⟩,⟨(R Z3927 u100 100),(R Z7693 u28 28),(R Z3927 u100 100),(R Z3927 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4055,(R Z7750 u28 28),(R u65 Z21 65)⟩,⟨(R u84 Z905 84),Z5216,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R Z1761 u100 100),(R Z5756 u107 107),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2659,Z6725,Z2659,Z2659⟩⟩,⟨⟨(R Z295 u69 69),Z4562,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1129,(R Z5364 u107 107),Z1129,Z1129⟩,⟨(R (R Z1971 u104 104) u110 110),(R (R Z5856 u63 63) u127 127),(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,⟨(R u57 Z2940 57),(R Z6844 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z514,Z4824,Z514,Z514⟩,⟨(R (R Z1339 u74 74) u94 94),Z5491,(R (R Z1339 u74 74) u94 94),(R (R Z1339 u74 74) u94 94)⟩,⟨Z2208,(R Z6120 u74 74),Z2208,Z2208⟩,⟨(R u126 Z3306 126),(R (R Z7073 u74 74) u80 80),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),Z4950,(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨Z1574,(R Z5660 u100 100),Z1574,Z1574⟩,⟨(R (R Z2448 u107 107) u127 127),Z6406,(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,⟨Z3609,Z7380,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4227,Z7791,(R u1 Z41 1)⟩,⟨(R u84 Z948 84),Z5270,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R (R Z1815 u100 100) u107 107),(R (R Z5778 u63 63) u127 127),(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨(R (R (R (R Z2743 u21 21) u54 54) u61 61) u181 181),Z6751,(R (R (R (R Z2743 u21 21) u54 54) u61 61) u181 181),(R (R (R (R Z2743 u21 21) u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u71 Z321 71),Z4623,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1182,(R Z5387 u107 107),Z1182,Z1182⟩,⟨(R u71 Z2016 71),Z5968,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2959 121),Z6882,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z553,Z4849,Z553,Z553⟩,⟨Z1379,Z5532,Z1379,Z1379⟩,⟨Z2253,Z6184,Z2253,Z2253⟩,⟨Z3357,(R (R Z7134 u28 28) u74 74),Z3357,Z3357⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4990 u63 63) u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1606,(R Z5684 u100 100),Z1606,Z1606⟩,⟨(R (R (R Z2504 u80 80) u104 104) u110 110),Z6502,(R (R (R Z2504 u80 80) u104 104) u110 110),(R (R (R Z2504 u80 80) u104 104) u110 110)⟩,⟨Z3663,(R Z7461 u80 80),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4309 u63 63) u127 127),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u116 (R u84 Z1012 84) 116),Z5295,(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨Z1885,(R Z5803 u107 107),Z1885,Z1885⟩,⟨(R u126 Z2818 126),(R Z6780 u80 80),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u40 (R u7 Z341 7) 40),(R (R Z4691 u63 63) u127 127),(R u40 (R u7 Z341 7) 40),(R u40 (R u7 Z341 7) 40)⟩,⟨Z1222,Z5413,Z1222,Z1222⟩,⟨(R u40 Z2052 40),Z6006,(R u40 Z2052 40),(R u40 Z2052 40)⟩,⟨(R u57 Z3034 57),(R Z6922 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z599,Z4877,Z599,Z599⟩,⟨(R u84 Z1425 84),(R (R Z5580 u63 63) u127 127),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2287,Z6268,Z2287,Z2287⟩,⟨Z3415,(R Z7217 u28 28),Z3415,Z3415⟩⟩,⟨⟨Z780,(R (R Z5020 u63 63) u127 127),Z780,Z780⟩,⟨(R u1 Z1666 1),(R Z5705 u100 100),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2556,(R Z6560 u28 28),Z2556,Z2556⟩,⟨Z3754,(R Z7589 u28 28),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4478 u100 100) u107 107),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u85 (R Z1073 u69 69) 85),Z5325,(R u85 (R Z1073 u69 69) 85),(R u85 (R Z1073 u69 69) 85)⟩,⟨Z1914,(R (R Z5834 u63 63) u127 127),Z1914,Z1914⟩,⟨Z2864,Z6810,Z2864,Z2864⟩⟩,⟨⟨(R u65 Z430 65),Z4749,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 Z1268 121),Z5461,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2145,Z6052,Z2145,Z2145⟩,⟨(R u116 Z3117 116),(R Z6998 u28 28),(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨Z638,Z4901,Z638,Z638⟩,⟨Z1447,(R Z5618 u107 107),Z1447,Z1447⟩,⟨Z2336,Z6350,Z2336,Z2336⟩,⟨Z3472,Z7274,Z3472,Z3472⟩⟩,⟨⟨(R u85 (R u65 Z854 65) 85),Z5047,(R u85 (R u65 Z854 65) 85),(R u85 (R u65 Z854 65) 85)⟩,⟨Z1724,(R (R Z5737 u63 63) u127 127),Z1724,Z1724⟩,⟨Z2631,Z6638,Z2631,Z2631⟩,⟨Z3955,Z7705,Z3955,Z3955⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36700 ok36700)
