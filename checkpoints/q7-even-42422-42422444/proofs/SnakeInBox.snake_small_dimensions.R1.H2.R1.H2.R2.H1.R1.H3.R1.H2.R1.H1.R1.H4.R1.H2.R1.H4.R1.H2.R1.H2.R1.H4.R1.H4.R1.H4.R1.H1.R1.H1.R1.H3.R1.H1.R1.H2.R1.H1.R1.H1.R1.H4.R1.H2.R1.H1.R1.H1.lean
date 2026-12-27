import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1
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
private def s37721 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342661) (lf 57349) (lf 57349)) (node (lf 12013838499) (lf 8043735273822407524396) (lf 12013838499) (lf 12013838499)) (node (lf 3615931174303144902723) (lf 8634112179761805312100) (lf 3615931174303144902723) (lf 3615931174303144902723)) (node (lf 15369789603) (lf 936839987327189012) (lf 15369789603) (lf 15369789603))) (node (node (lf 352267) (lf 98965106786356) (lf 352267) (lf 352267)) (node (lf 1515657) (lf 8486529193584326639668) (lf 1515657) (lf 1515657)) (node (lf 44535120453641) (lf 1103492971191943216) (lf 44535120453641) (lf 44535120453641)) (node (lf 1071985919098699946) (lf 828753601236353050) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 9731940489) (lf 1080976069815566412) (lf 9731940489) (lf 9731940489)) (node (lf 1450033) (lf 8855392020763685584954) (lf 1450033) (lf 1450033)) (node (lf 14027448519) (lf 6494001586253917896712) (lf 14027448519) (lf 14027448519)) (node (lf 2007219) (lf 7453367401470543560740) (lf 2007219) (lf 2007219))) (node (node (lf 102814874558611) (lf 9150422815860589019164) (lf 102814874558611) (lf 102814874558611)) (node (lf 1107986675685277846) (lf 1053962166686400584) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 52232641372183) (lf 6125012663782550487052) (lf 52232641372183) (lf 52232641372183)) (node (lf 3293449) (lf 891820490707484740) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1335429) (lf 3293521) (lf 1335429) (lf 1335429)) (node (lf 11611185315) (lf 9150638997438796218412) (lf 11611185315) (lf 11611185315)) (node (lf 55530505150531) (lf 134699301715976) (lf 55530505150531) (lf 55530505150531)) (node (lf 9003074083391570215076) (lf 909835981346619412) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 86321394720901) (lf 100064886964278) (lf 86321394720901) (lf 86321394720901)) (node (lf 102815948431523) (lf 9150449851752004452406) (lf 102815948431523) (lf 102815948431523)) (node (lf 99740291233317385788735498) (lf 6124949611188743929864) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 62129856897071) (lf 7453376403172240179226) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 5570224147) (lf 119855827861590) (lf 5570224147) (lf 5570224147)) (node (lf 16174686381) (lf 1080969471201968192) (lf 16174686381) (lf 16174686381)) (node (lf 62127843418185) (lf 7674638242969750470664) (lf 62127843418185) (lf 62127843418185)) (node (lf 7986798679) (lf 936849888703545382) (lf 7986798679) (lf 7986798679))) (node (node (lf 17594132414476) (lf 8855392004271011168284) (lf 17594132414476) (lf 17594132414476)) (node (lf 1515701) (lf 8855392030659290234956) (lf 1515701) (lf 1515701)) (node (lf 1794139) (lf 7674584201973245181964) (lf 1794139) (lf 1794139)) (node (lf 3227925) (lf 909835981346619454) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1409392645) (lf 112159246352395) (lf 1409392645) (lf 1409392645)) (node (lf 30239724199971) (lf 9150449850652492824628) (lf 30239724199971) (lf 30239724199971)) (node (lf 125908377182403) (lf 16442179604) (lf 125908377182403) (lf 125908377182403)) (node (lf 135805726941383) (lf 747680005676646422) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 385041) (lf 1053947875249963072) (lf 385041) (lf 385041)) (node (lf 26391299309604) (lf 8412670160794827784246) (lf 26391299309604) (lf 26391299309604)) (node (lf 44535388921869) (lf 891787497707831304) (lf 44535388921869) (lf 44535388921869)) (node (lf 16040911055) (lf 828759099197227040) (lf 16040911055) (lf 16040911055))) (node (node (lf 1237015) (lf 1053967664244621323) (lf 1237015) (lf 1237015)) (node (lf 12148170915) (lf 8855419045659984740416) (lf 12148170915) (lf 12148170915)) (node (lf 5839167571) (lf 7969876220142187741192) (lf 5839167571) (lf 5839167571)) (node (lf 16711884985) (lf 7453277332776530870314) (lf 16711884985) (lf 16711884985))) (node (node (lf 6375596059) (lf 8486313016404165951532) (lf 6375596059) (lf 6375596059)) (node (lf 12550750362) (lf 1117009263874195540) (lf 12550750362) (lf 12550750362)) (node (lf 1826911) (lf 909828289194442764) (lf 1826911) (lf 1826911)) (lf 3211553))) (node (node (node (lf 581639) (lf 819749699509993516) (lf 581639) (lf 581639)) (node (lf 1368229) (lf 9150503893848021368884) (lf 1368229) (lf 1368229)) (node (lf 56630151028807) (lf 1103489671851704356) (lf 56630151028807) (lf 56630151028807)) (node (lf 61030076604459) (lf 936831191234363414) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1695879) (lf 126452897726536) (lf 1695879) (lf 1695879)) (node (lf 3288719399) (lf 8855491097756464660534) (lf 3288719399) (lf 3288719399)) (node (lf 8707800064226900869260) (lf 7969687068957837836296) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 132507057660081) (lf 7969930276531855818784) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 14564139145) (lf 1117024657037197323) (lf 14564139145) (lf 14564139145)) (node (lf 134152566751396) (lf 1117004865827602504) (lf 134152566751396) (lf 134152566751396)) (node (lf 48933972254741) (lf 765688905285664780) (lf 48933972254741) (lf 48933972254741)) (node (lf 2105585) (lf 972878686393663536) (lf 2105585) (lf 2105585))) (node (node (lf 4362346513) (lf 8412580083304722071596) (lf 4362346513) (lf 4362346513)) (node (lf 35738289045536) (lf 1080983764853276758) (lf 35738289045536) (lf 35738289045536)) (node (lf 6308954144) (lf 936831191234035732) (lf 6308954144) (lf 6308954144)) (lf 3309867)))) (node (node (node (node (lf 548869) (lf 3260743) (lf 548869) (lf 548869)) (node (lf 15235080355) (lf 9150539918246993887276) (lf 15235080355) (lf 15235080355)) (node (lf 15235326147) (lf 9150639028225121796196) (lf 15235326147) (lf 15235326147)) (node (lf 15772442819) (lf 882802288551657492) (lf 15772442819) (lf 15772442819))) (node (node (lf 1400971) (lf 1026919677798285323) (lf 1400971) (lf 1400971)) (node (lf 32438747504683) (lf 8634112153373526245428) (lf 32438747504683) (lf 32438747504683)) (node (lf 48933166948361) (lf 134703329247300) (lf 48933166948361) (lf 48933166948361)) (node (lf 15906726061) (lf 7453250302382673575962) (lf 15906726061) (lf 15906726061))) (node (node (lf 10805715081) (lf 1117004867103031372) (lf 10805715081) (lf 10805715081)) (node (lf 62126769446957) (lf 9150566947541339553850) (lf 62126769446957) (lf 62126769446957)) (node (lf 14966972619) (lf 7305658325498614562824) (lf 14966972619) (lf 14966972619)) (node (lf 1859795) (lf 8191246171619522560036) (lf 1859795) (lf 1859795))) (node (node (lf 120409073901723) (lf 918820090991411228) (lf 120409073901723) (lf 120409073901723)) (node (lf 106115288719541) (lf 1053967664244621384) (lf 106115288719541) (lf 106115288719541)) (node (lf 5973401685) (lf 7305604284502109274124) (lf 5973401685) (lf 5973401685)) (node (lf 3244301) (lf 909835988728627270) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1597575) (lf 3277151) (lf 1597575) (lf 1597575)) (node (lf 125906229436579) (lf 7822239241346715402292) (lf 125906229436579) (lf 125906229436579)) (node (lf 42336097181701) (lf 1103496267042521096) (lf 42336097181701) (lf 42336097181701)) (node (lf 531485236082262086) (lf 1071965570347876372) (lf 531485236082262086) (lf 531485236082262086))) (node (node (lf 112711552868493) (lf 1116992771199516683) (lf 112711552868493) (lf 112711552868493)) (node (lf 129205167055019) (lf 981884780365283382) (lf 129205167055019) (lf 129205167055019)) (node (lf 129206375243971) (lf 7305541231908302716936) (lf 129206375243971) (lf 129206375243971)) (node (lf 13503521126143398363182) (lf 6125057710773940551712) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 14161207443) (lf 128652189450326) (lf 14161207443) (lf 14161207443)) (node (lf 12953460881) (lf 9150503900445091135552) (lf 12953460881) (lf 12953460881)) (node (lf 7583965257) (lf 891813890416492552) (lf 7583965257) (lf 7583965257)) (node (lf 16712130743) (lf 891803990382592038) (lf 16712130743) (lf 16712130743))) (node (node (lf 87971467575436) (lf 8412697168098940895260) (lf 87971467575436) (lf 87971467575436)) (node (lf 16711688377) (lf 9150566957436944203852) (lf 16711688377) (lf 16711688377)) (node (lf 51683154083866) (lf 7453232280287582666764) (lf 51683154083866) (lf 51683154083866)) (node (lf 3162391) (lf 7674737355146901635140) (lf 3162391) (lf 3162391)))) (node (node (node (lf 4630683653) (lf 819740903416971292) (lf 4630683653) (lf 4630683653)) (node (lf 10847144912193109417990) (lf 981883680853655604) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 125908377182341) (lf 1103472078725873686) (lf 125908377182341) (lf 125908377182341)) (node (lf 16175128805) (lf 7969741119849947774998) (lf 16175128805) (lf 16175128805))) (node (node (lf 647215) (lf 1116998270033264704) (lf 647215) (lf 647215)) (node (lf 97318390292645) (lf 9150539923744552026166) (lf 97318390292645) (lf 97318390292645)) (node (lf 43985633099788) (lf 1071931485487005704) (lf 43985633099788) (lf 43985633099788)) (node (lf 62129856716849) (lf 891813892027105312) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10671546515) (lf 1117018059967332363) (lf 10671546515) (lf 10671546515)) (node (lf 12282388627) (lf 8855464081656258527296) (lf 12282388627) (lf 12282388627)) (node (lf 6107619411) (lf 7969885227341442498568) (lf 6107619411) (lf 6107619411)) (node (lf 2007277) (lf 972878685991010346) (lf 2007277) (lf 2007277))) (node (node (lf 10805829787) (lf 819749695013699628) (lf 10805829787) (lf 10805829787)) (node (lf 35738356244511) (lf 9150566961834990714964) (lf 35738356244511) (lf 35738356244511)) (node (lf 6376054863) (lf 1071957875780075532) (lf 6376054863) (lf 6376054863)) (lf 3227941))) (node (node (node (lf 1630343) (lf 94567060275244) (lf 1630343) (lf 1630343)) (node (lf 12416508041) (lf 8634031088580233429044) (lf 12416508041) (lf 12416508041)) (node (lf 98530627489893313900199942) (lf 1103503965503078436) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 58830449360938) (lf 7453376400973216923670) (lf 58830449360938) (lf 58830449360938))) (node (node (lf 7600842271574581133446) (lf 136347495497735) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 4228243499) (lf 9150449853951027707962) (lf 4228243499) (lf 4228243499)) (node (lf 1695823) (lf 828750301493461000) (lf 1695823) (lf 1695823)) (node (lf 141303419117745) (lf 828755800930730020) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 118759605059720) (lf 8486276978811053899804) (lf 118759605059720) (lf 118759605059720)) (node (lf 30239992635415) (lf 1035944469373550664) (lf 30239992635415) (lf 30239992635415)) (node (lf 48384216432660) (lf 882782497342128140) (lf 48384216432660) (lf 48384216432660)) (node (lf 17248952513) (lf 972874282441359408) (lf 17248952513) (lf 17248952513))) (node (node (lf 12953329823) (lf 954857684640268332) (lf 12953329823) (lf 12953329823)) (node (lf 141300197695649) (lf 1080989262411497558) (lf 141300197695649) (lf 141300197695649)) (node (lf 1859683) (lf 909811792090447892) (lf 1859683) (lf 1859683)) (lf 3260721)))) (node (node (node (node (lf 548875) (lf 3195211) (lf 548875) (lf 548875)) (node (lf 1351717) (lf 1080958476085805100) (lf 1351717) (lf 1351717)) (node (lf 14161633475) (lf 9150666053121420951658) (lf 14161633475) (lf 14161633475)) (node (lf 55531981545509) (lf 12348538900) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 42334217707533) (lf 1116991672695062580) (lf 42334217707533) (lf 42334217707533)) (node (lf 58827831894059) (lf 9150666023434607001652) (lf 58827831894059) (lf 58827831894059)) (node (lf 58829174317131) (lf 134706147819630) (lf 58829174317131) (lf 58829174317131)) (node (lf 15906676941) (lf 891813891624452122) (lf 15906676941) (lf 15906676941))) (node (node (lf 14027071633) (lf 1026937272333533268) (lf 14027071633) (lf 14027071633)) (node (lf 11216124835161333678096) (lf 9150666026733141884986) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 16040845519) (lf 8191102041038283653128) (lf 16040845519) (lf 16040845519)) (node (lf 2040053) (lf 828759099599880230) (lf 2040053) (lf 2040053))) (node (node (lf 8043618172539944263818) (lf 1026906483658915868) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 12953526455) (lf 1080990361923141704) (lf 12953526455) (lf 12953526455)) (node (lf 8120901719) (lf 6493974566855176880140) (lf 8120901719) (lf 8120901719)) (node (lf 3162383) (lf 1071965575314260038) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1335443) (lf 3285391) (lf 1335443) (lf 1335443)) (node (lf 12148056197) (lf 9150404814656219037748) (lf 12148056197) (lf 12148056197)) (node (lf 46734412128261) (lf 134699569807372) (lf 46734412128261) (lf 46734412128261)) (node (lf 15504007367) (lf 7453178242589612261398) (lf 15504007367) (lf 15504007367))) (node (node (lf 112711552966797) (lf 1053944576715079738) (lf 112711552966797) (lf 112711552966797)) (node (lf 8633913991695816810634) (lf 1080963973643829302) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 129207314768067) (lf 8190984947447971807240) (lf 129207314768067) (lf 129207314768067)) (node (lf 132507192090831) (lf 7231862355198526914592) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 29139004465171) (lf 136347495612427) (lf 29139004465171) (lf 29139004465171)) (node (lf 1466419) (lf 8634031095177303195712) (lf 1466419) (lf 1466419)) (node (lf 132505178579089) (lf 1071957875511640072) (lf 132505178579089) (lf 132505178579089)) (node (lf 2039929) (lf 8781532975879558823974) (lf 2039929) (lf 2039929))) (node (node (lf 10738704524) (lf 9150611967044938924060) (lf 10738704524) (lf 10738704524)) (node (lf 34638576050203) (lf 9150621000632472748108) (lf 34638576050203) (lf 34638576050203)) (node (lf 122610245066907) (lf 7674611223571009454092) (lf 122610245066907) (lf 122610245066907)) (node (lf 3293463) (lf 7969930297422576746566) (lf 3293463) (lf 3293463)))) (node (node (node (lf 11074117765) (lf 954848892238331932) (lf 11074117765) (lf 11074117765)) (node (lf 12282355879) (lf 1080962874132201524) (lf 12282355879) (lf 12282355879)) (node (lf 1026937276495052932) (lf 1103478676466827296) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 2040039) (lf 7453277321781414592534) (lf 2040039) (lf 2040039))) (node (node (lf 1302673) (lf 116557292929096) (lf 1302673) (lf 1302673)) (node (lf 130304007577741) (lf 1080963973643943990) (lf 130304007577741) (lf 130304007577741)) (node (lf 114912724082829) (lf 7305586267904576503816) (lf 114912724082829) (lf 114912724082829)) (node (lf 7583957040) (lf 909815090625626144) (lf 7583957040) (lf 7583957040))) (node (node (lf 10805764233) (lf 1117019159478976519) (lf 10805764233) (lf 10805764233)) (node (lf 1482805) (lf 9150666030031676768320) (lf 1482805) (lf 1482805)) (node (lf 14295916739) (lf 7969930263337716285448) (lf 14295916739) (lf 14295916739)) (node (lf 17248936159) (lf 7305793452179133595690) (lf 17248936159) (lf 17248936159))) (node (node (lf 14966579355) (lf 8412535047308448284716) (lf 14966579355) (lf 14966579355)) (node (lf 34638576148511) (lf 9150611997831264501844) (lf 34638576148511) (lf 34638576148511)) (node (lf 14967070927) (lf 7453367388276404027404) (lf 14967070927) (lf 14967070927)) (lf 3227943))) (node (node (node (lf 9740205138888510980100) (lf 94567328825388) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 11879620745) (lf 1035926877187522612) (lf 11879620745) (lf 11879620745)) (node (lf 1035941177349128326) (lf 1103489671985922086) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 131407411962059) (lf 7674755344256643710998) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 3288473613) (lf 954875280248963148) (lf 3288473613) (lf 3288473613)) (node (lf 7449600047) (lf 981886979388538938) (lf 7449600047) (lf 7449600047)) (node (lf 7449747535) (lf 7453205256490795139080) (lf 7449747535) (lf 7449747535)) (node (lf 974899) (lf 7674638258362913259556) (lf 974899) (lf 974899))) (node (node (lf 50031738740763) (lf 8412526031313100505116) (lf 50031738740763) (lf 50031738740763)) (node (lf 531458844581576742) (lf 119852807929928) (lf 531458844581576742) (lf 531458844581576742)) (node (lf 134154714497220) (lf 972854491231715340) (lf 134154714497220) (lf 134154714497220)) (node (lf 3227907) (lf 7969885249331675054128) (lf 3227907) (lf 3227907))) (node (node (lf 12953329809) (lf 1035922479140896812) (lf 12953329809) (lf 12953329809)) (node (lf 140750441873568) (lf 1117019159478976598) (lf 140750441873568) (lf 140750441873568)) (node (lf 7181492323) (lf 909815090625380372) (lf 7181492323) (lf 7181492323)) (lf 3277119)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342667) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 55528894341157) (lf 9150611975841031946284) (lf 55528894341157) (lf 55528894341157)) (node (lf 42336097181763) (lf 1103472077786349576) (lf 42336097181763) (lf 42336097181763)) (node (lf 6778552356) (lf 118759604551700) (lf 6778552356) (lf 6778552356))) (node (node (lf 80999653353768227677749252) (lf 100060390408199) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 90068884532267570048622602) (lf 7527136373262611120182) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 58829979607107) (lf 1103500669249847366) (lf 58829979607107) (lf 58829979607107)) (node (lf 1957999) (lf 909811792090742810) (lf 1957999) (lf 1957999))) (node (node (lf 1543675923) (lf 1080980467862077524) (lf 1543675923) (lf 1543675923)) (node (lf 12953460911) (lf 981890277923422272) (lf 12953460911) (lf 12953460911)) (node (lf 5436465225) (lf 828759097586614280) (lf 5436465225) (lf 5436465225)) (node (lf 2023543) (lf 101166210334758) (lf 2023543) (lf 2023543))) (node (node (lf 18143888236557) (lf 8486421093999130017820) (lf 18143888236557) (lf 18143888236557)) (node (lf 16711622839) (lf 1117024657037197384) (lf 16711622839) (lf 16711622839)) (node (lf 66526426865737) (lf 7305631306099873546252) (lf 66526426865737) (lf 66526426865737)) (node (lf 3293455) (lf 1071971072872398928) (lf 3293455) (lf 3293455)))) (node (node (node (lf 872488965) (lf 3187075) (lf 872488965) (lf 872488965)) (node (lf 125905692565637) (lf 7822284277342989189172) (lf 125905692565637) (lf 125905692565637)) (node (lf 97926681115943859833552900) (lf 1103490769752735756) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15503777959) (lf 7453223278585886048278) (lf 15503777959) (lf 15503777959))) (node (node (lf 7527046286980976582794) (lf 105557948629003) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 26941055131685) (lf 8486421108292781178934) (lf 26941055131685) (lf 26941055131685)) (node (lf 8634058123378647646346) (lf 747672307484491784) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16175194287) (lf 7305658338692754096160) (lf 16175194287) (lf 16175194287))) (node (node (lf 46732801122309) (lf 1117012562409111559) (lf 46732801122309) (lf 46732801122309)) (node (lf 3557187603) (lf 1026926274868330560) (lf 3557187603) (lf 3557187603)) (node (lf 1080978823360118928) (lf 936823494652968968) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 991320) (lf 8191246172719034187814) (lf 991320) (lf 991320))) (node (node (lf 4228128799) (lf 9150666010240467468316) (lf 4228128799) (lf 4228128799)) (node (lf 32438948806682) (lf 1026937269984608340) (lf 32438948806682) (lf 32438948806682)) (node (lf 122060489244826) (lf 7453277316283856453644) (lf 122060489244826) (lf 122060489244826)) (lf 3244315))) (node (node (node (lf 1105927) (lf 1053928084040663068) (lf 1105927) (lf 1105927)) (node (lf 8486322024707295297670) (lf 8412634130898297126964) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 43435608825923) (lf 1103496268653133856) (lf 43435608825923) (lf 43435608825923)) (node (lf 2040049) (lf 909828289865531414) (lf 2040049) (lf 2040049))) (node (node (lf 1433739) (lf 9328836680) (lf 1433739) (lf 1433739)) (node (lf 1062944631225090188) (lf 8486529194683838267446) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 130306155323533) (lf 5903651732698609958920) (lf 130306155323533) (lf 130306155323533)) (node (lf 16175194289) (lf 7674737335355692335136) (lf 16175194289) (lf 16175194289))) (node (node (lf 14563860617) (lf 1117021358502264839) (lf 14563860617) (lf 14563860617)) (node (lf 29140413874196) (lf 1026932871938015304) (lf 29140413874196) (lf 29140413874196)) (node (lf 981901281160872082) (lf 693631310173995020) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 17181884638) (lf 882806693846089776) (lf 17181884638) (lf 17181884638))) (node (node (lf 2214846493) (lf 9150422824656682041388) (lf 2214846493) (lf 2214846493)) (node (lf 1581121) (lf 8855491114249139077204) (lf 1581121) (lf 1581121)) (node (lf 6376071201) (lf 7969885229540465754124) (lf 6376071201) (lf 6376071201)) (lf 3162411))) (node (node (node (lf 1187977) (lf 1080958477897957420) (lf 1187977) (lf 1187977)) (node (lf 1351817) (lf 8412697181293080428596) (lf 1351817) (lf 1351817)) (node (lf 44535120453701) (lf 1103512761730449446) (lf 44535120453701) (lf 44535120453701)) (node (lf 1071986469458690250) (lf 720660606935629850) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 5435957257) (lf 1026932874287022156) (lf 5435957257) (lf 5435957257)) (node (lf 11745452199) (lf 1080966172667084858) (lf 11745452199) (lf 11745452199)) (node (lf 6375989319) (lf 8781370829800298774536) (lf 6375989319) (lf 6375989319)) (node (lf 64877763379250) (lf 999900283352629284) (lf 64877763379250) (lf 64877763379250))) (node (node (lf 85232590957989897477251082) (lf 7527091322972686172188) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 135802102669463) (lf 131948912230472) (lf 135802102669463) (lf 135802102669463)) (node (lf 52232775720983) (lf 7305586270103599759372) (lf 52232775720983) (lf 52232775720983)) (node (lf 3178761) (lf 108863999754302) (lf 3178761) (lf 3178761))) (node (node (lf 2885984291) (lf 7822338316140471222316) (lf 2885984291) (lf 2885984291)) (node (lf 4765294659) (lf 9150612001129799385178) (lf 4765294659) (lf 4765294659)) (node (lf 7181459491) (lf 101166210138132) (lf 7181459491) (lf 7181459491)) (lf 3195205))))) (node (node (node (node (node (lf 90117) (lf 3162439) (lf 90117) (lf 90117)) (node (lf 15235063971) (lf 8412670155297269645356) (lf 15235063971) (lf 15235063971)) (node (lf 13356277955) (lf 8855473108646722584676) (lf 13356277955) (lf 13356277955)) (node (lf 15772475619) (lf 1071947978161569812) (lf 15772475619) (lf 15772475619))) (node (node (lf 614411) (lf 98965375221812) (lf 614411) (lf 614411)) (node (lf 828759099600830600) (lf 8634103146174271488052) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 48933166964745) (lf 1103496269726875696) (lf 48933166964745) (lf 48933166964745)) (node (lf 16175177963) (lf 7305658335394219212826) (lf 16175177963) (lf 16175177963))) (node (node (lf 10805715085) (lf 1080976068271767563) (lf 10805715085) (lf 10805715085)) (node (lf 35737416622125) (lf 9150539925943575281722) (lf 35737416622125) (lf 35737416622125)) (node (lf 14966989007) (lf 828753600028393480) (lf 14966989007) (lf 14966989007)) (node (lf 2023651) (lf 7453376408669798318116) (lf 2023651) (lf 2023651))) (node (node (lf 120407060603027) (lf 864776895194464284) (lf 120407060603027) (lf 120407060603027)) (node (lf 9076626847213796245654) (lf 1080983764853276744) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 4353854988144777773126) (lf 6272586616372495335436) (lf 4353854988144777773126) (lf 4353854988144777773126)) (node (lf 3326217) (lf 909834889216999492) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1597573) (lf 3342673) (lf 1597573) (lf 1597573)) (node (lf 12148056227) (lf 9150666019036560490540) (lf 12148056227) (lf 12148056227)) (node (lf 55531042021443) (lf 1103489669972656136) (lf 55531042021443) (lf 55531042021443)) (node (lf 1892455) (lf 936857579513495572) (lf 1892455) (lf 1892455))) (node (node (lf 112709673787525) (lf 981884783653765174) (lf 112709673787525) (lf 112709673787525)) (node (lf 129204227498147) (lf 918834384642572342) (lf 129204227498147) (lf 129204227498147)) (node (lf 120410416455883) (lf 6493884492663606050824) (lf 120410416455883) (lf 120410416455883)) (node (lf 61030076833839) (lf 7674737332057157451802) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 5570256915) (lf 119856096297046) (lf 5570256915) (lf 5570256915)) (node (lf 106114751766673) (lf 1116998268757803072) (lf 106114751766673) (lf 106114751766673)) (node (lf 7583965261) (lf 7969786148149640167432) (lf 7583965261) (lf 7583965261)) (node (lf 7986798647) (lf 972878685722574886) (lf 7986798647) (lf 7986798647))) (node (node (lf 15944663597068) (lf 9150539909450900865052) (lf 15944663597068) (lf 15944663597068)) (node (lf 16711622837) (lf 9150539935839179931724) (lf 16711622837) (lf 16711622837)) (node (lf 52232909840411) (lf 828753600296828940) (lf 52232909840411) (lf 52232909840411)) (node (lf 3277077) (lf 936857579513495614) (lf 3277077) (lf 3277077)))) (node (node (node (lf 2483134469) (lf 9060401163) (lf 2483134469) (lf 2483134469)) (node (lf 56628540137507) (lf 918833285130944564) (lf 56628540137507) (lf 56628540137507)) (node (lf 125908377247941) (lf 134703462531092) (lf 125908377247941) (lf 125908377247941)) (node (lf 135805726941351) (lf 7305658333195195957270) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 647185) (lf 1116998268757737479) (lf 647185) (lf 647185)) (node (lf 26391299309580) (lf 8486457137089800208438) (lf 26391299309580) (lf 26391299309580)) (node (lf 42336231399437) (lf 909801896485748744) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040911023) (lf 7305703374689027883040) (lf 16040911023) (lf 16040911023))) (node (node (lf 10256632915856606773254) (lf 1080989262411497483) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12148170899) (lf 9150566950839874437184) (lf 12148170899) (lf 12148170899)) (node (lf 6107603027) (lf 8191237149027105013768) (lf 6107603027) (lf 6107603027)) (node (lf 9445854497302812229816) (lf 882806693443436586) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 4228112407) (lf 8633886968994110799916) (lf 4228112407) (lf 4228112407)) (node (lf 102816283967642) (lf 8412697198885266473044) (lf 102816283967642) (lf 102816283967642)) (node (lf 6376087639) (lf 936849886958714892) (lf 6376087639) (lf 6376087639)) (lf 3244321))) (node (node (node (lf 1122439) (lf 837764098019508268) (lf 1122439) (lf 1122439)) (node (lf 12416589991) (lf 954862082821095476) (lf 12416589991) (lf 12416589991)) (node (lf 56630687899719) (lf 1103490771363348516) (lf 56630687899719) (lf 56630687899719)) (node (lf 60480320979018) (lf 7305793441184017317910) (lf 60480320979018) (lf 60480320979018))) (node (node (lf 1433759) (lf 128651921014856) (lf 1433759) (lf 1433759)) (node (lf 4228259887) (lf 9150639002936354357302) (lf 4228259887) (lf 4228259887)) (node (lf 1062963875027697804) (lf 6051252706886319079432) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 17248952529) (lf 828753601907441700) (lf 17248952529) (lf 17248952529))) (node (node (lf 101165808402568) (lf 1117024658312331376) (lf 101165808402568) (lf 101165808402568)) (node (lf 134152768102564) (lf 116554004594760) (lf 134152768102564) (lf 134152768102564)) (node (lf 48384216547396) (lf 792710503452540940) (lf 48384216547396) (lf 48384216547396)) (node (lf 2105537) (lf 999900284157935664) (lf 2105537) (lf 2105537))) (node (node (lf 10625612834976808796176) (lf 8633941012189639344172) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 4362469408) (lf 1117012562409111638) (lf 4362469408) (lf 4362469408)) (node (lf 6308888608) (lf 101165404733460) (lf 6308888608) (lf 6308888608)) (lf 3178801)))) (node (node (node (node (lf 155655) (lf 3293511) (lf 155655) (lf 155655)) (node (lf 12013887651) (lf 1026915279752052780) (lf 12013887651) (lf 12013887651)) (node (lf 13624729795) (lf 9150666049822886068324) (lf 13624729795) (lf 13624729795)) (node (lf 15772442787) (lf 891809487940616212) (lf 15772442787) (lf 15772442787))) (node (node (lf 1663115) (lf 1053941275965161483) (lf 1663115) (lf 1663115)) (node (lf 32438613270563) (lf 9150620987438333214772) (lf 32438613270563) (lf 32438613270563)) (node (lf 48933703852041) (lf 134703463465030) (lf 48933703852041) (lf 48933703852041)) (node (lf 16175177957) (lf 7305703371390492999706) (lf 16175177957) (lf 16175177957))) (node (node (lf 11879456905) (lf 116557292945492) (lf 11879456905) (lf 11879456905)) (node (lf 62126769446929) (lf 9150611983537613340730) (lf 62126769446929) (lf 62126769446929)) (node (lf 16040714443) (lf 7453232278088559411208) (lf 16040714443) (lf 16040714443)) (node (lf 1859763) (lf 828755801064947750) (lf 1859763) (lf 1859763))) (node (node (lf 120409073868947) (lf 954848888547246108) (lf 120409073868947) (lf 120409073868947)) (node (lf 12416639157) (lf 1080989262411497544) (lf 12416639157) (lf 12416639157)) (node (lf 48934106603593) (lf 7453178237092054122508) (lf 48934106603593) (lf 48934106603593)) (node (lf 3260685) (lf 936857586492899398) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1204363) (lf 3318163) (lf 1204363) (lf 1204363)) (node (lf 12148121765) (lf 819754093999734836) (lf 12148121765) (lf 12148121765)) (node (lf 55531042054213) (lf 1103500665089097736) (lf 55531042054213) (lf 55531042054213)) (node (lf 531485236082262054) (lf 936859778536783892) (lf 531485236082262054) (lf 531485236082262054))) (node (node (lf 95118293049477) (lf 1116992772475125814) (lf 95118293049477) (lf 95118293049477)) (node (lf 129205167022243) (lf 1026920777310076982) (lf 129205167022243) (lf 129205167022243)) (node (lf 129207314784459) (lf 7453115184498247565320) (lf 129207314784459) (lf 129207314784459)) (node (lf 13503516619794991923246) (lf 6493992592248802672672) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 12013756563) (lf 131950455947350) (lf 12013756563) (lf 12013756563)) (node (lf 16174817457) (lf 8043735284817523802176) (lf 16174817457) (lf 16174817457)) (node (lf 5436416017) (lf 909828288926007304) (lf 5436416017) (lf 5436416017)) (node (lf 2023655) (lf 909818389160509478) (lf 2023655) (lf 2023655))) (node (node (lf 10738704538) (lf 9150566931048665137180) (lf 10738704538) (lf 10738704538)) (node (lf 16711688377) (lf 8634103159368411021388) (lf 16711688377) (lf 16711688377)) (node (lf 51683154018330) (lf 7674593209172499939340) (lf 51683154018330) (lf 51683154018330)) (node (lf 3211543) (lf 7969885260326791331908) (lf 3211543) (lf 3211543)))) (node (node (node (lf 9463472261) (lf 864776899690758172) (lf 9463472261) (lf 9463472261)) (node (lf 88859811120685952352403462) (lf 1026919677798449204) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1026937276964839618) (lf 1103478675795738646) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 1892581) (lf 828755799991205910) (lf 1892581) (lf 1892581))) (node (node (lf 81605370723245044590002182) (lf 112159246352456) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 97318390292621) (lf 1026920777310191670) (lf 97318390292621) (lf 97318390292621)) (node (lf 42336164282380) (lf 5903633718300100444168) (lf 42336164282380) (lf 42336164282380)) (node (lf 7584202832) (lf 909828290536620064) (lf 7584202832) (lf 7584202832))) (node (node (lf 12282159251) (lf 1117018061242564708) (lf 12282159251) (lf 12282159251)) (node (lf 12550824099) (lf 9150611986836148224064) (lf 12550824099) (lf 12550824099)) (node (lf 5839151171) (lf 8191246156226359771144) (lf 5839151171) (lf 5839151171)) (node (lf 17181868268) (lf 999900283755282474) (lf 17181868268) (lf 17181868268))) (node (node (lf 10805829783) (lf 7527091331768779194412) (lf 10805829783) (lf 10805829783)) (node (lf 35738356211759) (lf 8486529211176512684116) (lf 35738356211759) (lf 35738356211759)) (node (lf 6376054815) (lf 891789696731430924) (lf 6376054815) (lf 6376054815)) (lf 3309861))) (node (node (node (lf 1122313) (lf 94562832187403) (lf 1122313) (lf 1122313)) (node (lf 1515687) (lf 8855392017465150701620) (lf 1515687) (lf 1515687)) (node (lf 98531217785703672605851654) (lf 1103512761596231716) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 131407546245323) (lf 7674737329858134196246) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 1187857) (lf 136348502523976) (lf 1187857) (lf 1187857)) (node (lf 7449468971) (lf 918836583665827898) (lf 7449468971) (lf 7449468971)) (node (lf 5436465227) (lf 720650711330979848) (lf 5436465227) (lf 5436465227)) (node (lf 9445818464107209818288) (lf 828759099465662500) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 118759605141640) (lf 8855211860285916020764) (lf 118759605141640) (lf 118759605141640)) (node (lf 34638307581975) (lf 1053958868151468104) (lf 34638307581975) (lf 34638307581975)) (node (lf 119311307530437) (lf 891789696731086860) (lf 119311307530437) (lf 119311307530437)) (node (lf 3162371) (lf 7674728336952530599984) (lf 3162371) (lf 3162371))) (node (node (lf 10805813393) (lf 94563771940908) (lf 10805813393) (lf 10805813393)) (node (lf 141300197630113) (lf 1117018059967332438) (lf 141300197630113) (lf 141300197630113)) (node (lf 6913040483) (lf 101165807435796) (lf 6913040483) (lf 6913040483)) (lf 3309873)))) (node (node (node (node (lf 286739) (lf 3244363) (lf 286739) (lf 286739)) (node (lf 29140078338083) (lf 1116987273641639980) (lf 29140078338083) (lf 29140078338083)) (node (lf 15235375299) (lf 1103458883646619656) (lf 15235375299) (lf 15235375299)) (node (lf 6778798148) (lf 108863999754260) (lf 6778798148) (lf 6778798148))) (node (node (lf 42333143932933) (lf 1116991671687872523) (lf 42333143932933) (lf 42333143932933)) (node (lf 58827831861283) (lf 837769591081353270) (lf 58827831861283) (lf 58827831861283)) (node (lf 50032947060803) (lf 134703730999358) (lf 50032947060803) (lf 50032947060803)) (node (lf 15906676909) (lf 909828290133966874) (lf 15906676909) (lf 15906676909))) (node (node (lf 14027202705) (lf 1026937272601968724) (lf 14027202705) (lf 14027202705)) (node (lf 11879702701) (lf 918839882200711232) (lf 11879702701) (lf 11879702701)) (node (lf 8781650092566125297862) (lf 8781397851398063046664) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 2007269) (lf 7231916401692590342182) (lf 2007269) (lf 2007269))) (node (node (lf 8043618172539877081226) (lf 1035913683047874588) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12953526455) (lf 1117019159478976584) (lf 12953526455) (lf 12953526455)) (node (lf 66526426882121) (lf 828750301761896460) (lf 66526426882121) (lf 66526426882121)) (node (lf 3211535) (lf 936859785516154954) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1597587) (lf 3309935) (lf 1597587) (lf 1597587)) (node (lf 15369412773) (lf 837768491569725492) (lf 15369412773) (lf 15369412773)) (node (lf 55530505150469) (lf 1103472078054785036) (lf 55530505150469) (lf 55530505150469)) (node (lf 16577847527) (lf 7305631311597431685142) (lf 16577847527) (lf 16577847527))) (node (node (lf 6346382602072256233604) (lf 1080966174479351866) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 8633913990596238000266) (lf 1116992771199664182) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 8043708269824413548682) (lf 8781280757807751200776) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 132507192090799) (lf 7674584212968361459744) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 46732801122323) (lf 136348770959446) (lf 46732801122323) (lf 46732801122323)) (node (lf 3691421747) (lf 8855392024062220468288) (lf 3691421747) (lf 3691421747)) (node (lf 131955422773452) (lf 882780298319216648) (lf 131955422773452) (lf 131955422773452)) (node (lf 8121139288) (lf 7453376409769309945894) (lf 8121139288) (lf 8121139288))) (node (node (lf 1302559) (lf 8634112140179386712092) (lf 1302559) (lf 1302559)) (node (lf 32439015923739) (lf 9150639015030982262860) (lf 32439015923739) (lf 32439015923739)) (node (lf 122610245001371) (lf 828759097855049740) (lf 122610245001371) (lf 122610245001371)) (node (lf 3326231) (lf 8191327255104513048646) (lf 3326231) (lf 3326231)))) (node (node (node (lf 13221601413) (lf 85770967367708) (lf 13221601413) (lf 13221601413)) (node (lf 15503581351) (lf 1116991671688036404) (lf 15503581351) (lf 15503581351)) (node (lf 8412670172895966150788) (lf 1103489671583268896) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16712081637) (lf 7674638250666331865110) (lf 16712081637) (lf 16712081637))) (node (node (lf 1433745) (lf 116553870278667) (lf 1433745) (lf 1433745)) (node (lf 792728653582860428) (lf 1116992771199778870) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 112713566560397) (lf 7453160220494521352200) (lf 112713566560397) (lf 112713566560397)) (node (lf 16175194349) (lf 7305793446681575456800) (lf 16175194349) (lf 16175194349))) (node (node (lf 12416458903) (lf 1117019159478976523) (lf 12416458903) (lf 12416458903)) (node (lf 29140480991253) (lf 954875276826345544) (lf 29140480991253) (lf 29140480991253)) (node (lf 14295916691) (lf 8191291192222633558024) (lf 14295916691) (lf 14295916691)) (node (lf 16577847519) (lf 7674728333653995716650) (lf 16577847519) (lf 16577847519))) (node (node (lf 14966579351) (lf 8633895976193365557292) (lf 14966579351) (lf 14966579351)) (node (lf 96111964126363120197550110) (lf 8634112170965712289876) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 14967070879) (lf 7674728317161321299980) (lf 14967070879) (lf 14967070879)) (lf 3260711))) (node (node (node (lf 1188989884648439812) (lf 981879286095626284) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 1450149) (lf 1053941275965440052) (lf 1450149) (lf 1450149)) (node (lf 126457193447558) (lf 1103490771497566246) (lf 126457193447558) (lf 126457193447558)) (node (lf 131407411962027) (lf 7969930271034297679894) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 5435957261) (lf 954875280517398604) (lf 5435957261) (lf 5435957261)) (node (lf 11879702699) (lf 1026922976333332538) (lf 11879702699) (lf 11879702699)) (node (lf 5302214727) (lf 7674566185375712411656) (lf 5302214727) (lf 5302214727)) (node (lf 811091) (lf 891813892295540772) (lf 811091) (lf 811091))) (node (node (lf 50031738707987) (lf 8633886960198017777692) (lf 50031738707987) (lf 50031738707987)) (node (lf 531458844581576726) (lf 125351037157448) (lf 531458844581576726) (lf 531458844581576726)) (node (lf 134154915848388) (lf 999876089398591500) (lf 134154915848388) (lf 134154915848388)) (node (lf 3260675) (lf 8191246178216592326704) (lf 3260675) (lf 3260675))) (node (node (lf 864779649745649808) (lf 1053936877918814252) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 140750441808032) (lf 1117021358502264918) (lf 140750441808032) (lf 140750441808032)) (node (lf 6913024067) (lf 101166075904020) (lf 6913024067) (lf 6913024067)) (lf 3309887)))) (node (node (node (node (lf 1106053) (lf 3178833) (lf 1106053) (lf 1106053)) (node (lf 55528894275589) (lf 8634112148975479734316) (lf 55528894275589) (lf 55528894275589)) (node (lf 46734143692867) (lf 1103473177297993736) (lf 46734143692867) (lf 46734143692867)) (node (lf 15369789637) (lf 108856349278228) (lf 15369789637) (lf 15369789637))) (node (node (lf 81000833945388945089052676) (lf 100060390408203) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 90068884532267569981440010) (lf 7822284278442500816950) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 99739700883462732043010058) (lf 1103500669920936016) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 62129856929895) (lf 936833390257618970) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1812111379) (lf 1117009263874179079) (lf 1812111379) (lf 1812111379)) (node (lf 16174686383) (lf 1026926274868215872) (lf 16174686383) (lf 16174686383)) (node (lf 62127843434569) (lf 792708305369038856) (lf 62127843434569) (lf 62127843434569)) (node (lf 8121147495) (lf 882806693175001126) (lf 8121147495) (lf 8121147495))) (node (node (lf 15944730714125) (lf 9150503880653881835548) (lf 15944730714125) (lf 15944730714125)) (node (lf 12953526453) (lf 954875276960628812) (lf 12953526453) (lf 12953526453)) (node (lf 8120901705) (lf 7453205258689818394636) (lf 8120901705) (lf 8120901705)) (node (lf 3326223) (lf 999917876880851032) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1409359877) (lf 3219847) (lf 1409359877) (lf 1409359877)) (node (lf 125906229436549) (lf 8043645206227906461748) (lf 125906229436549) (lf 125906229436549)) (node (lf 97926681115943860034904068) (lf 1103500665357533196) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 131407143526599) (lf 7674584207470803320854) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 7527046286980775231620) (lf 918839886428602432) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 26941055131661) (lf 8855355989767643299894) (lf 26941055131661) (lf 26941055131661)) (node (lf 8634058124478159274122) (lf 792708304429285384) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040943847) (lf 7453232291282698944544) (lf 16040943847) (lf 16040943847))) (node (node (lf 10182836931262867980292) (lf 1117012562409111563) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 3959873587) (lf 1053947873035206720) (lf 3959873587) (lf 3959873587)) (node (lf 131955422773392) (lf 972852292208803848) (lf 131955422773392) (lf 131955422773392)) (node (lf 16712130777) (lf 7674755353052736733222) (lf 16712130777) (lf 16712130777))) (node (node (lf 6375612447) (lf 810742495758942252) (lf 6375612447) (lf 6375612447)) (node (lf 102816351084699) (lf 1035944469373567060) (lf 102816351084699) (lf 102816351084699)) (node (lf 122060489179290) (lf 101164465504268) (lf 122060489179290) (lf 122060489179290)) (lf 3277083))) (node (node (node (lf 73735) (lf 1116978477548142603) (lf 73735) (lf 73735)) (node (lf 11879637157) (lf 8486421107193269551156) (lf 11879637157) (lf 11879637157)) (node (lf 47833655337027) (lf 1103473179177041956) (lf 47833655337027) (lf 47833655337027)) (node (lf 136355549855972) (lf 936849887629803542) (lf 136355549855972) (lf 136355549855972))) (node (node (lf 1695883) (lf 119855827861576) (lf 1695883) (lf 1695883)) (node (lf 1062946280693858444) (lf 8855464076158700388406) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 130305886822541) (lf 7305604282303086018568) (lf 130305886822541) (lf 130305886822541)) (node (lf 132507191877809) (lf 7969885240535582031904) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 14564139159) (lf 1117021358502264843) (lf 14564139159) (lf 14564139159)) (node (lf 3557064724) (lf 1035940071326974024) (lf 3557064724) (lf 3557064724)) (node (lf 1744981) (lf 720652908340871180) (lf 1744981) (lf 1744981)) (node (lf 17181819102) (lf 891813893100847152) (lf 17181819102) (lf 17181819102))) (node (node (lf 4362346527) (lf 864785691287486508) (lf 4362346527) (lf 4362346527)) (node (lf 35738356162593) (lf 9150639019429028773972) (lf 35738356162593) (lf 35738356162593)) (node (lf 6376005665) (lf 8191246158425383026700) (lf 6376005665) (lf 6376005665)) (lf 3195179))) (node (node (node (lf 1138699) (lf 1116987273641295879) (lf 1138699) (lf 1138699)) (node (lf 12416589961) (lf 8634058110177997701172) (lf 12416589961) (lf 12416589961)) (node (lf 48933166964805) (lf 134702523875376) (lf 48933166964805) (lf 48933166964805)) (node (lf 1071986469458690218) (lf 7305631313796454940698) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 3288604689) (lf 1026932871938015243) (lf 3288604689) (lf 3288604689)) (node (lf 16040452267) (lf 1116994970222919738) (lf 16040452267) (lf 16040452267)) (node (lf 7449731143) (lf 6493992579054663139336) (lf 7449731143) (lf 7449731143)) (node (lf 2023669) (lf 891802890870964260) (lf 2023669) (lf 2023669))) (node (node (lf 85232590957989897410068490) (lf 8412535038512355262492) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 100617327796375) (lf 136347495612488) (lf 100617327796375) (lf 100617327796375)) (node (lf 65426915254343) (lf 7453160222693544607756) (lf 65426915254343) (lf 65426915254343)) (node (lf 3211529) (lf 111063023042622) (lf 3211529) (lf 3211529))) (node (node (lf 3422855203) (lf 8412634126500250615852) (lf 3422855203) (lf 3422855203)) (node (lf 5033730115) (lf 9150621008329054142554) (lf 5033730115) (lf 5033730115)) (node (lf 15504023779) (lf 882796790993436692) (lf 15504023779) (lf 15504023779)) (lf 3227973))))) (node (node (node (node (node (lf 155653) (lf 3211591) (lf 155653) (lf 155653)) (node (lf 11476983971) (lf 8486457131592242069548) (lf 11476983971) (lf 11476983971)) (node (lf 13624713411) (lf 9150621013826612281444) (lf 13624713411) (lf 13624713411)) (node (lf 15504007363) (lf 909820588183601172) (lf 15504007363) (lf 15504007363))) (node (node (lf 1155211) (lf 918833285130780683) (lf 1155211) (lf 1155211)) (node (lf 1400875) (lf 8855464075059188760628) (lf 1400875) (lf 1400875)) (node (lf 48933703852101) (lf 1103500667773452336) (lf 48933703852101) (lf 48933703852101)) (node (lf 15906726117) (lf 7453232287984164061210) (lf 15906726117) (lf 15906726117))) (node (node (lf 11879456909) (lf 1080976070084001868) (lf 11879456909) (lf 11879456909)) (node (lf 62126769446959) (lf 1026922976333447226) (lf 62126769446959) (lf 62126769446959)) (node (lf 16040730831) (lf 747672309095251976) (lf 16040730831) (lf 16040730831)) (node (lf 2023635) (lf 7674737337554715590692) (lf 2023635) (lf 2023635))) (node (node (lf 120409073885339) (lf 8412580074508629049372) (lf 120409073885339) (lf 120409073885339)) (node (lf 1107986675685179542) (lf 1117012562409111624) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 4353854988144777773078) (lf 828747003226963980) (lf 4353854988144777773078) (lf 4353854988144777773078)) (node (lf 3178765) (lf 936856486981271620) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1204359) (lf 3211615) (lf 1204359) (lf 1204359)) (node (lf 15369281699) (lf 819754093060210740) (lf 15369281699) (lf 15369281699)) (node (lf 46734412161093) (lf 1103490769484300296) (lf 46734412161093) (lf 46734412161093)) (node (lf 65428391780423) (lf 972886377069330452) (lf 65428391780423) (lf 65428391780423))) (node (node (lf 95118293082253) (lf 1116992771199516679) (lf 95118293082253) (lf 95118293082253)) (node (lf 129205167038635) (lf 954863182198407222) (lf 129205167038635) (lf 129205167038635)) (node (lf 129206509478091) (lf 828739306377019400) (lf 129206509478091) (lf 129206509478091)) (node (lf 110620845065368920025317422) (lf 8191246166121964421146) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 10403111059) (lf 125353654517846) (lf 10403111059) (lf 10403111059)) (node (lf 132504104607917) (lf 7822338327135587500096) (lf 132504104607917) (lf 132504104607917)) (node (lf 5436448785) (lf 101164197068808) (lf 5436448785) (lf 5436448785)) (node (lf 7986667575) (lf 999900283486847014) (lf 7986667575) (lf 7986667575))) (node (node (lf 17594132365324) (lf 1026906483659030556) (lf 17594132365324) (lf 17594132365324)) (node (lf 16711622837) (lf 1080976068271849548) (lf 16711622837) (lf 16711622837)) (node (lf 50033349713947) (lf 7231871351402665394188) (lf 50033349713947) (lf 50033349713947)) (node (lf 3293461) (lf 972886377069330494) (lf 3293461) (lf 3293461)))) (node (node (node (lf 4630618117) (lf 131950455947275) (lf 4630618117) (lf 4630618117)) (node (lf 10846928735012479320070) (lf 954862082686779444) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 117111747289221) (lf 134703730999316) (lf 117111747289221) (lf 117111747289221)) (node (lf 135805189808295) (lf 7453232285785140805654) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 385055) (lf 1116998269764829248) (lf 385055) (lf 385055)) (node (lf 24741830492172) (lf 8634031089679745056822) (lf 24741830492172) (lf 24741830492172)) (node (lf 44535388872717) (lf 936823494652624904) (lf 44535388872717) (lf 44535388872717)) (node (lf 8855513644349823500462) (lf 7453277327278972731424) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 10256777031044682629126) (lf 1117018059967332359) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 12550856883) (lf 8486529200181396406336) (lf 12550856883) (lf 12550856883)) (node (lf 5704933443) (lf 7453376393276635529224) (lf 5704933443) (lf 5704933443)) (node (lf 2105589) (lf 909828291207708714) (lf 2105589) (lf 2105589))) (node (node (lf 6375596055) (lf 8855247897879028072492) (lf 6375596055) (lf 6375596055)) (node (lf 35738356244535) (lf 8486484175180238897236) (lf 35738356244535) (lf 35738356244535)) (node (lf 6376087631) (lf 972878683977744396) (lf 6376087631) (lf 6376087631)) (lf 3277089))) (node (node (node (lf 1237127) (lf 864785695783780396) (lf 1237127) (lf 1237127)) (node (lf 11879637129) (lf 8043735278220454035508) (lf 11879637129) (lf 11879637129)) (node (lf 47834057990211) (lf 1103496268921569316) (lf 47834057990211) (lf 47834057990211)) (node (lf 60480320978986) (lf 7674728322658879438870) (lf 60480320978986) (lf 60480320978986))) (node (node (lf 1695903) (lf 131950455947336) (lf 1695903) (lf 1695903)) (node (lf 7449485359) (lf 9150666024534118629430) (lf 7449485359) (lf 7449485359)) (node (lf 1062962225558880396) (lf 6125039683181291503624) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 17248952497) (lf 7305658340891777351716) (lf 17248952497) (lf 17248952497))) (node (node (lf 118757994446984) (lf 774704902646890524) (lf 118757994446984) (lf 118757994446984)) (node (lf 1499191) (lf 981901273039798344) (lf 1499191) (lf 1499191)) (node (lf 48384216547348) (lf 101164465160204) (lf 48384216547348) (lf 48384216547348)) (node (lf 17249018097) (lf 891809487940730928) (lf 17249018097) (lf 17249018097))) (node (node (lf 10805829789) (lf 9150449846254446313516) (lf 10805829789) (lf 10805829789)) (node (lf 106115288670369) (lf 1035953265466703958) (lf 106115288670369) (lf 106115288670369)) (node (lf 51682952740896) (lf 84666556301332) (lf 51682952740896) (lf 51682952740896)) (lf 3211569)))) (node (node (node (node (lf 155659) (lf 3342663) (lf 155659) (lf 155659)) (node (lf 15235113123) (lf 1035922479141011500) (lf 15235113123) (lf 15235113123)) (node (lf 14161600707) (lf 9150639029324633423974) (lf 14161600707) (lf 14161600707)) (node (lf 8634112179769926238370) (lf 909823886718533652) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 1155085) (lf 1080962874132037643) (lf 1155085) (lf 1155085)) (node (lf 58826892337187) (lf 8855491096656953032756) (lf 58826892337187) (lf 58826892337187)) (node (lf 1663051) (lf 134704134553680) (lf 1663051) (lf 1663051)) (node (lf 16175177933) (lf 7453277323980437848090) (lf 16175177933) (lf 16175177933))) (node (node (lf 14026940553) (lf 116557561380948) (lf 14026940553) (lf 14026940553)) (node (lf 11215908654132681342992) (lf 9150620990736868098106) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14966972615) (lf 7674593206973476683784) (lf 14966972615) (lf 14966972615)) (node (lf 1728691) (lf 7231889380094826070054) (lf 1728691) (lf 1728691))) (node (node (lf 6862900449933387776138) (lf 85767678918684) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12416639157) (lf 1117018059967332424) (lf 12416639157) (lf 12416639157)) (node (lf 66526426882133) (lf 6051252709085342334988) (lf 66526426882133) (lf 66526426882133)) (node (lf 3293453) (lf 972886383511928902) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1335435) (lf 3162479) (lf 1335435) (lf 1335435)) (node (lf 11611185285) (lf 8043600170231632674868) (lf 11611185285) (lf 11611185285)) (node (lf 55530236715013) (lf 1103503963624030216) (lf 55530236715013) (lf 55530236715013)) (node (lf 531481387455791142) (lf 972891874627551252) (lf 531481387455791142) (lf 531481387455791142))) (node (node (lf 112710479093893) (lf 864793392365174842) (lf 112710479093893) (lf 112710479093893)) (node (lf 6862972516324592599178) (lf 1035927976699035702) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 129206509461699) (lf 7674476113383164837896) (lf 129206509461699) (lf 129206509461699)) (node (lf 132507192090855) (lf 828752502127362080) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 14161240211) (lf 136347495612423) (lf 14161240211) (lf 14161240211)) (node (lf 16174686353) (lf 8412670166292385923136) (lf 16174686353) (lf 16174686353)) (node (lf 101553901283135817486237712) (lf 936849886690279432) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 2023607) (lf 7305793449980110340134) (lf 2023607) (lf 2023607))) (node (node (lf 87971467575436) (lf 8486529180390187106332) (lf 87971467575436) (lf 87971467575436)) (node (lf 2039993) (lf 8855464088253328293964) (lf 2039993) (lf 2039993)) (node (lf 50033282596890) (lf 828755799320117260) (lf 50033282596890) (lf 50033282596890)) (node (lf 3227927) (lf 8191246189211708604484) (lf 3227927) (lf 3227927)))) (node (node (node (lf 11074084997) (lf 85771235688476) (lf 11074084997) (lf 11074084997)) (node (lf 12282290339) (lf 1035926877187407924) (lf 12282290339) (lf 12282290339)) (node (lf 954875284410613892) (lf 1103489670912180246) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 16712081639) (lf 7453250300183650320406) (lf 16712081639) (lf 16712081639))) (node (node (lf 1187979) (lf 112159514787912) (lf 1187979) (lf 1187979)) (node (lf 95119232770189) (lf 1035927976699150390) (lf 95119232770189) (lf 95119232770189)) (node (lf 43985633050636) (lf 828744803935240200) (lf 43985633050636) (lf 43985633050636)) (node (lf 7584202800) (lf 936849888300892192) (lf 7584202800) (lf 7584202800))) (node (node (lf 12282224791) (lf 1053968763756265483) (lf 12282224791) (lf 12282224791)) (node (lf 12550824083) (lf 9150620994035402981440) (lf 12550824083) (lf 12550824083)) (node (lf 6107586627) (lf 7674755336560062316552) (lf 6107586627) (lf 6107586627)) (node (lf 17249001711) (lf 909820588183765034) (lf 17249001711) (lf 17249001711))) (node (node (lf 14966595743) (lf 7822239236948668891180) (lf 14966595743) (lf 14966595743)) (node (lf 35738356211743) (lf 8634103163766457532500) (lf 35738356211743) (lf 35738356211743)) (node (lf 52232909938767) (lf 909804095509348364) (lf 52232909938767) (lf 52232909938767)) (lf 3162407))) (node (node (node (lf 1188959098322862084) (lf 918828887084204043) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 1368201) (lf 9150539922645040398388) (lf 1368201) (lf 1368201)) (node (lf 98531217821735768159698950) (lf 1103478676869480486) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 131407546245291) (lf 7969885235038023893014) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 1140957193) (lf 136347495497739) (lf 1140957193) (lf 1140957193)) (node (lf 4228243495) (lf 954865381221662778) (lf 4228243495) (lf 4228243495)) (node (lf 5436465223) (lf 7231844327605877866504) (lf 5436465223) (lf 5436465223)) (node (lf 974947) (lf 7231916400593078714404) (lf 974947) (lf 974947))) (node (node (lf 1269787) (lf 9150359765465805717532) (lf 1269787) (lf 1269787)) (node (lf 65425170161703) (lf 1080980466318344264) (lf 65425170161703) (lf 65425170161703)) (node (lf 1098997070630109380) (lf 909804095509004300) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 3187075) (lf 7453376415266868084784) (lf 3187075) (lf 3187075))) (node (node (lf 12953329821) (lf 981879282807144492) (lf 12953329821) (lf 12953329821)) (node (lf 106115221553312) (lf 1053968763756265558) (lf 106115221553312) (lf 106115221553312)) (node (lf 7181475939) (lf 87965091233812) (lf 7181475939) (lf 7181475939)) (lf 3162431)))) (node (node (node (node (lf 548883) (lf 3260747) (lf 548883) (lf 548883)) (node (lf 55528894275619) (lf 9150566939844758159404) (lf 55528894275619) (lf 55528894275619)) (node (lf 8338874188302428700867) (lf 1103464381204840456) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 6778798116) (lf 111063023042580) (lf 6778798116) (lf 6778798116))) (node (node (lf 42334217674757) (lf 1116991672963498036) (lf 42334217674757) (lf 42334217674757)) (node (lf 90067113590792198824411146) (lf 9150422830154240180278) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 58829979623499) (lf 1103490773510832196) (lf 58829979623499) (lf 58829979623499)) (node (lf 15906480301) (lf 936849887898239002) (lf 15906480301) (lf 15906480301))) (node (node (lf 7674638256168252833928) (lf 1035944469373550603) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 106114751783085) (lf 954868679756546112) (lf 106114751783085) (lf 106114751783085)) (node (lf 1712209) (lf 7453250292487068925960) (lf 1712209) (lf 1712209)) (node (lf 2007253) (lf 7305703377987562766374) (lf 2007253) (lf 2007253))) (node (node (lf 1286173) (lf 1080949679992668188) (lf 1286173) (lf 1286173)) (node (lf 1515703) (lf 1080992560946430024) (lf 1515703) (lf 1515703)) (node (lf 5973385289) (lf 720652910354235404) (lf 5973385289) (lf 5973385289)) (node (lf 3244303) (lf 972888582535184458) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1597603) (lf 3342703) (lf 1597603) (lf 1597603)) (node (lf 15369281669) (lf 9150422829054728552500) (lf 15369281669) (lf 15369281669)) (node (lf 97926090784102505085681668) (lf 1103473177566429196) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16040911047) (lf 7674566193072293806102) (lf 16040911047) (lf 16040911047))) (node (node (lf 7526974222789667537028) (lf 1116994970222805003) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 8633913991695749628042) (lf 7822338321638029361206) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 8634004080183119200394) (lf 675614712372822024) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16175194343) (lf 6494001599448057430048) (lf 16175194343) (lf 16175194343))) (node (node (lf 29139004465157) (lf 1053962168901124186) (lf 29139004465157) (lf 29139004465157)) (node (lf 3959857203) (lf 9150539929242110165056) (lf 3959857203) (lf 3959857203)) (node (lf 114912791199888) (lf 891787497708175368) (lf 114912791199888) (lf 114912791199888)) (node (lf 991350) (lf 7674737338654227218470) (lf 991350) (lf 991350))) (node (node (lf 2214846491) (lf 9150620974244193681436) (lf 2214846491) (lf 2214846491)) (node (lf 34088820293674) (lf 9150666036628746534988) (lf 34088820293674) (lf 34088820293674)) (node (lf 120410684874907) (lf 7231916387398939181068) (lf 120410684874907) (lf 120410684874907)) (lf 3162395))) (node (node (node (lf 13221798021) (lf 85771235803164) (lf 13221798021) (lf 13221798021)) (node (lf 15503646887) (lf 918833285802065972) (lf 15503646887) (lf 15503646887)) (node (lf 1026937276964839556) (lf 1103490771094913056) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 1974501) (lf 7969786155846221561878) (lf 1974501) (lf 1974501))) (node (node (lf 1695889) (lf 116557561364552) (lf 1695889) (lf 1695889)) (node (lf 1062946280693907620) (lf 8412697182392592056374) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 130305886871693) (lf 7674521149379438624776) (lf 130305886871693) (lf 130305886871693)) (node (lf 17248952559) (lf 7674728328156437577760) (lf 17248952559) (lf 17248952559))) (node (node (lf 14563942551) (lf 1117019160754192486) (lf 14563942551) (lf 14563942551)) (node (lf 3557179428) (lf 112155958018120) (lf 3557179428) (lf 3557179428)) (node (lf 14698569923) (lf 8191327221019652587528) (lf 14698569923) (lf 14698569923)) (node (lf 140753999085790) (lf 8781532978078582079530) (lf 140753999085790) (lf 140753999085790))) (node (node (lf 1318945) (lf 9150404810258172526636) (lf 1318945) (lf 1318945)) (node (lf 11732417495893935505438) (lf 8855473099850629562452) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 122610177917086) (lf 7453376395475658784780) (lf 122610177917086) (lf 122610177917086)) (lf 3309863))) (node (node (node (lf 1188989885118226438) (lf 1053936877918584843) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 12416491657) (lf 1080962874132316212) (lf 12416491657) (lf 12416491657)) (node (lf 126457663250566) (lf 1103496269055787046) (lf 126457663250566) (lf 126457663250566)) (node (lf 131407411765419) (lf 8781623039076013375510) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 2214731785) (lf 112159246434380) (lf 2214731785) (lf 2214731785)) (node (lf 11879702695) (lf 1035930175722291258) (lf 11879702695) (lf 11879702695)) (node (lf 6375989323) (lf 7969714090555602108424) (lf 6375989323) (lf 6375989323)) (node (lf 811059) (lf 909828290805055524) (lf 811059) (lf 811059))) (node (node (lf 85231410240267290920763402) (lf 8855247889082935050268) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 101717107957911) (lf 126450683002952) (lf 101717107957911) (lf 101717107957911)) (node (lf 48934106587207) (lf 1071933684510261260) (lf 48934106587207) (lf 48934106587207)) (node (lf 3293443) (lf 7674755358550294872112) (lf 3293443) (lf 3293443))) (node (node (lf 1335331) (lf 1080958476085690412) (lf 1335331) (lf 1335331)) (node (lf 1153027619828400288) (lf 1117024657037197398) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 6913024035) (lf 891802890870751252) (lf 6913024035) (lf 6913024035)) (lf 3350935)))) (node (node (node (node (lf 1138821) (lf 3211601) (lf 1138821) (lf 1138821)) (node (lf 10773132750418740527108) (lf 9150620983040286703660) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 55530236715075) (lf 1103478674856214536) (lf 55530236715075) (lf 55530236715075)) (node (lf 15906676933) (lf 111055640969236) (lf 15906676933) (lf 15906676933))) (node (node (lf 81000834017446539126980612) (lf 954863185889493046) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 102816082665643) (lf 864791189785149494) (lf 102816082665643) (lf 102816082665643)) (node (lf 99740291179273090748661770) (lf 630578715964833800) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 62129856929871) (lf 7305793443383040573466) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 5570207763) (lf 1117009263874179083) (lf 5570207763) (lf 5570207763)) (node (lf 12953460909) (lf 1035933474257174592) (lf 12953460909) (lf 12953460909)) (node (lf 7583965263) (lf 7231916385199915925512) (lf 7583965263) (lf 7583965263)) (node (lf 8121147479) (lf 891813892429758502) (lf 8121147479) (lf 8121147479))) (node (node (lf 18143888187405) (lf 954848888681562140) (lf 18143888187405) (lf 18143888187405)) (node (lf 12953526453) (lf 8412670172889455689804) (lf 12953526453) (lf 12953526453)) (node (lf 16711885013) (lf 7674566187574735667212) (lf 16711885013) (lf 16711885013)) (node (lf 3178773) (lf 1071975470918910040) (lf 3178773) (lf 3178773)))) (node (node (node (lf 2483101701) (lf 100064618266635) (lf 2483101701) (lf 2483101701)) (node (lf 8412526040113556504708) (lf 8412580087702768582708) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 117111747289283) (lf 134700912082964) (lf 117111747289283) (lf 117111747289283)) (node (lf 131407143526567) (lf 7969732112650693017622) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 139275) (lf 954868683179196480) (lf 139275) (lf 139275)) (node (lf 24741897609229) (lf 9150503894947532996662) (lf 24741897609229) (lf 24741897609229)) (node (lf 1679437) (lf 101164196724744) (lf 1679437) (lf 1679437)) (node (lf 16040943823) (lf 7674593220167616217120) (lf 16040943823) (lf 16040943823))) (node (node (lf 10182981046450943836164) (lf 1117012563684425818) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 12282405043) (lf 1116998268757917760) (lf 12282405043) (lf 12282405043)) (node (lf 131955422757008) (lf 7305793433487435923464) (lf 131955422757008) (lf 131955422757008)) (node (lf 17249018073) (lf 8191291208715307974694) (lf 17249018073) (lf 17249018073))) (node (node (lf 2080595991) (lf 7822230229749414133804) (lf 2080595991) (lf 2080595991)) (node (lf 12550815914) (lf 1053958868151484500) (lf 12550815914) (lf 12550815914)) (node (lf 120410617757850) (lf 882806691430170636) (lf 120410617757850) (lf 120410617757850)) (lf 3293467))) (node (node (node (lf 188423) (lf 1116978478823964700) (lf 188423) (lf 188423)) (node (lf 12416508069) (lf 8633995059783214399540) (lf 12416508069) (lf 12416508069)) (node (lf 56629748359235) (lf 1103478676735262756) (lf 56629748359235) (lf 56629748359235)) (node (lf 1925227) (lf 972878684648833046) (lf 1925227) (lf 1925227))) (node (node (lf 1302663) (lf 119856096297032) (lf 1302663) (lf 1302663)) (node (lf 1433647) (lf 9150611981338590085174) (lf 1433647) (lf 1433647)) (node (lf 1062963875027697860) (lf 7453178234893030866952) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 16175177937) (lf 8191246169420499304480) (lf 16175177937) (lf 16175177937))) (node (node (lf 14563942537) (lf 1117021359777448042) (lf 14563942537) (lf 14563942537)) (node (lf 1098979476296319140) (lf 1053954470104891464) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 48933972369429) (lf 738667307118788620) (lf 48933972369429) (lf 48933972369429)) (node (lf 16510730462) (lf 909828291610361904) (lf 16510730462) (lf 16510730462))) (node (node (lf 2214830097) (lf 7822284272944942678060) (lf 2214830097) (lf 2214830097)) (node (lf 4362584112) (lf 9150666041026793046100) (lf 4362584112) (lf 4362584112)) (node (lf 5973352481) (lf 882787994900283412) (lf 5973352481) (lf 5973352481)) (lf 3244331))) (node (node (node (lf 106507) (lf 1116987273641295883) (lf 106507) (lf 106507)) (node (lf 1515697) (lf 8855419039062914973748) (lf 1515697) (lf 1515697)) (node (lf 40136939708425) (lf 1103489672657010736) (lf 40136939708425) (lf 40136939708425)) (node (lf 1071986469458493610) (lf 7453205266386399789082) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 5436088337) (lf 1035940071326973963) (lf 5436088337) (lf 5436088337)) (node (lf 16040452263) (lf 9150503897146556252218) (lf 16040452263) (lf 16040452263)) (node (lf 7449862223) (lf 828752500516749320) (lf 7449862223) (lf 7449862223)) (node (lf 2007267) (lf 909817289648881700) (lf 2007267) (lf 2007267))) (node (node (lf 102815008792731) (lf 9150404801462079504412) (lf 102815008792731) (lf 102815008792731)) (node (lf 828762948696850582) (lf 1026940568519524424) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 48934106488855) (lf 7674521151578461880332) (lf 48934106488855) (lf 48934106488855)) (node (lf 3227913) (lf 114361557975102) (lf 3227913) (lf 3227913))) (node (node (lf 2886000675) (lf 9150503889449974857772) (lf 2886000675) (lf 2886000675)) (node (lf 5033746499) (lf 9150639022727563657306) (lf 5033746499) (lf 5033746499)) (node (lf 15772459235) (lf 891803990382395412) (lf 15772459235) (lf 15772459235)) (lf 3260741))))) (node (node (node (node (node (lf 286725) (lf 3227975) (lf 286725) (lf 286725)) (node (lf 12013854883) (lf 8855392013067104190508) (lf 12013854883) (lf 12013854883)) (node (lf 14161584323) (lf 8855491123045232099428) (lf 14161584323) (lf 14161584323)) (node (lf 15504007331) (lf 101166881308692) (lf 15504007331) (lf 15504007331))) (node (node (lf 1269899) (lf 918833289358835764) (lf 1269899) (lf 1269899)) (node (lf 25841543503907) (lf 9150611980239078457396) (lf 25841543503907) (lf 25841543503907)) (node (lf 44535120437257) (lf 1103512762401538096) (lf 44535120437257) (lf 44535120437257)) (node (lf 15906726093) (lf 828755800259641370) (lf 15906726093) (lf 15906726093))) (node (node (lf 14026940557) (lf 1117004865827602443) (lf 14026940557) (lf 14026940557)) (node (lf 35737416605713) (lf 1116994970223034426) (lf 35737416605713) (lf 35737416605713)) (node (lf 13893198023) (lf 7231871349203642138632) (lf 13893198023) (lf 13893198023)) (node (lf 2023603) (lf 7969885242734605287460) (lf 2023603) (lf 2023603))) (node (node (lf 102815008776339) (lf 9150449837458353291292) (lf 102815008776339) (lf 102815008776339)) (node (lf 1107986125593821334) (lf 1035953265466703944) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1777753) (lf 693631312589963276) (lf 1777753) (lf 1777753)) (node (lf 3195149) (lf 1071964475802632260) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1335431) (lf 3244383) (lf 1335431) (lf 1335431)) (node (lf 125905692565667) (lf 7527091336166825705524) (lf 125905692565667) (lf 125905692565667)) (node (lf 55530505183301) (lf 1103492968507588616) (lf 55530505183301) (lf 55530505183301)) (node (lf 61029808136231) (lf 999907975236206612) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 112710479126669) (lf 1116992772206690358) (lf 112710479126669) (lf 112710479126669)) (node (lf 102816082649251) (lf 100061330079798) (lf 102816082649251) (lf 102816082649251)) (node (lf 120410282221763) (lf 7231754255613330292744) (lf 120410282221763) (lf 120410282221763)) (node (lf 13503521126143666798638) (lf 7674755346455666966554) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 12013723795) (lf 126450683002891) (lf 12013723795) (lf 12013723795)) (node (lf 132503030833297) (lf 8412634137495366893632) (lf 132503030833297) (lf 132503030833297)) (node (lf 62127843418129) (lf 882806691161735176) (lf 62127843418129) (lf 62127843418129)) (node (lf 2040055) (lf 1071957877524906022) (lf 2040055) (lf 2040055))) (node (node (lf 88521223397517) (lf 1116978477548617756) (lf 88521223397517) (lf 88521223397517)) (node (lf 1581241) (lf 1117004865827684428) (lf 1581241) (lf 1581241)) (node (lf 51683154083914) (lf 7305658327697637818380) (lf 51683154083914) (lf 51683154083914)) (node (lf 3326229) (lf 936859778536783934) (lf 3326229) (lf 3326229)))) (node (node (node (lf 2483200005) (lf 774704907143184412) (lf 2483200005) (lf 2483200005)) (node (lf 10847144907794593103878) (lf 98961818452020) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 125907840311429) (lf 134704133701652) (lf 125907840311429) (lf 125907840311429)) (node (lf 9076870067985174806694) (lf 7674593214670058078230) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 647199) (lf 1116998268757737483) (lf 647199) (lf 647199)) (node (lf 26391299260428) (lf 8855392018564662329398) (lf 26391299260428) (lf 26391299260428)) (node (lf 43985633099844) (lf 972852292208459784) (lf 43985633099844) (lf 43985633099844)) (node (lf 1974385) (lf 7674638256163890004000) (lf 1974385) (lf 1974385))) (node (node (lf 84023517546408279781031942) (lf 1117018060974129252) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12282388643) (lf 8634103152771341254720) (lf 12282388643) (lf 12282388643)) (node (lf 5704933395) (lf 7674737322161552801800) (lf 5704933395) (lf 5704933395)) (node (lf 2105581) (lf 936849888971980842) (lf 2105581) (lf 2105581))) (node (node (lf 6375858207) (lf 9150395803058917769260) (lf 6375858207) (lf 6375858207)) (node (lf 35738356244527) (lf 8855419056655101018196) (lf 35738356244527) (lf 35738356244527)) (node (lf 6376087583) (lf 999900281742016524) (lf 6376087583) (lf 6376087583)) (lf 3195173))) (node (node (node (lf 1368199) (lf 94562832187399) (lf 1368199) (lf 1368199)) (node (lf 1450151) (lf 8486457135990288580660) (lf 1450151) (lf 1450151)) (node (lf 56630151012419) (lf 1103500666968145956) (lf 56630151012419) (lf 56630151012419)) (node (lf 60480320782378) (lf 7969876227838769135638) (lf 60480320782378) (lf 60480320782378))) (node (node (lf 1695919) (lf 131950724382792) (lf 1695919) (lf 1695919)) (node (lf 3154468903) (lf 864793387868880954) (lf 3154468903) (lf 3154468903)) (node (lf 1062963875027648652) (lf 6493974564656153624584) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 16174948529) (lf 7453232293481722200100) (lf 16174948529) (lf 16174948529))) (node (node (lf 118759605141654) (lf 8412490002516081475612) (lf 118759605141654) (lf 118759605141654)) (node (lf 34638307680295) (lf 1026937269984591944) (lf 34638307680295) (lf 34638307680295)) (node (lf 46734747664404) (lf 76969974857740) (lf 46734747664404) (lf 46734747664404)) (node (lf 17249018049) (lf 909823886718648368) (lf 17249018049) (lf 17249018049))) (node (node (lf 106113677910173) (lf 918828887084433452) (lf 106113677910173) (lf 106113677910173)) (node (lf 141300197695665) (lf 1053967664244621398) (lf 141300197695665) (lf 141300197695665)) (node (lf 5906235424) (lf 891797393312530452) (lf 5906235424) (lf 5906235424)) (lf 3244337)))) (node (node (node (node (lf 286731) (lf 3162443) (lf 286731) (lf 286731)) (node (lf 8338730055520019054755) (lf 1053936877918928940) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15235342531) (lf 9150666050922397696102) (lf 15235342531) (lf 15235342531)) (node (lf 1876069) (lf 936845484885409812) (lf 1876069) (lf 1876069))) (node (node (lf 24740957921293) (lf 1116991671687872519) (lf 24740957921293) (lf 24740957921293)) (node (lf 58827831877675) (lf 9150639001836842729524) (lf 58827831877675) (lf 58827831877675)) (node (lf 50033081294923) (lf 134704671424600) (lf 50033081294923) (lf 50033081294923)) (node (lf 16175177901) (lf 7674638252865355120666) (lf 16175177901) (lf 16175177901))) (node (node (lf 11879587985) (lf 981901276328181844) (lf 11879587985) (lf 11879587985)) (node (lf 11216124826914795126800) (lf 9150639005135377612858) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 16040714439) (lf 7969741112153366380552) (lf 16040714439) (lf 16040714439)) (node (lf 1108019663920054450) (lf 7453250308979743342630) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 8043492070650799079562) (lf 981870486714122268) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 136901614297269) (lf 1053968763756265544) (lf 136901614297269) (lf 136901614297269)) (node (lf 5973401673) (lf 6125039685380314759180) (lf 5973401673) (lf 5973401673)) (node (lf 3326221) (lf 999907981276201030) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1597579) (lf 3260783) (lf 1597579) (lf 1597579)) (node (lf 15369347237) (lf 8633895980591412068404) (lf 15369347237) (lf 15369347237)) (node (lf 55531042086981) (lf 1103512759717183496) (lf 55531042086981) (lf 55531042086981)) (node (lf 16040911075) (lf 7305604289999667413014) (lf 16040911075) (lf 16040911075))) (node (node (lf 112711552835717) (lf 102263910105146) (lf 112711552835717) (lf 112711552835717)) (node (lf 8633859947400709554314) (lf 1053942375476953142) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 129207314800843) (lf 7969624018563054534664) (lf 129207314800843) (lf 129207314800843)) (node (lf 16175194347) (lf 738678303980027936) (lf 16175194347) (lf 16175194347))) (node (node (lf 945853788618670227) (lf 136348502523990) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 8855301943827497320592) (lf 8486457142587358347328) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 132505178595533) (lf 972878683709308936) (lf 132505178595533) (lf 132505178595533)) (node (lf 16577781943) (lf 7674728331454972461094) (lf 16577781943) (lf 16577781943))) (node (node (lf 10537353356) (lf 8855464061865049227292) (lf 10537353356) (lf 10537353356)) (node (lf 1531963) (lf 9150611993433217990732) (lf 1531963) (lf 1531963)) (node (lf 122610245066955) (lf 7453250294686092181516) (lf 122610245066955) (lf 122610245066955)) (node (lf 3277079) (lf 7969930296323065118788) (lf 3277079) (lf 3277079)))) (node (node (node (lf 13221568645) (lf 918820095219302428) (lf 13221568645) (lf 13221568645)) (node (lf 15503515811) (lf 1053941275965325364) (lf 15503515811) (lf 15503515811)) (node (lf 1026932878448541828) (lf 1103490770423824406) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1974503) (lf 7305703369191469744150) (lf 1974503) (lf 1974503))) (node (node (lf 1187975) (lf 116553870278663) (lf 1187975) (lf 1187975)) (node (lf 97318390243469) (lf 1053942375477067830) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912724082885) (lf 7231799291609604079624) (lf 114912724082885) (lf 114912724082885)) (node (lf 62129789599792) (lf 891800691847708704) (lf 62129789599792) (lf 62129789599792))) (node (node (lf 819742003734659206) (lf 1080990361923141643) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 6863008549520194945170) (lf 9150639008433912496192) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 14698586323) (lf 8781559980984648679432) (lf 14698586323) (lf 14698586323)) (node (lf 17249001695) (lf 972870983906476074) (lf 17249001695) (lf 17249001695))) (node (node (lf 10671579287) (lf 819749695953223724) (lf 10671579287) (lf 10671579287)) (node (lf 34638576148527) (lf 8855464092651374805076) (lf 34638576148527) (lf 34638576148527)) (node (lf 12913148743045081579550) (lf 936825693676224524) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3211559))) (node (node (node (lf 9740205138888510980100) (lf 918828891312324652) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 12416589989) (lf 981883680853770292) (lf 12416589989) (lf 12416589989)) (node (lf 113263053914246) (lf 134702523793446) (lf 113263053914246) (lf 113263053914246)) (node (lf 130307900137643) (lf 8191246163922941165590) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 2214731789) (lf 136348770959432) (lf 2214731789) (lf 2214731789)) (node (lf 7449468967) (lf 102260353335354) (lf 7449468967) (lf 7449468967)) (node (lf 6376005711) (lf 7305631303900850290696) (lf 6376005711) (lf 6376005711)) (node (lf 974931) (lf 7305703376888051138596) (lf 974931) (lf 974931))) (node (node (lf 50031738724379) (lf 810733699665920028) (lf 50031738724379) (lf 50031738724379)) (node (lf 65424633159703) (lf 1117009263874179144) (lf 65424633159703) (lf 65424633159703)) (node (lf 134154915848402) (lf 936825693675880460) (lf 134154915848402) (lf 134154915848402)) (node (lf 3195139) (lf 7674737344151785357360) (lf 3195139) (lf 3195139))) (node (node (lf 106113677893777) (lf 1026915279751938092) (lf 106113677893777) (lf 106113677893777)) (node (lf 140750441873584) (lf 1080990361923141718) (lf 140750441873584) (lf 140750441873584)) (node (lf 6778806339) (lf 891800691847462932) (lf 6778806339) (lf 6778806339)) (lf 3211583)))) (node (node (node (node (lf 548899) (lf 3293515) (lf 548899) (lf 548899)) (node (lf 29140078338053) (lf 8486529189186280128556) (lf 29140078338053) (lf 29140078338053)) (node (lf 1613893) (lf 1103469878763061256) (lf 1613893) (lf 1613893)) (node (lf 55531914428452) (lf 114361557975060) (lf 55531914428452) (lf 55531914428452))) (node (node (lf 42334217805837) (lf 837769595577647158) (lf 42334217805837) (lf 42334217805837)) (node (lf 90068884478223274941366282) (lf 864791188845625398) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 58829979639883) (lf 1103500669115629636) (lf 58829979639883) (lf 58829979639883)) (node (lf 8855504637150434525356) (lf 999900282681540634) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1204243) (lf 1053958870366240852) (lf 1204243) (lf 1204243)) (node (lf 132503030849709) (lf 105558888218688) (lf 132503030849709) (lf 132503030849709)) (node (lf 5436465229) (lf 7674611221371986198536) (lf 5436465229) (lf 5436465229)) (node (lf 2007221) (lf 7453277330577507614758) (lf 2007221) (lf 2007221))) (node (node (lf 18143888236565) (lf 1116978477548503068) (lf 18143888236565) (lf 18143888236565)) (node (lf 16711622839) (lf 1117021358502264904) (lf 16711622839) (lf 16711622839)) (node (lf 8120901717) (lf 7231844329804901122060) (lf 8120901717) (lf 8120901717)) (node (lf 3260687) (lf 972891881070067792) (lf 3260687) (lf 3260687)))) (node (node (node (lf 7158066364012550996100) (lf 3252619) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 125906229502117) (lf 864790089333997620) (lf 125906229502117) (lf 125906229502117)) (node (lf 97926681079912863791333380) (lf 134702523580428) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16577781959) (lf 7305649325995941199894) (lf 16577781959) (lf 16577781959))) (node (node (lf 7527046280383705464964) (lf 1116994971498381370) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1417261) (lf 8412634131997808754742) (lf 1417261) (lf 1417261)) (node (lf 8634058124478226456714) (lf 720650709317615624) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 16175194319) (lf 828753601639006240) (lf 16175194319) (lf 16175194319))) (node (node (lf 46732801187861) (lf 1080983766665396314) (lf 46732801187861) (lf 46732801187861)) (node (lf 3557187619) (lf 981890277923536960) (lf 3557187619) (lf 3557187619)) (node (lf 1080978823360118928) (lf 909801896486092808) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 8121139288) (lf 7969885243834116915238) (lf 8121139288) (lf 8121139288))) (node (node (lf 2214846487) (lf 9150638988642703196188) (lf 2214846487) (lf 2214846487)) (node (lf 34088820293658) (lf 981901273039814740) (lf 34088820293658) (lf 34088820293658)) (node (lf 122060489244874) (lf 7305703363693911605260) (lf 122060489244874) (lf 122060489244874)) (lf 3195163))) (node (node (node (lf 882795696314450053) (lf 1026906486007955484) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 127005875298467) (lf 8043699249423435006004) (lf 127005875298467) (lf 127005875298467)) (node (lf 1630279) (lf 1103492970118201376) (lf 1630279) (lf 1630279)) (node (lf 2040037) (lf 891813891356016662) (lf 2040037) (lf 2040037))) (node (node (lf 1302667) (lf 9060401224) (lf 1302667) (lf 1302667)) (node (lf 1062946280693907596) (lf 9150566945342316298294) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 114912724033677) (lf 7969669054559328321544) (lf 114912724033677) (lf 114912724033677)) (node (lf 16175194321) (lf 7453376406470775062560) (lf 16175194321) (lf 16175194321))) (node (node (lf 12416376969) (lf 1080992560946429963) (lf 12416376969) (lf 12416376969)) (node (lf 3557179412) (lf 981896874993221704) (lf 3557179412) (lf 3557179412)) (node (lf 14698569875) (lf 675616911396077580) (lf 14698569875) (lf 14698569875)) (node (lf 17181884654) (lf 7674737340853250474026) (lf 17181884654) (lf 17181884654))) (node (node (lf 35736342749213) (lf 837764093523214380) (lf 35736342749213) (lf 35736342749213)) (node (lf 11732412989545260630046) (lf 9150621005030519259220) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 6376071249) (lf 7674737324360576057356) (lf 6376071249) (lf 6376071249)) (lf 3326247))) (node (node (node (lf 1122437) (lf 1080958476085461003) (lf 1122437) (lf 1122437)) (node (lf 1515685) (lf 1116991671688151092) (lf 1515685) (lf 1515685)) (node (lf 1035941177349128326) (lf 1103500667102363686) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 129207851638955) (lf 828750302701420570) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 3288473609) (lf 112159514869836) (lf 3288473609) (lf 3288473609)) (node (lf 16040468655) (lf 1053944574500208698) (lf 16040468655) (lf 16040468655)) (node (lf 7449731147) (lf 8191075019440519381000) (lf 7449731147) (lf 7449731147)) (node (lf 679987) (lf 936849888569327652) (lf 679987) (lf 679987))) (node (node (lf 85232590831888008332066826) (lf 9150395794262824747036) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 101717107859607) (lf 128649974693960) (lf 101717107859607) (lf 101717107859607)) (node (lf 52232775721031) (lf 5682272791614206427148) (lf 52232775721031) (lf 52232775721031)) (node (lf 3318163) (lf 7969930285327948841008) (lf 3318163) (lf 3318163))) (node (node (lf 2617548835) (lf 1116987273641525292) (lf 2617548835) (lf 2617548835)) (node (lf 1597507) (lf 8855464095949909688410) (lf 1597507) (lf 1597507)) (node (lf 7181459523) (lf 936838887815544852) (lf 7181459523) (lf 7181459523)) (lf 3178821)))) (node (node (node (node (lf 1204357) (lf 3244369) (lf 1204357) (lf 1204357)) (node (lf 10773348923200854310916) (lf 8855491092258906521644) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 46734412128323) (lf 134702523547656) (lf 46734412128323) (lf 46734412128323)) (node (lf 15369543845) (lf 891820483057057812) (lf 15369543845) (lf 15369543845))) (node (node (lf 81000834017453136196747268) (lf 100064618528822) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 129204361732267) (lf 8412580088802280210486) (lf 129204361732267) (lf 129204361732267)) (node (lf 99740291233316286277107722) (lf 5903588682303826657288) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 62129856929839) (lf 7674728324857902694426) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 1812127763) (lf 1117009265149542484) (lf 1812127763) (lf 1812127763)) (node (lf 11879686289) (lf 1053947873035092032) (lf 11879686289) (lf 11879686289)) (node (lf 5436448841) (lf 7453277314084833198088) (lf 5436448841) (lf 5436448841)) (node (lf 8121147447) (lf 909828290939273254) (lf 8121147447) (lf 8121147447))) (node (node (lf 17594132414484) (lf 8412670146501176623132) (lf 17594132414484) (lf 17594132414484)) (node (lf 136902151184565) (lf 8634031101774372962380) (lf 136902151184565) (lf 136902151184565)) (node (lf 16644776148) (lf 828752500785184780) (lf 16644776148) (lf 16644776148)) (node (lf 3195157) (lf 909834881834975294) (lf 3195157) (lf 3195157)))) (node (node (node (lf 4630585349) (lf 9060286475) (lf 4630585349) (lf 4630585349)) (node (lf 1368103) (lf 8633941016587685855284) (lf 1368103) (lf 1368103)) (node (lf 125907840311491) (lf 134701985955860) (lf 125907840311491) (lf 125907840311491)) (node (lf 127008828350631) (lf 828753600967917590) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 253969) (lf 981890281211904064) (lf 253969) (lf 253969)) (node (lf 26941055082509) (lf 954863182332723254) (lf 26941055082509) (lf 26941055082509)) (node (lf 44535388921925) (lf 882780298318872584) (lf 44535388921925) (lf 44535388921925)) (node (lf 16040943791) (lf 7453250305681208459296) (lf 16040943791) (lf 16040943791))) (node (node (lf 10182981059645083369476) (lf 1035953265466703883) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 12550840499) (lf 8412697187890150195264) (lf 12550840499) (lf 12550840499)) (node (lf 1728595) (lf 7674728314962298044424) (lf 1728595) (lf 1728595)) (node (lf 17249018041) (lf 828759099868315690) (lf 17249018041) (lf 17249018041))) (node (node (lf 4228112411) (lf 8412526040109193527340) (lf 4228112411) (lf 4228112411)) (node (lf 12550815898) (lf 1080980466318360660) (lf 12550815898) (lf 12550815898)) (node (lf 999919527894007962) (lf 891813890684928012) (lf 999919527894007962) (lf 999919527894007962)) (lf 3178785))) (node (node (node (lf 319495) (lf 810742494416699403) (lf 319495) (lf 319495)) (node (lf 11208532105) (lf 8855355988668131672116) (lf 11208532105) (lf 11208532105)) (node (lf 47834058006599) (lf 134702523777060) (lf 47834058006599) (lf 47834058006599)) (node (lf 61030076801099) (lf 909809593067487254) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 1433735) (lf 125353386082376) (lf 1433735) (lf 1433735)) (node (lf 3288719403) (lf 9150620988537844842550) (lf 3288719403) (lf 3288719403)) (node (lf 936861435992506508) (lf 7674539163777948139528) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 16175177905) (lf 7674755349754201849888) (lf 16175177905) (lf 16175177905))) (node (node (lf 14564139169) (lf 1117024658043895920) (lf 14564139169) (lf 14564139169)) (node (lf 134152768102578) (lf 1080976068271767624) (lf 134152768102578) (lf 134152768102578)) (node (lf 46734814781461) (lf 747674506507747340) (lf 46734814781461) (lf 46734814781461)) (node (lf 2105593) (lf 936849889374634032) (lf 2105593) (lf 2105593))) (node (node (lf 4362346525) (lf 8043645201829859950636) (lf 4362346525) (lf 4362346525)) (node (lf 4362584096) (lf 1026940568519524438) (lf 4362584096) (lf 4362584096)) (node (lf 6308954192) (lf 909809593067159572) (lf 6308954192) (lf 6308954192)) (lf 3260715))) (node (node (node (lf 221195) (lf 1116987274916986924) (lf 221195) (lf 221195)) (node (lf 1450121) (lf 9150566944242804670516) (lf 1450121) (lf 1450121)) (node (lf 48933703852103) (lf 1103490772168654896) (lf 48933703852103) (lf 48933703852103)) (node (lf 1062978719843958954) (lf 7453223280784909303834) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 5436219409) (lf 1053954470104891403) (lf 5436219409) (lf 5436219409)) (node (lf 1071953480082866342) (lf 8412670162993851039802) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 14027448523) (lf 738665109840494600) (lf 14027448523) (lf 14027448523)) (node (lf 2007251) (lf 972867685371592740) (lf 2007251) (lf 2007251))) (node (node (lf 120407194837147) (lf 8855274910680699322396) (lf 120407194837147) (lf 120407194837147)) (node (lf 1107986675685277862) (lf 1035947767908483144) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 47834326425623) (lf 7969669056758351577100) (lf 47834326425623) (lf 47834326425623)) (node (lf 3260681) (lf 118759604551742) (lf 3260681) (lf 3260681))) (node (node (lf 11476967587) (lf 954857684774584364) (lf 11476967587) (lf 11476967587)) (node (lf 5570650179) (lf 9150666044325327929434) (lf 5570650179) (lf 5570650179)) (node (lf 15369789635) (lf 909818389160312852) (lf 15369789635) (lf 15369789635)) (lf 3293509))))))
set_option maxRecDepth 524288 in
private def p37721 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x455472645cd8b9a032a22ccf2b1ece3a647a68d371cbe373402f82e100fe07f407b81bd023e00e415d8297213a1f743ed87e10c4620dc41d882b0ee21df43c987e50f1a006403880cb061e027420c84590a363f967cf8fa11fca3e9a84dce851d1a362c744805f05da01f415d909aa2af435414d51559a2a03dc82f51538d120b5a8a8c6af229f1d843ad50d5a1aa1eea872c07f00be0bb41b58e5119a639346bd80f7076207f401c829b0fba20dc3be806c8fe720ac3f947d5a1ca1f528a6cf1f06d6396240cc7f51031452e41c87b4a29301f407882bf00860262864c01921921f528a3c1190285451604381d12265450e19a86f8a283072c07450b7a16e0a6a7ebc0891fad16962d286f8a27f1434323513d80be091a3cbc797019544ee02f836b20ed44e6089850101d144de2a48fd8a26b150437c5133822644c628180e8a25f425404e512d863203a218dc31b01d144ae09d87a390621e8a894c4810d9214b2893c3db03c5449604090a8a247200c3bc5121872a0dfa88fc5f10cc944061fe9100a23b001c0365077a0ee032a88dc2e720a1204641d8810a22f022417980e8896f022c25b507980b6032c3c888390ef201c40039052864f0c9c0744807819641e40a2479581961e443ca8839106e1de4403911708d112ee04584baa233019c17a80e8a22306fc03f9110a22f0024038511587b6260a889c36b20bd444608f836b2151443e14d801302e9443639286f8a21700e404e5109a15a1f72883c05b090211aa40dc81b0a591e6e3cd80caa20b032c3c888390ef201c2881c05b0289440633084a0a1ff0f140f150fd87661be287dc7910195414e8298246a19b43343ea50f380b643ca87cd0ad0fcd11be201846ea1ef03d487ac05b00e943ce01e806ca1e303d4170905ea1df016c83650ed87b60c4282fc05b210e20ac3ea82450026001c82f508780b61e043d89086a0ef41dc12447f190621fc2830c019019641843b750eb90561f82874c0e70a751fee41b87faa1cf07fc16b480d8fea2032872c82b0f79425684a80caa1c71e4c06550638762032c8318174a1c342bc0f150df80b603b404c806f21bb42b43c450db823e050a14ac3b1052943662a485c30b51435e0408294a1ab20c43ef50d390461fd43c750d18132433e3f090cd90561e32865c085020a0b3c84f50c990561dd23ccc7990195431e19a8356a01b1f64806830ca18b0cd41dc509b83fa426c82850c387220fba860c27307dd1e7e3cf883b0ef542fe19a83b6a17b141407450bb82021dda85cc33506a942de06590610fb542d641c87d8a16707f4313824aa16320dc3e850af8f8642b641b877ca157065c0f150a580be4292854c05d019641e40a350a784ee0b52852c03b00d91e1e41d8786a09b413418750a38f221f64065817105354286083909f80a202ca84ec08100be07f4845909b852e1f3c84cc83b0fb541de83b87d0a12f017c84550958f2220e43c2507381e20afc1874777810a012c059476d8f9a1f543b687770ef2202c83950938f2a032a839d07300e14246065846b0f2a423e41b8806a11b1f34845c1fd048d42261fe858108d9421e03680050285421604c830d21071e1c840c83b0fc941fe045907d89fe03a283ad075019541ee41b87aca0f31eb483bc8370f2941d63cb900102851fae3bb87eaa0e70024235507190721ea2837c05d007a03d4836c06d2097032c8258778a0d720c43dd505da0ba1f32834c1bd0285419e41c87cca0cb20ec3db48039072200a831c7b720c320ec3c94191810e06423d7c7af10621f4a82fc14300da1ea482ec8390ef1416e0f1813b0f82416641d879e9ff3022c7fc50578eee1f5282ac5ed0cc5414e3ea80cb0eee1e62828c1fd0489413e186904d81961f8c825c8390f21412628a84dc8327021c0c950478e361cd2822c7610d6a1d5a104c20704121c3a821c5290bbd41060f8832907e940fe05384e6a07b1c6c39950358e2e40d239bc5910e6d40ee08881f2a07315042b250378e42118c2c15035867a0d7a819c203006d40c6388833f074a0d7a817c1eb035540b62a485a8a057077c1ef502987421c5419f835ea04f1d9c38883a90e8540963938756a0470efc1e0834b055d4086369874aa03f00c4019860ca03b083417d82aea0370be415750198d22110c26e453d8d0e12ac26e45338a66035429e50178b1640562a08562a027007c019844c9fcf102c7f350118116141c20584baa01f1c5c1cd835ca01b20e43f1500b81a2402606a85d48fdb20e43f650078ec61d2a802c06908dd00060048005000213b423f857d08d20514801c809200320c43d74fff8c6218dc3874ffd867e0d72101c20104061c3a7fdc0690a0e11ba7fcc50909753fde2818ff5839a17527f9c0cf01ba07ca7f8c7110e4e1d0a7f7c5030a753fb607181f29fd7043c1974fe98e4e1cac32d4fe78116141c2594fdf811610147ef4fe58a023f8e034840308e13f86280853a9fbf133c27f84b29fbb14042374fdb8dfe1d2a7ecc4950b4d3f5e17d82b09fab08141564fd3892a199a7e8c6950e953f3e24a85ac9f9b04b40c74bbf8b22165c5df4fcb8e3e1cda7e4c5510aa600da7e3c7370de20d527e2c3090da13f0e19d83c507693f0610282f904b13efe2e18fbd8a92169a7ddc5910b362c5a7dcc5910b362a9a7dbcb3d0b1e2c8a7dac3090581) (ReplayFast.packedGroup 6 0x1dba3e3c83b0ff11dd641d87c680331dd400c47738ee600623b8c77100311dbe3b780188ed71dac00c406d81ea016c03647e1876206fc17483d28fb7017c88d47d9823e01748344777836a1dda3e8c08920391f36044901a8f6b01a47ee47ad821a3f823c9c1111fdd12ce04584b28177021405d40b7810a02da1b0c71706c112d604584b48973022c25c425980ce096215ac08905690ab604482ac855f022415742b181120ac23bec0891fa90ace04482b28adf1c542b7414f80ca053a05ac085016902ce04280b28173021405c46218e2618822b9c7150ae515b638a856c8ae31c542b8435f8e2e0d7a1b1c71706c50d7638b835c8e871c443a145cd810e3f320c7c087031d0636043818c88e701a4239447580d211d2238c7171ff90a662058ffa80eb019c7e0407180ea01c47958f6708e23b4474c8f4d0b9a34dc70e80fb036a07f403f82e100be046c0cb803b214a1de441c876b0f6a1f3400c82990eed17360ab8f7a88e3054c7bd429982ee422c82885f30a9a0ecc123c7230df1032e348874a80e301d42e680cb0f260b8c14c80711d0a362c7448e7d00fa0aec0fe87e480e306fc123805f00e234546d78ebf01ee00e41ed819900db4384036424780fe0b8c7878d0b1d7636a41d880f7033200e415d8246853311c41718081053237a47428cdd1b1607f415d82970fba20dc3be878c8533020417181bf07620a640fe829b0fba20dc0a987ac8f6f330c0cd8caa853302046d48dff0576046c0cd829921aa05d2065c07501961e4e7468f171e8201fc0df83b105da07f414d87e110561ef47ae81531d8a38343bbc07f0236065c0ba40cb8b9a01d40658e891e1e34540df84711d7e0f6c3bb8e048f23182401b477781ee065c87090a488e3054c7a240cb8b9a01d43bb847100e2337473e80cb1bd101c60fe808105c601941d8807105361f6c41d87ef076206fc1718e5088e30b8c6858e851d7603dc0df83b107b61edc6ff40cb87b606e407b81fd00be02041718085214a1de43be8839106e1e443ec87c30fce032c14b81e321da0adc15c851d032a39fc8508ea680e30b8c04081fd07620a6c3ed883b0f261f7441b87d10efa1dc40df805f02361eec0cb8cf101ee00ec065908b003201c4274862307ee11742388ed69ca3426c6f847b7832e1edc0f1477781020b8c2e680750eee07f40a987ad106e1f7414d83b11d251eb63be8d2b1c2a1e3607b90a48eef01d40a98f1e8b9b17341408f5c8b9b01d43d685cd05c602040fe81510eee1e346c58e7d05761f9614b87db10761f946dc478d83fa0b8c0ab8dc11d9603c415d81990f19377e6ef8199032e35b26efcd9b033637c23c6c08107620a6c3f0882b0f1a1eec00280989b730b8c6dc47778eee0a04749477783fa020417183b105361ddc3dd811b050238523bbc101032a1ddc15b82811bbd391676581971c29377e3ed883b0fca0b8c7658db981f60f6c18647bb810206fc1d8915702e91eb67878e8502a23aec1ed80fb07620b8c3d68f1e8f6f02043e287c1106220ec3ef87b7221d1eb604082751dce07e415c900d053511be84087da848f434414c407580ea091c23747a99dfa09d47bd446f85023dea123c2471d1a3c5c7a08e5100fe06fc1d882ed03fa0dac7b6829a848f091c23785cd85023d1223bc69509b911be171846f1c620dac0fe808100be41443e888370fba0a5c15c8e7f04ea3a4a237c1fd01020b8c1d8829b0fba20dc3e8805f05c64144140914c88b306fc02f836b21b5091e1408f1e80eb11642e68f2b1ece3a647a68d371cbe01d470e811f01ee07f403f82e100be00ec852877910721dac3e690a30032091c27483f708ce3e84034846e80eb03dc0fe82e10f523b4403a81971c3911be02f846f08ee1de43118839211911be036803f08de3e7a03ac11f037a01fc02f81770f721edc41b883b0efa1eb43e8879300da01d48818247019600fc22f86230a323f923d4c11f037a03dc0fe807f05c21ea414b87dd106e1df48528e1c8f53040c07b807f010a0adc15c8efd1c3a014485280b30ef2065441c87b502ed173622c8db91e2e3c3c6858e851c8a0b8c04083b1037e047c3d4914d0f7605ec0ba85cd1d760f6c6ef87db10761fbc1ea4ddf81020b8c14d81f904ee3b9a2e6c19500b6020417181031bbe1f7441b87ad0b9a3ef40a245cd81ee016c17185cc9bbf0204042829b053207e415b909f1dcd17363ee87db106e20ec3d687930b9a05123ddc0f700b60ec404082e30f721eec41b88310efa1f7c6ef4e4d80b601b23d4c1bf01ee016c1d882e321b61ea441c877900b60204843882b0fc2377e88e829a9b730bb46dc836b1c6239446698e4d00fe0ec40fe829b0fba20dc3be8ddea1370f6c1ea4ddf81ee42946ef4db985da36e466e8e8d1c6203dc0e1905e9b730bb402f807f22b206fc176909d1e81116622c8db921363c5c7878d0b1d0a36a41718081076203dc01c82bb05321f84415878d0132066c6ff509b86d643947184db988b2426c22c807f037e36e478b8f0f1b520b8c1d882bb05323db63ed883b0fde0f5a6dcc1bf00fe017c17691551a3e3d047288db9076207f408f80ed00720a6c3ee87db106e20ec3b887d10f26006412580cb07ee119c31184e91eda456e0348476a2ab0bb402f807f22aa45661d881fd05361f7441b87d120a1455617681bf213b)) (q (ReplayFast.packedGroup 6 0x44f2060c123017e442c13880f5018239f46f48e9904f638c40a98e9284f70dac08c87db0f5e050a060c12304e203e407a910b03fa02f4060805f04f63b446f88edf0762046c01d829b0fba42b4858877107ee01cc84b845d0c46116476b427b824609c407c80bd0182442c038827b04fa385408d803b0f523dea1f5c3eb0e951ea60fe805f07620a6c3ee90ad21621dc4039909707ee11743118f8908b314048ad427b83fa3e9c1d8829b0fba41ec22c8e7102a63e4a138c07104f609c21f3c3e70e9509ee8858071024603043d4915d221607f4038812301821ea413d91608f531eec72287bb1a5606543db815103fa1ea46e090bb056e0a5c3ee8f7b22ae39623ddc7bb04f645523ddc15304f61ea669b8cd306d63f522e2c6b70ea9119e2a185a68247048c8838f4488cb07dc879905d0489100619e835c8247048c038827d1d250ece01c8487098a01bc1c2d0dd0135048e091910b00e20e140a08401037e0b9c0fe8e1d00760ecc7264401a216048c17381fd0102017c232846705360ec46e680391c9a1de43bd906710521e1c82c90971c3a452c200446785ce020402f87dd213242b485890e31c9a43d484b84e9007e00e423086231ba23f8c6ea446580e2442c091838508ca3dec232814108ce17122a6c6870cfd119e17381fd21e60ece3bc9067216a1f6c84b829b0e460ecc1b9446585ce07f4040805f076244a414d81950fba426486590ad2162438c8798e4d21ea425c274803f08c2188c7808fe31e05100608d819b0ed605dc04d813d0be6119c2a6841f08010e1617381fd08ca397c1d89129053606543ee90ad21e6393471c803907091196173914720be0dac7bd811f08ca17161378efc88cb0b9c82f836b03fa020402f803d21e61de4838906710521dac0a2909709d20fdc232862322b63e821c2d0cb1af50c5634186af0cf9048e88582e703fa020402f80710246042c082810f0226337469b8cf1195645646a683b10332403414d911d000a42643c290e30a2e026a091c071024609c666e827b1d25048e88582e703fa020402f8071062a0e148ac87a904e234dc1d887bb0536048c3ef909920d6438c2e2817884e30b9c7b6827104f63bd23d4c08d1bbd0e160fe87b70f5234dc1c28cc28f530b9c7b6914d0f511ede04687b72282453617381fd07620a6c3ee90b102a209ec8a687da862b0c5488581fd22be458669b87bb0236330a8afc315221601c413d915d9ef607f43dd811b1c290c56038831504fe45528a0c27b1ef50c5618a819522160b9c0fe808100be457469b8cab076206fc042829b0fba426483d90e308b213a466980652281457688582e703fa01c48ae8dcd07620a6c3ee907b08b205446bd515d85ce07f485d82b7052e1f7483d815104f63dec22c8e58a28f06fc0de8e5e862b0654038831522aa377c0ca9146a2b306fc0da8ed0a2af41ec22c515599e2065c661431580e20c547f65147862642ea18ac31507ca370485d8d2a8dd312f404d46e18dd21b843a5509d81da427289cc2eb212544be346874aa25344743bc8e4d000a001c3dd511d87620ba48a590b5221e004c14d511b8d1a44463b0874aa21f0ec40df8174a2173c7c883c27d00e1440e1a283c2a2031a3c16c4f0f83f20a5c787821ea1f70fe423446b18d6203a2878cf6708a143b6286915aa1cb143423a50e18bfa19fa86fc0990276436e3d08788a1a31a0c33f50b3880642962869004a147452c0bb4f6d857a3db2837d06f027542862809084a13f131404d509d8072393284dc44d08a21a44271508d828a40043b950898dc64222845c5010a694226081853a8dc71b8c36e874aa10f0cd41da508588064012840c035089d0ede19d83b6a0ef0514837d0710f3941a62c08146903720a440d50538ac204f2828c7ef0d4d40763d18772a0370adc05b500d82ea435414d4ffd875e05d27fdd0ad00dd3d7607b848b1eb93f961fc846a9fc31a2416a4fdd8d0e1d2a7eac7db0f5e1f627e6c0991f833cac3c44fbba15a43d27dbc10709ae02da7cfc40308a117162e285a69edb010c0fc8099219e0a5a7b3c409080e1c3a7aec6c909e214b27a6c75f1fe13d0619983549e5742b47264f17843a3c3e3e487dc870b066c1c24ebb81e2010c15f8eba9dcf044429a4ecb8a42131a762c5431d7f10942b1438582361eea1bec37d0e0e0e1275dc07d21093a9e03e912e9d1b017c8294e8980be41da742c0ff22511db6030876c9cff06dc83747bb85d21eea14ac0810529394617190ec9c1b020c8804e0589fa173a6ffc2ed222136a603090b29b1713d48444d1580fa437a41dcfbb1f6d20e60db9146906f01a489c4835836e440a419c1b721e120c62769106905b01f4885407380b601ca037c05b00dd05d603f8174848b017c122409d80fa027204fc07d013d0a5e040829682ef01fc0bb417b80fe05ea235c06108d5026603e8098893b020c24e446980c211a2236c06108d905e603f81788497017c125424980be09220a3c05d028d051602e8144828701740a1449b8106126a24fc083093d026e03e809a9057148c263429b81020a6a250c08309411dc641b87708f9320dc3e447a1906e1e82414c83921f51dae41c876a904720e4416480f9072203a3fac7f5106920063fa88228ff31fd440047ef905620ca3e5c82b0f951f9641888288f8b20c43e2476f9076) (q (ReplayFast.packedGroup 6 0x22429a844d0512214447988d5012e147c6d88dd3051e109c48942899092024606d80cd01160214017801d0122114426f809589ca1b7429d409181b6033404580850d22194c902407b80f61964482407b81b60334042807b005e00740448087200a14d422680910cb2239a048c4250a3e3a7c7328f531f52374c0de811f00ba0a24145845b08be02540489060909b196443c48498a8216248ce856306be212409b884f084a2132424c887084a220a39bc3a70116021c39b88a32432227445088490b8216ea424c085010e16242a085e103aa15940d48849032e482a39bc085010e1cdc49a52038a6a113428f84251f09479621786129e8b193c12c4d778d161d2a047c085010e21840478d771f96166c4264917892a3efa489c9170f52244a725c085010e21826bbc085010e24d6424886183da06b242cc1d50359023e90f808f113a4864451873782de4364450408fa43e023c7e583d18b222432047d2190e3e023c0b783d0811f486438f808f07a31cdc491408fa43247f41d38861243e023c06d80d901ae022c0428089005a021c86c85d50ec61d64381872b0cfe09643438d77012e23da047c08f06761c7c0ca83d12432392c49a885921b224a2725c33b01b6035c14785ed23e20ee4332816f0d32480c492c5d50eb50f460458087122e0a3c2f683b90df205bc29f85bd121d023e38f808b010a01ec04480870e66164404789290f522492047c33b051e47c47438e4b1b5a3d141e883cf011e06648f284eb09ea178a90fc5971f96165c399871d1141378e6f58de303323592430c8610e3e1ccc2c88870a43b1c543a587690a75225e44b8ded8e3e1cd26c3c33306ad36060428087035d124e10c90b8891f123c24990609aef35dc6c0836b1b0d21666f68858a263165c898521b892a198a90cc08b010e484290bc13706ad48562f6828f092a19a2909c211217148462a785bca41f15247e7520d8ec61d628fac5c10b5118be317870e9cf30a3c1dc4ded82de24d26f2c5ed0c2936566f291f51bda066c6ca4de59bca39e2905c085010e39dc6c2819d1bc5482638b874aa40f07f43b552058a76138a901c3c50ec622fa900c03900de437441651ff878a0f7a8fec02b01ae053a8fdc5971f9547e62a18564a3ef1abc3754de59bca06746c351f5832e06646b351f380a602da8f8c28f076947be105820d0e1d47b63a2834b0e1e08341e151eb822614e28f4c05f03ee1daa8f3c4f707fa189c23651e5823e201a8f1c08309ea20a28f0c0f101f6327a8efc105059602da8eec65d055d476e08791d9839a03a28ebc50f08e9475617982c923a707fc15651d1885618628e7c5430b5147362f68616a397015487848f9a396232c21588f8a39710bc21288dea3930c241ee4ddf9bbe11a28e3c07d100d471608881031add380e17082e51c05470e01c90d78982026a867c2bb0132433c86b51c1a0d61e2c04d51bf837a047c0ba503b8a863f62374c0ed007240ec29a81950dd1414e0249052a37b1a1c33d51bb81ee39328dbc4890ac246dc03751b98232047c6ac51b78f3e04f28dac4d9016e1a3c29c51b38256064a8d8c76f0ef5201e02e8806a213442486b51af80aa00da8d6c1f9057a435a8d5c72f0e1d11be16f830d08de435a8d4c2df03f20ae414b51a7839e04940a7518b8a0e462a8d2c0970999468e1688105016d46861a283bca33f02c40d8519d8a8216242b2519b8bd61be28ccc5eb0c29465e18e83f4a32b0e741af51938ece1d2a8c8c3a506bd463e2a7856ca31b1a0c3a5518b8816456a8c4c7650e95461e03e808108ab0864162444b8896008c22a51858612460e29486d0a3030e8c1b1517f80a6134c202844ca2fb1c2c310517b875a1d0a8bcc54f0add45de19f83c2a2eb153c2b85173867e0d828b8c39d06c545be058916d830a06ba8b5c4430ae145a62cb8732a2cf08cc1b15165844a00da8b1c4430c41458615283c2a2bf17042dc515d8bfa19e28acc4ab0b6d455e20b856ca2ab06142dc514d80fe020c76851478ed20cac1fa51418ed21d2a898c56512a71bbc39949278c0217fc01b48fd91fa1d7c4a9892722531c7439b510b83aa441e28a85e6864f153c2db4317862e0c9a870c755216f1bec3a550638d7203a282fc66b0ea9403618482c2834704dc0d14915854a19ea47ec8fd0e961c54388891512a6249c7eac5971deb1c74399494f8e2a1d2a4a6c2a5077923f647e8ef5129d24fe0ff82ae91fb3e9c47e86870d2225347bd893e9f4f020c03e8f009ef7020c0408ed69edb1c643994f03863a0fba780c52309913bf603f807d0343077c0d04ef5810602043458683127e253476bc5ed0cd13b462a185ac9017017c405908f20ae3a66849800f22793a4e04184f7105139f6042810301d1397e02980b487af0ec41eb4e598f0e2012722c1cd022244c26c5c05d0b02362c80181469c73067404c43d385c60f6c1e94e318c0619e270ec2e307b61e643f983d29be300fc23e8de988d6377e891806e9ba3012c05a4dcd839e04940c64d7b8d2a1392695c5b10b993376095833f031901b61ed81b900d9334e1ca814e8fbf070c1b581428f77187c22747b781e60114262809c8f531a1487047918c161e42320c5a10ba918ee31d86410e1d103e207840d0e1d09c604082e920c5030604082e9076242da038c071018209f47a24123a0ba) (ReplayFast.packedGroup 6 0x21066a1806900ca21044808e6e908314ac28f8d431082146407080dd00d2355471385d50b4237d400a8005023e379c2d98e2109363cac4094df580d2386c87982771be9386e03380691bfa1de483887df1c3539ee7e0809a9aab48d4295851f1a8621046aa859f0ab6057c24380dd019e01a4012801b007604644808edd1f5a15ac6cc8ddb1cf606540cb80b51d4a134c2db818e9cf7019c0348f39007604f43d1877f21e61e34784826f1ee536660ce90da9203210491a85290a56147c6a18d550b3e1c5424580e101ba17542a78571120249443a58761249536266c48e7b033636626c4c19d032e36226aac4870916038406e806900ce0194014801b1aaa3eac7368f371c4a175408c917908a2187c78390f30ef241c43ef8fa4920300a400d890124a71954227461d8c3a1d2a928c68d2495493e2558678908348d442088458b36163c49748418a52147c6a1806300d221040338d0900ca334428c852b00b235240af8cc119de04640db884520ea0dac69a484580ce01a40318d0905da34d2420c06300d23094420911b1089493634a80b109cd350e294923508fe350c925c73912bd491e0fb90cea47b48d42cf4d438ec211e4240923501c20374031923d1a86491c924d1750ba948ee07080292475491e0318479090211fc2cf8d40a48b0ff424d52438a86158a91ec029003648f432a8450a47b48f44a7524186d641d291fc2190c3148f6014801b0d1a187422750db8136436c09e523b8d1a1a0c25a52399086201a91bd2311a5148d691587410b0e48d26f4c017000e37a291ac06500c617840ea8162a46700fc03784370f8e1dea65fc069197e12042438e1e997f01a40318cc108f232fa495c659125548c624084871f01396672c809aa45f1a4c803522d8d261d2a6aac06900c635542408fb2a4570eb47a64df187f237c2914c06900ce018c23f848b1a11489e2c4859511ad43e687c830ea44b092c3d78146a447033c07092218dc614ea90fc18503551e7e3cf8e4ca43b1c848cd520b8a8240da427c0e1019e213a901c77f10121204234800900dd0f4e0dc83d2a1d70b8440550cf85c23a323b6c76d22794116384870d041d3fee1a283be9fe30fe423d84689f0f07dc7b1c2ef2279207e7fd881e9eab008c014802f006a3f242b64f518ff6204a7a5c50f22b53d1630186808b8b1d842e24f0d89a63be620284b29d3f046c0cd81769d2f1cb43ab4e4b85ca03c484947bd8b62064a14ac3b105760a540ba80050026392a14ac7bd20d643ac3c58295000e0262743c5a302f5392e16f90ce9ba706f408f81469b8f040c0d380b29b63104c3874dad8b663f9a49bc2e7049524d6094814e9253142c33884130969248e0b785a88d6b1ad4489c72b0ea90e5e39483970e85243e215890d8bda184a1c6c38d20692416396920c91ef109c30948f38c2a2376376873491b31bcc2af8616916712ac27248af8bd6184a451c5fd053e19ea450c34306c1227634d88978be2198a443c69501620b5a441c053017521e618086cc90e73e1c698847d1f2121be6818f1b08fa3c72431cf0b1e3e19847934849909201c2428c08501121a4c11b82d890930214044831d04560b4a39bc22b06c5023e3b3859d0e8501c6038808f112e22da091c12300dd0ee62e085e2811f01c41d3865910c622cc06d80cd115e14ec29480850112370c7a382bb057a3d7c1398ef680f70e9c3b38ff080e3023c03883a70e6e0cec03d83b9243224f443f8085010e21244848085010e025c0b78d848773036c066808b010a0ee44ae8687243a138a1dcc87f051e486449e8085010e0ee40b78849835e2172270c219058101ee047807110fe1cdc19d83a7123e01ec428884910de25744b180db019a14ec04484e10a5223ba438c7230be21be2437c08b01121a1c33f85e90c061be439189549093023c038807b0116021434684e30d1a212242cc72b2089215638c875690a3022c043853f0a8616f449e484990fe03640458089005a1b5c33e895d051e3d14477891f01b600bc00e80890c9e19544aa915b129611442158f551ea2189c786407b811e01c41d3807a908f0afc6d644e1851e3d1a03dc909123e036c066802f003a480c477407180e201ec2708085010e21642f044e18ece0e9c2c38ff080f701c403d83a709c24864423885489c301ec42a807b09c1211e06d80d7010e248c2ea884689c30e9c042802f003a21c448688d9012223dc04b8425089a36f2038c08b010e17042dd807b074e1c9c6c0885112461d9c42487430116021c04480710b4616740428d850b8200bc00e887110aa24a404b87a911ee1144343875510de1382428c92310e20224043828f10aa05bc743484d8a421b2a36ec08b010e16ea03dce4b0e4e1d9c1d387430b3a01ea144c3fd20c101ee1d380db01ae0a242ea808700f6214436e890e908f05bc74b407ba3fa0e9c14488470ece036c06b85d5109a036c06b85d50b8623743aa869900f624dc369c5290d9501ee437808b010a00bc00e86c70ca61b4c22884e100f521be06d80cd109f1b5c29d484d810a371c0448f4b05760af47b182731df1212606c802d0ca20962423c0db01ae1754043884710e61b760b785c31d2d0a263b383a70116021c90c87270e86161c2dd85bd0b821c34048828910de2134145c5230bbd0a2604880db019a022c042802f003a)))) (q (q (ReplayFast.packedGroup 6 0xebc18690cb05963c147ab90f303ee0b9c884430d80ca01a473580671e6a34248898fa283af11840ce8195108a03d403480cf00ce019402c801b090e215c72b8e431af2398c05a80b309a60adc13e8e691c9e342404184eb0f1a1de43c088290fd6075c1864857832a11844228487033a01a406780670036215c78e8da71e5a02d4059827d09a6136c78a8f33010613ac65a8cd11dca3ca41718e7e996b09f48534857836e11840ca8845090e215c0ce80f500d232d46df827d1a12444c6e54cb5908a018c2308065196a09f40b14cb5996a033c00d80b501ba00940c7848700d2134c2d985db1f5932d668481b701ea01a469a8519196934d604191131f41342603482e105da3d9265ac1b701ea00ec02c906c90af065c0ca80f500d2033c033806500b2006c6c48e831d2238bc74e80b5036e134c750827d010613ac745878d05c2412a429c84508c203d401d80e1019e14d429d84bd10a6215c3714c4fa1ba1e3242bc06900ca1c4c8758c4f192a30e40d88119033a3664215885690a70384067853b0a6a01a426b86e30e2a1c4464a84890b3e3262422c06300d21184694884510a633bc65a88431a8d32d607080cf196a14ea485c19d12153346067801b059a02ca490c041121703bc04d485380d2018c429815f1a91214e913806300d201942c380dd004a37bc6848ca910a6336c0c781a702c9214e031806900ca33446f78d091952161c08c80e1037a05143d590651a6a37dc429890b124215cc0b78f0d1a8a3a1c7fa8d4a9bef018c032858702c934d6031806900ca334408c81bd028a1eac82c90651a1232a40708195027a05dc0248d3d1e1a35142d18d4b01c203742ea4d0980c601a40328cd10232342466d81bd20ee3782684c04100c601a40328cd10232019c68480dd004a063c0ca813d0f3a41c43ef8d349bdf161c8bc890a9bc301040cd813c9bbb1e843dc4cb9808232de0778d98996b018c0348c250dc521160318069184a038406792211089257e3848570908b018c0348d471a52163c6a4815f19de210e2ed884088c301a4031884512be210c2308cb919820194031815f196a32dc2c08e029973038406784610a76210c0318c1f0dc51186230884319713556034806319da33cc23c8cee999f11e46864cc99a3a11e46904cc584fa339a65fc06500c6333c23c8cd49973018c65f8cc490873324421895f197235540348dee9aab210c0348c8b244532e60708cc9019e14ec3638535197200fc421884500d207546aa884f0dce389c7c84d55837603d407080cf0a6a01a402c8dfd109e38a427e8e4d0ef2478c4148e2100fa3c22664ccb9090e210c0348e2290670dac4194cc38ef2393265ec2bf013932e6421846100d2387a421c48108fa211427c846101c2033c034806700c6016465c81c50b02210c70d8f1b0a76213c37388731eb2189c07b8d5524b5210e422846108fa32e40338dfb04fa210c7044cbb84fa3daa65cc0651bb911864af84611c1632f442280e1019e018c0af8535197232dc2ed8cc49973019c03284811bc238044218edc88c3498470590eb108a0194230858124463782230d261108a382c27c8cbd21d6019c0328cb92446378470081c508c235bc2698e2b04fa383c041805924b511868759223097a3b74076803900ce380402c84611bed32e603184f900ca331465a9263099e135c0e28cc3193a0384067853b00c6019c65c8059109e1b9c6648cbb23ce423c7255261908a382c65e895f00c61204930526380fa020c64e84d3198549862ed815f196d382e65e895f108a01a46638e230bb637be0af8dee9bfb019c0348dfd05c209f4705525f851e3f0a92ed1110a7538b61d6859e997b32f4663d0eb244532f670b8cc700c6120465e4cc780d2384a4afce2d198e038406780690a7624ac4af8c990dc5257e49580e1019e14ec23e895f0dc5210e27c8059038a1604421925b81ee0b8441488070ef20014726492b8b1e24aa7d2c0631856488a663c84500d201940318cc1196a331c2c0892b81c2033c29d86c70b3624ac4974e2d80d23e947168e250916388a716c483090238b27d2c06900c63e9466052598dce14ea92bcc990912325292ac1fd1d19494e10c835a92bf43ac64b491985ce425a45ed2530a6d166645e85990cae231245ec8bd06122462462c95f06122312928c0f700d2019c7728da7007a492e15f8fc1105948a6347874a88c30b840fb82bf1d4e02742308789216244f2875c02900361c543898450922306147fd48f191f223c421389109dab3b342408ec89da73b4c2408ed4a1b71c4c06546f18de20d5a79bc06900ce3cdc9148f349e0f3c1c2458f049f4b331c23f8cc49c0701940318cb5036e0384067853b00ce32e40348cc100b21b9c4278cbb1992380c07d84fb0c4e3e942368011002a201a7d2c809211e4004849800d02893dce13e8d209e7320443e74f2b85da444a422c841246a21142ef4f0989a235aa6fbc2771bed3b7613e8e0e9d4b00e48364e6f8b361ce2713c4bd00d2019c032805908fa00fc78e8e571d923d6c17780f5036e39343bc877b0f023a4c3c387eb1f120c4426881df013636fa70dcf8b1beb11f47c24d55a1d60044236484180d2350c4208e13108201a46a180651cae019c78e852b023235543bc90710fbe3de26f3c13d0ab6167a6aac06300d234a4480c03b1c99) (ReplayFast.packedGroup 6 0xf941b7815f03ae11f41868369018a1f2c6299222818b0da4186846100760f941b7815f00ce03146c782770e7e03b475484bd04fa492c75a40c586de09f41b4830d07ca0dbc0af81d708c2117406280ed01ee3642062c73f099e057c2f280c48e7f03840678534818b00ec08c80591b22031413b8eaa8bcb00ec08c878d0ef217946cd827701060ff48f48d8c8bcb04643c6877920e21f7c01d8059018a09dc757445d86d2075c23e846100760f941b7815f023201646cb80ed018a09dc7584369861a075c23e846101c2033c02c845d0e7e14ec1b486e701c2033c3e5853b18fa1b8a1b4c0e1019e14ec02c873f01ea11f401d8119198e1b9c6da8369018a3bb222ec30d03ae11f423081b701ea00ec22e8cc701c2033c29a84bd0a76019c02c8da5109e1b9c03e890b1e623c4c3c284fb05ca20a222ec0e1019e14ec29a806709ae31c4371430d83ae118401d83e506de057c22e80f50bca214c726848108fa019c797803b0232038406e87790ef641c4407905907d220d41868f3d08b6117c25e84d30baa3cec2d0849a90a703d423e84810076016439f82771c9a32ec02c873f090200ec08c87790ef641c482c8835061a116c269827d1eea3bc404191e88e7f06dc07a81190f1a0b843bc90ad20e2419c41a846308be3a622f2c2770bc90da610880f500760da22f2c1190bca03d424080671b563684879877920e21f7c6e745e58e8203d401d8119033a39343bd90591bcd0da6726819d0076046402c87790ef641c482c883902760da41aa40c580fa031222ec47d090200ec08c806900ce01647698ebd08ba367403e80ed04ee3acc062c1f7018a43cc22d91b088bb117413b8eb288bb019c75e803b00b207dc39f84d304fa3b7c763808307fa46c43c640c583ee01f407690f30ef241c483391e9028a1174062913c87cb075c1b7887307ca160442943e583ae0f94241848100ca018c0b281d50bc921ce1f281d709061ce21f2c1d707ca15f42cd836f10a70eb449743e580ca018c1f28164907b09f41b743e586de075c7d284610232018c6a884ed1a76018c06e80cf07ca07cc41e80671a1e0164176836b038641d407f827d1a4520f603e807f195e069c67043e580ce018c687805907ca348c69d82e101fe0dac0e19075072620f21b7c06306de019466681d710a616040318065199a019c681837d1a4a0dac44f485386de018c0eb88531a8634b2429c06306de307c9114845808201f408c81b7121603bc3c4878520f61dc4414824102851f2e07080cf0dcb135c29a436f86de03d407b80ed03ae120423e86e51ebe3d646d98d891d811b9607080cf24b2075c2408c8d0f961b7c372874a8f9701a40eb84811c360dbc0768dc308c2019472d811901ea3b540338f21191a00ec06f80cf04e63bdc0fb873f09b60fac19780b11fe51cfe06780290036113c05b830d0c1e0adc3d286e98f96087a1b7c461007639343bc907103ae1204230806700ca0dbc72d8f2102321a963ef8f7c86df331c1b7459980ca05a21f4c1c50b0205121b7c1d708fa019c78d84811f0a1e043f587791046419c07080df019e01a403180270a76213c36386e710e63d6427d862705ca0c3c84b86a5056e47747a141d781c2033c034884506de322c0eb923124423e2a0ebc84506de01a4230803b03ae019472b83e91f1603e408c85991f1e0714277806500d2395c0338f1d00b20df47bc82ed06d620f483a459986de01a442284610076075c1f48f8b0b8221021f4c06901c203740678d890a76213c6df86c70dce3e440768e4d1eb60b943bd87810f0e1fac18883d90dd10dbe0eb884500d209f44298d4b06de3dc42458f6f00d236246db80ed00d2019472780671e2a09dc7778d0908ca0dac7b2436f9a96214c87581d708c2211401d80690052006c07b8d79023222f46c48f3705c21e343bc877b0f02419c82c87750fd609dc78381f708ca44f41b78623061a136c6e584510c1e087c3a583e90e7e19542cc87331189372e18680cf0036156c221813d032a02cc15b830f0d8e0eb432d430d819e00a400d80b5089a06541864da7899e3f7c69ad179089922f66bc80f7007601a445e8f370f1a1de43bd90710f0e1dd413b8f071a6a375c2458dd89a6b07dc014801b1a6a0afc25e821f0c1e113a45ec0e1019e00a400d88bd099e12f407b90eb007639343bc877b20e21e1c13b925105c234d46d386e30f2534d665e8d349b4f01a402c8ddb1baa07148f14d7981ee00ec03480651cda122c7358e4d0ef61e043c387eb1b1235e46d384bd013a0afc13b8e369b4f019403480671c860b8407080cf0052006c29b844f0d8e187c18782bf1c6d362687580e12111352e0af81d69a8b0afc04c4d3580d2019471b8efb02321f7a65ac5870e71214e422806903ae32d40af885299a30c241f14cb580d2488c0af925690a7214c24584891f51214e7d584871f61075e03481d71d92214c13e8ec290af070c795485388c201a403281d71c6604640338eb9108a1e343bc90710fbe3b3a173c75f0e95075e42981d705ce2114230803b00d2019c03288431f163cd47358f6f02321e343bc877b20e2416441a813d0b1e156c7168fb0861b156c09e42e79086214c034827d1f15075e429884508c203d406e80cf00d2019c0328025003606540ce819703ae3cd47358dd71d4606dc059818d056e)) (q (ReplayFast.packedGroup 6 0x1f404086890586217a495c561027d01b601d806c9243041c05c48f5857236e2462c50b05f619d4362476d9bd21db245ec1fd126d213e21791cc908b292c5b381371321210e5eb842f1761117e01c845e8f7b04b43de484183ee0bb4122483d820237423e6c54f0b711f2e3878f670c0f181c01b478d8ed21baa39fc3fb097e126a295c6351e95118610287cc88bf03b47e6445d8d0e1824254867888b700ec8dd43e5854a0b521b7c1ed06d31d8c1f8430d80a602ca0ebc3330df103163138f6280b30384067806700ca11840eb836f018a01641868483007611f42408e491cce39cc3e5827d1afe39540768535109e12f473a862704ee38f465e90cd1f0d0c36032806319ae11fc4958cd480b3019403180c506de075c02c830d02be332a186c47d06d203840679221090201940af8e3480b30194062836f03ae118403383e5007611f4240836908b612f402c92231c8e35f413e890b189e394a02cc45b08fa0da407080cf244203d4240806500ce01641868e4709a609f47388e53010613cc170878d0ef220a40dc8e6088b703d4240803b00ca038406780670052006c29a830d1c8e113c307861f04fa38ec72981f721e61dec3c3877507a6087c80d8d7c87cb018c062806507ca210c66a43e580c6019460a922287a706746a2436980ca43ac626430d80ca32fc23e84811cc909060d380b4818b075c230836f07ca031418683d30482057c033806306d2210c672436983ae11841b783e5018a0c341e9824109da057c08c806306d233c404188410a5607142c0880705c233121b4c46103ae0dbc1f280c5061a0f4c421824182be018c014801b0482113c25e845b08ba117c6a68cf306d203ec7b943698232018c7b981b707fa13cc04180e101ba018c02c82e110a60da42c08811107a354a22fc15f048200a400d845b08ba113c25e811901c2037403180590f9632ac4228c9e88bb019c0318d0d0f96328222dc01b0052113c25e84510ab6046403380630082116c65b8ce488b7023400d8029089e12f407080cf00c6016422d8cf319e214ec279845d04fa339c8f088bd038633aa22ec2e105de339c36d8cf88483057c08c806700c60164014801b08be01f4020873f1a9a343467984f307fa06dc0ce80ef08b612f4226855b0b3a04f422e879d20e21dac12088388e7f117c20b815f0e7e12f4221827d0082161c08c806700c623146728d0b01de242c27983fd1b321e14407924309352316046806300b2116c6738cf123c20b8427988bd038a48f245ec05908b601f408c806320ea0dac675445b808201f408c81b701de116c485445f82be046407080dd00ce018c02c845f0f961cfc6558c9f194212f4422c08309e60ff40db827d194603ec170885306d216044088cb1107b190424d445f82be018c6798f73036e018c6a684f30106019c686811900b203ec170907506d634e21e9c30d018a0f941b7815f08c204640eb80e1019e019c031802900360f4c22f844d0966156c45e8d0d19e606dc41e8d21108a0b8407d8cad016a06ac2d98d5309f2160491c48bd83ae147c47a85811081211602085a1023233cc0db819d027a1e74838914b07d205dc6a985b319bd117e41e845e88b71e243c3907b06d20514064845b1089117e18684d307ca0f4c062836f02be018c22f807d195a210c64f445f861a134c25e83e507a603141b7815f03ae118406e8063004a117c6798ce7193e13b407f88bd038a06f467b8cd90b6606c40c748bd8082018c0338ce505c2016475382bf1189117e18684d3097a0f4c062806308be210c65648738b66063a22fc1b7018a118408c81d700ce018c02c819d01de24843c3884306d234341708d2087a7133c39f430d818a0f941b7815f08c204640eb80e1019e019c0318059107a0c341e98873117a06dc29a84bd09a2117c6838d1d194e0b8407d819d12421e1c1b4445f81c2033c29a84d1097a06dc08c806300b20fe4024845f0b8248d462980c9018613ec1b487871216213c6594c5381c2033c29a84d100c6314c609922298a703840678535097a06dc033806300b20674077884508ba3404172884f1a25117e02483f900ce018c02c8c530b02117c65888451a21314e0db811900ce018c0a287ab0f0e242c6508ca319620b8427c8852917b018c60b922290e7075c1f280c5061a0f4c41e836f02be118408c806700c6016443984f307fa22f46838ced1a3a34cc17081b701f6490245ec11900ce018c02c8049117a339467587df0f561dbc0fb88c584ee338a45ec0490232019c0318059117a346c68087df0f561dbc0fb827719f522f6024811901c203740338063117a34143a082e310a6160468892490b3d22f607d81b70232018c02c82e1212641d43b8836b03ee09dc67f487380ce018c02c8cf11a16347c69b81b701f60b841b5907509f6213c6a74853836e03ec40345e58e2a1366388859e87a70f4c04180e1019e018c39f84d109b2309c92e43d380fa03840678063182648821b4c7ab06d2438a186c1d7018a018c41e8cc907ca0dbc0af8d5508c2214c421830d02be355407d81b70232037403180250bca1f7c1b587b120f61fcc3e183d303c60ebc0ca8197031a337a429c063018a20f40eb8cc907ca0dbc0af8d551086057c6aa83db0bcb018c69c445d823220a43ce8de686d3117c0a2430d80ce018c6678d06818b) (q (ReplayFast.packedGroup 6 0x25049298ab693a304dc73989d11dae0a1447d40938e8e1ad4346868b1df6024c75a8a5b14b1024e1d780931cc13bee35a868b0d1e1d1c7838efb138d3c1e34786b51381250604b8137091a068c0b684c9034a16e44a081b501fa10441428461096a222c16182c509d2491c6af4d9d831236725e5d055112e2f2a782c76121c13bee39387550d3241547304ef187c60b1c0ce835a9ddf0cac1f74eed8b22298a6bfc1851afd16d62da870e9dcb02341634edf843234da76ec461126d1e36195878c865b07541f1431b865a0c6a76ac25522413b4e39387549d9f415434c87550e4e2b2475c8a089d8f08641aa49ad935a415434c87550e321cd24d6cbcb158225ee39187348abb26b44bd85f10e460ccc0eb87330aba0d5a4e8cd8713a139865408a870be21c9c3aa86990cc529665308a590e4e39843aa409394b6024c8238a8094b7411c52d49c1a08e2702761c2191bc93ae610c8f409d6b10bc76b84cb057a213a6d8c4111b61024e76b842f20aa0bac265884f012e024c0fc8f1723593ace0c2874b0dfe16e2758c72f126d3abe04b82c49507270c5418a5d1d5710bc04b84ca9d5316444ce4ea386663a12750c30105a93a762178e99826e159a748c5ed23c93a2e18083e09d0f1a648a74e8584220d52741c557031616e273fc48d1dad2ade6c38ab69ceb1c1c1df4cf199e23b5c8238a889ce71cb43ac4cf19506222c540456799e2159a738c1df1cdb147c2f34e6b8a8239a621785629ccf08bc16a4d33880a34ca47dc8fb0eb139961998e638a921be2730c69920a928b67e58a2c9cab02340d04e538c8e196a728c4ff0a75393e0ef8e009c9712ec27f84e69c931c548884e478e2a401a721c4450ae138f62c391569c7716447e54e398b363f2a71bc05911d538d602c88e29c6700c401982b501ce12ea717c335243938b60b690c49c531bec8034e2180523882713c1d507bd38960f280e89c47105c4864e2181c212ea70fc7630ea92f862a08be09c371cb43ae4e0f826e431a627cc4f0cd1383639586469c17073c092818e9c131bdc2b24e058422105c3104e03822214ea700c5c30bc137f67e58a2e9bf7165c39c46f18de21cd26fbc16d1a2137be2a08de98bd6075a6f3c16d077d378609b8ddb83be06926ecc5431baf17ac6eac333048d37463af8d049b9f16442cd8b629b971c9c2e24db78b8a1d8485b4db583be17826d5c0ff103536a6388918899db1d846764da5804e037c15a4d078ec6341a6d0c711232536762dc87050eb1366e0ff86209b331a643ae4d978856405a6c8c31d05b5363e06f80369b1b16246a94d8b826e44c26c4c13708c638926bfc5b91afb1c341df4d798b2a16245bb4d55826e361a6a9c1370ac9353e2238d4d847218826a5c27d05b5351637a83569a8726e409b8bdc9a7707240744d39888e139a69bc13706b534ce11786209a57165c81e488180b2220268fc5951a3b165c5c64d1b8856473268bc59f02d534560ef8d138a52179a688c1df033d343e2c78bbc9a1b166c2f34d0b8b2a162458b4d098b2a16245234205840a0be415a4d078eb61d6439588c49a0b1c9c3ac4d0183be2d4267fc5950b2e16245bd4cfb826e15a267cc1c903e533de462875c99e31bdc1ab4ced8e961bec3ac4ceb8b2a165c5294ce7867633962a0887099c7077c2f3429585c60a523ddc0550f7533860e9814e84e306fc13840c1837e0302495c04912550f4e07d83d299b303e49014091a432024266bc427115d33560e28d8a87af0ba41eb427b838609ea667c4f11d090f9634483e4999b046c6f04cbd808632f2665c1c11d0d3326079909e998f010471c43b381e60eca662c0fb1ca132fe2798e0c9977071c7024cb785d636a2659c0391a291cfe275873e90e70744439490b8082242a451c6891145023e1d5808e9073017441c482d81da20b2658c7631d2d32be19f83bc99571a148ae47bd83a21ef235ac7610d69250e0e88d2a8fa319cc3e848778ebe40923bec2f90ef921b67ab8f5308fa345a42fc68f0d061a3442f886d01aa02e405b8957004612e2436c68f0d061a3442f84b7096a255c01180ba90bf21d465080b68ccf199c341886d0d0a250c42f868910ee086403e8081058a21da653c4b7096a153c2028570994712dc25a8035082245541594ca18042008c15780e70969327e3a3875a98a7189c3b64c4f8de616b2626c1850b75255e0c289418b721c341e148ff80fe0204862487581a6035415780350969199e436885f00fa0204333895710ea1a2c22a89408ccf217c43688ff0ccd240e28882fb01d123fe04180810c9e23f4445c5f10cd1199e33388ff097a1a5c04180810cd217c444548ff8d261a3c7bd894290eb255c347887491e70864479486d90da217a47dc7070779223618e83f2911306143e6486d9f4e199e3a38083010221b4342868b0d2223fc333890290db21b43a388fb0d1a1a1c4a1894101060204333c667113a1a6447e872b0ead21b68c3886d0d121a54444486d90da1a1c4464937868a0dfa446cf7b10e922267bd88fe90bf217c444488b8c9623f2442c7050e85217e041807d099224dc446885f0a46221242fc85f126e2234364808301021a1c333888a9113221434886871111217e42f888d126f1a0c345888991163dec444485f90be222c49b88fd1ef6192c444493790be222c041889c90bf) (ReplayFast.packedGroup 6 0x457429f870523e606c40ea88e5077a1d7414282a70d3203a43608e3521d60f8a71acefb1f7216442cd913110e22dd2472cd810d160ef43ae82a701d21b0439c8ff321c20ccc43891088f9738d402c88db1196239425cc4951055047683b856b0b0e110c345853322ae360422084b908921c4c013803106963e943e583bf077a1c64239816d02fa469c1428461054e04748b48e4103d603a428986990e66199437985f1221344245fd4e418362023439983ff05860f6c18485e117fe170c5fa43ff942a4364509411d8b0e45a4713855b032a06c48f980eb0e660f741ef911103b61bcc37b86690cca0d5c1aa808307fe13dc172811d008e04f43ce882923d2017472051698e663fce7f98bfd0b862fca8b2c34b069a00da8aec1eb036204040b25157868a328e3968ca3077944c637a8664a0ef45d483b4a9d8e3e1c7454e509f87820efc0448707213d41de89890770ae139d673a920ca26315c4695901b1eb215cc2c387090e0a14fc39c90e106660d5410886210e8e1d62888c3dd21d743ac8848bff06122852884cfcf21b22e9a875cc1106122882870cad715a62af457185c31fb134ae3868d2b077d392e72584e49a571a442a8868b1a5612ec80c90cd89ca372e083853a9a57021c384869122c603846e584e5015a34aa80dc713068a1cb47fd83bd02fa4334157901b23dd43361a283bd01ce0bec2ea8e1aa16f0bcc15750a783a23d8a84fc76320460f0484bc2fb0ead363e0c290db094e1d3c8f68d8f204537661a2872d1bb20e1a83bc70d0e0a0ef41df81d10baa039c2888999204b1d1c3ab501b8e1a1c141de8461070e24dc0ad85728fa30ef43e8870e9b97021c34885710e12458c2a98551097613fc6e591648d171c4c34591109fe730441458bb29f9b110c7d6c40509693e96389834b0c021c3a7d1c58f0bc13e8628f89f49f2316442cd8b549f1f148c3654f7b8b0e15ca7bcc53f0ae13dd634d86ca9dab1cbc76a4f73872624da7b6c3c102da3f3a7b2c16d050a313a4a0c94106a93d8e07190229d9f1ca41a283bd08c23b3a7acc59d0ae53d4e1848ef0858b3d4c1624f5784323ed27a9c08d035d3d0e1f18f3d83aa06aa79dc28523413cde2b087389e6b161c2ef4f338d321b32798c30919d93cbe291809709913cb618486ce9e530c243664f1786123c5629186d09e2708648cc47cb8e561f2a784c52319c53c1e20284b89da73d045714d9b82da16b2683c75f1da523ee683876311f534ae1128fc8994711848904897882e32d42b940939a56024c6cd48758e4a37a2049c6590126225c2a785b9031221d244bc0931112225c69587150ec248a42a785b902da3c1c5d989b719462d3a783d179194e161c7b685c49947328c5104f0594423ae45714efb8b22166c5bb48978cb2225a767c399126d3ad653f8a611d63245c53b4eab84322ada743cad71cc33ae450a4e499f7e2faa6ecc4610779372e056844509cd36de3469140912f225c6958d9b812612e420284110ae134ae0498cf18e2a446a676c1df07c52fb638583bc956f2f2c30b48978126153c2dc8189112e21d638a88752281225e32a8897091a3a1c82a48978126222455b854f0b722fb42468a1919da1a3435a8f05180a1a6444b4ced969626c40b68baf1947025c0d04c9f872a259a5f6c0930a9e327c39c858717d9327e2a7856f0b0e1ccc7e5871b0ec21ad47398ad8980332d42b74bed9c4615b25e5c4170ae12b163478e48956f1a3c724809295133a841ee4a8393663f2a52cc72f0f9526ce2c3856e92f7153c02a857090bf16445de40938cb225ec04987610d6a39cc42f40938cb2024a4ccc999055d024e32a89b312f6024c35a8a83091a296434c8bca95071d8473984b70b8a1c6439a8bc917a22b245e085ed1cc90cb6180832c945f15245e049b392f629b435a904714cd25ee32a865901261ad43b08e73136625ec5178a83181a2b8c6ec8bfc950726cc35a91690e361c745f64a2f8d6a30246958c0092f72a3c544897b145d274e7e5821913a5296e2a189d18a822f8a4d9c65513a226ca52cc68d1e0927463468cec9367024c24684b70972039c2e28dcb006a1c1c38c89d10d1e0abc1e1816d14b245a476889b294b3347c768873317f127460498db7096d27060f681b093672ea475a8a14935b10bc2158b5c933318046cd49798856158a4b8c05508a125a621285952485259e12a8eb092830cc41de455d831e00c41574093891a33b43a3868f0d16024c35a8e731a0a157442fcbd3158a25ec5ed455d8d6a157442f8ecf17a1217e35a89ac8abb299c514897b14d9024e676868d0d161a3c3a3848d0d6a34144b880930aba217c4db90471365217e6c58bb318123aac510455d950625ca049cced0d1e1a344b887471a0a024c4a089670d1a1a2c246855d13623ad44cd455d8e8e39cc35a868d10be12342ae8eb512d125c64ab8ca30a16327a4b4c99912f625e22aec7471ce61ad4345916d0ab9259e35a868f091a259c4b68a1d12ae0a14445496790be259c35a868f091a3b5c823828512ae25a24b3c68b0d1e45b44b349418e8e1a3468286b50d161a3c246894112e2298475a8a8692e325c475a8a5a92e325c44ab828519e125064e089c690eb1a3491d868f0e8e022c3ad88fb0a161ae443a80e8812733b43a38e730d1a1a2c42f86670d1e1234049813713a2))))) (q (q (q (ReplayFast.packedGroup 6 0x44462e185de93c3278c4f089dca2130864875c3550dea1852870c9c31376243c4df50db8612429e799887693c3276c48789e09d8b0d2c7625049946e28fc51e890f147140fe2f68664a0471d7c43b85111a09407628485d4a01305b486c4fc7830a48427acce231eb13e9624a84c6955f2abc4f98eb9149d3e862ca842b24853e6e08e875f0e2219647c8c6970e953e3684f818520113dfe1998f658a9244327a1c40f22b53b1643b82fb055d047655d811c9c831a642e08d06924b039c17d8924994314442ea49258ec62492627cf2d17371a6443b4abb867e2a6255cc48d20912a661d0835e945b41644024a298a463e82513c5230a3e2db24e5c5c11ba1266602981ae9273170c14548ed8a461b3a474c3311d09226e34d8f289133057c0d54303860e0c0c3cb411d8cae0472324c50909690a9e1848f42823b04741538648904f109480b4649830a3dcc1df870d0b7a32841e045c78a423f122a3c5150b82177a2a2c6990ea910a62e08758883316445cd411d854e106408e874f085229845298a6d1d8a29fa214c419054e04744cc874f085228b42a28ec51f9628922a2cfcb144d10c62d38e410b5910a620c811d13321d3c7e58a28883326641538195083210a42188b8515ae2ff449c893b142a2ea42ca84250a3e158c2b490170bce177c26385450a8e04e40dd84910b9e19244134431823a06542188cff0a860ebc2b29243026604e4212841f156623b447489f7172e3f647e785c702ea1ee4324c77104263d02218c54313fa2ecc5b08abd0b2a0ccc4388bb10c921cac5da85290bbe17049068fc5165110a62cb842908623f2c2cb8aa9084a254c2b144318852150c2cb83af24863f2c2188425083e226c44c8aaf139215947e78fd90266171c0ba87b91f8e084c3b844298b2e3f2c4e58aa3207a2ae43958649157614a47e285df08522a624e6c5c10d6910a62e0920c883304744e68ac917922dbc5ed891b141224745d183330a3e125426384c9085210641ab835504260af4627811b203a333255ac16d0351273655a89cd0b363bb66f68aa4939b3f2c55289cd0a3e40f42ef8ac30b821cac324920d158e3f1454d4ab5956a38e45a94999854e3bb408e8f651ff646840b689990b82473c5d48b850a3e16542ef49999ce6386c3a382fb13313dce0d581af020602da7b2cbc917b62e8c24a8f639ff63d948d0499993320abc7b0c021006a113277dd1a108c21cb47b94eed823a397667f87389c6b1adc2ea4e198e2617ec8d54dcf887e18826c7c54310e134e634880ad1a7135fe3488023015a111c7254d2b8b2a2aca3a7c74f14a61654536474f99d63bb2345c59b16290a9e15381851afe0efc1e0870d069a02242de8d8f0c3b02b40d745138a06128c26e43ff810a022c06680db24090a9e08e82a719fe016446b8ef511d50a9e3458d8121b604741ff859f088e10fc20b88e51d6200c47b182a70e321cb4395874f0e9a408c239861d02da05f48ae828101d205940ea8cff1a56441c2894d2b99fe12346958ed10e6640545f14d2b8e663e42345c3ff023a167c345859980c61662345c43f088e360469590db0ec61a2c08e8cff0b3e459447280311ec61cac3a7874d08e63bec76e83bd0c3a05f41538dcf036207ac19780e909d23d8427f8e191cba3e547bf8f9b1f1a3e7479181191c6a189c66a4f619c3239747cb8f611efe3e6c7c68dc50232071407982e30b02471a6e7c0a722fe135c28980e89a571cb477d893699ff33fc6e78d2a9f232f2486c8bc09ec700c42ac8fa49df7019c2308eb1a2ca0ef2710c087077d297e088903e87ff1a2c348811d0b3e0ffc0678a5e87ff1a4408e915707fe00bc01985ff0c4209dc13c81690c3b469c7b1814e87ff1a4472583ff010a02b4383861d07790ffe3488e4b07fe02140568fa511c934ae5e0858f16dd297e0708e210a76137252ac601044a188230ec99901be0a9c47243ff8e1a0ffc2ac411d823a34ac389861c823b34ac77d84490882110c08e833f1b020d8411488e500b2232c47188db092a3efc46b411d9a56110c77d868b023a41dc52b816d14aa297c5478eb114fd297e52f8f911456105c1a287cb036240be04684cc9f23148c2948a4294af40bc8f981ae94ab295c52a85491f2141de83b859b0b1e29da83bca532037164452350098e4e483443b85110baa035c8534a5f94ea297c53e8917151934ae32b8d2a9fe712dc7bdc5090a16341a695cd2b067e3ad611983609a5745d4695811d1ef63ad480d811d145728ac3994e4182da390275aceb5151d3f362f8869b0cc928ae38f871d145534ae69585709f23297452b90d91f9e295208ed077023a3bee2a78889030a17447e685bc823b41dc389861d02393b761df83c101124592720c5c11ce912e604380890781047608e868b20ee110c20b8e4110761ce45a18b4f16a212e45944e418ec607b40d883f3020a47ca08ed0770e26047430ec75f0c3938d61b583bd08c23c8a472d165006e0ffe0c083be823b1a2c83b8443023a170447281d503d647cc0d7816d1c6a161c2b7853f1c820f8c1ff85a906122ffa720cf911df616442cd8fd916e138d683b811d088623940ea8dd98b821782472c1b1035647cc0be90088f971cb46ec83bd02a63b7208ecd810d1641dc22084430892105c8ab87cb22ca0efc0b6817d0302469c01b811d0ade) (ReplayFast.packedGroup 6 0x3060fe80c08a43148436850978a3e425a898c0a5035944362ab85b89a670a946999077830a0f02699d0771a65425e21285951f5d41de34482a5016208bc16c50098d12401a699c2a50bfa1a2433f867b0a1634cc2594f9b9c4615ca7b2c2111eb3105c30c4efba34e06aa434c05910d1398e1428e629ddf06142de4eab857e117a732c699207d398e24686689c77287410c8a8a9bfb1c142b74d8f880611ca5f0c54317c1328e1cd9146959f17e41ae49d3885e274a560c5ed22192a0e10c91d0945f288c10c8a9094572fcc7358bb2941f05f41df49d388562d82303c42f0c0d26ce35c87568e8746645a6460788562d5a2fbc5ed03ad12662a18a2e860f1a6c7c642c5a12e0ef208ec5f7060e04741628499068a1c348948a83159517de6518499023a0b1489485f70b362dca24cc11d058a12645f587430e1a0c1c08e82c50932181c2b7858717f222562e18f5921b11d0e1628499023a181c5fc913517d5181e183854f0e850b16162870d060e26cc1628607112a283c1a2833113a60d52507c8950c0e12645108307058a1c3430848958c0e0b1419f8499151e0d146fe489184324732444c1ed0799181e18386070bda0b141a2870d11123aac77785910b3627aa444c607058a0d1419f849920ee28aa303c5ed058a0d1419884990c0e363c44489d514263d9450a488989320b14198833f068a17b418386070e1a363c7558a3114ee1c947318a7e8c0f126430385ed058a0d1444889d514261c944448e6514292226183870d0e8722240c285bd0ba21d0a448c607060e17b4162870d1d551d0e2b881af09a6329a303c307058a0cfc3868499112a22445608a7f111206142de85d10e86329a302c6050c0d187621e8570858b3e6c1628efb0b2238ec5078eb90c3a2b3a7cdc2c51df6166c2c88e3b060e27ac2c3821914c6473277dc73905893bbe77a8fcb139d3a1e55790d89c7738ec54c849920ed38ee8ab82c5153228aa5dcc391156f1da477747cb8b22165c5db461da3421f2c14281b1011a1152308c2190c2115162e085448c230d5437a8ab6858b0b1477d861109322a641df816d177205b430e4bb9a1b229da162d1570589298e20b8572858b184424c8a99158218740b682c48c3b16845318bb90432284c2a4861c94c71bcc2f68a6317e52ee62d08f411f350b1624c8a990c222b041e18285058a17b46f2821913aa3dfc50942c5858a2882560c3070e2a126454789c7148229dc2e185491fb2298488d8a91147b46145294611a2ae126454c83bf030a3a1a2fcc223046200da2d4c5c1091a169a1e6c3a7228d0c1e183811d0c220f342cb85f90b523f545f345a98b2e28f43968ffb234205b41428fd50e661bb437785a917bd28f62cb85f68bf306147fd85f79f963bd456543cd879a2f0c6f68ac11ff605b451e43cd830a3fec5dc8e3b15810c1e3088499023a2f44183909f02da06145fc90d917d50c1e08e8499143244c45438c09060e2fe41e68ffb092f40245f543cd943230241838bf90a862d2c4a4894515ba0ccc7a0887106ae085c1098c0502662164605830923920f8c1e583cd03aa07840d5816d092e3b42183cb4b129225140c28ffb17d62b742c48541233a2b6c09c81330bee17e40d5877103aa0f7c2f083e307960f342e48307212544c608e849922622fe45f5833f226b379c86c5131867e3e82870c4eb20c116a62d48f050cc93a1e7438a7ea093203c3c24f8d9bca1b3415c903e9e0b17046cc4ed3850a1a643324a638c3a17b486c8bfc8c3b2b6c7c6461194c637ec5318abb0932187478286110b122fcc5098219239a15841ad461189323c148ab8e872092490c2f686111da54126743854320923d0456d8219142541265698f9b0b863d660b68f3d0bc13c1653b8a7f19d6170c2f091cf109f0754557461d94c62aec24c81851ff63d6478284991576298c7ac81851ff617b430e821914262b1c4ea461d893206147fd8a63109e3d0455e88ab114e3e84386861d0b793d660c28ffb146229dc54787250a8217b437c83311f41298e24c8abb1eb21ce42c88a63177a3b0c4ff4fa1830a0efa7accbc1141229b410c8fa102da06147ac4fa19ff63d045644f9b95a63e3686c8ad69eb343645e44ecf885e10ac5af4ec58a0617523a1c1850a9e0efc2de8e430e85363e0c2909e9a0b1d7c68290230ba9301e05681b08c3b0614253861d22c92b862a789bc858b08641624adb86664432563c3330e4a44d2557c16d0355292e2ca9042947b43645dc4a1f8b86160a4f1c5891cd5278629185e6937f170c2d349bd8b3a15ba3a1c4a722c912667c68f9b0ebe1c443a5868d1d9e1c9c08e90311d8a12644de89bf15b6301c5fb8333075a1d0c328859d1806363c5e749bf8e4e1d7c4df8219143e27d41d687430b3a243c50349bf9e822b845588f59239a10ac56349bd823a1c447678f9b0ebe1d2c8188ec5093226f44df90db13c627ba4dfcb1b168e14a4365869b0ca22d124dec9bd137e27844f1c5290e4e1d7c36586991a0e17042ef858722f527864f689f313920ccc7ac89e90a8621c432889f0937f0c248c18ec3155d26f688489e31eb2278224cc68d093229f45468a8514a23d647d08a6a893326f451e8a4b093226fa4ded04921b6270c8708f591379412651f8f5920913b160c283bf1d8a0f0224cc529189d125e24b849920c1)) (q (ReplayFast.packedGroup 6 0x22fc45d88ad11630a3c04580850112021c04b8daf1b0612540b788b0a4b7110c92d5101810a0224880535d803a00b49ae535f8b8224129aec32104794d6e2c4828aa2ef0a3c81f4849a2ee21227a2c08b01123d129acc21105a50a262798288a6af1a441ff51038112021c88151778112021c8bb5355806a00cc1a74da98d1e36a29a9c44312be40ca6d2c2d905b6369488b53518066155496cc5bd25b216da9a7d34d05423ac29a6c03703163b729a5c43d094e35ea9a4c08901161ea26a6c693089235329a3c2a507ca0b6408280b48c0318041139032a68b0eec3874339867204c41ab46fd8e261bf437d87110cb6099c3235343859642ea86ed0dd10594cf699e8a6ca6831204631533f94ea14a4523533d885e298299dc5b31fe94ce607c80f719054cde46e8612a24701cc89192a4a66b3bb45b74c8785de0b84643533383ee4cc6170913ca65f09dc60f532d90061fda995c4d71cbd396607992a509823962994c25905054c9e0e1921ca64b043c16d483581f220d2991c7110e2a1c5c5b78a53264304dc4cb531f8e221c5467f4d1f9a3e2f4298ecd1f16cd4c6e38987151f3d4a7e024929ea63307340e48e74a4c7408c6e888770ec6498c1b453178c064c5635d867a9d430f147e183dd050a3a82989c0a505b54c461e283dca61f0c04938530d851e3ed2985c7631e054c2615083c2a1030084840530781ee43ca982c4430ad949862889260a6031aec68352f583a20efa52cd1ad14b13aee1ed82e31d75009e01a802d004e00847585257a56e3a5c1f681f120c53d461fd849d1ea210da73bc04b24ad16d62da83c28bdf4c0473b92f4843f0afc00b80090f9e1e1c3ba8cbd043e17bc210861287170e2c20046ad8d5a38c2981c08905f649a2980c19d25e94bfe1768248a2ff1c148bf4c5389f6314a97ec0ed00dd4bee36285110eb14be617d82b4a5ef140423a52f59b26065c6c24e77833639da979c33506b1051608f8144a5e3047c0bb52efa3de0ab2976c98d1dea265a975c5091df14ba60db90aea5cf16840c752e58c3e4afa971c3fd09e611aa970c71f25bf1c7455352dd81a2039429b52db831a4b5e00f92d6a5b307440c6446f83f20ae423752d78066113a96ac03500660d3c7b352d38c4607dc89e52d18332010c04d478f8ff21e3a008c011002e3a32967c4050c914a6e342929a8d5713f435552cd8d961cfc82a52cb8e8e0b52964c68f05a94b1e83d87710a964872962c3a7156d4b0e25585bca1f303dc87c806ea58313ac29652bf80aa08f295ed1c706bd104e38485b90b7a104c32452bb8a1212ca95cc285210d4ade0f483eca56b0e2481a52b387121002938c5ed24e21852958c05524454abe154829d023941f60e48087022241f2956c1c90319441602d9104a55700ec08d819701ea05dc8c3806ea55307142bc921c9fe313e47f852a789da15f47f852a589e60ff423452a3823606d40bb420d85620ab41068678a543049443951b7807646da834c1c520d14a7e1fc847b0ac210d294ec10709fe134405a802309654a6e2fe867aa533170c94bc5230bc54a56357867aa52716747a6527f80ca018c93f52918cda1d2a947c3c707b94a363018914a51706146be52898e0e3e82943c39506f94a1607f83e2a507123433c52818cea12d293fc1ed02c549f60b790d8a4f748a408e45838a82160a857c0f503c642bc03752798422466293bcf1d0b023c9293acd030c4e34a2939c7611d2d49c681f8211050a0b528b1c69312be188248ac689122943260fb90c910810f4e02083d287af06fc1eb49b38ec226ca83ac0b11af5353e34a8d4ea0671a448b14cbd81e232f2459c6871165331e0778cc6891f020c2474e1d80ba41d26efc1b91c3933660db921c906b121c01f806e800b33642409001106a00540028dde809b0134819526fa38e4642191c3f30646427a936c6990d9549ae0a7834306bd49a608890bca4cf1d5c17d82c5078204ac0c743e186120f82831c6b720c5499625185b6a4c70fbc930c2f723b5497633d877d0c8d496e042808b09c94966043808b0b7911668c5845909b90e0e0a58382a4af040405b429582ba06c2126c0f10529083e126820ea30f41943bd46438c861c3a695d165230d0e1e1c38d2aa37711248dd52518a9e154c0c951879f92461c01b524b8392064a924c183035d139e22184e69e7f0ae41ee4ab583aa2ad2774c4410aa215c2423cf3f108e3ba2911c08b244544360c1910ca4830bcc17b867aa47b0bcc1564cc9808a332291dc33f06bd48e614790c4a44f0cfc8ca5223880a00da910c0e70559487608c8144a42347a44e351ed8cc20a5a7b7c41109650e1e2cd91ec86ff0dfc0ad83869ed7129c26e4d219a423dac23e8f6ea40b19242de49d1893227445e4520382fe16e28c3d187030204bc0aa81aaa3db2a942cb8ab29ed3100c8e34f4f99c2058a77fcf691dfe0ae47a751e9946a0a3c54751e18cfe1acc15651dd8b2e27a28e3c341068600da8ddc441114146b61a391ac9f6f014c7db51b193ee165450451ad869200da8d5c5030a69464e2e085b6914322841b08341006d46260bf81e50355461e7e4856ea30706c40d781e50325371605884e29a5f34bc22f8dc4a2ff1c341bf4d2b9a562b228b4c68b164645762ca8b348d17165c345514783a60df2712c1eb1c4944d60e881cd0355) (q (ReplayFast.packedGroup 6 0x1fa43e98031186235bc8e291331ab6358c1ed83110d8e1aac6b584f31ada20bc31189191ac219d431e482f8d8a19c633888158ea61c3a355cc310d551f9661884f91ad61aae31d8f4a8c8b0094015800501d64e7c07485051add055e0928d59037e09a46af81272732045c012802b006200146ba815701d64e7c0748d6f0a02140c27f8d6b1ae635b431385a30c8a15dc6b887e5105e20543558cbf1977197431e8d608fcb4e7c6b785031ae613fc6b685a320d605dc0ee81551ab519168f387e51975055e6ba9363024a356403f9399037e09a46af805f27061e643f7803302ae35cc322862708e635aa322d3990d5619743224157a70600cc8768d6b1aca09a46af862700be04946ac807f273206fc84990ad211e055c96091b919394e0e27d84f727054d8e39593628c8b04946ac81bf04d2357c0939399006219129b1c6231aea04946ac81bf04d2357c0948127273200c4618870f0c06191631e8d6124aa00cc31fc4f109f635bc3da8d6a8c7b0efc15a4269a6de04a40938031186209641348d6b0c7e19143874269986204a4093803104b218f46ba81251ab24e649d18269193a4e149c481c11ae6140c6b7826726c54e26618863d04d232746ba84fb00c201fc9c453a3a72200ac012800501d203ac6188129024e00c412c863d1aea13ec03081251ab201fc9cc93a327134e2483653a38056009400280e9038206d46b98d5b238a476c9b1464389024e4a31ec63d0c854e863aa87030cf14e7625e8fe6a3db07140dd8d571ba718cc6ad42ef85de16043138dd2a27713c41789092a17b0bdc85e507981ea01ba27ec2eb23d906ce82b88bc800b4e4c0d984fd1ade00146b580e5090e4e320d9c4fd1ade06cc2758d6d000a3cae14c8d6a8367359c27e8d6f273a41e46ad81b31e56355a0d9d35d1abe13f46b7939f274206cc176913aa74300146b580e5010635b42059004a0f313f46b7939f273a4d746af81b320c6072464e8d591ace01fc1769078a73f03e49c9539d8c4600146b580e508e94e669ae8d5f05da359a8dcc06f001211aa002c4fd1ade00146ab81cb1ab63cae0e985db1ae537fe23c90fa800b13f46b784ed26ba357c0d98dff1ab603f400285811ae607446b38d5923720bb41b5807f1c39001627e8d6f1bfe356c27680fd000a4e4a6ffc4fd1ade13b49ae8d5f20c607240e68c9d1ab235cc6b380f90b0237fa27ed3931ace48947958d570396356c07a81cf1ab201fc0e98d7301ca034429d935d1abe0bb402f81b30d8e1b5c6628d7509fa1f8a9c7c6cb19893cae9ae8d5f06d60bb4795938f1ab603d4419846527314e6e1398d5c9e571ec482b935d1abe0dac0d98f2b108203dc9cccd5d04e6358a9cbc6db0a7547be8f782b4a72b03dc9c9538f839607249c78d56a727418c64e47e58fca20229c8c26919394e1607b9384a71f1f646ac538da10a35a29c5c0f922094e2601e937ea70f13ac1fd849ca70b099c6b1426984d23592912cd63215309f46b2424b876205ea006c1c300ba0dac0069093215242c4009824a801b003400792249ba7092c3d78dd29b571b246d553839ada462c6b553818b024de29bfcd6504ba357213ac2751ab94bfe0dc82e31051032604082e92125030e064814d018618ce0a98d64829b056c6b240c982b205440a680c91add053627684eb1ad60a646b640c382d60ddc6af8c9d06ca030c2748d71186205ac1bc83751ace03246b784ed091635ac87a8f430ef2188c97f40c982960534064810d02c903260a6806506ca35c46188633193a05ac1bb837906ea357c0648d6b081e1ed297fd06725fd032606180c909d2120c27984fb1ada35d404580e905f635840fe905d848a417487a537788161ed29b8cd6506ee357a8d7cf67235d058617084ed00c203fc288850b1ae635b404193711ab606ec849908f26ee11fc0b08d70a6ef4a942c085771aae05646b85371810613b4030937326e2423c84981c526ed4df69b98d6301fe00f4037877910064d8c6ba85110a1635cc6b692a50b0215dc6ab937b82aa35c29bcc14f1aad4dc6952937126ef05446ab53718afa4dc29bac0f900dd4dce240847f193a4dc60ae8d70861f0ae4187536f86ee35929b6c05f0f363a3440c8017094149560409254998706e46b3400384923a24833800319854dae9b39364a6d3189c27d908f216211ac00b80c482c305846b2536781fe0bbc2408c52a02316cc8085365993a09d613a8d648247000c0078122a227444c6ab525ba4b635929b1cd6305ca03fc2408c5326c3357c9aec26b1ac94c6e6b292c182ae056c64e84831ae1496e92d81531ab5496e0da91a71ab1486e0628d6aa0c70a046b2463382ae3592317c6330c5d354605281b08b8b1d8407490630b8a140c3754d419aa235042408fae9aa311e423e8d509bc70cec8f845ef8bde378a900cb35130e04dc5204d959b2a48042f78deaa4030f6c2f78e069c57480471584c31add480626284bf1ad9207e07c881f21fd210e4218c0489fb13f441451f581da480287fc4bf258105269ae82d8825f052409750d3a1a614b26d7c053263505d600a8468823f047c3c487850f1641ec8a587c50fb243fc0ba4d838042334e01a8450918317c490d48658a9247d20b2c16b19a60592425c84b10c922fe147900c9177022c04490d087a3165c1e848ad8d22496a425c84b1182) (ReplayFast.packedGroup 6 0x357c313869902f635cc0948d590066020404188fd1ac235b428485b3097619dc70642ef8012357c0bd8d73025235641b68d6b0066039c1778081010635846b682fb0b6612ec6ba86770c4e383447e42ef8012357c0608d5700ba4e6484990b105de35d417d87db1ac10bbe1b68d6b2732189c124400982f635cc00482f91ac20bf46ba808127320bd46b193950182355c02e8d6703861e6c40c827501ce00142ea4275825235641b68d6b0b4216cc65f8d6c80134e441b68d6b0182355c13a817b1ae609a49cc811700620bbc004850f8386359a250c50926750bbe0bd8d730252356400280831ada14242d985d48013017470e879b21de0d94406800904b2188c418427582f635cc13481291ab20db46b580c11aae01749cc8033004a00ac0028d6f1c8a140c6ad80e9036e043464e85d50b4216cc6b6808307fa438c8778811007e00f424d8d691aba12f43dd4269804a00ac00280eb273e03a42818d6e82f74d841778d6306da35ac2508d750c4e09a40608d5704ea05ea134c36d1ad603046ab811705e635846b3836b04d241a2250c2ef1ac603046ab81c506da35ac2c09399022e0bdc322880704df04a46ac8033006202040418d6104de35b21ebc62700210bbe9ca817b8182355c0e2836d1ad616040948d59273200cc01880110c4e35d40bd8081010635846b682fb04df142c33a82b5031612ea0bdc0c11aae4e640e2836d1ad6160408b88068023202c008846c825304a41378d7526ba357c0608d57037a01fc1b68d6b2732045c012802b000a0bdc322817b01d2044c6b784ed094238720bdc26f1aea03046ab81bd00fe0db46b5805d273213a428585110a0a1e6c6b68d731ade20341fe85810c8611a2094c0c11aae4d746af84a11ac6359c094939526ba357c1eb836d1ad603046ab80250056001427484ed01d235bc08691c5193a20cc6ad4129a72a09bc6ba935d1abe03046ab81bd06da35ac9cc81170066039c17d8d671ac20dac1d8812907ae05ec27985a11ada1afc25d426fa6ba357c0608d5704de358c9ca84a10c7509be13780e706da35ac9ae8d5f0182355c0de8117000a0bcc6b08d6703fa0ec41b582ef196e35cc3e790650c8205ea137c36d1ad64d746af86270182355c13782758942143a137c36d1ad613ec9ae8d5f0182355c0de807f00ba4e643cc905704de358c13a80c5193a18f6003906c84df03046ab935d1abe35941b68d6b09f606f49cc807f00ba1e6482b862704de3e1c6ae463b86da35ac27d80c11aae06f49cc807f26ba357c3138e888a1f0db46b580c11aae045c012802b000a03ac9cf80e91ade140c27f8d7319aa35b21ebc0c11aae01fc0de8117273238721b6c3d706da18e46af436d8182355c1b684a186d6359a237c0c11aae00ac00281131ace44641b58d5e87af00cc239436d806611cc1b6850d1ae603046ab84e9038a14046b7939f2732141c6b6808300ba1e6482b86230c7209246af436d806640121b3c06f000e0912188c1231d1109a63d788bc82531ee485881fd06d60912060c033062235d409487d301820c446ba82f71ac604946ac8d6705f635841d8939504d24e646b28281193a4b040a990f51ab61de41ed87ed07a904a606083111aea0bf46af82fb1ac207f417b8d63272a359c07381251ab204a409393991862188c31d8d6b06ce1f5489e431181820c446b182f305ea35846af836d0f9e0f5c311891887af0db43e780c10622358c17a8d5f05e635840fe921b0182039c019915a86db04946ac80c10622358c6b382f31ac20ec417a8d5f03fa09a40739399022e00cc84c9065053605ec32e86610b4212ec6b643118622357c0928d590182359c17c8d6107620db41ed8dd286db4e54237937e84eb4e54313924704e90c46019863f272a09a402f81251ab201fc9cc90930182039c01990051ad64c6c9b44269824a35640df8d66849735b4311918a82af4dcc6298c9c8183359c1348d5f00be04946ac807f024e4e6408b8031037e055c322831120d60304274850f0a22142c3cd8d6b1ae635b440c85a319960ff41d88cbb09410306188906b02ae19140928d59037e09a46af807f0252049c9cc803118620304311863b1ad60d9c6b0863d0496197433a8d731ada13e42d1936c86cf06fc9cc8117006607f41d89255123205ec27987cf0b4235b484c84bb0cba0a6a125c63d0ce62052060c02b004a0014074831120d6055c32281251ab206fc1348d5f0252049c08b803300621aac41780c11ada1f9431e8ff91ac2168412540c18066055c4178645024a35640df82691abe049c094802b004a001407486ab06221fc48358117006230c4060863d1ac21d4c1d883d70e1e05ec1b683670bd21692060c05f186219743a9870f0ce60302417c1570c8a04946ac807f273206fc1348d5f00be00cc09381290056009400280e90d561e6c40c831120d6045c0188d73105e35b42d18ccb0762358431e865d09420ff43e9482f9ab21f943f4c5b909751f9602f865d0cea03060608d608d571aac6b984f90fa73d2c6b546ab98623d2c6b584ed1ade1aac2798d6c8d5720bc29886af0c910c460ab8645024a35640df82691abe017c03f8129024e4e646188797062213b42758d6b1ada18ec8c543118066049c0948157024a35640df807f273209a46af805f0c8a1e5c0158025000a13a407487e51ae6)))) (q (q (ReplayFast.packedGroup 6 0x1d5a31fc6b30d6118f634a82da8c671b2c82a84bf121914de511852313f9143e27f84d1096d11be045850923b111960e8901c864b0c941f744579a82121c6a443d78c0617f432d4359866a086491c828f08aa066c1ac43798d2618821bbc76924110dd63d0813c8623163473542ef8d3221e213acefb02c509be1088f590ae109a634482a50cfd092e255854c849302cc06981070a7a0aba122c0371f9218720a6c0cf14be044495884e282471a1c34a811c818f1d1c061c4dd09ca009608380b2801f1a546e2400985ee1b6c197400780a6488a002c6871c61000e9b08d6500060b8413e8d628007000c6b3800701d6418c64e935d04d2357a001c009000a053c9b880251ac6000c6b58009000a053c0618365000e03ac8318c9d00b608fc17080c708ae35bc08a848103d6054c87a826f0ef2419c122800f0e5a424c6b38937037e09d2063c0251ac60b848318c9d000635ac0048005029e030c00380eb26361db2012cd67000e0024002814f06ca03ac8318c9d004a357c176846527350096004800526de053a001c14d001200140a780c306ca001c07580d520c6327461880251ade47140898d5b02d6358c1bb837906ea357c6b38f4305c206e43118002804b35c40048005029e030c1b2800701d603548318c9d1862122c0128d63021e356c0b5826306f20dd46af8d671e860bb40dc8623062100968318515000e0c043198114800f00946b58123000e14348f68d72800f048c003850f1aad001e1eb8d6f018e00946b58069244a4d746af82e120c632740048005029e0d94125877920ce1f6c12282491ac2001c311808923163f8c0748d6d1ad20bec1778d7484970f5c6b780251ad6418c64e88352719048e1eb8d6f018e00946b5922526ba357c1709063193a4e542378d69007e121c88281230106092a237c0251ad6100c0128d6b200a00946b585071ada020c239862308dd0f5e0128d6b0a6e0f5c6b6808308de00946b5862325ed11be063922526ba357c1709063193a4e5402d846e8a6f359c0e381b91ae6356c87288590f250f5e0128f2a818f48949ae8d5f05c24e548318c9d018e09a46b341578c6a475a063c009000a055a012c009000a009406383d702af030c0a74025801200140ab836526f214dc8318c9d244a4d746af82e1004a35bc22b93950eda120c6b881b71ab6057c6b24157a6ba357c0128d6f08ae418c64e922505c209243eb87f50a6e4e540ab8d750eda120c6b88cc31ab605546ab81c51ae61e4c36386a88a6f4d746af80251ade115c91282e120c632749ca8009000a0f5c0a783650005115e313845687af00946b783d708af055c6ba43d788ae48949ae8d5f1aae00946b782e1272a13ec1eb85811ae621647f74457a44a4d746af82e120c632749ca805b08ae35d431384fb11fa11be31e8e8c88af00940ab8d6e804b115c912935d1abe0b848318c9d272a00149b38025090213b46ba846f1ac2022417d80e900ca355c287883f0a6d11be2378d668c771b54810453780b614da237d35d1abe07f404084ed20c63274240922505c24e5402d846f0a6f20a429b446fa0c63274240922526ba357c170939508de417229bc77921e911be0e18d5706ca496a187c2df061d0db6267853686cf1fbc35442f989024dd2177c515090e38ac40f83fb26ea1a6c3bc880f093909d60c68d5882c313b423c8fe4804b35ac6af80251aba05846ba9367272500961708061273e13a4004800526d635d428585111ada35cc04183fd0c8600943cc88292126415c3bc908f08d24e041b2836726c900960dd81c51ab6355c8318025193a4a94406878321e9058617083010a1635b42888d730c86020c9cf84e902c2327401e937d220a06ec6ad4207840e0dec12c426fa72a3eea134cd570386444a0d9c5fd0c4105ee833877921e5055e8548d631aca051c6ad93950d3214541408277193a357487987810fd64e3c6b34147822204a636b85050a750306201852a804b15dc9bd40118376478a006c11321790026618803306da35ac0948d59025604b400484e909f613e42798d751ae635b42d98671097500260948d590182355c9cc8117004a00ac002817b1ae609d400680091aea09bc28880e9002235bc8e291451ab6214c6b14011801a05ec6b980091aea09bc13482750182355c9cc81170022356c0db880680230db46b59373001235d40bd8d7320c632740608d572732017413a800d04d209bc2878794801300340bd8d73004a04a46ac81471ac645146b7836d1ad600246af862704d209d40608d57273200440db8d5b20c6055a0a3c36d1ad600246af862702f635cc006826904ea03046ab9399004a00ac00881b71ab6418c7228c9d26ce35ba006c2750012357c1b68d6b0182355c9cc814705de00346ba414781ce09d40048d5f06da35ac0608d57022e02fc9cf93951ade358c23782f705e6051c6ba8d610f62189c0d942ef84ea00246af80c11aae4e6408b82fb1ace35840e1836b22490036313800d1acd09d60048d5f02f635cc1b68d6b000a0bbc9cf939504d235bc6b180e708de0bdc17985d51aea358431388bd1e7209d2177c0c11aae143c6b3836d1ad603046ab80091abe01749cc836b05de0be46ba826f212642b4858863b08c621041b393651ab918ee9cc80091d12357a17cc0091abe0db46b593990c4e3a241b68d6b0012) (q (ReplayFast.packedGroup 6 0x2f491d836b1b9a3a540328351206a0d8c1af91fd068609347af90cb23aa096c6e18f471e4201040cd81fd00be1e7c1fb85f88f3f046c03f912b0ee509367be83631c2e02f491d836b1b9a3a5408d807f06a20b8c0df87370f3e370c020819b01e209347a3877d23a63c8417d805f1f3204ec3ce87a1229620a4749878902ee13ec7c9809b0b424e747c5436b86d60d8c115879e8d4b1d5c930875886d70d8c1158e171cb648ec1b58f5f23aa096c7a38f2104f709ec7be436b9c2e370c0208e5b24760d44352877d23a63c840718f7d06d61f7c74a819b023241bc3ec47df817a33741af46a59b86385c35280bd24760d447a387df03363a54956812b06bd1f7e15d80f11c2e010472d811921bd1e7e05e80510f3e02ca352ce171cb63b3405e923b06a20d8c3528dc300a21e7c11580b28d4b06dc08c8041033a03bc09d905b0fbe1e843c48099056e1a941ee47df8372046409d905b0f3a0f6c8388f5f0fbe096c790479f817a040c7668e17020234b401d81051ebe03ac91d835121a2396c6e68e950236065c0da879ea1a3040c7668e17020234b401d81051ebe03ac06881b71c2e04641a8835f19ba3a540cb879fa0b60f6c7be445b807603d472640bd86c609e41af834306c6065491d8e1706a234b402d803b0f3e396c08c813b0f3a1e8c3bf8e4d00e6116c05e80ed00b23d7c6e191d504b602147a38f2121a217e23cfd035234e40d491d91fd00ca385c74a811b00fe00ec02d835f06860d8c100819506a204ec3ce879f01da03dc6e18f5f00a2096c8ea80371e423d1c868c3f7240d1e7e70b83510076065474a811b0f3e04ea352c11901e2010409d879d0f4241c43c4809905763d1c3be86a51e4142f604082df212542c6089853a87e31d8c1f94389920a0e241f850a9854a4a6a841c70d0aa2154c2fc8360a0db1ef42b7430d89c60c3426e506b81621a547255069845e0de2107c2a30c16083a831c16d20bb16f43e68509194d408620b8f78a03b1c143aa4ff9881e191a7f8c58f0a92170c81b4fe58d321aaa7ddc0f1100d3ea62948f749f3f05bc7154f6983a206427acc08d26b13d2e65e908320e53d0e2e08db49e731aec7184efb8bd23bea795c5fb06f1395672a82d29df7105c1bc4ecf882e08441bc4ea58a1612ca746c48d0cf93a2602a861f1f3d399e110822d006d354e2a18d529c570f141db4e1d884a147c2ca85690bce06742664dff885633ea6efd2d725b10bb617682e91e15340668089b89bbb01d412c82fd2535374e0b6915e9b8b3f2c5534d9d8e2a44ba50fc549143d35de802850d0a561c1c3ae4a59829629624ffc60313fd359e7ee8d669aeb06d49554d73894e4d426b8c0ef25a124960718924849b06fc1264d6f89e649126b6c4bf270d1dd608987749ad713b46ff4d698d2a4822321c7610c85002608980089abb0e8439b439187224c2a6abc03925f9351e2bb8ff09a83065c9514d3f8d064a5269ec393256d1ab634186ac999b041c995404d80c6013265dc68323c12b8607d8dde9573174c6ce4a8d853242842714a7b8206397a539ce9f1bba3332120c103048111962d98464828b06f40a24a6980ba070c3cc4a5d80a61014269844e86db13fc1b64a4f8b663fe251fc2fb0cea24fa22bc4571a82120c23f847b1a7d115e22b8a3f091212146a34a3f9f52122c69e445788ae3eaa4e1d2371f1525ce2ef8ab90b4d164e5398d57149e35742c98a5d12e629a42128cba92e719642c98a4f14e6297454685230fe22b8453d4593949e25cc6ae8593147e196454685290bce3f140ea919f138532ee65d85629acf3f4408e49738cb225cc5278593147e2a3468a8d5d94e60eb46ae4cd58a521fc2547c587204d164e66a8a8f0e4e1d8c5398593151a0eac6ae8a4f0a8b14a436585450bbd35963868705241a16c41df4d63874e0da26b0c39111790c8e3b183229abf1c4c6bb4d5d8b0e16447a68a8e9ab705b42de4d598ed2253a6abd129151d352612882550d8933568948a72999717ec8194cc38e2648b265fc695129d32ee2a08a72996f105c8d24593996e164c5394cb78cb232dc54745938cb22a3c2c98a4e996f3bd4539445788ae3ec264ec693063a399a192c7690649067e09b819e98a71a44253843f09c91f3e03e805b01da3a923bac505272d087e0fb805f057e010c03e87cf043e1e1c3ba876f22920ce410e4c318ba21af470f4ba1812e0b1a4ffc6bb1c621a04344877c93973c2c1d88f18937b17ac8f2408f8e4e023a48cc9cb0bc122f61f8920c910b1b442ee83e283671a140d948319062165c4198589142521063b183ee907f105c45743b98d321b241dc48338b0e48aa418c83113d10ee61dc875c906316542c789fe905f26f42ce88848f1f011421a878f0135207e1258709258520664de859d075a2212405c79121a11fd67678b6d084e2e823f8c58f222109262fe824b0d2206cc45981ff00a20b3412443f18ec60fc41f792610ead1fbe0348f688fcb023415d8846881f103c80247db8e561d623ebc11b236d1f5602881ae8513020c14440d7819a035c0f947d3851e3f323ddc42709991ebe347894e8f2b0e3c81a476d881e11ca36dd17d06c11ac633f82d90a163c32355c687249d0ace01a82ad05660bec22e46a98c16092a33bc04501de06648e081768ce30e841b146458d120a9416c46438d5e) (ReplayFast.packedGroup 6 0x181e39581739e721aec2468172848f150c2f586070676091a303cab30e361086399858d154d0a465be8291155610845c386871e72123435d872d0a8605ce0b985a68b53297c0d54421971a1c6c68e873285232e3468e8fca82e30a4432c8170862b0c5446f8d3e85230a442104599919a0cec19a8aa30712290a293c33b0e3e1be2188c33b15650a461488b7d06222d92148c171052210ce5b7904710b22da2148c1710c9e0a442179243115e479a148c29102e22d9c5c6854308662e2424a8fcf1fb2170435a8b870e3617c487e888a88672e342a190df170e1ad42d486ac85232bcc57d8af115da10bc2cc924282e305c41488b5715d62d4c32891e2852319ac219829116ca181c4c84291886605c414885268b5719445b442919d22125482a86990522341a293c4330cd605c45b589ad115e19445c744338cd605c45b38b8916fa12542a18b8b0ebe3f642e0889d0fb62e1a0b8c17108432d845a991c50e3a2d521c4c01b0e5a0e220b8c66b11ba2d9457688d316d62db44678b67092a48945b4872b02e22c5482a86991c3e0a462e08fbd16c505c624a890d1dae4154210843305260a4434c869d0a4e05c42d581738b821d720b8c17102e64182293c52706161b42912c89d16d926464868b8091bb19ac9128991085e243446e8b9693232e245c68b8b16fa12542a18fcf02da05bc4c8859713c23c040ea808d0351489657b8e9115e5478e2a191e2a437006c45e4311970a0c445b852078d761cac8f2c7630ead237646e91e4a3f716bc3ae51e7972616345ba51e396b22d6c2f591990422460452183350df21c845aa51b990ee2dfe34c8f8e8cd72dfc8dc875f0e221d2c3358876a3732dfc7f391b916c22d4c8e2871b0e3e2d6c55186030d76095470651b996fe3f9c32d86030d76383412a91b916ca2e148fd8aa8a3731aec3018e0d04aa4cd42a186030d76383412a91b9085e475667f8562a3732e348fd8aaa96ff47548ec91b90ebe478c5bf8b5f13ce2d6c8f38b1316b24664108821907520d8c52151e796b23ca48cc869904220864340921b14852dfe8ec875f23c62dfc8ec91e7240e2db44f49225162a006c46a8727075222f2912d1d916d20c2462788af098a0b1c794821104321a64522868124370e8c385835ca40f10bc90388af13e248fc5265207a486161c8fec3a31e99479e39389ef1716479c58d90270b0e24e45b9439f8e4e0e7c45e51ed8d7a341a8f3c523189d478e388821ca3c322bc57a51d98c061aec34051d5a3721c443af929110ed4716399858d16a946e632d91958e561aec8128f38a1bf437c5b94b7f96fa2d945bf8607115d0b9e38882e6a2fb2bb48afcdfb15f51b562fe87130d561b547ee51318146138a79fc2a517da09a276ec01b030a3f1c2588edc9107220c2b840bb8176220c02881b29d674a2c7774e37a48204141974c4d96de274c5c649578cda1d6a337cc4d1d6619bc4ab4ce58e1e1e4600d879099bb42b44094cc1a6422dba567c6bb2519239600d8ace91c7119433c48e18d7e1d5a46fc6092575220635d891290d30c041f8459995de1634576421d8d121d2a067c2a1016201a420384111af501a600d88e480cf180c35d867b0e8e244a031cb69154a327c5764059886e10d48cc919d02660872014c0310542492a00dc029019e01641cf801b06c5016666e80290036033c033806319820a0c328831d00b2220443488df1e26238200dc0cf00520ea40148599246a17041088d0719ba016401488df1bca238c35780690035337632b802899b70fe421a4cc1874e033a47cc5c10d32387a478d18d023911a6276846891d70d8446dc70d0ae1235e349894e81c30f1479f8fc2819f033c1ca80e091a31a6c2c940e1819e016407083ad11d5232e34c8f288c7b02c431e48a786663392070cded01c1227e05f806e81c3227c0709129114d03861d680ce81bf15c4386835e819f23c4014ce3700b244a446b401b81c2037c06780290036237c2ce88d708a2234491a853b0b86278c2e088db1196341c29e86c491e3194432b86590ebe3d3438880df019e019c031805911c2237c2f5927905060cbc3098fd10b3a23e447888d080d301a40338ca98c061aec7064a7383de44c24a3c2ab078524be15283c08b9b153c2e640dd8e1e0eec9774065897222f2026c3a70e2a156c8ca917122be45f411890350e6e1c3438383430422161c2ce91b90bf201346bb8065019e037493f8163016633740ea91c511d6251c49785e70bc2186423c84870b96170c66d8cc114e632a28e2c7330e3a1c7c44f51b9805246e28e0c51f0fe146e68ca870722fa0e9c45e51878ba21f32820c3a7208145f61ce90351091457e8ca915d8e1a15ba729c2611ca5456e33c867f05f64bba8a4c48d1f7d45163968643023920b6260882ca27b20f423b90ba9a77021c69d51338b2e46c26cfc2b91b3d44ae2a48922a24b1a2c8ae45af8b5e14247b751199f9215c2848c06109f64242889c5570aaa00da882cae516a20f1458850d78082066c86b50df8b1a40f2868c6890d1e1d1c8d0872d053a4bec74b50cb84d2142c48a506f8bfa41a25dfcbbf17ea16245ee505b9642077c4ca4e959a82461c22d4dab8d12182c151867a92070a948a947df8a164a023cfc0891205151e06880e50a750dae29e854722b109362788daa83fb072c0a740bd9c2e))) (q (ReplayFast.packedGroup 6 0x2d4c51385990b820ea479a8f4c8b3316345b68b53144e22fc188458d87120c442c685c10b320ea47a685871196006c46692629197232c335c5c1051516665c5866b16b116362c6838906222414393833d204e161c5268b550b322a8c2a087250df2466c2f68b5b26022d72526ce6b08422de22c6c58d062122fe9368d06871322fc1c48b6d13af2d7c4f18b78919739ac5bc43898622232c2e0838916a620cc1454389917e0e245898d0b1cd62c5a1c4c33d062222fc46585c110660a2c5aa85e107120f6c85348cb9ba20c421c4d1c91cd6279c73585410ca20e245ad8e2f148522fe1888b6711032e2c5ac858d0b8219ae9ad8b728b1b2d645c58b7f1a0d0c4619e80710cd6273472e8b6f173222fc3b188810b8233fc5bd85e10a8207542b28563082e177c28a853d172e232c4fb828f207e1a6465883110b19232e356919f264522065cc890515660cec3b18b6f11961ab44fb8b7b0a821c948cd8b930b1a22045cb48cb8dfe1bec8ac85b71c3e275c5cb48bf97322dbc59188cb0b8233fc5bd85e10bbe36d480a81d50a2a265c20b81b10a7a467c0468b97117e27da465ca4d156633fc54989f70e5a232c3ae4a93949a2acc5bd8b6f233a405420b8a8f19820e345294a8fa33e442c9264a4d867638ac7e1816d050a16e440f8b7b0a7e2b045cb4a339bc62e5a214c72d0851275e34c848d20a92736148866b1cba2d844f18b7a8d6b2e348948b728cd7091c5b3433d867a19648be433da2fa1c9c579807115f20cf435a8aeb0cd628cc4a989d704323b0c30c8af7082e14f44598c311b95254e34a8da08cd71ad4575875f241235a4343866a8d6b1c9c5478421851639047c7433d95e62be48be8aed067a108435a838d14651ad63288aef15ea0d4e2a0919d23321c841a9919a88431c443af8a930d6a108451946b59d723f444eb442195ce1d7c6b48420867b2bcc8be8aed15d610bc32891e082e3148c7d7407182e21964038417182e201c43468761067a29345768b6713d24824293c49314890eae3838642867b2734038817112e60eac67f833d16ca2bb45b38b6f1316254c293935f12450eae34683ab200d149e49185c1207a1ad45568527171d27360b880710d1a1d845268b6716de27344f488f3241229124e6c17100e2293458a8973131633fc5b7903d1b6a27345b44aa58d6a2a944f88b8f0d3245da552c7610d6a1d543968aac949b05c4038868d0ec248248af833d149a1d3c89984931a3929364c7868d0ec2482439c8a4994a6124c4fb498f8e722e3219ed15f00e205c41cf8973067a2e145248d8b131d0cf667f833c92e71d847e886fb064218f444381ff11aa4be43ab48d58ec23f441d5c6fb0c850cf62a19243082e0cf40589075035e12346cd439f8d1a1d84904438b8c06497219ec33d1aa64bb219ec54314a625bc49185c1207a1ad45264173803623541cf4071867a05cc1c5807107562414682914704ce34f2038c3ab00e225ca4f6c687262925ce00d926291a7490c20b89728cd72bdc4eb83070ca22bd21c5c1710d1605ca19ec1730ebe1c440b8833d16da2d9c1c585ab948a3f444f48219233216aa1c5c1710ebe35a44f490db16290cf60b981710cd60cf434588d316fa2e0c58c8a4913da08647948ec30d322e04343838a91a7234c5c589f51377442452848d391a626ec54bc9db221228da4ddd0db0a8626ec19a865113e2466c39089ea91bf1a1c79c468b8ebe1c447e8433d87121a2c5be8b83163227b419e8aa90f2b0f148e4433d8ebe0cf41c7920906ba1a1c1088de517011a2e3af88df0d162c844fa87951562497c42a8b9493230cec73c468b8d160cec2a1875f24121a1c4c889db1393163458f49918676150c1e291c913e617b437c872513d51a2e3ca87110ebe2a5c86d868a91bf2e2c469cb1b21b627ba430c3c5205519ae3af871115e62be4573886114663f444eb8651043219aa430c3890843436c4eb4389845646020b9c17308422d9c5b78389148a3bb41c888f313d10e265b788d507123bb2214c01b1ac110860b98171048e457c2108b8511a6294c21489f7043221843959199172521863b188610ead237655790be90c308647619199172e1aec5c944298ec62e147e886fb10c210a48e7486182da05bc4cb80b110c1234e3b18b990a8623bc38b838915660cec7e889f70b1a2e5c42ac68724111b3693e8b7a8b1b17b47c686f90d322152210c01b02e61084473858d15621cb46b0458d9f9616345bc44218ec6108465886990d9a0c0486144219bda4b7c21045278bda149a356c7631fa11a2e7e889c88cd7466457a417382e60a4230acfc315490e2e7da8615050a17a433d429196de1cd438e8b6282e705cc1c58b7d170a2e046f68aa9052237943568a48871705c40b9917d048e39745cb8de504222c8c4698ab3121a105c335838b14a61a2c2b083568d17150c345856491a70cec1e28fc31c5647c4142816f13ee265c445c69501620b62378d30f0d991ab6108838a85234cdc79b86f0848f2e3468e873882e705cc6fd8b8482e7150c0b8829122fa1a1c123872d0d5a37ec0b98b928d5b45f4123854323320844823866b23361c845bd468b84220e2c5298219198227dc92690750c7a044c728466b866a0e2c52942478a861a1c123866b0d5a2c8c38f868b0e651ab67e182851bda4c5c5c9466b955a) (q (ReplayFast.packedGroup 6 0x2e64559879513ed2a3e122805904de153c2c38a510cb615442a9918301560c5444cd1830156161c4f3824f208a0a148ef8a8f035622640ae8282951f05b439c90c515f518be058918284df091432d80590ade161c547862f15461cac8cf81eb03ca09bc31e888b0b321b043ae462f80b2091432d87150ae21cac96a9081089e007c1a7862f0eb92a8e5478a978e7229265248afa952742e4031c06314a5296619782f70eb9091602c89ef00b215c454c83410686357433882311392091452c832701a202dc8c14a8f971a37b45554a59848a219c52b83270325294639c8a52949b1c243868ff8948b1c542b8870f082e17a43094a43a4a206aa031c21913ed016603192c500b128de5b990d916f9289e6b288fb0b6d10ce1d3806486530ca44ca41a59286063c1a687d080b3016403184b9074e3fa490d406380c619640d2843300c527d67fd8aaa834b069432c80628037006c88c479f80361e7a4f9c01b1a7527c600d911280cb006c03249ef8036420a352c01b0d49279e00d8e6693b7006c52c431b80360c6a405c01b1015228600d88a088df006c23746058036181231fc01b0c7d275e00d907e800f006c00349cd803646ba4e4c01b2561003600d800c848b006c12245c5803617124ddc01b269d26ce00d934c924f006c4934995803644b24c9c01b24ad260e00d930292df006c7584965803649a24a9c01b20f9246600d926e919b006c95e48cb8036498245fc01b1c49220600d8d2a90cf006c91148458036471a3f4c01b23751f2600d91ac8bf3006c2fc45ab803645922ccc01b222d108e00d91da862f006c18b4421803639f21a9c01b1c8903a600d80e8806f006c01b431580363f22188c6af054a0c420d2c06300b206941a98cff0ec210845bd88671ace1c0450783151b8910862cf8cff08423bd45298cc12339108600d868d0ec2359c38086fb1c42283c4d98c8f04fa0a042e281eb0a62029c08a4353834a0e7c03141a58d6a33fc0318353034a2dea1a9c5411cd206945b043158ec21cb473989111c6a1d5a188c3150ea906967ea903d02e321645ba406380b205c45b68b67162a06944c581df00c61c443af8881144e2d4c2d5875f03be33446b489e8834b2db402c81a50e221d7c6b391b916a5069602c806396de0ebc6f6904700c505c602c8171034a0c444c190310f910c460d28b2102e21d7c38880591ace2c4c6858420834b0c4445f81a5084626520d2c311117e05c43af884506a6077c44085150a46166409b819f1b0e46740b68b551066069404685e10ad215948fc85c1082e14fc73984df155212ac25184a70fd1166668485989103178c72086ca86a725bc328898d06a6264a422c311117e21148ce8b72862305c43af871100b2359c44089d702e21c4402c875f1ace220445f88cb023a0c4452189e704323ae47da8f3b15450c4621788af06221aec43b48cb917e05c438880590ebe359c44088cb23722d545218b5d0a8217b456d865106222a8c34d90d10de1232e0b887110ebe087245fc8bf02e1220638880590ebe359c44048bfa0620162435cf4106ef0844196c63d065a467a123c791122905c667f824702e233fc02c85411faa15946608abb14a505c667f8171048f1ce45bd41718a8205c402c824719fe3f545cc8b2310d6294c1bb811d172e243445ec417151d21ae2b18417151e27dc30ac21906123ae41608f3b15650dde19f837713ee0c24668836103aa08441c4cee503610dde1528cae82e3167c67f87390a66112c5cc8b61189a05c219ec90d172d0a4659191c913ed01c64578b9280b3016432c829100b2273430a868d00e20ddc19e886b132e383c529407180e201644e68615074a0cf43b0868d19fe091c1c48b7b0a821594991874a871322f47ea8b17131a3d0c1c448bd8ec235a4435cfd510cf26346c58a468c2b0cf44e680590ec21a344b99209048e39745244527a2522dda1d2c6af0d561c0c321438f8532191a1c4d03d1f962a92188cb5b13c62dd20b9c7172319016619e8311071201645b3838f12a627a40b98526871f01645b3838906220cf43af87111fa227a47ee8b6b071e3b0c522438f8ebe1c447e889e9051e2c541c78de504220d8a1c7c38f0c290a4e28a8fc480b3006c18880710712016439383a9012222f202cc38906221d7c19e8059074a2e2c82d886713ea0a4c7a685871231219e4ca8d690847294409b919d16f10e9602c838906221d7c03884231e9a161c1d28b1b10ce276c54b8651163a22bc1838417163e0dac58b853f0bd6466439082110df20cc41ae4867930635a43e4ca37026e467458b43a58622436c188805908463d341d2858712ca16660ef89188b1b04dc81c4423875a0c421d2c3890d160c4202cc389067a0c443af87111fa201645c58b2113ea26ec904838d0d0e2ac492f8b9485270e942c6405986221d7c38883891fa20cf4038859900b2276c54b8b17241246442a086870662272202cc311071201643af87111fa2436c4f5405986220cf41c4875f0e223f440388599075a3d342c385410aca158c02484231736105c25e85a10d963ca428a886b10ce14f44f98651207e4b344f8829310261f243fd80590ee116663af87111fa22c6c4f78309189e14545b9875f0e223f444f78589202a246420b81d50a7a06c45c4808d051e0b0a2c6c49314a10e2618883890b1a) (ReplayFast.packedGroup 6 0x49ca524c235044a00da519c0d301ce14e2297c5310a5e03a2512c0d501ca07ca4f7d17525b61f324c6c053036123c638a854f0e1d239e0b78fce91c70a8416a48df8ade221618a84450ae520661c9836e870744a453a434986920e0a3d7c6c30d8203a2392c14b006d1bbe3e4870e8ddb36044f746cd816206b21c7c38f1c611ad61a292f480c716748fe405980c6196402c43118baa1d620b9c6af0d06190c8a887070e06238c1df405980c64b1402c4171891a356a02cc17302e22e34031876100b20c445298ac513ee3ae4559872d1d2e190c34c8b971e7640fa188c6ed02e705c45c6806300b205cc5298afb158a2a4a0b9c17100c601643b08afb0f5e0e340b989f715660fcc51942ef8f5e0bba0b8c063208e05c2177c71511e105c6894817080e31d84188406380b201c4047806317320bbc6f68ab085df01c403188e70851018e02c8071009a1ad417786cd1566294c19983550ec617dc03146cd91de10a2177c07111be0e4c17745f7874e3c0a177c76319620bbc1f7426fa5f61d5a038c26f24562064137922b00e22e6436687351bda1c6c5588c9f172101c637786b500e21b3413780590bee1cb4524872514a6077c44290eb06020ee4108806307ca327c5cb90d124e11c9682387350e3a327c5ba45f78e4a43ac108821911be23bc4fb81df07c60c042fb874705aa0b6c2b785730542014c18a472594a637b451245f78e2a237c5598b7b14a63ae4392856f13ee14fc3a585f70d122e5a46fd2e10e691bbe36686eda0520162038c07114a11b36137922b103209bc915807104de01643768afb132e45e43668b848ddb1ad4137807100b2263446f87390e6a1bb437787190e3a184c577841719da077c8c78b710772248c2eb86ca94a3265c4c6d12913190cf60b7920e84df0164137859d196a2c8a137c0590b3a23cc02c833d04de161c524c73916f6077c4f08ce30bc233441f18e0116c217044fb83010d922e1434a854f22b2294219ec587149109be19e826e94a349c45cb4a4980e24bb2523c8770e4e1d7c97d80e31a092916189831f01d12656706865a87e72bec59183c515650b460698fec83df1cac35d875c83cf07bc0f38ff50f3e41da038c07107e6016438a87631ace01c41f980590e2a1d8c3a582d10d2e270425c876303da0fc408281ab23e605f42b889950e0a1af43ab4a37863a0fc24fad1790ade154c8c149eb93d627d426084bf1b7927d67c184c51b8127ae6e18f9309863e121f9c05900e20fcc293c7150ec61d2c30a87630e0a07b429381aa8c2b15c426d89c087e7016403882d10e2a1d8c3a581ed03621854382857100a6468c1f9461583da06ac3b1852703da06c43b18571208247ca293c7bd0eb1093e1278e0c85a301c402c87150ec61d2c0f681b105a20fca038c059048a01c219ec59d00b101c647988190a4e01c402c89eb0246047415889f5067a27dc5bd8b850a92170c2d3848d0c2a3ce45298b9324f245ca19ec0590e72161c19e85731eca45ca4facb8d16e628dc2c8816d1f9627d24f5c8f30a4e01646c0871513d6161c2b791790ae61c1438685530aa2420452b89cd089e05b41b08053146e06c40ea833d16c22dec94c8b849487170c2f149eb80e21ce45b08b7b13c20a2c0ea85c3243e2e12293c52711e72e6446fd12916f1206641d8b231dea2c5a293c05900e2360429380b122de06bc0c088190b0e15bc2b98551088a033c4f3888a9033467c0ea8739170a38045bd452780b201c46c087151032237c2c3856f0ae61c1438685530aa2105c840844f11e62734029816d0c8a28dc293898f96c22e145bd8917172d149e486852691bf1ce45b08b8512722dea40cc1851f8e461c4978ca6856312ac7e3407180b201c4122c75f103101c66c082b100e2170402c86b511be14fc2a785530f7a263c5c285a7091a09142c38573082e22bc30c890d1726018c5cb86891e7109161228afb066a2e64145835516c218bc031498f80b2153c2a985510e72161c2b9833d0c5e23ce4cc844e91bf17042b785710b0e105c39c8b9905162d8446f80630c31237e8cf80b10f2606bc232800e913312ac46f42b180b227bc02c80710b8215bc2c382b117320a2c5b08e430c3a1e564228a988563300402c426f8b0e263a122ca53148e406c77a4071848a016403886b5056215bc8bc85730aa609bc3178a49067b406c479859113d509be02c85510aa609ba158c2450d6a01c402c856f22f215cc2a98551067a09be2278053230501c6137824500b2161c4c780710562153c2a9833d8c5e1ce419e8a5285630914137872d0b0e01644c780711c8618743e48a4480e3161c0388a5105621ce419ec06321d50ac602c85510aa6153c8c180ab062a226432d4071952e01642b8841700e216dc2468739173220ac5b0407180b215c420b871500e20ac439c833c85631cb434486031e721c3c52e8349230501c639c807084df016413787050a9e154c8c185510cb60ac42b98a5d00a60c54227862f09b63ce43ca8a43049e4112521cfd70eb91e5613c827702d605a40f2814e85630164137854f0aa61e5431782450b0e196c38280a7015a296418a8a8f15461c1438a824f208a0a0c0ae8a4301c6039415886bb14992a8e108873914a63d045594a8f8e0a1c540af824f1486039413b8a4d208a1aec7eb47958b0e2a3c39c8afb1646)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2ca455e89fd24be2eca14ace77052908de5ed823716052e263868b8897032e043234cbb846606ca46cc56911b2158a65acaa90c120ace1598abe97a718245e94ca385ee0cba627c2791385300698e859b1a3d10562588414973705bc0d04b05973630045e84a2ba39a28aa4d6cde50c3226b458247958e1a0d0c3ca4a2b94562f6a618d199239a303217dc6870a9a0bec33c4c01884a10ac5d74b9b884e10ac5d14795a5b2022c2588794841b14a41064b6b83661a14433915a8bf348645b585f887c3077c1f04a9381ce2a4a19fc33f108a0acc5cd4bd38d0632ec33c4b6b80662daa5e6c0e301a20cba5d5c32f265111c623a922108e12e7e6f2919918192e7652d856497371c2c55f884487a30f4448f858912652dae25892d8957f12a42a64aa7885e2f7254bca97179d27fe5e6842517551fbe4e787ee909300cc228471f9a463ddc2408f70841b2e642918b60809b01341064681939e022c20288cc895b1a1c272447185322e7222bc29923ae32aa1cdcaa71a0508361cd836304f20832200c76923190fbe3448d90841b0e6c55b8abf0e3e4acc424900f108a0d041cd8471041a115c14183ef080207c40f484ad1bba196a256c25301d212b44ff43ef8ece0fba22bc20d157e1c7c807870b06860d041cd8471063a48f45e98b9f256621244228b6b00b2196c6008b9b08ae0a6431a868098032dac2cf4bd38366219c3d44b6b8e3e0c7455f839b08e2403c1a0923d06861c2c1068b6b0ca2195c5be8b9f138601625cfc44b10ce15325ced1d70d012e6e299877508b91c7e1cd8b9b0b3e1c7c2004b9b84e61d9c1cd83ee96ef14a45da909717b92a9e78e84811e410bee17d82ac873b112c4e1420d873a2ddc1ce820d194619642cf871f83d240d438f47319dc6368c15e8f0a8db7475c20a420da2e20f641a8820d04661b6a38fd26b02d11b6e38f86da881f18dc2074401873a345a106c39d17361004106873119fe2a9a5cdc233041a1c7e398871f0cb52e5628090b0972300ec01c800296ef09e41b14b6b8ece41045bb8fef0a0a341a4e1c9c316d637d46964b8f9f323e4c3308f46843f07dc10f9330971b1a444a74b8b8a66115a5c4c70b08292e1e385835e96fb43948eb8d0695ff2bfc1478a02959b195c02c4aa5921e26c211bc28f141108365be82370b3e33fc1ce872b154a3e5c1ce820d0a5223bc90d4aa58ec62b345bb420da44e1d8c2cf8cff073a2e645fa8bdd0a8225e4605820d154a3e5c5c1c51f176908de1ce859f19fe196c3b19227256a08347cb8b830a522bec5bd8b6f1726339c559420d873a14cc5bb8691046e039c27f8505041a3e547ce86611e912e0e6078ae517ea2f746738b1096ef42c470183f496d748c423c8d268db71b6c2c94b1f97b616245f946db963e013436d804d17062ddc2c48b6a970735e468746db873a2e1c5be8b8317b62fcc2a08b97182214a47cb85330d22158c20b86da970f2df42cf4b8396fa30245ed8b971b2e2fca5c0c70706bd2df63b3839d21820d8a525c6d311f2292a59dc42b1663158c3798612963f2d3c58f8657168d2c7e58f8063166210ac80b8b3a89774d4c45684430d223ba472580510036180405980d5020e12ec80c4b1d8a9e2c7420285bc96f318f444582f323dd2dc6246919296db18f4443924d001e07fc0448055080a2724034910d1c652d763968b5c96d30bf43ab46db84661b6a2c8cded0b212d9e20b84cc96c737b47dc873896bf0ee41f145918b221ce2450d3530886180411c801a90a3022404282d8846f08dc34a836110a21c2c6e74851846e21441b088a10e16353a0a4c68f011202140a482d696bb1d843ac4317a2020c5c98980e896b71c2c1a183410c4210fc223803696b336d46e98d1096af15246ea4b55882e45d2442c691115a110c9828a5511092c86221917491c700d419089e70d1e238a58ec54f240a1f3258dc21126a52c662918b9c962f11044224b13a49a219c0074b0597a62e7c66b8b6a95f31d849144aa78e3e2a9a505ca0b24be2c1257bc6ed0ae1264e2e0914e845308cc11443938726264a097c34d025d1fa607990d684531fa46c0822895eb154430e412182424b1a358c6b10cf50536053814c80bf017c864428980c20a22126c2e50499047e0df811e93271da44c94af381c6499a3f2c3010fc92bc607d92fe936712e44d94aef8d124d1a575caeb236126ee25c89ba92df12e44b74aed9116398c83a4aeb8b364772573c5971d5101361cd916700991fa66c087e8949b1c14526471f9aba1c7a54ec27d0c7927be16d82d906260ad2472c0e513dd1c7e325864f0e3d1cce38685530aa2239238fc38d0e661c7c39a4733871a1cc4399804d1cb9273e11883628e6701642cd8ae70e6509d6386861d04e91cce399871d153a46144e74ae79c720162475cd81155210f406f45f98bf20d8a13ace43108908ee1d381ed04e908a64758571047608a2566c5030a0a244a55fc23122e11f6e3b187da8b23165c2c88abe8e3f1c7438f8ad09583074c3ac485f8b2e217a558c5a31d292ab60c48aab0b761c3497a4aab831216f2553c7330e362a9a554c36304622332553c71d0e3e2b32114c229062906960e881a4830f08cc338412f830e04ba552c69124112a8e0b69238952f10945d64a9381aa0cba547c0510361296645f81b094a302c40d746b98d72) (ReplayFast.packedGroup 6 0xe2c52b406380c619441c683a10e6e018c327804d012202f46ad81870756348c67f8b3b00b1024604883a100c6153c90c81870e6e45e48ba80d711d62a641b18d61170e0a5484092d70fde27240a785b702c6174445f82530d862e0206bc09122ea105c0268d5b07421cdc90c818701ae0bf413a835d042208aa06bc091074217e40314091871a356c1d08063009a02446ae8647030e0d8c10883ab19ce348a05ec0631ab6192c00288b081230e8439b809111d62a6457b89cf06862eac52b409187421cdc026806310b2356c05e8087010a033406c885d1192035c04840bd8742088c0c380591ab6018c42c8a9904ea374c29985290179088e39b80630c061aec7a2877d06be383439987ef0ae102461978d9480c708cc1d1923b071a013411986590e2e018c048875f1fba195c7e883a31e9a23ac2c3805916fa36041b1835f1552084413c8343148e4624253814f1712058c20b81d50c32088c6898b488447236c5e791851405024619f823300c619643938a471ae602441b082330cae1c5c111823113e21834422870e86c34604119433f84661d7c42a806284672aec6ae838d1ab6018c19f839f009a360411983a106c608445cf83aa846708cc3488b5b06c10e7e6ae8063067e0e8465a433f80c60e7c19f43e19b62139219fc3a10e6e0e8481a833e86832fe493e8bea867f19c41088063067e356c0c3804d0682105423883e12332303a1f0d199136a2b7c50e83c507c111c656e88f107551056586919916150cfe6ad8187009a19c4108833f06831d0c5a5433f90960cfc8cc89b0867f212c8cc8b0b15ba3e7c5fc40df804202ca031cabb1aba018c38b8e31071a19c411982111ab6018c02680df19fe261451583aa81bf19c411983a10422018c06f84171ab60134115c6190755018e38b85251aba018a114d19915bd018e03183a106be0d0438589cf030e08a46ad844b116211c41a0870b1b020cfc20a89188453018c1d0871706c6037c3768229044608ac118835f0d0238d45e9870722b61d1c4178d9100c70e8491d806282cb112c0b28058933f2f045eb846316dd26165828c4c91cb2f6c43fcbb313c62fca436cbeb233a2f42425cb0d136a2fec7cf8ade8feb2a9c5da4063874240d403141658a66270a031c165009a0e8439b806322ce0bf43fa86591e9a1d7c3938b7d00b2112c29985871b7a19c4108827304f226b4425887f13fe2a5c294886d1a422bfc184842513f521fe43f88db8ac615045f38a0b159521fe5e78b1919c6267a425c985165a387459343ab87562d2a421cd0b18111fd61d0816500c6459c17e8d5b0e6e01345b58ca31bf60d8c10883ab085e30c21d5c3ab15b90bf62a788e522e9018e0b2804d07421cdc6ad82fd0cb2195403187f51bc637ec52d89d323a91fd65d78c09161626c45fc833d17d51e560ef83118b863e8a17ec165009a0e8439b8d5b00c6061c3ca8f4d0ebe1c9c5be8ff30896016429983110b0e21dc34c87f51096313c39b804d06ba0d045c482fd00ee21123cacde31ba637ec6ef8ca31c4a0eac21788af161a3e7c5fd43ab98122c2c92f8a1880c7059402683a10e6e356c0318de310fe0eac6e28b9a875708cc75a8b1711b505961d0903507421e540b280590756112c32c85331c5d1fd642189f90fea2cec4578bd493f32cec79486cb145227e2421c6d3175a39c44d747958742210c1b1835f04621e525bbc28b18152dae5a58b29167a278c59a48439ab60eac0b283a1009a1cdc6c58b9b06c6084430c9199108522c6225805919fe167c2998b7682cb0eac1d08737009a1c5c32b82330bfa19543428cbb1d6a3d84809870d0e0e167c5b58d0f179a09fc087816487570e841af83ab00c622c432d4b9b975e2c2c4d88bf91432025c5cd4e358e12182422785709c6719fc33c86bf23a522c665d9349162e3ad243fc95d10ba22dc43f8909116224f2718c6570cb21d7c7c84e2f96fa313c338431181a203541884dc59b8a0162712ca9515ba275456b921515c537ee5648bdb1412497c5814df596d2096269fc7031a7d378e4c38b29167a2ba45a1833d169d377e4b689b7136a0c1c4d84ddd878a27626e9cc11176a2fd44dc8bff067a2c426e2cca311ee335c2f68c0c9b8328844868a189b7b3f5c3ab4d9b8e061d3433c433f9b020cfa6c8c2290cb519b633687569b172d2c5a68b29137a2cd26bcc08321c135862e992029a7b1af433c4bd3889e4b5c4338bd2882b27c420a42b38f220acc01b48bb9a7a22ea405c0370962202a6adc3a1206a2d8a6a9c5eb0c5534f638492588c8f1cac35d86031e8a1df455486470816465265acd8119691df630186bb0e561df4812867a91e338ac69e8fc28bf3153c395860311e20d0c2fc438b80a62eaa002c6870e561aec00282990715255e4ab83bc8a4b1d848c645178a4a145c8264d3d850a05b440f47bb8a3e1eea69dc0e3055e0ef2695c2851f99349e5cb8b61092a2e12691cbdb14122c0c564925f1669347e0738258994f329c1934d1d9e5227525bbcb77160a3eba472c8e51bbd343e920832e962f112458b48db91b60d72685cb0b051e2862684ca251c05341672884e491cb3c1c96788e5194d33060a7816296d737745b580770505328e6608afc975734148c142fd99462eac17e8282867f0d0c8c1833f1ee6341605b80d10325339e8e880589983)) (q (ReplayFast.packedGroup 6 0x1a142fe8f41042206cc20b86711725024650e8063151633a45d88cf515be303408e8b0d051e43140b68eb9180a195404881ab181e161c687c1d513c133a650e8ce919ea2b7c58b8d0b9d723012682cbfb226e2fc267ac955085133ce32a8c0499df35143324ce980c62a2a673c61f089533964be813715910c0e2d992ba850f1e2c27a808301de331c3cb81e304260a1c18182c0972315ac2284b7b810244e25bacb7516f633cc23f8cf496f712042418ee096eb3b64677848b1db508ee13f823a903309fc698862704ce340a11dc81904752dce2c38dd8951b4d2421443a3951a271a1c7c3a3071d2c5e38980cb8ec6032a479cacd11e52bb67fd91a1122206041d1838f05560a8408e4ae7845e04721d1c447036635fa1c7c691124e373c034424b8d2617f469982a503660e8c125838e915722ac5ba8ae7208e2dea573c8b30cae2dca459c60f00b122ae32580588473120439942278472089c01b4733972201ba06bcae701ad036606c8ba289f7189c27d90ce8ddf018404184f3212502468bc856f0ae6154c0484513810a022c27141ff83fe018c11e4249921a379420b821115d908a611483a515c908a61248229082e2b7425586871e7222bc56f422984921ccc4be8add09561a1c83a89d518a63ce411442498e261a1c124897d0dde144c8038aa08ddf08c42559075162d144e55d8699115610fc3778d1c84932b4c34384ab1e722b7c0318a3115761af40ca85130492153c7f18ac915660e1c2cf8d888e67018c2898a3115a614fc2a78d8d1591144e8ac84ab0d0e3ce456f8ce50ea2144c20b87331165339634384ab1e722b7c2898417157622ce4578adc8a274b0c8ac81d102da12ac34388ab0a2614f4459810701d2018c35f8a310cfa0a1415490c51529336e8b0870b04d10f0e38083c2997719843674cb5811a1322654c69b0de123ee2fe82a51a9e23ea629c21918a5328e36584770cc5314e0318a30989f03c485e4c4d81fe413440d82b7097a39da27cc80f0e7d05d683888030b0213e40ba83e8986300fc037883501ea3af25f6c1cd1ba10d0e35d83429093007c4244be7a0163fba5e9c05b00c234a25d6c77510ed2eae87291d70ea92e7e674839f1b252e6e288913e973300c400f823c97133c7427c8f248c5f00cc0588c530c5d186e30d859e970f1c246a683148ddf1c4c2fe8d4f0741186e39687130c361bba5c1c5c324152e06221916296d709e43104b5ba1ca462c239840d0b6d171e5c98a1d181e171c5d84b2797262fc45eb882717612c8620b8b19842206ca58bc6910bfa06cc2558e32960b162457fc5c311a52bde29784e295df14cc7d848d38a86234a565c44326a6295455fc2350035095642a874704a92aee2fe86aa955310fc22387c88ddf11242b584410ddd2a9e1668d7a953326dc09b8bda952f2f5c09b89b4951b282409b896c94b7341429948d9885623623c8c60903021e444f380ab0c891c9620b8724841f0d1c1074a59933215c2336c219261911de28a848d08ed095612a872d19520a64336402580a20092523c299151a139249bc72d126d11762a8845c841b08345c18b9884430d144a6402d805a00da107c221041d286e5d38463176118664868619115e164c10c8a1a8e4b1c944578a1c8e5f2fec5d891c117e11c9691f88af1515165e5c98427176110662cb8418876b0ae41da43818dc2138a1bfd32d19b5095e39787c906fe0e0412b87248db70a840134471815611c202bc07700ad12a613f82790c79015e057844500ad117621e845d09521b6a515cde50b2528a602784509417301c22849d383020f0a158c7150d0e153c15884ab1c864b0c8ac81830f221aac3a9915a84631a1c1188fdb13a508c60c282309407153c4fc49ff8d0e129428284dc93f70c5467249f98ba249924f8c0ff01ee34b24f6c45d237a0aac01b49d389563bba4e7c763063a0fd61d383f491e323c403449ad830a3b744cc917492330a9432280af11f71cdc4b748f1855625ba475c84b0b21238e2558f3e912f1d8444b48db88c63eaa464c2511d2e0bdc14148978d0647da42ac72d0d7609541a1484b912e4cda422c7630bed20be39c86810b360162192c3a706491fbe10c8ba08d87183c36140678e56019a016c02d11c51df630189ec8eb71d1c6cd47438e2a3f7239bc609157d079e28881e68243017409047359b022962399c7131fb9033e04480ce8cef06d433b466d9e7219b48ec471da20610a238dc2a515de0e3c011917517da1bb613490cb09651b0e21380588d634d546d846818c96191a338c84d1d961a6494146478e721cd438e871b0b362dd22fcc541228512ee8fd867887eb07b41fa4471803e460a20ac713245d0eae155888083d307a40f8836087470a9435843a189561aac12582a3006e27c42de9159025620521cfd0dd21390e3e57780530c8907f60e880e882d705ac0fe81688717123434c8caa86c7109480a40678c0627b4301870f00ce16bc8ec4361a6920cba1afc5050a061d6a1aec46511f50d0e301838e867f2ebc5fc8495181101c61528d3f00e10cbe35f86bd01d10bf63478316852b0a1413ac48d0f51094e35d87568467284c92f8b3c846312ac96185bb0e121d44355422b964212ea111ca13012e2e9a0c3c9b103be2d2a06cc589174d035e4d18589134d02f649291d280c72aec0314091a306) (q (ReplayFast.packedGroup 6 0x22fa014c69303ca07ac0738d39045e02c40d784e3111618f42cc84a3005227bc0c08b1281cf195c0cf84a901cd067e1178a9c81cf19549ab819f03d602c40ca8693056e0c440738b8114b6186c67f8d2e81cf2d8c32a9357033e079405884bd056e0c44445863d05e620dc133864b0122260c0738d31073e3722073d275073e039a188c0b10c3e089c924906a833f10fc2ff906881cf36fc3138da281972d8c5a78ae3078a2c3a048c091169a039c5868311136a032c5eb81df00c62a2c54b8d87033e2b7c0b68ffa819702445a68311136a0cb45fd80cb0b0e393c5f840cb865a2fec0738b0d06f205b40654379a2ba0efa196c091169a0cb438a8af9181e0c444da91790b0e34545c9432d86220cb40318a8b152e039c58683791b0e455c56f4379862226d450e832d17ae018c5458a971dbe30142b38b211a6d0cb60488b4d143a0cb41848c0f19e6018c5458e3b21d50cb60318a8b143a02445a68311136a0cb46028e3b1de10cb61968bb112aa1a442218a55157e0cb49a98bb0865b018c50e8091169a0c444da84bd174238ec60286550b8d0c460738b0d06f202445a68311181e2874184832d180a018c5458e3b09c20a144a04379865a30141bc84e91c463032274c4e901620de40738b0d054a1cdc322805512dd13a62748597181913a61888c0f1762148c1bc841701ce1cbc58643798622303c0738b0d09d22ec41bc85230b8a3034397c4cd1056023424a916d17f51716274859786f22ec41888c0f01ce2c344aa851704d21e4466d4517891a20aa274c0631516039c5869075091a13a460689190442145a274c09100c62a2c1968c0501ce2c345a68ed7050a468439744138bda09221bcc32d0b2e3012196c311181e202c5d885230b8a039c586832d023a13a41428c0d11da2fec0c2841306f22c7459348ed892a3e9477d8668901717140738b0d065a04740488b4d12aa018c5458aed0e5f21ac56f45c581ce2c341968ae689d3039c586832d023a018c54585c5111608448d084e88b8b2ec418880e7161a0cb408e8c0f181a32bc1de83c115161c2c1a2818515be2fec7a084951d9e20aa196c311181e02440738b0d169a34cc50e8309065a4a6c34c85c511da2ec22e2c32d25361a640738b0d1a6628741888c0f01222d3439b8f2d12de145469c432d850a02445a68311181e039c5868d33143a0cb45eb85c51e2e2ec22e2c091169a0c4460780e7161a34cc50e83090bfa40cc10882c0865b039c58686850b8a2ec4118832c8b8b0c4460780e7161a34cc50e80911e2e2d3228bc21109d33d0456f432d996e2fea188c7610622357c602431181ce2c340b98310862f22fc0d5431181ce2c341888a0f0ec20bbc5eb8955181a0474347832d0df60c8416285c501aa0c5c5c982111a350cb60738b0d0ec249ea188c0e7161a1d84380817324f5039e0488b4d00c62a2c18880e715be0f14102431181222d340738adf078a40ac4da40e780c62a2c0738335065a2ec40488b4d09d2303c1ab8a97136a077c18889e117f6161c8bc44e9865a2ec407389b510160adc0488b4d12a223f436381df205633b41e383c916ba170428b85e2865b024419680e7136a2d345ae85c117e22e4c2c78db4865b039c4da832d00c62a2c19a921717ae0bf6115865a81cf202c0318a8b01222d3407383772171039e0488b4d00c62a2c07382058e5e0f7a073c32d10160bf46068bb100c62a2c0488b4d181e33541e490b904221cb41d788fd0a46081406980e7146619843a384e91b4a075404685e307c63c0427a830b248e0e541288f208cc31d643ab85c10d32178c1ed86ce89d3018c545874709d1081617e8c0f1762148c196880b181a018c5458cd521720844396895504de1d1c67a80e9040a13a60d881ab011a05b478090c50cc20a14674420589d202445a683c900c62a2c85c8211065a1cb440583af11fa07542f183e30b820c0418592470eba0e5416a8505040a3c8267ac747014a4c946a84cd58e5a038c07286c5226a1d7217ec32d181a2ec4405806315161ae485c821124e62d7435b85c105fa174c6824a89a17208441ee908706020a1496447bd9c4e467a196c091169a0cb44da8cf5050a40ac1d88cd4865b2a24396875d0b8202445a68643181e202c0318a8b066a0ebc85c835704220cb45d885230516178c2c381d5035606c43de808d0ade13342b08bd695131cb43218c0f151233d4405869901222d340318a8b217208441968f8f176133d60318a8b066a26d4862816d02de2fec90b835717ae066c2a791750b7a4b0c20b848d09962ec2544c28519ea018c545921310161a240488a89169933d614286990e5a190c607880b0d120ec466a8ce99016018c54590b90422222c16a8bb1060223b266ac091169a202c0318a8b136a42e4676821106023952188c091169a077c5f883111725202e0318a8b1016301471d90b8996f2c145f8480b812228745a68655181e46145c9472f83aa2372392c29d05ad024642280908803062c40540918122100467940cba1b22fc2048c091136a287460780cb1762148c65b80cb172633a48ba872e819733a40658c0500c6303c392917517e22fec66a8b92819733a438a80ca81230244674cce9164d100650e8063151633d475c8ade812328740318a8b19ea2b7c6858715012210046078063151633a45d88cf515be) (ReplayFast.packedGroup 6 0x103c6594115800e3c940e38f188217001c79280dd820e03362ed8f208193041c79080071e4a01e6081861a800f1d340838f21019a3adc22780071e3601e46818c31007e1dec3c380c919920372064c0cd1d6e032474081971bf103260038f1b0e9a041c06680791a0630c43bc880f0192049479080d10256063c43985968203168439f4079819a3adc0808da3022a01e2064c0cd0192042c08081ac821706540038f1b019a3adc227874d020e3c84681803f076603768578da3020a12a478840c9832a001c78d8125019a3adc227870b0e0e1c343a681071e4203ac0698c6f0216340c02d8c31076642b46d18105019202940538f1101ba36b47858f1f09d642f2085c19500f3001c78d80cd1d6e113c0838f2101d6042c0808f111b4633243c587c509d1001e00380791a0505e67888eb71e320fb488a4115833a37e2003c0cd1d6e080471f81b700d6016c09281071e4203ac8598f1d09da04540828f1102f242b485e8f0b04160d1c041807f1e3e3a040958006868f3c6403580cd1d6e42cc78e8115020a3c440838f2109da016c578877907410806035805b019a3adc092874d020e3c8407580d1024e053c78c83471bf200ec859806f1e3a1de42768115020a001c7888f1f01062bc2066c7911e36033406a80d308463c4406884211b460424681874d020e3c8435384bd09823c7c20283031d02080440a8cb28403049406980cd056e0afc15d8ee31e16080402a85ab05591e4606a80d301a210846d181091a06041c79087911d020ecc40ac19b1bf11e4606880d301aa10846d181071e42131406684231e220424681874d081e47d22cbc5a10b2d103e092870b0e0e1c340698c6f056e0aec20745978e7e3c7a207c0dd1e150e8668181798e9a43da092c3a11e4604946d181030b2e3ada092c7911e3605e406680d5024a034c40a8eb708463c442078d0307423c8c3a681071e42355c8fa87790f060adc15f82bb101e20047718f0b1eba24fc793865d0cea35b478f479182f2033406a812501a6205475b84231e22103c68186a78e9a1e448fa4179819a035409280d3102a3adc2118f11081e340c3a681071e4212f426084c51e3e3c6c967865d02f23c9c27882e50d92355c3bc88230d4d05e625e8125020e3c842608f1f0b5e31bc0bc481587423c8c2cbc10709471774790440f87423c8c0838f2102120f4e2ee8eb68743103c78e84a31b460e841e98f1b00c2041c79084ed098a3c640848eb702163c4403e8af10f0a165a405c8b3086d0f4e1d0840f07a63c721d0c4a3081e3c74092811516e505e64948814822b368c68181070e9a07543de81150f121ee43e183011aae1de403e81071e4213b403080eb201616841d084c11e3e16cc7408199036a078c0bc928f1051128e3a681010206340c75b90f7081e3c743bc81031d6e041478881071e4213b4030874d1e320f6c57883ed117103260818eb7020a3c440808d03020e3c8478e84ed00c21d3407580d501a600fc6f8806f0c461de43c190ad101e200425186c70d923c9c3628f190cba06e40648d6d1e1619d478f44a3820e3c840818eb7020a3c4427680610e9a03ac87f8f1f08ca3a0403f84a2881f049406a8c6f081e4392092c0d518de049478e815708ea29347ff412581a2034c06a81071e423c942ed8eb70842368c0848d030072043c788874d10163c7c4108523024a3c9c17290f91e42131478d8f110f230adc15f82bb1dc63c2c02a87909043202c78f80d101a603540838f210bb63adc2108da30212340c0878f1109de20dc15b82bf05763b8c7858a3f127e3c9c32e82e50d92333c8288820906f034406980d5020e3c842ed8eb70842368c0848d030e9a47d2405c1071e42176c75b810f1e22034406980d50842368c0848d0309de1d341fe84c1101620b43c48785211e203c95285c30935202e0838f2109821d3406982b7057e0aec7718f0b127e197424e82df8eb6204a092c10f1e22042468181071e4213bc3a680d5097a13144058f1b1e16101425a865d024a1d6c3ee412585760b7c0308297235207d477189c90eb6313c0e081c51d02049471f480b897a13143ef84051e351ef63a6875a8f23187c0ff475ba15a355a3a6c1071e4203543a68f23090a11fc78d90851e391d363a681570e9a0354793875b210a3c6a3adc75b1e4a041c79084870c5f18bc681475b820e3c84278874d01d642cc14c8f1b1e3e121c04184bf1a060574085810102b23adc7888da31c7e165c172805d036e42523a6c1071e420e6c78e847907a63c6a39bd0e30e5f06dc32243d382163c4403081071e4213b40848eb70202368c03e83d309461e12322c1591c7d18be084861b8bb63ada1e9c04f0b2e130478f840507a637e22cbccbd04f23b8a1e9c44707a6187c7714107820e04346d18d030b2e42722e3c1ff1e15171624484831e36030478e459782223adc227877f0f8a044475b81071b46044c78880eb1bf20674274c1e309530f6c78c44a395e23c62227c1b91e31111e22784bd0743242c6fc43798e221d7c6b3432d88de0d4c0074311835e0a1471642f3830a24ba118c3c50f7907ae118811c815b02b422384e4833f00cc96b9175096504b65838bc11c1e29da073cd43152100a68cf80291a6618bc05881af039200a49a485fd1a9e1c4c7ee8d330742460c8d9812d0e1e1d343ad88a3094a)))) (q (q (ReplayFast.packedGroup 6 0x3c7c0838f231a06001c27f853509fe37e401d8007097a13442678da31e36122403783470ef206540ce819b0fda41c475b8e81255227cc67c8e3f05ba0f646e68f19075e071c1ea4239a1423c7204ecee3057e3c4400a8df900821b9c13f85331a0612f401cc0ed1cf500561b68f110472340c01c801500aa37e404e811b1d02046471f861f08be32cc15b82bb0b8d117e6818055010e3c84637839b0916100c7448f2308e6469c2b589da86db09cc00ac015047337e404e81191c7e3c840ac815107a63c8a00ac01508be340a00ac7911a0637e404e81191c7e046c74081cf002a00e479080f30082023400387310b3239343bc877b10061e1c8e18f1f06da141c2848f1d1e4a11a42ed85771d6e04060aa8f22813b00e404e8f211bf201040808f230472111c2628d03068e355c25e877b20b204f42ad844b0d02195c106455f880a34d47f344c59e4200e40808f23047237e402084c5097a157c09e879d229603442028df906064bac74085a10e9a3a7a2afc4c5097a00e40278239080a156c22644c59e4204047918239088e03cc6fc804101361e243d0813d0b1222aa223c47f07670a6478e423982023c8c79080f31bf2010478f84c101361e243d0813d0b2a00e46fc80411e423c8c78f84c10472340c027855b011a162472c8f1d0806426a11cc48b068d040679080f31bf201040808d0304723c7c7e091c284730404681809d1e4237e4020829907360ecc1a341018b0e00e420b8f211bf2057475b81591c7e040478e82391e3e027479080f30bb63c942328e81023e147c1d9c52311e5047e6fc80410136047c78c423981e60104260809b19721e2483d8cd90afe158a080c03902ba3adc79090b30f6d00e67908df900823c6c1d98cc91a061e243c287a120f6203c01c8479090a3c74791823902ae0a6409e813b1e4e3c7c2af8d6d0cbe05740ac8eb71c7e20e456d8cd880733c8478d8cc90f0a203c3c487a10766340c2628df90082023401c8f23047204ec2238f1d053222ac78f84df02ba1cfc4c485c303520404792444799921e243fd908f0f0a131403e806107f2058421b876b06eb08548cc42399bf20464322403999921e243d080f30ac2414c00a8038813b3c840798df90082111c791809d1e3612142b08cc900721e2400a8374813b111c7918f21013a100c32785d721da3c9204ec4471e461b1c79080f31bf201040468f1d08fe13b404e84bd09823c7c2028631060616bc9758e810ade168431b8d030f1608e231bc405009e1132318cf2101a23c8a223c631088e18dc78e47b99d6e1ede2ed8f248c6f3c8431b8f250bb61eb60ae8eb68c6f216487244478d8e3c846fc804109da111c78d84c508f20272223cf210c6237e40ae8eb702b238fc08c84471e3e130465c855b0cb2167a223cdf90c62056471f811902ba3adc0278041080a195422384510f12156c1ba46319e4237e40208d0307663c6c3188d57068e1de425e84c11e3e0a6478e86371e4a11949758e810b421e2a31bc5db02ea01e475b46319e42340c1d98f1b18de0e6c6c786370c621934201859f0ad635dc387436d800e0a641cd86e706d91e466818ee31d563c423c7c4cf0dc51e2e6fc819b02361de48a5874d02ed1dce6fc8e810336340c78d83b31e4213fc773474d837e3c6233bcdf91c7e0a1c33b84bd12161e1440790d91ade3c743d686a78c9e4bda33bce3f050e001c84591ab24ed0a1e0db8df9023201740ce80410106001c66c87ab20f640043c390590f86242c09e813b097a130c2ad8f1b009e11348d583f71e4a0a1c3b94145897a123426784d10d4e3c6c6d187890f0e01f4077907b028a3a049bb874c828b37e408d86771f7e0514322474d8e9a07442d98ec48eb7336471f474d9e3a01846fc80071e4a2e240dd83a121c6487416e8e3f039e275a371c4ff000e14d2277cdf9032e046c79184ef20a6340c2bc8f1a8d4f37e425e84d10c5f242c6d14597800e13fc6fc87b90eee165c78885991395165e0da85968c370bdc788859789463c622bcc405009e369a277cdf90bba3c8407a85d90fae3c9478d90b31fbe3c742d084831ae913a62d08fde895307542c38166894703ec893440f9a8e28b482943a18aee16043228f22807f00fc83c4385837a41c48a588290fb246fc1e78f1886ff3c9c1728f10868f355c0768384855b31bc371420b8d8e1b9c36b8f111e4e0b9483942018a2203a2092c5d71e4504562518f228203143423281d11e3e04042ea410b85c63c62084c0cd1e49041e2eb8f2081bb15e48528f2481a3175c79240459ad60114262837e81931b8c299409d81e6434c04d407982aa38fa01cc4c50f1d001e0038f250072037475b4039800e3c9409280d501a2034c210810f1b463c446fc80c90f7200e415b82bb081e3c2c74081c104160ab40cd811b1ff900e6064878901a2034c06a84211b460424681803900f2041c79080eb0f6e20b404e8f1b1e3e12f477c40c981a2034c06a84211b4604243de8d0280f3001c092870d0b4216e40838f21000e3c9406480791b45032609280c9032a04ac068818d07763c2c0408f1905da001c79281c7020e3c8431781071e42001c79284ef0e9a00e49c540c9820e3c840038f250e9a03246d1810b1d6e042468185d71e4604540aa8e3f068e4bc41008e80868f1d6c3dc4201821e3c440848d030e9a) (q (ReplayFast.packedGroup 6 0x3c741fe84f31e3602d423580bf00f203d407d8f110eea206203cc0bf0a06005c78f80451e3a13cc1fe8f1b00f21f043d5877b1bf201240308083000e01bc681872f21c60b740ac8e3f0232050c04a808501d2074478c8e81079642aa04ac007017e140c00b80950a6902fe00b8f1f008a3c7427983fd1e3601e440e877b016a11ac03081d501063c8461880fd097e43fc68187370d8e188c6fc8049002e3c7c16e86a11e4e1444362865d00b2183c7a840b5802e3c7c0228f1d07fa201403cc7c71bf2012400b8f1f000e01e479085030a6a12f440540798f8e12fc4054045a1ca19442869005081a42cc2b8859e802f0a6405a8da300f23adc6fc819d002a011478d8049002e1b8c25e81451a0621bc1a340b5876601e475b80b509a23c8425e8df9008a3c6c05f8e8100fe046c0da8197020e042400382dd1e320bc417682e31e4e3c4433a82cb01be0aba084c079017e06aa083c47909da0fe403080fd009220a484990610f3a1fdc847813b086e0dd40b040bf88ca02d42688f2100f21ee205ac3b3017e340c41e80b500f211940d540bf8dc63c840228f1b016a170403c8eb71bf2123441a87791006452c6b584651d02046c0da81971f7a05da05ac0791d6e1b8c0844079816a368c03c84ff09a23b9a03ccf210766005c05f807881a312f48ef40bf89da005c06880451e3602fc68188350ef241c485680f900b6001c1f48f2508ca11bc74082dd00fe06f484940d19bf2046403c40bf82ba005a05ac045002e057405a829910dd02d600b80451bf202d4740819b02ba340c78d8049068e12f43b940b580fa005c6fc81551c7e04642508f25038a02d44a982dd05323c745c48581100e03b407880b99a0602de13f8f10816b005c0aa8e3f09423c946fc8119008a3c6c79083b308f213b4028c3e90b021ecc40690fa808b005c6fc80451b460a6478e878f1e420054079819d03363adc740815d1a060e6c399877902aa38fc0ba84c4808b014c2698017080a113452e859d0c9619543718647041a3c8200bc0451b4602dc02580b9002e3c6c269855e802f02d40ca80b90816141c00b8e8100a23c940e08df9023601146d18f2320a61e748a581770b4202fc25940b5808a368c05b804b00a23c947918007016a02fe2688106817301146d180b7009601447928f231bf2001c78e8577017202d425e84d109a63c8478d8d6b265a4a7a05cc0511e4a3c8c78e8577016e37e400b8e81023606542078f1b0af23c8422388aa816f014479280451b4612340038c6f1a060aec18180f71e423c4427f84d10dc214e2028cdf9002e3a0408d80451b463c8c0038c6f016e134426984d51e423c6c02880b10172340c07c91b7032e3adc237900705a102e605b80451b46134c78d84d11e4212f47918df901723c7494f87f710064a9c2ee8e3f02a23ada05cc0b7008a368c02880b11bf23c8c2698f1b0ac2134479084850ae6005c740840b13163c6c7918f21090a12f403f8df9032e3adc0a88e3f00ba06f413f852b1e2209347934051808a368c05b84d30ae63c6c0038df9002e3a0408d84bd09a23c8402880b3032a3c8c82987a70ff24a7c1d940519bf23c8c2b08049090a012c0288d031dc620d43bd87c720b210ec495821913d102de2848df9002e3a0408d80451b463c8c00380d11e36045405c80b71cee06540118d0320a61f5c259879d017e168485141159bf2034478d80490a12005c740811b00fe01146d18f23000e0adc08a80230096014425986491a063b8c2d0865d00b612246ba8eb708de0b7414f8f0b03f20a5c3ee877107f20eca08ac0d11e3614246fc80171d02046c0228da31e46001c05a819520a61e748a5829b1d6e045425b85a102ee02fc0de91b71c7e0544681429b9bf23c8c00b8e810236414c3d085dd1e420db40e984a8822b19740ca8e81000e06ac237829f1e16447478c40d18b5e005c0228da30116001c8f98053080a4b3c72f856f0356114c23781cd065e228a00bc0451b46001c1f58f250b66074400b819510e6064400f8033025602cc4a68a4e802f03447908f23008a368c1f58f250a1216cc7868f1b090a37e42b0804903a2001c04580e9022a38fc08c90530f3a1e9c85a88030ff24a9c78e8fe7202212f421a801705363da40d383d28537197416e83af05520a6c7854115808a368c1f58f252542069c75b80d10229091e197824687d703440928f208607340c07c82ba81a301146d1848d000e31bc27f84d101a23c941818195107a02d44908d030576008c07b80f5096a3c4475b868907d633e2181c4e922f2001c0228da301a23c9426884ff1e4612346fc8303107a24846668d0305763c6c41780f70ac2268c7888da923d50c0e00380451b46034479283031e4513a600380451b4603447928f23253a0c0e0d385d91d6d0346268808b0b660744181850f0066008c3048193016e0cbc48a4045808a3adc22f8f2501a2011475b845f1e4a37e40ce80151e4612a40e9836d0f4213ba1b6c7c30b2d01167918df9008a340c07682991e3a120c6ab836d1d02066c3eb878b002a13a478d436d891a01141b684c589423c92068c4651d01011614c80451e3615e406840459e3a3c8c0a88e3f0afa37e40ea856108f611a402285e288d34aa48018d4681a33c8c6fc8f21002a066c74084a101a1117e2ec8f2286db340c07682bb9e46) (ReplayFast.packedGroup 6 0x1e0c6f8880f100235b439f90ff009f1a6c2d08ca11e4d00fe00391aa8027202440690010f06227c90e40019c7e0004005cf21097a31bc0644001897a37e408c80171e3e3c741fe806100123adc0418007098212fc6d18f1b00a629ec8f98241032a3a040de800b01f203fc6818f1102ba0b2c1678f231e163b8c2be800103f24232005c1bd1bf2046478e80091d6e005c78f800b0f5641ec83286ef02ee0b742d18f25039a10842888f2705ca0bac78882cb1e15002e0de85151bf2005c78f8f1d09e601840048eb7010648742be8f2302ba340c1cd803b00de0e143bc40098012002c0664011832a44f2005c00b013a00fc78d8009002e3c7c6fc80bf009e368c07784c312161e243c285c320f6004466c805b002638fa027c00b013a00fc00481bb002e3c7c6fc80b91e3a02d4377804f20f602da05cc0b90ab60344005404f813a37e401f8f1b009200240dd80171e3e02d4377908f215a013a05fc0b90ab6002c04e80171e3e00fc78d83fb1bf2012400484f50376037c6d180d11e3a02d437780bf211e42b4408849b084a013e03792a5009e340a068c00718de034206fc3fb0986242c824849a81a31ed40118501236a1d2c29d87650b3d02fe04e80171e3e002427a81bb0106018405a90e28173002c04e80171e3e00fc78d83fb1bf2012400484f50376020c00382ad0a6614ec25e85011e3a018405a909320f61fec21a80b790de05641d0875a816b03d407d80b8816719342cf400b80163c8a04ecf1905c60bc478887751e4d013e1d08008808b1b9c36b837e807f00246fc803f1c7e011466c90010efe013c22d8d02809f00fc71f8009008a013c00b8f1f000e0a1c6d184d71f6e14cc29a83210a0a0dfa027c009007e38fc0228df90232005c78f84f50376020c403885301ea02e2022c581047100fe00b8f1f001213d40dd80831bf200fc681803b01ea011474081cf21de012e043800705ba03a42828f2705e23c62022cd031bf2005c78f8ab1001100fe004815908bd004e0ac8d0280171764004c0171e3e00242798f1d09ee055c793400980263c9c0228f230012171468180bf1e3206e479281d5002e3c7c041800700163c6c0b381d321661e7c78e8f0b05da01843cc87eb04f209fc77188f51e21002e0098f27008a3c8c004847b02ae3c72004c0131e4e3c640dc80451e463c9400b8f1f010637e4003800b1a0600ec07a9079013a1dec3bf82e305da1e1c3e28f110f3e00240e88da30bba3a041658f21032e1f5c7db8f1a80173c6405f800b007e0b8c05b400b808a3c8c79280171e3e37e402e800b00c238fc78e804b1e4242cc78d8561097e037a025c0611e3a3c8c6fc90b30f6a3c6c7aa8561119d00fe79280131e4e144478c81b9002e3c7c0418df9000e438c3cc88290f0e1fac3df80091b460214025803f032a065c0598e81056e074407482f71b723c4201fc1b9002e3c7c04188290f7e128c05b4009837237e40ce80b5198e128c0f182b71e220f6400440139e3206e479280171e3e020c6fc869905e2004c78d803f1b460104077819d009e02748598f1d00c20ff48488e9310321efc2518f10813b016c068404f80263c6c0228f231e4a02746818483009d027601f8da31bf2067407780131e363c6417881b91e4a005c78f808321663c7403090e30f0e09e404e8cc681a3412c83c403f80263c6c0228f231e4a001c2ee8f210a061b92009cf1905e206e40228f23002e3c7c0418df9082e158401f8d030026018478e80d10ae6233a06fc0171e3e0fec6fc8049086a1fdc3fe880f0f46126c09e85a1032a065c7058e8081a3105c0684013802e3c7c04180451e463c640dc82f1007e340c20b801308f63c74068cf19008a3c8c79281d504fe15cc78883ed21ca0f6c32891248027005c78f8083008a3c8c78c81b905e200fc6818013017f03ec05b4013802e3c7c04181b905e200fc68183fb1bf21584024909321c63a4c3d087fb21321efc21a84bd0986368c025883d1cee065415b84a320a63c4400991df09fa3c2a01fc05b091203d4825803e80f3195402c404fa1663c72022cf25002e3c7c0228f1d00c213cc02780791e420e6c13f8f111e32005c78f80830a5202566628af10fc501e6792806b8a06001c156853a809f3c946fc800700f2013c681803b01ea01bc3bd878700d6140c29a84bd09ae18ba035cdf91e4a013c681803b01ea01bc3c188010ef2452c83890ad00f2005c78f80451e3a13cc03080831e4202d46d18053012a38fc08c81b7028620a403581d11d023c641e78776812b3c9403c80b51b46014c79080451e3a37e40278d03007603d403787790f06200485681d3089e01ae04280171e3e13cc1fe880308d60184041800710520b7408580e91e2214447938b7b0d423c2c068852c809f01e4003804f012a02d46d1806b032a397c05980590886330c3af859e80d7025405a8da31e4203f439780171e3e011478e84f300c2075404180bf1d02074403585111e4e02dc17286c9189901ae04280fd00d6005c78f83fd09e6018404180070baa03a42d082dd21c61e6c3cb8811101a1f1424d846b0c36148c40c8c4d1e2102fe0ac8df91c7e046400b8f1f09e601845578f1902f209c49a18f0a816b37e40ce8014812b001c03c81591c7e005c78f8df90a0614d425e84d71b4603bc0ce811f0ced01e600b8f1f008a))) (q (ReplayFast.packedGroup 6 0x1de43c0880f0fd6127c6408cc51925012e61e8c1718ae316462a803b05f2337424f402d8e2a334c157401f8d1a00b400f8aad0ec2357c6b481490642012c16d82d501520a743cf852f0dd5012e00f868d0ec21d2c6af8d6902922ab4024829d059a2bda024c7010779007e016868d0b66011400f874a808b1c041df401f8642007c253808b0d1a279c16d92cb015e0a8401b401f894e00c400f89b2805b011474186dd0b6e1bfc2aa8049015e00b2024caad0d1a138c1c087250a5d01164718063012500fe1148ad68057078494285e6804708bc1254017853a0f0200ac0b10622222a009c035004608f2008c0ab05ad002e42f8b1e80131a2469e4007a1d628aa000c00b002a3c840008013200a103423a80091e360044681800709123c8c29d85710165002e6fc80111a0600ec03980171e3e002c0048f1b07f637e40088d0300761dec3e3880a8017002c00ac0171e3e002478d83fb0022340c07c8487097e22cc919401380123c6c0088d030002005c78f85010a1a3c847928487106a22ac3bc85c309f10026000840321424014790850d1e4a04940008403200a14ac0048eb702aa00048508f21000214347928e3f038a004468180f91e4e016c00b8f1f0106004c856913b1e31004e0088d0301f224046fc4011802a3c8c00080110806002475b81511c7e03746fc8119002e3c7c0098f2109d6020c060827f1e4e3c4417280ff100e070c78c40119bf23c6c02480171e3e0fec0098f21097e00547918561090a10d43fe87a300123adc0158b5302a2137c71f81190022414a015c573002b00243d6401380123adc0ae80012142002475b801302a238fa009cf231e36000428080091d6e31bc13c8ee3002642246d140139bf2046402e80171e3e0fec02480091d6e020c00a80190ede1fac3d58012802b005c78f83fb098637e42b08049005610e408c80091d6e085409f879d002a1e92015cdf900123adc3ff87f7002b1fac8388013a5523c9410587928003002475b800102a2002475b80011e3a340c00984830201004e6fc803b0026005c78f91231e39004e0048eb70002072c78e80070026005479185771e4a07cc0158f211fee45e47a683d10852002475b81cb002e24d48d385bc80573c7400a8f230002002475b81511a06120c6fc803b039615d42bd80171e3e0ff4030808301f201bc2c487790ef6200c82c92e30056053c08b876b007e04fa015cf1d002a3c8c00080091d6e004c0a88d03090637e401d80f900de1de43bd8787101e15dc792809d1e36001c0e581f318de052c0158da314f6136c803402b80123adc00081cb1e3a005c78f8df90fd2130474092e71add00560048eb702aa0002009c0091d6e00040aa80130056007c00a816a8057004c78e80091d6e00040e58017002a24d40a791a70ade00ac0198117119a16f479185771e4a15d42bd8d03090637e401d80171e3e0ff403080091d6e020c0224015a2fe3c7479185771e4a004c68184831bf200ec0ca80091d6e001c0258da3002a0d1c2818ff7097a496429c86b906a5012e2b7903500123adc78e8f230aee3c942ba857b0026340c2418df90076005c78f83fd00c2020c0d38e810b7a046c022cff71e9a3c843a780f900de1de4401876b25c600fe2fa83370df1004e0048eb702a2000678e80091d6e38fc00980010afa05747914001802600046fc8e3f0232005c78f8f1d07fa13cc03080091d6e020c02292a5007e1eac40887871ade127432e804f1e4a168c740804b032a069c6d18041013603c404f876f1e220adc0fa828d216e3c2a025c0091d6e07240e28df90232005c78f84f301060574791846908fe3c6c790827f199a012c7888fbb1b45013e78e80171e3e0ff42798e3f00020114236803f0f56204424e85f11ade16843d887f30f0e41940048eb7000e0734027879f1e1601ac0288f19016a3a040c78f69003e00cc4b740b587b21a643f087230c5501ae0ca80b500d63a0205ac19500123adc6fc8087034e232c6d18f11008203c404d406b80123adc0e680070f3e3c2c6fc8119221e3c62027cf1d002e3c7c1fe84f31c7e0004022846d007e1eac408849d0be235bc3d887f3002637e408c806101063c9c351862504f23b8c023876f03f6013c2d28e8080a3002475b81cd000e07ca027c061002e3c7c0418df902320ff4023876f00123adc0e688111ade16840038f190386013c0f98df9008e41643c380091d6e06540d3813b1b46084c04f404f87b20f541d781ed032100fe71f803f1bf101166fc8809200200fe9938f18802738fc78e80171e3e37e4681803b007e011400992a4808b00fc6fc8d030076000471f8119002e3c7c78e83fd09e601840048eb701060e6c0a38f2700d63c940e283e9211a1eac3d981f51022203424e846d0cba218c351880701ee03b47888da3059642da01fc0511a06000471f80171e3e3c7427980091d6e1604792803f0736118c3c98ff70d8e16840a380451ade3c9c1b38816807f002475b81cd1bf200ec00b8f1f1e3a0ff4279803f1e4203e403787790f06200c407880125c635bc24e804f0a5900fe78e80091d6e005c78f8ff7007e168426b8d6f05be368a028cdf91a0600ec0008e3f0232005c78f8f1d09e6002475b8f1b10de0144792809d1e423fdc2d08d6f102642b4039409d80123adc0e680171e3e13cc41a80f90ef2) (q (ReplayFast.packedGroup 6 0xbb61d382ed26320da2176c3a706522102175c72b06850b9e18486c7041a1b4216fc7210bf10b764cb8a5319f62dba167c58f206d0b369a9859e8427166c2ca8bc8823f047c1668be4823f0b1408f8bbb042a22aa08fc11f07324a4a08fc8eb0122047c1228bba823f23ac048811f17de084c455411f91d602446d4811f141a0b348848be4859b195c162c82f01210aee15d882f16690aee162872d05762ccc3af8b15072e161c2a242c5859e2cb41628b3505ba0b3459780630d1628e478989dc85bb0b3459782cf165a2c5466b8b24859f0b1432b8b34859b194459a82c59bda2a6a15dc64f165e19648238b34855b110401242a995ae3d0453f429f8b3e2e2a14dc69109cd01f603e84fa852f01f4534412180fa048202fc07d00bd0a3603e9060850f01f4923427180fa2b82126c07d21c5006603e8018847b01f4827409f94262fd404f8beb00fa17f418483dd19a206e449688ab0da23ca429080fd0a361a641788ba721c64a6c6558abb0f0e0a142468be31f6a0b0c1088d7120663b445e0409f97ea284c66881d50612027c10c8389134d02fe2918f2d037a1a6410880be84733a8c0de4067a62e1d24033422983a23742105c6590415088e105865717ed082e1058245178e079c10ac5951675082e122875f0e4e079c1058107176d084e3af87270b2a1512105c1e710662cea0e7c245039e082c0f3806304262cac51d8a8313bd084e031821314ca28043288f131789073e0e7820b968201ec2c381e7048a2f1c2158be10ac5073e122820b039e079c5958d97166d073e122860f0722073c109c7271496079a105c72703ce018c5328a4b147508066768b4283ff025c6f041fd83fa44a45ef41fd8e72212c3e541fb9a5602420fac5e303aa07ae43486ce83cf2b345c2868100b1078e42387e5057a3baa0e9c7530cf1073e5e188eb17921d9c1d48651178a3c4c500919703aa01ec2c38d1316c9072e28181fc839305f40d540838fa6020a0e0c3351d0a06f629181b3082e20ac1c586ca836b0d6c7a58dda834f227404141a5a42640ca0cdd1990121062e18481799e664a6a0bbc9e105160f6c0bac5c11b321b3a041c64b012102065308977012e271a03fc687094a27fc33c407d905e018c33382e702ea231c03e8efd10b501f60c5807d127601fc86c893080fb062c03e88a90102244445a4081831605da03ec18b02f2062c03e887d0316020c04081a512b63b5c4a48029120e3e9c0cd41a5831623fc45a83331a660bcc4a4893b159e23f4391919b115e14fc2a184170ae22472038c8d500e101f60ba818b118e01f40408eb9201a25240cdc65512c1062e3af871103161d2a0bbc8ff02f105d60bb81751276018c333914d1c8e24720c5c0630ccd05e6031889282ef018c0ba889302ee23fc45a41778ec6018c6b2817710b60614777928922aa35841e087570f3e079c33a832282ef224c03f807d0cce253c0d1891c82eb018c3338da082931c242a9854f0aa205243768471006d03de07b917482d71b2c0b3cf050bbd05864cd81df165105460588a5b2499052e87382da829300d4344860b0291050e044814282930a8c0a14147806e16ac9844145884606b20a1c67b1d4a19fa09fc22f10a104f636d811c8277073410040d381a643a2092c47308ea00d468f411f80c629c208dc06301b9045e2f185df03aa161c0d88573011a2d9a06dc0db0c0a2e6a08ac2f710ed042e85f8197218d0426291866107b9041e2c78544816b1a2405a410387ba42e4180821125720b52080c173023903de2a78fc722aa061407684050c9224bc52b40eda2de07aa075c4071721037e45688a081bb0e0c54840d1834a3da2066c0890755032638284ba817f4a6c1428fb48173447c04840b796460c244fb40b591ee109c2f48670816734ac1de40afa4f2246204fc2191ea502764a19344812b34041f18b50812727546ee89e480e7088c4d3406f8ba2142c193406b91a22a42028c06f13a9013e382883f0ad9012e7ac81a080932e5c2318bf2808b018c529402d99ca28c2012c5ff0c41007e3b0801f03d600b43469209003e0114255804b0daa07fc009897b00490116016868d2412007c32a80130092013c5278044809f007c32a802d0d1a4824009894f004b1a34012897109b90126346920901260142012c68d12e20094272402d8caa00b4024804b8d1a12ac45d881f0d5219f420081890d6618fc297913080931a34016804b00924502025c02d23422d8c346804f0096138c26e8053082e144c00f86590c9e00b455c80591b1e367422885550b7a3bbc4fc8dc721760c6c2cf8cff00d637045ba871f07b63bfa037cc5315b901ae5a7890d1695012e32c804f005a007c29886e70dae07ac55c81f3009648642a792730a5e16f48d382ff04da09ac0b1404b8a2a264c02540519fb616da027c68d005a482404985b3078644ba025ccff0bbd00b601684ab0d1a012c022c0450e95012e2d9874b0e2e024a016c68d0e96022434686ff0e021bec555802d0096138a016c6ff15561bec3808089005a012e162852e805b1bfc77785bd0316007c85d80890d1a1b1c2d084bd061a137406980eb020a040c05186eb018200b432e82ab006e0fdc025804f00a2016c22d8c3f188a31046238c4309020b8c04184eb0372206a028cc29183a30846138c25010613ac0308094809f) (ReplayFast.packedGroup 6 0x1fe34285fd0e2646841558ffb03020d14507910300922bb44e6807f01d2029c52f82f1180e23c20b4c2f9148900662fa85f30dd200620a0c13b1ac501260f4818f0e4e1cb439587030e0a0c6c0a0816913f20d0c14f8233055e092402487270e56024434d83070da622aa183c7270e56229c04840498d8e02445f98c090d22167c5cb8b5b009214a490590171f62170420b853b1c0616e4310810d234e09dc0b14249855e08cc14f814102d20d0c18d87270e56024438c82491bde2fca124c7270e5602442f583330e3237a418385411426485c12489a6855f08cc0a0816906861c9c3958353012108ce0b487270df608cc88d8bdc846705040b48343031e1c9c1198bf31822405432a8c0908560162119c31b053e05040b487270e5602440c786fb0e0a0ccc438854117ea1d8400f8b07055e3f444448232855f269c157813716b22cf2157c6ad055e150432a856500b204dc55242af942622ac1918891055d0c8e21582af8caa2faa14fc14102d2168418d8727031e1cb4564803f0e4e1cac04885f10e5a2b4c2a08719055e4a248a18a9482d31c9c396816915922b4c55e8827156505a6393829f02d21cac5d1809116de335c32a8bd082d30a7c32a8169068e0d74393872b0122150418d8333064610bc4388bb286bb0d1c14f872b0e061abc341867923161c9c3958091031e167c2258059130a3eac66b8a1a868f1c9c0b4831b053e0ccc3958091031e1c0c1a386af0d0619e48c5859f089601644c288da868f1504048887118110a7e39388b10e4e1cac048829f17ba0d1c1a9cbdb1f522dba1a3c72b0e4e063c14f8ba317ba148c2cf899f08ae2bba14fc169053e0c8e0c79014860704ec1b4429f82d2150418d83330e4e1cac0488703082e0c8c4388bb306062d8422b829e8647105c0b4831b031e1c9c21283230366167c299820d04ee3e5a191c7270a820ccc395809110e22e5a0b4c1410e4e063c5e08ba702d2109445541698e4e2e9c395809102d22fd432a8beb19ae22aa0b4c727174e1c141458b7110550506393818f13a205040b48bc1174e3afc455416982821c9c0c7872d02d22b2455e836315650b7666b8ba882d31c64393872b01220c6c4e88de902821c9c0c7816917922f445d185c3051619545ee416982821c9c0b481e7104e2ea20b4c31b0666050439389d10e5602440c787190e06170c0b48baf05ba2ddc3578683229219e216ec3530df105a6393831b066605044e8872b0122063c38c81690df217c45d98363172d05a60a086550d0a170c393872b0122063c2cf8457068e2d8414588f282831c9c18d872b01221cb416e814106a605a44e88dd515a505a6393872b01220b740a083530636063c396832315922b5c2e18169173a0cd454a8ac919ca048c46941698e4e1cac04882dd02820d4c4e8816886a717ac2f88c0886470c6c39389d1066605a638c86f882831c9c16e89d1031e1c6438186910b3e0c8c5b788ab03ce170c2b184170b0a18840a0827904ee05a2191c7270e5602440c783530caa0c8a1a9c3531f522fca1a9cfa917b62e0c5fe432397ea3fc45ff42dd8e4e1cac048818f0d0e0b74191859f08ae19545fa8bff11e60d1e23187030b863efc24681d31f650c8e16e872713a20c6c39580910e5a0c8c5728bf510ea302a191c3230d0e1c9c4e8818f0e061abc02c8679091a0d1c4bc8bea868f3efc4bc8bf886471c9c395809117822f247f8805885bb1c9c4e8831b0e5602440c7872d0e320b7456483330646466c5e8432397822f242e186c70b3e2dbc4cf84570a523ecc5f38fb085bb1b1c39389d106361cac048872d0e320b745698de917d60c8c6aa89a686471c9c0148b17013e2cf216ec6870e4e063c19182dd15fe2fe216ec2dd0e4e1a1c58b8b0503ce0cee50a8337a30a2d0a16ec72706460b745fc81e7067641ba16ec7270e5602440c780630b86482c19b906f0052105c16e43378e4e38040ea8a37233e061a191cd9703ce1a1c582431b8e4e1cac048806314ee29b419180dd066e2a1c4f18a610636271c18385930d0e0d0c5828a7e86871c0c38286ab0ea6456218dc7270e5602440318a77150e278c530872d14621c6418d8695195207c42c9433780c61c9c5368a770e060cdc11786930c42294c19dc417202d0cde393832300c603744e38337147a290219bc72706461cac0488707066e1a14714433780c6271c2c9806b0be2199414283bd23d10c8e393806306461954543432380c61c9c536818f1676294a18dca35067615048cd4319a17238142b1431197e62a648ce403f807e2b8a157cad30b1a25f20f8c707129907a63968590831f1c9c67f40d98832036209dc43303d212e409d84290e0e0efc1d392c505da469c420835d0ba20c9c13f859f02d104ee0f881ed263201d43b1813b0e0e0ef41df8925031e00c42fb82ae827712e43b1920d0eae2bcc09d41e980f619446e883a90cb2195c29990e500b2023c0ae839c80eb481c1d3807503d2196403d808f0a66057402c8b7d073907a603a81e8861b2c2c10c8a3483d31d8c32d86af0d061e341af8ee680eb20bc32a8a8d0cae02440f48533041a4a6c6558f9900ea462c00086271f15078e42381e31b3e36ca181c68516d50be63ac85110ead0bde84f884100ca0da418c8707263215741de42f19ece0f8211dc23b07e906262e981891ce9))))) (q (q (q (ReplayFast.packedGroup 6 0x5c05b804500c201343898711018230a460d80ff05c203c461180f90506306432d81f70c464cc410f9057182636bc61284ed08fe30ac0ad8c21052e305207cc0c1265d03c6060932f00c203046148479184a1c4c388865b0c6a30bc2788623090a30ac05b80ff008a306c02682831832056c1438c15036e057c60b40c180c203040788277191903c6389871100c2196c311804518ea013499c80b701f23192060c0b7008a1c4c38a8487090203c46388c73089636bc74480c1097a30d462d8c7905ca1b247a540f18902121c078827719121c547448c8a81e302dc170848b090e0114030804d0e261c44141865b02a603c46308c671b5e0304859815b186631ac6348c4909e207143e741538c46013499c80f982f64cca05bc04500c2013438987110e2a320c60e8c6d267202dc3bc906701f2121c2408c7d18fe3a24060865b18ba321c96940f9809a30fc41780f90e221c5c38a8061009a30740228c6d26724c7c6428c7b02b60e9c625920110ae0f7207cc061009a320c60e804518da4ce40268c7b032a00ec07c8c4b10ae4c7c642815f18a20f7497440f9809a056c0a98c850bba314205bd0f5009a20d463e87130e2a1d24240844b18fe36bc523404581f202dc030863904d60112078d34118c901160228016816f09ac60f40618bca05dc07c8623016e01343898715002e06440308c2b190a326423e8c970896135c61d8c8f043e09ac63b4061802e01343898715034a30746108c2505c6018423d8c230896133c26b84bd184e304c279804301e20afc75381b9038e305c3c98c2c834b005c02687130e2a12242418c9518fe112c26b84bd18720afc1cf41919832318c2418c6682ef03e437d87450c6a1d5a07cc7130e22196a05bc27701f2322460f87130e2a1c5c6738971097a02dc00982b7073d03e660f87110e2a005c244859f191d02de64484d7186d0136139804d01f21b9c5ca404d809a09f4646404d84fe005c389871104fa099c05b804d0cb503e637387750df9037e4178984816f188c60f800118be03e424090f319161de431a90671f0e324204ec4bd1215016608781f2809b09f438987150e92307c3738c8d002e121c2408c891916112c8c58daf09c5011664684811915005e56680590d02011402c809d16c201e44798017164602dc349804d15f642e4081821107e61cb410681c102ee161c06f917919fd037e5cb8b6100f223cc5c28d271f4a227420b8f2b0121013603c88f3009a265c05b809d1a662e5c06f804d132e02dc6998079013a06140c4820d19fe3cf42f34189830a153c82e40df9a4e069a05bc9f7013a005c591807905ce23ca04ec07911e601344cb8017164623bc04e8afb00b200a44fb80b719a207540d881ab243e02340c0900d058e0a141088027071d027602c864b009a265c02c802913ee01e447980171646024406f8b972172084404e8cd0803740cc2218235044a006a06fc04d132e016401489f700f21f4c479409d802e0ebc04e83f30e5a01344cb8059005227dc348871300f223cc59188ef0bfa06cc8198aa916de1c3c7e2853f0bba0c6204ec01700f223cc026899700b200a4148404d80f2005c4798b231e6227dc04e8b9700b201347078b6f01be062204ec059009a0cd40ca8017164601e4479865d242e2dbc1158b611e12161c8bc898e809b01e44798afb009a2acc0c889f7044246845cb8285013a3f34048409d80f223cc0ca8afb00b20134559819113ee3fec39691a104422e5c04e82a1050a0d144778e19170e2dbc09b8cee813b1c4c34c869b0eba02442fd809c832301e400b8b231e6223ca026c079002e23cc591804d1e6227da026c05906661a4c00b8b2300f223cc0ef835504220f8c1258301172e192c0fd82d4802f01345298017132e06445b78137218e361c1798afa832301640268a5300f223cc18d81910a9e2a348b58ab304722d820c8c31b0bfa0c1c57d804d14a6069400b8997054627dc5b08097063602ec1838afb170a05bc03c83a71b0a064496e820d1b850c6e1838afb002e265c5cb822b16c20c6c5c2833d11550c6e5cb804d14a60c1c57d82a313ee153c8319238860f01e447982a313ee01345298017132e016438e8ab31e8208449a98b61041a3cbc8d2823916aa349a151c41500b106260e08b60802f016403c88f3009a294c00b82a3172d005e0c48afb0cba04740148693060e062457d865d023a01e400b8a26860f19740c48afb170a349c72384310a862dba0c4c07911e606244fb8059060e020c5cb4307809a294c02c807911e60a8e5468ab304722c5c5b04189809a294c03c88f311de0c7485c818904222e5c00a83ef1fc22d84106808d01560a8c0de84cd082e006c4c2418980f223cc02c864b03f6327200bc07906361c3447785c1060e0614777801714e614240c480e8863701e42e08fa1060f01345298997060e04dc9918b6f22f2161c2ef86ad04190c1e0268a531b0e0bce38e8ab2855f20bc5e882af0cb22f3a157c82f17a21d7c024917b0b0e01644178bd10ebe01242a2429f8ece1c9c03d85870cae151402c4249848e20bc5ed82490cb22f62124c82f17b61d7c3078049177a041c02c42478c1e085402c42338112022c2a641e98696251a0c7c92f054a1a240f482d9045a240c18f8087031d07a604280a5015624bc0c7c18102fa091a038c2f300e1) (ReplayFast.packedGroup 6 0x28645d78b4b078a2b7439683af0eae1a6405c8323181502e632188591812210c05c43238612042218dca190092302c4a5830713620c645a582a799a207546058a1916960bcc58582a70356125c05a4319874e486a183cbd100c62a1c17bc13710d90bce080811c85e303e409d888c85cf018c543871d15ba1d8c11289b105ce1d0c6aa8bd085cf1d8c112894b074e0bb403282b394060bda0fcc063150e431c09c81330a822d2c19a8945056628648cf81ab175e05b4145820506aa158c86285c9078e07e420f828c85672d2c153c1ab056e018c1d78a87129605b40c19239218a302414282e7175e301c35482b28393018c5434101831e28640808b4b039202d413e8c0b030a0a9a0e4c18f143204045a58beb03921d8460585c3205a213c66841c9820208b45d7817318162d2c8e48beb0a4624e433085871bfa3002080c2b70392040460541c985e2072405a42f18ec608b45d789ad0cde0ba6600866a83931d8c5f581c90e0e01241df894f02da21944ab41c98ec608b403a83f112960be40e4832885cf148c32e90b9218a431c85f804705d219843a38f0f050a0af479684c90d323a32171d129030e278216ac445110109164e28137140d085600b82e316720b5410a824505750b8e32b82d485bb42e4108801485ab20bc59e4045808a0bc2154c0450d610a8e02289fa852f011431d4291808a472a10ec04504390a1e022900884fb01142924277808a1db2139c04515f109ae0228b7881a30114068424d808a1ab2116c0451fb908960228d66844701144e6421f808a16d2109c04525a9082e02290f0841301143e84203808a36da100c04507cd07f6022820883f7011437041e7808a3d9a0e7c045200d071e0228202836b01143a54167808a1c3a0a5c977146a49f453b4129981628bc6f24107948e14046e5401b888622b44af801a813b1e1c04e40ff9386005a05ac0ff041602d207fc0b501fe196411140ff83ce02d43af87270cae041c5ef40b5905e02d205ec787049902d609481e702ce02f45fc8bff02962ea421380ff121a02d45fe4167842203fc347832105b602340a58ba9017a1eec5fc412982ce018c53f90b9161203fc09480bd1bca2fe207fc06314fe02f407f8bf8825308845fe40bd817a1a4c0a58ba902522ff42fe906f0caa005c20b867117fd04a609480bd0c96024411786930d36064688f828510f20b5205ec06314fe285405e8b090caa2ffc0a58ba9010607045fe40bd8296050405e811d142a19545ff8b43029602fc5d4416795ae3d040318a7e8297011449e80bd03ce059c0da911b03222ffc3a38529038e285405886d1060218f4443814b045a033c30e8880838f01140f381b522362ffc0c88763066d06d60da81a517fd06d6022806314fe2c2405e81b517f2071c50a86950d5a2d0c1188ad7002a08448cc8de5012221545fe41c7836a071c5fc41b583ce02f40148b170675059e0f381a517fe14a41098049179202f459d8bf900522c5c50a8b4302ce3cb20d2c0452235066e3e98090832301146b380bc82bf236400b41538856005a05ec0bd0cb2054a05ec153017a057c0e78b4282bf054c32a819100c629fc4d580bd02a61b1c5fc820120560b8c0af8bc9026e3a740da415f80c606445fc81a5161229fc0a9815f142a086415483451daa066a0afc76110b2079c65f815e838f018c8848a7e832306440fe41a580c606940e38a7e839f19540fe41c79cde079a0d2d0b902a620bc4d5819117f2086450a832103be0cd40f3864f012206945f1858f0e42071c5fe9107112d071e48681a7a042466a0d2c1a71791064632a815282ef17045ae415382a6088c4178bfe82a705dc05e81e71cde054c5a141778322079c0bb8e6f135505de0bb819183be079c2948191034a20cc2f341c58d0a2b2a0a9c1cf02a506e61de83c1066205b40258354834b34542c78be2832314a4686417ba30a005a0bbc20b0cae26a20a9c657167d03e60228fd0817b03e441780bd02a62ee45ff415383ce02f465886990da502f605e81e681ff442450a40bd905e03e405e8bf915ae018c53f8e610ec620bc07c80bd17f203fc65f8ba9084e335c4868091240e2ff207fc82f01f2018c53f89ab03222f22032c04900c902f607c882f02a62ea400b80bd088603fc3b180490426151205ec82f01f2192c04883a702a62ea407f882f01f210542948763017a01945c68048817b1b2c34c869b17fa06cc05e929a82a720bc07c8415142a26ac07f809703ce3c04246864b109a024434c869b19562ff207fc0f902a603fc5ff88eb17ed03fe07f817702f606920d3c2131bfd069607c8bc901f226ac0c8cd5515ad05ee0bb815301fe23ac56a89a91aaa2f0a0bbc82f02a603e45fc80f90ed2079c3278d9d02bf0b74048415b99ae01e20a9c0f9105e04a632a8bfe81ff018c07c8a7d14fe23ac32a8a7881f3005c031808f01f229945378d970cae29e207cc20b01f2195c5ef40f9841603e403d85870cae16344d440f9811e2f0c329829f178d03c65ae86b524e61adc00f85d4808b4c7c2f28044818304347f74045808a0a04647404d821a04a2022d31f018203e40788045009a1d143a481570dd503c607880f981f2179464c40f98e2a005c24084d91936011436b86fb0e8a1d5a078c6a70089030638887150b3e30aa05bc82f17b90186417933c808b)) (q (ReplayFast.packedGroup 6 0x26dc08484150b82288432a832718221234797822b176507d641780630b26002c0994109905e03b400b858f0caa410c60840f1855212d2076c82f00c6164c01580f1043203b451040f1905e00ac00a8b4f0016257412480ed01e22c3c1d382ed05660c0a078c0632172164a076c82f002a21145a74015905e0424417800b136e005407682731442195401580f11766025c3dd801682670c445ed40ed905e2b8c0768273021330444178bf3001626dc0ef80f7802e14a42c785e681db20bc03185931442032c41782f0819720bc1998ec7005500564178b0f00c6164c00580151532431a00ac00b002a08ac417800b002a19546088bf3136e2ecc784806f8b1e005a00ac82f00562c3c00589b704922fcc0378015182249f405a91790b0e024668a801680df20bc00589b703be2c3c8ff8ae2802b20bc00589b7005609240ef882f17e62c3c00589b716ba17042f0858722f244ac05a400b905e018c2c9800b161e0cd41a08b4f002a01bc174802b1d8e28844b98ac511c901be00a83410016032c32a882f002a0d045a780630b26002c587833500563b1c5448a20802b20bc00a8a2106822d3c031859300162c3c19a820506aa032c10c82e9005500564178341169e018c2c9800b161e0cd4102835500de032c1088bdb05d2005443f802a80df20bc5f98c1106822d3c031859300162c3c19a820506aa032c108872d002a2ecc29181170b82170c3ae80b500de329a005c82f01ee0474076800b05ce235c0248225176630442918091169e48343ab85c10d3207d2048c82f0016018c2c980ed016a03dc08e82e711ae2f6c2a180490d2608945d98c110a46256416a866115c6361c7a083df021204cc09c821103b60784180830505b6192c04680911e0237542fa848e801720bc07b8225176603b405a865505de00ac5ed842f0a86002c2b140f7905e03b405a811d0ec230441738029059d03b60c281ab105e04741398c1103aa03dc076800b13c22eca173c82f005620bc60882e7044a2ecc29180b505e62fcc2e1811685e720bc173822511c90b9e41780b5023a304403185930ec62d3c16a8ae310d60b3e5d982e7059d0ba6417872d05d20bc6510865502f63042174c82f005219545d98c110a460ba4936875c85d317042ef811700150b9e0b681af035602340ea8f010b464a5a16ac82f122202d47fd816d059f43645f94205905e081458740258d2210fc01242b1a21a02d2153c54f016909a61a28166843f02f404d414982ce432c1348f6f04d20a9410f41438a9e15443848689028605220fdd1750169044e31e869511160a84116924d022607ec0a8422d887a0b52101c48d03f316dc05a41c78f9a02d20bbc305251d05c621280168203164c4e38a350106037205cc58b002d00ae0bb8baf03f205c40ca802b016a2fac2a485c31fb230240808b0b01720cec44a41878b0e39c400b417182e2061c0bb8baf038e302c5f580790b1e39b20e3c171030e05dc5d78017038e27820fccbd1060e26c401580b502ee2ebc0cdc969002d05de0b8819b0056061c00b8177038f163c5f54177802e05dc6898c0a82ef05c45a5801f161647fc2f0817715b9066e05a8beb0b86080c04880170fe2193c2948c0a82e3018c543876303360b3c58581f902e226c4116884303da2abc862417183f20b3c5858063150e066c50c817118160c6c00b852917d649f42c780b50bbe153c2e09159038d07e60cd83d900c62a1c158833d136207e40cd83d905620cf44d882cf054e2c2a158c34113620b3c58582a705610b3e0cd82e702810a1e09d8a3683371d8c1788063150e2c2c19a8171050e00ac12689b10646066a143c0b50ec603e4143833f1c910ac61a089b105621af44a582cf05da2c2a167c063150e383c5e842b185620d044d842b182822c2c5d782a702e2302c02482e91c3d0a9e191817182e21a0c714864302e3193c1958325054e210c5858a1900c62a1c4a5809107262b745f58721181217c45ab9143132219a405a853f02e10a9e19282e702760f32101cbeb0a922fac167801683f30bdc5e8419ba42e2f42015c2f31616080c5a58063150e066c1a183c515ba2d740158a1905620c6c0e3cc0915461f32015c19b05e62c2c1018b4b06860f1456e8b5d18161cb48868063150e252c015854f064e0a9c5d780151c86129c0e380368057066c1798b0b04062d2c1a183c515ba2d74605872d07922fac0318a8717a2300485c8211002a00ac5d78d0f03f1066e0cd835304e6302a1a9c353175e17041538c0105150d4e0cd82f31616018c16e8a8683370bcc58582031696252c50c80b90562302442181a503350ac61798b0b0172252c1d282b10635066e605831b0a9e15c47218fc3087a2b740cd83478f923b521a1c063150e0bcc585820306850bce4a582f3030a3e841e0870d255e45546b085d101d202948b64203868e080c4e7831b1c8e153c30a4347939e02e4585818503da06aa1a1c205169502e605c83418ec608ea05cca19032a2d2c1a0838d150e0cd485c80b9076a0f721a0cb4b15ba018c54380e181c242e219ecb4b039e222434b433b9362161c4a583af097a45e42b7857313ea052420b808d067e132a19bc48d179620aa191cc0b175e0d04153c2a7091a0c9c8bc85c10b0e0a2a153cb55105502e65a583c515ba1cb44d88a1901721d841538c0a8173) (q (ReplayFast.packedGroup 6 0x10162d084b6832716840c940b58b7202d21f9c5bb01690fc62de80b4879f16fc05a4373895602d21b8c4af016905fe0bf80b486d712c405a43278ba602d2187c5d101690bbe2d980b484e716c405a4185830a02d2137c5550169087e2ab80b4838b4d240e241cb8c1211720e4c07104dd021e04381ca815b1a4405641899416112a064c23313d902be38480c8812702bc0c4809300e2037412681c903ea0cac3a78090839302bc8b78189816a01c410f40af815e002c1af8189016a1254121418985de09cc015835f00e203740c48061105506260e4872b061e1a648f2807106be0374057854f03120cac0fa8f091c7a20aa187c0af001609cc015905505df01c406e835f015e002c2468495016a0bbc3a7828706563c2475981f485df0d7c057800b092a02d4246807101ba3f1c19381f5050e0b062e0832b052f077c94b41c980e203741af80af00160724139c3d300e20374057800b1f52005a057c273015e1a6413ec35f00e23e3c06e4273959e0b1447d891924f200aa057cacf058a42a401580af06be078666b80168087010c06e821f016a07841bf874f0636405420b853d06d614543848fe50d95087e06e821f002d090e7df837e843f14a43f8837e83c322648ba82c5082e110c457802a8087037400582430d321a6c162872b23ca090c06e800b0d3e1a7415b83cf064a12f41cd832b06120b04161804323923cc466883c903c2087a121c0dd0da6005a10dc74f051508067e2833a83fb1d1c3498913039300ac162869b0c6506e61a883a503be0f8c18081b9050a0a940058fcd058a192c015903f00920ee20d2c48d113a0b120adc15b06a505ce6c3836682b70cfc09dcdf71ff503462c3820d0bcd02a664f82c4812701c40548093004226ea054c695094e4d2c21e832701523fbc7b54093a2ea11144d94081802e077c03181f5121e243476180ed082e01e409991750ae202d429f85c30b4e11dc3f840798676077c17940718cb2007e0d2801f0caa00ac031864f058a01c41af8f1306c501c632a802b0c9e056c162401f8c9e0b143b0865501f22b14015801f02b60da200fc0630ec203e400f86550056193c16289bd06be0bc42f582df06b9007e00f876105de012403c868f0caa01c4015875700161a6436c927080f3007c3b082ef034a193c162806300f219540158081137a0c6c1838eb9060902060b9835e80f3451400fc21b0126034400f813b03fa072404080788393196432a81c883fb018c32c835e8103018c09d821b0126034400f82730f761964040413b8caa09cc10d809301a2007c32c802b0276056c0b9c3631d720d9a09dc64f0cb20b12068c21b012605cc32c8655016a09cc03180d10c9e0b14005802b1bca005c0fe802b04323fc411540d18436024c55b80d102760fc436f820081a3086c049817304e6427c3b0801f1b3a0124068920c84370a5c93942139d921d0476d41fd86fe07d43ca832a83b7018c109845083af07f46fa40938cb2024c13e800a824315241bf409380c6195401580930c9e0b1400b8cd7034a0d7a049c07904e60fcc04986550056193c1628cf119ae0d8a049c0930caa00ac2498406812709cc049865500560c14444801715d637fc19d409384e6103c32a802b080a0cd40498ec7059d024e207840500c6195401582730c9e0b142f886c70196024c1798723066a0dc420181d721724c448ff8243043607840ed83731f860c3c09087e6880b018c1398404881f09cc031832505da0fce76183f2881b0cd419982e6881708541c188610701101e06582e686e30bb419a82cf01260dc2202c323064a081492f832a880708146c382ce81a303443ab440186be08641b143fb8a3e005a1fcc34d13a50fce32a802a87df0aec81580ec87d70f7c19543e98056037c48643e7a3320b120c1c18301690f86325802a87ab442401543d38c960b12080c82f0201072641781c8805720bc015414b905e052a094c82f025100fe417803e861b20bc1864083905e020a040c82f0101027e417809e805b20bc0164161905e0582028c82f00a1024e417809280e720bc039406b905e01aa04ac82f01290e8e41783a287a320bc67240e7905e039a096c82f02590f3e4179210879b20bc45843cb905e28ba1e1c82f1a850836417820c876b20bc3fa4237905e08da1d9c82f22090eae4178536874b20bc90043a1905e12621cec82f12110e6e417888e873320bc4524397905e21721c9c82f10f50e464178932871f20bc48f438d905e258a1c5c82f11850e264178bc0870b20bc5fa4383905e2b4a1c0c82f160d0dfe4178a7686eb20bc574436d905e2d421b4c82f17450d9e4178abc86c720bc4fe435f905e29821aec82f174d0d4e4178b28868720bc5da433f905e266a19ec82f13710cee417896c865720bc5204325905e28d2191c82f14610c6e4178a6c862320bc5504307905e2b22182c82f14110bde4178a2285e720bc4f242f1905e2bf2176c82f13b10ba64178b1085cf20bc54a42db905e2c0a16ac82f116d0b3e41789d4856720bc57242a9905e261a124c82f130108ae4178a12840b20bc4e341f5905e25da099c82f134d0426417897c81db20bc4d14015905e246a005c82f00c6164c0058133105e04245878015169e1d8c0768b8d028104264178bf3001626dc084927d0169042641781f517e6002c0768015169e) (ReplayFast.packedGroup 6 0x441d085ad02da0f02052c4dd0b5214ea00dc01b00e2196a022c011001a0e842d385c10b5a05b402292af01120474052870b0cf21af418b40a580220e846f385ac813f0acc06e83cb1e81021e04f837e80ff3efc10a40458022012400d807119ed006e006801100360e84303811c8037003408e80710c963ce4008837307990046008800d023a01c40318e4700364c5c79c864b091a003408e8069048600ac14280450432138403f83091e820aca03fceb906210116006848d023a01a47df822a8037003408e801100e20b14022807f059e0ccc391801b0056069c457401b85ee006c11c836280ff0114006811d1c8e0044038807f0056006c04382b3062202fc1b34087801a0474723804500e201fc01585fd010e3d04108801b055a18841068343082e112426380cd04e9021e0bd800d023a006c11c835280d336040c282a707e207a452c836b11010116031807106fe011432d8d81001a04740f483bf0e1a296403484410ae101160b690d903090046006807123424abc8818011023a0aac7fd81810e5a0d141518a0f008a386c23283d70cf1011635e832f01421cd2008c00d023a004470d80450e5a0d141048ffb0302061420381e70366098489040459ff605b40c2800d0022386c031811d008a1a640f7827d010e43641154087805601fe78982c4808b440c1a28a0f065e468433a92af0e5a01fc053804509c613944b281888023018c038800d0e3a06d47fd818523424abc142816d023a17043a8801100fe00ac8e78305057602dc7ab831a8023018c39680af239e09a4182831b0bfa0f52006c00d027a01c464f865a801b12e40068285053a02d416482cb019e0294008814700c6024c09e802b010e06141878144814b0034142829d016a0b2416580cf027a051c03180930e0e0efc0528184802300443ae40cf897204f40158147022601240678e650eb9033e0d8810f065902d600680db0c7a02d414e84b9028e19740678111065a073406a8640822304445b640cf8c7a02c434a82a109721b3454783bb00d2033c0228049045a15c2088c69505420a7425c8071022204fc0be898302a21d741168048827f0efc383875d03ca259205ac69505420a7425c8185077e1b343ea834d029a0cb405a40db801a0a140a38063012604f401580a5030a0efc386813e814b00ac14280878bda3b5c24a83671efe0d72008c13d0056051c2f68ed3001b12e409e802b028e0fe41e083bd02da05f40c28707001a221c01387472596004416b8211014a0904043875d0f5e0f9a043c0710b821d4404382ff01d2036c0c7408784ba097c7a740278eb2003e17c8640801b0ef438383c102fa12e4006874702d100361de8707078205f401383f90972003413182f504b60994522825911160b6436080ab04823d3c3ae400d80e20ef43858707078206140be84b9027a00ac0a38313148a0c7c043875d0f5e142c00682c5001e10ac6548342810f05b403885c1010e14245cd800f031f0b14215902d06b9051e0c7800a816b0ac405a826f028d04fe73f83f0827b34cc0d7813d027e08bc0c883451ce6468470d8a0f050a089c1628cf50f5d089e34c911f0015064632a81af1a66018c00580930052192c16285f108560d9c5ab835c827f1a4c09f413d9b02089c09e83d30caa1704699800b0322125444e82c1a07602da0c8cd330016195401483430d36064209ecd330892110409e8880844f34cc005842d092a00a432a8227011a08342644227885a34cc01482c10caa1044113442d805234cc00586550686064434d83d288231a4c1178d4a844f14cc4f541af830a089c187832709720f0414e80e9014a06ba113c18507e60ac405a808b0e121044113442b892a230434d81a4832300a432a86930686192c11781910589089e3498147044e266431043f3830a0fca213cde5001510960248756880b125400543c9859e025c1b343219b0e042218ecd8705650c2e0a990148583142420241a59f7e0e120d0c30106420c7404a416f854e15ba090c5030c8103c615381f880d7010410281f503be01c466880dc80c322bc162404183ea01c406e804106be03c4195806b1e120c2c0b7806102da02d2030c0f1065601c406e804106be07d4049832500c201ac784830b02de38ac0d08323011a1cb467681f906020dac3ae87df22a501ae03880dd00820d7c0fa80f10581018604981f500e20374020835f0b2601ac090806107d6086a090c093064a0484473406183ea01c406e80f1065601041af8f090b0e192c015816f03f2123441584170ada01820b7c2a70e9d01ae03880dd00820d7c162806b1f1d03c6020835f00e20374049876302de0f24153821d0b260fac48281f901e206921f5c2a70b820a2c2c3906d0ada4b3c1f840f18e56387c0fc86c101e10f261af807101ba012410d8b7f1c3d086e03880dd0b82086a1cdc6bd06e20c3c9d0416f808207d4049832502de1d8c1af821d0b26483c1bf4041849a07d4195837f008217040378db48083010403880dd065607d40ef830b016a0a9c3a784190bcd0c2e049814a808312f41268093064a01c406e81f502da0adc1cd832b1a22077c0d0804107d633b40bb83c906163a9c28e85e30b920dfa00bc519002d108e2448016883b107400b441f885a005a20dc41b002d10662948016882b118c00b440f8b2a005a203c5a10ab1)))) (q (q (ReplayFast.packedGroup 6 0x33c02840a5801602941d3817d829a05a401a807102b6053404a8071023905360b48035001201c41a1836303060cfa0a0c36d05520d4c79782f2815f0c3c0fc40a5872a0e9c011c063001205a401a80d5004602940578310814b05a401a806301aa00240388d8701ce0e8c1d28523029a080204ac0a5012a00240b4817d06760cfc0a08f17055105f601a8168814b02540b48071006a0cf204ac17d0012065403880d5012a06140c0818905e60d8c052822a83130c241a9821502e6290c86c802b032e494a0c0c181075506160048071068602ec20281a48303148c1848352812b05f4004819500e202540c0852303060eaa0c0c195001205f404a818100e6290c0cc90d8812b01c404a4181832a05f400480d50d9e1a640c0836303073cc41a9418180c6065403884c9091a125400580871956290c01587ef00f1035603180d482fb05040b44173819e1014797416985e200241768063064a01c4174852302d210341738355061a08e400583d30d363f3415c86ce82d301c4174852305aa10a47e2837482c30a9c1f581f882a3077c124400d9e820b3a004c009001a0bc4038800b05d2148c0a8800b0c9600ac361890c82a33dd4162400d850e0032054c071063901d66c38310801b01d4005800d00e202a40ad815102660854291818702de298c7d2415b867a0db40c3816f092a06920a8c0a900e2245c08ec2a702de15c42c38417041a131c24680cd8cd607e2054c071001a0d740b0820d00de179a03ac00d00c6002c038807523420a1406680e71f9a02a2066d1a1050a3fec0b6800d00c6024c024815b06ae054467786f50ace1a6433484c3097e1d740d180cc80eb00340318093001601d40118169091a04740068063012601c407381b9105605c40764169801a018c049807102d2039c0dc83d10a4603347a0821103f2024c199800d01da14fc438813301ae0b144f1901505c6105c795416980c6024c08ec089233a361c1c140899b0e0c1a03ac063012600340058075092a05140ad802280eb003403180931ec6008c03a86990cc63f4c37982851ed901d600680750b8201243ae407580e20b0423382bb052e03b2011c14502e5002600486890022018c0498089023900260048075146d002600482f100e20ba41ba83810a46170c86c8a43052e05b40ea81ab049100260388009004608bc17481bd05e10026344802b02d20bc4004817d10aa0b12004c02b02d20bc400482c502fb05f416d82a7179622ba0bec9e307010026344802b02d20bc403882e90d761cac3018f391b560024246817d05b610bc415417d80c60a9c0b3819f069d05a63448011023b018c1108093005643ac10883e50e360c040d0811d1b0e3c541b3411d9e2a0512004c371001102ae0d58d510362060c0bf8361015632ac6d5836b006d00d601a800d0239041e14c84dd020e14ca0a8c0ed1a220aea0a6c3511b0e3cc41d2414586d204dc19f413f88320bda05fc6bb0589010e0388219008502ee05d802b22120bda05dc0bf06da0bdc05d833d006a04fc174808d21720afc15e90c5156a0f8a05dc0bf06da0d0c17b8195012e02ec0a28281041a14cc65691a50846338a0a3c1ff016d05161a18097028d02fe1a182f7028a0cf404b80bf017605261d38147841a14cc6e140bf85ee00ac0a382e90e3a02fa0a3c2f7092600aa0a2c03505d20bdc0a2802b027e42e404682bd218a05b403a81a8828b00d4174849305ed04fe01a82e906860fec85c8b21099904f629f89bf054d048e1fd811682270db41d9902a822308141d7804281b70c6c3a781710ac500d601a868500210356035832a819f06f41088f2f052a3aba066c5c101ae177a057c109005a0f246ed40a58b860a5a044c1f101110286124813705b502262fe814911d2092a034c72d0f92059a033d0bf02da168c65a81a8806b0044031800d023a00d400e8067030a01a40d580890092028418788be81431d1c82f83f280cf0034066811d0d0600d40438067014207540378e0081431d1c00e81ab036205b40be8053014240b42b8832f0b824072033c00d019a011408e8683010e019c0ea8e8680cf38045218bbf0a46036201ac0a51c42003408e80110d0600d4301804500ce1cac1558167062a0f32052c00d023a00443a380350e0e094a01ac071006a36041a580a4806b003408e8e21014a00d447840a5801a033403182c5008a029401580cf062a02bc06a91991e2e100206ac61101b9033e031800d00560b142f58045019e0f2c1da8616819f0334162804500560294789832b1e2e0d7a066c045028102fe75c82b2810f021c10a40b580c60caa056cdd70589029e006868702390296006801102460d8c08e8685005601c41d5874705ee02941828049085e238405386bd0eaa08ac4188939061d029e8178734814b0034008812306c6047403883ab00d2045c2e1822a808b08943a38011801a04740088185008a0dc4044808b062d022695783c0808b06146be83f0803709bc1b583f08023006c006807100220474022848d014e1c2c33f81cf0cf20eec05a80890d7e1af405f80ad0b5610fc05240bf99fe0e8403881950a66083445f81ad1cee179c2ef85a31d1e337c74d806d07b6159415d40b580e219e435f8e371fd606a2053c1cf014e0efa057c2f31e260caa053c16d21b208540068071023a018c0434045808a) (q (ReplayFast.packedGroup 6 0xfe108821919a200ac0ea81ab036205b48629239050a002c02087a8806b01240119169004b10640b5402380e2018c00680dd008a0ba416e807100c6037485c807100c602dc024800d001208441e5802b072a2efc01185150bce177c0ea85c11a2e043429d85050eb9008e1c68d390046105c80a838480471a443258025072a188422c80ff124e09b41a4401186e6138a004c03500220024038800d00460db4159803f005608c41a8809e807f0acc1b6800d0052038417b4023801a0044004802305760c1c118830506123f0c75c8285046e05e40154023801200340088023007e0b74179403f8012008c18880cb00460044004803f0016014410881b3082e45a480a821480a3002485c8010807f029417987d3058a3b0c1f0402380120044206803f0a86020c011805124be21c4162864b005617b456d822a80a30b3c1478fb5056e1f4c1e980508107150c004800d097a065400580830732025c14290c5210e05b40df83c7013202941678309042e0b0c7e28f2901e6026c27880bc814b0b7400640999f6a29441674097801a42e4108888b059e062c0284083801a002c34383c51e823f0c6c381772392011c1428f0f262e02b201fc00900220034041803f078a0edc7a08fc31b0e0f741ef8d4121aa46a2041c0110012020c16283e1001200442f680230cda0b3c563822a804700340ca823100460e1c2a088bd0ac5020e00687d30be20b7c1158695005232a40154011801201c41ba82e905ce004420c86d080230034180830905da3a8c31e40098106002403183248013020c00880a70011020e031832b06460f141db816d1f860a14041800d0d9a221c0ea8e8a81070cac191807101ba0f148e4820480d346741c04023842a0e0c1188132803717f46a78373003619fc0118037043e04ac024816680cf42e4050835a8083134c0d94023887e2a9c012401b80360fc410f8036801b003400480230106018c0348067075e01c41af831b19d601040fa85410aca278c1d1802b019e0402006c0230106019c03480970a4602642e085e303aa00343b184250d3207aa04cc02300924834006409786d203640a29038810701a403880230012018c06e83c3218d01ce707833c80d30d0400640678012018c011800d0ec60e241bf8e0f047604ca011c009075e01c4031802306fe0d741c28067026601a4039822b1e021234041802b08aa3c4c1ac8285058a4764005408382e6033c0b04069908a0032033c02306ba01c41c28523001a1d8c7238067043a002c08b85c116fe07f2033c00d0012008c1ae806306fe01c41c28391045610a41c18f411d72084401581bd0106002a011c00d0ec6008c72381ed1382019c0fd898d23460fd2033c023001a07b47434023804615242e1800900e2248c19e8099067d008e011806f00e2083400685e703aa28da011c07100460d8c08e82f680470024011807100ce01a419f809725e60674068816e812f002403882bd218a05b40cc81c70b8208342f1406980e2019c04b811d0679019e1538883001a01c40a4402380c601c406e835f023a018c00483af0295003600680690046018c033837f01320a9c19b802300c60034034806706fe0264153806f01990266037893880cf00340348f1500d2008c00680671076085414589390b820a9c0fd81f9082e145a033c00900d200342918023013207ec052858713c20a2c784893903aa0f6c0338132814b15cc0114099801201a400685230046105c415848d013205bc7d2800b038200ac45791950589026620b882b091a161c2b589e105160f6c2e090bf0b4607e2034c071041a0d4c031835f00120d740378ce3067e01a404ac5e703aa0f6c46e406980e20834368800c8047018c006802306be0c6c06d819b02e214fc10d82031055008e011800b07d200240068071041a008c0058069012a33fc15d89e11e1207540768083060a1a4c0d581b1020605b404683db218a32ec78040958336103c0b889e1051615a467d882b099a40542b181bb01de170409c848d0922173c29f8825079e1e1c0b69239013101a61b4840f012a3dd41e9402380120cd4011839d06d20d5c85c840f028a084403480958056037c598406980e20834031840f0bce07540d984172486405405580868047003400481c100e2003406f882b0cb612348ca400d80e20d0c00680b7070a2efc0b89014801b0034038816f0b0e008c2e0820d0bbd008e011800d00c601c406e800903f60a9c1d781c703f205b47d690bf0a16386c1d9402380e20d0c1b6806301ba002419a800d02de01a41aa8211071a02ec3448ea105661cb4011406980e2061c19e4023843a048c67a85c1038e1d740bf832e801b018c03880dd00120d0c1c281a524fa125419e800b017622542c38bbf028615ba004c06902d202941818009006a01c406a800d05ee0cf41b681470176056c005400d82d20294181800d058a259c04a800b02fa008a04ac0a502d2003416289670012025401a830300d20354031852300e2060408e83a31f8a0e92006c0690a4600347ba800a80d305a405283030299003604a8169014a0c0c004803501aa01c478a8f8f0d32078401585fd037a4d246558211046a12341b5814114920c2410f8069001902960528063001205a404a803500e20e9c1ca814d01aa02ec0c0811d07a20e8c11c80ca83030c84201835b1b0e) (ReplayFast.packedGroup 6 0xb32003c063002a001c005801f06da005410a883b08324442005c007002a0014004801900160d4a00cc4bd0019001e0068007000a0024005c2a722d5001e0068007008a007c005833b00120064115400b800e002c0048385008a0cf400cc005110a161c727400b800a002422180190422332c0d982c51136002a00cc309000a00241638fc5011a145414d4007800e0bb410280190019001e006801b000e00660028009163642e2003c38100e200341749149000a00241499018800b01c432d8019001a01c4031802b002a001c10a837f07020e140108005045619b40054021801200341c08391002a018c1bf8021026643ac1088af500ae0d1c2054021801a018c16e837e800f1cac0068071000e008434a80b1148e008c00586030d760bac72982670c79008e00684130055008600c800d00e200ac002801b00163b0c09f806f222200241538022800f00640068007000a002c00a8019003600ac037802108323b0c03c85e68043018c0388128800f0adc0388007002a0e2c1b6883b0832177c36886cb0bce172c2e480fb0051001e0068695000e3ce42468fbf06e5001e006869500e200241ff802b00c6006400580070bda084401280210c26105c02b8571020e328c18a87090d32093a012c2e902a203da010c009002a2bd434a83ff067a49f4089805702de0e5412b401b801a01c4031804106490066031800d008a00ac00c80930036002c010872b005a388c012402d802a003434a8071042a0e140408b5f0de100960068019008a018c049801b0016008401585ed004a2b6c0378c9f00e20054159810901220c42012cf790011008600a802b0bda003434a800900e20b144578ca91bca105c20e841f06da0e1419e8f792056105456d87210672017c316401b801a01c400c80090d2a0ffc56781cb12320a9479f8035094a15c44f384d3025e291416b4019802a018c006800900e200ac00d87190e560b1401080250b0e00640438415143d0066343870306e6074c00c402580121cac02782c48043006c3828024803700ac004802d003615ac01f800b004212340218ed6804300ac038803f001600242a88709001a0114024804b0042031c01a875508c242944ca404b8e1a34ec2e683be80931a6481f8043850a00d201fc709001a01c403180150d0e021c01f8043091a12b433c84dd01461af429d4043827a002201fc063001a01140048071002a021c34380c3091a04f200dc009005a0a9c2a9870900e20054006803f0d0e08cc46f80210556032433f8699091a01fc0d28f29003500fe004802b1f36002a01ac70d077900b6038800d001200ac012868707fe2bd42b88e430b56105c0b3860300c10096004802b0016008e5e5890c802b002400a800d0e561d8c12680230016192c0158025213e1f6c17c81d1121a190420b81fa804b00ac031800d0012093403880250796010c293800d049a08ac0378071027e0e4c011800b07b20cec2f3801b0da207740ec869d00530b9411e40258056109c011d207002b01c41d38015001200341b782fc803704fc365401580361a1400a401b801235640068009038a196a00cc37301e10056341865a8013002400c80150d8e018c006811100360c92004c009049a003200cc019003700241d380648033006c16d8019014201a200dc009001a0934004876300920034014801b0eae00ac01180251d860a14162877d001500a600c8351060a0e8c8ce822a804b3c4c2f5803f0609006e00a86c7001a00949ab801b061e002419385c1074e0ca41f681d519fe1782012c01b0b82002402480190742248c1cb831880471a6481f8f13017e002a00dc049241a002200cc34100110056038800d002a011405b8009070a467491380e6802b046c17480b700e60ba4006801505ba046a00ac01500560ba403180dd079642e200ac009162e0032004c071002a046c0048071002a0cf41b683c3218e0ba4688816d1ff602a200ac01500320bcc014800905520aec0118e991dbe34dc20b8b19005500660148351001200541d28023218e0dd41108074802b012400a840f00490056011800901da005400c8211001a246479883048033006400a8029001203b40118f41060e0884778830480330054014802306020c24182822107ca3a8c183401580520d4400480ed05b6431c00a802d078a042c8ff4015801200a407682db19da0c241828023041e0d9400686870092431c09a813121720cd41c7801504aa0e24162872100320e842a5801b00560fbc1ed805f0772354a00cc6f923360062014c0b500c60024035402380460024031806b001600a42f6802b0be20f4a014c0090016008c024802901da00d41f781df1e620f8c1828301077206e433282db00ce0a141d8804a806b0224863803505b500a601486f70a820d5c0048137026501460a98b3080530024014813702662b6c1e8803504920b7c162864b017200ac0a98562806b0d140058c9f01660b12014c0090aca035c03180231b0e4674096813b0705008e0318009074a0aec8ce82148013003402280230012018c0248035064a0dd402880291daa1c34198835504aa08441354029805200ac1628377233101460bd82ec806b018c0388035065601041bb802900560c6c3a7815e8083018c0884035806a42e201fc2df045500d603882dd004600d401f8049027e2bac2ef809502e9))) (q (ReplayFast.packedGroup 6 0x4140d485ef0832007a007c00100d60184038805b00ca0df41368b691a92058c004800d08961a1c033806b00c201c4000805b00f21e4c210800f0021001e004800d1092112c20b80610042161c0098007061e01a404086c101f2005401482ae802b018c30c400780ce0024006844b1092004c13980068027020c0c9807d25cd001e00490b305de004c0038001001a00242048a2917a6016c385820b00a60a44041844b097a21246c1807106ca183434384e30a2a006470180650d3219cc16981e3173e000c0ca818d075e00547098e111c2a381c2798270802b01c403186cb0489000e0048003002a349401d8dba802b0074036801519f900760048d19007636ca00ac06d1d763292001ce111be6000c6f58ebb1c0d004e00682ef0012112c6c180610002016c031826901f24afc17d8007002623240e44013800200840ac826d06f90036020802080170024010801d005e006c020845080130084000806502ae001c00580ff02b20022005c06700c201c4000805b01a6151c0908015039100261369286800301c4010804300be000400380230082055400d800b0026467c0068547001224d4093884902ce407c0138014801b0004010801b000e0034011804101fe21246708066802700040108007001a010401181648017006c015801b00020084003800d001601040118063004a0a0c0a780130a8e25c407f402b80420004003800d0046010403a803f029e42c442480fe8017001c0008021024a0104011801b0056053c071854700160962015c01b0042049402080230062212412c80d301fd0096031801b17320a0a011c001002f0564010400d88e611d401980e5029d000600d806100ae01c40008037001a1d643c98162800300041fd841900e2018c99f8ad117d22e9475c807b14210006011800102c6003603880c1009a01a2000c00d082a001c0168e570042161c0118025036e010402e803701fa058c03b826d04fe09e40008f5b1de6384c0fb82e1008e04640158f81002e107420d82ae802f0b840fb8017051900ae6c188491452219c1fb8d791f11008e0108041000e00b4038815d02ca0084020815d0046001c016800d082a34a403c806100ae01c403184bd00fa01fc037807300b203fc2108d831b7e37d41cf8283056e4afa011c007005a018402b80710eb21e4c07f8d8303b637d400e80550d4a0a0a006c00d000e0084015811f0046161c56c804106162b0a015c02100c62a04020824714cd008e010804100c201c40118c03083200dc299807b02f6285a011c02b02a62f540bd8022805700842c38eb9202a008e5ea8a05083200dc07c8532801b013c010800d000e00842c38023008200e402540238042010403880210b0e012c01a80490046106401b9015082e00540158050802b01c429980610d0e005201ac035004100362c3804500820c2c0254009801a002202cc00d00b1001608a8004810708a40024081a3da001203fc00d1a1101f61bc800480f71a2c002407997da001203ac00d179901ce0068a2480df0034168406ba0460012034cd070009019e6e8800480cb21dc00240618ebe001202fc73b0009016e394800480af1c9c0024051801a2d1a027c00d0429012e00682ba809300345a44045801a2a7a021c73d000901062ce8004807f0034549403d875a001201cc00d00a22d1201bc005006e00842ce80630e4e1d7c32b865104f22eac07f8ce71b0603e49724037800a1964002803f1f263bdc01b81f700421c9c3af865117563e2c01c815902ba09fc72d8e171d9a3d7c0db8047023203ec17082888073001400687270ebe00843288bab0cae00fc77b803703ee08fc2ce8d2d050603fc01e811508960104766810f17da00e40f94041897a34b47c98f8b07fa13cc07a8e4d0ef2419c40780c5093a3e6432e92fa807f001477b803703ee08fc010859d01160a64393875f0cae00fc696828301fe1a9452e8ecd1b8600ec70b403f800a194401082991f1605640ae827f1cb6385c7668f5f036e03ec03e8f99118a09ec7a34037800209b40028ef700421674696805b0e7a1cec13386510cae3d7c4f893070ef21dec4078787007e3e2c07f88490896360c25e8cbd1b8602140298a5d006e03ac7c983f7081213cc24e81d70cba094413482b525f62e3a01fd1d70532049413b8f991f26094410382e51d26396c0e18f7c807300140ae8d2d032a1cf432b844b097a00fc01c8dc2807f136c0da403b800a03d401d86571c9a112c04e877a805b2df40024025800a2df420a821280433d34002400d800a0ea4006401f803e25aa006c0050cae00b40068071004a0194580930b140e008424982ae805b0014010802d00f6161c09b8e090042485c016c00500e20d040168025007e195c4d7403f800a003403889a100f600d62c3830a805b006c0068341134a091c4ce401586e60e6c00a402b8e461a6c2f884150c5100a60028f7b0ac6490c29f80ae8047170c39084150b05008600280210cae001403d80630e4e01c42c38a850832008a010c0710042009614f800480471b2c47c85de80430014031800d14d6054c03d8587202a29d200fc9af12ea124c4bf401b8cae001200ccbad000900568668532801b023c002400b9b0603fa004c5471a123302003c651000b00140038009002a002c0064015800a0024456800c801718045c39305045e) (q (ReplayFast.packedGroup 2 0x6c0058011001200840078007001a112c25e800100b60014141837b0416014c0aa85ef00063ab46c98b9f057e3b02005c0610002016c0078ac1000e002400688491b06002c11189c90e1a009c1f84011802e003a002c0610002016c0078ac100c601ac003800b00e21a94002801904ce29140748037126e) (ReplayFast.packedGroup 0 0x7a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37721 : (runProg 6 (evenMask 217) (s37721,get4 s37721 0) p37721).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1.H1 := by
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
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
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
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
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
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
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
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
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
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
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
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
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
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
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4613 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4701 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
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
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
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
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  intro h28 h30 h46 h48 h54 h58 h61 h64 h74 h76 h84 h94 h95 h100 h107 h110 h112 h116 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u20 := (R u84 Z970 84)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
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
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u161 := (R Z3621 u205 205)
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
  have good : Claims4 f s37721 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3641,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u65 Z845 65),Z5269,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1680 u161 161),Z5853,(R Z1680 u161 161),(R Z1680 u161 161)⟩,⟨(R u121 Z2542 121),(R Z7102 u74 74),(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4266 u100 100),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u116 (R u84 Z1016 84) 116),Z5403,(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨Z1825,Z6510,Z1825,Z1825⟩,⟨(R Z2771 u125 125),(R Z7322 u28 28),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u71 Z361 71),Z4542,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1182,Z5548,Z1182,Z1182⟩,⟨(R u71 Z2010 71),Z6807,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u121 Z2953 121),Z7540,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z631,Z4977,Z631,Z631⟩,⟨(R Z1390 u95 95),(R Z5683 u100 100),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨Z2207,Z6919,Z2207,Z2207⟩,⟨Z3357,(R Z7741 u28 28),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3694,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z891 84),Z5308,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1718,(R Z5994 u95 95),Z1718,Z1718⟩,⟨Z2611,(R Z7152 u74 74),Z2611,Z2611⟩⟩,⟨⟨Z284,(R Z4336 u107 107),Z284,Z284⟩,⟨Z1054,Z5441,Z1054,Z1054⟩,⟨Z1897,Z6718,Z1897,Z1897⟩,⟨Z2832,Z7377,Z2832,Z2832⟩⟩,⟨⟨(R u1 Z402 1),(R Z4590 u107 107),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u84 Z1221 84),(R Z5595 u100 100),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2042,Z6834,Z2042,Z2042⟩,⟨(R u57 Z3032 57),(R Z7592 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),Z5018,(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨(R u84 (R u76 Z1434 76) 84),Z5714,(R u84 (R u76 Z1434 76) 84),(R u84 (R u76 Z1434 76) 84)⟩,⟨Z2295,Z6954,Z2295,Z2295⟩,⟨Z3415,(R Z7776 u95 95),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3931,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z928,Z5350,Z928,Z928⟩,⟨Z1746,(R (R Z6134 u74 74) u95 95),Z1746,Z1746⟩,⟨Z2656,(R Z7218 u95 95),Z2656,Z2656⟩⟩,⟨⟨(R u7 Z305 7),Z4456,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),Z5467,(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨Z1928,(R Z6741 u74 74),Z1928,Z1928⟩,⟨(R u127 Z2868 127),(R Z7434 u28 28),(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨Z493,Z4679,Z493,Z493⟩,⟨(R u121 Z1270 121),Z5629,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u57 Z2086 57),Z6859,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u116 Z3117 116),Z7637,(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R u7 Z720 7),Z5203,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R (R Z1497 u94 94) u95 95) u125 125),(R Z5759 u107 107),(R (R (R Z1497 u94 94) u95 95) u125 125),(R (R (R Z1497 u94 94) u95 95) u125 125)⟩,⟨Z2401,(R Z6995 u28 28),Z2401,Z2401⟩,Z3470⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4196,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u116 (R u84 Z1000 84) 116),Z5371,(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨Z1771,Z6370,Z1771,Z1771⟩,⟨Z2735,(R Z7260 u95 95),Z2735,Z2735⟩⟩,⟨⟨(R u71 Z329 71),(R Z4494 u100 100),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1135 7),Z5503,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1973,Z6775,Z1973,Z1973⟩,⟨Z2920,Z7479,Z2920,Z2920⟩⟩,⟨⟨(R u76 Z592 76),Z4723,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R (R Z1339 u74 74) u94 94),(R Z5661 u100 100),(R (R Z1339 u74 74) u94 94),(R (R Z1339 u74 74) u94 94)⟩,⟨Z2151,(R Z6889 u74 74),Z2151,Z2151⟩,⟨(R u127 (R u126 Z3292 126) 127),(R Z7693 u28 28),(R u127 (R u126 Z3292 126) 127),(R u127 (R u126 Z3292 126) 127)⟩⟩,⟨⟨(R u48 Z778 48),Z5241,(R u48 Z778 48),(R u48 Z778 48)⟩,⟨(R (R (R Z1630 u30 30) u64 64) u160 160),(R Z5793 u107 107),(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R (R Z1630 u30 30) u64 64) u160 160)⟩,⟨(R (R (R u48 (R Z2477 u46 46) 48) u64 64) u176 176),(R Z7048 u74 74),(R (R (R u48 (R Z2477 u46 46) 48) u64 64) u176 176),(R (R (R u48 (R Z2477 u46 46) 48) u64 64) u176 176)⟩,Z3524⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3647,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z853 65),Z5275,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u65 Z1695 65),Z5858,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2550 121),(R Z7120 u74 74),(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4291,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1025,Z5408,Z1025,Z1025⟩,⟨Z1833,(R Z6538 u28 28),Z1833,Z1833⟩,⟨(R u126 Z2807 126),Z7337,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u71 Z365 71),Z4548,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1197,Z5564,Z1197,Z1197⟩,⟨(R u71 Z2018 71),Z6811,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2961 121),Z7549,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z641,(R Z4991 u100 100),Z641,Z641⟩,⟨Z1421,(R Z5694 u100 100),Z1421,Z1421⟩,⟨(R u48 Z2243 48),Z6925,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3375,(R Z7748 u28 28),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3754,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z899,Z5317,Z899,Z899⟩,⟨Z1725,Z6010,Z1725,Z1725⟩,⟨(R (R Z2634 u52 52) u179 179),(R Z7157 u74 74),(R (R Z2634 u52 52) u179 179),(R (R Z2634 u52 52) u179 179)⟩⟩,⟨⟨Z289,Z4363,Z289,Z289⟩,⟨Z1064,(R Z5446 u100 100),Z1064,Z1064⟩,⟨Z1903,Z6724,Z1903,Z1903⟩,⟨(R Z2850 u63 63),Z7398,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4608 u107 107),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u84 Z1225 84),Z5606,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u48 Z2047 48),(R Z6841 u28 28),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u121 Z3048 121),(R Z7598 u95 95),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R (R Z699 u74 74) u94 94),Z5030,(R (R Z699 u74 74) u94 94),(R (R Z699 u74 74) u94 94)⟩,⟨(R u84 Z1438 84),Z5730,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),Z6965,(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,⟨Z3422,Z7798,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4064,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z942 u20 20),(R Z5355 u100 100),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1758,Z6178,Z1758,Z1758⟩,⟨(R u116 Z2693 116),Z7223,(R u116 Z2693 116),(R u116 Z2693 116)⟩⟩,⟨⟨(R u7 Z316 7),Z4464,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1103,Z5471,Z1103,Z1103⟩,⟨(R (R (R Z1948 u46 46) u54 54) u166 166),(R Z6747 u74 74),(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z1948 u46 46) u54 54) u166 166)⟩,⟨Z2888,(R Z7446 u28 28),Z2888,Z2888⟩⟩,⟨⟨(R u76 Z520 76),Z4687,(R u76 Z520 76),(R u76 Z520 76)⟩,⟨(R u121 Z1277 121),Z5640,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u57 Z2095 57),Z6865,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 Z3204 126),(R Z7648 u28 28),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u71 Z733 71),(R Z5210 u100 100),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1556,Z5766,Z1556,Z1556⟩,⟨(R u48 Z2406 48),(R Z7000 u28 28),(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3491⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4206 u100 100),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z1004 84),Z5378,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1787,Z6390,Z1787,Z1787⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),Z7272,(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4505 u100 100),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u7 Z1143 7),Z5519,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1977,(R Z6783 u28 28),Z1977,Z1977⟩,⟨Z2924,(R Z7502 u28 28),Z2924,Z2924⟩⟩,⟨⟨(R u76 (R Z596 u74 74) 76),Z4932,(R u76 (R Z596 u74 74) 76),(R u76 (R Z596 u74 74) 76)⟩,⟨Z1355,(R Z5667 u100 100),Z1355,Z1355⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),(R Z6893 u74 74),(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,⟨(R u126 Z3305 126),(R Z7701 u95 95),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨(R u76 Z790 76),(R Z5248 u100 100),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1651,(R Z5804 u107 107),Z1651,Z1651⟩,⟨Z2507,(R Z7062 u74 74),Z2507,Z2507⟩,Z3548⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3663,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z864,(R Z5282 u107 107),Z864,Z864⟩,⟨(R u65 Z1703 65),Z5869,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2570,(R (R (R Z7128 u28 28) u74 74) u95 95),Z2570,Z2570⟩⟩,⟨⟨Z263,Z4306,Z263,Z263⟩,⟨Z1038,Z5415,Z1038,Z1038⟩,⟨Z1874,(R Z6566 u28 28),Z1874,Z1874⟩,⟨(R u126 Z2815 126),(R Z7355 u28 28),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u71 Z369 71),Z4566,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R Z1207 u20 20),Z5584,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u71 Z2023 71),Z6815,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7578 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z649,(R Z4996 u100 100),Z649,Z649⟩,⟨(R u84 Z1425 84),(R Z5699 u100 100),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u48 Z2248 48),Z6935,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3382,(R Z7753 u28 28),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3823,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z904 84),Z5325,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1730,(R Z6030 u74 74),Z1730,Z1730⟩,⟨(R u116 Z2642 116),Z7182,(R u116 Z2642 116),(R u116 Z2642 116)⟩⟩,⟨⟨Z293,Z4408,Z293,Z293⟩,⟨Z1073,(R Z5451 u100 100),Z1073,Z1073⟩,⟨Z1914,Z6728,Z1914,Z1914⟩,⟨Z2854,Z7403,Z2854,Z2854⟩⟩,⟨⟨Z446,(R Z4615 u107 107),Z446,Z446⟩,⟨Z1235,Z5613,Z1235,Z1235⟩,⟨Z2072,(R Z6847 u28 28),Z2072,Z2072⟩,⟨Z3071,Z7611,Z3071,Z3071⟩⟩,⟨⟨(R (R (R Z704 u74 74) u94 94) u110 110),Z5045,(R (R (R Z704 u74 74) u94 94) u110 110),(R (R (R Z704 u74 74) u94 94) u110 110)⟩,⟨Z1461,Z5745,Z1461,Z1461⟩,⟨Z2334,Z6977,Z2334,Z2334⟩,⟨Z3428,Z7823,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4084,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z948 84),(R Z5360 u100 100),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R Z1762 u100 100),Z6306,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u116 (R u84 Z2701 84) 116),Z7242,(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4474 u100 100),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1118,(R Z5478 u107 107),Z1118,Z1118⟩,⟨Z1954,Z6757,Z1954,Z1954⟩,⟨(R (R (R (R Z2904 u52 52) u54 54) u64 64) u184 184),(R Z7455 u95 95),(R (R (R (R Z2904 u52 52) u54 54) u64 64) u184 184),(R (R (R (R Z2904 u52 52) u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u76 Z577 76),Z4701,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1288,Z5650,Z1288,Z1288⟩,⟨(R u121 Z2117 121),Z6874,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u127 Z3245 127),Z7660,(R u127 Z3245 127),(R u127 Z3245 127)⟩⟩,⟨⟨(R u71 Z746 71),Z5216,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1565,Z5777,Z1565,Z1565⟩,⟨(R u127 Z2441 127),Z7010,(R u127 Z2441 127),(R u127 Z2441 127)⟩,Z3501⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4220 u107 107),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u84 Z1008 84),(R Z5385 u107 107),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R Z1814 u100 100),Z6418,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2757,Z7278,Z2757,Z2757⟩⟩,⟨⟨(R u7 Z337 7),Z4514,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1149 7),(R Z5524 u100 100),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u7 Z1987 7),Z6787,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z2941 57),Z7517,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z615,Z4946,Z615,Z615⟩,⟨(R (R Z1363 u28 28) u155 155),(R (R Z5672 u100 100) u107 107),(R (R Z1363 u28 28) u155 155),(R (R Z1363 u28 28) u155 155)⟩,⟨(R (R Z2187 u74 74) u110 110),(R Z6897 u74 74),(R (R Z2187 u74 74) u110 110),(R (R Z2187 u74 74) u110 110)⟩,⟨Z3321,Z7714,Z3321,Z3321⟩⟩,⟨⟨(R u76 Z801 76),(R Z5253 u100 100),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R (R Z1655 u94 94) u95 95),(R Z5809 u107 107),(R (R Z1655 u94 94) u95 95),(R (R Z1655 u94 94) u95 95)⟩,⟨(R u57 Z2518 57),(R Z7076 u74 74),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3610⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3670,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z882,Z5301,Z882,Z882⟩,⟨Z1713,Z5974,Z1713,Z1713⟩,⟨(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178),(R (R Z7133 u28 28) u74 74),(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178)⟩⟩,⟨⟨Z268,(R Z4321 u100 100),Z268,Z268⟩,⟨Z1047,Z5432,Z1047,Z1047⟩,⟨Z1888,Z6638,Z1888,Z1888⟩,⟨Z2825,(R Z7364 u95 95),Z2825,Z2825⟩⟩,⟨⟨(R u1 Z389 1),Z4578,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u84 Z1213 84),(R Z5590 u100 100),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u48 Z2035 48),(R Z6829 u28 28),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z3018,(R (R Z7588 u28 28) u95 95),Z3018,Z3018⟩⟩,⟨⟨Z654,Z5007,Z654,Z654⟩,⟨(R u76 Z1430 76),(R Z5705 u100 100),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2256,Z6939,Z2256,Z2256⟩,⟨Z3388,(R Z7762 u28 28),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3866,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z909,Z5342,Z909,Z909⟩,⟨Z1737,Z6074,Z1737,Z1737⟩,⟨(R u116 Z2649 116),Z7209,(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨Z297,(R Z4423 u100 100),Z297,Z297⟩,⟨Z1077,Z5459,Z1077,Z1077⟩,⟨Z1922,(R Z6735 u74 74),Z1922,Z1922⟩,⟨(R u127 Z2860 127),Z7416,(R u127 Z2860 127),(R u127 Z2860 127)⟩⟩,⟨⟨Z460,Z4641,Z460,Z460⟩,⟨(R u57 Z1245 57),(R Z5619 u107 107),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R Z2080 u112 112),(R Z6851 u95 95),(R Z2080 u112 112),(R Z2080 u112 112)⟩,⟨(R (R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64) u188 188),Z7615,(R (R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64) u188 188),(R (R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u7 Z713 7),Z5054,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),(R Z5755 u107 107),(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨(R (R Z2344 u110 110) u125 125),Z6986,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3445⟩⟩,⟨⟨⟨Z88,Z4108,Z88,Z88⟩,⟨Z969,Z5367,Z969,Z969⟩,⟨Z1766,Z6330,Z1766,Z1766⟩,⟨(R u116 (R u84 Z2710 84) 116),(R Z7251 u28 28),(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4480 u100 100) u107 107),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1127 u94 94),Z5494,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z1966,Z6764,Z1966,Z1966⟩,⟨(R u116 Z2911 116),Z7469,(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨(R u76 Z581 76),Z4713,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R Z5657 u100 100),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨(R Z2131 u107 107),(R Z6885 u74 74),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R u127 (R (R Z3260 u95 95) u125 125) 127),(R Z7689 u28 28),(R u127 (R (R Z3260 u95 95) u125 125) 127),(R u127 (R (R Z3260 u95 95) u125 125) 127)⟩⟩,⟨⟨(R u48 Z762 48),Z5233,(R u48 Z762 48),(R u48 Z762 48)⟩,⟨Z1606,Z5783,Z1606,Z1606⟩,⟨(R u48 Z2461 48),Z7018,(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3517⟩⟩,⟨⟨⟨(R u84 (R u76 Z184 76) 84),Z4244,(R u84 (R u76 Z184 76) 84),(R u84 (R u76 Z184 76) 84)⟩,⟨(R u116 (R u84 Z1012 84) 116),Z5391,(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨Z1819,Z6446,Z1819,Z1819⟩,⟨(R Z2766 u125 125),(R Z7298 u95 95),(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u7 Z341 7),Z4530,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u71 Z1167 71),(R Z5529 u100 100),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u7 Z1995 7),Z6792,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R Z7528 u28 28),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩⟩,⟨⟨Z623,Z4955,Z623,Z623⟩,⟨Z1377,(R (R Z5677 u100 100) u107 107),Z1377,Z1377⟩,⟨Z2196,Z6910,Z2196,Z2196⟩,⟨Z3351,(R (R Z7734 u28 28) u95 95),Z3351,Z3351⟩⟩,⟨⟨(R u1 Z817 1),Z5258,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u1 Z1663 1),Z5826,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 Z2525 57),(R (R Z7097 u28 28) u74 74),(R u57 Z2525 57),(R u57 Z2525 57)⟩,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3642,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u65 Z847 65),Z5271,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u65 Z1689 65),Z5854,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2544 121),(R Z7106 u74 74),(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4268 u100 100),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z1017 84),Z5404,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1827,Z6514,Z1827,Z1827⟩,⟨(R u126 Z2800 126),Z7325,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u71 Z362 71),Z4543,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1184,Z5549,Z1184,Z1184⟩,⟨(R u71 Z2012 71),(R Z6808 u28 28),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z2955 121),Z7546,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z632,(R Z4979 u100 100),Z632,Z632⟩,⟨Z1391,(R Z5684 u100 100),Z1391,Z1391⟩,⟨(R Z2210 u171 171),Z6920,(R Z2210 u171 171),(R Z2210 u171 171)⟩,⟨Z3359,(R Z7742 u28 28),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3696,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z892 84),Z5310,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1720,Z5998,Z1720,Z1720⟩,⟨Z2613,(R Z7153 u74 74),Z2613,Z2613⟩⟩,⟨⟨Z286,Z4340,Z286,Z286⟩,⟨Z1056,(R Z5443 u100 100),Z1056,Z1056⟩,⟨Z1899,Z6720,Z1899,Z1899⟩,⟨Z2838,Z7378,Z2838,Z2838⟩⟩,⟨⟨(R u1 Z405 1),(R Z4592 u107 107),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1222,(R Z5596 u100 100),Z1222,Z1222⟩,⟨(R u48 Z2044 48),Z6835,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u57 Z3033 57),(R Z7593 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),Z5019,(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨(R u84 Z1435 84),Z5715,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2310,(R Z6961 u28 28),Z2310,Z2310⟩,⟨Z3417,(R Z7777 u95 95),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z3939 u107 107),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z932,(R Z5352 u100 100),Z932,Z932⟩,⟨Z1755,(R Z6142 u74 74),Z1755,Z1755⟩,⟨Z2657,Z7220,Z2657,Z2657⟩⟩,⟨⟨(R u7 Z306 7),Z4461,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),Z5468,(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨Z1931,(R Z6742 u74 74),Z1931,Z1931⟩,⟨(R u127 Z2869 127),Z7437,(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨(R Z514 u12 12),Z4683,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u121 Z1271 121),Z5630,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u57 Z2089 57),Z6860,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3120,(R Z7644 u28 28),Z3120,Z3120⟩⟩,⟨⟨(R u7 Z722 7),Z5204,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R Z1498 u94 94) u125 125),Z5762,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u48 Z2402 48),(R Z6996 u28 28),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3471⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4200,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z1001 84),(R Z5373 u107 107),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1773,Z6374,Z1773,Z1773⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),Z7265,(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4498 u100 100),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1137 7),Z5504,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z1974 u110 110),Z6779,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u116 Z2921 116),(R Z7491 u28 28),(R u116 Z2921 116),(R u116 Z2921 116)⟩⟩,⟨⟨(R u76 (R Z593 u74 74) 76),Z4724,(R u76 (R Z593 u74 74) 76),(R u76 (R Z593 u74 74) 76)⟩,⟨(R (R Z1340 u74 74) u94 94),(R (R Z5663 u100 100) u107 107),(R (R Z1340 u74 74) u94 94),(R (R Z1340 u74 74) u94 94)⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),(R Z6890 u74 74),(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,⟨(R u127 (R u126 Z3294 126) 127),(R Z7694 u28 28),(R u127 (R u126 Z3294 126) 127),(R u127 (R u126 Z3294 126) 127)⟩⟩,⟨⟨(R Z779 u12 12),Z5243,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R Z5794 u107 107),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R (R (R u48 (R Z2478 u46 46) 48) u64 64) u176 176),(R (R Z7058 u28 28) u74 74),(R (R (R u48 (R Z2478 u46 46) 48) u64 64) u176 176),(R (R (R u48 (R Z2478 u46 46) 48) u64 64) u176 176)⟩,Z3545⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3649,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u65 Z854 65),(R Z5279 u107 107),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u65 Z1698 65),Z5860,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2551 121),(R Z7121 u74 74),(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4299,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1028,Z5410,Z1028,Z1028⟩,⟨Z1836,(R Z6542 u28 28),Z1836,Z1836⟩,⟨(R u126 Z2809 126),Z7346,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4554 u107 107),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1202,Z5575,Z1202,Z1202⟩,⟨(R u71 Z2019 71),Z6812,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2962 121),(R Z7568 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z644,(R Z4992 u100 100),Z644,Z644⟩,⟨(R u84 Z1422 84),(R Z5695 u100 100),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2244,Z6926,Z2244,Z2244⟩,⟨Z3376,(R Z7749 u28 28),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3756,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z901 84),(R Z5318 u107 107),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1726,Z6014,Z1726,Z1726⟩,⟨(R (R Z2635 u52 52) u179 179),(R Z7158 u74 74),(R (R Z2635 u52 52) u179 179),(R (R Z2635 u52 52) u179 179)⟩⟩,⟨⟨Z290,Z4364,Z290,Z290⟩,⟨Z1067,(R Z5448 u100 100),Z1067,Z1067⟩,⟨Z1905,Z6725,Z1905,Z1905⟩,⟨(R Z2851 u63 63),Z7400,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4610 u107 107),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u84 Z1226 84),Z5609,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u48 Z2048 48),(R Z6842 u28 28),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u127 (R u121 Z3055 121) 127),(R Z7599 u95 95),(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨(R (R (R Z701 u74 74) u94 94) u110 110),Z5034,(R (R (R Z701 u74 74) u94 94) u110 110),(R (R (R Z701 u74 74) u94 94) u110 110)⟩,⟨(R u76 Z1439 76),Z5739,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R (R (R Z2319 u46 46) u61 61) u173 173),Z6966,(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R (R Z2319 u46 46) u61 61) u173 173)⟩,⟨Z3424,Z7799,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4072,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z943,(R Z5357 u100 100),Z943,Z943⟩,⟨(R Z1759 u100 100),Z6190,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u116 (R u84 Z2696 84) 116),(R Z7228 u28 28),(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4470 u100 100),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1105,(R Z5475 u107 107),Z1105,Z1105⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),Z6749,(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,⟨(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184),(R Z7447 u28 28),(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184),(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u76 Z522 76),Z4688,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u121 Z1279 121),Z5641,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u57 Z2097 57),Z6866,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126),(R Z7649 u28 28),(R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126),(R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126)⟩⟩,⟨⟨(R u71 Z736 71),Z5211,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1558,Z5774,Z1558,Z1558⟩,⟨(R u48 Z2408 48),(R Z7002 u95 95),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3495⟩⟩,⟨⟨⟨Z141,(R Z4207 u100 100),Z141,Z141⟩,⟨(R u116 (R u84 Z1005 84) 116),Z5379,(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨Z1788,Z6398,Z1788,Z1788⟩,⟨Z2748,Z7273,Z2748,Z2748⟩⟩,⟨⟨Z334,(R Z4506 u100 100),Z334,Z334⟩,⟨(R u7 Z1145 7),(R Z5521 u100 100),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1981 7),(R Z6784 u95 95),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2928,(R Z7512 u28 28),Z2928,Z2928⟩⟩,⟨⟨(R u76 (R Z598 u74 74) 76),Z4934,(R u76 (R Z598 u74 74) 76),(R u76 (R Z598 u74 74) 76)⟩,⟨Z1358,(R Z5668 u100 100),Z1358,Z1358⟩,⟨Z2164,(R Z6894 u74 74),Z2164,Z2164⟩,⟨Z3317,Z7707,Z3317,Z3317⟩⟩,⟨⟨(R u76 Z795 76),(R (R Z5249 u100 100) u107 107),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1652,(R Z5805 u107 107),Z1652,Z1652⟩,⟨(R u57 Z2509 57),(R (R Z7072 u28 28) u74 74),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3550⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3665,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z869,(R Z5283 u107 107),Z869,Z869⟩,⟨(R u65 Z1704 65),Z5954,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178),(R (R Z7130 u28 28) u74 74),(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178)⟩⟩,⟨⟨Z265,Z4307,Z265,Z265⟩,⟨Z1041,(R Z5419 u100 100),Z1041,Z1041⟩,⟨Z1876,(R Z6578 u95 95),Z1876,Z1876⟩,⟨(R u126 Z2816 126),(R Z7356 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z370 71),Z4568,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u84 Z1209 84),(R Z5587 u100 100),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2024,Z6817,Z2024,Z2024⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7580,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z651,(R Z4997 u100 100),Z651,Z651⟩,⟨(R u76 Z1426 76),(R Z5700 u100 100),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2250,(R Z6936 u28 28),Z2250,Z2250⟩,⟨Z3384,(R Z7754 u28 28),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3824,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z905 84),(R Z5328 u100 100),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1731,Z6046,Z1731,Z1731⟩,⟨(R u116 Z2644 116),Z7195,(R u116 Z2644 116),(R u116 Z2644 116)⟩⟩,⟨⟨Z294,Z4412,Z294,Z294⟩,⟨Z1074,(R Z5452 u100 100),Z1074,Z1074⟩,⟨Z1919,Z6730,Z1919,Z1919⟩,⟨Z2855,Z7406,Z2855,Z2855⟩⟩,⟨⟨Z450,(R Z4616 u107 107),Z450,Z450⟩,⟨(R u57 Z1239 57),Z5614,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2077 u100 100) u112 112),(R Z6848 u95 95),(R (R Z2077 u100 100) u112 112),(R (R Z2077 u100 100) u112 112)⟩,⟨(R (R (R (R Z3092 u52 52) u58 58) u64 64) u188 188),Z7612,(R (R (R (R Z3092 u52 52) u58 58) u64 64) u188 188),(R (R (R (R Z3092 u52 52) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z705,Z5047,Z705,Z705⟩,⟨Z1464,Z5748,Z1464,Z1464⟩,⟨Z2336,(R Z6982 u28 28),Z2336,Z2336⟩,⟨Z3430,Z7827,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4086 u107 107),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z950 84),(R Z5361 u100 100),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1763,Z6318,Z1763,Z1763⟩,⟨(R u116 Z2703 116),Z7243,(R u116 Z2703 116),(R u116 Z2703 116)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4475 u100 100),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1123 u94 94),(R Z5479 u107 107),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z1957,Z6758,Z1957,Z1957⟩,⟨(R u116 Z2905 116),Z7461,(R u116 Z2905 116),(R u116 Z2905 116)⟩⟩,⟨⟨(R u76 Z578 76),Z4703,(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1296,(R Z5653 u100 100),Z1296,Z1296⟩,⟨(R u121 Z2119 121),Z6875,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u127 Z3254 127),Z7662,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u71 Z749 71),Z5218,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1574,Z5779,Z1574,Z1574⟩,⟨(R u127 Z2443 127),Z7011,(R u127 Z2443 127),(R u127 Z2443 127)⟩,Z3503⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z4224,(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨(R u116 (R u84 Z1009 84) 116),(R Z5386 u107 107),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨(R (R Z1815 u100 100) u107 107),Z6422,(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨Z2758,Z7283,Z2758,Z2758⟩⟩,⟨⟨(R u7 Z338 7),Z4516,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1158 71),(R Z5526 u100 100),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u7 Z1990 7),Z6788,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2945 57),(R Z7524 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z618,Z4948,Z618,Z618⟩,⟨(R (R Z1364 u28 28) u155 155),(R (R Z5674 u100 100) u107 107),(R (R Z1364 u28 28) u155 155),(R (R Z1364 u28 28) u155 155)⟩,⟨(R (R Z2188 u74 74) u110 110),(R Z6898 u74 74),(R (R Z2188 u74 74) u110 110),(R (R Z2188 u74 74) u110 110)⟩,⟨Z3323,Z7715,Z3323,Z3323⟩⟩,⟨⟨(R Z808 u112 112),(R Z5254 u100 100),(R Z808 u112 112),(R Z808 u112 112)⟩,⟨(R (R Z1656 u94 94) u95 95),(R Z5812 u107 107),(R (R Z1656 u94 94) u95 95),(R (R Z1656 u94 94) u95 95)⟩,⟨(R u57 Z2521 57),(R (R Z7085 u28 28) u74 74),(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3611⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3689,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z884,Z5303,Z884,Z884⟩,⟨Z1714,Z5978,Z1714,Z1714⟩,⟨(R u116 Z2589 116),(R (R Z7138 u74 74) u95 95),(R u116 Z2589 116),(R u116 Z2589 116)⟩⟩,⟨⟨Z269,(R Z4323 u100 100),Z269,Z269⟩,⟨Z1049,Z5433,Z1049,Z1049⟩,⟨Z1893,Z6674,Z1893,Z1893⟩,⟨Z2826,(R Z7365 u95 95),Z2826,Z2826⟩⟩,⟨⟨(R u1 Z392 1),Z4581,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u84 Z1215 84),(R Z5592 u100 100),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2036,(R Z6830 u95 95),Z2036,Z2036⟩,⟨(R u57 Z3020 57),(R Z7589 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z657,Z5010,Z657,Z657⟩,⟨(R u84 Z1431 84),(R Z5708 u107 107),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u48 Z2259 48),Z6940,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3390,(R Z7763 u28 28),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3868,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z910,Z5344,Z910,Z910⟩,⟨Z1738,Z6086,Z1738,Z1738⟩,⟨Z2651,Z7210,Z2651,Z2651⟩⟩,⟨⟨Z298,Z4428,Z298,Z298⟩,⟨Z1079,Z5461,Z1079,Z1079⟩,⟨Z1923,(R Z6737 u74 74),Z1923,Z1923⟩,⟨(R u127 Z2862 127),Z7417,(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨(R Z461 u12 12),Z4643,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u57 Z1248 57),(R Z5621 u107 107),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2081 u100 100) u112 112),(R Z6852 u95 95),(R (R Z2081 u100 100) u112 112),(R (R Z2081 u100 100) u112 112)⟩,⟨(R u116 Z3105 116),Z7618,(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨(R u7 Z714 7),(R Z5196 u100 100),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1490,(R Z5756 u107 107),Z1490,Z1490⟩,⟨(R (R Z2345 u110 110) u125 125),(R (R Z6992 u28 28) u95 95),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3446⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4115,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z997 84),Z5368,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1767,Z6350,Z1767,Z1767⟩,⟨(R u116 (R Z2713 u100 100) 116),(R Z7252 u28 28),(R u116 (R Z2713 u100 100) 116),(R u116 (R Z2713 u100 100) 116)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4482 u100 100),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1128 u94 94),Z5496,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z1969,Z6772,Z1969,Z1969⟩,⟨Z2914,Z7470,Z2914,Z2914⟩⟩,⟨⟨(R u76 Z582 76),Z4715,(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R Z5658 u100 100),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2136,(R Z6886 u74 74),Z2136,Z2136⟩,⟨(R u127 (R (R Z3261 u95 95) u125 125) 127),(R Z7690 u28 28),(R u127 (R (R Z3261 u95 95) u125 125) 127),(R u127 (R (R Z3261 u95 95) u125 125) 127)⟩⟩,⟨⟨(R u48 Z768 48),(R Z5235 u100 100),(R u48 Z768 48),(R u48 Z768 48)⟩,⟨Z1614,Z5784,Z1614,Z1614⟩,⟨(R u48 Z2463 48),Z7019,(R u48 Z2463 48),(R u48 Z2463 48)⟩,Z3519⟩⟩,⟨⟨⟨Z194,Z4245,Z194,Z194⟩,⟨(R u84 Z1013 84),Z5393,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1820,(R Z6494 u28 28),Z1820,Z1820⟩,⟨(R Z2767 u125 125),Z7300,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u7 Z342 7),Z4531,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1171 71),(R Z5530 u100 100),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u7 Z1996 7),Z6795,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2949 121),(R Z7532 u95 95),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z625,Z4960,Z625,Z625⟩,⟨Z1381,(R (R Z5678 u100 100) u107 107),Z1381,Z1381⟩,⟨Z2197,Z6911,Z2197,Z2197⟩,⟨Z3352,(R (R Z7735 u28 28) u95 95),Z3352,Z3352⟩⟩,⟨⟨(R u1 Z819 1),Z5262,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u1 Z1666 1),Z5830,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2535 121),(R Z7099 u74 74),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3644,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z849 65),Z5272,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1692 65),Z5855,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2547 121),(R Z7112 u74 74),(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4271,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1023,Z5405,Z1023,Z1023⟩,⟨Z1829,Z6518,Z1829,Z1829⟩,⟨(R u126 Z2803 126),Z7326,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u71 Z363 71),Z4544,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1191,(R Z5553 u107 107),Z1191,Z1191⟩,⟨(R u71 Z2013 71),(R Z6809 u95 95),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z2956 121),Z7547,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z635,Z4985,Z635,Z635⟩,⟨(R Z1392 u95 95),(R Z5685 u100 100),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R Z2212 u171 171),(R Z6922 u28 28),(R Z2212 u171 171),(R Z2212 u171 171)⟩,⟨Z3372,(R Z7743 u28 28),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3752,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z894 84),(R Z5315 u100 100),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1723,Z6002,Z1723,Z1723⟩,⟨Z2630,(R Z7154 u74 74),Z2630,Z2630⟩⟩,⟨⟨Z287,Z4361,Z287,Z287⟩,⟨Z1058,(R Z5444 u100 100),Z1058,Z1058⟩,⟨Z1900,(R Z6721 u28 28),Z1900,Z1900⟩,⟨Z2848,Z7380,Z2848,Z2848⟩⟩,⟨⟨(R u65 Z424 65),(R Z4600 u107 107),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1223,Z5598,Z1223,Z1223⟩,⟨(R u48 Z2045 48),(R (R Z6839 u28 28) u95 95),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u57 Z3034 57),(R Z7594 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),(R Z5023 u107 107),(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨(R u76 Z1436 76),(R Z5722 u107 107),(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨Z2313,Z6963,Z2313,Z2313⟩,⟨Z3418,(R Z7778 u95 95),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3963,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z938 u20 20),(R Z5353 u100 100),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1756,(R Z6146 u74 74),Z1756,Z1756⟩,⟨Z2659,Z7221,Z2659,Z2659⟩⟩,⟨⟨(R u7 Z314 7),Z4462,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),Z5469,(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨Z1937,(R Z6743 u74 74),Z1937,Z1937⟩,⟨Z2874,Z7438,Z2874,Z2874⟩⟩,⟨⟨(R Z515 u12 12),Z4685,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u121 Z1274 121),Z5638,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u57 Z2091 57),Z6863,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u126 Z3200 126),(R Z7646 u28 28),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u7 Z723 7),Z5205,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1554,Z5763,Z1554,Z1554⟩,⟨(R u48 Z2403 48),(R Z6997 u28 28),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3472⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4204,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z1002 84),Z5374,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1776,Z6382,Z1776,Z1776⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),Z7267,(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4502 u100 100),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1139 7),Z5506,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z1975 u110 110),Z6780,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u116 Z2922 116),Z7494,(R u116 Z2922 116),(R u116 Z2922 116)⟩⟩,⟨⟨(R u76 (R Z594 u74 74) 76),(R Z4925 u100 100),(R u76 (R Z594 u74 74) 76),(R u76 (R Z594 u74 74) 76)⟩,⟨Z1341,(R Z5664 u100 100),Z1341,Z1341⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R Z6891 u28 28) u74 74),(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,⟨(R u126 Z3301 126),(R Z7698 u95 95),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R u76 Z785 76),Z5245,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1649,(R Z5802 u107 107),Z1649,Z1649⟩,⟨(R (R (R u48 Z2479 48) u64 64) u176 176),(R (R Z7059 u74 74) u95 95),(R (R (R u48 Z2479 48) u64 64) u176 176),(R (R (R u48 Z2479 48) u64 64) u176 176)⟩,Z3546⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3651,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u65 Z856 65),(R Z5280 u107 107),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u65 Z1700 65),Z5864,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2556,(R Z7122 u74 74),Z2556,Z2556⟩⟩,⟨⟨Z247,Z4303,Z247,Z247⟩,⟨Z1030,Z5412,Z1030,Z1030⟩,⟨Z1871,(R Z6550 u28 28),Z1871,Z1871⟩,⟨(R u126 Z2812 126),Z7347,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4556 u107 107),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R Z1203 u20 20),Z5579,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u71 Z2021 71),Z6813,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2963 121),Z7570,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z646,(R (R Z4993 u100 100) u107 107),Z646,Z646⟩,⟨(R u76 Z1423 76),(R Z5696 u100 100),(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨Z2245,Z6932,Z2245,Z2245⟩,⟨Z3378,(R Z7750 u28 28),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3818,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z902 84),Z5319,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1728,Z6018,Z1728,Z1728⟩,⟨(R (R Z2637 u52 52) u179 179),(R Z7163 u74 74),(R (R Z2637 u52 52) u179 179),(R (R Z2637 u52 52) u179 179)⟩⟩,⟨⟨Z291,Z4372,Z291,Z291⟩,⟨Z1070,(R Z5449 u100 100),Z1070,Z1070⟩,⟨Z1909,Z6726,Z1909,Z1909⟩,⟨Z2852,(R Z7401 u28 28),Z2852,Z2852⟩⟩,⟨⟨(R u65 Z431 65),(R Z4613 u107 107),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u84 Z1227 84),Z5611,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2053,(R Z6843 u28 28),Z2053,Z2053⟩,⟨(R u127 (R u121 Z3057 121) 127),Z7605,(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨(R (R Z702 u94 94) u110 110),Z5042,(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R u84 (R u76 Z1440 76) 84),Z5740,(R u84 (R u76 Z1440 76) 84),(R u84 (R u76 Z1440 76) 84)⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),(R Z6972 u28 28),(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,⟨Z3425,Z7800,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4076 u100 100),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z945 84),(R Z5358 u100 100),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R Z1760 u100 100),Z6202,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u116 Z2697 116),Z7232,(R u116 Z2697 116),(R u116 Z2697 116)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4472 u100 100),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1108,(R Z5476 u107 107),Z1108,Z1108⟩,⟨(R (R (R Z1950 u46 46) u54 54) u166 166),(R Z6754 u28 28),(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z1950 u46 46) u54 54) u166 166)⟩,⟨(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184),(R Z7448 u28 28),(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184),(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u76 Z525 76),Z4695,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R u121 Z1280 121),Z5645,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u57 Z2100 57),Z6869,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u127 Z3242 127),(R Z7654 u95 95),(R u127 Z3242 127),(R u127 Z3242 127)⟩⟩,⟨⟨(R u71 Z740 71),Z5212,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1559,Z5775,Z1559,Z1559⟩,⟨Z2412,(R Z7003 u95 95),Z2412,Z2412⟩,Z3498⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z4211,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨(R u116 (R u84 Z1006 84) 116),Z5380,(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨Z1791,Z6406,Z1791,Z1791⟩,⟨Z2749,Z7274,Z2749,Z2749⟩⟩,⟨⟨(R u7 Z335 7),(R Z4507 u100 100),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1146 7),(R Z5522 u100 100),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1984 7),Z6785,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z2939 57),Z7514,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z599,Z4935,Z599,Z599⟩,⟨Z1359,(R Z5669 u100 100),Z1359,Z1359⟩,⟨(R Z2183 u110 110),(R Z6895 u74 74),(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z3318,Z7712,Z3318,Z3318⟩⟩,⟨⟨(R u76 Z796 76),(R Z5250 u100 100),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R (R Z1653 u94 94) u95 95),(R Z5807 u107 107),(R (R Z1653 u94 94) u95 95),(R (R Z1653 u94 94) u95 95)⟩,⟨(R u57 Z2512 57),(R (R Z7073 u74 74) u95 95),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3606⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3666,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z873,Z5290,Z873,Z873⟩,⟨Z1706,Z5962,Z1706,Z1706⟩,⟨(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178),(R (R Z7131 u28 28) u74 74),(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178)⟩⟩,⟨⟨Z266,Z4308,Z266,Z266⟩,⟨Z1044,Z5429,Z1044,Z1044⟩,⟨Z1879,Z6602,Z1879,Z1879⟩,⟨(R u126 Z2818 126),(R Z7357 u28 28),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z386,Z4571,Z386,Z386⟩,⟨Z1210,(R Z5588 u100 100),Z1210,Z1210⟩,⟨Z2030,Z6823,Z2030,Z2030⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7581,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z652,(R Z4999 u100 100),Z652,Z652⟩,⟨(R u84 (R u76 Z1428 76) 84),(R Z5702 u100 100),(R u84 (R u76 Z1428 76) 84),(R u84 (R u76 Z1428 76) 84)⟩,⟨(R u48 Z2253 48),(R Z6937 u95 95),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3385,(R Z7755 u28 28),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3825,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z906 84),Z5338,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1734,Z6050,Z1734,Z1734⟩,⟨(R u116 Z2645 116),Z7197,(R u116 Z2645 116),(R u116 Z2645 116)⟩⟩,⟨⟨Z295,Z4415,Z295,Z295⟩,⟨Z1075,Z5454,Z1075,Z1075⟩,⟨Z1920,(R Z6731 u74 74),Z1920,Z1920⟩,⟨(R u127 Z2856 127),Z7412,(R u127 Z2856 127),(R u127 Z2856 127)⟩⟩,⟨⟨Z457,Z4636,Z457,Z457⟩,⟨(R u57 Z1242 57),Z5615,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2078 u100 100) u112 112),(R Z6849 u95 95),(R (R Z2078 u100 100) u112 112),(R (R Z2078 u100 100) u112 112)⟩,⟨(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64) u188 188),Z7613,(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64) u188 188),(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u7 Z707 7),Z5049,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),Z5750,(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨Z2339,Z6984,Z2339,Z2339⟩,Z3441⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4088 u107 107),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z952 84),(R Z5364 u107 107),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R Z1764 u100 100),Z6322,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R u116 (R u84 Z2705 84) 116),Z7244,(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4476 u100 100),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1124 u94 94),Z5482,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z1960,Z6759,Z1960,Z1960⟩,⟨(R u116 Z2909 116),Z7463,(R u116 Z2909 116),(R u116 Z2909 116)⟩⟩,⟨⟨(R u76 Z579 76),Z4704,(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R Z5654 u100 100) u107 107),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u121 Z2126 121),Z6878,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u127 (R Z3258 u125 125) 127),Z7666,(R u127 (R Z3258 u125 125) 127),(R u127 (R Z3258 u125 125) 127)⟩⟩,⟨⟨Z758,Z5220,Z758,Z758⟩,⟨(R Z1577 u63 63),Z5780,(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R (R Z2449 u107 107) u112 112),Z7016,(R (R Z2449 u107 107) u112 112),(R (R Z2449 u107 107) u112 112)⟩,Z3505⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),Z4239,(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨(R u84 Z1010 84),(R Z5387 u107 107),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R (R Z1816 u100 100) u107 107),Z6430,(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨Z2761,Z7289,Z2761,Z2761⟩⟩,⟨⟨(R u7 Z339 7),(R Z4518 u107 107),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1161 71),(R Z5527 u100 100),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u7 Z1992 7),Z6789,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2946 57),(R Z7525 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z620,Z4949,Z620,Z620⟩,⟨Z1370,(R (R Z5675 u100 100) u107 107),Z1370,Z1370⟩,⟨Z2191,(R Z6900 u74 74),Z2191,Z2191⟩,⟨Z3325,Z7718,Z3325,Z3325⟩⟩,⟨⟨Z811,(R Z5255 u100 100),Z811,Z811⟩,⟨(R Z1658 u94 94),(R Z5814 u107 107),(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨(R u57 Z2522 57),(R Z7088 u74 74),(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3690,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z885 u20 20),Z5305,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1715,Z5986,Z1715,Z1715⟩,⟨(R u116 Z2598 116),(R (R Z7139 u74 74) u95 95),(R u116 Z2598 116),(R u116 Z2598 116)⟩⟩,⟨⟨Z270,Z4332,Z270,Z270⟩,⟨Z1051,(R Z5434 u107 107),Z1051,Z1051⟩,⟨Z1894,(R Z6713 u74 74),Z1894,Z1894⟩,⟨Z2828,Z7370,Z2828,Z2828⟩⟩,⟨⟨(R u1 Z396 1),Z4583,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u84 Z1219 84),(R Z5593 u100 100),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u48 Z2038 48),Z6831,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u57 Z3021 57),(R Z7590 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z663,(R Z5012 u107 107),Z663,Z663⟩,⟨(R u76 Z1432 76),Z5711,(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨(R u76 Z2284 76),Z6941,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3412,(R Z7765 u28 28),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3915,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z915,Z5346,Z915,Z915⟩,⟨Z1743,(R Z6110 u74 74),Z1743,Z1743⟩,⟨Z2652,Z7211,Z2652,Z2652⟩⟩,⟨⟨(R u7 Z302 7),Z4430,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1082,Z5462,Z1082,Z1082⟩,⟨Z1924,(R (R Z6738 u28 28) u74 74),Z1924,Z1924⟩,⟨(R u127 Z2865 127),Z7418,(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨(R Z462 u12 12),Z4644,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u121 Z1265 121),(R Z5623 u107 107),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R (R Z2082 u100 100) u112 112),Z6856,(R (R Z2082 u100 100) u112 112),(R (R Z2082 u100 100) u112 112)⟩,⟨(R u116 Z3114 116),Z7624,(R u116 Z3114 116),(R u116 Z3114 116)⟩⟩,⟨⟨(R u7 Z716 7),Z5198,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R (R Z1495 u94 94) u95 95) u125 125),(R Z5757 u107 107),(R (R (R Z1495 u94 94) u95 95) u125 125),(R (R (R Z1495 u94 94) u95 95) u125 125)⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z6993 u28 28),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3447⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4116,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z998 84),Z5369,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1768,Z6358,Z1768,Z1768⟩,⟨Z2719,(R Z7253 u28 28),Z2719,Z2719⟩⟩,⟨⟨(R u71 Z327 71),(R Z4484 u100 100),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1129,Z5497,Z1129,Z1129⟩,⟨(R Z1971 u110 110),Z6773,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u116 Z2916 116),Z7471,(R u116 Z2916 116),(R u116 Z2916 116)⟩⟩,⟨⟨(R u76 Z590 76),Z4716,(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R Z1336 u94 94),(R Z5659 u100 100),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2140,(R Z6887 u74 74),Z2140,Z2140⟩,⟨(R u127 (R (R Z3263 u95 95) u125 125) 127),(R Z7691 u28 28),(R u127 (R (R Z3263 u95 95) u125 125) 127),(R u127 (R (R Z3263 u95 95) u125 125) 127)⟩⟩,⟨⟨(R u48 Z773 48),Z5237,(R u48 Z773 48),(R u48 Z773 48)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z5786,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u48 Z2472 48),(R Z7045 u74 74),(R u48 Z2472 48),(R u48 Z2472 48)⟩,Z3521⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4247,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u116 (R u84 Z1014 84) 116),Z5394,(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨Z1822,Z6502,Z1822,Z1822⟩,⟨(R Z2769 u125 125),Z7301,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u7 Z343 7),Z4535,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u71 Z1174 71),Z5540,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u7 Z1997 7),(R Z6796 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2951 121),(R Z7533 u95 95),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z628,Z4964,Z628,Z628⟩,⟨(R Z1388 u95 95),(R Z5681 u100 100),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨Z2198,Z6912,Z2198,Z2198⟩,⟨Z3353,(R (R Z7736 u28 28) u95 95),Z3353,Z3353⟩⟩,⟨⟨(R u1 Z823 1),Z5266,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u1 Z1672 1),Z5833,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2538 121),(R Z7100 u74 74),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3645,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z851 65),Z5274,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1694 65),Z5857,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2548 121),(R (R Z7118 u28 28) u74 74),(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4272,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1024,Z5406,Z1024,Z1024⟩,⟨Z1831,Z6530,Z1831,Z1831⟩,⟨(R u126 Z2806 126),(R Z7333 u28 28),(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u71 Z364 71),Z4547,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1196,(R Z5557 u107 107),Z1196,Z1196⟩,⟨(R u71 Z2016 71),Z6810,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2957 121),Z7548,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z637,Z4989,Z637,Z637⟩,⟨(R Z1393 u95 95),(R Z5693 u100 100),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2242,(R Z6923 u95 95),Z2242,Z2242⟩,⟨Z3373,(R Z7747 u28 28),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3753,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z897,Z5316,Z897,Z897⟩,⟨Z1724,Z6006,Z1724,Z1724⟩,⟨Z2632,(R Z7155 u74 74),Z2632,Z2632⟩⟩,⟨⟨Z288,Z4362,Z288,Z288⟩,⟨Z1060,(R (R Z5445 u100 100) u107 107),Z1060,Z1060⟩,⟨Z1902,Z6723,Z1902,Z1902⟩,⟨(R Z2849 u63 63),Z7383,(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4603 u107 107),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1224,Z5602,Z1224,Z1224⟩,⟨Z2046,(R Z6840 u28 28),Z2046,Z2046⟩,⟨(R u127 (R u121 Z3045 121) 127),(R Z7596 u28 28),(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨Z680,(R Z5027 u107 107),Z680,Z680⟩,⟨(R u84 (R u76 Z1437 76) 84),(R Z5723 u107 107),(R u84 (R u76 Z1437 76) 84),(R u84 (R u76 Z1437 76) 84)⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),Z6964,(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,⟨Z3420,(R Z7782 u95 95),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4056,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z940 u20 20),(R (R Z5354 u100 100) u107 107),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1757,(R Z6150 u74 74),Z1757,Z1757⟩,⟨Z2665,Z7222,Z2665,Z2665⟩⟩,⟨⟨(R u7 Z315 7),Z4463,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),Z5470,(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),(R Z6744 u74 74),(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,⟨Z2878,Z7439,Z2878,Z2878⟩⟩,⟨⟨Z519,Z4686,Z519,Z519⟩,⟨(R u121 Z1276 121),Z5639,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u57 Z2093 57),Z6864,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u126 Z3201 126),(R Z7647 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u7 Z725 7),Z5206,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1555,Z5765,Z1555,Z1555⟩,⟨(R u48 Z2405 48),(R Z6998 u28 28),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3489⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4205 u100 100),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u116 (R u84 Z1003 84) 116),Z5377,(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨Z1777,Z6386,Z1777,Z1777⟩,⟨(R (R (R Z2743 u54 54) u61 61) u181 181),Z7268,(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R (R Z2743 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4504 u100 100),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1141 7),(R Z5509 u100 100),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z1976 u110 110),Z6782,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u116 Z2923 116),Z7495,(R u116 Z2923 116),(R u116 Z2923 116)⟩⟩,⟨⟨(R u76 (R Z595 u74 74) 76),Z4931,(R u76 (R Z595 u74 74) 76),(R u76 (R Z595 u74 74) 76)⟩,⟨Z1352,(R Z5666 u100 100),Z1352,Z1352⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R Z6892 u74 74) u95 95),(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,⟨(R u126 Z3303 126),(R Z7699 u95 95),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z787,(R Z5247 u100 100),Z787,Z787⟩,⟨Z1650,(R Z5803 u107 107),Z1650,Z1650⟩,⟨(R (R (R u48 (R Z2480 u46 46) 48) u64 64) u176 176),(R Z7061 u74 74),(R (R (R u48 (R Z2480 u46 46) 48) u64 64) u176 176),(R (R (R u48 (R Z2480 u46 46) 48) u64 64) u176 176)⟩,Z3547⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3661,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z859,(R Z5281 u107 107),Z859,Z859⟩,⟨(R u65 Z1701 65),Z5866,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2560,(R Z7123 u74 74),Z2560,Z2560⟩⟩,⟨⟨Z261,Z4305,Z261,Z261⟩,⟨Z1032,Z5413,Z1032,Z1032⟩,⟨Z1873,(R Z6554 u28 28),Z1873,Z1873⟩,⟨(R u126 Z2813 126),Z7348,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u71 Z368 71),Z4560,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1205 u20 20),Z5582,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u71 Z2022 71),Z6814,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R u121 Z2964 121) u125 125),Z7572,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z647,(R Z4994 u100 100),Z647,Z647⟩,⟨Z1424,(R Z5698 u100 100),Z1424,Z1424⟩,⟨(R u48 Z2247 48),Z6933,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3380,(R Z7751 u28 28),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3822,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z903 84),Z5323,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1729,Z6026,Z1729,Z1729⟩,⟨(R u116 Z2640 116),Z7181,(R u116 Z2640 116),(R u116 Z2640 116)⟩⟩,⟨⟨Z292,(R Z4376 u100 100),Z292,Z292⟩,⟨Z1072,(R Z5450 u100 100),Z1072,Z1072⟩,⟨Z1911,Z6727,Z1911,Z1911⟩,⟨(R u127 Z2853 127),(R Z7402 u95 95),(R u127 Z2853 127),(R u127 Z2853 127)⟩⟩,⟨⟨(R Z436 u74 74),(R Z4614 u107 107),(R Z436 u74 74),(R Z436 u74 74)⟩,⟨Z1232,Z5612,Z1232,Z1232⟩,⟨Z2059,(R Z6844 u28 28),Z2059,Z2059⟩,⟨(R u121 Z3059 121),Z7607,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R (R (R Z703 u74 74) u94 94) u110 110),Z5044,(R (R (R Z703 u74 74) u94 94) u110 110),(R (R (R Z703 u74 74) u94 94) u110 110)⟩,⟨Z1447,Z5741,Z1447,Z1447⟩,⟨Z2332,Z6976,Z2332,Z2332⟩,⟨Z3427,Z7808,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4080,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z947 84),(R Z5359 u100 100),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R Z1761 u100 100),Z6206,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u116 (R u84 Z2699 84) 116),Z7241,(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4473 u100 100),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1114,(R Z5477 u107 107),Z1114,Z1114⟩,⟨Z1951,Z6756,Z1951,Z1951⟩,⟨(R (R (R Z2902 u54 54) u64 64) u184 184),(R Z7454 u95 95),(R (R (R Z2902 u54 54) u64 64) u184 184),(R (R (R Z2902 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R Z545 u107 107),Z4699,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1282,Z5648,Z1282,Z1282⟩,⟨(R u121 Z2115 121),Z6873,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u127 Z3243 127),(R Z7656 u95 95),(R u127 Z3243 127),(R u127 Z3243 127)⟩⟩,⟨⟨(R u71 Z742 71),(R Z5213 u107 107),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1564,Z5776,Z1564,Z1564⟩,⟨(R Z2427 u63 63),(R Z7004 u95 95),(R Z2427 u63 63),(R Z2427 u63 63)⟩,Z3500⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4212,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u84 Z1007 84),(R Z5382 u107 107),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R (R Z1813 u100 100) u107 107),(R Z6410 u28 28),(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨Z2755,Z7275,Z2755,Z2755⟩⟩,⟨⟨(R u7 Z336 7),(R Z4508 u100 100),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1148 7),(R (R Z5523 u100 100) u107 107),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u7 Z1986 7),Z6786,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z2940 57),Z7515,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z609,(R Z4940 u100 100),Z609,Z609⟩,⟨Z1361,(R Z5670 u100 100),Z1361,Z1361⟩,⟨(R (R Z2185 u74 74) u110 110),(R Z6896 u74 74),(R (R Z2185 u74 74) u110 110),(R (R Z2185 u74 74) u110 110)⟩,⟨Z3319,Z7713,Z3319,Z3319⟩⟩,⟨⟨Z798,(R Z5252 u100 100),Z798,Z798⟩,⟨(R (R Z1654 u94 94) u95 95),(R Z5808 u107 107),(R (R Z1654 u94 94) u95 95),(R (R Z1654 u94 94) u95 95)⟩,⟨(R u57 Z2515 57),(R Z7075 u74 74),(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3608⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3668,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z881,Z5298,Z881,Z881⟩,⟨Z1712,Z5970,Z1712,Z1712⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R Z7132 u28 28) u74 74),(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩⟩,⟨⟨Z267,Z4316,Z267,Z267⟩,⟨Z1046,(R Z5431 u100 100),Z1046,Z1046⟩,⟨Z1885,Z6614,Z1885,Z1885⟩,⟨Z2821,(R Z7359 u28 28),Z2821,Z2821⟩⟩,⟨⟨Z387,Z4576,Z387,Z387⟩,⟨Z1212,(R (R Z5589 u100 100) u107 107),Z1212,Z1212⟩,⟨(R u48 Z2032 48),Z6824,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7582,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z653,(R Z5000 u100 100),Z653,Z653⟩,⟨(R u84 Z1429 84),(R Z5703 u100 100),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u48 Z2254 48),Z6938,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3386,(R Z7759 u28 28),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3854,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z908,(R Z5340 u100 100),Z908,Z908⟩,⟨Z1735,(R Z6062 u28 28),Z1735,Z1735⟩,⟨(R u116 Z2647 116),Z7208,(R u116 Z2647 116),(R u116 Z2647 116)⟩⟩,⟨⟨Z296,Z4416,Z296,Z296⟩,⟨Z1076,Z5458,Z1076,Z1076⟩,⟨Z1921,(R Z6733 u74 74),Z1921,Z1921⟩,⟨(R u127 Z2859 127),(R Z7413 u28 28),(R u127 Z2859 127),(R u127 Z2859 127)⟩⟩,⟨⟨Z459,Z4640,Z459,Z459⟩,⟨(R u57 Z1244 57),(R Z5617 u107 107),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R Z2079 u100 100),(R Z6850 u95 95),(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),Z7614,(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u7 Z710 7),Z5052,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),(R Z5753 u107 107),(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨(R (R Z2342 u110 110) u125 125),Z6985,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3443⟩⟩,⟨⟨⟨(R Z87 u74 74),Z4098,(R Z87 u74 74),(R Z87 u74 74)⟩,⟨Z958,Z5365,Z958,Z958⟩,⟨Z1765,Z6326,Z1765,Z1765⟩,⟨(R u116 (R u84 Z2707 84) 116),(R Z7250 u28 28),(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4478 u100 100) u107 107),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1126 u94 94),Z5486,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z1963,Z6760,Z1963,Z1963⟩,⟨(R u116 Z2910 116),Z7468,(R u116 Z2910 116),(R u116 Z2910 116)⟩⟩,⟨⟨(R u76 Z580 76),Z4711,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R Z5655 u100 100),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u121 Z2128 121),(R Z6884 u74 74),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u127 (R (R Z3259 u95 95) u125 125) 127),Z7668,(R u127 (R (R Z3259 u95 95) u125 125) 127),(R u127 (R (R Z3259 u95 95) u125 125) 127)⟩⟩,⟨⟨Z761,(R Z5223 u100 100),Z761,Z761⟩,⟨(R Z1579 u63 63),Z5781,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u48 Z2459 48),Z7017,(R u48 Z2459 48),(R u48 Z2459 48)⟩,Z3506⟩⟩,⟨⟨⟨(R u84 (R u76 Z181 76) 84),Z4243,(R u84 (R u76 Z181 76) 84),(R u84 (R u76 Z181 76) 84)⟩,⟨(R u116 (R u84 Z1011 84) 116),(R Z5388 u107 107),(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨(R Z1817 u107 107),Z6434,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2764,(R Z7297 u28 28),Z2764,Z2764⟩⟩,⟨⟨(R u7 Z340 7),(R Z4520 u107 107),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1165 71),(R Z5528 u100 100),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u7 Z1993 7),Z6790,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2947 57),(R Z7526 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z621,Z4950,Z621,Z621⟩,⟨Z1375,(R (R Z5676 u100 100) u107 107),Z1375,Z1375⟩,⟨Z2194,Z6901,Z2194,Z2194⟩,⟨Z3326,Z7723,Z3326,Z3326⟩⟩,⟨⟨(R u1 Z814 1),(R Z5256 u100 100),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1659,Z5825,Z1659,Z1659⟩,⟨(R u57 Z2524 57),(R Z7090 u74 74),(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3691,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z887 u20 20),Z5307,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1717,(R Z5990 u28 28),Z1717,Z1717⟩,⟨(R u116 Z2602 116),(R Z7145 u74 74),(R u116 Z2602 116),(R u116 Z2602 116)⟩⟩,⟨⟨Z272,(R Z4334 u107 107),Z272,Z272⟩,⟨Z1053,Z5437,Z1053,Z1053⟩,⟨Z1896,Z6716,Z1896,Z1896⟩,⟨Z2829,Z7372,Z2829,Z2829⟩⟩,⟨⟨(R u1 Z398 1),Z4584,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u84 Z1220 84),(R Z5594 u100 100),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u48 Z2041 48),Z6833,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u57 Z3022 57),(R Z7591 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),Z5015,(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨Z1433,Z5713,Z1433,Z1433⟩,⟨(R (R (R Z2289 u100 100) u107 107) u112 112),(R Z6949 u28 28),(R (R (R Z2289 u100 100) u107 107) u112 112),(R (R (R Z2289 u100 100) u107 107) u112 112)⟩,⟨Z3413,(R Z7770 u95 95),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z3927 u100 100),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z917,Z5348,Z917,Z917⟩,⟨Z1744,(R Z6126 u74 74),Z1744,Z1744⟩,⟨Z2655,(R Z7217 u28 28),Z2655,Z2655⟩⟩,⟨⟨(R u7 Z304 7),Z4440,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1088,(R Z5464 u107 107),Z1088,Z1088⟩,⟨Z1925,(R Z6740 u74 74),Z1925,Z1925⟩,⟨(R u127 Z2866 127),Z7428,(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨(R Z464 u12 12),Z4675,(R Z464 u12 12),(R Z464 u12 12)⟩,⟨(R u121 Z1268 121),Z5626,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2083,Z6858,Z2083,Z2083⟩,⟨(R u116 Z3115 116),(R Z7633 u28 28),(R u116 Z3115 116),(R u116 Z3115 116)⟩⟩,⟨⟨(R u7 Z719 7),Z5202,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R (R Z1496 u94 94) u95 95) u125 125),(R Z5758 u107 107),(R (R (R Z1496 u94 94) u95 95) u125 125),(R (R (R Z1496 u94 94) u95 95) u125 125)⟩,⟨(R Z2347 u125 125),(R Z6994 u28 28),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3469⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4191,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z999 84),Z5370,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1770,(R Z6362 u28 28),Z1770,Z1770⟩,⟨Z2731,(R Z7259 u95 95),Z2731,Z2731⟩⟩,⟨⟨(R u71 Z328 71),(R Z4490 u100 100),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1132 7),Z5501,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z1972 u110 110),Z6774,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u116 Z2917 116),Z7474,(R u116 Z2917 116),(R u116 Z2917 116)⟩⟩,⟨⟨(R u76 Z591 76),Z4722,(R u76 Z591 76),(R u76 Z591 76)⟩,⟨(R (R Z1337 u74 74) u94 94),(R Z5660 u100 100),(R (R Z1337 u74 74) u94 94),(R (R Z1337 u74 74) u94 94)⟩,⟨Z2145,(R Z6888 u74 74),Z2145,Z2145⟩,⟨(R u127 (R u126 Z3291 126) 127),(R Z7692 u28 28),(R u127 (R u126 Z3291 126) 127),(R u127 (R u126 Z3291 126) 127)⟩⟩,⟨⟨(R u48 Z774 48),Z5239,(R u48 Z774 48),(R u48 Z774 48)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R Z5790 u107 107),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R (R (R u48 (R Z2475 u46 46) 48) u64 64) u176 176),(R Z7047 u74 74),(R (R (R u48 (R Z2475 u46 46) 48) u64 64) u176 176),(R (R (R u48 (R Z2475 u46 46) 48) u64 64) u176 176)⟩,Z3522⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4248,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u116 (R u84 Z1015 84) 116),Z5395,(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨Z1823,Z6506,Z1823,Z1823⟩,⟨(R Z2770 u125 125),Z7314,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u7 Z344 7),Z4539,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1177 u95 95),Z5545,(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨(R u71 Z2007 71),(R Z6797 u95 95),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2952 121),(R Z7535 u95 95),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z629,Z4976,Z629,Z629⟩,⟨(R Z1389 u95 95),(R Z5682 u100 100),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨Z2204,Z6913,Z2204,Z2204⟩,⟨Z3355,(R (R Z7737 u28 28) u95 95),Z3355,Z3355⟩⟩,⟨⟨(R u65 Z843 65),(R Z5268 u107 107),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u1 Z1677 1),Z5835,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u121 Z2541 121),(R Z7101 u74 74),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3639⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37721 ok37721)
