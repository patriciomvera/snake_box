import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s42822 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3440993) (lf 122052770775110) (lf 155653)) (node (lf 2886000675) (lf 1035926877187293236) (lf 2886000675) (lf 2886000675)) (node (lf 14027366537) (lf 8855446081551400173658) (lf 14027366537) (lf 14027366537)) (node (lf 1630361895557480490) (lf 134701986414640) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 112711552966797) (lf 15301927012) (lf 112711552966797) (lf 112711552966797)) (node (lf 101166882275492) (lf 131953610063926) (lf 101166882275492) (lf 101166882275492)) (node (lf 62128917192783) (lf 1130517864806744072) (lf 62128917192783) (lf 62128917192783)) (node (lf 2023635) (lf 8191020976244990836744) (lf 2023635) (lf 2023635))) (node (node (lf 99516339658901) (lf 981868290106933272) (lf 99516339658901) (lf 99516339658901)) (node (lf 1080961229026328720) (lf 1080987063388209210) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 1761493) (lf 1130491477466808342) (lf 1761493) (lf 1761493)) (node (lf 3252619) (lf 828750302432985110) (lf 3252619) (lf 3252619))) (node (node (lf 1270046982634954770) (lf 85770363551772) (lf 1270046982634954770) (lf 1270046982634954770)) (node (lf 483373) (lf 16107159664) (lf 483373) (lf 483373)) (node (lf 17248821471) (lf 1103475378200330276) (lf 17248821471) (lf 17248821471)) (node (lf 3162411) (lf 101166210678822) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1597603) (lf 3441003) (lf 1597603) (lf 1597603)) (node (lf 55528894275619) (lf 8486421107193269551156) (lf 55528894275619) (lf 55528894275619)) (node (lf 120410282221763) (lf 1117015860944126048) (lf 120410282221763) (lf 120410282221763)) (node (lf 69826438324303) (lf 134706147819630) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 927837191354318982) (lf 8412417942723020161048) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 11544125602) (lf 9150566945342316298294) (lf 11544125602) (lf 11544125602)) (node (lf 16175079633) (lf 1130494775330652172) (lf 16175079633) (lf 16175079633)) (node (lf 8121147479) (lf 7674701293364533772296) (lf 8121147479) (lf 8121147479))) (node (node (lf 1252030384833749010) (lf 774704901707366428) (lf 1252030384833749010) (lf 1252030384833749010)) (node (lf 3557187605) (lf 123158993305676) (lf 3557187605) (lf 3557187605)) (node (lf 1558297154224275530) (lf 1103496267982045206) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3326217) (lf 8191237156723686408214) (lf 3326217) (lf 3326217))) (node (node (lf 2214830107) (lf 94565114003500) (lf 2214830107) (lf 2214830107)) (node (lf 105015575691422) (lf 112158642618444) (lf 105015575691422) (lf 105015575691422)) (node (lf 15504023779) (lf 1130534359360454692) (lf 15504023779) (lf 15504023779)) (node (lf 3277117) (lf 101166479114282) (lf 3277117) (lf 3277117)))) (node (node (node (lf 13221568645) (lf 3408249) (lf 13221568645) (lf 13221568645)) (node (lf 12148056197) (lf 8855419039062914973748) (lf 12148056197) (lf 12148056197)) (node (lf 112713566560397) (lf 9150666050922397696102) (lf 112713566560397) (lf 112713566560397)) (node (lf 62129454063665) (lf 1103503967650562116) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 3422773267) (lf 100065759117336) (lf 3422773267) (lf 3422773267)) (node (lf 97318390243469) (lf 14227767354) (lf 97318390243469) (lf 97318390243469)) (node (lf 14698602707) (lf 1130534357749841932) (lf 14698602707) (lf 14698602707)) (node (lf 206716307161192) (lf 7674512144379207122956) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 1253401) (lf 981870486714007580) (lf 1253401) (lf 1253401)) (node (lf 11437512784544503578646) (lf 125358687682646) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 14832738461) (lf 137999044624410) (lf 14832738461) (lf 14832738461)) (node (lf 3162391) (lf 855785095008075808) (lf 3162391) (lf 3162391))) (node (node (lf 990878240020267148) (lf 8855355984270085161004) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 55531042086981) (lf 9150621005030519259220) (lf 55531042086981) (lf 55531042086981)) (node (lf 9003074083391570215076) (lf 1103503965637296166) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3342663) (lf 999906881764573252) (lf 3342663) (lf 3342663)))) (node (node (node (lf 17716936713) (lf 10470088732) (lf 17716936713) (lf 17716936713)) (node (lf 15503515811) (lf 12214288438) (lf 15503515811) (lf 15503515811)) (node (lf 6376005711) (lf 1103473177297993736) (lf 6376005711) (lf 6376005711)) (node (lf 1153054011731607728) (lf 134703731245130) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 29139004497941) (lf 918817893981454360) (lf 29139004497941) (lf 29139004497941)) (node (lf 16040452263) (lf 1008922871206674490) (lf 16040452263) (lf 16040452263)) (node (lf 9003002017000365523092) (lf 1130507970007253012) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1941725) (lf 855760901994168332) (lf 1941725) (lf 1941725))) (node (node (lf 10268893321) (lf 10470015004) (lf 10268893321) (lf 10268893321)) (node (lf 9076653868811560468630) (lf 131956428636256) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123710025162911) (lf 138001058627616) (lf 123710025162911) (lf 123710025162911)) (node (lf 3244321) (lf 101166076461092) (lf 3244321) (lf 3244321))) (node (node (lf 1297089471455658008) (lf 8486529189186280128556) (lf 1297089471455658008) (lf 1297089471455658008)) (node (lf 15369674949) (lf 8486511197877514797142) (lf 15369674949) (lf 15369674949)) (node (lf 135255434215590) (lf 134701583761450) (lf 135255434215590) (lf 135255434215590)) (node (lf 3359063) (lf 8191237178713918963774) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 548883) (lf 3391845) (lf 999913473465630800) (lf 548883)) (node (lf 87650737709102135901454371) (lf 116560312827956) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 1663051) (lf 1035947768177016922) (lf 1663051) (lf 1663051)) (node (lf 15906676941) (lf 138001461477438) (lf 15906676941) (lf 15906676941))) (node (node (lf 918828892453732493) (lf 16644104312) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 101166882259080) (lf 8043699250522946633782) (lf 101166882259080) (lf 101166882259080)) (node (lf 12396716473473078771788) (lf 137997836943368) (lf 12396716473473078771788) (lf 12396716473473078771788)) (node (lf 2056371) (lf 828750301493461000) (lf 2056371) (lf 2056371))) (node (node (lf 117108525670533) (lf 1008889887871205400) (lf 117108525670533) (lf 117108525670533)) (node (lf 3557187619) (lf 126450951569466) (lf 3557187619) (lf 3557187619)) (node (lf 2040023) (lf 1130494776001740822) (lf 2040023) (lf 2040023)) (node (lf 3326211) (lf 738672809240461334) (lf 3326211) (lf 3326211))) (node (node (lf 87421711769747) (lf 98967589650476) (lf 87421711769747) (lf 87421711769747)) (node (lf 368669) (lf 963882477557563468) (lf 368669) (lf 368669)) (node (lf 15101304993) (lf 134702523777060) (lf 15101304993) (lf 15101304993)) (node (lf 3178801) (lf 8781505954281794551846) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1409359877) (lf 3309935) (lf 1409359877) (lf 1409359877)) (node (lf 10773348927599370608674) (lf 8412670159695316156468) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 119860593524939) (lf 8855473108646722584676) (lf 119860593524939) (lf 119860593524939)) (node (lf 132507192058063) (lf 138001460543550) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 14026940557) (lf 9150287705672744402968) (lf 14026940557) (lf 14026940557)) (node (lf 3288703019) (lf 8486529194683838267446) (lf 3288703019) (lf 3288703019)) (node (lf 5839167571) (lf 1130500272888872972) (lf 5839167571) (lf 5839167571)) (node (lf 8523800631) (lf 5534689831825006821388) (lf 8523800631) (lf 8523800631))) (node (node (lf 100615582834835) (lf 98966515908636) (lf 100615582834835) (lf 100615582834835)) (node (lf 99517816152213) (lf 131955086458956) (lf 99517816152213) (lf 99517816152213)) (node (lf 9224371956933029675210) (lf 137998776467478) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3260685) (lf 1071939182069088278) (lf 3260685) (lf 3260685))) (node (node (lf 2214830093) (lf 112161729380396) (lf 2214830093) (lf 2214830093)) (node (lf 5033730115) (lf 8043744303011894837332) (lf 5033730115) (lf 5033730115)) (node (lf 15504007331) (lf 134702523793446) (lf 15504007331) (lf 15504007331)) (node (lf 3309887) (lf 882806693846089776) (lf 3309887) (lf 3309887)))) (node (node (node (lf 11074183301) (lf 3506553) (lf 11074183301) (lf 11074183301)) (node (lf 125906229502117) (lf 8855446060660679245876) (lf 125906229502117) (lf 125906229502117)) (node (lf 121510062301325) (lf 136347898544234) (lf 121510062301325) (lf 121510062301325)) (node (lf 1657386792259289136) (lf 138002265882694) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 14161191059) (lf 112160387203096) (lf 14161191059) (lf 14161191059)) (node (lf 1062946280693907620) (lf 15301640250) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 14698569875) (lf 1103469879568367636) (lf 14698569875) (lf 14698569875)) (node (lf 17249018103) (lf 828752500785184780) (lf 17249018103) (lf 17249018103))) (node (node (lf 18143619751945) (lf 1116978477548388380) (lf 18143619751945) (lf 18143619751945)) (node (lf 101717107957911) (lf 136353804124246) (lf 101717107957911) (lf 101717107957911)) (node (lf 53332690001999) (lf 134700510019610) (lf 53332690001999) (lf 53332690001999)) (node (lf 3293463) (lf 101165808025632) (lf 3293463) (lf 3293463))) (node (node (lf 12819112095) (lf 8043744281021662281772) (lf 12819112095) (lf 12819112095)) (node (lf 11953868503918561476612) (lf 116556689129556) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 61029942616135) (lf 1103512761730449446) (lf 61029942616135) (lf 61029942616135)) (node (lf 3342667) (lf 12348883014) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1253513) (lf 954863185621057590) (lf 1253513) (lf 1253513)) (node (lf 8486322024707295297670) (lf 1008906378532044854) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7449731147) (lf 1103478674856214536) (lf 7449731147) (lf 7449731147)) (node (lf 974899) (lf 134704133898320) (lf 974899) (lf 974899))) (node (node (lf 46732801155093) (lf 8486457120597125791768) (lf 46732801155093) (lf 46732801155093)) (node (lf 20401496108) (lf 981902372551442490) (lf 20401496108) (lf 20401496108)) (node (lf 47834326425623) (lf 137998641971220) (lf 47834326425623) (lf 47834326425623)) (node (lf 1720444884563640382) (lf 828750302298767380) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 10268876937) (lf 954848890023739420) (lf 10268876937) (lf 10268876937)) (node (lf 12416639129) (lf 15301689444) (lf 12416639129) (lf 12416639129)) (node (lf 8265145767599913156766) (lf 1130511269347491872) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3178789) (lf 7674701308757696561188) (lf 3178789) (lf 3178789))) (node (node (lf 123705863954589) (lf 9150620983040286703660) (lf 123705863954589) (lf 123705863954589)) (node (lf 117111747289221) (lf 8486529212276024311894) (lf 117111747289221) (lf 117111747289221)) (node (lf 66527500755045) (lf 138001058758704) (lf 66527500755045) (lf 66527500755045)) (node (lf 3359067) (lf 999903577189695550) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1204357) (lf 3359079) (lf 1204357) (lf 1204357)) (node (lf 15235063971) (lf 125356405981236) (lf 15235063971) (lf 15235063971)) (node (lf 58829174300739) (lf 1117012562409242714) (lf 58829174300739) (lf 58829174300739)) (node (lf 1957999) (lf 134703731900490) (lf 1957999) (lf 1957999))) (node (node (lf 1433745) (lf 1008923973335646294) (lf 1433745) (lf 1433745)) (node (lf 1342104577746755618) (lf 918834387998048310) (lf 1342104577746755618) (lf 1342104577746755618)) (node (lf 132505178595533) (lf 1130484879725854732) (lf 132505178595533) (lf 132505178595533)) (node (lf 9224480056518695862450) (lf 8191102041038283653128) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 7822122132367603810436) (lf 9150611964845915668504) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12282405043) (lf 131948912394298) (lf 12282405043) (lf 12282405043)) (node (lf 1745049) (lf 1130500273559961622) (lf 1745049) (lf 1745049)) (node (lf 3514795) (lf 882806692101259286) (lf 3514795) (lf 3514795))) (node (node (lf 86871888846994) (lf 810742499382820908) (lf 86871888846994) (lf 86871888846994)) (node (lf 174826577150006) (lf 8855464088253328293964) (lf 174826577150006) (lf 174826577150006)) (node (lf 9445746397716005126304) (lf 134701180829732) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3309873) (lf 909818391173873702) (lf 3309873) (lf 3309873)))) (node (node (node (lf 2483134469) (lf 3482023) (lf 2483134469) (lf 2483134469)) (node (lf 12148056227) (lf 9150539922645040398388) (lf 12148056227) (lf 12148056227)) (node (lf 44535388921925) (lf 1117018059967381604) (lf 44535388921925) (lf 44535388921925)) (node (lf 1080995317645164718) (lf 134702925938750) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 11879587985) (lf 9150359763266782461976) (lf 11879587985) (lf 11879587985)) (node (lf 3020251149) (lf 1035927976967716918) (lf 3020251149) (lf 3020251149)) (node (lf 6107619411) (lf 1130511268005314572) (lf 6107619411) (lf 6107619411)) (node (lf 16712130791) (lf 6124985642184786214924) (lf 16712130791) (lf 16712130791))) (node (node (lf 118208171532435) (lf 8855247889082935050268) (lf 118208171532435) (lf 118208171532435)) (node (lf 9002839869819446395028) (lf 125358553464916) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 15101305051) (lf 1130494776270176282) (lf 15101305051) (lf 15101305051)) (node (lf 3211535) (lf 936849887898239002) (lf 3211535) (lf 3211535))) (node (node (lf 121506572230797) (lf 125355869110316) (lf 121506572230797) (lf 121506572230797)) (node (lf 14161584323) (lf 8265123246295321624660) (lf 14161584323) (lf 14161584323)) (node (lf 57731139018789) (lf 1103489671985922086) (lf 57731139018789) (lf 57731139018789)) (node (lf 3195205) (lf 104465953243198) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1122439) (lf 3416479) (lf 1122439) (lf 1122439)) (node (lf 1368103) (lf 9150611980239078457396) (lf 1368103) (lf 1368103)) (node (lf 8117504253868195217548) (lf 1130484879457419272) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 141303419363505) (lf 138003608223814) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 12013756563) (lf 125354526933016) (lf 12013756563) (lf 12013756563)) (node (lf 11879702699) (lf 16643981370) (lf 11879702699) (lf 11879702699)) (node (lf 186922681647124) (lf 1103473178103300116) (lf 186922681647124) (lf 186922681647124)) (node (lf 2105595) (lf 792710507210866700) (lf 2105595) (lf 2105595))) (node (node (lf 1261025489527668744) (lf 117658213859356) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 105015642841239) (lf 126458467762266) (lf 105015642841239) (lf 105015642841239)) (node (lf 69825364451407) (lf 1130493677161185312) (lf 69825364451407) (lf 69825364451407)) (node (lf 3162395) (lf 855771897110446112) (lf 3162395) (lf 3162395))) (node (node (lf 14966579355) (lf 963864886713696300) (lf 14966579355) (lf 14966579355)) (node (lf 13758931139) (lf 8265123247394833252438) (lf 13758931139) (lf 13758931139)) (node (lf 61029808136231) (lf 134702523826218) (lf 61029808136231) (lf 61029808136231)) (node (lf 3244369) (lf 999913478834339920) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1207006483456303108) (lf 119855827861562) (lf 1207006483456303108) (lf 1207006483456303108)) (node (lf 12416589991) (lf 112162400469046) (lf 12416589991) (lf 12416589991)) (node (lf 14027448523) (lf 1103486371437723656) (lf 14027448523) (lf 14027448523)) (node (lf 1666396739890462770) (lf 134705073422430) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 83417800140907063963435012) (lf 954846692342661144) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 20402012209) (lf 1008926169741606970) (lf 20402012209) (lf 20402012209)) (node (lf 12618104422856248672278) (lf 1103503964429336596) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 17249018081) (lf 855785094202769428) (lf 17249018081) (lf 17249018081))) (node (node (lf 12416458905) (lf 963856090620674076) (lf 12416458905) (lf 12416458905)) (node (lf 1116994424628740248) (lf 15435907174) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 1004422578034032798) (lf 1130514567882424352) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3309861) (lf 828755801064947750) (lf 3309861) (lf 3309861))) (node (node (lf 725166411895472272) (lf 94566456573996) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 56630687883331) (lf 8855473100950141190230) (lf 56630687883331) (lf 56630687883331)) (node (lf 1621361843598311524) (lf 134701986136112) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3490139) (lf 936853183077679166) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 1335431) (lf 3211625) (lf 1335431) (lf 1335431)) (node (lf 12013887651) (lf 136351522422836) (lf 12013887651) (lf 12013887651)) (node (lf 12175328513094859710530) (lf 8855464099248444571744) (lf 12175328513094859710530) (lf 12175328513094859710530)) (node (lf 69826572574823) (lf 134705074077790) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1695879) (lf 126452897923174) (lf 1695879) (lf 1695879)) (node (lf 96218878664867) (lf 8486466144289054965814) (lf 96218878664867) (lf 96218878664867)) (node (lf 16174948557) (lf 1103469879031496716) (lf 16174948557) (lf 16174948557)) (node (lf 2007221) (lf 936849886690279432) (lf 2007221) (lf 2007221))) (node (node (lf 7822230220957885309060) (lf 1080947480969691160) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 12282388627) (lf 131949851967546) (lf 12282388627) (lf 12282388627)) (node (lf 1117015867253227672) (lf 1130511268676403222) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 3211529) (lf 101165136936982) (lf 3211529) (lf 3211529))) (node (node (lf 119857371898002) (lf 963864884029112364) (lf 119857371898002) (lf 119857371898002)) (node (lf 105015575691422) (lf 9150621000632472748108) (lf 105015575691422) (lf 105015575691422)) (node (lf 6778806307) (lf 1130517866685792292) (lf 6778806307) (lf 6778806307)) (node (lf 3408183) (lf 8781650069469870669862) (lf 3408183) (lf 3408183)))) (node (node (node (lf 4630814725) (lf 3506547) (lf 4630814725) (lf 4630814725)) (node (lf 125906229436579) (lf 8855401024664405458996) (lf 125906229436579) (lf 125906229436579)) (node (lf 1495239061920104460) (lf 1117018060370149476) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 1974385) (lf 134703328313412) (lf 1974385) (lf 1974385))) (node (node (lf 1543675923) (lf 810731502924365848) (lf 1543675923) (lf 1543675923)) (node (lf 97318390292645) (lf 1116992771199942710) (lf 97318390292645) (lf 97318390292645)) (node (lf 14430150867) (lf 1103496267310956556) (lf 14430150867) (lf 14430150867)) (node (lf 16577781943) (lf 7010429357724455305228) (lf 16577781943) (lf 16577781943))) (node (node (lf 7895918115861830975622) (lf 7527091322972686172188) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 34638307581975) (lf 136353669906516) (lf 34638307581975) (lf 34638307581975)) (node (lf 15101305037) (lf 138001058578458) (lf 15101305037) (lf 15101305037)) (node (lf 3326223) (lf 7010501426313609642016) (lf 3326223) (lf 3326223))) (node (node (lf 121506572181645) (lf 136350985551916) (lf 121506572181645) (lf 121506572181645)) (node (lf 1017928978064244931) (lf 8855464092651374805076) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 1603338648727093284) (lf 1103492970520854566) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3211591) (lf 104465953521726) (lf 3211591) (lf 3211591)))) (node (node (node (lf 145137145552900) (lf 3441023) (lf 145137145552900) (lf 145137145552900)) (node (lf 1324114369164140578) (lf 9150620987438333214772) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 8707854109071898083468) (lf 1130488177992351752) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1153054011731837136) (lf 138004682096710) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 15944596496403) (lf 136349643374616) (lf 15944596496403) (lf 15944596496403)) (node (lf 11745452199) (lf 1035940071326974010) (lf 11745452199) (lf 11745452199)) (node (lf 14295916693) (lf 1130500273425743892) (lf 14295916693) (lf 14295916693)) (node (lf 2105581) (lf 936849886958714892) (lf 2105581) (lf 2105581))) (node (node (lf 10268893333) (lf 126454307012636) (lf 10268893333) (lf 10268893333)) (node (lf 9076653869361651925158) (lf 14630764634) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12913288357382577635406) (lf 1130496975696117792) (lf 12913288357382577635406) (lf 12913288357382577635406)) (node (lf 3293467) (lf 828759099465662500) (lf 3293467) (lf 3293467))) (node (node (lf 8191210140627843104918) (lf 8855419034664868462636) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 125908377182403) (lf 8855419057754612645974) (lf 125908377182403) (lf 125908377182403)) (node (lf 135805726941351) (lf 138000118366250) (lf 135805726941351) (lf 135805726941351)) (node (lf 3391829) (lf 1071978769453793374) (lf 3391829) (lf 3391829)))) (node (node (node (lf 112710479126669) (lf 14228185172) (lf 112710479126669) (lf 112710479126669)) (node (lf 11879620745) (lf 123157516910646) (lf 11879620745) (lf 11879620745)) (node (lf 16040714443) (lf 137997836664840) (lf 16040714443) (lf 16040714443)) (node (lf 2007251) (lf 134706147213416) (lf 2007251) (lf 2007251))) (node (node (lf 99516339626131) (lf 9150548914451132366872) (lf 99516339626131) (lf 99516339626131)) (node (lf 11879686289) (lf 1080983764853276730) (lf 11879686289) (lf 11879686289)) (node (lf 14967038103) (lf 1103512760522489876) (lf 14967038103) (lf 14967038103)) (node (lf 3187075) (lf 7231979442191768993812) (lf 3187075) (lf 3187075))) (node (node (lf 32437539397651) (lf 1035913683316555804) (lf 32437539397651) (lf 32437539397651)) (node (lf 34638576115755) (lf 16107044970) (lf 34638576115755) (lf 34638576115755)) (node (lf 193520556818464) (lf 134700912672800) (lf 193520556818464) (lf 193520556818464)) (node (lf 3227943) (lf 101166210400294) (lf 3227943) (lf 3227943))) (node (node (lf 1008894837687255184) (lf 100067638165556) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 1468229559387742274) (lf 1080981566769725526) (lf 1468229559387742274) (lf 1468229559387742274)) (node (lf 61030076604459) (lf 1103496269726875696) (lf 61030076604459) (lf 61030076604459)) (node (lf 3318163) (lf 111057654333510) (lf 3318163) (lf 3318163)))))) (node (node (node (node (node (lf 286725) (lf 3490145) (lf 1071978764487606342) (lf 286725)) (node (lf 3422871587) (lf 1080962874132086836) (lf 3422871587) (lf 3422871587)) (node (lf 1613961) (lf 9150593986731289870426) (lf 1613961) (lf 1613961)) (node (lf 16175177957) (lf 138000521297968) (lf 16175177957) (lf 16175177957))) (node (node (lf 774704907479523460) (lf 15436144742) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 96768164659336) (lf 136351656640566) (lf 96768164659336) (lf 96768164659336)) (node (lf 62128917192781) (lf 1103503963624030216) (lf 62128917192781) (lf 62128917192781)) (node (lf 2023603) (lf 828744803935240200) (lf 2023603) (lf 2023603))) (node (node (lf 99516071190661) (lf 8412724187497681911832) (lf 99516071190661) (lf 99516071190661)) (node (lf 1466419) (lf 123153758814266) (lf 1466419) (lf 1466419)) (node (lf 14430150809) (lf 1103472078725873686) (lf 14430150809) (lf 14430150809)) (node (lf 3260675) (lf 8191075027137100775446) (lf 3260675) (lf 3260675))) (node (node (lf 1270064574820999186) (lf 9150666010240467468316) (lf 1270064574820999186) (lf 1270064574820999186)) (node (lf 483357) (lf 16644030584) (lf 483357) (lf 483357)) (node (lf 15101321377) (lf 1130496975964553252) (lf 15101321377) (lf 15101321377)) (node (lf 3195179) (lf 1071957877524906022) (lf 3195179) (lf 3195179)))) (node (node (node (lf 873787397950718084) (lf 3457387) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 55528894341157) (lf 8855355988668131672116) (lf 55528894341157) (lf 55528894341157)) (node (lf 120410416439491) (lf 1080987064327864416) (lf 120410416439491) (lf 120410416439491)) (node (lf 69826438291535) (lf 138004682702958) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 9731940489) (lf 8486204919017992585240) (lf 9731940489) (lf 9731940489)) (node (lf 11678343330) (lf 981884782781349942) (lf 11678343330) (lf 11678343330)) (node (lf 16174948497) (lf 1103475376589717516) (lf 16174948497) (lf 16174948497)) (node (lf 8121147447) (lf 8191210127429340741640) (lf 8121147447) (lf 8121147447))) (node (node (lf 1252047977019793426) (lf 94568469331996) (lf 1252047977019793426) (lf 1252047977019793426)) (node (lf 3557072917) (lf 125358016593996) (lf 3557072917) (lf 3557072917)) (node (lf 1558297154224275482) (lf 1130517865746268182) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3178765) (lf 999881586957139990) (lf 3178765) (lf 3178765))) (node (node (lf 15944730714125) (lf 1080958476085575724) (lf 15944730714125) (lf 15944730714125)) (node (lf 105015575691422) (lf 9150666036628746534988) (lf 105015575691422) (lf 105015575691422)) (node (lf 15369789635) (lf 1130496976098770982) (lf 15369789635) (lf 15369789635)) (node (lf 3211583) (lf 7231979454286396899370) (lf 3211583) (lf 3211583)))) (node (node (node (lf 10000375941) (lf 3424633) (lf 10000375941) (lf 10000375941)) (node (lf 15369412773) (lf 981883683269722164) (lf 15369412773) (lf 15369412773)) (node (lf 121509793849485) (lf 1080990362862747750) (lf 121509793849485) (lf 121509793849485)) (node (lf 1657386792662138960) (lf 1130525565414785092) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 10134659219) (lf 10201022488) (lf 10134659219) (lf 10134659219)) (node (lf 130304007577741) (lf 14362001466) (lf 130304007577741) (lf 130304007577741)) (node (lf 14430134467) (lf 1103464382010146836) (lf 14430134467) (lf 14430134467)) (node (lf 206716307161192) (lf 8191020978444014092300) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 18143619768341) (lf 1026906483658801180) (lf 18143619768341) (lf 18143619768341)) (node (lf 11437512780695877238806) (lf 126458199326806) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1826911) (lf 1130514567479771162) (lf 1826911) (lf 1826911)) (node (lf 3211543) (lf 882806692772347936) (lf 3211543) (lf 3211543))) (node (node (lf 990879889489035404) (lf 9150503889449974857772) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 46734412128261) (lf 1035944470984310868) (lf 46734412128261) (lf 46734412128261)) (node (lf 1099008066820014244) (lf 1130525563401519142) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3162443) (lf 1071964475802632260) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1122437) (lf 11543830572) (lf 1122437) (lf 1122437)) (node (lf 12282355879) (lf 918834384642457654) (lf 12282355879) (lf 12282355879)) (node (lf 7449747535) (lf 1130494775062216712) (lf 7449747535) (lf 7449747535)) (node (lf 1153054011597390000) (lf 138002266128458) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 46731190542357) (lf 9150503878454858579992) (lf 46731190542357) (lf 46731190542357)) (node (lf 16040583343) (lf 116555346772026) (lf 16040583343) (lf 16040583343)) (node (lf 1761367) (lf 1103489670777962516) (lf 1761367) (lf 1761367)) (node (lf 1153058959936815324) (lf 8781505939988143390732) (lf 1153058959936815324) (lf 1153058959936815324))) (node (node (lf 12416393367) (lf 9150503880653881835548) (lf 12416393367) (lf 12416393367)) (node (lf 12416639157) (lf 136354475212896) (lf 12416639157) (lf 12416639157)) (node (lf 122610245099727) (lf 1103486373048336416) (lf 122610245099727) (lf 122610245099727)) (node (lf 3277089) (lf 1071957877390688292) (lf 3277089) (lf 3277089))) (node (node (lf 158336117121052) (lf 9150611975841031946284) (lf 158336117121052) (lf 158336117121052)) (node (lf 14295801989) (lf 1008923971389489238) (lf 14295801989) (lf 14295801989)) (node (lf 135255904018598) (lf 138000118644778) (lf 135255904018598) (lf 135255904018598)) (node (lf 3408215) (lf 882809987549134910) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 548899) (lf 3424613) (lf 1071978764487688286) (lf 548899)) (node (lf 11208532131) (lf 117659824472116) (lf 11208532131) (lf 11208532131)) (node (lf 58829174317131) (lf 8855473103149164445786) (lf 58829174317131) (lf 58829174317131)) (node (lf 15906676909) (lf 134703329247300) (lf 15906676909) (lf 15906676909))) (node (node (lf 2211918) (lf 1106046) (lf 2211918) (lf 2211918)) (node (lf 1400875) (lf 8486421108292781178934) (lf 1400875) (lf 1400875)) (node (lf 1513271053890756686) (lf 1103512759717183496) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 1859795) (lf 8191075019440519381000) (lf 1859795) (lf 1859795))) (node (node (lf 117110136348821) (lf 8486529178191163850776) (lf 117110136348821) (lf 117110136348821)) (node (lf 3959873587) (lf 1080990361923141690) (lf 3959873587) (lf 3959873587)) (node (lf 1761433) (lf 1103475377260806166) (lf 1761433) (lf 1761433)) (node (lf 3350935) (lf 828753600967917590) (lf 3350935) (lf 3350935))) (node (node (lf 120407194837147) (lf 7822230229749414133804) (lf 120407194837147) (lf 120407194837147)) (node (lf 1423169371576303644) (lf 9150548943038434689100) (lf 1423169371576303644) (lf 1423169371576303644)) (node (lf 17248821457) (lf 138001058660388) (lf 17248821457) (lf 17248821457)) (node (lf 3211569) (lf 909818389160575014) (lf 3211569) (lf 3211569)))) (node (node (node (lf 2483101701) (lf 3375473) (lf 2483101701) (lf 2483101701)) (node (lf 10773348923200854310916) (lf 8486457135990288580660) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 119860459299010) (lf 9150621013826612281444) (lf 119860459299010) (lf 119860459299010)) (node (lf 132507192058031) (lf 1130514569895690302) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 10805715081) (lf 702645113209454616) (lf 10805715081) (lf 10805715081)) (node (lf 26941055131661) (lf 1026920777712959542) (lf 26941055131661) (lf 26941055131661)) (node (lf 6107603027) (lf 134702523580428) (lf 6107603027) (lf 6107603027)) (node (lf 7986798679) (lf 5682263784414951669772) (lf 7986798679) (lf 7986798679))) (node (node (lf 100615985504407) (lf 8412526031313100505116) (lf 100615985504407) (lf 100615985504407)) (node (lf 101716973625493) (lf 13691240524) (lf 101716973625493) (lf 101716973625493)) (node (lf 9224371956933029675162) (lf 1130534358420930582) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3293453) (lf 828753601236353050) (lf 3293453) (lf 3293453))) (node (node (lf 88521223397525) (lf 116559775957036) (lf 88521223397525) (lf 88521223397525)) (node (lf 5570601027) (lf 8265105231896812109908) (lf 5570601027) (lf 5570601027)) (node (lf 1035953273856082082) (lf 138001058676774) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3350935) (lf 101166881767472) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13221666949) (lf 3539321) (lf 13221666949) (lf 13221666949)) (node (lf 125905692565637) (lf 1008905281033994292) (lf 125905692565637) (lf 125905692565637)) (node (lf 130306155323533) (lf 1117024657439916144) (lf 130306155323533) (lf 130306155323533)) (node (lf 132507192107217) (lf 134704133701702) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 10403111059) (lf 116558433779736) (lf 10403111059) (lf 10403111059)) (node (lf 1062946280693907596) (lf 15435874362) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1744981) (lf 1130491477332590612) (lf 1744981) (lf 1744981)) (node (lf 17249018041) (lf 738667311682322444) (lf 17249018041) (lf 17249018041))) (node (node (lf 1261025489527685140) (lf 85770363158556) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 105015777091751) (lf 14362329174) (lf 105015777091751) (lf 105015777091751)) (node (lf 69825498701911) (lf 137999044902938) (lf 69825498701911) (lf 69825498701911)) (node (lf 3326231) (lf 1071957877122252832) (lf 3326231) (lf 3326231))) (node (node (lf 14966595743) (lf 8265105209906579554348) (lf 14966595743) (lf 14966595743)) (node (lf 11953940561512599404548) (lf 9150666041026793046100) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 61029942616103) (lf 1130534359494672422) (lf 61029942616103) (lf 61029942616103)) (node (lf 3391821) (lf 130854232637510) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1155085) (lf 1008906381149601846) (lf 1155085) (lf 1155085)) (node (lf 11879637157) (lf 1035927976698921014) (lf 11879637157) (lf 11879637157)) (node (lf 6375989319) (lf 1130500272620437512) (lf 6375989319) (lf 6375989319)) (node (lf 811091) (lf 138002668781648) (lf 811091) (lf 811091))) (node (node (lf 46731190509573) (lf 954846691000483864) (lf 46731190509573) (lf 46731190509573)) (node (lf 167133284016172) (lf 1008923970718318650) (lf 167133284016172) (lf 167133284016172)) (node (lf 65427317907527) (lf 1130514567077117972) (lf 65427317907527) (lf 65427317907527)) (node (lf 1720444884563509310) (lf 8191075026037589147668) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 12416393365) (lf 8855392004271011168284) (lf 12416393365) (lf 12416393365)) (node (lf 16711622839) (lf 131956697071716) (lf 16711622839) (lf 16711622839)) (node (lf 1008928926708973726) (lf 134700912394272) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3195173) (lf 8191210142822503530532) (lf 3195173) (lf 3195173))) (node (node (lf 88521223381137) (lf 1035922480751755308) (lf 88521223381137) (lf 88521223381137)) (node (lf 125907840311429) (lf 8855464093750886432854) (lf 125907840311429) (lf 125907840311429)) (node (lf 66528037642343) (lf 1130507971886301232) (lf 66528037642343) (lf 66528037642343)) (node (lf 3391835) (lf 104460584534078) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1335429) (lf 3408231) (lf 1335429) (lf 1335429)) (node (lf 11476983971) (lf 126455917625396) (lf 11476983971) (lf 11476983971)) (node (lf 58829979639883) (lf 119855224012890) (lf 58829979639883) (lf 58829979639883)) (node (lf 62129856929895) (lf 138002266783818) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1695889) (lf 1035945571099918422) (lf 1695889) (lf 1695889)) (node (lf 1342130966025822242) (lf 954863183674900534) (lf 1342130966025822242) (lf 1342130966025822242)) (node (lf 15101206735) (lf 1103464381473275916) (lf 15101206735) (lf 15101206735)) (node (lf 2040053) (lf 855785093397463048) (lf 2040053) (lf 2040053))) (node (node (lf 7822230220957885309074) (lf 1026904286380720152) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 12148170915) (lf 136347495776314) (lf 12148170915) (lf 12148170915)) (node (lf 2040033) (lf 134702523662358) (lf 2040033) (lf 2040033)) (node (lf 3547567) (lf 101165136658454) (lf 3547567) (lf 3547567))) (node (node (lf 981871590655615122) (lf 100067101294636) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 174830805049402) (lf 9150611993433217990732) (lf 174830805049402) (lf 174830805049402)) (node (lf 1859683) (lf 137999715713060) (lf 1859683) (lf 1859683)) (node (lf 3326257) (lf 8781559997477323096102) (lf 3326257) (lf 3326257)))) (node (node (node (lf 4630618117) (lf 3359091) (lf 4630618117) (lf 4630618117)) (node (lf 15369281699) (lf 954862085505450036) (lf 15369281699) (lf 15369281699)) (node (lf 44535388921869) (lf 125352782151780) (lf 44535388921869) (lf 44535388921869)) (node (lf 131957436039342) (lf 138001460822078) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 14027071633) (lf 98966247473176) (lf 14027071633) (lf 14027071633)) (node (lf 3288703013) (lf 8855473083357955145782) (lf 3288703013) (lf 3288703013)) (node (lf 5839151171) (lf 134699570216972) (lf 5839151171) (lf 5839151171)) (node (lf 16712130775) (lf 6272559594774731063308) (lf 16712130775) (lf 16712130775))) (node (node (lf 118209782145171) (lf 9150395794262824747036) (lf 118209782145171) (lf 118209782145171)) (node (lf 1098977826827436180) (lf 126458065109076) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 14832853205) (lf 1130496975293464602) (lf 14832853205) (lf 14832853205)) (node (lf 3244303) (lf 101165405372442) (lf 3244303) (lf 3244303))) (node (node (lf 88521223348365) (lf 126455380754476) (lf 88521223348365) (lf 88521223348365)) (node (lf 15235326147) (lf 9150566961834990714964) (lf 15235326147) (lf 15235326147)) (node (lf 1603338648727339076) (lf 1130511269750145062) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3227973) (lf 909831590682116158) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1237127) (lf 3359103) (lf 1237127) (lf 1237127)) (node (lf 56628540137507) (lf 1026919679543509044) (lf 56628540137507) (lf 56628540137507)) (node (lf 8707800064226900869260) (lf 1103464381204840456) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 132507191877809) (lf 16442523718) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 14161240211) (lf 126454038577176) (lf 14161240211) (lf 14161240211)) (node (lf 11879702695) (lf 1032250) (lf 11879702695) (lf 11879702695)) (node (lf 1531270608053633044) (lf 1130494775867523092) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 2056429) (lf 855785093665898508) (lf 2056429) (lf 2056429))) (node (node (lf 88520954929301) (lf 119857237147676) (lf 88520954929301) (lf 88520954929301)) (node (lf 105015642742935) (lf 14630600794) (lf 105015642742935) (lf 105015642742935)) (node (lf 69825364418639) (lf 1103473178908606496) (lf 69825364418639) (lf 69825364418639)) (node (lf 3195163) (lf 828753601907441700) (lf 3195163) (lf 3195163))) (node (node (lf 12819095703) (lf 8265123224305089069100) (lf 12819095703) (lf 12819095703)) (node (lf 14295802051) (lf 8412697199984778100822) (lf 14295802051) (lf 14295802051)) (node (lf 108203214782563847118798918) (lf 138001058709546) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3260753) (lf 114361558171728) (lf 3260753) (lf 3260753)))) (node (node (node (lf 1207006484530044932) (lf 126452897726522) (lf 1207006484530044932) (lf 1207006484530044932)) (node (lf 11879637129) (lf 116560447045686) (lf 11879637129) (lf 11879637129)) (node (lf 14966989007) (lf 1130507969201946632) (lf 14966989007) (lf 14966989007)) (node (lf 2023669) (lf 138003608305758) (lf 2023669) (lf 2023669))) (node (node (lf 83418980732527781374738436) (lf 8043744270026546003992) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11879702701) (lf 1026940568519524410) (lf 11879702701) (lf 11879702701)) (node (lf 12618104419007622332438) (lf 1130525562193559572) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 17248952545) (lf 936849887495585812) (lf 17248952545) (lf 17248952545))) (node (node (lf 12416393353) (lf 981870489130188828) (lf 12416393353) (lf 12416393353)) (node (lf 4228341803) (lf 131956831289446) (lf 4228341803) (lf 4228341803)) (node (lf 1843297) (lf 1103496268653133856) (lf 1843297) (lf 1843297)) (node (lf 3326245) (lf 828759099599880230) (lf 3326245) (lf 3326245))) (node (node (lf 8264866511433774596240) (lf 9150666019036560490540) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 56630687948871) (lf 9150621006130030886998) (lf 56630687948871) (lf 56630687948871)) (node (lf 1621361844068098150) (lf 138000521019440) (lf 1621361844068098150) (lf 1621361844068098150)) (node (lf 3162463) (lf 999903577860980798) (lf 3162463) (lf 3162463))))) (node (node (node (node (lf 1597575) (lf 3309929) (lf 1597575) (lf 1597575)) (node (lf 15235113123) (lf 12080627764) (lf 15235113123) (lf 15235113123)) (node (lf 12175328519692063694914) (lf 9150612004428334268512) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 69826572574799) (lf 138003608961118) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 1433759) (lf 85772107743256) (lf 1433759) (lf 1433759)) (node (lf 95669055742114) (lf 9150548930943806783542) (lf 95669055742114) (lf 95669055742114)) (node (lf 14027432081) (lf 1130491476795719692) (lf 14027432081) (lf 14027432081)) (node (lf 2023543) (lf 999900281473581064) (lf 2023543) (lf 2023543))) (node (node (lf 1237015) (lf 1116976278525526040) (lf 1237015) (lf 1237015)) (node (lf 819754100241744018) (lf 136347898544186) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 1794139) (lf 134700241305622) (lf 1794139) (lf 1794139)) (node (lf 3227913) (lf 1071957876451164182) (lf 3227913) (lf 3227913))) (node (node (lf 1286173) (lf 981879282807029804) (lf 1286173) (lf 1286173)) (node (lf 12819284142) (lf 1035940072937799756) (lf 12819284142) (lf 12819284142)) (node (lf 7181492323) (lf 1130525563267301412) (lf 7181492323) (lf 7181492323)) (node (lf 3424567) (lf 792726999885283370) (lf 3424567) (lf 3424567)))) (node (node (node (lf 9463472261) (lf 3539315) (lf 9463472261) (lf 9463472261)) (node (lf 12148121765) (lf 963869284760207412) (lf 12148121765) (lf 12148121765)) (node (lf 114912724082885) (lf 1080990361923174502) (lf 114912724082885) (lf 114912724082885)) (node (lf 62129856913489) (lf 138001863196740) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1812111379) (lf 8855247886883911794712) (lf 1812111379) (lf 1812111379)) (node (lf 97318390292621) (lf 9150666024534118629430) (lf 97318390292621) (lf 97318390292621)) (node (lf 14698586323) (lf 1130517865075179532) (lf 14698586323) (lf 14698586323)) (node (lf 16577650871) (lf 7231790286609372577804) (lf 16577650871) (lf 16577650871))) (node (node (lf 7896026202252887867526) (lf 8486322014807327686684) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 65425170161687) (lf 14228111444) (lf 65425170161687) (lf 65425170161687)) (node (lf 15101304989) (lf 1103486372645683226) (lf 15101304989) (lf 15101304989)) (node (lf 3178773) (lf 828753601639006240) (lf 3178773) (lf 3178773))) (node (node (lf 720662262378037388) (lf 11543756844) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1613893) (lf 9150611997831264501844) (lf 1613893) (lf 1613893)) (node (lf 1099008066820260036) (lf 1130514568285077542) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3227975) (lf 1071961177267748926) (lf 3227975) (lf 3227975)))) (node (node (node (lf 145137145552900) (lf 3473791) (lf 145137145552900) (lf 145137145552900)) (node (lf 161635054829607) (lf 1035926878798266420) (lf 161635054829607) (lf 161635054829607)) (node (lf 1695823) (lf 1130491476527284232) (lf 1695823) (lf 1695823)) (node (lf 1153054011731837104) (lf 1103496271471706186) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 29138736029715) (lf 10201579544) (lf 29138736029715) (lf 29138736029715)) (node (lf 12819226795) (lf 112157300195386) (lf 12819226795) (lf 12819226795)) (node (lf 117112149942421) (lf 134702523645972) (lf 117112149942421) (lf 117112149942421)) (node (lf 2105565) (lf 101164465848332) (lf 2105565) (lf 2105565))) (node (node (lf 88520954929289) (lf 10469851164) (lf 88520954929289) (lf 88520954929289)) (node (lf 9076653869361651925142) (lf 125359358771296) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 123710025195727) (lf 1103478676466827296) (lf 123710025195727) (lf 123710025195727)) (node (lf 3326235) (lf 792723701350400036) (lf 3326235) (lf 3326235))) (node (node (lf 1318945) (lf 9150566939844758159404) (lf 1318945) (lf 1318945)) (node (lf 14295867589) (lf 9150566962934502342742) (lf 14295867589) (lf 14295867589)) (node (lf 135255904018658) (lf 1130514568553513002) (lf 135255904018658) (lf 135255904018658)) (node (lf 3424597) (lf 130854232637544) (lf 3424597) (lf 3424597)))) (node (node (node (lf 95118293049477) (lf 14362402902) (lf 95118293049477) (lf 95118293049477)) (node (lf 12416491657) (lf 125356540198966) (lf 12416491657) (lf 12416491657)) (node (lf 16040845519) (lf 1103492968507588616) (lf 16040845519) (lf 16040845519)) (node (lf 2007219) (lf 138004682096744) (lf 2007219) (lf 2007219))) (node (node (lf 117108525670547) (lf 963853891597418520) (lf 117108525670547) (lf 117108525670547)) (node (lf 16174686381) (lf 119855223881786) (lf 16174686381) (lf 16174686381)) (node (lf 16577650839) (lf 1130534358286712852) (lf 16577650839) (lf 16577650839)) (node (lf 3195139) (lf 855765297758978068) (lf 3195139) (lf 3195139))) (node (node (lf 50029725442067) (lf 8855473069064303984668) (lf 50029725442067) (lf 50029725442067)) (node (lf 34638576050203) (lf 16643981418) (lf 34638576050203) (lf 34638576050203)) (node (lf 193520556703776) (lf 1130534359092019232) (lf 193520556703776) (lf 193520556703776)) (node (lf 3260711) (lf 909828290939273254) (lf 3260711) (lf 3260711))) (node (node (lf 1335331) (lf 8264961099116549947444) (lf 1335331) (lf 1335331)) (node (lf 1468229559387799623) (lf 1117010363788755030) (lf 1468229559387799623) (lf 1468229559387799623)) (node (lf 58830516477995) (lf 1130517867491098672) (lf 58830516477995) (lf 58830516477995)) (node (lf 3342687) (lf 1071967769371164742) (lf 3342687) (lf 3342687)))))) (node (node (node (node (node (lf 548869) (lf 3514795) (lf 130849266532422) (lf 548869)) (node (lf 6644097059) (lf 1116991671687921716) (lf 6644097059) (lf 6644097059)) (node (lf 1712265) (lf 8855464095949909688410) (lf 1712265) (lf 1712265)) (node (lf 16175177933) (lf 1130534360165761072) (lf 16175177933) (lf 16175177933))) (node (node (lf 918820095555379332) (lf 1106026) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 101166211170440) (lf 12214845494) (lf 101166211170440) (lf 101166211170440)) (node (lf 1513262256791076940) (lf 1130525561388253192) (lf 1513262256791076940) (lf 1513262256791076940)) (node (lf 2056419) (lf 8191029983444245594120) (lf 2056419) (lf 2056419))) (node (node (lf 117110136316053) (lf 8486511163792654336024) (lf 117110136316053) (lf 117110136316053)) (node (lf 3691421747) (lf 1035953265466703930) (lf 3691421747) (lf 3691421747)) (node (lf 1843415) (lf 1130493676490096662) (lf 1843415) (lf 1843415)) (node (lf 3293443) (lf 720658410730946582) (lf 3293443) (lf 3293443))) (node (node (lf 1270064576834273307) (lf 1080949680932519964) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 434221) (lf 8486457149184428113996) (lf 434221) (lf 434221)) (node (lf 123710025113761) (lf 1103478676735262756) (lf 123710025113761) (lf 123710025113761)) (node (lf 3244331) (lf 7231979452087373643814) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1089541) (lf 3162479) (lf 1089541) (lf 1089541)) (node (lf 55528894275589) (lf 918833288486420532) (lf 55528894275589) (lf 55528894275589)) (node (lf 981897982156300482) (lf 1117015861346893920) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 13503584177088541573198) (lf 1130511271360757822) (lf 13503584177088541573198) (lf 13503584177088541573198))) (node (node (lf 10805715085) (lf 702645111867277336) (lf 10805715085) (lf 10805715085)) (node (lf 1417261) (lf 8412724203990356328502) (lf 1417261) (lf 1417261)) (node (lf 8855446076609906966672) (lf 1130496974353940492) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 8523800679) (lf 855758702970912776) (lf 8523800679) (lf 8523800679))) (node (node (lf 1252047979033059346) (lf 7895981168451274506268) (lf 1252047979033059346) (lf 1252047979033059346)) (node (lf 1387137825643986964) (lf 126457528238156) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 122610379350219) (lf 1130525562327777302) (lf 122610379350219) (lf 122610379350219)) (node (lf 3195149) (lf 8191264178321450680342) (lf 3195149) (lf 3195149))) (node (node (lf 18143888187405) (lf 1116987273641410604) (lf 18143888187405) (lf 18143888187405)) (node (lf 1597507) (lf 1080976069211586636) (lf 1597507) (lf 1597507)) (node (lf 15369789603) (lf 1103478676869480486) (lf 15369789603) (lf 15369789603)) (node (lf 3244351) (lf 8781505956480817807402) (lf 3244351) (lf 3244351)))) (node (node (node (lf 11074117765) (lf 3449251) (lf 11074117765) (lf 11074117765)) (node (lf 15369281669) (lf 8412724202890844700724) (lf 15369281669) (lf 15369281669)) (node (lf 130305886871693) (lf 1117019159881777254) (lf 130305886871693) (lf 130305886871693)) (node (lf 1657386792662138928) (lf 134703328591940) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 10403094675) (lf 1008889885857628184) (lf 10403094675) (lf 10403094675)) (node (lf 130303739076749) (lf 14630469690) (lf 130303739076749) (lf 130303739076749)) (node (lf 14430134419) (lf 1130485979774369812) (lf 14430134419) (lf 14430134419)) (node (lf 25233924214) (lf 666609717644263436) (lf 25233924214) (lf 25233924214))) (node (node (lf 13745439023113) (lf 85769020981276) (lf 13745439023113) (lf 13745439023113)) (node (lf 11437512784544503480342) (lf 14362165334) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 53332690034775) (lf 1130517866014703642) (lf 53332690034775) (lf 53332690034775)) (node (lf 3227927) (lf 936849888300892192) (lf 3227927) (lf 3227927))) (node (node (lf 10805829787) (lf 8265096202707324796972) (lf 10805829787) (lf 10805829787)) (node (lf 55530505150469) (lf 1080980466318524500) (lf 55530505150469) (lf 55530505150469)) (node (lf 1892455) (lf 134701315325990) (lf 1892455) (lf 1892455)) (node (lf 3195211) (lf 114361557975110) (lf 3195211) (lf 3195211)))) (node (node (node (lf 10268844169) (lf 12080701492) (lf 10268844169) (lf 10268844169)) (node (lf 15503581351) (lf 963870381587251254) (lf 15503581351) (lf 15503581351)) (node (lf 5302214727) (lf 1103475376321282056) (lf 5302214727) (lf 5302214727)) (node (lf 974947) (lf 1130534361910591562) (lf 974947) (lf 974947))) (node (node (lf 29138736029701) (lf 8265096191712208519192) (lf 29138736029701) (lf 29138736029701)) (node (lf 8781505959783715651750) (lf 1117009263874179130) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 52232641470535) (lf 1130511268542185492) (lf 52232641470535) (lf 52232641470535)) (node (lf 69826438225983) (lf 828744804740546580) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 101715631349909) (lf 8412670146501176623132) (lf 101715631349909) (lf 101715631349909)) (node (lf 101717107974297) (lf 15033417824) (lf 101717107974297) (lf 101717107974297)) (node (lf 122610245099679) (lf 1130507970812559392) (lf 122610245099679) (lf 122610245099679)) (node (lf 3326241) (lf 7231979450987862016036) (lf 3326241) (lf 3326241))) (node (node (lf 158336117121048) (lf 1035922479409578028) (lf 158336117121048) (lf 158336117121048)) (node (lf 15369543813) (lf 8855446079352376918102) (lf 15369543813) (lf 15369543813)) (node (lf 1108016365720846502) (lf 1130534359763107882) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3424599) (lf 8781532989073698357310) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1161964990027153412) (lf 3457381) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 11476967587) (lf 119858847760436) (lf 11476967587) (lf 11476967587)) (node (lf 50032947060803) (lf 1035947769519194202) (lf 50032947060803) (lf 50032947060803)) (node (lf 15906480301) (lf 16443179078) (lf 15906480301) (lf 15906480301))) (node (node (lf 1187975) (lf 963886877550231636) (lf 1187975) (lf 1187975)) (node (lf 58827831877675) (lf 918834386655871030) (lf 58827831877675) (lf 58827831877675)) (node (lf 1513271053890756684) (lf 1130534357481406472) (lf 1513271053890756684) (lf 1513271053890756684)) (node (lf 1859763) (lf 828752500516749320) (lf 1859763) (lf 1859763))) (node (node (lf 117110136283269) (lf 1026904285038542872) (lf 117110136283269) (lf 117110136283269)) (node (lf 3691405347) (lf 1117019159478976570) (lf 3691405347) (lf 3691405347)) (node (lf 1843413) (lf 1130496975025029142) (lf 1843413) (lf 1843413)) (node (lf 3449251) (lf 8191102048734865047574) (lf 3449251) (lf 3449251))) (node (node (lf 120407060603027) (lf 8486313016404165951532) (lf 120407060603027) (lf 120407060603027)) (node (lf 1564735) (lf 981896877409255500) (lf 1564735) (lf 1564735)) (node (lf 15101206689) (lf 1130507971080994852) (lf 15101206689) (lf 15101206689)) (node (lf 3244337) (lf 999890383050162214) (lf 3244337) (lf 3244337)))) (node (node (node (lf 4630585349) (lf 3408241) (lf 4630585349) (lf 4630585349)) (node (lf 10773348927599370608644) (lf 954862084163272756) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 119860593516738) (lf 1035953267077333092) (lf 119860593516738) (lf 119860593516738)) (node (lf 131957436235982) (lf 1130517868430622782) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 11879456905) (lf 94568200896536) (lf 11879456905) (lf 11879456905)) (node (lf 3020251173) (lf 8855464076158700388406) (lf 3020251173) (lf 3020251173)) (node (lf 5704933443) (lf 138001058463756) (lf 5704933443) (lf 5704933443)) (node (lf 7986798647) (lf 5903624713299868942348) (lf 7986798647) (lf 7986798647))) (node (node (lf 118209782161559) (lf 8486313007608072929308) (lf 118209782161559) (lf 118209782161559)) (node (lf 1098979476296319140) (lf 117661971955796) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 9224371956933029609626) (lf 1130491477735243802) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3326221) (lf 855785094605422618) (lf 3326221) (lf 3326221))) (node (node (lf 88521223397517) (lf 117659287601196) (lf 88521223397517) (lf 88521223397517)) (node (lf 5033746499) (lf 963886875604074580) (lf 5033746499) (lf 5033746499)) (node (lf 1876069) (lf 1103486373450989606) (lf 1876069) (lf 1876069)) (node (lf 3547567) (lf 8781505959779352690736) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13221798021) (lf 3187075) (lf 13221798021) (lf 13221798021)) (node (lf 125906229436549) (lf 8486529193584326639668) (lf 125906229436549) (lf 125906229436549)) (node (lf 130305886822541) (lf 1130480481410842632) (lf 130305886822541) (lf 130305886822541)) (node (lf 132507192107185) (lf 138002668585030) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 12013723795) (lf 117657945423896) (lf 12013723795) (lf 12013723795)) (node (lf 1062944631225090188) (lf 868410) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 46734814781461) (lf 1103472078591655956) (lf 46734814781461) (lf 46734814781461)) (node (lf 1153058410315284664) (lf 828753600296828940) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1261021641035644936) (lf 112160655638556) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 105015777091735) (lf 123159932829786) (lf 105015777091735) (lf 105015777091735)) (node (lf 52232909938767) (lf 1130534358689366042) (lf 52232909938767) (lf 52232909938767)) (node (lf 3424537) (lf 7231979448788838760480) (lf 3424537) (lf 3424537))) (node (node (lf 10671579287) (lf 8486466138791496826924) (lf 10671579287) (lf 10671579287)) (node (lf 11953940565910645915652) (lf 1080980467258097748) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 57731273252903) (lf 1103478677137915946) (lf 57731273252903) (lf 57731273252903)) (node (lf 3178833) (lf 936859785516154954) (lf 3178833) (lf 3178833)))) (node (node (node (lf 42334217805837) (lf 1035927978913873974) (lf 42334217805837) (lf 42334217805837)) (node (lf 12416508069) (lf 100062672142390) (lf 12416508069) (lf 12416508069)) (node (lf 7449731143) (lf 134702523547656) (lf 7449731143) (lf 7449731143)) (node (lf 811059) (lf 1103512764549021776) (lf 811059) (lf 811059))) (node (node (lf 46732801187861) (lf 8855392002071987912728) (lf 46732801187861) (lf 46732801187861)) (node (lf 167133284016172) (lf 1117010363385823290) (lf 167133284016172) (lf 167133284016172)) (node (lf 52232641372183) (lf 1103496267847827476) (lf 52232641372183) (lf 52232641372183)) (node (lf 14093884494345342271550) (lf 828753600833699860) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 101715631349897) (lf 9150539909450900865052) (lf 101715631349897) (lf 101715631349897)) (node (lf 12416622745) (lf 136354743648356) (lf 12416622745) (lf 12416622745)) (node (lf 1008928926708908190) (lf 137999447277600) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3227941) (lf 855774096133701668) (lf 3227941) (lf 3227941))) (node (node (lf 123705863938201) (lf 1080958476085968940) (lf 123705863938201) (lf 123705863938201)) (node (lf 125908377182341) (lf 9150611998930776129622) (lf 125908377182341) (lf 125908377182341)) (node (lf 66528037642341) (lf 1103489672657010736) (lf 66528037642341) (lf 66528037642341)) (node (lf 3440987) (lf 8191264200311683235902) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 1597573) (lf 3457383) (lf 1597573) (lf 1597573)) (node (lf 12013854883) (lf 12080463924) (lf 12013854883) (lf 12013854883)) (node (lf 58829979607107) (lf 1080983765792981082) (lf 58829979607107) (lf 58829979607107)) (node (lf 69826572574827) (lf 134704134553680) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 1302663) (lf 1035947770123173978) (lf 1302663) (lf 1302663)) (node (lf 1342130966965354539) (lf 9150539923744552026166) (lf 1342130966965354539) (lf 1342130966965354539)) (node (lf 16174948559) (lf 1130485979237498892) (lf 16174948559) (lf 16174948559)) (node (lf 2007269) (lf 882806691161735176) (lf 2007269) (lf 2007269))) (node (node (lf 7822230218758660702340) (lf 8855473066865280729112) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12148170899) (lf 8456585274) (lf 12148170899) (lf 12148170899)) (node (lf 1843353) (lf 138001058545686) (lf 1843353) (lf 1843353)) (node (lf 3383707) (lf 936849887629803542) (lf 3383707) (lf 3383707))) (node (node (lf 119857371906203) (lf 11543199788) (lf 119857371906203) (lf 119857371906203)) (node (lf 174830805049398) (lf 1035940071595622476) (lf 174830805049398) (lf 174830805049398)) (node (lf 6913040483) (lf 1130514568150859812) (lf 6913040483) (lf 6913040483)) (node (lf 3391797) (lf 8191291208715307974694) (lf 3391797) (lf 3391797)))) (node (node (node (lf 2483200005) (lf 3391859) (lf 2483200005) (lf 2483200005)) (node (lf 99517413499043) (lf 8043744285419708792884) (lf 99517413499043) (lf 99517413499043)) (node (lf 42336231399437) (lf 9150666049822886068324) (lf 42336231399437) (lf 42336231399437)) (node (lf 1080995317645164718) (lf 1103512763341062206) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 14027202705) (lf 8412526029114077249560) (lf 14027202705) (lf 14027202705)) (node (lf 26941055082509) (lf 9150620988537844842550) (lf 26941055082509) (lf 26941055082509)) (node (lf 5839151123) (lf 137998105100300) (lf 5839151123) (lf 5839151123)) (node (lf 16712130743) (lf 6493920523659648335884) (lf 16712130743) (lf 16712130743))) (node (node (lf 118209782210711) (lf 810733703289798684) (lf 118209782210711) (lf 118209782210711)) (node (lf 1098979476296204436) (lf 14227947604) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 14832853197) (lf 1130500273828397082) (lf 14832853197) (lf 14832853197)) (node (lf 3260687) (lf 84669375234074) (lf 3260687) (lf 3260687))) (node (node (lf 121506840682645) (lf 11543593004) (lf 121506840682645) (lf 121506840682645)) (node (lf 14161633475) (lf 8486511196778003169364) (lf 14161633475) (lf 14161633475)) (node (lf 1603338648727339044) (lf 134701315047462) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3342661) (lf 936853188446388286) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1368199) (lf 3383707) (lf 1368199) (lf 1368199)) (node (lf 161631833481250) (lf 1035926877456089140) (lf 161631833481250) (lf 161631833481250)) (node (lf 8707854109071898132620) (lf 1130485978969063432) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 132507057660081) (lf 16845176902) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 7748434236364146507923) (lf 10201415704) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12819243183) (lf 981896874993221690) (lf 12819243183) (lf 12819243183)) (node (lf 1531270608053633044) (lf 1130496974890811412) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 2056413) (lf 882806691430170636) (lf 2056413) (lf 2056413))) (node (node (lf 84122774184073) (lf 123155772080156) (lf 84122774184073) (lf 84122774184073)) (node (lf 135802505322647) (lf 131956025983066) (lf 135802505322647) (lf 135802505322647)) (node (lf 12913153249393756520526) (lf 1130494776672829472) (lf 12913153249393756520526) (lf 12913153249393756520526)) (node (lf 3244315) (lf 7010510435711887654948) (lf 3244315) (lf 3244315))) (node (node (lf 14966579351) (lf 8412697176895033917484) (lf 14966579351) (lf 14966579351)) (node (lf 15369543875) (lf 8486484176279750525014) (lf 15369543875) (lf 15369543875)) (node (lf 108203214782563847118798886) (lf 1130507971483648042) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3342673) (lf 1071971072872398928) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1207006484530167821) (lf 9060728890) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 12416508041) (lf 117659958689846) (lf 12416508041) (lf 12416508041)) (node (lf 16040730831) (lf 1103489669972656136) (lf 16040730831) (lf 16040730831)) (node (lf 2056437) (lf 1103512765488545886) (lf 2056437) (lf 2056437))) (node (node (lf 86321931657363) (lf 8265105198911463276568) (lf 86321931657363) (lf 86321931657363)) (node (lf 132503030849709) (lf 1035947767908483130) (lf 132503030849709) (lf 132503030849709)) (node (lf 14430134423) (lf 134700107366420) (lf 14430134423) (lf 14430134423)) (node (lf 141303889133792) (lf 999900282278887444) (lf 141303889133792) (lf 141303889133792))) (node (node (lf 6789122479188201341064) (lf 8486529180390187106332) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 4228341787) (lf 136354877866086) (lf 4228341787) (lf 4228341787)) (node (lf 53332689952801) (lf 1130517866417356832) (lf 53332689952801) (lf 53332689952801)) (node (lf 3162407) (lf 855785095410728998) (lf 3162407) (lf 3162407))) (node (node (lf 1008894837821505688) (lf 1080958477025542188) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 1468220762757849154) (lf 1035945570495938646) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 1621361844068098148) (lf 1103492971191943216) (lf 1621361844068098148) (lf 1621361844068098148)) (node (lf 3211615) (lf 8781650082664010203198) (lf 3211615) (lf 3211615))))) (node (node (node (node (lf 1335443) (lf 3342697) (lf 1335443) (lf 1335443)) (node (lf 8338730055520019054755) (lf 7822338320538517733428) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 113813212455107) (lf 1026943868799320160) (lf 113813212455107) (lf 113813212455107)) (node (lf 69826438324327) (lf 16443179112) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1695903) (lf 7895909108658213191704) (lf 1695903) (lf 1695903)) (node (lf 95669055742114) (lf 963870384271835190) (lf 95669055742114) (lf 95669055742114)) (node (lf 132506252353741) (lf 1103472078054785036) (lf 132506252353741) (lf 132506252353741)) (node (lf 8523817079) (lf 101164197412872) (lf 8523817079) (lf 8523817079))) (node (node (lf 47832447000599) (lf 9150666008041444212760) (lf 47832447000599) (lf 47832447000599)) (node (lf 1482805) (lf 116561923440716) (lf 1482805) (lf 1482805)) (node (lf 52232909905947) (lf 137998776188950) (lf 52232909905947) (lf 52232909905947)) (node (lf 3260681) (lf 7674701301061115166742) (lf 3260681) (lf 3260681))) (node (node (lf 18143888236565) (lf 1008900880973905964) (lf 18143888236565) (lf 18143888236565)) (node (lf 12819284126) (lf 1080976068272013388) (lf 12819284126) (lf 12819284126)) (node (lf 6913024035) (lf 134701181108260) (lf 6913024035) (lf 6913024035)) (node (lf 3522871) (lf 855785095679164458) (lf 3522871) (lf 3522871)))) (node (node (node (lf 10000343173) (lf 3252619) (lf 10000343173) (lf 10000343173)) (node (lf 11611185285) (lf 8265123228703135580212) (lf 11611185285) (lf 11611185285)) (node (lf 130306155323595) (lf 1117019159479009382) (lf 130306155323595) (lf 130306155323595)) (node (lf 62129856913457) (lf 1103496271069052996) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1812127763) (lf 9150395792063801491480) (lf 1812127763) (lf 1812127763)) (node (lf 130304007577771) (lf 1116992771602710582) (lf 130304007577771) (lf 130304007577771)) (node (lf 14295916739) (lf 1130525561656688652) (lf 14295916739) (lf 14295916739)) (node (lf 1117028512710705334) (lf 666609715362562060) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 7896026205551489900678) (lf 10469457948) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 11437260579116744491030) (lf 119861129461846) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 14832804045) (lf 1130507970409906202) (lf 14832804045) (lf 14832804045)) (node (lf 3195157) (lf 8191102054232423186464) (lf 3195157) (lf 3195157))) (node (node (lf 990879889489084564) (lf 8043699245025388494892) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 55530505150531) (lf 1035944469642133588) (lf 55530505150531) (lf 55530505150531)) (node (lf 1099008066820260004) (lf 1103496269055787046) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3260743) (lf 909834889216999492) (lf 3260743) (lf 3260743)))) (node (node (node (lf 17716813828) (lf 3506559) (lf 17716813828) (lf 17716813828)) (node (lf 1324114369164140578) (lf 9150666023434607001652) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 5436465227) (lf 1103472077786349576) (lf 5436465227) (lf 5436465227)) (node (lf 1085498367919390896) (lf 1130517869235929162) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 46730922074131) (lf 8412634115505134338072) (lf 46730922074131) (lf 46730922074131)) (node (lf 16040452267) (lf 1117004865827602490) (lf 16040452267) (lf 16040452267)) (node (lf 14832803989) (lf 138001058529300) (lf 14832803989) (lf 14832803989)) (node (lf 2007277) (lf 7231979437793722482700) (lf 2007277) (lf 2007277))) (node (node (lf 101715631349911) (lf 131951865233436) (lf 101715631349911) (lf 101715631349911)) (node (lf 9076626847213796245654) (lf 126458870415456) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 123710025195679) (lf 1130500274231050272) (lf 123710025195679) (lf 123710025195679)) (node (lf 3178785) (lf 855785095276511268) (lf 3178785) (lf 3178785))) (node (node (lf 53328528777241) (lf 981879285223211052) (lf 53328528777241) (lf 53328528777241)) (node (lf 15369609413) (lf 981902374967394390) (lf 15369609413) (lf 15369609413)) (node (lf 1108016365720846502) (lf 1130517867088445482) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3473749) (lf 882809985267433534) (lf 3473749) (lf 3473749)))) (node (node (node (lf 112710479093893) (lf 14630838362) (lf 112710479093893) (lf 112710479093893)) (node (lf 12416589961) (lf 126456051843126) (lf 12416589961) (lf 12416589961)) (node (lf 1071978771065200842) (lf 1130514566271811592) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 2056439) (lf 5460866824533992112136) (lf 2056439) (lf 2056439))) (node (node (lf 117110136283283) (lf 8265123213309972791320) (lf 117110136283283) (lf 117110136283283)) (node (lf 132503030833297) (lf 1026943867054456890) (lf 132503030833297) (lf 132503030833297)) (node (lf 122609976631447) (lf 1130488178931875862) (lf 122609976631447) (lf 122609976631447)) (node (lf 3219847) (lf 855765300040679444) (lf 3219847) (lf 3219847))) (node (node (lf 50031738724379) (lf 1035913684658733084) (lf 50031738724379) (lf 50031738724379)) (node (lf 11584834533905444192282) (lf 1032298) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 15101321437) (lf 1103473179177041956) (lf 15101321437) (lf 15101321437)) (node (lf 3309863) (lf 936849888703545382) (lf 3309863) (lf 3309863))) (node (node (lf 2617548835) (lf 12080070708) (lf 2617548835) (lf 2617548835)) (node (lf 12027736550504854511682) (lf 8412724223781565628506) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1630363545429098570) (lf 1103503966308384816) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3375457) (lf 999913472794427462) (lf 3375457) (lf 3375457)))))) (node (node (node (node (node (lf 286739) (lf 3375461) (lf 1071967769371410506) (lf 286739)) (node (lf 3422904355) (lf 112162266251316) (lf 3422904355) (lf 3422904355)) (node (lf 13960249480) (lf 1026940570264436826) (lf 13960249480) (lf 13960249480)) (node (lf 16175177901) (lf 134702926594110) (lf 16175177901) (lf 16175177901))) (node (node (lf 918828891648401540) (lf 16107233392) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 101166882275464) (lf 7896125297933001785398) (lf 101166882275464) (lf 101166882275464)) (node (lf 1513271052884099148) (lf 134699302060040) (lf 1513271052884099148) (lf 1513271052884099148)) (node (lf 2056403) (lf 828747002958528520) (lf 2056403) (lf 2056403))) (node (node (lf 99516339626117) (lf 9150593950447406153752) (lf 99516339626117) (lf 99516339626117)) (node (lf 3959857203) (lf 125351439925306) (lf 3959857203) (lf 3959857203)) (node (lf 16711950551) (lf 1103473178237517846) (lf 16711950551) (lf 16711950551)) (node (lf 3318163) (lf 828752501456273430) (lf 3318163) (lf 3318163))) (node (node (lf 1270064576834265106) (lf 1116978477951549468) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 434205) (lf 8043744298613848326220) (lf 434205) (lf 434205)) (node (lf 15101305041) (lf 1130500274499485732) (lf 15101305041) (lf 15101305041)) (node (lf 3309867) (lf 855775195645329446) (lf 3309867) (lf 3309867)))) (node (node (node (lf 872488965) (lf 3285391) (lf 872488965) (lf 872488965)) (node (lf 10773132750418740527108) (lf 8265096207105371308084) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 113263389532354) (lf 1035953265735155812) (lf 113263389532354) (lf 113263389532354)) (node (lf 13503584177088541540430) (lf 134702925660222) (lf 13503584177088541540430) (lf 13503584177088541540430))) (node (node (lf 11879456909) (lf 8855139800492854706200) (lf 11879456909) (lf 11879456909)) (node (lf 26941055131685) (lf 9150593966940080570422) (lf 26941055131685) (lf 26941055131685)) (node (lf 1728595) (lf 1103478675124649996) (lf 1728595) (lf 1728595)) (node (lf 8523800663) (lf 8781505937789120135176) (lf 8523800663) (lf 8523800663))) (node (node (lf 87421443301523) (lf 9150359765465805717532) (lf 87421443301523) (lf 87421443301523)) (node (lf 101716973740181) (lf 13691076684) (lf 101716973740181) (lf 101716973740181)) (node (lf 122610245001371) (lf 134700241584150) (lf 122610245001371) (lf 122610245001371)) (node (lf 3244301) (lf 8191291199919214952470) (lf 3244301) (lf 3244301))) (node (node (lf 2214830101) (lf 94566456180780) (lf 2214830101) (lf 2214830101)) (node (lf 4765294659) (lf 1117004866230616140) (lf 4765294659) (lf 4765294659)) (node (lf 15504007363) (lf 1130500274633703462) (lf 15504007363) (lf 15504007363)) (node (lf 3277119) (lf 855785096081817648) (lf 3277119) (lf 3277119)))) (node (node (node (lf 13221601413) (lf 3473785) (lf 13221601413) (lf 13221601413)) (node (lf 99517413499013) (lf 8486511179185817124916) (lf 99517413499013) (lf 99517413499013)) (node (lf 114912724033677) (lf 1117024657037197418) (lf 114912724033677) (lf 114912724033677)) (node (lf 1657386792661942320) (lf 1130534361507938372) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 12013707411) (lf 1116976278525132824) (lf 12013707411) (lf 12013707411)) (node (lf 792728653582860428) (lf 15033172026) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14698569923) (lf 1130488178797658132) (lf 14698569923) (lf 14698569923)) (node (lf 25233924200) (lf 8781316788803793485836) (lf 25233924200) (lf 25233924200))) (node (node (lf 18143619768329) (lf 1080949679992553500) (lf 18143619768329) (lf 18143619768329)) (node (lf 93696104730988573316399126) (lf 131955757547606) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 69825498701915) (lf 1130525562596212762) (lf 69825498701915) (lf 69825498701915)) (node (lf 3277079) (lf 999900283084193824) (lf 3277079) (lf 3277079))) (node (node (lf 10805829783) (lf 9150539918246993887276) (lf 10805829783) (lf 10805829783)) (node (lf 55531042021381) (lf 1117009263874359380) (lf 55531042021381) (lf 55531042021381)) (node (lf 57731273482311) (lf 137999850209318) (lf 57731273482311) (lf 57731273482311)) (node (lf 3244363) (lf 122058139484230) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1187977) (lf 12214919222) (lf 1187977) (lf 1187977)) (node (lf 15503646887) (lf 981884780365168694) (lf 15503646887) (lf 15503646887)) (node (lf 6375989323) (lf 1130496974085505032) (lf 6375989323) (lf 6375989323)) (node (lf 974931) (lf 1130525566220091472) (lf 974931) (lf 974931))) (node (node (lf 46730922074117) (lf 8412670144302153367576) (lf 46730922074117) (lf 46730922074117)) (node (lf 1450033) (lf 116556688949306) (lf 1450033) (lf 1450033)) (node (lf 52232641470487) (lf 134700107087892) (lf 52232641470487) (lf 52232641470487)) (node (lf 1720444884563640414) (lf 8191029990041315360788) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 10805780629) (lf 8486457122796149047324) (lf 10805780629) (lf 10805780629)) (node (lf 136901614297269) (lf 126459138850916) (lf 136901614297269) (lf 136901614297269)) (node (lf 1008928926708973774) (lf 1103489671583268896) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3522851) (lf 855774093852000292) (lf 3522851) (lf 3522851))) (node (node (lf 88521357631641) (lf 8855473077860397006892) (lf 88521357631641) (lf 88521357631641)) (node (lf 125908377247941) (lf 9150593984532266614870) (lf 125908377247941) (lf 125908377247941)) (node (lf 62129454243941) (lf 134702523875376) (lf 62129454243941) (lf 62129454243941)) (node (lf 3490135) (lf 936853181466984510) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 1106053) (lf 3506533) (lf 1106053) (lf 1106053)) (node (lf 12013838499) (lf 123157382692916) (lf 12013838499) (lf 12013838499)) (node (lf 58829979623499) (lf 1080983764853407834) (lf 58829979623499) (lf 58829979623499)) (node (lf 1080994217999302828) (lf 16845832262) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 1302673) (lf 981902375571374166) (lf 1302673) (lf 1302673)) (node (lf 58827831861283) (lf 9150503894947532996662) (lf 58827831861283) (lf 58827831861283)) (node (lf 14027448525) (lf 1103463281961631756) (lf 14027448525) (lf 14027448525)) (node (lf 1728691) (lf 828753600028393480) (lf 1728691) (lf 1728691))) (node (node (lf 6641530511650192507012) (lf 8855464059666025971736) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 3959840803) (lf 126452293746746) (lf 3959840803) (lf 3959840803)) (node (lf 2040021) (lf 1103478675795738646) (lf 2040021) (lf 2040021)) (node (lf 3482023) (lf 855785094336987158) (lf 3482023) (lf 3482023))) (node (node (lf 120407194820755) (lf 9150395803058917769260) (lf 120407194820755) (lf 120407194820755)) (node (lf 69823216705591) (lf 8486529206778466173004) (lf 69823216705591) (lf 69823216705591)) (node (lf 17248821409) (lf 1103489671851704356) (lf 17248821409) (lf 17248821409)) (node (lf 3260721) (lf 91266445000742) (lf 3260721) (lf 3260721)))) (node (node (node (lf 1409392645) (lf 3457393) (lf 1409392645) (lf 1409392645)) (node (lf 11611185315) (lf 8855392017465150701620) (lf 11611185315) (lf 11611185315)) (node (lf 1679437) (lf 1080989262411546724) (lf 1679437) (lf 1679437)) (node (lf 131957436235950) (lf 1130525565012131902) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 14026940553) (lf 774702705905336344) (lf 14026940553) (lf 14026940553)) (node (lf 24741897609229) (lf 9150611981338590085174) (lf 24741897609229) (lf 24741897609229)) (node (lf 5704933395) (lf 1130507969470382092) (lf 5704933395) (lf 5704933395)) (node (lf 7986667575) (lf 6051198665889813790732) (lf 7986667575) (lf 7986667575))) (node (node (lf 100615985488019) (lf 810733701947621404) (lf 100615985488019) (lf 100615985488019)) (node (lf 1098979476296319124) (lf 123159530176596) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 9224362949183415074970) (lf 1130493676758532122) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3162383) (lf 882806692369694746) (lf 3162383) (lf 3162383))) (node (node (lf 86322065875085) (lf 123156845821996) (lf 86322065875085) (lf 86322065875085)) (node (lf 13624713411) (lf 9150548947436481200212) (lf 13624713411) (lf 13624713411)) (node (lf 55531981545509) (lf 1130507971215212582) (lf 55531981545509) (lf 55531981545509)) (node (lf 3178821) (lf 882809992917844030) (lf 3178821) (lf 3178821)))) (node (node (node (lf 7231862348606289805445) (lf 3219847) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 8412526040113556504708) (lf 8855464075059188760628) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8707854109071898132676) (lf 1103463281693196296) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 141303419363537) (lf 134705073340486) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 14161207443) (lf 119856968712216) (lf 14161207443) (lf 14161207443)) (node (lf 1062946280693858444) (lf 16107044922) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 186922681647172) (lf 1130493676355878932) (lf 186922681647172) (lf 186922681647172)) (node (lf 2056411) (lf 765688909446594572) (lf 2056411) (lf 2056411))) (node (node (lf 1261025489527685128) (lf 116558702215196) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 101717107859607) (lf 125358956118106) (lf 101717107859607) (lf 101717107859607)) (node (lf 69825364451415) (lf 1103472079396962336) (lf 69825364451415) (lf 69825364451415)) (node (lf 3490073) (lf 7674701306558673305632) (lf 3490073) (lf 3490073))) (node (node (lf 12819095707) (lf 9150548925446248644652) (lf 12819095707) (lf 12819095707)) (node (lf 11953940565911115702276) (lf 1117009264277127252) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 56631493189671) (lf 1130500274902138922) (lf 56631493189671) (lf 56631493189671)) (node (lf 3211601) (lf 111063023288394) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1206988891270258692) (lf 1105978) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 11208532105) (lf 100064014319670) (lf 11208532105) (lf 11208532105)) (node (lf 7449862223) (lf 138001058430984) (lf 7449862223) (lf 7449862223)) (node (lf 679987) (lf 1130534362313244752) (lf 679987) (lf 679987))) (node (node (lf 46732801122309) (lf 9150539907251877609496) (lf 46732801122309) (lf 46732801122309)) (node (lf 167133284016172) (lf 117656200593466) (lf 167133284016172) (lf 167133284016172)) (node (lf 12618104422856248672326) (lf 1130517865612050452) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 17249018097) (lf 7010510426915794632724) (lf 17249018097) (lf 17249018097))) (node (node (lf 10805780617) (lf 954848891365916700) (lf 10805780617) (lf 10805780617)) (node (lf 16711622837) (lf 15301853284) (lf 16711622837) (lf 16711622837)) (node (lf 1008928926440472734) (lf 1103492970118201376) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3260709) (lf 8781505953182282924068) (lf 3260709) (lf 3260709))) (node (node (lf 123705863938193) (lf 1116987273641803820) (lf 123705863938193) (lf 123705863938193)) (node (lf 8412670172895966150788) (lf 1026938371241181270) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1621357445551800420) (lf 1130511270421233712) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3473755) (lf 8191291221909447508030) (lf 3473755) (lf 3473755))))) (node (node (node (node (lf 1204359) (lf 3178857) (lf 1204359) (lf 1204359)) (node (lf 15235080355) (lf 131953475846196) (lf 15235080355) (lf 15235080355)) (node (lf 12175256455500821782594) (lf 1117012562812010586) (lf 12175256455500821782594) (lf 12175256455500821782594)) (node (lf 62129856929871) (lf 138002669437008) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 1433735) (lf 119855828156506) (lf 1433735) (lf 1433735)) (node (lf 1342130966965346338) (lf 8043744286519220420662) (lf 1342130966965346338) (lf 1342130966965346338)) (node (lf 15101206733) (lf 1130488178260787212) (lf 15101206733) (lf 15101206733)) (node (lf 2007253) (lf 909828288926007304) (lf 2007253) (lf 2007253))) (node (node (lf 7822230220957683957892) (lf 1035911485635477528) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12282388643) (lf 1117024657037197370) (lf 12282388643) (lf 12282388643)) (node (lf 2039961) (lf 1130507970141470742) (lf 2039961) (lf 2039961)) (node (lf 3178761) (lf 999900282413105174) (lf 3178761) (lf 3178761))) (node (node (lf 119857237680274) (lf 918828887084318764) (lf 119857237680274) (lf 119857237680274)) (node (lf 1432213954964701238) (lf 8855473095452583051340) (lf 1432213954964701238) (lf 1432213954964701238)) (node (lf 7181475939) (lf 1103496268921569316) (lf 7181475939) (lf 7181475939)) (node (lf 3359031) (lf 999890383721447462) (lf 3359031) (lf 3359031)))) (node (node (node (lf 4630683653) (lf 3424627) (lf 4630683653) (lf 4630683653)) (node (lf 125905692565667) (lf 8265105214304626065460) (lf 125905692565667) (lf 125905692565667)) (node (lf 44535388872717) (lf 1080989263351119972) (lf 44535388872717) (lf 44535388872717)) (node (lf 131407076245678) (lf 1130534361105285182) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1204243) (lf 8486313005409049673752) (lf 1204243) (lf 1204243)) (node (lf 3288702989) (lf 1035927978309894198) (lf 3288702989) (lf 3288702989)) (node (lf 6107586579) (lf 1130514566540247052) (lf 6107586579) (lf 6107586579)) (node (lf 16577781975) (lf 828743704692031500) (lf 16577781975) (lf 16577781975))) (node (node (lf 6715326495144419672198) (lf 100066027552796) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1499191) (lf 131955623329876) (lf 1499191) (lf 1499191)) (node (lf 14832853149) (lf 134702523695130) (lf 14832853149) (lf 14832853149)) (node (lf 3293455) (lf 828752502127362080) (lf 3293455) (lf 3293455))) (node (node (lf 121506840682637) (lf 131952938975276) (lf 121506840682637) (lf 121506840682637)) (node (lf 15235375299) (lf 8486529211176512684116) (lf 15235375299) (lf 15235375299)) (node (lf 1603336999258325028) (lf 137999849930790) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3162439) (lf 999903583229689918) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1122313) (lf 3408255) (lf 1122313) (lf 1122313)) (node (lf 161635054706722) (lf 8855473082258443518004) (lf 161635054706722) (lf 161635054706722)) (node (lf 8707854107422429315212) (lf 1103466580228128776) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 141303419117745) (lf 134706147213382) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 1220629) (lf 131951596797976) (lf 1220629) (lf 1220629)) (node (lf 16040468655) (lf 1008918473160097850) (lf 16040468655) (lf 16040468655)) (node (lf 186922681532436) (lf 1103478675661520916) (lf 186922681532436) (lf 186922681532436)) (node (lf 2105589) (lf 909828289194442764) (lf 2105589) (lf 2105589))) (node (node (lf 101715094462613) (lf 125354795368476) (lf 101715094462613) (lf 101715094462613)) (node (lf 7010591510958326464662) (lf 136354072559706) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12913288357932669026382) (lf 1103475377931894816) (lf 12913288357932669026382) (lf 12913288357932669026382)) (node (lf 3277083) (lf 765702103586127908) (lf 3277083) (lf 3277083))) (node (node (lf 14966841503) (lf 8486484153190006341676) (lf 14966841503) (lf 14966841503)) (node (lf 125907840311491) (lf 981902373625217110) (lf 125907840311491) (lf 125907840311491)) (node (lf 131407143526567) (lf 1130511270018580522) (lf 131407143526567) (lf 131407143526567)) (node (lf 3375445) (lf 122058139566174) (lf 3375445) (lf 3375445)))) (node (node (node (lf 95118293082253) (lf 13691314252) (lf 95118293082253) (lf 95118293082253)) (node (lf 12416589989) (lf 119858981978166) (lf 12416589989) (lf 12416589989)) (node (lf 14966972619) (lf 134699301781512) (lf 14966972619) (lf 14966972619)) (node (lf 2007267) (lf 1130534363252768862) (lf 2007267) (lf 2007267))) (node (node (lf 99516071190675) (lf 8412679151501408124952) (lf 99516071190675) (lf 99516071190675)) (node (lf 16174686383) (lf 119853881704506) (lf 16174686383) (lf 16174686383)) (node (lf 16577716439) (lf 137998642249748) (lf 16577716439) (lf 16577716439)) (node (lf 3162371) (lf 101165002719252) (lf 3162371) (lf 3162371))) (node (node (lf 1269787) (lf 8855464061865049227292) (lf 1269787) (lf 1269787)) (node (lf 3959775259) (lf 15436071014) (lf 3959775259) (lf 3959775259)) (node (lf 193520556818512) (lf 1130525562998865952) (lf 193520556818512) (lf 193520556818512)) (node (lf 3211559) (lf 882806693175001126) (lf 3211559) (lf 3211559))) (node (node (lf 1008894837821472912) (lf 1116987274044571692) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 1468229558850871362) (lf 1117010363385987158) (lf 1468229558850871362) (lf 1468229558850871362)) (node (lf 61030076801067) (lf 1130514568956166192) (lf 61030076801067) (lf 61030076801067)) (node (lf 3277151) (lf 1071961172301643838) (lf 3277151) (lf 3277151))))) (node (node (node (node (lf 1597587) (lf 3391851) (lf 1597587) (lf 1597587)) (node (lf 1351717) (lf 8265060178308352278580) (lf 1351717) (lf 1351717)) (node (lf 120410416455883) (lf 1035951068054077536) (lf 120410416455883) (lf 120410416455883)) (node (lf 61030076833871) (lf 16845832296) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 1695919) (lf 8264843990133075312664) (lf 1695919) (lf 1695919)) (node (lf 11678351531) (lf 8486484158687564480566) (lf 11678351531) (lf 11678351531)) (node (lf 132505178579089) (lf 1130493675819008012) (lf 132505178579089) (lf 132505178579089)) (node (lf 8121147495) (lf 1071957875511640072) (lf 8121147495) (lf 8121147495))) (node (node (lf 47832446984211) (lf 1116976278928293912) (lf 47832446984211) (lf 47832446984211)) (node (lf 3557187621) (lf 117661435084876) (lf 3557187621) (lf 3557187621)) (node (lf 52232909840411) (lf 1130514567211335702) (lf 52232909840411) (lf 52232909840411)) (node (lf 3293449) (lf 855766399552307222) (lf 3293449) (lf 3293449))) (node (node (lf 18143888236557) (lf 1035922479140782124) (lf 18143888236557) (lf 18143888236557)) (node (lf 12819218590) (lf 1117004865827848268) (lf 12819218590) (lf 12819218590)) (node (lf 7181459523) (lf 137999715991588) (lf 7181459523) (lf 7181459523)) (node (lf 3391803) (lf 936849888971980842) (lf 3391803) (lf 3391803)))) (node (node (node (lf 11074084997) (lf 3375481) (lf 11074084997) (lf 11074084997)) (node (lf 15369347237) (lf 8486484157588052852788) (lf 15369347237) (lf 15369347237)) (node (lf 114912724082829) (lf 126452293779558) (lf 114912724082829) (lf 114912724082829)) (node (lf 62129856716849) (lf 1130517868833275972) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 5570224147) (lf 810731504266543128) (lf 5570224147) (lf 5570224147)) (node (lf 95119232770189) (lf 13690830906) (lf 95119232770189) (lf 95119232770189)) (node (lf 14295916691) (lf 134699570495500) (lf 14295916691) (lf 14295916691)) (node (lf 2039929) (lf 7453151215494289850380) (lf 2039929) (lf 2039929))) (node (node (lf 7896026205551422750854) (lf 918820090991296540) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 11437512784544503578662) (lf 123159664394326) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 14832803997) (lf 1130511268944838682) (lf 14832803997) (lf 14832803997)) (node (lf 3227925) (lf 828759099197227040) (lf 3227925) (lf 3227925))) (node (node (lf 990879889489084556) (lf 8486421102795223040044) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 55531042021443) (lf 8855473099850629562452) (lf 55531042021443) (lf 55531042021443)) (node (lf 1099004218327990436) (lf 1130517866820010022) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3293511) (lf 936856486981271620) (lf 3293511) (lf 3293511)))) (node (node (node (lf 145137145552900) (lf 10201653272) (lf 145137145552900) (lf 145137145552900)) (node (lf 12282290339) (lf 1080962875072053300) (lf 12282290339) (lf 12282290339)) (node (lf 5436465223) (lf 1130493675550572552) (lf 5436465223) (lf 5436465223)) (node (lf 9445818464107209818288) (lf 1130525565817438282) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 46731190509587) (lf 8486421091800106762264) (lf 46731190509587) (lf 46731190509587)) (node (lf 12819226791) (lf 112158642372666) (lf 12819226791) (lf 12819226791)) (node (lf 14295802005) (lf 1103486372243030036) (lf 14295802005) (lf 14295802005)) (node (lf 2007261) (lf 8191210129628363997196) (lf 2007261) (lf 2007261))) (node (node (lf 10805780631) (lf 136349911810076) (lf 10805780631) (lf 10805780631)) (node (lf 9076653869361651826838) (lf 15033253984) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 123710025162959) (lf 134702523744288) (lf 123710025162959) (lf 123710025162959)) (node (lf 3211553) (lf 936849888569327652) (lf 3211553) (lf 3211553))) (node (node (lf 158331889221656) (lf 8486511174787770613804) (lf 158331889221656) (lf 158331889221656)) (node (lf 13758931077) (lf 8412724221582542372950) (lf 13758931077) (lf 13758931077)) (node (lf 130857387704486) (lf 1130525563669954602) (lf 130857387704486) (lf 130857387704486)) (node (lf 3490133) (lf 7674728344649111994430) (lf 3490133) (lf 3490133)))) (node (node (node (lf 112711552835717) (lf 15033491552) (lf 112711552835717) (lf 112711552835717)) (node (lf 828759099600830600) (lf 12214681654) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 1712209) (lf 1103496267042521096) (lf 1712209) (lf 1712209)) (node (lf 2023651) (lf 828743704423596040) (lf 2023651) (lf 2023651))) (node (node (lf 86321931657349) (lf 9150566928849641881624) (lf 86321931657349) (lf 86321931657349)) (node (lf 16174686353) (lf 123152416636986) (lf 16174686353) (lf 16174686353)) (node (lf 1108007568553951382) (lf 1103469879702585366) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3227907) (lf 6051252714582900473878) (lf 3227907) (lf 3227907))) (node (node (lf 50031738707987) (lf 1080949679992946716) (lf 50031738707987) (lf 50031738707987)) (node (lf 483381) (lf 136355548954736) (lf 483381) (lf 483381)) (node (lf 15101321425) (lf 1130494776941264932) (lf 15101321425) (lf 15101321425)) (node (lf 3326247) (lf 999900283486847014) (lf 3326247) (lf 3326247))) (node (node (lf 2885984291) (lf 1008905279020417076) (lf 2885984291) (lf 2885984291)) (node (lf 1712325) (lf 8486511200076538052698) (lf 1712325) (lf 1712325)) (node (lf 1630363545429098538) (lf 1130525564072607792) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3408225) (lf 1071971067906097222) (lf 3408225) (lf 3408225)))))))
set_option maxRecDepth 524288 in
private def p42822 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x32348488d7b0d1219f438b8059214e00a467d839f02ca439e16f835ca1cb0e6c19b90db105e438464690911af60afc6f290d7073e07c416f81b31b9633ec85480290eea1be438b80591c4605141a68d2aa1c706b44f850a78282054c02c802919f5424684890e1191942461cf82df1b960e6c86d882f057e379410083372122429a870c27b1c45437e4268774a1b7330441790d9219235ec36990db059a43840eb81d3039e39dc6958d4d033e438c0a390dea1c7276486050e1905e431c86c50df84f2323286ec84f0ea5436e660882f21b243246bd82d5054a1b3c15c82a31b4200740108031217e35340cf806f0e461be43a8839f013a075c0e9842d1cee34ac73280bd0a3e060a86cc6d305960b3c16d90d2a1af023c048839ea1ab0b3c869c20d0545411e21786cf088210fc72c8e471cde117c1d390cf1cee11dc2b685710ae6138c82350d1909a1eda867c45f01161cbc39986f90e021f343dd84850a8a0fd2866c7532197213c39850c98392431e16a839e905f20bc71150c58eba0782861c1df0116427c3ae49f18d9e0652417d0af1bca27c44df8d7b105e38141cd8337069a0d2c6958dcb040209dc13e82551b4232343ba802b028e1be4813c71700b126fe0e4839e905f42bc6f2882f054e36841558cc1008a27c43678d7b04f63234861819b0106023c4df8195066e0d341a58d4d1a56372c05e8201204d430e1cf81d703a6073c73b8d2b1a9a27640a390c1817a022c39787310e661be437e87010eba1d4c3a281e10306151409150bf839e425a4f8c9f1073542ee0618136a1271c0438d806093e302448578de5105e0b5470282a71b420aac660804501060b7c6e58201066e0d34695827b191a42446bd81ad036627c2848c2550eea1be438b9027028e000402c5027828e0484810c2550e8e209c3bd49f19a9a02f467d827b191a051401489dd824201644edc7411323213438b4925909e1cf2417c39b21221b3c41789dd124a0e7c16f839b215e3794344867d071a34ac1ae90bb06d61a9c4ed86e920424072492c6cf0d0e19f40eb81d31cee34ac72c84ff09da2722417c39b212242bc6f2892521260e7c16f839b13e2269c41789b10d1219f4695835d21760dac1b184b113ee2644350901d060e409c41f90bd90aa20ca849c6870cfa075c0e98e771a56396427f84ed13a1266621f8428924b424c49286cf1a56266473b839f013e0b6c2b88de509c642ee85d909d816e02f484e49999a562494367854f1332147c6a68199215e02dc6f290bb87360e7c19b82df024a372c85cc7490402095485bc7070ef926662a78543124a1b3c343867d1cca42bc27f8de513320ddc6a68199003e10b404f839e924b1b5436886cf0d0e19f4047809d03ae074c0e781c91cee35346bd854f0a8e147c84c8e65085213fc49289cb037e10fc2c850b590ae207e428881ea1671df404587070e6d42c636790a4a15f0b6c14f50ada07639da855c34d073542a61008254a14f4244695482f905e0e6a852c0cb0331428e174808b21431e2484fc84d0e5d426e17487890df21cbc045845f1cb142660cd819d033e33ec66089ef8086020a4ecc46b1cb126fe0478091074520be4df86d10cfa19d41b586cc8e1f1c3c41749c1a0421b024dfc6d30da21a1433a85bb13de26fc4e083ff0cb126fe73d86750da61a142dd867d0bd6176c4df49c18d9e27b44ec83dd07aa42644e049bf8d9e27944eb83dd07aa42644df49ef8d0a19d436985bb0d9e276c4f783dd07aa426a84ed0971a99426e4e190998856103c73250978d9e0662812c69d204942561a58e22a1270e6c848c34d1c450e7624b865887370e7404d839a8f3b0b8c31b8713813a0e7a10bc7130f39085610a82170d21423e128833ea11b1344845c7df0d8a1c4638888488e2b1c54429508983ba15e2096c12d06b9421e34e86ea8f2b21443ca50858d32421238ac715107e1b12842c311065d420e0eb839f013e15ba840c6930dde1b3283fd0750af141f634e86c4a0f7083c01150798fb6134283bc6a90dd51e5e42a8796a0eb1f6442887fea0e704741a04837906e19c23edc8450fb51d3e388874ea0e31f5c3f4c8550fd11c36386879b068141be33887ed108a20da836c7d70fc321543f0506b8d2216ae00e801f0b5541a6357811d09e1419e16c829c9057214c42a882a974715dc5c9c843108a20025c8c4a9099d2e3e5c78b910bce17b45cc4b91974617a45cb4b8f97262e442f58b8ea0cb0bb4831c775109a1e22830c7bd20bf209c3a342118132008a107c20f04221a4282ec0ab038e416e0ad81f0a0b3196433182d720af11ec050505588e6414e0e58568a0a31174244504f8156071c0ad81f2a09b146c81d903e8fe721343f9504b82a6030c08841f98a7211620fac1f9011e07d2824c60d0dc5411e1fa8485208b1edc821c84d0f99410616b8634a07f31f428f8c84a07b1a6412185c2a073072c0f8456b875e40e22b3c56b013a159a81dc1cb0b0a11cc2b65039887640de2388424a06b093411c8022a0671504371503185ba0a7a817c213053540b636185b520572104404c851101140a629c86e2a04f165c33850258d86408e3749021907e407e42a8852a03b1a84362501b8d461b1280cc95d07062b3a80bc389136d405625e84bf0045404e30b808aa023084c16c8268a01f1514806c4b10a41) (q (ReplayFast.packedGroup 6 0x34c28d3d0c10cfa1a1484a85e50da61b4432d90e0a34b17448b6519f85b60a8c1cf8021013a10b286bc6cf085232d421f8e4c8dfb425437e919f08d2435a870cb71222618645be470186d20e6a37ed1a7234a467c84a846921c242bc37e8d5901161ccc38087790df2319c13d8de31b06172c8d6c1fd04ad1be604587330e021de439786f90e2e051c02c80031bc6172c12b46fda12a44c4234919f234a469c87091ad215e448c86086d30da21a1433e81c9137e024404f839b066e0da40f8819b0dfa438c0d58ca519aa0ad46c1827b0cb617746f18c670c7a172c0a289148dfb1b3c699808b0e621ccc37e87010ea61d140c181250a3e138c2b88ddea35b42bc8d651af8c7a378a870d09508d244c415290e1235b378c31e9108a1c3467c84a846921c1469e8cf909508d20bac89890c1234e3434870c2db054607ec87051a78bf2469a8d5c7832353446417651a78da61b44342867d0cb61774694863d0b9630ea8d2d0c105d644f28d1c2a7193d46860148058a33f425486091310da61b44342867d0cb617746e387078c7a444a175d0c1212a074c38382eb05b60e8c1a68e0f0ba236aa8cdcdbb0ba23922175c70705d6466a88dd11b00e546764278724a337430484a91959b6e42b62e48dc685d71c1c1759195212a17441008e49233642b484a861f21c1466e84a85d122620aac65a89991c9a118c86b5199866e42a2175c1d321621c1c860909505d6453e69885d11a810bae84a91950e0e44c42fc846905520ddc8a78b150df218643c482eaa15b0a4c3c186fd0eee42b285ec5b50ce242f4403519786ee2bda8cac707212a43046d185d11bb1464e30c861318254646054918f808a020a8c6c2012292462e14987772313213c3c1513fa27e30ea8c3c615181946166dd90652291460e0cf9181811601c48bfc72f109a1c8a8b5c047010d458601d8082a2bf18544be515d961e185458451598d9e302c585817d12f542ae36a803b007a0702383c70722be42ac8b05155804e45bc02e82570e2e002c37c87b707ed1c1e8ae90d9218219f434285e5212a44c4367915522b21c1c2388429093245ac155917d93ca45ee4f5861513cd45ae6508cb5189a4524236916ea2bb4304898909522ba45ac8aa8707133311c44cc47078e0e45e6234846d1c911c1e38391779b6e45d685991488e0f45d48a4877d22de1c1c63e87bf228945d66dd9173875a45928b8c7c10e17022c3858738a2df1dd43be86f90e0e1c5c3df9106a2d743048b59169212945b6859825aa2d7074c16d829f07460afc1a6827ea2d33764633846d22cf022c39787330df21c0438b87bb220f441c02e515da1824254898915922b9459604583f70e66458e41e87baa2c30b6c6e9515f83a60e7a8aed0ab0502374c16d915b857e0a7a8acc40522a9455e3be87f90f7d455633e86850bca1b4c368865f22aa45243ba87790df21c043c4873322ae18fc726846d0115455e61d8b0b051a0bb28aacdbf08c618fc8a9cc3b16160a3488451518df2453e397808aa29b095c8a5c1fb054545261008256a28f17448a2c3ad07ed450e1d683fc93331b3c4cc5141836607c289fc28d161544f6344867d06ba0e6a89dc3ad09da0ff2898d0c11b4e44c484a51398e0244de399808aa26b17441fb5133803a0a8a898d12d01161ccc3808779214e095485481fb1b9e44be16d82a2a25b11b46f9512b816616340fb51298bf20eb428f841aa24f160c0fb49ed93ce44ac4f650c1a12a449c8609128a25718744fa512985be0d2c1cf81d71bd232b41558e1b08de022c39786f90f120bb431e8e1ea24f430486c90af21e144963a28120a24702dc05e90bf1a65448602c80010241447e231910aa2134424045511d80de0ba488dc7252233213c3c550f388e20282860d0c104da430484a909d03ae074c0e781c907360cdc13790f31a29445e888808aa21f443c0455115907a1d12889cb8116f218745b951118e8a20f439950f398de358469c90f3028e02f4887c735221b417c090510b811618fc884c73705de1e463838790a20f00141fb51058bf2347a860c2df21820e7a880d1011b15440e0d989eea2030a9c6e950ef909a1d02860c6d305be43941649095011e075c0e981cf039243bc6828d2f1aa2366c23790ff2182051c6c5827518bd43fe0cd819d0106010c66750efa12a07240e981d721de35746888dff08de43f463582751bd143f601590fb828e43e602c90f78116427e84f8716a1df425416f90e521e207fc0eb809d054e0d2c87750f589da0492877d0ef0f121be439790f39c3611bc04550ef8d9e0bb431f8e1721de266470950f18696374a3abc8270ead43be23485f9052643b63c190eb8dfa43a6398808aa1cb084c1515095a12a059286dc5c507f90d2e1a5839a905f418c17441659b96059470282d5073e20bc86d82bb1bca075c73b89d921af022c39987010ef242b20b2c1651b42372c0fe882f0da60b9c16490e105b60a8c00c90d708b6276405081d71ced438604587330e020e6c3bc833704a9059686d882f057e37940b281d71cee276404587330e021de484a8dcb215b42a4853c3370735425684a839aa13b0b7c1cf499193221dd2848c6cf2136428c73789d921590596872814121b60e6c19b882f057e37940b286f90e821dd48548dcb06a634ac84e812082cb43940a0839b21c2) (ReplayFast.packedGroup 6 0x434c6e7523d85ae18da91cd2391a9948ae106922aa477014c0ea84f9027148e61bd8de4a46f10b46fb47b3907a1eca91ac2d11b4548ce39c83fb0f831eac3e0523185760a7a8bfd17f011543361bd808b219a0602821c08b0916410c397522f85ae196239ec029033a016c39e80f0a45b373c1bd8deaa4570ae4150520f828a483a914d13f03bd333e0138029199e32444978cd8a44f01bc02d9225a2621c9a911c0bd024148861bd8290a43f151460e521d839e431a901d2030115486e3699219859e0b3416882a2a42f0dfc56652158e6e1cac045846108ce11ac8d38d708f3f21443cf521383be048488a8760a4231b3c0ca86d5212e03140e1806b2162476c662920f829234028c7c7d50f561cb2516c78712d31fe4395492f814e0b048c7470b8e161f5245cc21305b20a8a452c8a5117228b4071892e914b229407080e912d1229647580ed114948363fc8704a41742c404e81d10c66482669286e51a55427e84f805aa40f004401d81c3032d480e4138734a3ff194c31951c389564232388c7110fbd46a65c98578a1b31a7436147eb90a21faa421c84510852f8e39b808a921b34f48588d16915f432486c47e78fce201442e47d990a21f62311d1f9115e243431191c31bd62f8c04d809d03a246a471751fda3fa38da8d4d1a91c6e18cc31c910923f711ac71451a988de47fa5f1d0b1238647ec6f586d50d9e06640ca801d002e007c06281c3240646a45f18e3723fe116c2349205885a38aa5f1cd651a2e1b5433e86d10d0e480423a847b1c5a38bc2c88e2909fe15d42768be2a4031b4436980a10c6602a433151a99bd63754367809f085a38ac90082e11b5e463410085c5052618b43c18639235148066f592011c6d480e36791ed0546020404f82dd085238dc715920188d247fe88491fd8c7a38ca8fdd1c30d9e07140cc819521c6007400f80c5033632bc670802f00de1c94391884f109a1cc43c091fb0546027c16e842d1c6e38ac234808aa3f73754149820103fe36bc6c6826d1c1147d61518dd4a38742c483286890cfa1b4c1b0835b04c6439413682c91369188e4868d3d20ca188c4578d3523f20cdc1318d3123860b746a690a308da35028e3c63f1621470e699918b8402462c8544623915e47e431190e5136a1b4c164826d1a7141969008acc923342a412a914b1a65188e4868d31115e34d469e91f9159a2df417490a3071e1e3422d883d0ef2096c8e886231a99243645791f923c20bac8fa8d35238e34c41cd839f0f3a0cdc04e85c50c66096c31c9064915f47e48fd91e123e647e48fd839b23f247ec8648d2d23c219d434486850cfa1b4c1cf81d319fa470c1ae870104ee09f41b58c591a9616f40a3890d115e246c17d85ed1231470e8f0839f03ae351c0e98cfd219234b41358273238634bc62c909508de43f28fdcacd23f634f44da920105e60bec344867d23fe099c1ac91fd1a9547fe31790e11a9947ee56686890cfa42c48fd827106c247fc900ca7f071e2df28ffd1fb1c6647f6342867504ee1b4c2de82710cfa26d45b482fb16f2179c2f08b70a3f742c4344867d06b62b3453f8b7d071e38228fcc381159947de17886390c5947d68f091f3839e0e7a8f8c6a70a961baa8f7ce2b08d238da8f6c2a1053e007404d9096a3d700b402e51e9838a438a8f3c5e9205942c60e690b0a3c71b3c8f151e58d9e009c0148caf19c2478e06281af032d478617191df85aa0baa8eec2e3073d440e0529102a3b7051c0a28ccb21c632428ecc447010d214e42a8853210d1cf639e884f0e31475e69985f91a8540fe81f8c58a3ab1b3c36886d3207611ec8e9c6630c654746342867d2361473e23a80a0a39b368c6ec825b0b9a378a8e5c00300b9472623d856ca38f0b9c8e182eaa247377c6ec912321e947161d6800ca3870e6c133879ca3830b9c17582e3073e027431b91bb04ce0e6a8dfcc67237b051c03051bb8d0a19f42f051b988d636da8dbc1d3069a0e8a8dac0a322c127be04789ee998f46d46638c91033a325a663c1a5033e331a8dacccb1a5a068c64d51b3999e050c68251b18bc218da886d10d0e6a1dec045862304b9468e4268780a2a7454c8d18ca4a34f1b3c21490d7085e009c038519f907a1de28c2cd0d19aa319c8bec1450241454e15a82ab1b0544fe3b09131907a1c6a857c5f91b7527b6045911102491bf605b80bd23611be636789ec85d7430484a86850cfa44c437e82eb1b7617946db919f0df2368a4f6c4e309da15c46e146f988da1b4c368865b1b8e18f42e4915285d70bac860913d234e1bf417590952262430436986d10d0a19f438089ed04f6196c2ee86f91a3e31f4731863d0b9624540a38d71137e0b6c6ed913f23091be613d8d9f0df245f486c823b13323954585837f14ad395631f863d1cd51be66cf919f0df218f48ae828d1bc5367e2e585d11ca91be63808c43122a44fc3108c671bb2343437c81451ab233548aa81c9137e3294048914093db469c37e91312182425436986d10d0a19f432d85dd13da36546cf919f0c7a172c1648d83227e45f24f6c6850cea1b4c2de8283215e467c16489ed0c7a184c6f182a722f927b64f682a7056a37646528de30ba2028c01d8c29010e16c42208dd6a33f1b3c8cf50af83fa466c73190af04ae18f483250af854a0a9c8578ddaa2df45bc12b51b1a17e))) (q (ReplayFast.packedGroup 6 0x22c399883d0ef24482943cd47039634b293cca6f0a8e153c534850514c944f637e8d550396370c04d811b137e36bc344867d06c2065c698809d0d9e44f46d182a3004210b46dd92758a3e29de3678a7716b20e3c562513d8dfa35540e58dc30136046c4df8daf032e34c4367867d0d0e0dec5698ac50a9e13fc56147018a3e2d6237ed27503ae49e46e186fd028e046c89e80610e2e1c6c426883d0e821d84091870103c94a16849878ca5070a944f747018d9e15142a58701120149e685390faa4eb49d487d927503b6046c0cb81d9028e026c6988daf017a488c93c92130e8a32840cd819d107a334c3d289ef2506368c93dc37b072149d60ed811b032e076493a8d311b5e068493d5283854a48c415f8da71afe4a0601582e900b249fe898878ca4f749e465081971a62051c04d81df0ebe1d8c1bd88271b461e3c14f9231054a0ba46d35279832e34c40a3809b033e077c3af876306f6209c6d18729053e0a94013806e8ebf02f43af8180a4eb49d419c91f50236023c93c8e2d24f60094013802b005a32bc6c68e250106021449782a50882490c715845d214549f687b8060a4f7065c69e80bd028e0274367805b0e2e213437b800d074a10b471583ad1c5149e60cb8d3d017a076c08d81d9028e0274367927b00b61c5c42686f70e82003409183a509c610b42b38e2b0ae649e293dc08f004a009c0168caf24ee389293cc1971a7a016c38b871b109a20f437b8761001a07841d492791c4947d604d81fb040247d293cc08f033a067c6708caf008649de2238084a4eb051c0cd927503c21d8441e871b237949d60ed8197066e0e6c19c8d3d017a046c0ec81470d9e15cc2b384e302461d04426871723791d7e36787550ea620f442787450ebe048c937c1e124b7138c2b98566a49300ac02c513b804e44ea90ac02700b1483e2e28636a277067c03751259bca48ac6d050fd8c6e381287dc14713b9065e0e89215032e43ec6e14197813a026c367913b032e119c237846108d627643198e4d213f49947244197917243f492d81c5032e35640a3808b0e66427c41e80012249427e92d81c5117235640a3909e832f496c0e290b10d9e49d490781471ac249246658027018a022c0cb872f03362134391806f055649ba93ad0fd24b643e4000910ea493326c8f18ccaa27743f492d81c503a235dc89d808b0e5e1ccc426883d0eba1d14924513b917207446ef925b038a35dc0a3809d01361b3c9398e5f085a394400f83af08be11b40cb8e431cce39dc0cd802d133218cc65e8653244e0aac6ff50fda4b648540e281d1013a026c04a86cf066e44ec6e18d771172051c6ef8e1b04da366c01581ff21fa016438b884d0f6e1bdc9398e5f085a394401083a504d200342e2811f07f149ce2328e50a37339dc2fc8e5ea27744ec87dd21524e646e492d81c521f63552939c027005232848f18cd2a4e300b402d513ba4b6071404e809b0d9e22e489d846708de118423589d91bb218cc7248d6d1c9a10b486b81470ca6007c0138df3032e0aac0cd9226a4df09c46ae513ba2e244ea936c63905e237ca932c499085144ee19b925b013a026c04a86cf22764994931820b04da09a470985c5085a383c935c3a507ed498e04e86cf1b2a10b49318d92a4d322e46e9826d1b05499e931842ca1b7027404d80950d9e38ac2168e2900420e9427690db04d1499689d925b038a027436790fd1ae210b46b69263874a497e27683f4a4bb13b4577513b9172496c0bb8623038a44ec2fc8d591ba609b487e8d82a2770cdc92d925d24be171489d8d9304da383a930cda104da388a92fc09d0136025413486370416368292ed25b038a027404d925d0c6e171489d90fd1ad9497687e8d7aa4b748540bb862303a242c46848d251172492c686808b0e5e1ccc426883d0e2e1eec92e833724be347c2fc925b1a55497e04e809b012a1b3c2168d1d00420e9413485c507ed497685881d11a4a492c0e78d1701161cd441387a70e6620f43dd872f109a1c5c92d8d2b0dca0e5292dc09d013618dc2e291071a3949162ba848aa42b07448589245242a3494925808b0e6620f43bc9259813642a412a914b1a19482e9058d10a42b49140e281d12162027436789dd241e051c6658d77018a065c0cd91210efa1fe490a5121813642a412a914b1ab1277689087f90efa0954003800313b9448638f87492241495e23789d8a4ab022c1ca92518e6a209c3d3524f9ab248ac6a852498d9e051c09081df016e4922922d24502ee188c0e790b1249e490c905d0b1039e345c0e88d252496026c04590a30e5e0a9442691ed0f123434178828d0c72482c569524fa1620744692924b038a05dc311809d01361b3c045872f109a1c8c9278c95004e49449078cc5018a065c0cd807100de10bc152842923da347c68684330bf2494e69191ff1a554946858924f192a009c0e88d25249643e2927d0b103a2349492581c51a02022c397884d0e2e478c662924d8052052402c524b88d63472922c1c5039e0ce48f28d65028e016438b8719109a213c39787410e4a4912924c19b032d49160e781c51aca051c0e88e2f248a338405c812309da38a2923c467011549160e781d11c5e027436780c5032e066c045846708c211ac8d38e2aa48737ac19c8d10a197003404590cb0df5490639b82910f0f1fe43c3523f9b0e) (q (ReplayFast.packedGroup 6 0x7546cd826d1c354a1603086390e371c6c41e878d05e149e64cc8e2aa383051c682826d1a2946fe1ca92550c7222e402b8ddf03aa3434178927f237d0bbe36886d3072a198c31c88b923820b2c4cc82ef1bb249e46ed42ef8da21b4c1ca866311724704165899924aa18e40cb928503ae0bbc6a092791a854a167288e5f24f3119488442efa4aa18e493c837b05de1e343c5883d109e1c6c3c191cb052147061ca809d013618dc92a8639238249e44ca89bb071e099c4c952799c5e075468b82ed028e4a1292cc37b1329495604e86cf0da21b4c92a846708d6427c33152558c724242929c2a3249f07ec95051f5a2ea34ca850c46b1a8142460458969a1420bc21cad2a707291c061bd8af08dfb0bec14f4395872a071c0e986fd01361c046e58d7b1c6e39dc4ec808b0e5e213438b89691bca0a8c1068db3a51e36824b4c1971a9a27640458731109e1e0c3a9809d011e1b3c1bd820105220a9484c8181030a0024000851f1cca10a472c842f230633044cc90cf1cdd1c061ca81d30dfa065c3808dc31c5e351c4b48ddf06f636cc2368e509b6725a46ef8201013a1b3c04587310e66213c41e87830f760a5c2fc8e5f085a39441d2913492d3027404d86cf05460084106842d1b36397c015846922751c061ca81d30d9e11bc8488969249e022c399883d0f7636cc929925503a6026c36781fb23ea0a8c37287011bb5495623781d32542174471486e508de1b3c5ac929f0a3e37da927c46f032e026c6988d351a660a8c0fd929e92d34244237819712d234c469a8201253d42462378197013a1b3c8488623249e475c045842d0e66453c6a083a5107a1eec1fb524f832e026c9188c97004e44ee04591218e5e213438b805ca12311bc1ca81c703a6026c04a808b0e5e1ccc39a884d107a209c38b87bb0ef21fdc4b48db3212235546b28d711ab2493c372851f054649242ac801d22420504271833702754246237808b0e6620f43dd89691b661cd441387f70e5e213438b8723072a074c04d909124b21b9492a851f1bb60a7c91882a5227632da92cc09b1baa0a7c91882a5227632ba92ac395038e155c6ec819701361b543679231245606fc4b981dd033e492464f509188de022c399883d0f7625a46d9839503a61b3c342867d0bca4244929cdaf1b76492e372851f232f0dd457d509188de022c399883d0ef2026c2e8914d20c71b3c6ea8ddb0dca147c6064db3813a026c367842d00420e941518da3226a37624b4c46f01161cd441387a70e6620f43bc87bb0e5e21343918395038e074c04e86cf12d210a4216842f074a418c1d7847f133242446d9913d196a067c8d34db39b663284016819f00e144f62e89148a0c70274367839503a6071c237808b0e6a209c3d38969085a0e94399883d0f76418c848cd55226a35b2831c3950d9e02740e9846f01161cd441387a712d210a4217872f109a1f348318e2d0aea12124b4c6cf20c625a471550638dca0dec1c9472b8d9e35946b8837b0bf2147c57b43958dfa0e546848d250e56492c8318d2b0e8f1d1c9505063872a1bf4692809d01363424925872b0c6e404e2e292a092d3147c2fc91968e9317448b246fd872a0754684872b013a026c37e82570b8a18dc69587478ba23472395c09b03f608041518d0c8dfb0e540ea81d71a2e065c67e8d090dfa1a2433e8361013a026c3be87750ff2213439b87890e56490c17890650c72404c3198d2a8e5707541ca819719fa34240eb8d170efa1fe439b808b0ef220f43d287850e56027404d86850cfa1d1c686820106f60e4c14b8621236234aa3a3c19703aa33f40e58d0101360a7c91882a52276325237ec09d01361b3c92c877d0eea1de43fc884d107a1cdc3c487a501160e441bd8d0d05460a7c01082a5085a0ba468f8d1108d2117492943958d1219f408d86fd227a4a4c1c683610e920ce41ca838d0236065c3a381d9252a25a2537c46d1ad925a66ff8a7712d229823a4c6fd227a4a4c19c811b0d1219f41c68361072a418c3a4874714de39da3a3c3390e8e0e52537d0911bbe0dec537929114d9424604e809b0d9e0a8c14f8021054a10b485184691cbd1d2619c9063072a065c04d874924f24244372846f24a94946928808aa123424491c9287854a0a7a831c09d013618dc31985c50c72418c12d4395832e027404d928712321df43ba87790ff2213441e87370f121e941ca86e51a9a18cc31c92a905e234d2954c09d013618cc0cb86531a8a4a8e230808aa52b49e453b8a8502fa151c49b81e914f149e6367927914cd4a4e94a86fd227a026c94e9293254638dc953c09d254b026c8e852a3a3ea11bc94bd297254342cc12b529f81161cbc399884d107a1e243bc82f104ae18e430985c521c1418e83182f0a52b026c37e929d2526065c4df92951a594a760e581d71ac94a6e002805ca53313b423583fca52f1744714483590a220d43385295a27a1bf404d89bf07360cdc3a4c0bd22421df43fc8749024a13b46b652939c5e26fc6bb5291813a026c948825b0efa1fe439b808b0c42474473b5291813a026c2e2861d0c6e39da947c02b00b925a604d837b02fa377c151829f246207ec1528cbd04aa009c03789690ef91d1e19c8746a51b08041bd928b854a0a423a3c1cb017a1b3c6b6928b1aea15fc2b384e3024a1d1c413877b22414a2e0e5845f2513) (ReplayFast.packedGroup 6 0x4af43728e471cca34ac1d4925e8ebf072c0e3926524ba4aec1bd929101161cc442787530df61d7c012804b009a011c8dc92bd0dca39946958da1075a02f40ff800ca37334946798cbd017a068c0c0475f8396071c932925d25760dec0cb929101161cc442787c50f061d4c3af81fb052e46e41bd91d9257a0eb493b475f8396071c932925d25760dec949929101161cc44278753012a008c05b81870ebe4af428f92778dca39923afd26524ba4aec1bd929101161cc44278753012a4a4c01180b70302066c93b87c50f061d7c72f8cbd075a4afa949d26524ba4aec0cb929101161cc442787c50f061d4c3428687002a0e941dc92b306f647643af9293038e072c6928e5f017a17e40c092c187120a52949c37b01161cc442787830ea64a4c0ea8e5f258235da949c37b032e022c398884f0f061d4c1c681d92526347c68092c18bf20a5c00381a103014a4e1bd808b0e62213c3e287830ea602f40c0819b24ee4a4c64d8d71257f17e414a806d08314a4e1778395028e4a4a3afc37b05de0e5473b81cb03aa35ec695814725261d7c0cd9276a3b30dec367867d0d0e150c8ec81c709fe4af43728d2b1cca13b428f8ae8a57b1a1c2a1867d09fe1b3c57d8aef0a3e13b468f52bb872a22e40cb92b98c46475c6a651d9871a023c8ec819b24ee4adc0cf872b1af54ade65b8cc10a3e4ad62fc841aa4ef023c93b51d986f61b540c281810a3e001c73282910dca0a944a591d9037d4ace342925d0d0e0ee400a8197072a22e4948926501161cd441387f70e5e21343ae808f0d9e37946998ddb255635649578447010a066c958d2ad2496377a956c39511724ab2957c395117235640cb8d330daa32940df819f12e6377c956c1d51a1a051c0ef49738d9e1b9428f8972a557071c0e58d0d1bbe13b4372851f0ab149769488395117202743678429085a10ec4cc842f24ba4aa66eb9295a53e022a92ec3a5002a007c9489265032e022c94a929f1c8e34fc65886e506f6009c92e9183038e35a292ec5430cfa1a1c27f925d1a314a7e397884d0e2e47aa94ad29101161cbc4268717252a072c8f58e42a52b065c948808b0e5e21343d787170e461b540df92951ad2326c01683c900e2016c2658cc70282044294ad291032e4a540ea8d471c864a7c65e5295871a4a440cb81d9252a346464a8cfd253f00b48c15295832e0e54948808b0e5e213438b82ef028e4a4c9388d3ea5270dec3af819f04e232b2948d265072a22e40cb846d08d6117c8bc8d4d1bca425473b8e6f133238dc0e581d519820dec6bd8d2b033e4a160a3875ea4cb0bbc04e809b00ae1b3c319865324ca119422f8e5d24d710b41d78406a4d302f40915265813a026c31b92618b8a459a92ac739011548de2168ddaa46715d48215213a53a38bc0e48d76a40b0d2c70d51af8696345284fd1310fa10bbe177809d01361b3c36886d3213e44b470286330cc637cc23292651bed427e177909f1be543f61bd80090016061c20a8296a13f0bbc0458733107a1eec04e86cf1c06427c1fb83a5075a48da84fc09d013617142e490fc93b313b43728aee85df027404d86d10da6276431b86330b8a18e4331847f235e0bbc0e381cb213e459c0cb83951172022c398884f0ea602746a08e511bb234741bd80bd030e442428f82ab21ae392284fc6d10da6198c04e86cf240a3944233909ea40b1b443698663013a1b3c235846524ca397a177c6d1013a026c4ec86330da6198c31b85c505de1b3c6b6916708ca49946b851af93b2027404d86370b8a0bbc94e91af1aca35b46bb81d308d6340404584ed246546be177929d13b2027404d86370b8a071c0e48d171c5238bc276846b14df45c41fd49d985de065c1ca88b92182276494e8d651a7a38dc6ea8e2f038e29bc68b808b017a1cc486d884f0a3e1d4c1bb818693b30e5445c82ef032e2764537808b240a1ccc6968d59107a0dec5698acd0f7617e48d7520583960bbc1ca88b913b2022c397884d0f1248143728ddf1c3609b48fe8d9aa40b065c1ca88b901161cd441387a7038e0e4c9028d0d06f633f2902c3951172022c39a88270f4e0e4c397884d0f121c5c36992051ba649a4136802b05920ba402c9153028a440c66a520586f6188c14690a293b30e5445c8d7b1bca072c73b89d901161cbc426878924c247f615382e8a35f29bc04e86cf0dca18748d781cb1ae210b49358d6ca35f02743678e5f085a49ac7284a6f94de11bc23681cb1ca1436e8fd808b0e6620f43dd90db066e38a4870c4ed13d9186e1ca88b91baa0274367802b03fe003414983a50bf24812177c2ef072a027404d86332182484c87088b9032e1b3c36991af0c3635346f2923924b22b1456682cb2146426c2098e6f133239928d7ce370c37428c30b861b16f9438604e809b0c6647f404e809b0c660e5445c8197235e2b34832923904ce43828d7c09d013618cc1ca88b9235e2b4c30a8de5054e49828d7c09d013618cc0cb8395117248e414691aea4270e5404e809b05de18cc86088b9032e1b3c92a8b8116aa2b3c5bc828d1bca34cc6ea86e502fe05f41c78ddf03aa34340a39212a4ab0e5445c809d01360bbc31990c1032e44245c08acf16f2188491c8e3685df1b4436982ef0cb547060a39222a2f345e472c84651cc946fe71781d51a2d0bbe92a82ef237e0a9c94283952382)))) (q (q (ReplayFast.packedGroup 6 0x11ac28f81790daa1b3c369912908f210a4216842f074a0ebc22c80a5219e028416e8ddca30711ac28f86cf237211fc23a91bf1bb6356464d8429004e10bc8c151bf88ea1a1433e88b905ba46c28dcc46b0a3e1b5436786d3225211e4214842d085e00841d283af08b201ac8678c9b235f0b7415151299bb60b74890c2a3041a365486dc08b00564482853c6331be6194c7264e0f9cee13b46954d698d0e19f427f86cf1baa34346ef8de509da1b945ee4d19998226647374ce59c5e38b4657851f24f1326e6ef8ca51bba147c4cc8dda872b34ac71b80bd05df0dec0c341a19cb235b48bc8463033e435a0bcc17905de06841ca49ef86f617e4960461b9a4a147c68f41a184e2383a0cbc83d0dfd05e694881791936022a0bcc1a124ca0e5445c86cf1ad205e430d8af7032e075c6ea8e3713de17e471541978d9e35a40bc861b15ee2bec6729265032e1a1433e81d9212a18742ed8af48c3735a40bc8ce50342186c68c81d7253a4a1468b4d19a522022c6b48d188c3735a40bd861a9ad333940d09265072a22e4367867d0d0e076c0e481cb2426375471b89ef1a2e13fc2768e2b0bf2147c5eb417982f24a446b4808b19ca06841ca8731109e1d4c0c180bd235e345a6b4c179252205fc04581a10d9e1cbc399884d107a1d743a28d190a86075c94e91bf028e49bc9584d198e6620f43a28ce5072a065c0ec834b1ac234640a390a724453466672809d0d9e349428f8d1f085a4a7c1d78d1899cb06849489265072a22e408d81d3237e375471b808b0e62213c3e289ef225238aa4f7d2910342022c04e86cf0ebf10b494f83af1c4905e60d09265072a22e4367867d0d0e05f40bc861b03b6071c0e481cb2426345c27f8dd51c6e13b45eb85f921b5186e30d81d70c36074c1ca834b2522022c399883d0e8a358468a92b109da386a30dc19b03424a4493282ef1c6e35940ce819f011633846578731125e27bc4278d8d054a1bec3c1861a83434a4493282ef032e0e5445c808b0e621ccc39a884f107a209c3a987830f761fdc64d81a1038e072c658875f1ad206046728007017602f41488cc5054a09ac8818d05055e32526b4c1cb038e0e5445c8197013a1b3c91c837b255634346ef92671bb532c63678cb115f6061c05e9208996348e41bd8d0d1bbe1b9427685588ebf066c1ca88b9252249940458c9b0342072c0e3875f0e6620f43dd8731109e1e0c3a982ef02fa33946588d6904d646e492e82a50522498c0ff8d04a4bb027404786d50d9e1b4c0418089002a011c216844ea3731a1c33e84ff237233044ec8c94a3b31b941cb4d698d0e19f427f806b034646e467d89d9198932c61ca88b905de4a44932808b193606840e381cb19ca4a543af8733107a1eec398884f0f06027436a86cf0da609ac8ec8d6925664a4c93182a513de32c492e8454a4c70a4414a81ff1b42366c2fc9262a3b3009c948913a99cb1a1c33e84ff1bca34344ec8dde993749940cb809d0d9e4aec216929f075e34fa0d0c75f072a22e4948926501161cd441387f70e5e21343ae81a1193637946ee8d5919ca4ab46ef86e50aea155a64dc1a12522022c398884f0f061d4c1bd8c9b030133960d0875f072a22e4948808b0e5e21343e6875d013a1b3c6ee8d59255a377c28f85751bb61214395c42f085106860cb839511724a440458731109e1e0c3a9808f033606843958cc71b060dec94a8187000e02ec1488ce5054a43fe02380829b0735640ce8cd48e570684948808b0e62213c3c187530e560dec0c38c9b800e0a4415290fe8e57066c3af839511724a44045872f109a1f3438b82ef011e37746ac819f194a24bc02180851b0610bc015848503ba016a0d0c19b072a22e4948808b0e62213c3c182ef05ce05f48ec92af0342000c0158ccf1b06327c941829083431d7c948808b0e5e213438b86d50da21cac2c881d5193606846808ccb1aeb051402d4c9b8ebe1cac2b9839511724a440458731109e1e0c0be82ef23b24abc0cd872f109a1f340478d69034235d464d8085251710bc242472b872a22e4948808b0e62213c3c1817d05de1ccc41e91d9255e05ec0cd87450d9e1cac0ea856709c64a2c95e8d0119964afe0a28122a57b06749588cc4a5170e5445c92b32562326c6ac928b1aa14ace6868c951a0a4a2e4f781ff25154ac60a38122a55f067c6ac8d5103fe0abc148472b85de49940cb875f02fa47640cd838d03b21cac0ce819f255e33bc67d8cf30aea1b9458152af85de0e5433a8689018605646b4810f04e20cb2949c09d011e1b3c2148085196e147c65e4d69a522012c021929519611cae1ca88b924ca0e34948809d0d9e35ec6ac8d77252a1cac6b4925d875e10b28ecc26b07291d7e1ca88b9252249940458735104e1fdc397884d0eba1b3c92e92bb0ebe37946ed92ab1ab24abc958872f109a1c5c17783951172066c497928f1b051d7e932925d25764a440458731109e1e0c1bd91d905220a943af51d9a522022c397884d0e2e472a3afc75f24ca497495d837b21ff0e54948808b0e62213c3a9872f109a1c5c177808f04d601740008027005606046a890ff193d1d7e932925d25760dec948808b0e6620f43dd8731109e1f143c18753011e071c0e5875f23b2390c6928e771cbe0ea405e85f903020a5420c819b054a10bc0368089197949de012805ca3b3) (q (ReplayFast.packedGroup 6 0x1b492b86cf0ad6027c21683af160622e49544b039c861b3c2b5809f085a008404b8dd705a20a84036867d0d9e390c34285e5085a0ebc00f842924ae05dc0bc86d50d0e022c3978735109a209c38b87a7208e1b94890899906ea2c541cb8b0f066e184c58c849d1606151457784ff026e057c0ac81bf198e252a890c6d50da21b4c22c865f01024b140be8b15161e184c58c5047a3d6391a6ebc06d224237922b5ce4300da495c36790471172022c965856b253e375a965c8b91bca1b941ba92c78da21b4c32c92baa08f01b433e86cf1c861a142f292570da21b4c045872f109a1c8c82386e522420a7c15182a5004210b42158471085e4b1c0be8b15161e184c58c865f24624b0c964c02700e54b1e21782a501161cbc42687230cfa1a142f286d10da601d496192310102197c962c9851302184c4be52c3994232d4959c5d122cd4486372806d0cfa1a142f28dd91b4617441ba8b0ea08f05e43678de5053e0a8c1528021041a10ac6d0842f208e00ac0398cc09c87147c72192b30a3e44846ed806d1cca495c1bd86e501161cd4960c8270f4e0e4a890ce4300da147c732925705b638ac372808b0e6a209c3d383931c86147c16d83751c55390e0369257011601b428f91211bb605e4399883d0e8a1de49608e2b07460cdc8548dbb1c864302960c7370ff220a4732925706f61b947248e65257618e431392bd8b92398a95dcb150d0a19f458c86130bb62c3a8bbd1771cc94486036851f24ae4482959d1e11c55470673286e506f645de342867d0bca466c5874e4386a6432430d91c11ae105fe2ba8b0280db05e4367817f00da45dc23c9183085a39446ef83af1c8600b492e8e67133232f495682d705c237fc6e182ab04020a44957c05d22621e12956c4790d9e10b400d9263a4c618ca92ec45f227545de0368e5f22ee0b8416e8dc31bbe08047288465254217347395177a2ee11d40368e5f0c6e171472891c588ca459a8bbc06d1cbe399c22e9177013e0b5c17082dd1bfe370c8e28ddea2ef01b473391770c6e17140368e5f24ba39448a2c45d22894aae31b85c508ba022c3988733109e20f43a987830f7643f41fb8e50a2ef01b472f91771ccd497672f845d22e145de0368e51075a024c22e817f0aa2377c045872f0e621ccc426884f107a1f343c187bb07ee17143178639090e10bc207843108660a547218cbd054a45aa2a8c2a3041a436c6cd406d80da0b8417185511c5236bc3d28e328aa345dc23f806d05ba0b8404f851f02fe1b3c92e8429085a0e9494e84990c5a171495585511b6d4aae2359164a53b326c6ec8027252711ac89d525d85c236ec73187a51c911e0602e8717109a1e048c0c2a905211e9623585cd22cd1546100862d0b8a095c95087790aa220f43d28392a2ef01b417082d7013e147c367918124ba10a4216842f074a0ebc8bb85c50c5a18e49498e4d1c7e11ac94a529388c24a46045872f109a499e3e68486a2ef45dc91b8e4ca2ef11848679176a4bb39746fb8dbb08c24716100808b25421cbc2e2884d0c5a1e2431c82a905d901b628f817900da471423a863324ca48063679200a38b05e436a86cf0da649748e2806d24cd4976036851f02f2116c23c8e491c5649741d1861b066e4a1605e90e0a4130e7c6ea406d8a3e05e4367806d08ea18cc8e59201885a006c93151cb82f211d4319865323964a44050805523a1472e1518019241101b60bc86d50d9e1b4c0368479238b10a4216801b240101b68c091c50a3e05fc30d8e5d017a1184045872f0e621ccc426884f107a1c5c3e687530f061eec0c092850126472c0368290a38b147c0bc8053238a11d431986532412498c05092919bee376c36980a9196f32dc165925985564962931c6cf24c610a2904c6d3053e0a8c050820d24114716029817f02f21b5436786d32302471423c8429085a480605083af240211628e2c51f1cba1184045872f0e66213441e87cd0f764714942c6330c6e18e42e28e4924271184245854507f5471628f8e5d08c2022c399883d0f761cc442787830ea61cbc42687cd0e2e014c0bc80931c92472c148806d030202dc004800123730fd402d808989c6050409c406d83361b5436982a500da020c0448047089d01b672e84610daa1b4c22a8cb700da2b7c2a38484a303147c8c09183237237628c0ce5d08c244a20bfc17f2302484c04b82e3238a38ba909c17924260e7c717526f8c720bc2909c37b238a377c00c82a2a30305f48c0921308fe49bc16b82e305ba33946ea91fb1bd6009c1559283a2fe01ba937d21308ea05e4367863324de10a4216849f24f3006c050526fa302499e28f817924cb0e7c715523788d6459a909d1810daa1b3c369921308f210a4216842f074a0ebc22c806b246e0b8c67290cf1c5148de36992130d9e11e421486d5085a0ebc22c801b02f20284900c0a72401484e8c0851f02f2477471551818a3e1b3c1bd91810032006c04b8099054648da8e2c1790da60dec6ef82dd053e460c1518e5f03f608346cd802b238a399c23a9212a38b11740458731109e1bec8e28e50a4bb38ac171925ca4c7127c050525da36e384a8c0c51f06f646046ec91831c91484e31980a10ca6482605482cea3070b7415180210d9e11e4216518186f6147c0be86cf08d6460c904847f08ea46fc6ed8c9b0852009c2179180a413) (ReplayFast.packedGroup 6 0x1ccc41e87bb02f21b3c1d6856b193e027c929c57109c60fd264fc72f109a1c5c151820d251e35fa2b5c3ad01161ccc41e87bb02f21b3c2e883fd09c615c404f9252881b022c168922b161e0a7c15182a503f615ac7248731109e1bec397884d0e46364c65a802b081915ae0458731109e1bec397884d0e46327c01592791b7632841d6856a993f1cc442786fb0e5e21343918d95193e0eb4013856b8ad601ba96ac08b0e6620f43dd8ddb1b463764969c1790d9e0eb42e883fd228a138c6ee84730ae14b4603692bb1cca45e46f2808b0e5e1ccc426883d0e2e1eec8ad8e58a59f138c4f6515b875a05e436783f500ba138c013802b0ae233046d0809f22b54b06399883d0ef21cbc42687171bca22e46e58179224a0b440fe9249054609540a08019003a0cdc19c81371a554aee96088b91bb24b148b892baa5834b1496052cd86722772962d2c31c92376422e91bf1c994b0e232845f1bb646fc72e52c188f6022c399883d0f761de495d8dd9229a0b74907514d9b6e376416e914ca5771b3c0bc847b0ae2138c89492a9875a0fd294fc47b240b1a1433e91b185ae46c243ac0b1014105fe19c89ec80db01b40bf88751ca248144398e2f19cb39dc672846d253b080493cc5d1254121ce1bd8e770d9e3944236808b0e5e213439188731bfe459c58c8e67133211c45818cbc96331b44369847f0c7e197c58c861d162121ce73b8e5108da022c397884d0e2e1ccc41e87bb0ef221cc398884f0f061f340bc82d32242399c93c83f70b9239ca93cc6cf074a002c2158297085e4b1c30a848690e739dc728846d02f21a1433e8dc30bca08042e8825d10e60fdc1fd8337067200142718d2500b648c60a0813ca40b01b40bf8e771ca211b46ef88b91b8617448b38e50a247172458450cf9b8639dc342867d1ca2390e2f28db38ba22c22587c2d1246121d60bf8e5f10ea2c3c7174ce5a40a370a587c06d05d605e4863487580da05fc73b846901161cc442787530f0621d445c8ddf13df17e41bd89ef052e001c0c0487580da05fc73b846901161cc442787831b8621d46ef85f906f6080414b487582fe370c0368e7708d2022c43a8dff21223944342867d0ba217941ba915c90eb1cc442786fb0e5e2134391817f05a248c414f82a3197a0a940fd8027081b4b24037840d0ad705ec006417f8ad601b47218875161e375c92b86cf01161cbc3998737109a20f43fc87230f9a1eec414817f218237ac71486251c5a433c6724b03855636ca312cb030c7e3954312417f80da495c2b58e4310ea2c3c6eb808b0e6620f43dd872f109a1f340bc82d322420ddc891817922421b543689279162a05fc72ac6cf2516184c72a528b8d9e4a2a891ce2d0696385a72ac48b090e151421783f5074a10aa587c37b161e0b4c92b808b22461cd437292c0961f0154367925702f2022c3978733109a20f43e687bb161e448c372929d1caa11c4214849b8936028272ac6d10da6197c6fd8e5516314a7658a86cf24ae1b44369847f0cbe2c64309863f1be64a2e1fb83fb074a15148efd28b0855448e92b808b0e6620f43dd872f109a1f3439186d10da63964702912308fe2c0c32f8b19226b190473d51238d9e346473790cf855611c46d9c72b25912c3e92b808b0e6e1fe441481790da21b4c8908b0f0dca2c546d986130cb22c626d9c6270c724aea587c1792242495c0458735104e1e9c399883d0f761cbc42687cd0e2e015472c8e6f16060e5c19b91670b8a09a41058db290eb01b4721856b10ea2c3c367809f085a0e9492b808b0e6620f43dd91df00da375c71491351b5d2c3e367809f085a0e941459257071a0dec172808b0cfa1a142f290cf0dca2c3c58a861305ee2c62867c733107a1eec33e86850bca495c6e58e59219e153c1fa48758ad601b443a9123253a495c6eb808b0e6620f43bc913d05d636ba94ec2eb1c51448e03692570ad621d46eb808b0e6620f43bc87bb0e5e21343e6867d1c861a142f281790daa1b44890912324f20ddc5878b150c264a740bfce29219235b42c8817ea53b17449228daf2192355293cc179160648061cf8e28a247448c72651b782f20e7c6d75139866e0e8a890c6cf2241448e0bc8dbf1c5a08042e883a3066e097243ac06d1c8615ac1bd91230dca2c5433e86850bca2c3c3098b190da21b4c0bc913910ea197a89cc471240121d63728b150cfa1b3c34285e5161e184c58c887502f21b543699139085210b4050920122b30ebc0538458a2731b9458a867d0d0a1794587861316321b4436984710cb1448e6e582010cfa1b3c34285e524ae022c39787310e662134427883d0e2e1f343c187bb0522448c702904705560ebc66084410855448e3678e5924ae05e48678b031cde448623880b524f210b2867cb0f213b173473d4b038d9e153c2a383f5090a0e94217842a8ad705e42b58b03117242746ea4b0380da15ac6eb92571606433c16d8e29256636ba867cb0300da15ac6eb8e430d9e0a8c010842b085e10b4238829f054a19f434285e524ae1b44369808b0e5e213439187cd25924b0c22092310102197c89085471c6e45642448dbf0ba2393271bc6150c3245740be89789baf425471b4b038ad601b492b8dd51bae44e45814dd79bb2390c367809f085210b421783a5219e4a72581c74502f20e8c19b91231a1a46dc6e9456b9c86))) (q (ReplayFast.packedGroup 6 0x1cc4399884f107a1d4c3dd912907e939ce22f808b08f2117c03681790e621ccc427883d0ea61eec89483f507ee138c96e8d299a5217346e184ed1a1134a673984ed1a514b7604c86890cfa360c09f813902c60d626c1c09f003a02dc06182a3030e060c1bd8d82a25301b400483ad030e0dec89452db8116444409151dd82f2477296ac05b000a0fd2900c6cf24014b4e24b8428a4cb0e941d6910b1cb94826045872f0e66213441e87170f764a6c1fa52019c5a40ec6b251b785c241120bdc7b70f7e21343fc87cd0efa122c12b86390b8a18b2036c17b00da1b3c0bc91698ae214142b6504588be18cc31b86390b8a4112878c46d0d9e05e42b884e321e20e941d6910b23360fea885c6cf085943c623692d4a08b0fec822848a881b18e458a8619161505ee0bc809f02f648040bc809f02f601b4239840d073e38b2584c733107a1eec397884d0f9a1b3c1d6914507ea17442718da70ace18fc918440d82f601b423b90f1081a38ac1a58e12881b442c0bd806d08f6375c20684730da21b4c2fc8b1522ba2c2430c865916214576342867d0bb5442e1bb840ca1e305ec036847b1bae103423b845b013e05e40458733107a1eec3bc91b7040217448a2825d227238aa206c06d08f605ec20690f1117243046ea50f180da11ec206817b1bae11dc22d809f15be0a7c152856a96174574585456b8ad6442c6fb4adf80ae368c2e89168881b05ec20688b921e23752206c17b00da11ec6eb847708e6116c04f81790d0a19f42f2920924ca2b642068b0f1b4645c49694ad98daa1b4c035843308aa2b6c56f861d15b148260bd806d08b6027c0bc817d25b64af42068b0f241110360bd806d08f6375c23b845b081a329296dc17b00da11ec6eb847708b610346ed52bd804e0eb421980710e4e1c9441e884f0f761f3c6c94e438bf229b271bc4731c99346602a82d30141068672e8e6f0bf206824f7c6cf1aba40ec6fd49a79bca2c3c66042958ea61e0c4f741a18d0a19f47218dbe82f701b40bc86cf0da63464145837b052a11dc214856d02f64b6c0d091a71be6252c86b92bd159a01ac1558e590c420b2c4d3494b8da21b4c23f84631cb21e0617091d283431b3c0368477085a0ebc71d81790ada36dc0d092051be60804016878083431b3c23b842902ee1b54342867d1cb2179423190d71c9a01ac81d849d034206fc4a38e3712954b6e0bd86cf00da05e414a84770ada346436886d308da117c96d8e3f05c2469c95691d29c7f1b3c23b842d075e0e9400f801b02f215b4214849702f236fc71f8201005a017438b884d0dee1dd400690a9017602f419b8cef1a4604dc0ab8e16a5b71b3c036847702f215b496cc429092e39ba0bdc6cf00da05e414a84770ada15cc2b884e3085a0ebc1d28429085e3464045872f0e66213441e87230f9a1eec1fa8e3b005a05ec6db91a71be6121486b82ab00e5469e367842d075e006c21486d305a6448405080a703f105ee14a86cf00da11dc21683af02f215b4214842f074a15c42718d1901161cbc42687cd0e6620f43dd83f51c7600b4398884f0df61c8c2b98201001a05ec24291a6852b01b414a92771c92346414a837b25af104c56652bd85c218cc24e8e4ca4ef1b3c0bc845b0ada119422f857f1cb90a5668c808b0e62213c3a98783052a49dc4f78e48a4ef0a54045872f109a1f343c4806d24ee396493692bd1c9149b636781790ada15cc170863324da4b4616982e7214e18cc31c848aa57b1b3c036817924ee15b42b98d1901161cc442787830e5e21343e6837b1b6e080414b840f1cb2404c316863920a2393424e8abea4ef11ec72c525387120a4214acd1901161cc442787530f060a544f7808b0e6620f43dd872f109a1c5c94d92bd07ed46c68cd9174852b01b436886d32362494c14a8e6508f60b8431991cb0cc5494e68c808b0e6620f43bc92531b7645242e68e62a363022c397884d0f9a01b40bc86cf23620b4c14a8e6508f618cc8e5856d0c723974918c57309150a5668c808b0e6620f43dd8731109e1e0c3a9872f109a1f3438b837b00da05e436790fd2462364c1fa842f081e10cc2719277052a15c4152809308f6021c66051b180da1a1433e92531cca11ec8d852539a32022c399883d0f761cc442787830ea61cbc42687cd06f601b487e923102f21b3c6c983f5081e138c14b8571040211ec6e5523182f21b3c929911b88e611ec7374d938d9e0fd492d84849a3301b4367923108ee10a4216842f00420ebc6c992bb23060a8c15082d1054a346472c8df31c76118c01690d722360ba268cc46d08be391c68c9047005a489403952bb8d9e11dc0bc856d0852376422f84971bb9364e367817908ee15c4271842d074a006c01092bb11720a8c168808b0e6620f43dd83f51b2636da95dc6cf08ee10b41d28dd922e24b52918c06d257645e4968806d01161ccc41e87bb246222e46ed8dd924930eb492492d582f21b3c9295249917211cc6ee91450b92378a918d2d100da4b5420692311b6e022c96b80971b271ccc41e87790e5e21343c4871702f237cc17482a5054200740fd820d04aa364c19b8339249234740a08136a5af0a7c152872f109a1e241748df2a463022c399883d0ef21eec397884d0e2e05e42b58dbb2336095c12d81fb0016000c19b833905460ff402c8d1f012e138c918456b8116) (q (ReplayFast.packedGroup 6 0x49241bd92cb830e494e000805ca49322e46ef8477246b1ccc41e87bb11724b049248dda9c8f44a420d8e4704e23822723c08b0e62213c3a9872f109a1c5c23f854308fa01b4367923506f62bec94a8185030e1b94723819b016e000405d83af00b633ec215814100960f6c088523588fe4b2c20d5129883622e403691291c5237648ffc37b01161cc442787530f06452e0c28187000e494a894c08b225211e423d841b05a622e439787b7109a17143e6862f0c72122c70d84791ba6382403686cf25be0dec2a58afaa25309c420d47b78e6620f43dd8731109e1d4c8a283f7225238aa20dc179218e106a37ecb511c2d106e036817908361bf471680b50f6e116c8a547b788361bf471680b500da05e43db914b96a238a444acdd71b5e1b3c342867d0ba2179444a8c0915ea3034050861505a2302c6ea82f5051a275a5a8c2d723fd1ede20d86fd1c5a36bc23884751c561d267148dd7075a1d2237ec41b00da05e437e845b0f6e48145a88e6b8d9e116c0bc856d22f24b4c7264b518d9e116c0bc856d08da4b648bc47b788b61edc92b8e7708da4baa3dbc45b24091bf637e841b0f6e05e4902808b0e6620f43dd889721e21b3c2b6857f1c99225e36781790ae2138c7398e588f6f01b436786850cfa11cc23d911b1c6e36fc2f285d116a11bf620d806d02f21b3c37e92050f6e370c6df8dcb0dca02d457d889701420dec91a47b78dfa48143db808a92e7067c4b947b780da05e436786850cfa17949758e6b0ba222546048af5181a0dec37286151bbe4ba460546fd8f6e1bf403686cf0d0a19f42f2914b1b86372c856c6e5215a30328a5c08b0e6620f43bc809f00da1b3c97785d115ea30341bd838f0dca377c8a5825ca5df022c735c731109e1e0c3a9806d25820dec1008cb1a4a606123dbc41b08f211d472e8dbf1c9a0eb40458733107a1eec1fb85518b9a39aa20dccb10aa236bc20d806d02f21b3c97785710ada481427185731bae38a436786850cfa39cc2e885e50f6e3034604884d0c2a1f3424552ef80da11ec23b8e291bae38ac2e883ad228a465c973c7b91b27213c3e245518aa232c622d845f08c6481472c45518836154436781790ae2138c902808b0e6620f43dd8e730e62213c3e2872f109a1f3438b856d0ae63964242842f196210a47244cb180da4a6c21992b5196a2c3c6ec4551883601b423d847701161cbc3988733109a213c41e87cd0f8a1eec2a88db71b76372c1d692e71b2515460458731109e1f143c1872f109a1c5c33e847b0d0a179423b809900da32c472485512536105a658c08b0e6620f43dd8731109e1d4c397884d0e2e01b40bc86cf19620dec0c38af5016e002400080bd0ba20fd402d80891a5532c604592b32581106e20d8cb11c514bb62308e50996332c420d806d02f24814975c6cf0d0a19f47288e590bca1b946068afb1826225c309837b182a3764974c2d125194b8e045872f109a1c5c02e800325414a3614f91df85fa0282658c41b196238a28cbd2b5082e37542198b0f195d32c620d806d19621bf287ec6e5232d38ee02380848dfb027c03686cf0d0a19f47288e590bca1b9457d8c13181a0dec3098dd90dfa3052658c45b013e11e47248db701161cbc398884d109e1c8c3a987830f8a154420b800521fa3764587829f196a0a940394551812610bc21884331c7632d458780471bb24a34043441b80da1b3c342867d08be154490285e5083638bc6d78dd70ba2022c6068c090e5e1ccc30a884d107a1f343dd848b0a9639ca20dc551240a117c036817702f21b3c344867d01161cc43998735109e20f441387530f761fdc73984e3083602c48ef842d0036007c05082d1196204fc09c815d06b1477e399883d0f761cc442787c50cfa1a142f2845f00da477c1fb92e32336174420b92e7a56a10cc972cda3161e3282971c733107a1eec22f806d0cfa1a142f291df07ee4b8684e8dcaa3bf1b3c1d683f11cbe39948c9c6e51819106e22f92050e6620f43dd8e730e62213c3e287530e5e21343e687170cfa1a142f2806d0d9e1c0420d8429085a10bc1d2848723260fda20dc47f0da21b542c8845f00da477c1fb919b0ba2106c6e18d550c264912380c47f0da21b542c8806d0d9e39dc6bd92c10aea1c028efc06d0d9e001400483ad07e2016c0c18d7103ba2ffa739c3f507f60e941d6910b233639922a8c45f00da1b3c342867d0aa238bc6d78e731bae17942e8808b181a302439787330c2a213441e87cd0f76122c2a583fa9ce7117c23c8e2b22e245146c1c5cd1c65333e6578b0f1ba9154622f847f05ce05e4739847d01161cbc3988733109a213c41e87170f9a1d4c3dd92e109c615446678d830282054c02d800500520fdc67d85d119a5360e04c86cf02724b8c00f857323bd333e04c806d02ee05e436a86890cfa360c09f813906b205040ab805b037a00ac667455181161cd441387f70e62213c3a9809f00da05dc6588e0f0aa20a8c27681fb24f23422970c733107a1eec398884f0ea61cbc42687cd0e2e024c22f806d02f21b3c1fa83fb074a0014004842b00b6061c0c1842f02820dec0cd8485258215cc0ee85d103e63552739c45f01164b847398479013e117c0bc872f0e621ccc426884f107a1f343a987bb22520fdc2e2862f0c72122c694857302be4b8e04981f6a5c311e422f808b25bf) (ReplayFast.packedGroup 6 0x11fc17786d10da615ac32f816500da1b3c72c8dd90c7e0dec57c50c18e0211fc17786d10da615ac32f816500da43028a6c6cf0c7e1b9460a50c18d0a19f472c85e5247d1c0617781651be515ae8ee816500da15ac38088b91c523764045837b0e62213c3a98783030e001c8c0470182ca38a423f82ef0da21b4c3318700902720d4409470181161cc442787530e5e213438b91ff02ca15ac380863305ba452a380c09f01161cbc399884d107a1e243bc87010b8a49bc31747019b6e45248a6456b85de37ca0b2c47f05de01b436786850cfa1b4436987010cbe15ac86081650bca48fc56f8da70ba2461e8c38c088ad71c0491a88b900da0bbc23f86d10da6197c8d3856b0d9e022c3978731109a213c3e687c52492375c6ea863f232e121c3958e2aa4931c0491a88b901161cc442787530e5e21343e6871700da0bbc23f86d10da6197c8d3856b02f249248ffc37b23fd49263678de50c7e305424586e50ae615b46ef523585de1c042b5806d011619f434285e508fe1b44369865f02f21b3c3978733109a20f438b87bb0ef239cc2718571241e48fc7078053246948fe31f8adea46b138c0bc8dcb1c1e017403080030282095419b813ca41f19f434285e50d9e37ac6d38e051bfe1ede37285d118191c062b5847f05de1b44369870105c6474a380c2ef08fe15ac38087818da21b4c3c047018ad605e4380808b0e5e1cc4399884d109e20f438b87530f761de48ff837b1b5e4b8c854805d00c2171419b8005028218dc1fa809709c6047409e8d1681130bbc0458733107a1eec398884f0ea61cbc4268717051601b40bc86cf245a21c40c380b70012000405e83f500b6022468847018e0215ac045914b23060b7490787b6a297022c397884d0f12368c9718e378b8a47da380c2ef1b9e460c16e87008ad701b4177856b117238dc860808b0e5e1cc4399884d109e20f438b87530f76452c1bb91ff80da4b2a8d3c6cf245a381457b8afb22b7185457c514b88fe1b44369865f0d9e37546e78de50c7e305460786e50c3a377c8a284771bb52c266ff84ed1a212b7e3678c15181e1874605456b85de38dc17582ef1c6e15ac145808b0cfa1a142f2847f0da21b4c32f914b15be370c6d78dcb08ee0dec584919b1615452e145806d15be36bc3af8dca95bf022c398884f0ea61cbc426871700da05dc971805d0ba200046eb9239030d15ae36982ef013e11fc71b8adf053e0a8c10682cf054a0084045872f0e66213441e87170f9a1eec8a591a708fa15ac8ad8e64a34f1b3c215842f0882121c31f904695bf2b7c6f2514b9b4e48fc70281fd24f138de04f8179073e11e404f870188fe0bbc36886d301161edc2e2841b8cc618ba177c17905ce106c16982ef08b61c0471b90a724ae42567358e509c6f1c0422d82d308ca11ac71b912116a245e271bc6cf1cce39748d3856c8e03116c367845f08ba4bb42b691a71c910bbe20d82d302f20e7c177870108360b4c45c805505ce01b40bc8ce5214e38dc91a914b212938de71b8e2ca2971d7c92450959bba38de05a80a099cb38dc6ec86fd1c5239443afc6cf06f61b9457d46fd9cb20d2e23a8e4c85df1c0420d82d3117205e436782ef07460d2c19b875f0dfa42548ff80bd250a339496785708ebf0bbc20d817905a60e8c1a983370e0222e4036875f212a47fc9428ce508e611dc6ee914b1cb921d643a808aa3ff0bbc20d817905a60e8c1a98701117201b46918d0d2242347c8a5c08b232e21d66c987308ebf11d472392851a450bbe380841b05a622e403681790ebe47fc0458731109e1f148a582ef08360b4c380875f23fe022c02a806d02f21b3c43a837b15f61b94924c0a1016a39ba8ffc63716a2171493291648ebf1c043af808b23fe38b42398e2ea3ff1cc442787c50e02391c20d88b900da4924439847308ee446c8cb8e5c9c8f11ec23a8e668ebf1c0420d82d3117201b40bc875f01161cc442787c51c8e452e6ea8e2d1bae44848cb8e2a9c8f022c398884f0f061d4c036887506f6452a43ac06d0d9e43f4960475f88ea38b48ff8ddc8e034ad4723841b0ebe022c397884d0f121f3438088751c5248d645c806d02f21b3c728856d1cb2469c6ec837b15ee35b62fc8e4890eb49b472847018ebe022c397884d0f9a21d43808e2890eb391c20d82d300aa05e4968857510ea35b23afce47083622e403681790d9e1d7c935808b0e62213c3e282ef1baa375c71791970ada469c71542ef8e6620f43dd8731109e1f143a9841b117201b40bc86cf10e615c42b684e3234e0fd491a800905dd21ce0368e771bbe21cc8cb8e5ea4d7106c16988b9236e49ac71751b782f21b3c2b8856d09c615cc8db526b88fe015c3678ddf255649ac72f475f9c8e106c45c806d0d9e4b640458731109e1f143808dd51bae465c3af8e2a8e03391c20d82d300aa05e443a8735104e1fdc2a1841b117201b436787010dca2bec2ab837b0aea356296cc41b05a6391c31b85c508fe015c367808b24d61eda723ce47256b106c0bc82d3073d465e1d692b499cb33946ef51298d9e2bec578854b15d1391e7238e29083622e48948e4700da1b3c72c91971bb20dec57b85f91ca211dc72451978d9e43f2723d12900da022c7238731109e1f1496c8e2f1bae11dc71583ad232d4b6620d912901161cc442787530e5e213438b8e4700da))))) (q (q (q (ReplayFast.packedGroup 6 0x11ec22d8e6b21620eb4175808b0e6620f43dd8d2907e939ae036845b1a620bac71bc5cd1a950e5644b82d700da05e436a86cf1c6e0e546a28cbb93e2066400b80c50e5732ec05043959c6e01b40bc86d50d9e0e543958d4113e2066468c80c519751cae71b9204872b0b5c71b86330c7218dc2e286cf08be48148db808b072a1cbc399884d107a1f343dd9213090e1cac72f4e3780da11ec23c845b112e0b5c0bc86cf01161cbc399884d107a1c5c3a28e3f1c6e351472390b10332348c05b80c519df13b495f8cee9c7f01b40bc86cf1a8242c40cc8d1d018a33a46bac0291ae938de03681790d9e0e546a18e5f2162066468f80b7018a13b495f8cea9b33350c72f8dbb2162066468f80b70672438265dc0a70162070a604c4ed16a3016c57cc3f515ef434438b489788ea2d42205c06d02f21b3c69e840b1ba921ce03681790d9e350c6ed840ba26606621cac06d0c46103c177c2eb01161714397862f109a18e493342eba2e24512044cdaf1bae1b3c342867d0bca38a42e88c0880db0bbc03682eb23ba01b603686cf072a02240b2c37b15890226044840b24ae05946eb88731c5d102e1ca808902f22be444b805505c24ab42058e2908ca38aa205c45b0c6605e4956806d0d9e0dec8e58af70816028424f8ad4912f225c714839506f601b4657c6cf158926660cd81f0912f2be444b83950112116c0bc86cf08ca11ac4cc8e2f1c564b4c2b64999811211ac232816505de01b41bd89991c7e49da4ccc28b0d9e1b4c72f8999059632f4581c2ab13352be61ca81651c9a0bbc044845b0f020594232846b1cba38fc73348978112116c0b282ef02f237ec44b82e1214e4ab42328df6912f0bbc1ca8df301120594177846508d637dc71f8dfe872b022422d8165072a495c44b8adf08da425256fc1790d9e39dc2bf856c912f022492b81651cde399c439c46d1cd515468968e04872b02241a58dd908d64b0c95d8dde8697460c962408985de022417591dd011302240b282ef00da0d2c45c808b0e62213c3a98783072a15444398e2919ca1b3c1bd8af7030e061444b80070176066c14882a505560a9c86b8d6d15bd21ce2a8839502ca02240458731109e1f14397884d0e4601b436788731c5a375c8cb8e2b133211c45818cae90e715441ca816501120bbc1a588b901161ccc41e87bb0e62213c3e287830ea601b40bc86cf06f62bdc57d8187030a002400380bb03360a4415282ab054e225c57c8adf0ebe187443983fd193f138c2b84adf99f633046d0804915bd2be6367806d06f62bec049847308e221cc95b86e5010633ec0248da0912f1b3c57d8af70da21b4c32f915b1cdd15461a588b91ba637642a8834b117237541ca806d02f229dc45c86cf066e0d3c6b48d0d0ae202f49674551869622e40b28ddd1baa0e546f2808b0e62213c3e2806d0d9e11cc87e8872872b0594044834b01161cc442787830ea60b841ca85511c5a11d431b85c522ce38a22a8c2e100aa0594177806d02f20dec0c38185000e02ec0cd8291054a0aac153855108ea4ab431b80a12396171405491c5196915466778cbb1b321e04024809301050e5617088b91bba11d431b85c522ce37621a5c0890696022c39787310e662134427883d0e2e1e243a987830ef2154444b8e2900da05941458ce50d9e0dec57b8187000e0a4415590d7072a21c68578dca872b01b41bd8187000202dc367887115f605e4854914900b20cdc64f8141026e0e5244bc5511b6e15441a5808b0e5e21343c4808905de01b436786d10da62be444b8e59193e304c309865b1829327e30c82f095f315446ec489781161cbc4268789254207ec15082a505d115460b2834b01161ccc41e87790e62213c3c187530e5e213438b808905de01b42a8889715f20dec6d7913d1bad2be633e86850bca01b43678af715f6061c0c28af5000e02ec0cd861d052233ec82382a50556012c6608adf8152020a44bc67d06961a142f2808900da1b3c44b8daf1baa375c2e88c09254230340fd861505420a94884489780da0d2c33e86850bca022c399883d0f761b3c44b8dcb1b462b7c87890ad1b852b7e04f8c9e912f0d2c045872f109a1e240448af924de19f434285e500da1b3c44b85d1230e2b7a44bc08b0e6620f43dd88971cee1e9473d4af980da0bbc0b2834b0aa219f434285e501161cc442787c50112027c23984711296379443985d120c5154633e86850bca1b3c36886d31b7e197c73785d1230e302a1a5c55115f2404c714808b0e62213c3c1875302ca0d2c044806d06f6061c0c2800703360a4415282ab054e4304045872f109a1e2471b501382ca2be4045872f109a1e242a8834b011236fc1008e37a02647da2a8caf90aa20224036808b0e62213c3a987831c6e36bc1bd8187030a001c0cd8291054a0aac15390c1994246446bf4e378e6620f43bc872f109a1e2423a8e37229115460b28dbf040215449504af981122be423a91bf22952be604481651bba0b744a5c29f0ad70a94851408985de022417591dd01130bbc6f982ef0ad6022c399883d0f760594036894b117202224a5ce051bf6483c23990f08ad70bbc6f982ef02ca37ec8df80898112373a0b2c2ef0da21b4c23f816508b6117c4a586630ad51c061bd833914cd15ae22f84631cb2116c8dd862c82cb0bbc2b582eb0e0205948608e291172) (q (ReplayFast.packedGroup 6 0x22c399883d0e8a1be4175817f072a42c43678179033202dc344867d06c245e42058c090ad647b2604d2431a222c244f6440b872a42c436781790332007405b80c519d245e42058c0923623662674c09f21290e568bc806d1a9a4acc69842eb82fe01b40bc86cf05d60e5467480550f020b846a089f1033202840628d6c99d30e5482390b102f21b3c0cc80c51b6e331668e8cc519d135b636a8e54872b0bac0bf81790daa1b3c1ca89f10332005c0628d6d0f020b840508e55816602a40e14d6d85d60e5485886cf02f2066406291d105ba102c669cdbb1a3e33ac662c339028a2772205c3ad08ca1b3c0bc8199018a02dc858808b0e5e1cc4399884d109e20f438b86fb0e8a1de42058cc50df3342466986f9257d331636781790332031405b90b1040200340148cc519770ce4854440b8d9e05e40cc80c521620bba1cac2eb00da350c1ca82e10c6e17148e2439582f21b3c8b4806d1a62351c3d28d4a85d705e4367845b05d642c40cc80c5072a347471f8ce8872b05fc04f86cf02f20bac0cc80c5216211d41ca85c51caa471472e43958da21b4c20d42ef99aa35d468642eb80da11ec23a845b0126027c0bc8d431a8a351c6a082eb075a022c2e2872f0e6618bc426883d0c721f343dd848b248a0fd42b98d2d09da33f40fb81631a7105fe036862302f21b3c177817f1a7a24346eb819923ca007c0628ce1028a0e542fc8e2b085a116c87c439582fe102c1688dd482ff0bbc0bc86d50d9e1b4c1ca817f11720b4c65d90ad0dfa11fc214842d22b234620bfc39500da05e4367817f1ada10b46a0801f033135b60bf82ef072a01b431181790d9e411c8588199197602dc06282d120c635b47398ddaa0c734ac6f28dcb067242e48534e738d9e05e40cc80c5016e42c4036862308d217e48314d998d9e05e40cc80c5016e42c473b90a724ae445a692c7350115226617c80a082ff0e54367817922d20bbc1ca806d02f21b3c0bf842d003e0e9484b8d4d229e11b48b2417f8cfa0bbc34285e5072a01b431181790d121a1c8bc8d25113242c465d836109fe0b44604817f0bf2466c72f8d1f0dca42ba0bfc6cf02f2066405b90b11a56383c0bf48998cfa1a142f2806d02f235146a68d311a8e1bf405a86e50ba20b4444c80a09a4b0bbc8bc806d072a188c0bc86cf0d1219f46cc90b1033232ec1b080b7018a0b446048d2501161ccc41e87bb0e8a39cc85384ed220936668bc806d1a9a34c46a185d105d532ee36a86cf19751bf603692b8872b0e5437e809f01320bbc45c90ad21621b3c0bc8199003a45746cc50ad80da188c0bc8d451a9a44848eb46fd80da0e54860809f0c4605e436790ad0dfa35040cc801d054637642fc8e4922423932860c09f00da188c0bc86cf08e6446c23b8d451cba06642fc801d05463772856c67d05de1a142f28395013e01b40bc8687215a44847378d451b7e399c2e890b10dca348c27f90af89da2fd2856c2ef013e05e436790ad2162066400e80b7018a42561519094981319f434285e51bbe34a460450ad88b6027c03686231a9a34c48eb82a310e307ec93c4395813e026417781790d9e1a1433e8395215a411c8588199003a21c2856c39508b605e436790472162066405b80c51b6e34746748339028a443a84ac45b00da188c84a808b0e6620f43a290a70bf236ec68f8d6919d5429e6958cfb1ad2372a84ac45b20c7015c6d18d0d0672022c8889184a08f01b46a04e5588b60bac723cd1f19d638fe014814521f10e5633e82ef072a42c403a80990d9e05e40cc801d0d0a027c438c5db1b3101d604f86cf02f2066400e82a3018a02dc85886890cfa0d8403a847710e121ce2fc8d0c90e3116c036862310e634a40458733107a1d1443885d11a5633ec6b4c33922f921ce33e86850bca116c04f82eb1cca36ec4398d1f1c8e33aa03ad0b10d1219f41b086850bca027c36781790332007415180c5016e007c4f8819b08fe116c03686230d0e11f427f842b085e349471f8d6901161cbc42687230f9a121c24285730aea44a414680751caa184c809cd7b21c6330272ac6cf181a152c5ea4d258cfa1a142f28e771bbe370c6928cf30ba2391e1008339028a443455b4e3f80da188c045872f0e66213441e87cd0f76121472a85451a5605fe0bf8dca9a5337942e88da2981337946d18d0d0e571b9419c8ab6872b11fc03686231a9a0e5445c8d3323ae11dc6a386e506e64b1a1cac06d1a9a116c31186cf0d0a19f42f28d310ba21cac8eb84771a8e0e548c9472b80da2c3c8aa8c96872b01b46a68d310ba211fc22d847d1a8e022c3978733109a20f43e687bb25150bbe03681790daa1b3c16b82ef1a7a27c40cc8017018a1cac036890d1a7a1b3c0bc8199018a33840a291e508b611e423d8e2b1c5e38a41d68c0885df0bbc16b8633240a05e417f8d1885df0e5444b806d02f21b3c33e868708b611ec71f82ef1a8a391c85881991a52348a71fc45b01161cbc42687171c7d0bbe036847b08f2116c1ca81790d9e19f434382ef1a86397c85881991a3e34a627f80b709da2f74574838f13d90bbe694845b01320b5c0bc86cf05de42c40cc801d1b3217141754e6b89da4afa6ccc6890cfa09a4138835a85df01b422d809305ae0bbc175842f086210cc2e28d3f192e18bc02382fb010d34a6036847b08f2116c0bc86cf1b32) (ReplayFast.packedGroup 6 0x2241b08dd51b46343419c87018d0a19f46ec85e51a5205fe1ba8a6a82f31a2433e808906c205e469e8d331a6233f419c867d0d0e4a7c6a084ff1a8e13b41b98a6482f302240bc86890cfa0d8494f817f0e021d2613e8e088e031a1c33e929f09fe225c1bd8a770c361c046dd8e491cbe0ce42768a648e031b54369861b0a3e370c19c8a6d081e298c37cc403089d05fe344867d06c201b43678c6318aa31cc81f870082f31a2433e83611baa376c6d18d0d06723434367867d0d0e4a7c6ec84ff1bbe13b428f8a96811305fc0bc92b901121be22afce770daa1b442af46f98df202b436787491c5638a444a851f0f8a38ba3a4c67d0d0a1794056805306f61d246dd8e491cca174458587f585ee02823a4c6cf0e921f1627c85708e930dec3a485f9162a1b9486747498cfa1a142f28e591cee147c3fa455f8b222764737408982f205fc3a486f9121a056c04980890abe07da3a4c17f02f2116c3a48dbb1c924a74732474982f205fc37c845b0f8a1d246d741a1834239323e2c37b08b61f1487582948f8b116c04980530d1219f46e58d7b0402022c398884f0ea61e0c14882a52132060405b80bb19f605543e2813693b31b3c1bd875f15e215d46bd408988fa11fc0448e2b2382397a044c0891c5e39dc1bd85f9219d022633e86850bca147c67287f5011217e46eb47f58d9e0dec3af92e115e91be603686850cfa318c6398c7d191a0dec2fc85e51b6631e20bcc05305ae05e405880a102f202c403686f90fea316237cc47b02f202c403689d90df21fd464249d9816201b463e87f5921a056c3a0c50503ed1be622d8179016205fc28f86f9109e1ee43bb87f50e82056c48684e30aaa15cc0fb49198bc218ba486c15b00a61a2433e813d0f8b09f41ac47418a3e116c029806d0d9e318c6398c7906f60eb457d87410aaa138c0af919902791d062a583f48df3147c23d845b112e1f1417586f91c5a38a41d684170862100c71246f988f61be2175c7830ea6147c03682eb18e505e60bc92048e6f02b405046f98f061d4c28f82eb86f60bac658417f80da319c13e8dd282f311ec22d889700da022c0bc817f0df21bf662c827d1a711be622d808b0e6620f43bc847b0df236bc7148d8322911be619b806d14ee40fc13e8e130c4b147c70d417f88b6022c399883d0ef20b5c0bf89191a6105fe22d808b0e6620f43bc847b0d1219f40bf8359215236bc6dd92751b8515ae175829082ff116c0458733107a1de4398884f0ea611ec036817f06f60bac13e825518c50bae0038201030e36ec28f8dc282ff01b413e8c7282f31cd441387f70e62213c3a9845b1baa376c6998ddd1bbe356428f85750aaa138c96e407588f61e02036c06d23c205e41cf806d80da05e4367817f00ea34f46f590b10332007c05b80c505d638ac216842b1c52116c23c847108ee10bc4ec8dd6891310cc03842eb80ea01b44868d3d0d9e05e40cc80c519c205148d08717109a1d0439780b70116048c22d846709c615c4717407582fe05e4175807500aa22e42b586cf00da05e433e86d10da61a1c3128e591be635048588199003e10b4215845b08e211dc217808b1c9a197c72884ff0e5e18fc8a686e5109a2fe43e685450911189636781790cfa1a1c37c862513e2066400f80b7018a10b4215845b08e211dc21784ff0dfa1cdc4ecc08b0e5e1ccc426883d0f9a1d144e88d2319de399a4e8c63f090d1cde6958e3f19f51bf60cd806d0c4637fc6888b0919b2373c70286e513b200a40a2828d244e27440408ca88c4b01b40bc86cf19fa3534236808b0e5e1ccc39b884d107a1fe43e687bb1052189488583a507ea138c27685711a8d1be6036817921623534236808b0e5e1ccc39b884d107a1fe438b87cd0f7620a4312910b003e0e941d78d3f005a46e2312c06d1a9a11b469a86d10da611c423b8d450cbe351c312914c8ad7015423c82e124c61e02177caf900b901d6367806d02f201d46a08db7216206640628cc480eb0bac17786cf02f21a2433e86870ad642c40cc8361003e10b403a847108ee348c6df8e6f1cce13fc19c86e509da2a722b5c2ef00da3534698914f072b11b497142ef80da05e423c91832216007c1d790971a7e35046988d33005a017438b884d0eea38dc8a442eb85de3924175839511721bf4367817903320314858856b22f2022a2b5c06d0c4622e4439872f109a1c5c2b585f91aea33522b5c72f109a1c5c6ba8cfa872b0bbc82386cf02f2066406290b119a60bac0bf82ef208e42c436781790332007405b80c519d20e542b5846708d2117456f8e6e8ad747b436781790332031405b90b101161ccc41e87450ad6344466c8d691b4d0e5636781790332031405b90b11ce6418a177c2eb072a22e437e86cf02f2066406290b122f21be472386cf02f2066405b90b100da188c439808b0e6620f43a282ef0ae215b427185832422048a177c08b0e5e21343ae871700da188c85888730d9e05e40cc80c513e2066c86082ef257a17e48ed81df20251be637e86cf02f2066406280b7216245e403686230df2022c399883d0e8a21cc60485f91c1e4afc67d4c0999aa39ac6ef487390e634aa37ccd1f19d6397c0a284ed25b5102e6fb8dcf0bf238121cac2eb072a1b3c0bc8199018a02dc00e90b119d245a4175839521621b3c0bc8199003a02dc0628ce922f2))) (q (ReplayFast.packedGroup 6 0x17046c38e030b622bca3dbc06b08fe377c64d8a7708ce022c19b8733107a1de48e641978daa1b4c16581bf032e0dec3db8caf0a3e496465e47b78d9e35746548dff033e147c4a041978d9e32946ac8ddf033e147c4a9416580da1b3c633903f02c905fe0bf8da306f61b3c562851f1276370a0bfc08902fe065c3db847b0d0a19f436886d30cc625f62f0862c92e709ec6f447b792e625f41bd82010f6e399c22e89d88f6f25cc01d80ab0daa1b4c28f899704f60b243db49d98156022c398884f0ea61e0c14889bd854a4584881819b19e602ec0c0497d807602ac3698dcf1bbe3774233851f0116265c397827b109a0b243e680871bc610bc320848692e71b5436786d3059611544b9837b134e25f46fd8e670556147c4cd49a78da60b2c3678ca9197a147c4cd915304f6265e344867d06b229da4bec6cf0866265c56a82ab0a3e37fa4b9c6d305961b3c344867d1b9e32946ef8ddd0a3e10cc4de8ad5171a454c1c7827b06b22a220cbc08902fe1b3c0cb890d127711ec8b4490d8e920dec100893b0e62213c3c18291054a243249dc939248e399a49cc45d0115243601d889581461b5436987b78df2021a3a4c6d10daa16443678d591bbe377428f87018aea2d320cbc6d50d9e1a2433e86d308aa06fc380847b0ae213e41b081968e031b3c3a4837b0e02147c56247498da21b542c88ca51ab2377c6ee84330aea2c820bfc06d18c632046338c6b08ba0dec100808b0e621cd442788270ea61e0c3d38291054a0aac1538c4d18be01140bf9103014a314404180bb033606020bfc37b00da1b3c30d847b0ae249ec19c84f918a90226044809b02fe350c95392b91a9a48ac587829f08d234bc64b82a500621f140368c59086a10cc69f84011a891d1e10e80228e571b4436986591cde330473d8433171d1bf603686d5191a40fc6428c5b0ebe319c58781bf12e631322afc51f0ebe157a0cbc6d50da611540df872b06f6065c3a383391b7e355437e8ca08e8f340469186fd19291cae6ee8d591b4632946868433033e0ce449c4701997a35dc73386fd833e10cc49f461b8da21b542c8806d0d9e40fc6428c8118b615d457841978d9e29b4533840f14c505fe0bf806d02f105fe33e8089013a481434285e50d1205fc6dd8e6523361bf404e92051cca466c33e86850bca1b5436781c703aa397c3729177181a0dec0be8ddb12fa2c3c0df417f81120274902867d0d0a17948bc809b0daa1a2438083610e56072c3a4817f051648ac587829f054606fc15281fb0c361d1c6db8d091aaa4b946bf83ad017a067c018800d032e01ba3a3c3390e8d186e30d91951b3e186e3678a6b153e05f449d417f8cfa1a142f2817f0c3636dc6d18dc706f617e489147498cfa1a142f286d50d9e372c6958e59067239ec2e68a6b153e48e40be8b0f037e24ea395c6890cfa1c041b08089013a48143a447018cfa022404e92050d1207543db827d06b218963128a768dfb0d8468f833914f9186e19c890d06f634320bfc70106f6390a044c08900da1bf2044c089051605fc667922b1b1a00c430d91ef1c560b4415181fb1c520eb43958d17017a432a395c06d18e602241688a65054505fe30d808905a20a8c00c86890d0a19f42f289d906c21cac58488951b76347c732919b067205fa44ac6d30daa2c3c22a922b05a20a7c15282a30032225433e86850bca07ec14589a7150e2a2c13e8daa95171b4c36a84550672348c64a8d1d08662b642e8838f17352a1e587828b150e2a449728a8b1b7d2a1e3678a87153d2a462e88e4d196a2a2e2198a8d0c3a2a42543cab1081e2a2a4d3cd2b1cde269c8928e59017a2b7a395c6890cfa27641b0861b0d0a17945438dbb1a3e39948cd872b1cbd2a1e30d867d13b21a241b087498e9219f434285e50d9e2a1c6e58db71b86371c28f85c9153d2a1e343867d09fe1b3c5438a9f152e367c7078e58950f147c73b8d9f02fd22568bc806d18fa225458487b693b319f430d917901120b44151801d00320a7c1528b0f24561a245438b0913b22a72584c0b515f711cc0504a878c36022416882a314ca1ede33e86850bca01b43678c63191a31e481f87b71909186e04482d105462c3c03686d50d1219f43698687112e115457d847b0c36351c6a08d3d1a8631646988d45192e2994219836119fa13fc19c84ed150d186e0448afb08f61b4c36a8b0f112e115416882a3051601b4367867d0d0e186c6398e2b1c5a333c7178e2914ca10cc28f8d1709fe13b45c34afb85a20a8c00c928d0c65186e44b808905a20a7c15282a3161e48ac145929f258a2a74532861b1b76347c7248e5f15eb0ce4942461ba53e19f43448361161e225c16882a303f60a7c152922b0c3602f493a8e671ca2366c65e8adf875a00c42198073001a065e0cb87268c371b4c36a84550d9e186c6918c9508662b545c6838f15112a76036889518f9299600e80190d1219f44ecc27d06b2058409b489580da320462f8c4d006210cc3e2d17f00e51d2653b851f0c360ce46e1408980da02240bcc74918e5022633e81790d0a17943e292b90d1202241b0837b112a36ec68f8e6523360ce453548958f8a05e495c86890cfa02241b0837b112a19f434285e5121a372c2fc8acc921b0ce468e8d2b10e636ca44ac67d0d0a17945368a6b0bf2372c84e8e588f8b05e495c86890cfa) (q (ReplayFast.packedGroup 6 0x11740fe8e29075a05ec1fa46219b5e38bc233851f1c1201b463986750d0a1b4c13d8621080238942e091bf1b1a37ac36786d31baa0b2415389d50b6238ca310c06d18e609ec6c681fd0da21b4c71692a10b8a188416e841a8c4337ac6c68dd5054e44243208e3282fb00640448e2b02fa375c6f586850cfa1b44369865b0bba1c1c719417d9b5e01b4639817d080a1882380c2dd0c6d188623d86d10da638b422e89390e5e1ccc426883d0f9a1eec31087010136474a380ce2d0d9e48c42b6462188ba11ec36786390c6618b404d85c50ae238a40cbc4e3228505f6717846702fa46fc23a8deb01161ccc41e87791baa424431c862d0b8a45220becd651c5e147c36886d50d9e38b42c887008033022403686cf003205f40cb81cb2076188463e8df71cca3974231863f01161cbc42687cd12761ce6055923103ed188600c80890da21b4c367817d032e40ec32f81cb0d1219f43af86210e720d643d38acf17020e3c54047a78c7e385a39cc089003205f40cb81cb0d9e40ec3af862108d201b43d38c631b7e02ac0b6863f03ee15cc24587d50f561ce449c47a7811200640be86cf032e40ec0e5875f0f4e02ac3fdc16d224d1e9e234808b0e6620f43dd806d08d2451c63c475f9c0a39bc22e808b0e5e21343e68e2300da3234055816d03ee39ec2b987538c82122a3a4c08b0c7e25a2310c6d10da61b3c81d865f0d0a19f46d385dd1c06172c1ba8b0a834301b46338c8106f617e48e34197803202240cb8e651cbe1b947328df71b761a1433e86d10da606822f2c7fb03061eac3ad455180da319c81f875f1909068632d85dd1cc618f42e58c4282ff0a9c4cd417d80320224344867d02fe026c0d08dbb1bee39940be8e5f03aa0d8468f906506722984542837b0c4218546ed9287221106860bf809b011200640cb81d503420a7c15286890cfa0d8453b855120ca104c85145518d1219f41b08da724861d220d0c6890cfa0d8453b9065082621cc0458735104e1e9c0d085f90ea6368a0d0cdcb1bca0ce493d417f81120064367817f1bee06840be8e5f22d2116c2f2417d80da31f46b88e650d9e495c372808b16b22b4c397817d109a1d740f18575080a39720d0c06d18fa014473286d10da60b946ed82eb06f6028c5668ad30ad6028430a84730cbe2b3a0bfc089003205fc2a881a1032d1ede2d88c288ea70ce43a4c37514c1068636781a108d245a42f2c09f129506863679169013e446c14f82a52135065e00c81970bca372c0d08dc28bcb1d240d086850cfa179472885d106ea2b2a3a4ce7724ae147c045899714ee1ccc19b883d0ef209ec12a81fd1b41065e03686cf191a40fc0cb8c848aa31b3c6d385511c0a06846ff9169013e0a8c4388df2852b1b4c86a829e83431b3c92541978dca2d620bfc6d101120064342867d0da60b940bf8197069601443a480a3014211cc32f85e50ea60dec0d089390e62213c3c187b704020a546e547b7852e17e489a8ace8ea737946ee863f22251d26044801902fe1b5436982cb037e1d243a9819701121b3c3db84730ada15cc49047b7811200640bf86d5037e1d24100837b0f6e213c398893903411ede1bd8783052a0a441558cc08e931b4c1658d59194a067c2afc923070224f21a5c06d191a319c2fc837b1599065e04480190e921edc0cb8165121a157c6e1417f881648b4566401981121b4c0bf82dd053e0a8c00c820d059e0d2c052891902fe0b744be4919814211d4342867d0da21b4c3318918869705fc16e829f054a0a2c04489731bee0d2c8514973811205fc16e897312fb02748e849738da60b7414f82a3041a0b3c00c82a5051601b41a5897308f6028405190a318d525ce851806d0daa1b3c3688c6b1aba37fc051851f014211d42c887011bf505fe953817e8ea7496465047498f6e1d220bfc17f0ea524ee0b68e128e8f11d4055874703ed1d4e6ed837b0d9e24ec2b547478d0a19f4250897c8ad71b3c5628ad31cbe153c2a38ac30a0a2b1a175cddb1bee1b4c65b417f81121b3c342867d0da605fc23a8747207602cc4b98a6713420bac01d856b14ca265a2b5c37b01661b3c81d851f0ad6213c398808b0d9e40ec939456b8ea61e0c4de856a85d71b3c81d806d18c640fc64282eb109e1ddc8cc8a7693430dec04486cf0da60b2c53589a70556266c4d0851f0826370c0458201248129ae03686cf207e2c0c6264a6780da1014635497381661b3c81d847500da1a1433e86d318ce373c6ef84670a3e265c4b9803b14cb09ec16485e1010e1264316497380da319c0b680b3194a022c3978731109a213c391875312e627662c681f292e7066c0c1827b0002454c0374747811205fc23a86cf0f6e15b42b989210e8e0dec3678acd13b22b123a3c6cf08ea15b42b9857100da319c6ac874712e62b344ecc40f092e2afa3a3c03b00a21a24342867d0d0e265c53b8361026610041dc827b0e8d25ce0be81e30ec6209c39a92c50115248636a86d3059606fc4ec892112e60dec65786d50da62b342078abf14c7100422b497380da4964626492186f601b46358d5d1952067c49082af12e6361a4ecc6cf194a35640cf81e312b6254c3b1841324051ede0448165032e1edc1bd89d9195e147c566841301161cc442787530f0615ac1538d9b04f6386a4ecc6750d9e1a143698dff0a3e265c200827b1bde) (ReplayFast.packedGroup 6 0x2984174828d054a47b46ed41e5a16219d4344867d03ca09d413d836106960714055816d13e206ac19981f70a260dc21a5c2951b5e38cc6c681fd0696425c04d809d03a238bc8fd92a10b8a172c31b8dd6869707f40bb8623016e0314670803506964a8412b841108350d2e2e68e28852b42c4344867d06c207940bb862314ee104c20a840f0696103404d808f052a355419c9288852b42c414a91e306ea022c851872f054a21348f691610eba066c2054295852a11a48a990a288d332a46c38dcf055e00c43e2440d86961b3c0cc80b7018a10346aa8d5119960ce40fe803504aa106e006920d0ef910363678199018a27c40cd90b106ea022c851872f054a21348f6875d0817077c0a191b3054e33521bacda719b2361c92181fd204206821a5d0b11a22341485182a5054e47b468641e582ee188c858806d0d1219f46398c6b05d607948f688b9054a0d84851841314ed0bae0e289f10356066c871806d0d9e31ac6268c51005e0bac0378725109e1cc449c808b1902119c81d8c8485d701b415282ab23da319a0f2d0b100da315462d82eb18a202e40a1834b03a23214233808b0e5e1ccc426883d0eba1d140f2812102460cdc2a28a76869701b48588c550d9e27c40cd81df0ec21d8c41e88270e8a1cd4091808b09c6116c233857119090bae0368c6718d61b4c8f18c4d05960aac1b98994834302e40a1812080eb01b403a827104e631ba0bfc01f07dd05960b28a768113022468a417980da31ba03ac06d02f200640bb90b10d1219f41b0862300ea09f40d08b0f080a1b54369845502fd05ee0bd8a768343006485886890cfa0d8403a827d0341097601e86d50d9e481a0d0c01921621a2433e83611c2629dc85881770c46104c6e98d15011236ac85990a882ff29dc709817b881e34540448a7082cb103c5384089867236aa03ac1770c4642c403686cf18c631f462a833900ea323423485f918ce47b49158b0f05a20a8c1528c5f189a007401887c5212e103c0e88aa30dca321203ac06d05ae225c640845d01161ccc41e877900ea09740fd82010546319a03ac06d1912173463c401980da006403a8c5904ea34e203ac01900da059404481db003222e436786d10da605ec175837b00ea09d413782c91c2605fc81d866303420d2c36886d30d9e40ec331867d0d0a176c7118e1716322c2a1a5ce03081638144f7863b1621068617091d482ff0dec3678de91c36147c4cd82a71b1501d6175837b02f6022400c88b900da068403a817f04da31ba0bfc06d18d61b3c3698c5f059205fa03ac06d207e413403a41a180da31ac63e86cf0da21b4c64685512076197c0d042eb803222e40368c6704ea374a0bdc01904e605ea0bec1c7014105ee036827118dd0226044801900da059663982751c1102263688089003222e403686d302ca31f46ed82eb06f62b4c566856b02f6399430a865b159d05ee01d88b90da60b8423d87810c66186c13782c882cb00640448165080a05ec00c808902ca22e40be837b04ea09bc33a86d305921b4433e86cd06961a148bc85db112a1a1433a86d30b7a1b5422a872b083617e4206417d8da21b4c32f8dcf1bca377431f8375159d05ee00c808902ca22e436982e102f611d431986370c7205f41bd834b04ce09bc53b82c925ae106c30dc0af0932021a20dc08b0e5e2134391841b1aba361c654819f00620abc037441ba2a644221a5c6d50d9e1b4c01e803b21560104663845712822514207893e82fb373c962909082f7006417080890da20594369878108f6106c13382750c49059645c806d0d9e319c0b2837b06960b8423d8acd158a1e04319840f09322afa044c01900da05f400c806d02f6022400c827311720d2a044c01905a6022423d86370b8a18cc31c88970d9e186c72e8e4908be022c3978733109a20f43e687bb0916496c1fd461b80320b4c044847b0c6e171444b827300da320463c845d22e5022600c806d011205f61398c7281130064036808902f709cc63e40898032022413986fc8113006445c889704e601b4633837b0c35006636780191a8605f4044903b1a8a11740bd8d391a9a34c40368c5904f634bc6a581fd0b964a820bdc6cf2076351422e81cb1a6211ec2b685710ae6138c6a083ad208a0fd416e817b040234ca044c17d0032022469e8d470c42353437286f91a72353469a806d18b219d434286d10da609ec2008d2f0cb6352c2de8d3f0c7a16c461b46f99a9a1b946a18d3500da316431186d50da21b4c32f8d45229a18fc20786f9174918863108d3908ea01b462c816d254a1d1a310cd47214234c469a806d18b21b443698d4525461cbc42687cd1a7205b413d8d2f0cc6352c0fe864125421ce40cbc5c5013618ba0bec0191a62350c0448d350c4605f40cb92b91a9a11a4045872f109a1e2485182f1054a184c92782a0832f065c2328d40832f022c399883d0f76424423d86cf0c7218cc316809b0b8a15c40cb8d4082fb022400c8d311a6a351c850808b0e5e21343e6878902fa0bc431c86211a9a18f46a5462188ea18cc31682dd0b8a47d20becd471a5a350c31186d50d9e1b446a285910aea2d3420790510c82352a00cc089003238ac6d7817d0c42375c8f78e0900da31cc13d8d8d03fa4a5a310c1db1b5e01b46398621039648043838d8d04f63822383c6cf08f615c4271856d0ae6)))) (q (q (ReplayFast.packedGroup 6 0x4fa16dc1cf05b60e623afc75f10ba1fbc3a386150bfa19943734ce98586029c0434ce5851a18547d24ce18a8202040e14cd99996152c66ac7d7203e1b9a5c6c4831719334e6698383070208ec4914cd3927a0e2411d8994999f16542da4ccb89521342403c5d50e6a201a65ec4a91979331e2ca90bc998b15e4660c76310b932f68f884d10fb6216265bc101065d32d611d832c996304041b6832e995f1a748e14cad898214aa08cc0c50321044e08c8011022532a630a86e8994b11ec31a4ca18152129264dc5b30eeb1dd44104c978dde1b8a64ac6030cc53236054808699131f6440485b30cd6133a642c4a919031f642674c7d8976138263cc249066531ce35d84fe98df1aec1ad4c6b8de61b8a633c6990dc5318e3ff857698bf12ac3f6d0790fd9210e42086c490031ffc40087d91086134433386c498b708ec1994c598212138262ac5a50b46008a628c4d1099e035c1dd81c308b2076c23f857a989b12ec2944c0985ea477a5c7c1ef03d202825c3c10b06652d66121832c9633083414e4b119086208221cc48308712c3e42186c49617165c3004b03814a0282579c5350a5d204e40985d4872f0dec1cb4adfa33a1ee256cc3ad15ab0fdc558caf700b92a8e0e580b315f50e465f181e507212a7e29d81c2953b00b454bc3f715232bdc02d4a8b807602122b1c563098214a2544c1cd01960642543c60d08ad29de068819094db0ce40904a6b89f204fa533c0c5038a06ac0c84a65806610dc0394195832206540698528902b0a9c0ff881494c702c48a049f1838e07da4f7c1c903ed276e329830093ab0b5418049c9839207c24dec7c107e9269e29c844e9343173402f899b9322095a40ec81d20b9225e44b8258932f0c44196497d833e077a4b9c46122a125a62c281f69297009c21b894580b6250691280708caf1c84398848a82bb071c0ae81f082fb014c0be46558cae1954371493f86f60602486c1d7121924ee0888119018e0cb249cc3a707e9248612b800b07ed246623d8854921b0b8c82b4897a2ae0fea44ad13f03c1200e157880290e710dc03842c5858a1b8a224c0a9037211240424871a2a2431242ac2e30c69214600e824e909f03e41188022909b10bc2434845866e27b241ec20f049d20ee02e8991215120e634c869306e120de3e083f6906717343d5914890631734417c3a707ed20a60e98827818604da412c5952059208e2508662903b07dc29d81c0903712643314815a3560a4a408d19f0fa1203617183a090170074066832f049d2016898805a900700c40ff806f145a0a4a3fcc227070e01ba3fbc3b307621a423f8c05b13b6488a3f2c02b054e07fc95782928fbf1d8c2bb47d580620ad488e47cb86be04e23e4c06f0f521c9a3e1c7a90f191eee1bf80f08f6b42dc38f805c8f630504030435f8d760d621abc3570d060d7a3d6c25b0f57455c1fb47a9a26201723d3c46124891cf605d873c8f43117c1fb406d80da40fa3cdd01712b91e0e42288368efb21143f24779908a1e6a3a6c8450e991dd6422880a8ee321443e546d5907a1b523b6c83d0ed91cfe41e873e8c4b2134312476b909a20923b3c84d0f8508263d682088ec72014401475f900a1fc23a8c8050fbd1d1e41888228e8b20c440a47399062203237dc8550df51cd642a88108e671eac40e47318f561f52397c7ab0f691cae3fc88288e4b1fe440d47098ff21dc21c5c82707151c1e41387f68e0b209c3b146cd909e1b32381c84f0f611bfe427876a8ce320ec33846fd907219c237dc8330ce10e2e3d0838a84131d9c104400d8e12003237cc70500191bde381800c8dab1bfc00646cd8df60032312c6f7001916f634a85bc86631a6419843338d320cca134c05504d114ae367852a8a5b1b3c296452f8d9e14ba294c6cf0a5104de0298136827b014c09e413f80a604fa09dc053027504e602981388b771a542dd45c38d2a170a2dfc6950b7d170634a85c089c31a5c270432f8d320cba19ac69906690cb634c832c8c471a4c366462180aa404230dc06d190915ae0368c7c8aa301b463c454d80da3152234c06d18b1106e0368c72882b1d840ef441380a6071c0ae813680b348a402c4411838e014c0a990ba881b02ec0ce81808817014c0e3815b026d0dd630682c885d744643c142958b0a415212ec54f0a9a49441cb41e58ff21ea20bdc54b139105963d587c8811712642274089909a1d4200cc1e50032384a03ad0a9051a20ba00cc01903ca382200cc08b003207144f881ab21c605dc344867d216207941ad862300ea0bac53b8413081e022445c816504de454c6c58cdd195a00d43e2416580ea07946f44089803205dc344867d216207941ad862300ea022c17581c521c61b54369808908160592045c1e51c12006403a81e502f205dc344867d21620d6c3118a770826022c45c826f1bd24404851408b803205dc344867d216207941ad862300ea29dc2098179011205ec14a825d01360dd46f4840d1ac2434c851808b14c21ccc146883d19aa1d140d0440d80321b5436991e30817298c22a4375a162482a12ed0b102ee188c0bd825d0daa19d436786890d0a1b4c4f88199003a03140e1832f0102093c1ee85ba86970ad4018806e83cb006403a81e500da31f413a8dbb04f636540fe8e2b2162347c19c82550eea21343c486890cfa0d846fb81770c46) (q (ReplayFast.packedGroup 6 0x95418e833706e13cf615a806e9e4f46740374805900a1d82792c1a500e13c8e10086cc9e431aec1b04f0d8b763b9634584e0911f1adc2f0406d8a86026404a805300a2006c00b86870cfa1b3c2a6910b212e13fc276806d111d3a4619c90fa9d17051c742c89500b53a0e15a80729d0307f412a4e7b8c32174a73bc0530d1619fc27f478b8dfe1e2a739c6070dc5081610282030df5396636086fb107d39262d085bc8fe31a6481945e3828e1fc22efc5e30cfe177a435c095011a21aa723cf11028e3d0a32ac655050d37be6f786c69b5f1a7437348918c1a020422c488d83fa4a82435c17103ed21a61d684168f771eec20644d38a661b8a21ec7630af1003e284850f1b5e3924446811d1ce605140a38095011a05040fb843d08fe014400b800f080e0eec43584d31c8e21a2269c4a920fe134a435c141002e003c723886a911b39cc7248daf028a051c21e847f00a222442878407111a0eec2bc907509ad36be7398095011a39240a081f7087a11fc0288e591cee0524287840710f20eec43d86af095236bc2694e77813202540298e7695ab002c0018ad49cef15bc7814e73812a026402980511ce615bc7424e739c92396408e887a9cb302540468e49028207dc00b800f10ce143c723ce59022a0dac7234e6f83b605d2735c6030b75399e1e587030e3139962ca85b29cc714d46334e4780a601447234e5f95be01c272ec0e909ad396635a83671c5d2a761d38a9c9cab49fc1764e51871a0d82723ce3f1c8e39fc02980511c9b050c7414e4780a638fc0288e889c7f38fc0a381491dc938fe77481451e0136860a38f4690db014c0288e851c8e3a2a21ece490282026404a808d0a12143c2b7843d1b4207dc4364da1812a02642b78141002e003c71f811506ce368271fc05300a238fc7428e4782863a0271fc0531cbe05247734da1812a02642b78e590282025c0298017001e0e844338da11cbe052472e8ee69b43014c0288e8506723a8a436c05300a23a2c72f8f02887b10f47248095013214242b78e5900aa014471f8e4710da39347288653050d224e74d8f17028a3bd2436c095013215bc029886c887b392404a80990a1215bc0298e55087a38fc723886d90da3684449443d812a0264284856f1c92395428780510c360504349808d00a6005c00786cb1cc63a147918f2707fe1294790802d03ee3c0c0a48ad91dce3c94088843d2065398e04a80990a1215bc724850f1cbe025404c856f028202340288017001e07dc74581431cba3a0272fc141012a023400b800f028a051c0fb8eeb1cbb0dbc08a4e5982820254046805500a601447488f0d028e07dc79e4e558132025c02a85c50c6a39447cb8f8d0b923e62728ce512002172c8014e518b9a17448054e4d80aa40247fe85cd1f29392628b885e9c8f026404b80550d62188c2f186ef0c65390e37587df8fbe217271fc097012a0154029839f06ad1ff63fe90689c6f14dc3714e3389e241b42674e2f80aa014c188835c9c5b16842f047fd8fc21ff2715c4a91c5241b48344e2981d2332a712c71d0f7a4b52711c53703851ea624287a90fa1386e04980910c6d384e2208e0f875e109268ec75d03bd1d661bd82ab0eb2060400080071a391d663ac87570f0e1ca4910800300dd382628f81869c0b130c701c3b70d21054e0a981388cc3012c26f83ee8cbb197436c8660823306bc08c4dff8a6a107c2b14dfb8d3241226fbc50512c937ce23c83b7084d28a65c78dde92cb1a845a348b5881217f2450c8b51452228407489649453038407688e6916b22d449580e3145137be42088090b6537ae34f86c09bd31aec3484de58cda0c926f1c5970b65377e29d85909bbb0d94842475f8a8e1d7c33586671bb717f485a86e68ebf151c3af8dca9bb319ac26685b69bab1b840df81bd0086021a6e9c5a10b75326e2cb8c9b0bf9373e18a80fd0665372e2a385209b8f184c2cd85fc9b87183404082ca9b7f0f541f2802282ff00440bf4dbb85ce19126dbc23b058d36ce11d83349337266c02e4daf8fae1f842784da781c6332a6d1c6b10c45368608e8f169b3f1bf46cdc751099d36663a886fc9b2b180c3714d8d8a8211526c5c6110dd1361e351902c8e57189c3958be29b070e3c8124d7f8b2e16d26bdc68d066535de25584d09aeb1abc8394d71881e18026b6c6e1037d359639c85b295b3119456c484b9aca3cb2386c6a310950d063868858842f085c1a0484b86821b1410bc217109535a63a884d09acb3b4c0cf8f409ac345c41fa46658cca19ac2774d5d8432086c3484d598ade023c2524d558b0615ba6a8c0b5094935360fe86249a9707f41134d4782060cd26a2c0a70576021a6a1c6a50dd135060588d009a7f02c469ec1cb014134460e48d1090a7214c41f4d398bda16e469ad02b0d8534ce2cb85b68e8307243a04d318c8a34be38788469a5b21043ec84d09a5716542cd8aaa9a530eb42328b508cd302cc0528ec0868b117c55883fa867b0cf433483448913009c2444d238a3e105a68ec2ab1a39347e02481149a3b01bc51682909a2f1d5c39480709a2b02f40c04d1185aa0e62686c57309093426912806e9a0b02e405e8eaa8897112c0438607094934060e480a099fb01340114cfb8b4e1ae434842eb85d20bac1484cf383fe0a9c1494cef88da17241fb4ceb8c7e0bc23f7c1cd0196) (ReplayFast.packedGroup 6 0xf942df52a788ee109a927c177249d4a9613085e0825b0da4096478583fe1b543c28290a5471ae42f052978c063922946c6030b852e8e5d186c4a51706f40e080a5010d4a260208282a50f09142e143d787ae1702908d21114314a1618286a3067d49fe23b856e9c57152c715527b8bd6396255bc69d0d461a7c55b52798b36184c2ff4a3b8bc2176c1328632946b28d45218545147528d62a58547146949de0e481bca4eb024c2b452738d461a8453a526f83ee06fa936c1bd038202940fb5185a30a115a935c2d10539499e1d78426a4cb103c3af4c638a8a318c80752638a962cf292dcd3121b1496630c85eb0c854536304914ca4af09bc2ef5251870a26ba8c3c4b1230d493e0ed81bca493152c8445247875e10aa922c13709fd490e3028c9697a7151c5e94be78a9e151c5f352418c22177c139865ca47f46d422c4bdf8a9e2f7a91ed1a90d8908ce2d282330b7948e634e869f173548d635b8690a46311e432e51d7870e255a85ac61d23ae42d46a14d359a6a378a917d1d7216a488a6cdcd9b101d48b6255922989522f6a8e5d1cb12470e1c49151cba39624a2913c2ad20b9477e37391df0aed488e30e86a50dcd485e18288351085484e1e08c88a4230e144dc520f94360e144dd520d81c622fa905c6730cee176a8cbd201232d1c9639287bea36746cc40752078a961b9a39ac735107d479e2ca869f23cd481618286ad0df5480e17f8662a40348bc33151ffa47a198a8fdc6b906b947de2d091f58d7247028f7c09b03e147b637791e28feb0bfc3fa51b9a372286a8f2c4990cb1478e35a836b0c45248e1c28922a3bf11fc30886589c070ed470151dd9c92476e2ef826b0cb9475e2cd861d0bf9362e6c58658a3ab128432c51d388f202828e6c38723970e244c451c7808a02128e0c2670bc146ee00a8084a32b0bec8ca51b98c3a284a8dbc0a9010946ce3a884d6a3630a248d5ca8b059d2006400857a8cbf11c423c865ea34f11c4213519b87822e428ccc6b70bb5465e23c8636a32b08fc1645193a42e28528c8c0fb0045461e2a78520a30b10b42388458a1c343844ab4bd38a962f4a1f4c53d07d231628c1c2bf057609fa631c7eb18c546061bf8ad0a2fb007c00a8114a2f302048bbcc510d8d45ce504837f158145be1bf8ac6a2d30dfc5625165860a0c928b0c3dd0a99457634e9158a2b7130c011515981d2470a8abc2fb059d45560f380a098a3150442088490fb21d8c6284e598b361a7c72c515389aa453e3a8880e8437086c10685bca13b1a7c84e8dc69bd717ac6f5514d87ba374a8a5c3bb0b7519be33784d0a0e3403c8388ccaa28f44b4501514388f218ca8a0c8410d8d44fe1dd84d49b97448450d4c5f98be372a5e2c6a50c321b9a5decbbd1789425e84b8a1485730a1c15c8284a27b1ac42ed513596f218645b8512d870e25725dec619177944a630a861d177d2ea62a3854b1751449607680e91155448e30a861d14ad44861c389609b9712ac6e5511d898a1a4288dc4ab1b9641c42674be18a9e2f8288cc4c5026631ca610c0ed01d2226a608cc210a8e304288bc387126d325e3498c96a2271bcc2c8508d89524232845d08b09ad444604d81f697272e4c3634bc38c262f0a429c8530d891e0e3c188210c01443630a9024a11b1a84846510587be116238ac69d0e2a47c242dc74710b61ba2881c3eb04961702880c49907ba101a87ec1c5014143c61c38954913f03a4076889ea1db08fc2e147758eea16d2875c8410d81438e85d903ea1c3077446850d79de63ba42ba8ef4a1ab100c0ba50d39412433e1c3894e9407280c1c18930a18335e473885751cd142f6630833918a542ee1c3837f1279425e1c3895aa08f0b74319503f92520e0c4fe4a6b83aa29aa427c241109d202e061880a900f179c4034e7b8d4a39ea66cc6a719b135662398d589e4b118c4e84e83816227c26aac0311d051d7e30a875e889702a42254d4b8056352a6a0c2d51a8122460e58d5490471bcc411481b8c0a206a406c465232d1cf60a4873c8c371174823456b83a240fa2a8c02f1e4915362a0889082a7071c0a944698bce333a1d1c1d710190576058815c80db025c00b8095212e014c028854d08d202f42a8801b0d9e0264216856b08ca01b430d857109c6006442283a29bbb04046ee44498086112285cc045049d42ce13e865ca15f11ec16e80a0a15b120c2bb47118e224072855c6a1211638a2853c47f00ae42861dd8406a13b2c44362509b8d720d7484cc68d0bc14256347835ca0ff11e483cc2dd0c6141ce56a916ea0db11ec833c1d70ad941961bf88b2822f012408b506395820e0c4a74aef870625424b8c97107062bba582c5ed0bd62c127e7cfcf1fb617e47d0505d878234ca82bc6ab0d421a9c6224b9997820f045cc5055804e489a545c0a31515414625d852aa09b1a443fb90498b52008a4e0c69d13821b9a823c3a90862105a822c21320cd410e01c85b1079540fe23b85270ad939ce29d86f31ce518be10582688c5b18b404f862e900f16546678619100d40ee3209042a067174412b50218a82070a3b6c7270eda08aa809c53d09c1404633c867309fd402e0d68084a01312ac26750018e2a1b9a7ccc1a703c13e5e3bb82569f2b149c0c9458ba1da0a422c3c58b0b0e1b8a7c6c4ed02453cf615a81fd1e7a1c9c3b6919f1a96))) (q (ReplayFast.packedGroup 6 0x4f4e0e280b321e54f460db86e2a79f00a405d819d2703060c9c0805aa79b10c48214afb815e01440eb8afaa7970b6405052a988ca4aa28f8c0a908e210fc04280150849414629990509e070c8c2344eeb8c224eb2773c7b3079521b6029886d1e063bac0a38ee69e0705140a48f0286831a9c1a091f083030dfc0c046b390fe222400786b311164f262a5887aa78b4f1443253c7817212d42784da19e2e368474d53c586fe21ba9e1c46d03fa1eaa9e0c6bf0a3120de41b800ca77f0dfc1c953bd87c239aa697cd2f0d8538be35c83631c5d4eee346867f06b94ee618186fa9a5b34b436053b79012207c66793b5a5b2087c14582c8a767021416753b1990a21029d7c05500a61ae4951868d06c14eb602a85de9dcb182c77285c0a7570f846e953a99aba0a8a403c6a5100d389622f8e24a6e3050c091531b8a6e4dc2543c081150d022e29e808aa207183488144538a6e4c6a11bc60b046d054e061815288a3114c37084508f5717443d5903296a3051c712905f256200240008b50a74f00fc83d53a585f608ec14453a38b7608cc6df53a1862a0cba9cfc0b3239d4e7616b8d3ea3ff47fc32c539b8122024c319539981360274319539782660d729cac35b04da0d829c9c12906b94e4617b862b0cb94e3e340868301a90fae30183eb250d01e603c8454a71b028c043538b8b460f642dd45638a6e158a9c4c1bb0fde05d29c3c27106c14e161ab826b0b7a4e0e346867f06b54e0686e8718a6ff1764348537d83ae0e7a2b1d31d0a5e158c0e880a0a67f0fb499f42378b4a08dc2de421b84360a8a9bdc62b05454d760489110a63307140cc4c03838606fc0628d1e97cf012c08a4ba997ce2ea4601505789860ee2744d057263139fe16682cf05ea0a8a726c24d26b938fe71f8e891c9a39fa9bcc6030b794dde70d865ca46312449184de98d9e4d146f4537588e615ba9b9c10103ed4dc607c818d03814c6e0c6931a9bd313046f4536f839a04e2439c03310e54db610682a097b70734065813697172f6c5c58bf6a6d70ebc01141238172048a85fc021003a1b3c0cc90bf013a442e8858018a58f0d741ac922983a604e288ec69524521a5488e92c68ae3023c2b853698a9e2d2293fd27f0a5d4d4e171863693ef4d4c4fb53678a8e2b129b2cddd06221f2a914c3111bd11f2e3e58356976714dc264818d17664a9c2974bb38a6e4c742958427031a08425d7cbaf24522eca9b1c18b0a55197e32f8428842f1a7410b907c95a70e04569535da06a4d349ae53618d724d14348535f85a617729aec0f9065d4d6e569828d16f929ae5358174a6b312ec98e535786ba4d560678690a6a731241468b1aa23b1aec88e53518b7a1a342d185a506664d3e07c8022a69b0c4c18a8022a67f0f6499f5345862e4d129a5c3490d214d2627d84f50d214d1e260931ca68b0c6401153438c6e19723cec79d0031408e34e9022a683026c31b50018d3a400299fc10b23714c86990926ca67b2b441c78a829753152c5ed48fd975223f299dcad306fe286a8dccdcf06660c4c0114b13a3722852586cb130c3a2c3299ccfd50dca3ed299bc10b066941b635d84c506321a42635c53b18d53c86836856d0ace0754790533583ce0762999c0811b192ec6080833492031a3c1ac48fd9756153c5d848f391e623f42a788f491f724042a288faa6632b041c78a72a65f062c297532d826a31ca995cb570a8e2d8a994c77910b14c8e35a9322a64f031c0648690a6031a749805325812602740fb532386320d628aac1cb0add07ae0f59154a643072c0de4a878a822a1a98fc6db03794c7629b8528a637132429553198d3e2fd298bc61316ed4c5653f88d5023a2d12989c5e90bda295a988c28b08121802987c25f06b94c362cb85fc9ca31a9c7284b8b881e2e2a5ecc4ab09522f626c5c69d10ae362a985d2fd06594c2625584a916794c1e30786e2a60b27cc1118a5ca6071a9c3f386e6a6031a9c3548a9a8ae3024c2b84baf895612c45d747758bce184c3ba52ff8d6e1a44824c5a72091022e30283db01154a962d492a49ca31f8480f84b10a9e13c4375811b1ca11f9e3f384f090a71a7442952fd8462090401152fb8d72099c97cc5a70bc14bde1d082e305be177a97ac6110bbd04b635d812ca5e70f048d9905c99f7130c67d52dda5ba0cca978d18f0909453e1e0905d229e40226c3c7670e4520b62cb8d868eeb1dd44168809103e35fc156c2ad25b1485e3519216a5df0bfc251865ca0571b048158d7ea5cb20243ec8d7f25ca1342976c7e1107d4bae2048b0aa5d31abc18286fca30f103c8c35251a4a2283a662ccc50dd521460248850a487150492152e581ae4b8e10f83328eeb165c32282a905661dd496c52e1a5ae285a96fc5470a962f6296ec0d7199505ee2a3817a91e7151c2a588f2a4c7151c931485b90b64b662cb85fea247448c3098a5aa5af0e144db45698026007408a449b88ee15a2247c48f09354b563318279080d4b4e0de81bf25a3010c08a52cf89da0d12965c0930add408e81186c4a58f130c81a52c588f615a23fec7fd0aed4b0e05981f72583027425251df8ffe215c8ef52bf88ee10a295ec2430b7d4aee2388428a4b7185492d52b9820e093419952b788060a128efc6a70a96477a95ac54b17894abe9458047038141a6258854520d14ab613685e0a557) (q (ReplayFast.packedGroup 6 0x72c73e8ec31d6e09b4757802b246d1f0e3e19460a46f4a4c75e47c3a502051c7548eb7069e09b4757802b04e23ad40ea8ec30f8647f475986210b8a48dc75e52819d6e09d494054b588c244eaa59c5d11d7952c62368ebca94b051ca30c7251cf94a069cf809b1d6a40be73e949d1d5e4a0415282a7205e3aca9cfc2711d6d46b631e82f099d702c40be45ef9d760e9c2f7483384e61dac75a4007800e1c9613a8eb6800f3af44198ec308063aec3928eb11d8a02ac02885cd074e11ac1fb87bf22c642dc3e891491d660b740038ea9038e05f49cf84791d823afc6758eb504b319049f240079d623b142e684031d760e9c4198ec308d60fdc3df90b722923acc3de905f0e4a001c19c8eb71d7209ec0e494a51d5d001e12c800721e91c962018ec51d623b1c8d687890e4946b6762863d28211c967579461235917ce39285f2a79b0ea49e654a580a24acca528ec086a70d4c75c5355819a4d52a57c45f1d7904fe27184ed027d48ce2309232a95b1e24757473780a21cdaa55c19b032152a60b18eb69323264412d4cfd8fee33f2a4fceb7069e3aa2419c0510156100c0e58ebb080a3af476083a708be3b14a4f847b01420b741708eb310663ac2a53c1d5027152960fe845f2542528e2e68ec4a94300ac56c413f827e3aa23c9c46b0f263b0aa4fc4031d760e9c76386270c763ad413c85eea8233ad4675c27d1d6d0bb615382ec95f70d3c75b45ef8b92518467787250bdd274621d94108f27117c57d8ec08f1309ec75b476b9d8a189e67585c90c7e117c3c687890f26458c3b5873119de0fec31389d109160e941d6854b085e3afc9538ec2a9373e44758949b293b09b475b549b9d6a18fc757802b0e360172a4cd0331d79525e3028dd4a8a3181c17d9450a92b52141c089fca92729ec1c78ac8a923264c4ca838f1375523e4598387113518be3178288a67b4cf45c1548d94f2522e1c78ac6a913340c1578c9291e31fb44785487a68a31ba9b1c53726c552161c2837f1329520e2a0844ea0cb41944614e479c8e3a52a40c3a719dd30ae5cc8c2aa8ff39e472985d11b8951f602683eea887011c34a8697075e510a9f2c43127c951eea3d85cb0b9a395aa3dcdc90b9236d2906c16b18d9463e8c78486a24b4b6c49ad171125b00241fa48a39146259c074892c8fdb449490689348a4312ac3f68520a8f3072c0fb547784ce0a1aa3ac4830af551ce1b19084a8e30bec127546f8db20b32a36c2fb0cb551ae0138ab0a8d31a0c34685daa8cf3d040a38f0ea8cb0514778546384ea178284cc683213142ce20090b2a8c33abc2d88eba8a6314c4297545f833e0782a2ec6b904ce516e2f0868d06b1516611d8bb0a8af181c64b540f803e131c579940f0a5151561669453814e0212a28c23b0591513e1e08de29b1720246c551b5857646d2989c9070906238a8e0c6770ce64702527c6d70dba198a526d313149a17ac527544d8a4e414aa25cd190bb9512640485b8a88f0bec40d5445a1a21ebaa21c44107dd51062238e3aa87f4aa42198e5ea0b310cc3d44bc1813a1b5c36e847320b125b634a86930d2e2eea487c5eb121d24ce4b680e912652eee5dd8bcb0bce2f02901c6950d2e480c5dbc5eb0bda2eda901c6950d2e2ee65dc85e9177d242636b86dd0946480a47dc2f704c60a1a479c8f311f62422a1ec6b906c150ee7c08f1906723ee29edc61327b6371aa1cc4a925c943ae17387389913322487554378c1609247245435847e50ce30585bca86302ac0f9539d88f64e72a17c6030cb150b6140828300d20dc252ac9b316e20a345654a018a1a0fba4c6c98d14020a3452a41e38aea078a4bac5ed12e9134e34b86cf09a51f9e2a38dae8dd71a9c3f386eaa71b00ec9c6542b808a3232a14d10b075e0062a13c6150bfd509623d941ca84718242e154218a7e1382a0fc363132d269e24e89a6a5670b749cf50079f6217347ba49018d0224027fdc5cd27f13fe635b92a525f2008a7c9cb7715960e3c53e4f9188da4aca733c02d075210d4733805c9f173e2c7c88ff90ba2401a7c5cffb1f1617247c94ffb8b9a172c7fd47ab88da07f41d387aa9a5f34bc324476d80620ad43b68d54a83b0b8c319541b83c61c143c75419817a060a707c4770a4e383aa0bc51b08ee383aa0ac14700b1504e1d6846507ed50462389266a81f07440c8540d83aa04f2a05c1ff054e0baaa04c1431d6d501e15390a2a80b1cbc3965403a80617347b385b11fb9500e7aa85b11f0927c605589f0a80349b49ffc1c703794dbe065936ea7fb00f408a53fb815607da8d6c5cb235a1dfc39985eea7f345c41fb93f780164a829fac8cd03ba25429f9cb6511b607744b053f188de118c2bb4f979e463e5a0abc15727df030c09d53ed83a604f29f5c7d91c514fa60828334904b1a7c41253e79caa0172388c71117214f9622e8486a7c7013412753e186de090c19686830d1a188c36c85bc86630db419853dfa69a008c07b832e8663180c1218233207a16f419883b3009603dc01153dd821642122f2c477084915562f285549b0718642f58d82954b2bf41c78aa4a7b710c432153b58aa6349239cc5970e721d1c9da85b4a7b312643028c091b86153404083df059e08340114e638d9e398a9ebc04d26d5328621f8ca0a7634ec483e53d58ba2172c7e444d590121f642dc832309a9) (ReplayFast.packedGroup 6 0x61e02a92cd1d610486003812105ae2c22090cead1cfa3ad40c38eb11cfa04848174187a1f63a4419b8cba82430b841718eb11d223ae2069c01f1d7a0a5c75580d308b611ac23281211d85034e0698eb10f260cdc0c38eb91d7a528c0698eb1052e3aac8ba82db1d651e4e75e80d30f263ac20c3cebd030e3aa40698eb106721e4ea5180d322da3ac2090cebf0a4e10b2069c7931d86034c16c8eb305c23b1c0c38ea924aa05943d09137222a027c05b800702423ab464f92db2562502413a8e7c8f430a5c7558ebd0a36149c4068ebe8243034c16c8eb324aa05941708ec7013e1e4c76182971d563af409084e30b0627b48298ebf0a362032090c0d3030e3aa404887931d8602dc00392db0282449a069c2971d56034c06881871d5202dc00e8c91191e04843d08ec7246e211413447a1902220cc73e8ebd273e526a090c8111d7a0484a5c8ec68243061c75487a1023a1e4c7618ebd016e11ec692905f02411e8640882971d56034c06881871d5202dc00e8c91191e1e8473e88331d8e48dc1348337221d20ce4198ebc8f433af40c38ea9102202dc00e87a093db11dca2647a1a21e495487c83370f82001413485c50f4120463c98ec3030e3aa400b80071d8211cc05091510e2e46f23c9c7931d621f0e75b827504da39f486d8eae872317441c84793830e3aa475e84ed07fb528c1c8d17127ee0ff214bc3911d720a5c00b8007102202848998eb1030e3af475487c308be1e4c3348e7d1d5a44e487d47c387223ae414b8007227244cc75887c30b8a45b21c8d1331d62061c7548339072120464088ec7030e3aa475e845b08f211ec92a8ebf1d861f041d6925e8f87061c75491331d621f0c19c8eb9066e0a5c70447c3852e44cc7588ebd030e3aa400b800707223ae43e1845b08be1e4c05086691cfa43ec75647c387223ae44088ec7030e3aa475e80b7002e27b42768ec31c3624321c8c29722663ac400e87c3072252923e1cebd030e3aa400b800708b6117c0508ec1015e19a43e18e7c852f204476391331d62061c7548ebd016e007c04f82e305ba3ae4759833906f60a5ca5d839090233af423691331d6217440c38ea917c6495485b87c122ce20448198e7d0016000c1fe811d21f1459e75e846d22664694758513382ee44cc8b38ebd23123b1c75b8275296d46260c38ea902ee44cc8b38d2520be3af405b801d05c209a419b90f51d8611ec09051679d7a061c00b801d000e116c236846b1d8e3b0c170826901420c6406a84c9098a15c21c8c37b072144ce0bb8ebd030e3aa400b800722660b848b3845b08be02847608669016a02bc7568eb51cfa40be0a3902ea2cf171475e8eb704ea459c73e5133a71e51a42ed868b01a9382600383988e4b1c947584cbb87463ae23c7c71d00c11d568f58eba84ab01740018254893f4e7c75842978eaa467c65d4201867209520c3cebd093e061c76382e11d620a5c16e8eb30402528c12b4297893e061c76380cb1d560b8c75c82dd1d660dec04f80b7003e1ddc8cf90dd297644da0c3c1870eee127c7048eb505a63ac4168878e830f032c755849f1c123ad416a8eb905a23acc1bd82d31d62080404f80b7003e462486e8297030e17e4a594e099d7a11b45f18791235a3b12408c5d1111a52b23c7ceb30402526224fcebd093e3b1c9308eb10ba211b49fc449f802e001c70480a10f1e3ae49308eb1019e032c00f93530c66171431c8ebd22663afc9498427085e127c1d18ec1066e117c243881104b544ce9308eb108ca4fe2704cebd24c23ac48998eb308b6032c75580b725023b1c23d84791d863afc692875706ee3822940c45b25391e3e0658eab016e0074a58878f0eae4a0423d8479295e3b0a940c78f0eae032c75592611d62007494085c51d7a529405b801f06f645d4a5dc18708ca52ce28d842d1d7d4a0600f94b101963aac9308eb1002e001c050928117c61e1c05b801d05463acc10090cd07124882a57cebf1c120deca525293885a109c29a852aa5034a4c75e845f1d824a042328ebea50318c424f92a68f1f3494a5794b124c23ac46928017000e116c9408ec30f1e1dec00e8ec116123ad417886390c6217148a494a4a9633b1c9308eb12966032c75592611d6200741518eb304020deca5882970bf23afc8ba801f002e001c22d8463084e123c76054b1a31252c4874526195f64982a5cc46d106652de73e91670b923b12930cebd019e033400e926104d152961518eb2a4c3323c64892370e4a39f4763846d24c1048600390f50242049476184e30ade160ca528eaca37b3b0433480af1d5a46f473e537f824a418495452378bae4dfa682c2d70e6d2bd616b91ce94df1dfc86f87c10e2e0fdc002805e9063057c8954197854e4422003cebd000e3ac491b8ec1106239f422f90730ba23b1c91b8ec114de3aa40e38ead03aa3b0c9198639032d20c691b8ec108be001c758913722c620c2537d2371d82117c0038eb115ea3ab453784ed1d86075c0e88eb91a0a0ce489b910f22c6051c73e883188063b144188eba94df48dc760845f14de001ca518eb095eb48dc760845f000e3ac40e281cb03923aac7618af51d7148de91b84051cf9518619c8e80a46f3b1491b80071d623fec75e5237a46e4a4e761928188d63af291bc0071d6207540eb81cb1d523ae43e1ce911d59001e3e18ead000e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1b1c0a5874f10911e862d385da8f270bec30388228f1b199c26847898476507a3bfc60d059d1dee00f8015021d1dae3b580e301d224c23b5c96b01c228ba3adc05505c2474a3aac4771a79095612a8ed11d960a9c76741f9892e07e2394cf151de6051474c47258a8a2fe2334cbd50a962ffa32bcc0125be3052313c1c52861126e0e8849a8b8307440cc44fd8d021a3c1ad43c7862a03e463c433da3c20e7a149c60b0b81085e1b693a4823f13f45b286b7023e2bac185838f0d3641f4811883f0c221e5c84785de823f2b1c27e8b650d6e0e3c2fd811f042e214c2a7862706fe28f210bc38f11e6214a08fc4fd16ca0e3c429811f0a8641440bb8b6509fa0e3c185869b0b8a41f43869023108220fc273879f106a1e5c1c0837d067e17dc8c6411f823e2d6c10b8ae1070227141bf9437144d085e5b284fd20fa20fc80f8217291641da10bcb6509fa150ca4582170a6e1a04295817716ca1c9483e883f0f2e1a0c27e90230c220a4c2ef8251250a0cf44ff811d19622312149d02320fa21043cf84a90d360c2c41a837d0bee2d7a10bc725023e2d9435c821717fa153c5528852842f2d9483e883f203e1c9427e82ed042e153ca459086842f274c1c08af0823f1a6c42184fd16ca066c35b869b0f3e1f642fc86570cd20c2c1c78725095217ec10b8853106a047c2a785970b320dfc66593b1078e03c439d91a301120a4c0c1837c8e4b1adc59f46698d6e2d9427e86570cd213f435b868315d612a457f8597242e32c44ff46698d6e2d9427e85f90cae207c3ec866915d6466c4ce84a90a6e2d9483e883f0fc213f443f869b0d022b5c4628081023a42ac57f84f113fe150c98d852926c6102420f8421261a4f6430a8b008cd31adc34d86830cd2272c47a8bd122b2470c3928a368cd32d9435b907d09fa1a0c334854f11e6274c8558a3d0fb2332c392c0d718b519a6254883f0fc21a6c278811d1189195e5d58ae10bf62394313837f144d189e3418cb08bf70e3c185811d042d17e61c08ac68bdf27ec1bf8a688b170eec9d8452587fe508227ec6b914f10ff62cb9216872b075c2b74391848e043419943538c1a4cca1a4c68d0cfe0d62176c60b047e392214bc2e31a010a560a081131c7d096e46088db071e230a0b2c1a50fa9001623084330a3e060c3ad875702ca1ca420b800500e1095612a8f9b055e3d6a12ac2b505563d5a090c6db0385034e16b89da8037011c9b54007800e3af40698ea900360d4c22f846d08d63b043348ec702423b0a003c25500360244003839e84ab0d4c73e80d31d523ae489b919f22a21c5c3e18eb10672095209fc58313d90496152904481a73af412d8eb1027e138c069871721a2437ca51825700160fe2069c3531cfa034c00381250f6204da092c3531cfa096c758813f09c6006c04680d31922323c19b86bb052a3b0c27e928f00ba0184757802d024a083c67e8eba852b0d4c73e846b00ba095400289bd0efd096e069800729522bec09b413f81a6001c09f401b80363af2092c0d3000e050409b83491d6d006e069800700360494271813fa95204e2092c01b00a604fc23281251d7d04fe09f83fd1d6104961768ec1000e43cc09f8eb106a639f47c88ec71d8a0b742e68eb322921dfc86f87c10e2e4a6c1fc401b85da3b0409f8eb106a639f47548eb70036171414b8ec720e647142358ebf1d8604842c28295024a3ae4435890c824b0ce412d877b21be417c38b925302490a561768ec10b0a138c14a89ed0a4a05c40e09038852f0d4c73e813f1f223ac200dcea9027e3ac41a98e7d00363b1c2e8846d07224a848b6915100060474813401b9d520bb47608395027e3ac41a98e7d05ce001c76285cd238a1e9475f8ec30242006c759914921be1c5c8f5829680374acc83f801b0c9e206c95342ed827e3ac41a98e7d08be528c839413f827e0b84763839505da3b043b58ebc85db04fc16c8eb305c23b1c1ca83531cfa3b1431e949d1d5e205417685f90f1a3afc89889d10ea904fe02a8007027e3b048798ebf1d7a04fc76080551d8a0d4c73e8007014211d476385c9238904fe02a839506a639f40038ec50142162c75e86271d8e04fc23d847904d23b0c75f8337293e13b49bf92a900022ac22c5cec51d7a171422d83531cfa0e5432080070c4e3b1c23d84791d863afc8a291630f821f4439087530f4e01842b98ead028207da1caceb5072a3b1224fc65700b90e5624f83950b9a3af21cac3531cfa0e5402a8eb11d6e09dc75784eb83fa00ac4cd4395893e13ac76383531cfa0e5475e44eb86a639f4003818705ae3b0405084791d7a3afc8a287bf216e2b640158eaf04d63ac48a4922b1d650d4ea0883531d8202bc02880071d7a13ac2c58ec708ea028417082dd1d623acc8a4919f0f1a47f4a56458b9d7a0d4c7608ec50c7a1e2420085ee89d702bc7628051000e17342e48eb11d8e0b848e7435386a61c921bcc45f0b9a1d4c3e89163233e24821a9cec51d7a117c7fd421388f234120cbc45f105d04fe76384791d7e11ec76183ad03f6116c069800704a2082c1098eaf1d660a9c0cb8be3226e162c320878722c633cc1fa83f70bf604fc27584e509da204c754837906a50e8e0b18139026e13d427d934a85b7057c09c429787fe3aea0c3c0b515e904867568e7d028e048402a8eb1030e3ae41d1833713b9) (q (ReplayFast.packedGroup 6 0x21043cf80170a86151c43e8537098232b4639886f02ee4f14433830b07020e3c431837d0516514200bc8870b16222443f869d06ca025443d86c510921d8c42087d90a02142c435805500a6214c8008ba3071a4fc4948801709ee21bc1c7886706c20c441bf8864802f21e442f80171cee21b406b88b709ae4de41e08880812b21fc0cd8099012a138c2a593c50ade0c7420a88790216407442487630a9640040cd8ebb27e2076c8a8886d1a39162e43f85092792003a1b2c86106ca21ec28488890a0a21fc2c5847f0a16140442f887903ba20022c5c50911121a74028850b0a021b1442f88791082038c3ec90a109ad0d9644383650a26128402888890a1a101c2c5887886cb0d94433887f0a96003c444871506cf0e3c437436586ce21243b188410fb221849e2836510be369c43c850d249221fa1b3d3c506ce41f44444f0d8c120f9c29e8f0c988b184c6228642a313007c00b9473109e507a8c2c4332591292e45c82c6947b22e41644a35946a292c51e474988c61d228b6c19903753cfe7a486411e7d459e21b8033074e065ca2283ca8e871d0c38183ca901b405427047a3a5ce20321cbc39706f61e8c86e8184a2b71a8481551578d9e1a44264c4c9098e008a89cc60d03f10d1e99483469e4f3c9c3dc510f88c618fc245478d8fb21e322ffc6c31082207c69882a70bfd209634f861316222094a058d309cab443c5034c4ba8ca3a4a56fc05d20ee00a40034a65a11a2b7c5324c1d9caa47aa525ca4b0a9e28da5efcbdf1839311621885fc962337ac5889278934b3f6c9ea8f8092931dac45380ed1175249e4d289490702249a4f9cc451896179c61c49e393d227cc2f389e29d8b11947e64e239c4606ea758d06124d1388e711902e987b30f4758453990d24b9c95444558de614e424e866308aa029c762424b8c16092c11b8dbea2671a3c25e84bf25fa2e1a88ec3c12366204287fc68321cf1a342ee4ec588aa43fc2274d77810218348c247db8fb635da4b7c6250ed208aa125c24b0b7523c63f688f112de03845194a318d1a1a2c09980d48497315412585c292c313f416f8ec491df4d1447748bd917a24f2499c22f047a008a45ec8bd12c123be35d90e7290d22f61c78936915322a449980e301c228c2454c8ef115203b445e4f079e323c1c2d88f1094ef29dc8358190a22b09d41b0510f870e253244cc2f311313afe75f8b5ea21708fc94650fba9262dba86dc6830cf61a2434793a89abb1a3434186890d1e357445c91af0bb9429698086af1579305e5d48c16a12b1a9c903508f8842503a4b4c1cb12d12ece00e8bb290d311944344eb38c1a3aca846c45f1271398e3068e628f431adc3d05089854a5252069c0b501a520c60e3883085b7071c16d507b86da51624d3c605134d25b6901896ca0ef009c02e49f182b627c2839c6b725f132862388ca0a08f11e4823505380aa4f2a744c6bf1d113d2e3028f4a989b14cc62649ed836627b2817c1cd214940a633e8685204f1784316500b815251027cdc051274d158e26085629eb70c649ab4e7f8c0e39fa790c47b1e412ece0088bb2901700444054e898d3a3a227abc60b23293d2e37791e48c5f18bc1434ed1814a38ea767c0a52015126e293849a9d97012483d4ec785ba2c62762c68121291cae372872a9d871254301862923b93b0608480fb20913afe46a81dd12b532261e08c8897272e4c8444ebd89523142721c54b1c850fa630483e7271639ac34585a528420fa48c847b1823a1ec2400c0e31001365634a8d949d73047475c4ebba352407220ac4a90d421b1491e8841107e1f643f08ccb172213c49e38037028603c439f84149d730e3c18583409d6f0c2c6ba4d319a621b0a75ac47b0c653ace1ee90ec90571ba441586469a5b038c6964c4781c64232620c2e1050d30f661e8c410c3a311a61ec6150c3230f2758cc451896184c6244eafa8ce3a4a74fcf4b1e36051c74f47cb8f9604da3d6c46d0ba21eb20cac1950a593ab62b293629d57128428c4c678892319a754c6db06de188c341832e9cfb0f747354e1386d20d8c0894e09816207da6f2c11d068535ee79d8f0b028e3a3a69ec2df04d1348e1b389969a2f16544084d05843e479a680c311223933ce18588349977117c2434c9f80660f24a028070992310249ac4c8f9ea63d7419c8f0698b713e49b7421584ce176491b821506353096a0d82f0982b19842034c0185c64df25a8c45f16a12ffe328864d0dc52fe60a493ce97ab13e4a064bd18d1a0c6418b8dbf1cd52ec607080e9129d2eae377946c96130f74a1149a587120e0c4d24b01802600740884afb812247ba515c10701f2412245bc32b1a3d228e4518a2b01c603b445b4a2b91d20384515453588b214d4216845095f30deca054af588ce348a578c05d08be2be2575c049008a0702552cab1255129a6064915a93ff3154124829293f7010c8db49ed814a2776021808493b71a649a6910b0d21274e23c8e1293a32ea461249cb8aba4d8a4e2c069051126f6a40846d22e12676019819f1a2e060a4cdc607292d24861b68bb0887b1a9c903930319b221740a1843c91eb31542df48e58906190a462c8090f2a37942da48458c0a1bcc81448438c0e08f48ab4833a74608cc62a8dbf250d20be9a68332902b35ec2df4811878216ca3eac5a125551f0e13385de8f63) (ReplayFast.packedGroup 6 0x1ae41b48069160a23eca3b8285134a24c407f82fb239503fe35c90c9073e04ac1ae817501fe28b24b5c37f158524c61b4945c8b53075c0504211842216a445dc5ed114d213e1e98022842346dc42785a9042217b445d8a0284230d8c10848bb8bda44b2427c5a90bda213c453c5e916e5213e2d485ed109e229c45d8c47147122ee4c2850d2386229c42785a90bda311c45d48a7870e213e2d485ed168e26142d485ed2386213c45389310f121e6a453c5ed114e42ac286896a909f16a42f6884f142e26142d4850d0bda235c8558b36a38714544c2c5a90bd217b44c28b72a37b0e1c4bd501788f60b5c0504985930a16a42f68387142e311e3c49016917728bc62388baa373152c20a4c598a7e1a3c51683e318b126164c285a90bda41f441f901f0f8618445b09095168d26162d485ed130a46de2d485ed109e46ce567837f142d46b6026840681fb03f40115189a346255a582c319272527862f58b668b5316a45b5484f8d723774188947323120d8ca0f8267109e0d641ae9073245116a68ab913f0bd651cc3c4941f109e4bec4f083811609084613390730d7247048fa87c30d0a1a342d48349284a507423a91190422018c1428cfd080d46a656491a5870226c28d1c387142146565b48ca916dd455e8ab8956a323099c35c831106b20d740e9839f05c61f0a8c6cf5b258d455e1c18ac8a27f2b241bf8a10a26729a491a50fd898636fa879c1dd28e921b62a0886c953f3934a104a6b862a14ec0f68a9f1ce62114a15938d14d6444a875c0810a8206fa745c28d10b50d0608e8340848f087c1234d398c2a21923c1c02b1d1512fe1468782897b047478c4247877634e211ac4e1013212fc25e8247046a008a857c9dd058d42867878e931f6e3ed47788fb100524b3a826c1c702794126049809d03e140d628f85389daf40d476b843308623b5276bcfbd086e3b5a81aced91f9a10d47df48019002070280ad36f28014016047916a9ff32f6ca004f29821651ca775c2d71881073e0e79276901b2c04199400f801e2032765c00f215d3b0600790fc9d77003c8ab44c9801e132273bc00f1d95393600791329267003c4994899801e2262125c00f049523be00788ee9c5f003c76043e9801e0fa23fac00f0fe923d600788f497a3003c5e8482f801e20ba4ffc00f13fd1d56007875494d3003c5344a29801e28a26f4c00f209136fe00792fe9457003c51549db801e276a6c5c00f21e5006e007801a99fb003c67e4d65801e4f5a0c3c00f030d0a5e00782969a83003c9b04c55801e31525e0c00f178134fe0078ff89a63003c9594331801e0cc268ec00f27bd3406007939c9067003c41941eb801e07aa2b1c00f0ac532b6007935098fb003c9b54c73801e37a2604c00f1c992eae0078d00971f003c9a64b03801e4cfa551c00f237128b60079344891f003c24749a5801e4bf2486c00f2099222e0078dbe9113003c69f4887801e3502442c00f1811220e0078b029103003c5c7487f801e2a8a427c00f109d21f6007890c90f7003c81a40a1801e0282011c00f004521e6007901490ef103c986452d8a5a131c8d3486f843e35fa1a6c34d27d90e660e7839890db003c0408ce10a9a2a1c9e981c090d717b443048118cd62042433c60d01020b32432c70f21d61912431c60717552186909914090bf029c1804853801e4c2a400d31903851e7e0e281ab03e11dfe01882af03fe01bc5169220892313b4532441f801e041c9a742f5801e020404682f505fa150467081c121fa12441a9841f1cfe007498c46b38de64752328c0c3027119369aa813887930e9c1e4444d889a4082321c4a919e5026604c83328b17042c5c3868f284113de82f8e2486fb14cc63e436788be0fd204ac5eb01290d9628d842481331a3c270409784762e1a04ac69f0c2634c2046c0810efd01563ee85e70b2a3592029c10b28421a3c197405188fe34ba007c053001e025c046805500a20254143830104764f12029c095043e014c441809500aa177c442888b06ca003c0288099050e38bc12186530c9a19444338881080e165c1dd886f0b6e0e3c6c5409990ca01540078051050e0bec1c28862812b003c02a80510509014e029800f00aa0144142828705f6025402a89a4812b218c04a836480a70d94007805500a6014404c838d06ae219c142828705f6218c1b380958bd22204121809486cf0e341b34099813218441b2902511150266007836500aa01442f48285050e220417d824301310d9e02a805328750d9644486ef001e144c3598622801f003c445409990c602561c28864802f184c321400f80a6005c04c887f001e21ec2848889012a150c2a3887d098213fc63986b710ce220c6c1886e812b005c04c800f10f614241be400f90fe152c0078889012a21841c1886e81330264282887a8133005c28988890d3a1b1441f901f06ca005c28988890d3a1b1441f901f0132220c1b38eeb0dd10d9e1c693af06ce219a04cc6390132025c02985c50c3217ac31a900509da3ca21bec8890d3a1b1441f901f06cb2f143738611275a220a036c5950bce16ca00bc88706ca005c28988890d3a141443d851311121b1442087d90942014428a850d10be21e4254806d10ca03a489f840680db14ec379806d0d3221146ca88772336220200bc365110e014c43f858b11121a7404a887b0d8a))) (q (ReplayFast.packedGroup 6 0xe0456749318992063c57943fd89520ff247ec36d0d3232c408089210d1229aa477c69904760db4a288d5d065917766f485dc8dd7030ca53466f81260c022ddd1ab05050be651b8ccb144d019617c8065051110ae993811081ff033c1ad4045808a01240e1408381fe10ac2dd83e101fa47dc47780ff08560f8407e80830b76285a07ec24301f916ee21580ff0cde17ac1f0894723ee16ea108c53f0c123c34a1180fb042119be041842b01fe0f844a392d6885703fc497866f0bd610ac47e8a128cdf03fc4978083142e10ae375866f0bd610ac07f893112ca17ac59949659d121b1442087d9070a397471483bb139a251e30590ec8dd719bc21585eb01fe47dc74488d306d22c3c42c85bb0c1608fc419817b02524e145b8838d19522dda337c08301fe1bac4988947070a0dfc3378b72928f020c59b493181fe0bb4a4246eb810624c43758b369263020c28a88d68dd7020c215896501fe2e0496b860b286a20cc46b836900d204a49c18b61168e0e3437548fb8b26452a215c505085519be34f86c510821f640748e5d064a0eec10f85c30c16268a215c0ff010647dc21582430cde285c477c5eb142519be07f842b047e020c8fb92d70bd616ea215c0ff23ee10ac2f5866f283e284a337c0ff23ee10ac2f5850b0b76182c2e183bb11a62ccc72e8751109241f45bb45bb870a0dfc4cf442ba83e020c07f8b090856168c477860b0b8620cc1dd85bb145e292452f88fb148219bc88d48fb9766451a2ddc0ff11de182c41985c30776020c584842b0b46142c8fb837f070e23ec2dd869f0d8a21043ec8b3720122d5247dcbb3128d23be04192e0885703fc58491f70d2a50d42df83e507aa507c639842b0bd623bc1c28a47142a288451f926514b523be4d489df13d6275c93289e4885703fc34a85bd0da616fc1f283d520da222c12f8b0918e610aca0f8083286a142c8fb862d0b763e2c96b866f944628542078a408b77295c5df8c431816457448a43258d8a21043ec87950cde0c922d2c0c917cd03f62df88150b46169407e44018122027c252408381061e4c07f892f01fe180c041882309421acc5e886f32402100434a86f323fe11e43ce8c6b2395100617f860310661ae494b8ec304ce09dc20080a0898b00441f68bab04234e2c34a85bb0d161a1433f8210880304bc1ae4331a612133a041c0ff0c0608cc419801101060f8443c8931031b03eca10408381fe180c119808321da0bec11f82c9031a10048d7865c831b22e4141417b80d20da414440838d7e05ec28c86bf01fe020c3018833126206340bd8bd106c61314099801f00222ecc19883ff223223bc06b80d5031215b48e48093264a50bc043812091df4224a42933b141a32bc4c5433182661aec946939504f6101c24a9067223106365e88603106604cc637801f002223bc262839f26fa4cb20bdc93101fe180c4198bd100d20da4198812901ea23ec0ba850b03ce36bc4df84fd270a035432e818d0c2205ea498c8fd0d7e03fc04186031262114687682fb047e0b3c8058450926303fc8e5892f8486507a47ed1f701fd14d651a8b13200111662bb8931146a152c1bf8ae888a338ec053937687d71b1442087d909ae434a1f4d07d2002210464088fc81070f743018499229a2c241f590ed1cfa168c228808307d220cc4978bd10a323e6c880911904f644b2228c60308a214d422c84790db650ba497c0692201020e041892f26ed3e6e28c8e7d0b4619fc342868b0d2a04cc7cd910086630c441985191a38e0b2a5d5c5c30b7a0fb462a487b90f6168c5d5512d8d764e54477937c916b151460f45ab8b564c9a22ac39d0c0a22d422a449d8de60e74302849d232e1152864ccc5142526ce4d98381159522d630888b49cdf1e242af4cc586fe2b2a65ec38312ad1bae2a584a90dd632f466280d7023639ba332cddd0abd171e41a877d0b8e199207fc0ff15920dfc5088789234942ae9ee855e81ff17a407f8acb06fe284c3c4838113653ab61c489b297fb27741674bdf97be2ff2522c4c11d59287e5138a4520ba287a790c08f25952d362a78b4c9ca31a2c71785249b5f125425180a0990b321442b4c91821a19720bdd20f211249440bd90008fcf23f46d7455f8abe0e241c189948f032d6c3f38b4e821b1e04527923681fb043407e4c598ade311e0e8852e960b3c540a38e98873b1bcc302839c92631a742a38ba28f871b8436d865a842339dc270404d809a4a2207fc21101fe1f0c3088931160a15962a19001267515862b085651e412c163e1862b23ea1a2c133898522324cb469f80a10fea018c25191ad050503fe10880ff0f2624c48e5821104ce03fc498879309424e444c2920f160a1284379937d14512c1613389850a2a12849c886f3145222042a190010c2243fc35992ef287a4dbc4cd49858c52177a07fc0ff042226144988b05141d24c613386b906220d8c1ae893106b12c161338b051415261607f8a1b06c6261207fc0ff188e31645a08b3f168a2cb483e83871082254440f87c30c22400498685431922498a62ccc4701fe42ac5ad8b5f165e41f4420883f103e43c497d82670d721f0c62c86111ca240049868b4d0a863242855c2671609311e18e933a960b41f441f901f25ea425251cc957071226c24c2d191143524c60e9839f0c561f0a07fc6bf0996084428c92fb04ce) (q (ReplayFast.packedGroup 6 0x4004420880926ce28da1efca43146628948a78a52824f049c17c8a110bd2284a17cc2f90bd2331217cc37f159104c6a1686210591049e24a871505f601340938215148a04c210ac0a10c5628fa098c0830e2a0e6c24a842900321afc30382fb009a14d410f81270d6e08bc0c7879301360a8c16583df0c22193c10a8131080a0fa210ac47f0a86085480082f887d3171433b92ad07d104c637193d1036207640988023063643f21f4ce0d18da471470843df81061adc23f91990d1637a409884ff0a86085434e82f98d462a1210ac6c5174621044048a3706fe287c50a4127892a049c050862b04ca177a093c0830e2a49cc35f860705f6013429a821f0f2611fc04d81270a6e14b40c58543039606f406b86c5108220243ec8ba3146e0dfc17c4127880a1c5402686bf0106181c17d8535045e026c15182cb092a10a41f5864f0f2649cc36288490ec60e6c00c856708fe063c10a828706e20cc437181b1266a049c6f485e1023e116499d43318ce619dc2f042158e2a013435f80830c0e0bec29a822f01360a8c165849507d611fc3c9826d0a321844041839b085200642b3809b03d60f7c99a812706621b7c0dc8215094e131487d933b24e61b144248763107e407c3f3845907d20f0459044c59e5a3ecc7498fb71e823bc428f8bf887d712543c982fb0f86495c2ef856701060e6c35f826d0a32026c0f5833107bf07340d78174866306f40ac9334831f01ec421404d809a1c5417e860700ce438c11d8b54809b0134041818f013e1c54303849505f6511c918865d0db6113c31483d107be0cc417d9451047620bc310828106da2c041514331892a1c5417d865d0c5218442288930809b1c540c784950c0e027c04186bf05f61e4c22883310cc6197426280690db61844314847b08f209a410b8ab7080e50b428583bb009a0fbc1d8821f0d8a14a41f58dcb108220fc1f48809203e434c6ec8780831f1c54228818e8b770bec30385bb28a111461768eb308a1063e38a82fb031e0cc424c865d1256514411d880d235d24ae0c7833109321c5417d865d0c221e4c6e5811301061afc1b881f52046400445e825b0a860e1c50790d701c64cc229aca3d28590cc638a853505f6181c04189b7066216ee310823b0b7514d638a82fb0c0e0cc434c9451047635745fe833286631c5435f82fb0c0e020c1b891b1043e372c34e907d108220248698e55212e417445091a3064a24aa0c7c71500d2085c3c986bf05f6181c041850b031e2ba435e8b55098a26dc11e87010546196c3e1809b0da21b5c2b783311b9642ec29a4ae98e2a063c17d8607098a26dc9bd8a779172177a0c7c71500d2085c17d84990cba18440c789319b9610b657490228663132453b852a831f12642859391014201a451787150c0e0beca2384990cba184436d808324e6085c3c9818f0d8a210441f87d9203e10b422783bb1b960cc43f3418f8e2a511c17d84990cba2bfc03f860700d22d5411786110db6085c84784c9126624c40c792930a8640046e54b55947a0a0a57fc2fb0c0e0b3c165822f26f51316009822f276503de125824915fe03dc19943e78d3e0f9a0c6c6030a7e4ef41f084c50d16063462a47158e2a157c30189cd144d2c3e1218cac8cd319a42a38be095ff1a341898315111639aa38ad1a90e2a17a44d94afd86da01a4080850b271128be24c8a2e95d3020c54cd0fb0bd23e4a520ce1b25dd269675689588e2b1c542868a4101061c542af8a270216140454c8e4d0a4a50841f183d31546476c4d286111766408c800949124c617e2570c10b00a60cbc54fc3e307a62e3a54cc55f0e2a0f6c5138a5782162a7a4ddd35b137529263148880930b2b4c1208231149114b66d7818b0a5a4d8a260ca450982114c92247158abe1c5429d86f30942261434a86031d864a5c64a86b3240228a4135929f0dc52616041855f0e2a289c570850524e612849c886f3146a1b14420883f10121f6440f901f14822a6452b86110a861974514898504e22ba252bca57210d2ba6314946923b60cb2570c4a127221bcc302839d10361fc4314839b145250a494f8ad784e6101a38ac715252e090c513471594821afc2af80830e2a28d435186c5107e1e5c420881f0fb220245138a990c22291c56b8cb10a312b5e351830321fe094419f8a57a352288c52b949095a70cb419a8107171d291e35b92a5148e177c1368a6a953328d4811949121f60e3c9988a21159a489c96c4a6b8f4251a420f833294af0e3c510919b1585292620f8b8f065d291e3d09469083e0cba520cad3137528fe2ef865d04ca36ba51bcad715c22bf482e8afe8e2b289c2af8083146a1a8c3628841103e20248a68a3f292226bc4d889b513761c5451b89ac947f157c0418a350d461b14420881f10120c748a6819b15a60e048d48a23158e2b3451b91b9158528de35b92a5146e0eec1e883df1a662e3c20f92e2946f12643029483080e1024920930c946b29841c08992945f0f442034a27a90a42244c44a23944626aa395c46f0e55288e1c08ac094430e0455f480d862620324f5c3c11655277e4c9822314f5275e35b8e2c897f0c2c25f49cd848632b49bc868d25710f9e35086a3153108461f3821088a3181c22849b7a3220b224d1c629014108e611c8878887301ac2078438933f090c490498b980e15145f74965936e) (ReplayFast.packedGroup 6 0xc2c6798565896a095a29ec3b1080d14b635186c11082207c8158597221a496ca13838f281514965718bad071e3ada269d463080d133e87d9194883b0db45c784ce851f107451d40e78dea134a026c04d051e46cc14780e70bd64324257c2ed144d10b611f823705da251c305813105e609a495b428f81ce013422c828f085a4ae42928964885b0a3c073824308b20ccc06b842d009a15943cd86a3128e0eec8458b36851f039c22c85eb051e4ae429289b301ce11641218333051e03e495c88f51116315429283e984c2087481885de851f17ac073824308b20ccc06b8b09098a10b4041828f134a251c1dd8a7d0d460fa42828b43203a21043ec8b9116650fa62f586c5108221243ec876309ae2ed44748b8521e6259a147c2ed0abd039e073850d0a0a020c02683e916d6039c6fb828f15010fa625783e901ce14b483d85050bda020c53d85ed010614f2296c5ed2351039e0738083009a14b45404565809a020c540452d810617b453d80e781ce14b42b2804d12ca41ec8d94565809a4062296c4af01ce17b41f4907b23510fa62f6915681cf013429680e707d114b607385eb0bda2d9a073c04d01ce46cc07384af8bda44fa256c05705090f4e132814ba7323ad492240e7809a052c296896507a61a8c5b580e7051f2b3c5bc8b47166e406c2cb84a919e62102073c23b0b8a1a8c02686b7148e4a9430891af10ce2b3c46b8b7916522cdc185901b0b2e0f04420883f19e61f6440f8797095e12b426b92d901ce0a3c1b98f97067d0f4e0858e4d28420f8c1e98aa304762592296c0830bda14b429ec6a30d8a20fc3cb8ac90a6b0c2c4688b4121f635d2296c5ed0d46020c0a591a90d8a21243b188470e1e21043b886b7148e4a942968611235e10e611d886716d22c8c24190ad0c8e150c17384c11b6e10e45a7452d8bda2d6a04bc0970b16373c18983e3109d052e026814b20321a8c2f68cbd16b61b1442088490fb21d3c3b189430bda2cc446890e101c615ec0a890a709ad052e02685010a5a14f41ed90190bda2d6c4ab86a30bda1b14424874f071223445a090e1136204740a580d7046914b602686a30d8a21243b190190bda2c8c2f68b5b21c251d212bc797023a0d0c0fe82570eee1b342cf84b30df507ae0f58afc848b11641218e4906661b4c12285a10d2a275c13091328a4b08dc1e3888b13fd133e68e801d10a51316121845906da0cb2126cc370bd2310a11cc10b0b165084126823888b31a34189831511164af2216c3e101f90fa64538b6a86372fac2f48bf0845f08bc2f58974848b09143ea42f985da472a117c97b0bd225da10ac0d706f90036006872f079906360418aad0bd22aca093cbd9099d047e30a8c2c81a3284c1c38958813311d4319404d8e2a01340688099021b14fc085823507c60f4c11d8aa28133020c38a804d0132034417d94510b761264216808a81a31c5406882fb0d7e020c04c865d0316184417c40d18e2a0bec04c804d0c0e0a9431c80830d7e03440c6818f026208bc43c85250a2203ec1b8893307a610141438d3d15323e9c7d78c1d1d25034638a80830c0e026417d8499094626dc31080d1080a0a1a068c04d01061afc0934099809a1c5430393ab01060bec3c980d10932140429e83db0116197428892730a9a102430881f5021a08ec04c80d707362d5402b86c51082212440f874f023e408c9f981511e9a3ce42d88912823f43ec12d930d262a0532086c0d109321c5417d804d0116181c1ed865d0c2210242a680830a0249cc9d586c51082207c8c4930d212d034638a82fb009a1a5c303811f0cba2bfc068823b28a22d546ae80971515034638a811f05f6197457f86290c22181c33186db0da24e443c9804d2756171404186bf0a6a087c11e822f10f214441b8850124e6085403b80a101a20434143840310f20e6ca1093ef036606bc2b281d881a31afc288837107360c6c06380cd01a24c8400783bb08061b14850884121f620246999192842b1444280839b0b8a1a5c8e38a8b042a07d40478f21050e04f42eb85d9264e38fc12d90a0842b1444087802307a6003a08fc71507be1c543c986bf092a128c23f82fb009a1a5c303808307d214fc280818f1ca214d4939822f10f2149407d893306360f4c10a83b901364aec2968ebb0a862e8c08f43e981061c5425186bf07d2471c25182fb0c0e2bfc53b89b687d30bec3038534824f14441b8404d8e2a013409383e909320d4c17d8dc3085b1974918870087d3049c02687150932020417d8aff0cb9049e38a845907d2049c026860701060bec0c794510cba2c3c1458611156e1b14420881f085a2dbc2f492d9187d11661f481270e2a020c17d823b28a21884202828287d31c541f48127009a1e4c83d818f28a24e4445c82a3003a34fc9e043eb97a62f7a1f4c1270e2a0f7e30382fb04760b3ca288699117235742ef8333237e193c63340059f6a3ecc7db8f2d000a3b4a093c715009a181c04186bf05f6062c093809100ee0b3c165822f0545062e17d860705da08fc09841278e2a0bec093865d0c22062c17cc42d05f2296c2f48a5283171c5417d81270cba184430386630db601340c7879301061afc9c88629014214d411783df031613242979363084e0ebc0e5801f080e01a496943df843e0fa450a83df2002283c2a38a0c87d3087c99d907d06fe)))) (q (q (ReplayFast.packedGroup 6 0x20fc3f08841101235fc6f1821f00720eec28682570d721b04423874507e621243a7883f0fc2233c45242578c3e226a0a7c5fb006b036405f83e7009a1b04424874f107e1f8442387451082202412b8035029e35fc6f18039077623841f9850d291e229630f8387114a283c06b906906fa2832470ca0b0f630e1c4a8414f809a02fc06c8257227e00d61f386c1108e1d14424874f0476373c09d864307e62384468811d0a1a07d44078eff0f62053c01a913a91c308ec1f386c1108220246bf8de3077600e428688a7119f1b04423874507e621243a7883f0fc2187c45280d706660df41818e59070612c4562461f823a2554834895306fa035c30f48a5823a187e89d814c87e7166c30f83f30ba5095e84b804d0476373c09d93150a1a07d475f8f0481b302fc06889a5017e0f9c02686c11082202441f8b7104762d0c4ac88d316ce35fc6f18039114a035c06c83330606095a452c7b103ba14345ae4881935a0e145054239848608e2435c13b027a007404d829c905b2c944d38a5525d50e466e789ff05261a341c8480fa1c22d6a3b8cddd11f91dbe35090a48b4b19ec6ae4239960608e226dc4db0b491c560498bc08def02cc4b446d5803e2eca2d0c0271e7915966048ad289cf2cd446a93eb168902fe03f84af00fe089405f89f9009a159451386bf06e2143429f83df1e3229ec28686c710921d8c420881f101220fc42385971bc635fc21c83bb043e0be418f927314f22a0453a8a710df6139c85640bf80fe12bc05f4565809a01fc35f8371044a143429f931507be3c6221cc2fb0c0e35fc39c821f0c220a241f4c4050cb902fe03f86bf06e2013428686c710822024112853f03360fa41bf838507be44fc78c93150b2e378c6bf921700720c8c11083ab017e3bdc37b86d50eae1c9c68a8f33035e01bc76d43e980fe1afc1b8804d0a1a089429f83df1e32282c08e88b287bf4fbc7fc438b870a264a17cc86726222a1a112c07f0d7e089428c82f90f26472a17cc07f044a1afc1b88113009a3bdc45282f90d8e210440486bf06e2044c77b88a11afe0c8c36388470d7e0dc40898ef72396280c869886b1caa183469c87ec844b01fc02686bf06e214340fa8f490b8a0be475f804d06e61b1c41f838724e625444ab89371136456c2cb822506ef0c142b2921686e724a445981dd141d0ab6025893a82074fbc9d0813a80ff01fc02681030abe21bc4cf8ddd124246a451a821f1059040e03f836d0d320bb411d907b11de36cc65a93e920c6455c80c81030d1e1a3443585250c1a1074034851507a2357420383b919420b3203fc07f009a0e2c437839914460ab41b1892f283e42148d4821f01ae35fc815880f0cce35a2156c07f071621bc10a804d06ee1adc9528a350d461b04420819b09c60c74815821f07be207c156837287bf184453543999e52042c7268a3528421a8c1dd8d352352090c581438b80fe157a1bbc3e9235101fe03f85a10f120bb410a86b706ee2d6c53d901b1082211c42487710e1e1d8c44092a50c2246bc1ef843916d50dde38a807f03361e2411d82a5042a1adc271831d009a220495286110e5e233c8a083738b8a202440f8de31afe4c3496c8039075207fc11387690ede434486f838b07f245241bb83731f1e3cd47f582650731233e0268b3510c22c9a440c6b7254a08ec535407f84761c54406807f07be406238ac501042901fe83184cf05da455c026886b0a4a183403f87150d8e211c97a88648b43141410ac04d042a168235cc389115916ee49b838913250a664d6838912a108563c4823b05da0a642e286bf042a14622cfc5971101085604b804d24e61b0441f87e1108220248ab84cf1bc635fc2cb83bb0072190c35c88a7118641a42cf82150b75230e5308383126d229e44d83831185167e360883f10821ec40ee859f12791ae64aa8383158d190e5778ac28533013414c85a18abe21bc2d086b90622099c1b1908506b20d7407c92288b43157c93986c110821f642c591a90b42090c95e83bb1606190c1c08ac117222b0a321c9ab172226b22c5d2730d8220fc4208a350abe34d481585970776087c2c5864307022b044408ac28c8726ac4d686431329220625493b925c921be8fc89b4909f26ac1c4894e8bf726d41c4895a85331e4c14c45358a4a32248314525957e0e0c4a644cf959a0e0c4ad429990de1e2411d82ed0a1a133c03f88670e5e1c540098021105e125c14c44cfa4e60134360883f203e14942678535166e32245944535909e2cec2968a728a4b013493986c1107e1e5c2fd852519122c1c29a8aaa899f133c5b545259792149454945fb974223845c48adb0bf62a32437c78924e60bb4026915710de1434831879320321b044278841108e183403f8d390e2a25c484c9438909f3224427486f91aa2df45668b450bf629fa427cb2b0a5a29c213fc26505e609fa028c2e700a11f9e1dc86810bc11f56130821c8f871adc873407f8c1a08ec6d98cb506261cbc49d807f24311cbe433808d05e60a8a14cc7c305321cba3e1c2a316020d4c8a185de87bf51441ef939105451e6e02583ee8f0322040de472fa35e177a38ac23b117209c41ba4701a7e63d421f4c5a1257a0f54121845906660fa420f462b944226a2314d3311675176643789208a4b149447545d78482012c19a45bb8d462cf456288cf0b3f) (q (ReplayFast.packedGroup 6 0x1afc1b8842d002d089600b8603139a1afc00b8a2702af08fc17681570219005e1bb80172351081e18589fc802f0ddc103803509c60134513831d00fe165c35189b312ca1b048158d350eea211c3a2870f002d081e10383770abd081e1bb91a9040e0ddc112807f0d4601343608c891082202440f8de3077618ac3028499290610249868b0b1376187452a422586ee289a00bc0390c262c4400b85d303fe0894846437786ee44fc03f8b67009a1a8c360883f203e2dbc30e90fb1a850dde10386a3009a0ddc03f8393042a132c35186c1108e14d430690190a5a4c5c432439386ee01fc01a820709c6013411d86a30726085610a86c08727165c35186c1191221044238809103e1d146f183bb05f22ca459288250c2642742e98cf3095614e21bbc2070d46013435f83710d8221044048de306ee132c0898ef7184213344598d2d12510dde02686a30d8221044048d7f043e378c1dd881f1912165c17c8299940e0dfc55f420780ea288c03a9063009a081c03f80750531085610a8846853308ec3518b311666165c3608841108e202440f870f1bc60eec17c8b1d042a311459b421584760beca2886070e72188430883e90505081e513804d006a01d435186c11082207c40486bf06e22cc450485971bc635fc1c383bb043e253c17c8b1d0a0a1a8c36088411012378c50483050b2e20d41d58d7f043e00e411088490ec6211c38784e3165e0dfc10385c51f9210e41fc8b370f721ef429688e5215a1b3438393f1096e1562103c6bf166620940868b3680eb140401ac03500ea29fa01ac075168a0a641bb804d042a0f9c03a86c110821f6401a820716690dde01a80750532085402683e70d8221041f38b3516e22d145b48595095233cc5664299809a01d43638841142a00d4273429184862c2212bd02b0b2e34d4129c21f07760be211cc2d304d1055e3058156844b089c38487be840f090c129415788b208e2081c603207901d6939804d0d8221043ec8035020629cc4608a7500ea01fc71489f880eb040c53a803514e612a4939804d0d82211c3a28a7d0b3639640ab8a811622184c04a82070baa01d41484157809a040c53a803514e612a453e8e590606230493986c110821f646d3893702ae089453d82430c0608e695c8cac844b20fc2cf884082af040c4fc814f86fe2982081d273009a1b04420881f0fb200d4081807f044a053c59688cd141603a425783851682135c46289ad0b2e484c1dd821f05f22c7a0a7c0350206089403f84af029e232c45983fd11a1053e35f804d06e2146429d811d1e3204c609e87ef27de4ffa081d273009a1b0442387451082207c081813116862d1c2cd8b110c26371c04a85d325521efc3c882a905d104c6098810324e6013436088410fb200d411c8243029e094c599414f84862c2493986c1108e1c3c420881f0fb2166c0a788cb11ae23246228b90829f166c12185ad063a49cc36088470e8a21043ec811d04ae184c04a814f0baa0b9c7b08f0904a2055c14184031029095e1218b3704a7116496e4239809a1b04420823916662d9c254859719e62b2a11cc04d0d82211c3a288410b3608e45888613012a17541298257166212a4679829185520baa12bc6c1108e1d1404a8b1107e6501c8154239809a1b044208b37095233cc5674131820649cc02686c1108e1c3c420881f006a1afc1b882391e3204c45a18a0b168e371c04a801708ba0e148514131823a04c211cc13b027a1fbca06801d003e033c04d809d05464a4c3188fce829f166c5888613012a07fc2ff82e90f1608a2098c8cb1166235c254830524f6234a081d273009a1b04420803502621e4c250814f0206090c301903d26f20eec342823905321f645c8884e84731a64635410382621e4c250814f0de649cc02686c11082207c01a810304ae166c11c8b2d1682484c69a8b1f0776206c30289a708aa0e7417b82710fe211e48e84239806a49cc0a7823904af01343608841103e2ccc5b392131a6a0eec4164239a4e601343608841006a166c11c8b31095233cc5644239809a162a081c6f3103e387c0818f1904ae04745968b431682484c2cd8239163d095e379881f1196234c46892130b36232411cc6050fe211520a7c6f3006a1afc1b8804d0472053c440423991660e14456414f823a3c6409e940d27de026c04e8ef714522ec40a74131806a4f0206cc451017f0f1c125403581b200d405f83e7009a1b044208809118229f453f8a7514f634ac6f181310472143453c42398776295c49b804d1726152c54241318d8221044048a7b1afe087c6f188470e1e207c35f89f913be445c1dd8a7d05f229c46228a81021b181c17d8130806b00d408683e10472251c513414f942a22cc4c489fd023a0a3478c886b1f41043601a80bf009a14340a7810d0732053c02680bf006a1434513810d8a7e0f9c36088411012211c35f83df021a0dc412b913f054a1b0441f8797108e210440f88091afe165c6f1803906ee17ec182920504420dfc25a84b3104a1be43c381e505224b6430e83930872235a1c9c3931ae917ee25e88b286ef284c1bb88d284af2d0c5a08a0b06fe209421c8b46829f143401a886f262a14fc02686bf021a0f7c1b88f1881fb0eec52b4035806a03661f0894701fa289a01ac0bf07ce013406c8035029e0a6451c86c1108e1d141f988490e9e) (ReplayFast.packedGroup 6 0x2f7a1fec669183d0fe635b85df1d6a13fa1f9cba913a2305c2a28bfa87db0e044f443e988ea35421efc6830d1e13fa1ecc0150d1a1a0c347905709fe15ac2b6853708424a2a1ebcc4b1e1d0f1e20893a1026d0efe35b90731bd2276a1d5c42301410e7634083b887330e642e585cd1f950e667bc85c91f050e4e7a98ecd055e3dc219ccfb71e2e0ce47bf4391803e0054088438b92760cd21bbc091013607ca192c08501224ea2186c8c7070222c217ec029004e001a124c4ed1f95085610a8248855b1a341dc428d851a271a12bc98307062c5a129c61322bd09265f28c230a9e195a10ad2df0e4a195a0c5cf4903523b6a075c0b30949037e7e58f830b9a3f6a06ccc11189103461568334811b1ac41b78622806b1cd43614017806a005c53f407581b2021473f4017802e145403a808d006a005c0688a350492040446140d180ea023401a804d146a034453c8a73118618348bc866704a629ea03ac07501d6023203ac08d006a01343638841103e202453d8a270b2e378c6bf83bb043e0be403a408d806a230c06f82570119037e01a85ef00ea013401a8a27011a005c0cd86c710921d8c423870f02821afc53880df03162a02046c035002e01345388a7b10c214445394035806a21bc01a808d099d03de40884d4811b005c285808c81bf23941869474811b00d45a2808d01be2d7a046c035011a2de40cd86a3002e050402686c110921d8c07b8b270c1a020475e82fd166903dea3a90ad0a92430a046c0170a2a00d400b83250a062cd430386a3009a2d7c3608841101203dc5938081042a31445b4866b09562d4c5228dff110a023410f85b481ef1a8c01a86bf009a005c1928503166a32245b480f703150c9601a8017168a145401a804d16be066c00b814116fa1a8c36088490ec620fc80f854b212a15e4186d3f121850bae0348a2e84930924306833305d61a341eb42eb84920ccc417868d2205094e3618841103e202410bc5971a6a094c6bf4035806a142c00b41058f0a2c2a075ceb3144d00d601a80df8a2a005a068c017020a0db46d9409580d2085a01ac035012a131400b4035812a00d400b804d0c8614448ab86a30d86210441f859f20c5025601a8017009a0e6406f80eb064a453406889291416282450b8a1309520e2458880951cb20e0c18682ea81a30c1486980d1070e0e4c72c43258d461b0c424876310821f6472a91cb21a6182c1c58929141e282c50b8ccb034e51d2075c017006a0e6406f83e1128e472a06fc6a3009a1b0c42087d9108e14441928a27072224a45058a1114120ddc50b80eb0e22037c2cb84a90c1a0efc41a830d10ca1b3430b90e8873300d400b804d0732144435186c11082180c1c58a0b14121c441dd910b23950e2e3518305219e0e2c3d84399806a1a8c02682fd0d822104192903f07230e448eb43258fb246242cb8325060a0e1c41a90d3072712a44a8439190120c8c6bf438b8fb212a45c888fb106900d600b85150069081e2fc89ae806b00d417e820704af267c00b4207809a289c8b9820712d6282a103c60b0d461b0442087d9172212a41dd8dd304ae12a450982071cb1095e3058dd3060a0dfc72c8aca806b0bf401a804d0d461b044208b2f167e2d6c254859719e62b1a01ac6a305fa00d402686c1107e210412b8a272352288c2cf8ac3070226b212bc6c11082207c12b80810c1a2cc45a084a922ed0c965048ccb141500d602682fd0336005c01a831d064a2cc45a084150a962dba192c6a30d82210440485d8806b013489f86a30d8221043ec88091afe00d4191837f064a2b021bbc03514210c9636088410fb232246658b1e85fb144400b4207860a081a112d2bf0031085624c916082af2284774410d98422ec446540fd821203ec62a40d98c0e024417e90db059100d65058a072336282200bc01714fe005c06c80350b750366026801701b203f403f823b021a182c53e8a811bd6184c588884705161c3c6dd82c8821b005c06c80fd00fe013453d8a7d1502165c34f8deb0c2634d4420884710ca207c387860d188a29c206cc0fd002e036207ec017006a01d688b89f8806b005c51a810d00ea005c01a807f009a08ec05f8a8114fa1a7c58880fd0516219a086c017146a005c01a80d980fe013406c8ab7042a29ea07eca7314f632245384035802e00d4028c38b13f100d601a8017009a27e446080510a0a013454086c710921d8c423870f1082207c3ec82a514f2140453980e909ae1e3419284d1021a0eec10f866b05f229c2028c6bf02ae29ec35f83710d8e210442388090871005e00b84cf002e21bc07e801716f21a8c1128051017e2da2028c07f16e208ec02686c11082202403683bb14ae2cd46448b27011a01442a64225802e1afc1b88a15044a10b45b44225802e235402686a30d8221043ca803500ea2cd40749159191245945a98b27043e29146ff88990119043624188e50c924fc485140fd802e21bc00b84cf002e03f403f919281fb005c35f815716d20bec02686a30d8221044048b710b2a043411d808d164e484c2d980fd1669043635f8d050219005e00b82250abd005e1c8801706ee1a8c112860b286a40f434683bb18f2035c84590628723005c1bb824307220fb41ec84df15450aa64a4876b11d90896112801706ee01fc05f896513662c4404a89bb0552360c4ca4377944e))) (q (ReplayFast.packedGroup 6 0x28ea06cc0950c5a036402f818b032b0f444c240d980be03641a38cb681b3017c02989850b4e415c28c40958316017c0ca8095248619f4840409580be26140c5819505d6017c0c58985002e0ebc0298421004246bc0ca9451076a005400f8479081215041cd82910932101c2ac8519012a035c19a832f1ff209bc1ec83bf268102563088b57003e0e6c22880950c6e026c17091c9026e0ce406c85970bfa288c3ed8820812b1144839825104de0cb41818b39012a148408d854307bd025699e839b012a27dc7ce419580be2614210801f08f218cc316939b27320b840ca81eb0d620a3a0f5c6f520521fc20cac1990a8211146b693731001062e02f818b27c206548408683196a0cb4197821f01ae042c16641958316145c0c593e10736065400c805f15c209fc2eb83ef02fe0ec41d982150476125420181ea892b08ec34c86b10bc2243417083290c664e6c9cc8eb5264a45ac98e916c842b062c28493e100be2b840ca839b04fe05fc09d85d707de0ec401083bb0c220cd406b840304720a1414485c505c20b9c3198eb5264a4c7410a8eaf11e63a8c7f68fe929423daa10ac25b0c5206ec6d084d7042a1f743eb87d90e1e407c3ff8647092a2d942ba84c0892b1a9c24a44c183762d942bd85790a8a2e3410a449599b22d34373427f868e0cb4197824101f2125413f8681204e0b841378099080d12566f4862c89230244049863483cf4c9498c88912639062e02f81e7196e1a3483d8195002e267c34783030a22142c2ac8b3903161dbc254827f0776367c2cb886e878f173461543b98b4e1f9a1a3c68f0d1a09fe1dc8984848b0b5c18041e7832a017c4c28021003e079c65a823b0d1e1a0c346933707721464201823904fe4e940a541e7832a017c0f38ae10a32130c12284030772040c346830d865a0e2c197424580be2b8428c84c30736065400c81e7048a007c010823904860d1c1d980171c364cf41e3838b065e1a0c18684ff28f23aba20ec0d705990f1e34c934906520f1a1a3c407092a034c6208636848b079c00a801f0736065400c805f0d32169c00b933d15c2146426190571b7e09141dd8403061a2ce42ac83470652312c78783c7878e04dc8028e22868f184434c83350512035c5ff84d70a6e1f74437862b16ae1d1c43b41e783ce18b20f5ceeb0c6a19bc31741e7803e017c570851920e6130c35b83d2832b017c0ca8cb720f626141d7801508f201a40f58347080e323406984a315fa0a1c0f3875a868f0ebc23c86350802101a0f5c06920f642642038265191a07aa0cac19500be261401091af28a20d1c65a419580be26141d78053032a0cb41c7c32f04860e2e06b821f059b46a4511886f25e618aa0ddc2cd16950656341805f130a0ebc0298015032a15ac1c7838b080a323437b80d305120ca40dd438f88f214642b7908127310e2e0ca856b00be26141d7840700ce4e3495f8537148a49ba1a3c4791be60d1a0cac68300be26141d7805308f237cc0ca851921020d1e316868314750b3653a838f1585089e1cd825529223c7c7f88feb1fc63fcc2488ee0832b1a0c02f8479098210a204ac6a9068e0252068cbcd17862f2204ad32b0dcd017e068851700be145406840759da63a4c7ae8fb11f6600c456c4065a8aa0b2202fc55f01a20254068838b0abe019420e8cb506261a34344868f04760a941cd8141063a1bd46fd806907a2005c03a933d28d230f47b78fe51d4e00e402f40758c1a46bc166844307710196068855f047632d418982a507360e2c0a0831d002e01d499e806900ca30f43168f6f1d4e00ac02fc05f0e321bfc1138d4b03fe3e243108fa480cb03441cd855f0476005c65a8313071601d499e80690a16271413f8065050a1694a2982cd0dc251a49cc8eb50eb606541f98b7b16ae14942078fec8ab3005c5b6450397722f2a257d23917321ab4547438b8482351a147c5a7051d08e614482390509062e5768381139d0346453818b0a06144c2af823b01a236cc1c580432272018c1c88cb50d1e0e6c00b933d0a0a4fbc75790490b1a160c2c48a670a56109425745499f4e3ee47ba8fb506f23ec229ac80b0275093612689f2891f246c463891d1162339448f42a38bce24720c5ccd30315095e04d84b70c5d062e2818335065a2034068838b0d1a010c031855f10860a2414282f304d20a8c95e828905ce14648cc84070c2211fc0c5933d091e095c41586a91185062e1cd818b0a6a15240fa90250e01062e0fa88bd21f6062c2a4c5ed203114e600b933c8a6b0e6c0fa880f1e81140e669832d066a1434287850109ba4fbc2af85030a5b0beca2888b90501140e0fa839b0d121bd46fd8017267a14b47578fb91516140c45c8273058d140e00b90990c5a140a296c91d120e23e448f93130ede390a281c39916e9139e00b8926878f071c1e344d5a67a30f47dd42a3996a0c4c11d827f011a0a8ca37430d802e0c32267cfb907fa3eda262c09f0cdd12de04d808f0601093612685eb0bda30b2259d21f180d0ff61fe8214895f3b5c56e838312c5123e4c38383163511666248ba7179e4bcc61c411f8c26047a22ac403050d114655e8a951542317c553443980ce0a1a216d27f0a5510565348d3f0d6e0f4c3d043ab948a0eac2b1441187a2123c20343fd87fa10442f38bd3131510463348c0d0a8a2fd21fec3fd0bce) (q (ReplayFast.packedGroup 6 0x3a947a88f6d0f063c7a046cbdb037901d655c811d17ed017e48d891d0c2a247a00fc1751371006600c869900ea005c379839b0202007c422867d21024cf420d82791035007e08082430476006402f80750ee2007c29a839b002e144c570933d011a040c197898511b20f5c137839b267a0f5c2018195081207ac7d78c2b16da288c26683c10b2a2e7c56e89c3151e12bc25f41eb9df23bbc77d83c71df9040e03a8101048208ec046801f0032144c35e824300be2b8434c8017267a1284118821f0736035c194810304de09e4411865d0da618444c28459260207ac70184c71d764c742c985430dda215c40485590b6a16dc8038c2a83d71164980933d144648b45ab84d10fae407c9b486ec8207128420d84070fee2802046c05f003201d400b8513267a0404121823b0ee2007c29a839b011a0cbc84c826f07ae2362046c0750032017c29d8101048208c4194808d020606ac2c1818b899214aa081c4a127220904118853b222613242ad855d0fea02846488438811b017c34c801900ea0e6c080823b003e128407c808d272214ec00b8513267a040c13c841b17fe476a081ca490cb9023629d808d22260894635410180be006429d869900ea1dc43798335065a1a3c3448683062639cc63588451b2a420400f8101148208e40c5810303d606ac2c1852a83d7128429d91131baa100c29381948207005c1cd933d020615620c5c98500bd040e9f78403032a0e94214809f08f209a414882268203128434c86891ce603e429d93910202444c046855b0aba02843fa806705110406250939103d207bc4d19468811b14ec88985710b82375203ac07500320e6c00b862d0a261352002cf0f1e5a02f4002407580be261403a8cb500be0cb4080801f0032023465b8b590a6a005c99e936d073615cc34c810304de10142a4417587022b42090c91b118e244448f8e8b1161040e29d841b050e099404c848f1d5e07a42c78411260d026691b80990a79040613580958bbe4e6c12240758032007c02f853b00ea04040f681bd0fde01a40ba407580be261403a8db3002a0c54347801900be14eca34909905c24e6475a9143263a06540cc83d1251501d6a34909905c2450c0ca805f003202341948315003e04ec2018017267a0e6c2e288d91d5e06cc03a408d8de2023200fc5050033017c4c2801f003208ec2964019803e040c02f801915c2085404a410387aa040a04ac05f0032007c01082a1045a025400b92ef02420f448b5818b07363e9477182b11371048602f8019003e005c5708b6d073608b401082a1012a0e940908499145e197413c8273044e09fca0183ed040d04861cd8b6d03163f947d2812103d5025657087a128d20252116c05f0032007c00b8ae1267a4f8410acf4b21021a0c186418b831626ca103cb0d1635062e437861d170503669928890803f006400f805f0042079c06c818b0736014c7dd41eb978e0a3457240d181a244a45de418b80be007c00b933d27c200840f380d90315079e11d872e831743ec7c9949112ca1dd443740d9803e006402f85a707a207ac89e80d882430f04315405392ca21bc30989b2803f00841038215045a007c01082071116017c00c8215031614241d88ae100a6145c201823904ae087c090841d065d048634183290c463aa495781e7033204842948f2122d5062e00f80211116005c1cd933d187a3fdc0c5822d847608a6201823883172dfc0c58b6c842b007c01082071116017c570801928d232d4186420780be014c0ca832d196a2b841c741eb8b4e0e742ed41958d1e0ab2029c05f002e0e9400f802100320e6c18e83b7075e0ed4029820727c244f4284824d00d204ec2028195054a32d411d8db306061a0c06b86230db21b6c0f58215243206bc216809b04d2089c1488fbb051e0b34114800304590b363b4877321a21ccc67785f50c763f9a148c27f051e16c47ee93c31f0909fe7f285b11edd089e7fb8feb1eda4f0c7c34215a57e133a0cac3af00320edc103913d049a4e349f0860f00420a8400f850900ce017c029801507361a6420281950d9e14dc21182150d92380c113826f04f20ca417281c31d824a2a113c39b040e4f8401082a100be0ebc0298019076e44f42848699003e09340348405032a1b3c30782150d92380c181827f08464e348d482271fca3f7476e8fdf1fc63e8c7b2863b0b920abc4f34227a71a0084150801f02760e6c148828104d2026c2b782270b623d72148c3a504e63ee42d88f6f051f3d547b38c8f0f5909fe87d86291f2606ec2ca84a90d561bf43a8919b0c55093620384711aa2100431742158d9e38da103c05f075e014c1db8409002e008400c839b0d324cf495e80d9187a081c7f28ff7047630ac1268f6f216a16c461840d9875e014c1db80d8840f005c99e8c3d1bae1bd41cd82a116fe183c7d286e313ee14dc103886f0ebe2d5a0f5d0fb0c523e4c0dd859509521aac6cc8cca832b159c1cd819b271a065406b81eb042a0ff47f48fef1fc23fd476f85c90c7610dc5cb42159fee3fac7f88fe31dc211b48bf887283d743ec3148f930b2a07ac2f3896483d7447431541959d5220020c5c5e713650366a349199012b32dc28c40198736017c0c580950032036430287f10c9e0654a4140d980be261402f818b012a036431686b1011a1b641e8862d0a82113c4c284750b4e) (ReplayFast.packedGroup 6 0xf8ca1041eb8d161a3c8c6414da6de05340f5406da2a601b20f3c3190186079a10dca5d0bce296210acc852129081e2048c6283df0b0414241eb8a6612ec21641e784ce47ea0ecc049049d01ee1cf84fc809f01ec11e806307c6042402741b1803a0c5c12f92c68317427c030417b81021504670817b037d01f62a0807d22090626912907682f703145f3417581864b4a03ac08300e904ce45f8387115504be29d87808253006441e41278d4e390a07bc809078203da07ec6cf0976350207ac01723ee04840a580f507c203f207ac14b128e052c09086bf024e04bc37a860b002e0f9407a9433046e05d462a9219036206e409940f58296182c0908017106605ec1b480f502520bcc9c289bf21a904ce5188518825f052c946860b002e0bec7ab8b550436062c16e90b2824f14340a589470242052c3058133009a1b1c41f901f108e1c3c42087d90c5a14ec00b83bb07ca1414a19817518aa1b5492383ff0806163c2c08b5508fa0b9c44c8189025e07641c68126826704cc0904195813e1c4a093ce89032a40245c8812717ba32a45eb419581a2191459b418f8c3226020c5c8b9286608dc897834882eb1a542de86850dc505360ea90508297006451340fd8a7e0a4c07e8ee48267180c34a8c6b0d0a4de2090c01921c5041e0e880a082071b8c0e181ed0de903e604792c081331a4410e887880bf023c93a401f803e2a6c3558ab4803f1ab43578bf28033017c00f801906221a6435b836304ce0d648fd8135067a33ec099885280cb469c20340538a8235da00fc019003e0dbc358805f0622099c8fd9085018605649634019803e142400f836f27c2006404c805f0f1247b4a398d23020e08c407c898523c618b436c810300a6159c7ed83fd1fb1007e032801f00bd040e2a084c908422bcc98e932f035e4dd46c6407f8a8a306a00cc07f00320264a0f94730f1224bc794838a803f1e2400f40f98d6a1bc431140bf84de0d5a04cc07f1cde006203fc36300bd01960328789002d0196032892f002d019603f801702061aec04c80bf0622019434c855f28e603e419688530c0a12641e8948325aa1b447024103802e01948558099017e181424c81030de61acc24e91ff0fe211e43ce410382064f0205fc01700ca42ac00b80bf043e1074a3941038cca005a080d1f326fa14aa05fd41f002d026603f801706220194196821f010645044048965235211a44d94075955a17ac554406586c6005a02fc01906de005c00f80750486017c9bc868500c901d602f80990f2600641b780748133017c00c836f002e007ca2888b9051608ec5bd836d11b24cf45b68a8317062b445b186a906160e0c42d834112be184430e8b49031e2dd43e186b7066603e42ee4097a91a2d9204ad2230c3a4edc42b405f802e017c00c836f267a02543168c3d1bae01d4032c24316121a6430580bf128e50d411b83e50d1619fc90c832500c9025602f801906de005c176801e80bf00641b7801716fe017c00b801906de30f41cd933d0c5a0dbc5ba8b6d0bce3fda03ac017003d017e00c836f002e2e0c00c836f00ea025402f823b012e04040818559002e4cf498080990d1e0c0c341868d213251a451d82510c224e649cd875b092611ec37484d3263a215c42c83bb0fb2207c3bc8b7b261a0cfc5c58b911529026603a801906de4c0404a805f0476025c08081030ab214ec00b933d07360ccc06b81071456052c5bd859701321f5420f84c913960484204842311320b1c0d78077031602842a1826505ca18446ed414ba602005c99e8b7f0ab22dec654861510ae1f6440f930d1716332c59c4121a63a14bc2ad81af113236da081c23b03ce219c24b835304c2411c2ef410180320dbc04a805f04760db404b80750a31026614588b925ea216a04ac01906de005c0ba407580be08ec35b92a501320ccc04a807481331adc00c836d0d1e0c5484c83d328d101d602f823b0a0a140400c836d072201d413882751172292c1ba804307de27ec203407580320dbc37a86b7254a08ec1b685e10bbe1a2c9cc939b235e209c27f83f923920bcc73190ae80bf005c00c836f06da1a642ac807504f60e6c99e814d0836048404c805f0202143452b853f0dea0f6c983410186de0db413d93010836087c00b86990a3207ac08086110dd2215c42c88090ef2101c1dd85b71a6619b455c8d7517ed040613685de8133048400c836f002e4cf403a827b0736106c136824106560db428090730bbe4e649cd85050dea07dc04c840708ea12943f8844b204102661f7844d0fe101d600c836f002e0db41cd933d024201d4130827104ea09940a58099066604040ca851882030ccc18a868f08361a6429d81eb28d2101c9cc939b0eb63ad498e8801008e45ac2088b8e8133005c99e839b0836066c34c83270216107c9f78519013215cc29d81eb080e0f4430786e30b1e04040818b7f0c8218ec7d641eb8b0e125c307414b80320db435b809506661a3c18a814b28d1025600c836d020e03e420a841e80eb00641b7814d0242005c99e855906da4264199809501ae041c07c8a2b050634fc02b840300be4c042ef861120621ba410e8075083e10241dc414d802e2e0a03ac85710b2207c3a6930d00ea0532090c01906de139a02fc05f02424c0448f4195953e295a0bacad10706257a081cf691d423c743c18f4e8203))))) (q (q (q (ReplayFast.packedGroup 6 0xe9c7ba87030d9a0f241e680c1085e16bc2d884251026492c7bd411982323de211acf751e56090c6d48dab09c613d427d93a905e1083e02b81db06da090c7bc81491dda35ec06181410272138c00c83391eee04660168ab11271012602b81db06da090c01181491dda35ec0618141039a046476694ab26de13d42718bdb1ef2030c01382351ef6012419c8f77255210d472f404989c61aec7bc8da91b560cb4107804910f633f40948f77054a3c9c49c4235a6de13d45ed86bb018636a46d58e031cee0cb49b784e301860ce47bb8177a2e224e2011c05703b60db40a48eed1af6030c0a0805f1b5236ac34786830d1a008c766802706520cdc1a8831706220ce47bb8f79048608d40bb8f2b205e2a240e6936f268e066c1d58d8b09c60a6c73b8f7d072629920bbc19f02ed08d604d864d226e138c8b1893882ef05dc7ba80271efe08d414d8185830a3dc214dc29b054a4a0a194c0231d9a015c0ed836d02923bb46bd80c302820d7c4148bdb27de026c79584e31ef2090c0cf823484bb006408a42359e563dd410c8f770096137c08a83291ea61dfc86d8f7084330e9ca3583f480471a34341805703b60db40a48eed1af6030c0a08da91b56010c11a81d3039a3cac12e93ef00461404215402384863de42718f750086066c178821900460e946b0429d85760a72178cf791ee224d4866425d839a3cac0e98f750136010c7bf80c3066e0c5c1888a2d021e0e940cd836f1ee20bc40c2c37b04ba0dec0c283970eae4ed21b7d183053508d6021868d0d060db46bd81411b5236ac1af864d06a208d427183a505e33de41218d60856f118493e41a9886e4bc4439418988be3de2054c0611d1d028e1c58f78812711747bd405f831202a47be8f7901463b3402f80ad01563dcc79d80931eee10dc0198f810c8232ec3e887cf22c6364c8ce908d05e2138c28d85708127100c02fc0a31d9a3de40c48e8f00be06a404980911e7622247b982b720ed0bae271908c856f1c648ce82b7259106a60c480a31d9a02a47be84371eee024c0488f7900be3cec444845480bf3b34747802701523df422f81db05d60e2c1b687270ec21f1c3e881a91eee017c242945f085e10cc7958e0f1ef5017e0548f7d0ae6017c28d82f108663dec293837485e3023c2a8807110d20dba0d4c1a91295028e0c480a3014a3a3c1b68061014e3dcc38f879107020bc21c5c4e309f22d447854381814e3dcc054838d1ef90db679d836d1d1d0c96231832483130e047bc808f0122024c0548f7d1efe15d479d88831d9a0e3c7bd839d011e024404980a91efa15d479d88831d9a02c47b9838b011e024404980a91efa15d479d88831d9a02ac747818925910e3e0548f7d0aea3cec0588f73011e024404988831d9a02ac7478461075a10cc1c791850e4e1c8c8b187672552151420b438f81220e2e15282b505563d4c58c8f7087033dfc7bc838b1d9a0e3c79d80ab07620e047bd43b181563a3c01380a91efa11843d4839d81523df4049842f086e499c7bb438f81523df42309233226e0bac74780ad071a3dca175c05703b602a47be808f1b5236ac8b19131242a05046bd814906be3bb4061865109c61aec27a908d06ce3ddc1d284df1cee0baa1c5c38b1efd0e363208f808717029c7b980a91efa11841c587531f010e2e0548f7d12e61f321c1c89524290e06747802701523df4230905886df3bb41c18f7a815f058478540a9815202bc7668e8f06de0e0490a43838336067c79580c51f290e067bc871d0e0a1c5c877836f01663cec0548ecd21ee11941218f7b0afe0e0427184f91e1649a42b58f2a870315fc24d837592fa3caa1b7c0af1d1e02a4766802701663cec04781411af60524776865109f2090c89d436d828235ec0a484f90dd63bb21b1c4f91e150d7e79d8e8f1af605244138eec86a733dc67a86e281ab412457d8ec102fa0352172c2e511ad0d260ee88d2846b28b41af400590960012085c53f021608d2124cfd904923c6a1a3c01711510d062a587df21290cfe29385e4867b0ea421a8af51b0e01c219cc4df17cd0cd664a83ff2519086e10d8a5086670064116432f86d2005a193c6bf01060dc2001c46d0ba229bc819800b00062a5a192c63b090d0c7628d8566862b008c516930e8627013492d42fd85fa016a186c67f0d1a4e1c9c140659cd6168c032430b88ca44da176c5e707950bae4cb8be68387070c0df80c527f907764ac81dd16b90b964ae81dd16c10b36026801704ce4a8c345853f1c5e13841dd85931bdd0b1e74b8e9b0a3e3a1a148c29107d62fba10ac20d0032093a0d0c4a90d4a152c84a82152606215c42c885d0fb21df43b18ccb09de15e401b81a107e21d0a160c54b095210f2158c45d08621212156d10925220a94217938c854343bc86884ed08d624b47c6429397b6142c3f7429187d612ca147d3250922444431a4241838609040e0428d814205f40e484fc84ff11bc2368fc684cb3a342d88e9484af05247a3424d863241aa007c403001d07ae34081ea84873de42358f7e80f7258403d4241838a3822112c6bb044908b61169181140903fe07f869082f705ec2a6423d8aee33045e2423b8c3230ca103c3db0a9a2a1c23f82068463332c83a9248845b0dfc50c42278ca240520f3c2670032079c68f93fd0509089618c9396843b0eb457841098212) (q (ReplayFast.packedGroup 6 0x6cc776803f1d1e05144188f0a8083002c7be80211e76050402f89d9007e3a3c0058f7d20163ddc0108f3b038a072c0e38f2b1efe3c2c0a28eed13da10bc21f8f7b0752119c43a8af4807f0834005c00b00423cec0a0805f007e07c400580211e7605040e481c706ae144c2868019068e044c776403f8016008479d814103e9002e00580211e7606cc776803f1d1e00a492e8f78807f002c0108f3b03663bb40d68f2b017606dc0cd8f7908be36a46d5803b007e3c2c2018f771f0201042b985830b1e3dfc37184ed211a15548b1851f0fa23dec3a9844519d23dca020c1411ef2017c00580211e7606cc776803f1e16100c7bb83a7007606b4795845f0176003401b8f81036e066c0fb932103923dfc7ba84ed211a1ee43de90dd0e061b3482f8d15030624fc82183cb0b320c3c87a851d04120cec338403f80423cec0e3800b028206dc7bc845f00be36a46d589f1080614142c78f771f0204f437183a70106078c10782c317fe0912011cf7925520fec7bd89d30731002e76680211e7601040e28f2b03963dfc7bc829b00463c2c27682911ef6002c7bb8e8f028a3bb426f804b017a07247ba803f03fe02740a08da91b563e0411280c9033606d48668bff096e0ae47b840c982220e4406492928537002c14bc4031eed0a462199034844b3e0c1cc863b0e5501060058f77007e008c0208f0b00423cec0a0805f1b5236ac2018e8f028a3bb46888f7503e238243cf819b036a160c2c78f2b0dc63dfc05e8461219a3dc416882bd053d010686383568047010411280231d1d08960a080211e76071c9b7815300be2072011c0211e7601047668141007e071c0ff813d00be3e0404180231ef60b741cc85df16ea144c74140238866008a020cecd00423cec020803f03fe008479d81c70282209c776802f17b63cac0d18137016e00746888f75219a3dc4168829a8083138c01f800b1eee3b340108f3b02821aec11282911dda00bc14b819b1f02020c17888871d06141c7bc8041254a50fc5ba8f7b08f20e62178cecd00163ddc01f8291052e066c776802f044a138c0108f3b038e05043e5831700833e0402f8f79287e3dec63e80411d1e0d141cc82dd85ae11e40be429780423cec0e3814100be07c2148c00b1eee050411ac019042b030c19c4213a31e01c201fc00b08aa3dda011c02700ba1c648ce80710f52066c2b981f280173b340058e8f086e47ac38c919d10e60e24964400b9d9a10dc0198023002200fc7a98f810b62084c7b98d550eda1c9c0058ee684273de421b803300423cec1d3916707960e643d78d0121a23dfc84684ed09c601ce16d8f0a80473e040118ecd04f23d4c21b80730f66410c1d38f7880e710dc019872710e60e2403941ff88c611847c18d011efd008e7c080191d9a10dc0108f3b0282017c7b982810c82008c79581c50312121c3e7919d133221ca011c641086e008479d814100be008c12c8f25091a121c7bd8f830ae6116c23082971efe3dd43aa837705ba066c3ac8f70804710dc01987d10f9e1ecc8ce887300e6066c0d182a505563bb47b88113042a132c2d683ce804305040108e8f00463c2c0a18eed080600f42028f791eee3df41d3845f00323e040878f2b017a084c766819f086e06a44398049133a07fc2ba872d0a423dcc39882588427008c785814102863bb40108e8f007a100c7bb84051efa3de41d38019021e3cac05e845f001a083c0ffc0211d1e100c7bb84051efa3de41d38f8108be09e47a9904322a21eba006cf8100be10bc04382a5041e09e46a2800d1ea63dc41e083c303fe25ba006c2791a8a3d4c7b880390b6207fc006420f841e3e02087c0c5021e04540cd81af09963b34024c437193d008e7c08141004600847478049041b10147be4049a6de138c0e6840318b63de47bb8f7f048642342ba91630fa21d4c3d384851ee618ec2188f8304263dea011c0211d1e050479580231dda067405d84031eee10147be8f811ef20e9c1068f7f009204e2106cf7908be017c0ea8bd50106078c43e8ecb1eea43347b841e39ef23e0c1cc8cef0c7617ca09cc1391ef210147be845f1f02033c00e84031eee3cac77680bb033a076c7bf857503523b340f18f7527da0d54106820f9ee61904156420d9f0200642018f771dda09e47a985b1041a2a2c8098b0911410836a1081bd0db614ec311851883c740ec8668f731ee20616168829c8273100c7bb8f2b1dda02ec0ce81db1b5236ac91d8f7f080a3df47c08f79048615d40d48ecd0076012409c813b03a607ac7ba903b219a3dcc7b88279057646d46a28f5311ea12dc9b185410b62444c1484049833a138c84687bd0e0a078a011c0211d1e0504061801927fa008c28094a680473dfc061814100423a3c00c93fd0a0204ec287850d1f0210140418f7d0aea2d8a010c02300ae076c1b68f7f02923bb46bd80c302823de40248f2b041e008408c84cb09be41447bb802d074e0064087877b00863b340cf833d193e10dc7bd842f206e3df208cc0190225008600c81d30336027404d8f2b1efe030c0ed83391eee00b411a813b066e24041ac93630d361ad4010917d25a214647668d6d03f20cf42128f7a80433cac1218f7f03b613740df84cb0336074c7ba809b1ef2015c08c84e5030a0dbc1d3802d03a602748b883f70042030638c805c804308347a981fb0042) (ReplayFast.packedGroup 6 0x1c5c0178f0b054204fc7bf402f81960b6a011c3af00423bb4005805f0046110402380850336100c747802900b61c64492802f07de132c28880f3017202ec785936f1e5500be02f844122d608dc00d802f008e017c220808508ee114c923402f8882499a004c0f11d1e00240108eed015e02ec7958f7d005e002c4a29215085e10cc8988f7b075e0cfc7bf8461226d02be0788e8f00423bb4017806b00160bf4057905481e3100c004cf7d1eee21cc393873f22c6002c4a58e8f00423bb40178009099a01240788f7910e61c9c3d991630e4610dc08883a7211a065c1e586250d5608842f38309198d01260108eed017202ec7858f2b02c24dbc1758f78801321cc393873f005e012400480f28223117c21b821280473de4023844100be38ec8b583af09c60084776800b08060ffc2808e8f1efa3e041f7802908be08dc02d801b0e2e434408880231e1613e4229411789c6002c20183ff1ef23a3c7be92150e2e044478584f912e63dfa088c00b1c4a417c01081231dd903260108eed1e56068c74780bb0016017c7bb894b1efa11c42c684a51ef20e9c90a8f810e2e43440448cef1f06060c32586530c9e146c32f40af8e3224941c280f081531bbc6d14093822e02a47bc80211dda002c05787170e3a1c14049819b034a3b348f885271efe0a845448f0a815f00849268eec81530084776800b080a3a3c014880500423bb4795819d0127002c0ef404b89c613b4021936f1e15010e27680ae806749c484f82b08043008428680330a2a0462019c0210ae6002c0cd804b1d9a010c0d981af1e763cac0498f7701523df40f08761226249c474780331ef23c2c1d3845f017a0322054c0931eee012c76681b31e7600840cd857300161014747802d1d09024e0258ecd03663cec0cd80210ae6002c0f087612262100c0544065885e11040498484809700840cd857300963a3c0328f3b00160e0a032c04b004216347be806503124542032ce8f00161c5c90a404b852e066c0108573009610147be8f7908be06a2025c19b0ae6002c747894b1efa16341c18f3a8067143401e40218016012c0888f7702aa00840cd8065085e10fc7668033128a045e2028e8e80cb3e04025815508e2017c25280651d9a00840cd81111eee002c7bc83a7080a3a3c90a90550e2e0a948688cef1f06194c7b982b505563d4c9b68f7080cb012c0aa847102223ddc6d48dab0086112422586e31f02193c7c189bd1ef100860aa804b00be008421f89dc804300840328e8f00d20462032cecd00ae012c0aa84710222008402f8117003a00440628f2b095a0064143811302ce1294032947082cf002c90a8719233a04447bb8033085e01c40cf81671e75045e01084ad0032045a0aacf7b00963de423284051d1e04447bb800b029b43dc938411187fe012a087c00b031500f6061803d02aa0972025cf79009605a47be845f014744dc045ce8f0016424a025cf7d0042002c02f804b1e7604447bb808b1d1e00f47bc8f8100320e9c08993fd021e066c0618f2b1e16028c7bf814d09c6146435f81e310fa3dd4991825a829b3ac484640c9801607840d487651d9a1cc40068484814715d415090c48117032400581111eee49c439087310e3a1c1438b808921de015c79d802101ae017c6d5819b12963b340d781b91e5607842ba8f7f01461bac28c8f0b00b249a4a0c808b11da4f9483841119e76032408882351e1504467bc84031d1e002c5a884e309da3dfc3c785670a36066c010800b0eae506479580c503a2420c5f3936504b63dd2064c0210231012e7be80210016017c0648f770096100c7478f79029a40e4088904b1efe02dc78584ed09ee3e320a6cf7d1d1e3de4005819b036606ac7668f2b004e485438b8719011246740388489085e3dec1d786610aca0ce410a80b71e160a840c194171efd032601080c91d1e3de47c08019074e117c089819b03663b34019843710e6084c0f88727032e1ecc17640c983ea002c0cd81b312963b32045c00b1d1e49c438b871d0e0a0784240915080b3266c64b404191ba238c2f488de8043132c0208f7d09be3ddc2808059085e008474784dd1f023de428881f1032e0e64005850f036a06dc0458479211a053406441f1874e1ee48b187030fa2410c7a982791ee6190465d41b7835a243c48841b58c1208444a3923e835b17a41514021801600b4010927080b3016400585110a02233202cc0411efa0164005850f0a22238c0268f8080b3137c7bb84e31ef20e9c22f850f0a22002c02f84371d9a27b402189dd010e3cec0cd81af01f63cac02c8e8f001a083c7c0824b017a09e47858f5327de16c4041891080b3002c0168058808306b426c84dd0a221404064804118990536005814d1e1613b47bf83951eea0d5c12d41ad80163e0428785010a22102402689071236247c47c850f08fe152c1a0922f0c22177c5ba40c98016159c4798f7e8083311c9ba403f809a2dd2010cf790e321c0c1e4400b80823b3401f8e8f00163df40108f3b0282017c2c680c903e640e40e38f7f1e160ffc7bc82431eee13b410c40c98336008479d800b1efa16340208ecd007e3a3c0138da91b5603240da83ff1eee195483b8f81050e3de438b8719074e43448ce8cef00e23e0c21783e88193008479d803f1d1e3bb40a28f0b001620c47be404180163df40108f3b0082))) (q (ReplayFast.packedGroup 6 0x85201ac8570b8e2162019cabb0bce2aba017c69f006a1752011ca4d0435008600493d501bd00368038fb88017024416b944a8013012c0178f79001a3dec0108eed00164aa43e087210012468474740098066066c0048ecd00463cec01d81ed001a3dec0178f7925521ee44928f7d0a0a100c0438f80807700347bd802f1ef24aa43e0872100463cec02080211dda002c8d089f11d1d00ce01780411ef2008c79d800d1ef60084776800b0066413c74780291a5100ce0118f3b0082071c02f857320b600ec7be800d1ef63de423280331d1d00ee0118f3b0b1a008c79d8041038e017c0af81f28067008c79d800d1ef60084776800b005200cc02d8f770e421cc4242842f08663b44766402f805e138c0118f3b0082008402f82db02be033c06680d4805f138c0118f3b0082071c0068f7b00423bb4005819b00863a3c014815f007600bc79580650b063dfc28f938080cb008c79d805f03ed010e27180231e7601040e3800d1b5236ac0ad813d26de07ac79589f10a2614c40118f3b001a3dec00585831efe3e0428f808311fd01067bc80231e76017c7858041008613b47bf81cb02de449a021cf0b001a3dec7bc92a900423bb400587bd20be048a020cf79001a3dec0108eed00163a3c0148d291d1e01047858f7909c613b47bf80231e76160c0e580211dda00a40068f7b1ef20eb4232800b00863df402d87170e4243443b38731282621a420c84870c26146c9628f828087008c79d858303964dd2020c0211dda3c2c05c800d1ef63de423280231e76002c0208f7d00863ddc2028e8f015e3dfc0e585850092138c9ba4049806e2a4449c404380820ffc7be4041801a3dec21880491eed008e7bc802300823dda011c00d1ef60eb4011804b1efa15d4233800b086200cc2428e8f0fa2010c8b183668083012c0208ecd00463df42ba800b00be100c04587610fa201940f0404b801a3dec0108eed00160ffc7bb8037080a3a3c7bc805b22620c2a021c4e30046150c010804b09da010c07940658336019471d402380463dfa020c0211dda069400440239ef200347bd80211dda0124020802309c613e495481391e1501060108eed00923ddc01b800d1ef63de41d68465001615cc2bf85130a2a3df421884850fa2458c3d98f81032e0f2c2e285ad035a269c0204049801a3dec7bc84650806028a011c00d1ef63de4232800b1eee008c202804880473ddc0068f7b1efa10c47bc8f81080e008c79581d1010a32ec3e887cf22c6364c0cb861b0732146c962408580be190431d8f73202e3e0a011c00d1ef63df421880211dda00dc1d684650016017c05d819d00123b340428259064a008c7b98f831ea60b5c43e93cd1eea1ebc86686251ee207ec14e4085833a1f4c38281de804700347bd825904f23dca008cc590acd00360088ecd001a3cec0108eed034a024c00440119ef2003479d8011087e3df40108eed00463ddc01b800b08be021479580bb033a4544692873b0eae1eea042c085002210fc7be845f088a110c0058da91b561b8c2c0849b09c613e48928f0a810b004421f8f7d00463ddc22f800d1e7610bc0108eed00163dfc078857503c212140ce87d1021e3cac8b18e8f00964232008c00d1e76008c7bb80211dda002c02f80c91efa044404e845b08ee11e47bc8f7f01e23e0c2ba81e10336067454580851e563a3c0089271153a043c0c987170f4e146c3f986190aad04460648f7d001a3cec0118f7700423bb4088811709c613e47bc8f0b08be24e409cd06126e1045e7bc8111001a008408b8e8f151604e42be81bd0a4e4afa09cc1171d1e2a2c088800d0042126c0de85370851045e0648f7d08be008c7bb83a70222150c0068f3b00423bb401b8409001649c454e871721a2022484686ab022e15cc24d8f2b0176067439e8183081a189480684b1060e16748374117801603247be845f0222003479d80211dda045c79585270851045e0ce88708223003479d80c91efa0084776800b1efe15d47cc80f19ef21d74078800b00463ddc3b0913124e23a3c8b18f7f001a3cec010908d0096010c15080f382723c2a064c00d01263cea006c0211dda008c7bb803700be36a46d580c91d9a0034238843f0b1a12947bc84051f0204447c180f32901044621f84710c9e192c9e891bb084d03ce747800b152100367be800d1ef101ce22f9136801b117c00580231eee0034024c14d1d1d00ee0108eed016e02e4039400d81923b340118f771ef23e041d3845f001a07c402483f7073200ec877820f0016017c16e8d011e163e347bf403b874e008477680370f5e1f341e585e7197500360648ecd00763de422f80231eee0e9c010800d1dd9021e02f803b00423bb47bb8037001642340f8842f010a3b3c043819b1e56251c05d88f7078203ca078c4e300463ddc868908d1ef100362178ecf1e5602ec00640c980463ddc0108eed0192138c078816f1ef210147be8009086e423422f819b0346458c79587d11a1a189a078c0c900d63a3c27180231eee0084776800b1ef20bf438b90d121de24e4121812306c5032601080231dda03c479581a3001210147478f77006e002c4a2842f019103c60118f7700423bb4005802f1e1602e409f8f7f1ef2090c057cf8d09da1d2c3e0893880470084776800b00463b3408b8f7907fe00240d281a31e763cac2018e8f05fa) (q (ReplayFast.packedGroup 6 0x1a4c07b40ad8d26005c1f940a7823e344a045c14704fa321a018c18f002e06e40fd84b701161714271867703fe082418080ad014e223c138826b1c2a31b46558d891c1a00c41a242098cee19cc04f800a83ff12dc33b8673016a061c9af830083f7063c0fd81ff03a6075c80841ff85e60e820fdc1fb011619dc138888e83f7063c0f8ce0703c31a4c29c418fa382022a097c6730cf61a4c16a82d706b24cf461e8e34825b1a4c3168c3d1cf1047e63681471abd022e349808b01ef1a6411640a39c3a078c13e80a281a709c470e40d18d3246ca045c69701a61a5434c804d0c5a39e4068808b24560b446ce811f025a005c19b815b1c3a2104404881f1a2e04bc50a822304e209f46e28c871d021ddc8ce92c901ee32fa097c59505161b7c36e86990c3a184c3008de314be2e9420483bb0446115c15d89f4825b07c430e8613186d047e026862d1cf21a54096811f184d04b602682d105161a5c3168e7901a20b9c36f86dd002e056c4208809103e2dc46f1944f16160eec0c7840908ae03de15d885e8117034c34b804d0c5a39e406882e70d2a1a646f0812d011628546138c3f18760e1434e90d91a5e2794420847f01ee0e1c5ca897910ce091c2a6408b8d2a022c08fc11f1851022e34b80d1009a1a6400b815b1082211c404870f289e063c0f0812f011646ca0f0c04d0bee005c0ad8841101216d410f8de30776207c17c917b070a26320c7cb9b06262e5a097d1bd070e094a096c04d0d2e1b7c34a867b0dae1b7434c812f0c3a166c3098c3714be005c70e815b1082202440f83851bc6513c66789f507762e9410f82f904e204b470987ed06a504be0268de10d2a1a6450a81f1002e056c420880901ee0e1c0c781fb03c207fc6ff812e83ff2e7430c8ba083f7005c0268699142a0e1419b8de105a6462c6e241e1814207840538cbe831f1a6450a8387031e2914097418f831e25fa0f0c0a10e6e02d464388031cd2009c2348463042504be34a81f1025e12ac0f041f1847630ba0f0c699142a1a7c02680170b2a056c41f86fb063e40b2097cc130c32303a069c0d3025e1a4c13e8e1d026b3834004803f8b9a00fa069c12f0ce619ec349850b03c22dd402081f1043e0a1441c80d3190e00ac0fd809d026a349c1b08147110e35e20fdcc870fea116c89d40d38a1604bc34981e116ea07c410f82851072034c630802b09c619ec33c8db528f62a946dc84790fea158499640d38a1604bc34981e116ea07c410f828510720bec2e685cb03f604d43fa871518ee00ac72b8e4f01a652d472541fb8d2607845ba85cb0b9a04bc28582ff03e2087c14288390ce619ec1b08e5710fa40420f8c1e303e209dc0f9cd7d0b9a36420f8c00903db173470641e183c201340f1cd9d04ee38720f0c50b025e087c14288390106371419b80a38146321a0dcc2fb026f1a643499210825f142c138827305a61b7c36b86970dba1a6463681b904d2004c00e811501c204840978d13028a0102097c6df026e2f6c7fc809d025d06e613882fb04e61a4c636826b1b1200ac70e82ff05a6138c0418b75037204d470685c91c42034c3ad8e15043a38420dcc0410cf631bc6898147137e357a071c0e3046106de00c913e836b006414c41ad810645cc4308298835716542cd8c3080ab01545c84007a1720764003417da64a05f20d4c46117c500be30c85e70b2a0cdc0ad802f23ce211c74087450e1e467c73d807324b10246048814a834b11ec1ca41a396de27ac59d41a19b461b64724419fa2d20064506419d833a11bc2308ffe833b3ff42319002832f065c15782b51b99065e6c082ab1b09064e9698112831b071c698418b866e03320c4c8b7065621420b7c19b0241032e06581cd1be20e8a0b4cfd70b9a3f1a083c473020d059e2e6845f1119057e1ae82df06b5056e04186c682b303a4597415581c641920a6cac306fe0064505413f803245ca09cc01913f9045e00c9088822333b466b863f19f1043e30c82c081fb3d0c7a485b11e6d03d68b78a0e81e738fc02040bf84f602fa072c6db15d5038666d8cdd0dc5036e2a58bc50c3208f442b848310123c0c0d0400f801e2db403acb750bce2dfa007c0f10032008c07480f30a02023400780db031a17b403a40db9176278428088bb0032008c18280f1011a020c1f38c29019a020c82686c5107e1e5c1a185cd1e25023606d85ed011a063206dc0db00ea04745f440db8bd217ac03a808d823a0c6a007c0d701e2006401180e901e6020c070822f011a003c00c83271e01003e0788019004603a407980e501b6038406b81430a1a010c11781db0106023428083e7003203c407a837d001e17a42f5807518320c6c60286c525da41a2007c083011a14fc07880fd1c7e3c440318405001e3c4c78a81fb074e117c41b40fd80320c9a07ac1db08060c9c71f408d8a7e0232079c503176e2eea078c1b7122a242c2f68b7481bf28540268d7e81ab00640e140cf8e820d32066c01906e103263a892e8803f0f9c00f40bba3d222bc34490b10da642fc90c867d272902be34b80fc814700ac3da8e80812708fc75980f4812308fc37782fb0669022e8918644810f0da470e405f802e2dd202dc0830046016c02f8b74810b342456f40659162263c07489c680bf03a40db405b81062eea025c10d1251010e287833280830064832403b82b2) (ReplayFast.packedGroup 6 0x1be0058e0123fa0ba40928de0806300c463a803918b9017e1118a188067000c0058c871c023674729802b006621fc2c2840100ba10bc2238719197e46746aa4033990e00ac0058e010dbe1a5436b86970dba35e401984651cc2510c1d7843b197e1e6c0b28352806744ec643400387fe000a00fd47b28fd000e001806f065e007a001c06f003e0da4044805f00ea050400186950cee19cc349869902c605c42f0802312da2dd40768033011642f2019c6950d2600ca044c26d003d017e00f826d00de007c0b1806f0006017c0a08db118c2341c6d680610e2e43441988db5054252046e089191b91017e03a806f000619dc339805f0bc2314c01481410d26346c2e689a116ea01b4101870c80bf19dc33985e100ea01bc001801f0d2a1a4c34c802312da0da40b8805f01da03bc2e68c77282a35aa03ac01f04da01bc03a80888117018438e870503be33fc9668d52811305040b58163189e334466f92cd198501d6037801f00ea05ac6274075803e01d4136806f011224640b58ce719a23e4467c408980de007c001826d02d6339c66887a519e101d603a801e80df007c33b8673255a007c00180890d261a5c136808b01062dd404388b7018601ba045c839003d022634a869300ea003a043cce70b9a3342037c0830cee19cc33d869304da17841b08b7528f611d442a4003803e1b7c36b86dd190e3914729802d074e01bc1a980031a4e058c13680c11ca61b7c34b86991b8a3e4473c80871bc220ec7918337016e104c5ed92d30241021e0c68d79010b0524020406f8d2a1a5c34c826d02d606240898dc5116e0a940cd805d016e1c64791919d1bc201bc15f8cbe8007394c03a800304da3712001c14523421c5c1508e7121de02e40018a6d1cf2246471840758cee19cc956401f803e0ffc705406d9322017200fc01f18da388470e91eb0e2e4344a408e0c803f002c143847505c201d400f806d0c61007e65085050a2a163400f804080eb082c00586950d3201d41278ec703b200946f38c6d1956374415591cd010901d600586dd235e0b2a036c5c518da3834708802d15b100c6016802b1b1d007e044806c80270524832400b824201d413e827100263184005801f013e021c33b86730bc21a4c34c8c770b9a0c9c5ba4013803e002c03a827d013e021c13b827100621b7c34b86990026353c6a980a301164b4c0df801d00561a4c0668337107606146ab408b80621a4c34b8519011633fc34c917d005607f40cd86df0dae1b7406281af067232640fc8d6720ee16c473387170e3235bc86f919d067e080403785911ac60a9405a84a113a9028e36f8cc9037a05149b78cfe8027007c005809f00621b7c0a38149002606f49b78cc28027007c0058075013e051c0cd827704e200c434b86990116340c015928f0e32467405180c5035e0454649801300de0a94a44926b1a15028e68386df0ce619ec34986970d324b4c0df801d019a0cdc1b0883b05aa0a74685408b8dbe1a5c34c936f02e9021e01886df0dae1a5c36e86991af2321c04581491a4e0d4c9b78086813f1a64832407f810620e203ac00b003e01d403f8041011331b46af86df0dae1a5c36e8699014e05240e680e1010f030c0c9407f8d26387401886950cee19cc34b827304f200246c48e0d0b9a17845ba8b4300fe242c47489170b624ec203fc6df0d2a1a4c5ba8b430106048409884031a26382c08e85b1155101d6349801f1c3a002c018807500fe01b4139813480ff007c02040758016007c018807500da010203ac6770ce609cc2f0406d9abe1b7c36b86dd18da029c0a4865101c1002e33b8673016201b470e8075009a002c03f85c51c1a1784905826b04e611e46c48c6d2942384203fc0b100da007c34980751c3a0134005845b013e2dd40f6800904d609cc6c48c6d00fe36bc0fb8e150ae64a3c84f808680ff00c436f86950dae1a4c34b86dd0d32008c00780e114c6299c0a98113195634dc689819b017a41dc38b80890301002e33b86730fea028468c800b025d01d601886df0ce619ec33c81c90396071c0e2835b1c3214ac09081e9015901b600f869304e2033403680b10ce619ec704935d02fa07241b0406d84e219dc33985e10d2601d45ba801f04e201b40f48573019a0cdc13e827700fe163406981f3014631842e68c7681474a3c38b872121be1cc405140d39b7a173472540a3810e116c23187f520823a046e440878d262dd434a848b0bce2db203fc1e3190e04b401586390fea0bdc6d7845b093e39a203ac01f04e21a4c06683370106028c6e2406d8d26033405886730cf605744e48360803f007c00b804d010d007e08086d70dba007c23c84710cb2482c036812c803f0404349801f0e2a11ec9058b7500da39e472985d101a63712036c6950d2601b45b6401f806201a40808515013a027c36f86770ce61a4c33c8529031e101c1dd801f0bc20fcc095401f8d2600c434c801f05f6484200fc6950d262dd40d58697175e067c00f807f00da39946cd8b3880db1a4c03a401f8d262dd434a86991ce2047c011896d003e367c5bf832100da2db20c7c0310d2636bc0c3920b07e630f473a41018a2a040444c8699144d04ae1388e18823f0da470c410180621b7c339867b0d2619e404d811f06d204ac70e835b0106075c08083f31c3101fe34a869300fe2fb208fc01701ef)))) (q (q (ReplayFast.packedGroup 6 0x1a4001c0130046000c00586d70dba293c48484730056196a009c6770ce600b42f086930026389c6d6803f1c61004e33d80130ce600b401184f906c20782009c67b0066000c00984a1004600b4339937503aa0d840f0803118e100ce01180030026128400586d70dba069432d402d8046000c0098473094612840168c7700660744083856b20a64dd42b682e118f63194271851b19161e8c95440338006004c251800b0dae1b7402480330eb6196a019c02d18ae002c6348003004619cc33d86d70dba075c0ea8c7103c20d6c12f826d0cb646bc0198c5c809300b463b80030026128401184730dbe19e463d801108ca0eb427183f522c60c2a019caf918c900b601680130062000c00984a3004611cc00586d70dba142c32d802b107207c2018c0030942008c23986930d2e4dd42b39155072a074428d81e11ac634ec5fc8cdf1d5605ac0f8402d8006004c251802308e6002c339867b0dae1b74131865b005602840ea93950046072c0e881d5066e0ffc01880f70106349c6a485e31af100ae17185a8804700ac0118013000618e400583ff005a37f40248e40805b002c1ff86390d261a5c0198eab09c6017c6f68df1005a0e9c23582ee80bf017c235920880bf38e4024c117183900ce1ff86390282058c0b580330e360182019c00b1bda37c46878cd708d613b4024402b800638640058de70c72383423590908047320c0118c530026000c349869700563aac0a083ff18ee31d4276846b12721ef482f812300e500ae80880239906004c00186930d2e008c75584e318ee11ac1ff817718e9008e0b18c6c8027000c0058a4e8007027c0018369028201bc0198017026e0a94030871f0f220ba2001c0d1000601bc019802b00461a6402f8641002635e202fc0851ae5008e015809f01a2000c037803300461a5c34c805f00da35cc6768d1f0186348403bc147008101b636f86950dae1a5c36e86990c8218fc6bc83531b8a39e40898d1f0312300c06180771a4e3a440a382b71c6221f4738405f8016008c141402b813e01bc019802300061a4c34b869900be36f40158ced0226022c0cd81b31b2e168465c402b8056000c02f86950d26003c734402b8006008c02f8dbd013e01bc2e2802b011601b4676408b8d2a1a5c34c81130312066c0d982a5011632e202fc0230cee19cc2f0805e80db1a4c014818b00d9017e01980d10c7e190404f806f00461b7c36b86970dba1a646e28e7901461c5c83b805d197e00a402f83528147028c4b98e708147437c23d8839066e42a483c8de0813f002c01182868117009c3e44073a41a313a037c06f01a101c60fe86970d320c8c50e906501ba432a037c033000631fc3208c8680bf06cc08940338006002c6fc8c690066017c6f3816b0081017e0058cd7000637e4634805f0242002c634800b1bce066c01481631a1e05c4a0a8d5a80bf0104019c0330e324674898871700161b7c0a08de700be335c0a481451ab6343c0378071014a25cc6fe90390b065002038c6df03820482037c00b0cee19d403980ca80bf050400586950d2e1a648be81130336017c653802710e601c46f6842f0f35017e0a086970d32044c00592d10366030c6ad81471a1d00ce00586950d2e1a648f58ded251e41dc02e80611b0a329c014814119ae379c0c4917d022602043cd402b8046000c63f8dbd09d6365a011c03300061a543498699005639a4011804d013e017c1118b6c80bf002c001806f0056027c947871f0f220ba46fc402b811600ac152904500161a4c02d804d00be02e46c2405f809a017a02dc00b1c0236741538de08057028c045800b00de00cc34a86930d2e1b7434c80a70c420da41a7802b009a02b402d80f1059e02d405cc64116fd02d6005869719ae343c70981b3028e356a015c00b1c023674015911f1cf241fc730845d2275029e00580330dba022c16480ad014e01ba056c6950d2601344f140a7801638046ce80a70c5a39e2051c0330d3246cc0058de70c7e18b4710405f8d2a1a4c34c805f16d9022e005826d1bce09b470e804d0c821a4c5bf406f80de09b4636406f8066321c02686930d2a002c634800318fe190461a869900461b7462e806f260a088c167944318f6117488440338066321c0058003011600cc2e286dd1cd2394c2038e1d04da028a053c02b0c7e0acc9f3408b8016000c0538261011600cc2e286950d3239a4729920b080e117c30883bb27c62b546ce802b00ba1c5c38c90d10dfe504c7309443208a378412a87e5193608aa053c033190d028e1678d9d288600ac02e8e6115ee4512045c03300163802019c00b011631a40018df90b8a1b746f8840708be028c1368ad51b0a4a3c015871915b2467437f8df52886329c167904500661fe2051c00b1bce022e2e2808b01a219040018e4b080e027c015928f15b21c6472d919d288632e40b7834a813f365c1368e1481171a640018c7f00eb19048d9406f98ba16c463a40338016065c6538c9d054e328a001c06f0066000c00586dd00ea0b64164808a80eb01d4045c6930d320134908407580161b7487282c880df000c03a4033990e00cc33b867301161784947871f0f2201ba045c0031b3900ce019862d0006321c6ce8e711cf200ac237913a8113002c6f68df11b0a1eac6d2407580160a0a019c00b190e000c6ce80330062017438f87910506) (q (ReplayFast.packedGroup 6 0x13618c8052807f1424009403d8a1e004e00c80130459008e00985f0802f114c0cf40138296024c0db8121002e056c424876310821fac4048083007e013425d819f0972129c0a5853f0046087c009804d0d1e00fc10f8b872325004e00b815b1082207c01f804d0976067c347868b0d0e1a04009814b0b2e35c4145804f0079008e6bf85b90776042c06f88c501ae1434011403d90f2097c01e4023829a2d7c2a28022809b005c01f8121021200fc090805f284203ec280804d02b620fc00c91930b2e0184034831f029a1a8437d84b1033e43246f492fb015d01a601f82cd14250186041815b1082202400c814b2326378c423870f103e004c2e293db00c246cc30382fb16261ce2030c15b1082207c04188470e1e004c4048019007e052c280804d0a1a464c6f193db078a0ef419b82a504420c7c1bf8e59029a12d407a91b3020a1be430382fb0862079499d80950e724764093405f8106056c4208809077600646f19192809b006401f804d002e056c42088090b7235fc06f83bb118a035c1c3942112b500fe01f80168027004c0da403f803206b4009c06100be005c0ad88410106052c30686bf0a8202040098ce1038201a410f80bb007e12642a683bb289101a62a080810382183417a803f217e486a009c013002e056c420805f0fb2035c285814d199604fa032c0e9027d017e00b815b1082207c041814b00c2017c1bf880900ca1a7410b8acc80cb017c00b815b1082052c030837f0082004c40f880901062b9c074878d042e2c52030d0bb00bf006400b815b1082202406f821f103e28540a585970106378c1dd82f921c50126343804880b714a40cf40579f823ef428f8f2e8007000c2d54053800603fa024c00303d5010e001824c807f000c081403d8006026201bc003025100ce0018f5a8063000c993402f80060b12015c6af1bc9008e291924f0af1004e00980170085004e00c90e300260f6c24c854d0295004e108850d0026007e00c80f480271434009850f003e039c0cf401f808614040ad8841103e202404183db0032146c5138053040e4bec5a1869f168a085c5a0401380321834513400f8d6a188a005c4a9019238a2001c02300161b5c36e865b0026000c007827b003d003e01180032416058436f86950dae1a4c34b86dd1c3a003c01e80e0803f000c2018023003e00ac73c401f8046000c9058403080a058400586950d261a5c0078275007a007c0888ccd0f6e338a015c0031ca639146ce82750f563712009c02b0046000c00586950dae1a4c36e865b241610142018013005e15cc2828583006203c401f803300161a543498d0f1be202342e48b74806700fc00180331a26346c690827506f2341a019c6930d2a03c4007808d00662dd42e48e388063008c0058e791c0239a4729910f08be1c2a017c0030056101400984030d261a5c28c84e3005e02aca3c402f8046482c00586dd0dae196c00186df0d2a1a4c34b8699005e003c01f80371c7a338c6f68e390c7e117c018403f8046000c7368e211cae117c13a8ffb1b9100de001800b006e379c13a827b011100de3498695001e00ce31e80030dbe1a5c34c89bd1c96339c2318031855a0354089402f804639e47348e531c8a118c8b8908c8057000c202802b0046002c00184031c72394c6f88e571c96067431e9291086e0ab4659402ba022000c3498697080600bc28c8173005500be00184030dae1b7c2c8802b0046482c80880030d2609d400f8b7516863a2436288490e9e00fc69384ed1ce100ae0118e211c3a26f470540238006008c13d800300161b5c36e84050cc6100c0118173005e00ac36f86950cee19cc34986970d32134c0078e011b3a00c4032805b20fe0ad4227938d197d00c6001800b0dae1b742028663005e1a54349802302e619dc201867309a6003c13a8dc51ca639141d38037005639a422f8d9d0d2e1a6445482c90a9a41fc03884311cc100be0118031000600cc34b803d0d26012428c802f2021012601580230062000c20286dd00661a643498697007a044c005804903660b3c90840498dae00bc6ef40338006008c13a802b0dbe19dc33986d70d261b741a984050806134c0438b74806305cc001402b8046000c015816d00fe000c011802b015605b401980311ce201247188e53019e404469384ed169500ce011802b0c22400481180330093000c13d82751b3a3714201840503fa39147348e53007211840d483a721d242dc36694611d0202dc6938337081500fe0018403000605b40ed805700161a5433b86730dae1a4c36e84050cc6134c007815101e100c60118003005602ac0e587fa80571a5c30886df0d3200ac2a1803101ae00cc4e0801311e206f462d802e8067008c001808300d220e2018c02b0046000c34b869902e600c49fe80c3005d00c636b86dd0dbe1a641938352805f008c00186730cf6300488a88388057008c00186df0dae1a4c34b86dd005600bc20281730a32404413d8275007a33346688ced19ce059c1a9402f82421b7c06b81bd033600ac34b80230006002c34a86770ce61b5c34986dd080a100c0b985190cc6138c808827b09a609d4149800f1b8a0cdc7388e011af239a472990c11b3a07f46128461112e2d6c0178b64805b2cbc44f8a0e8057000c36f86d7080a1642011c00300161a646f38e1d080a293c03a8e148027) (ReplayFast.packedGroup 6 0x645f380c700230e7c1ad400d800a100c0bc805d001216b4021800500ba100c0d8809d001e1b6c1ff8019004e00441448d6500190046002805d080606c41ff8027001e1b6c00c8011003609048714011800a100c04e800f0db60064006c01100b6010407a88930a8e4cea004c01f029a0024048800d16e6235c048803d170204fc5bc861d0581003601e801f029a0024048800d008204fc16086152269003600c933a80132d04004803d000a017404a8b670a862dbc0028337003200345b592b510ae1f64508801711ce036c66540179c5204fa004c00916de152c5ad400980122dba006cb2f1206022c03f8c18801300145b38fc70d56017404a800f02d23f5c36d80090b923f6437382e10c6a0a3c04e8f47101e089c78b84e9006a0c0c0ca835a800b001c002803f027641349f78bd5007a024c014809f0032003400e808700e6005c45181dd1dd100760068007000a00fc9f68bd50052027c7c98fb6801b001c002803f02760074014809f027a026c134800900b24fb45ea8093001a05a402580170a8a025a025c029012600140038bd5007e4fb409e813b00b2007404f809b04d20034004816900de41349f7803d0032012c9f98ee880df152c04b4059807e0014003813d0052027c09d801d013609a49f68b4303760032014c03f000e00a201cc1ef050d00a600280290db604c40904029800a04ec00e813d013a026c82693ed27de01bc01c805904d218d40108f931f763a4c7788fb11e8211b4014814921f101be002816117b6006404c803f027a04ec049809b013a007409094010db600e402c82690c6a008486440538d4e12a42a58e328017203c0ab40058016001411f814a800b002c051808509c602440498019000e00f458480530db2182c01c867f0b7e0f941ea840307fe0a2411c839b096e13146748e09003a15a42b78427014a0a540c8825b0009014e00580a3046608a42e1400b800e002a028c05300dd002e01f800a80470d24774400b812600f4028802300320104041814d027e002c75c8e2b0271002e5078b5d16b616540054083812600f40288023010605345408a7d14f2043c09f4083807a01440498019029a29e409f89f905820e143088083132501460288085807e0532028c051000e236a028ca85004600645bb8a1b16de1654005803d027d008e00c933b0046021401e803f0156027c00c813f00a205345408e2b142d014601e813f007e053416084a90a96038c30a805108fe1ff453f4051803200f4003803f0126000431d80a91fae24dc02880d902f5008e00c8022810b0064049809f015600fc003803d015a000407c92f72586356420283ff00823abc0428e47034638fc00c82950dca151c74f8017030e347c14440ad815a120c4648483140e2cac538814d1c5604fa056ca1717022a040a6813f1c56235a055c093003d02a601f84bd0299029e31f8faa814b1b84120404b8096055409f4013937e0d5a007c00f00250246048801281470684009409f8152004a04ad0810025020e431801280e3478c009406fa8ae004a036c507002501ae7a5801280bb1ad400940598d62004a01cc623002500c63658012805f024c507402780320ce42034023800e4192000c00700020102003c5170025000600c80071d32101c0008f4502922c1401d8ef28003004c7e28fd3000217247ea85cd00120b842e285130a1e00c40a09325051e02449a1802719d63c52000c0130a26001c28780311f8a3f4c74c802f0b5a008c40b873321a21c8488380131fa6144c003850f006200bc2d680230e661c8440c90dd080e0f740cd8fc50a123a64235846500ba3f447e68001063a383c0c18f30806300640038e99028207d40898f4502923bca017c013000e101c00c85130a123a640a080271e2a00ec77981491e8a4c949ae8891209a0b6c6758fd1002e51dc03940278026066c003850f00323a640a0811b028e1ca47a281b322fa305476c842f004e250402e40078026006470b8141012a027c78a806f1de600fc28980670806143c7e981191f7e4ff48be85691f8a066c1d380b7018a3cc4038806b1db2016401c806d04de00242e68083137a16b47ea800721d600bc15f86c91f3e00c48ba8df31d8901b60098f31074e066c7e985131ebe0a042d880830b8a17247ea82e10c6a329423c806d002d020e0118819102e437486894192532020a01cc3a71fa609e41398f5f001216c401c85cd1a9a205c011406b8026006401f8513012a027c0378ef30282143c08c917d1f8a4ff4062807100d6070a038c0131fa61b6c02985410c460c743588fd100da01cc03885c91fa9027e0098509002600640a080991de600f428984031fa6022c7df8fc5027e05340748a1b137a0d0204cc0130186143c9fe4095802602540a0801923da024c9fd89f1039607247e8835704ce0a3c99c933a812b004c289801302824fec4f881cb03923c547e88fb50a123f1427681ba8127144c009408d86d6004a044c2a9011101fe30c807e810b021412b8e9a811705645074089803207d417281131dd1021e48289170a962d0a042cef50ca23682041c31d1fa101fe3538cd5199501d625486a70df501ce5a1854f116901c623c836480db01b47e6406f9e2a050c7a2406d9fa2147c79840698a3610a2030c51b0331017e295819e80a714dc0cf404f8d9e067a01ac6ab0069))) (q (q (ReplayFast.packedGroup 5 0xc0028267213600140018267000251dc00590c70011002e00281d328b90026002805d28b500060018001000a001c01f803d001e1b6c0f3826723ea40549dd40018006027c0028019000e47dc01f803d080a100c0fa808902260004004800b06e64fcc878810d1dee18ec00d400b9e7e09e407e40098032044c0fa800a800700fc0038009001a000c008801500120034009800301fa007403b8f068023001403886db0da2004c00e803d00ba0064008827327760d5c019921d25a6005a008c005000600240068029080a000402e80950e9218b40164003803a001402e8095003e000c20280bf04de0004841819510aa00845a18b73049218ec0534003803e087c00280710db61b4402e8013003a025401e80090b5a006414382510022300c079800325a1004600c811301120a5400888070265007e00280710db61b44009803d001216b413582790092005c002805d003201146018039006d00561328e9c80270074006800500ba025401e8009003207d406c935d264a0a3c00980710da200540588301110e0c3413582a5009a00b400f92c304fe10bc4368081022a00943e28ed51db616c4764401f800a003400e935d00262b5c00ac1f5000a0074006805d002a007c18c835b13de019c0598406802b001403886db00ba007404a828f01b207d4006803d001216b400c801522fa008c93681c9004e101405f8001005200b413f863f223e454415287cd109a4a2a016cfdb1f8616c47b140299f563ea42d88f58804f001403886db01b24c949ae81f524da023c146805f00ba1b4404a8289006e21b402080eb00d2224c00082c700ae118494a4023838a44ac9fd8406803f0014038805d062a018c203828922560714072401d801a00749b78017000a00f400c80710db605d498f401d906227c4203401b829a336409f4017800a017404a803d0012006408980890022179c77b803d000a017404a80190112002408980110bce07d44788f49003200b40028337027e0dcc06d93f4801b001402e8095007a002400c83bb0806003c36d800d007640540fa80890022179c7a48e9d1dee069c869814900aa2272008c1f50032228c011400d800a003c36d8403007a006400684db09fa00740e7807a801b00142018019001a4d740088319067203ca008c00500ba057a006c00d000a003c36c840307fe00f400485ad00ba005c00f801b075e009c03e8a2d0021009e002800f0db60fbca3e804704820a2200fc403007a007600c81f5052a523a00dc017001a001400786db080649b400d932501e5006e01e8005001e1b6c36c83ff001216b42b780a100b601e40bf8060802f0034002805d007a) (ReplayFast.packedGroup 3 0x1f6471488c8800700bc01e800b1422001c832813f00060f04503800500d600fc3088a1b05820532001c00720ca286c01f803d027e05340018052801702440024009809e0142002c0070082006401e800900ca001400c8009942e286c01e813f0126283c01f814d0582185450a40038032000c4fc811d029900160028003029d001601e8305027e001401f814d023a1abc25493eb0f321f8c6ba84f109e611ac5f181e5277d001600287d7007a04fc6658084800b00f4354813f060a1e5c3f0800500da053403a811d005612a4278820509e6154c2e792a0800b00f409f916f1c560212000c0310001000e04680018126)) (q (ReplayFast.packedGroup 2 0xc5138001288d000e00280030012248c00480930006181c00390f1007a000401f814d027e2e443ec91df224100260498a270c0e0024003803d007e053409f8b910fae1f643f4800d16422d948c38b5e801b00048ef900f1656103c5be4007807a000401f814d227e024c09f80030782068c59091df000e) (ReplayFast.packedGroup 0 0xc800b000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42822 : (runProg 6 (evenMask 217) (s42822,get4 s42822 0) p42822).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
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
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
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
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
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
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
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
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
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
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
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
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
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
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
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
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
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
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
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
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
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
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h3 h5 h8 h15 h23 h28 h30 h32 h64 h69 h84 h93 h96 h99 h100 h108 h116 h117 h127
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u94 := (R u30 Z1500 30)
  have u36 := (R u100 Z1818 100)
  have u44 := (R u108 Z2242 108)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have good : Claims4 f s42822 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3760,(R (R Z7830 u99 99) u116 116),(R u1 Z5 1)⟩,⟨(R u1 Z823 1),(R Z5335 u93 93),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u100 Z1857 100),Z5820,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z6526 u116 116),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨Z293,(R (R Z4446 u32 32) u96 96),Z293,Z293⟩,⟨(R (R u84 Z1018 84) u116 116),(R (R Z5440 u32 32) u96 96),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z2038,Z6012,Z2038,Z2038⟩,⟨(R u121 Z2956 121),Z6745,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z478,(R Z4882 u127 127),Z478,Z478⟩,⟨(R Z1232 u96 96),(R Z5569 u93 93),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R u108 (R u100 Z2270 100) 108),Z6176,(R u108 (R u100 Z2270 100) 108),(R u108 (R u100 Z2270 100) 108)⟩,⟨Z3322,(R Z7192 u28 28),Z3322,Z3322⟩⟩,⟨⟨(R (R Z620 u5 5) u15 15),(R (R Z5053 u117 117) u127 127),(R (R Z620 u5 5) u15 15),(R (R Z620 u5 5) u15 15)⟩,⟨(R u62 (R u30 Z1509 30) 62),(R (R (R Z5651 u32 32) u96 96) u127 127),(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨(R u108 Z2486 108),Z6354,(R u108 Z2486 108),(R u108 Z2486 108)⟩,⟨Z3517,(R (R Z7595 u28 28) u116 116),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3805,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z873,Z5368,Z873,Z873⟩,⟨Z1902,(R Z5848 u117 117),Z1902,Z1902⟩,⟨Z2839,(R Z6566 u28 28),Z2839,Z2839⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4745,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R (R (R Z1074 u69 69) u93 93) u117 117),Z5486,(R (R (R Z1074 u69 69) u93 93) u117 117),(R (R (R Z1074 u69 69) u93 93) u117 117)⟩,⟨(R u100 Z2073 100),Z6052,(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨(R u57 Z3021 57),Z6851,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R (R Z514 u3 3) u15 15),(R Z4923 u93 93),(R (R Z514 u3 3) u15 15),(R (R Z514 u3 3) u15 15)⟩,⟨(R u30 Z1294 30),(R (R Z5601 u32 32) u96 96),(R u30 Z1294 30),(R u30 Z1294 30)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6214,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3359,Z7269,Z3359,Z3359⟩⟩,⟨⟨(R u30 Z655 30),(R (R Z5231 u93 93) u117 117),(R u30 Z655 30),(R u30 Z655 30)⟩,⟨(R (R Z1604 u96 96) u127 127),(R (R Z5749 u117 117) u127 127),(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨(R u121 Z2535 121),Z6400,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3602,(R (R Z7650 u28 28) u116 116),Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3859,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z904 84),Z5394,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1957,Z5866,Z1957,Z1957⟩,⟨Z2897,Z6618,Z2897,Z2897⟩⟩,⟨⟨(R u1 Z404 1),(R (R Z4800 u32 32) u96 96),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1114,(R (R (R Z5511 u32 32) u93 93) u96 96),Z1114,Z1114⟩,⟨(R u121 Z2121 121),Z6100,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),Z6896,(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z546,(R Z4971 u93 93),Z546,Z546⟩,⟨(R Z1364 u28 28),(R (R Z5619 u32 32) u96 96),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u126 Z2394 126),(R Z6268 u99 99),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3422,(R Z7444 u28 28),Z3422,Z3422⟩⟩,⟨⟨(R Z703 u94 94),Z5265,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1729,Z5781,Z1729,Z1729⟩,⟨Z2611,Z6438,Z2611,Z2611⟩,⟨Z3651,(R Z7745 u28 28),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R (R (R (R Z166 u3 3) u8 8) u20 20) u36 36),(R (R Z4070 u32 32) u96 96),(R (R (R (R Z166 u3 3) u8 8) u20 20) u36 36),(R (R (R (R Z166 u3 3) u8 8) u20 20) u36 36)⟩,⟨(R u84 Z947 84),(R (R (R Z5418 u32 32) u93 93) u96 96),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u7 Z1986 7),Z5978,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R Z2929 u116 116),(R Z6666 u116 116),(R Z2929 u116 116),(R Z2929 u116 116)⟩⟩,⟨⟨Z452,(R Z4855 u117 117),Z452,Z452⟩,⟨(R u71 Z1174 71),(R Z5544 u93 93),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2187,Z6136,Z2187,Z2187⟩,⟨(R u126 Z3207 126),(R Z7007 u116 116),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u108 Z581 108),(R (R (R Z4990 u32 32) u96 96) u127 127),(R u108 Z581 108),(R u108 Z581 108)⟩,⟨Z1393,(R (R Z5635 u32 32) u96 96),Z1393,Z1393⟩,⟨Z2434,(R Z6312 u28 28),Z2434,Z2434⟩,⟨Z3471,(R (R Z7529 u28 28) u116 116),Z3471,Z3471⟩⟩,⟨⟨(R (R Z780 u8 8) u15 15),Z5298,(R (R Z780 u8 8) u15 15),(R (R Z780 u8 8) u15 15)⟩,⟨(R u100 Z1752 100),Z5797,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R (R Z2663 u99 99) u116 116),(R Z6486 u116 116),(R (R Z2663 u99 99) u116 116),(R (R Z2663 u99 99) u116 116)⟩,⟨Z3716,Z7773,Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3776,(R Z7846 u116 116),(R u1 Z16 1)⟩,⟨Z833,(R (R Z5342 u32 32) u96 96),Z833,Z833⟩,⟨Z1871,(R Z5828 u117 117),Z1871,Z1871⟩,⟨(R u126 Z2815 126),(R Z6536 u28 28),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R Z297 u69 69),(R (R Z4462 u32 32) u96 96),(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R (R u84 Z1022 84) u116 116),Z5456,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R Z2054 u8 8),(R Z6024 u116 116),(R Z2054 u8 8),(R Z2054 u8 8)⟩,⟨(R u121 Z2960 121),(R Z6783 u28 28),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z484,(R Z4888 u127 127),Z484,Z484⟩,⟨(R u57 Z1244 57),(R (R Z5577 u93 93) u117 117),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u108 (R u100 Z2276 100) 108),Z6184,(R u108 (R u100 Z2276 100) 108),(R u108 (R u100 Z2276 100) 108)⟩,⟨Z3327,(R Z7213 u116 116),Z3327,Z3327⟩⟩,⟨⟨Z626,(R (R Z5195 u32 32) u96 96),Z626,Z626⟩,⟨(R u62 (R u30 Z1520 30) 62),(R Z5721 u117 117),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨(R u108 Z2493 108),(R Z6362 u28 28),(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨Z3545,Z7604,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3824,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z886 u20 20),Z5376,(R Z886 u20 20),(R Z886 u20 20)⟩,⟨(R (R Z1921 u69 69) u117 117),Z5854,(R (R Z1921 u69 69) u117 117),(R (R Z1921 u69 69) u117 117)⟩,⟨Z2857,(R Z6576 u99 99),Z2857,Z2857⟩⟩,⟨⟨(R u71 Z364 71),Z4749,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u30 Z1078 30),Z5494,(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨(R u57 Z2086 57),Z6060,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3031 57),Z6884,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z522,(R (R Z4939 u32 32) u96 96),Z522,Z522⟩,⟨Z1322,(R (R Z5605 u32 32) u96 96),Z1322,Z1322⟩,⟨Z2342,(R Z6228 u116 116),Z2342,Z2342⟩,⟨Z3376,(R Z7292 u116 116),Z3376,Z3376⟩⟩,⟨⟨(R u30 Z666 30),(R (R Z5236 u32 32) u96 96),(R u30 Z666 30),(R u30 Z666 30)⟩,⟨(R u1 Z1666 1),Z5753,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2548 121),(R Z6410 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3611,(R Z7689 u28 28),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3863,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z908,Z5400,Z908,Z908⟩,⟨Z1965,(R (R Z5871 u117 117) u127 127),Z1965,Z1965⟩,⟨(R (R Z2904 u54 54) u64 64),(R Z6632 u99 99),(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4827 u32 32) u96 96),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1124 u94 94),(R (R (R Z5515 u32 32) u93 93) u96 96),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u121 Z2128 121),Z6110,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u108 Z3103 108),(R Z6949 u28 28),(R u108 Z3103 108),(R u108 Z3103 108)⟩⟩,⟨⟨Z557,(R Z4977 u93 93),Z557,Z557⟩,⟨Z1370,(R (R Z5623 u32 32) u96 96),Z1370,Z1370⟩,⟨Z2406,(R Z6286 u116 116),Z2406,Z2406⟩,⟨Z3428,(R (R Z7451 u28 28) u116 116),Z3428,Z3428⟩⟩,⟨⟨(R u71 Z739 71),Z5277,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1734 u36 36),(R (R Z5785 u117 117) u127 127),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2619,Z6446,Z2619,Z2619⟩,⟨Z3670,(R (R (R Z7752 u28 28) u99 99) u116 116),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u100 (R u84 Z187 84) 100),Z4330,(R u100 (R u84 Z187 84) 100),(R u100 (R u84 Z187 84) 100)⟩,⟨Z969,(R Z5424 u93 93),Z969,Z969⟩,⟨(R u7 Z1993 7),Z5986,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2941 57),(R Z6682 u116 116),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z456,Z4863,Z456,Z456⟩,⟨(R (R (R (R Z1203 u8 8) u20 20) u23 23) u32 32),(R Z5551 u93 93),(R (R (R (R Z1203 u8 8) u20 20) u23 23) u32 32),(R (R (R (R Z1203 u8 8) u20 20) u23 23) u32 32)⟩,⟨Z2204,(R Z6144 u99 99),Z2204,Z2204⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z7072 u28 28),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u108 Z587 108),(R Z5017 u117 117),(R u108 Z587 108),(R u108 Z587 108)⟩,⟨(R u84 Z1428 84),(R (R (R Z5639 u32 32) u96 96) u117 117),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2449,Z6320,Z2449,Z2449⟩,⟨Z3488,Z7534,Z3488,Z3488⟩⟩,⟨⟨Z788,Z5305,Z788,Z788⟩,⟨Z1756,Z5802,Z1756,Z1756⟩,⟨Z2668,(R Z6496 u28 28),Z2668,Z2668⟩,⟨Z3733,(R Z7779 u99 99),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3784,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z847 65),(R (R Z5346 u32 32) u96 96),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1883,(R Z5833 u117 117),Z1883,Z1883⟩,⟨Z2825,(R Z6546 u28 28),Z2825,Z2825⟩⟩,⟨⟨(R u71 Z321 71),Z4594,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R Z1044 u5 5) u23 23),(R Z5463 u127 127),(R (R Z1044 u5 5) u23 23),(R (R Z1044 u5 5) u23 23)⟩,⟨Z2059,Z6032,Z2059,Z2059⟩,⟨(R u121 Z2964 121),Z6815,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z488,Z4892,Z488,Z488⟩,⟨(R u121 Z1265 121),(R (R Z5581 u93 93) u117 117),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u108 (R u100 Z2283 100) 108),Z6192,(R u108 (R u100 Z2283 100) 108),(R u108 (R u100 Z2283 100) 108)⟩,⟨Z3337,(R Z7249 u28 28),Z3337,Z3337⟩⟩,⟨⟨(R (R Z646 u69 69) u93 93),(R Z5207 u127 127),(R (R Z646 u69 69) u93 93),(R (R Z646 u69 69) u93 93)⟩,⟨(R (R (R Z1574 u15 15) u23 23) u32 32),Z5740,(R (R (R Z1574 u15 15) u23 23) u32 32),(R (R (R Z1574 u15 15) u23 23) u32 32)⟩,⟨Z2504,(R Z6374 u99 99),Z2504,Z2504⟩,⟨Z3550,(R Z7621 u116 116),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3830,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z892 84),Z5380,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1925,(R Z5858 u117 117),Z1925,Z1925⟩,⟨(R Z2874 u117 117),(R Z6594 u116 116),(R Z2874 u117 117),(R Z2874 u117 117)⟩⟩,⟨⟨(R u71 Z368 71),Z4782,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u30 Z1084 30),(R Z5499 u117 117),(R u30 Z1084 30),(R u30 Z1084 30)⟩,⟨(R u57 Z2095 57),Z6072,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z3046 121),Z6888,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z532,Z4949,Z532,Z532⟩,⟨Z1338,(R (R Z5611 u32 32) u96 96),Z1338,Z1338⟩,⟨(R u126 Z2377 126),Z6244,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3384,(R Z7357 u28 28),Z3384,Z3384⟩⟩,⟨⟨Z687,(R (R Z5241 u32 32) u96 96),Z687,Z687⟩,⟨(R u65 Z1694 65),Z5761,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2576,Z6418,Z2576,Z2576⟩,⟨Z3633,(R (R Z7734 u28 28) u99 99),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3875,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z917,Z5406,Z917,Z917⟩,⟨Z1972,Z5960,Z1972,Z1972⟩,⟨Z2913,(R Z6644 u99 99),Z2913,Z2913⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4832 u32 32) u96 96),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u71 Z1158 71),(R (R (R Z5519 u32 32) u93 93) u96 96),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z6118,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨(R u126 Z3195 126),(R Z6990 u116 116),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R (R Z4982 u32 32) u96 96),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨Z1379,(R (R Z5627 u32 32) u96 96),Z1379,Z1379⟩,⟨Z2415,Z6296,Z2415,Z2415⟩,⟨Z3441,(R Z7459 u116 116),Z3441,Z3441⟩⟩,⟨⟨(R u71 Z746 71),(R Z5284 u127 127),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u100 Z1739 100),Z5789,(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨Z2632,(R Z6454 u28 28),Z2632,Z2632⟩,⟨Z3691,(R Z7760 u28 28),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R (R Z269 u5 5) u8 8),(R Z4390 u93 93),(R (R Z269 u5 5) u8 8),(R (R Z269 u5 5) u8 8)⟩,⟨(R u84 Z1001 84),(R (R Z5432 u32 32) u96 96),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u71 Z2007 71),Z5994,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z6702 u116 116),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z461,(R Z4867 u127 127),Z461,Z461⟩,⟨(R (R (R (R Z1207 u8 8) u20 20) u23 23) u32 32),(R Z5559 u93 93),(R (R (R (R Z1207 u8 8) u20 20) u23 23) u32 32),(R (R (R (R Z1207 u8 8) u20 20) u23 23) u32 32)⟩,⟨(R Z2212 u44 44),Z6158,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u126 Z3302 126),(R Z7128 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u108 Z591 108),(R Z5028 u127 127),(R u108 Z591 108),(R u108 Z591 108)⟩,⟨(R Z1443 u96 96),(R (R (R Z5643 u32 32) u96 96) u117 117),(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨(R Z2453 u127 127),Z6328,(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3495,(R Z7568 u28 28),Z3495,Z3495⟩⟩,⟨⟨(R Z805 u96 96),(R (R Z5309 u117 117) u127 127),(R Z805 u96 96),(R Z805 u96 96)⟩,⟨Z1779,Z5808,Z1779,Z1779⟩,⟨(R (R Z2690 u20 20) u36 36),(R Z6506 u99 99),(R (R Z2690 u20 20) u36 36),(R (R Z2690 u20 20) u36 36)⟩,⟨Z3739,(R Z7789 u116 116),Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3794,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z854 65),(R (R Z5350 u32 32) u96 96),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1894 u5 5),Z5840,(R Z1894 u5 5),(R Z1894 u5 5)⟩,⟨Z2830,(R Z6558 u28 28),Z2830,Z2830⟩⟩,⟨⟨(R u71 Z329 71),(R Z4706 u127 127),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1050,Z5476,Z1050,Z1050⟩,⟨(R u100 Z2068 100),Z6042,(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z6843 u28 28),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z492,(R Z4898 u117 117),Z492,Z492⟩,⟨(R u121 Z1277 121),(R (R Z5585 u93 93) u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u108 Z2291 108),Z6204,(R u108 Z2291 108),(R u108 Z2291 108)⟩,⟨Z3352,(R (R Z7255 u28 28) u116 116),Z3352,Z3352⟩⟩,⟨⟨(R (R Z651 u69 69) u93 93),(R Z5226 u93 93),(R (R Z651 u69 69) u93 93),(R (R Z651 u69 69) u93 93)⟩,⟨(R (R Z1600 u93 93) u96 96),Z5745,(R (R Z1600 u93 93) u96 96),(R (R Z1600 u93 93) u96 96)⟩,⟨(R u57 Z2516 57),Z6384,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3574,Z7631,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3840,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z899,Z5387,Z899,Z899⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z5862 u127 127),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z2878,(R Z6602 u99 99),Z2878,Z2878⟩⟩,⟨⟨(R u1 Z389 1),(R Z4795 u117 117),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1103,(R Z5504 u117 117),Z1103,Z1103⟩,⟨(R u121 Z2112 121),Z6082,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z3059 121),Z6892,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z541,Z4955,Z541,Z541⟩,⟨Z1358,(R (R Z5615 u32 32) u96 96),Z1358,Z1358⟩,⟨(R u126 Z2388 126),(R Z6256 u28 28),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3390,Z7402,Z3390,Z3390⟩⟩,⟨⟨Z696,(R (R Z5245 u32 32) u96 96),Z696,Z696⟩,⟨(R Z1706 u99 99),Z5776,(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨(R (R Z2586 u54 54) u58 58),Z6426,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3644,(R (R Z7739 u28 28) u116 116),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R (R (R Z162 u3 3) u8 8) u20 20),Z3883,(R (R (R Z162 u3 3) u8 8) u20 20),(R (R (R Z162 u3 3) u8 8) u20 20)⟩,⟨(R (R Z941 u3 3) u20 20),Z5410,(R (R Z941 u3 3) u20 20),(R (R Z941 u3 3) u20 20)⟩,⟨Z1976,Z5968,Z1976,Z1976⟩,⟨(R Z2925 u116 116),(R Z6652 u99 99),(R Z2925 u116 116),(R Z2925 u116 116)⟩⟩,⟨⟨Z441,(R (R Z4836 u32 32) u96 96),Z441,Z441⟩,⟨(R u71 Z1167 71),(R Z5537 u93 93),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u108 Z2166 108),Z6128,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u126 Z3201 126),(R Z6996 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u108 Z576 108),(R (R Z4986 u32 32) u96 96),(R u108 Z576 108),(R u108 Z576 108)⟩,⟨Z1389,(R (R (R Z5631 u32 32) u96 96) u127 127),Z1389,Z1389⟩,⟨(R Z2427 u15 15),Z6304,(R Z2427 u15 15),(R Z2427 u15 15)⟩,⟨Z3447,(R Z7512 u28 28),Z3447,Z3447⟩⟩,⟨⟨Z754,Z5289,Z754,Z754⟩,⟨Z1746,Z5793,Z1746,Z1746⟩,⟨Z2657,(R Z6468 u99 99),Z2657,Z2657⟩,⟨Z3708,(R Z7767 u28 28),Z3708,Z3708⟩⟩⟩,⟨⟨⟨Z288,(R (R Z4430 u32 32) u96 96),Z288,Z288⟩,⟨(R u84 Z1008 84),(R (R Z5436 u32 32) u96 96),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u71 Z2019 71),(R Z6004 u99 99),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2952 121),(R Z6710 u116 116),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z472,Z4874,Z472,Z472⟩,⟨(R u84 Z1220 84),(R Z5563 u93 93),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u108 Z2222 108),Z6166,(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨Z3318,Z7137,Z3318,Z3318⟩⟩,⟨⟨Z605,(R Z5047 u117 117),Z605,Z605⟩,⟨Z1458,(R (R (R Z5647 u32 32) u96 96) u117 117),Z1458,Z1458⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),(R Z6342 u116 116),(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨Z3501,(R (R Z7590 u28 28) u99 99),Z3501,Z3501⟩⟩,⟨⟨(R Z810 u96 96),(R (R Z5314 u32 32) u96 96),(R Z810 u96 96),(R Z810 u96 96)⟩,⟨(R (R Z1789 u3 3) u36 36),(R Z5815 u127 127),(R (R Z1789 u3 3) u36 36),(R (R Z1789 u3 3) u36 36)⟩,⟨Z2735,Z6514,Z2735,Z2735⟩,⟨Z3756,(R (R Z7821 u99 99) u116 116),Z3756,Z3756⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3762,(R Z7831 u99 99),(R u1 Z6 1)⟩,⟨(R u1 Z825 1),(R Z5337 u93 93),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u108 (R u100 Z1859 100) 108),Z5821,(R u108 (R u100 Z1859 100) 108),(R u108 (R u100 Z1859 100) 108)⟩,⟨(R u126 Z2809 126),(R Z6528 u116 116),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R Z294 u69 69),(R (R Z4450 u32 32) u96 96),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R (R u84 Z1019 84) u116 116),(R (R Z5441 u32 32) u96 96),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z2044,Z6018,Z2044,Z2044⟩,⟨(R u121 Z2957 121),(R Z6754 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z480,Z4883,Z480,Z480⟩,⟨Z1235,(R (R Z5571 u93 93) u127 127),Z1235,Z1235⟩,⟨(R u108 Z2272 108),Z6178,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨Z3323,Z7199,Z3323,Z3323⟩⟩,⟨⟨(R (R Z621 u5 5) u15 15),Z5054,(R (R Z621 u5 5) u15 15),(R (R Z621 u5 5) u15 15)⟩,⟨(R u62 (R u30 Z1510 30) 62),(R (R (R Z5652 u32 32) u96 96) u127 127),(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨(R u108 Z2487 108),Z6356,(R u108 Z2487 108),(R u108 Z2487 108)⟩,⟨Z3519,(R Z7596 u28 28),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3806,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z882,Z5370,Z882,Z882⟩,⟨Z1908,(R Z5851 u127 127),Z1908,Z1908⟩,⟨Z2842,(R Z6568 u28 28),Z2842,Z2842⟩⟩,⟨⟨(R u71 Z361 71),Z4746,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R (R Z1075 u69 69) u93 93) u117 117),(R Z5487 u127 127),(R (R (R Z1075 u69 69) u93 93) u117 117),(R (R (R Z1075 u69 69) u93 93) u117 117)⟩,⟨(R u100 Z2075 100),Z6054,(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨(R u57 Z3022 57),Z6853,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R (R Z515 u3 3) u15 15),(R (R Z4924 u32 32) u96 96),(R (R Z515 u3 3) u15 15),(R (R Z515 u3 3) u15 15)⟩,⟨(R u30 Z1305 30),(R (R Z5602 u32 32) u96 96),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6216,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3372,(R Z7275 u99 99),Z3372,Z3372⟩⟩,⟨⟨Z657,(R Z5232 u93 93),Z657,Z657⟩,⟨(R (R Z1605 u93 93) u127 127),Z5750,(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R u121 Z2541 121),Z6404,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3608,Z7652,Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3860,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z905 84),(R Z5396 u127 127),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1959,(R Z5867 u127 127),Z1959,Z1959⟩,⟨(R (R Z2899 u54 54) u64 64),Z6620,(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R Z4813 u32 32) u93 93) u96 96),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1118,(R (R (R Z5512 u32 32) u93 93) u96 96),Z1118,Z1118⟩,⟨(R u121 Z2123 121),Z6102,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z6898,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z547,(R Z4973 u93 93),Z547,Z547⟩,⟨(R Z1365 u28 28),(R (R Z5620 u32 32) u96 96),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2401,Z6272,Z2401,Z2401⟩,⟨Z3424,(R Z7445 u28 28),Z3424,Z3424⟩⟩,⟨⟨(R Z704 u94 94),Z5266,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1730,(R Z5782 u127 127),Z1730,Z1730⟩,⟨(R Z2612 u116 116),Z6440,(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3661,(R Z7747 u28 28),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),(R (R Z4202 u32 32) u96 96),(R u100 (R u84 Z183 84) 100),(R u100 (R u84 Z183 84) 100)⟩,⟨(R u84 Z948 84),(R Z5420 u93 93),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u7 Z1987 7),Z5980,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R Z2930 u116 116),(R Z6668 u116 116),(R Z2930 u116 116),(R Z2930 u116 116)⟩⟩,⟨⟨Z453,Z4857,Z453,Z453⟩,⟨(R u71 Z1175 71),(R (R Z5547 u93 93) u117 117),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2189,Z6138,Z2189,Z2189⟩,⟨(R u126 (R Z3210 u94 94) 126),Z7008,(R u126 (R Z3210 u94 94) 126),(R u126 (R Z3210 u94 94) 126)⟩⟩,⟨⟨(R u108 Z582 108),Z5010,(R u108 Z582 108),(R u108 Z582 108)⟩,⟨(R u84 Z1422 84),(R (R Z5636 u32 32) u96 96),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2438,Z6314,Z2438,Z2438⟩,⟨Z3472,(R Z7530 u28 28),Z3472,Z3472⟩⟩,⟨⟨(R (R (R Z782 u8 8) u15 15) u32 32),Z5301,(R (R (R Z782 u8 8) u15 15) u32 32),(R (R (R Z782 u8 8) u15 15) u32 32)⟩,⟨(R u100 Z1753 100),(R Z5798 u117 117),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R (R Z2664 u99 99) u116 116),(R Z6488 u116 116),(R (R Z2664 u99 99) u116 116),(R (R Z2664 u99 99) u116 116)⟩,⟨Z3718,(R Z7774 u116 116),Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3778,(R Z7852 u116 116),(R u1 Z17 1)⟩,⟨(R u65 Z840 65),(R (R Z5343 u32 32) u96 96),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1874,Z5829,Z1874,Z1874⟩,⟨(R u126 Z2816 126),(R Z6538 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R (R (R (R u7 (R (R Z317 u3 3) u5 5) 7) u8 8) u15 15) u23 23),(R (R (R Z4466 u32 32) u96 96) u127 127),(R (R (R (R u7 (R (R Z317 u3 3) u5 5) 7) u8 8) u15 15) u23 23),(R (R (R (R u7 (R (R Z317 u3 3) u5 5) 7) u8 8) u15 15) u23 23)⟩,⟨Z1023,Z5459,Z1023,Z1023⟩,⟨(R (R Z2055 u8 8) u36 36),Z6026,(R (R Z2055 u8 8) u36 36),(R (R Z2055 u8 8) u36 36)⟩,⟨(R u121 Z2961 121),Z6790,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z485,Z4889,Z485,Z485⟩,⟨(R u57 Z1248 57),(R Z5578 u93 93),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u108 (R u100 Z2277 100) 108),Z6186,(R u108 (R u100 Z2277 100) 108),(R u108 (R u100 Z2277 100) 108)⟩,⟨Z3328,(R Z7217 u28 28),Z3328,Z3328⟩⟩,⟨⟨Z629,Z5198,Z629,Z629⟩,⟨(R (R u30 Z1521 30) u32 32),Z5723,(R (R u30 Z1521 30) u32 32),(R (R u30 Z1521 30) u32 32)⟩,⟨(R u108 Z2497 108),(R Z6364 u28 28),(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨Z3546,(R Z7612 u99 99),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3826,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z887 u20 20),Z5377,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R (R Z1922 u69 69) u117 117),Z5855,(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨Z2858,Z6580,Z2858,Z2858⟩⟩,⟨⟨(R u71 Z365 71),(R Z4750 u127 127),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1079,(R Z5495 u117 117),Z1079,Z1079⟩,⟨(R u57 Z2089 57),(R Z6062 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3032 57),Z6885,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z525,Z4946,Z525,Z525⟩,⟨Z1328,(R (R (R Z5607 u32 32) u96 96) u127 127),Z1328,Z1328⟩,⟨Z2344,Z6232,Z2344,Z2344⟩,⟨Z3378,(R Z7322 u28 28),Z3378,Z3378⟩⟩,⟨⟨Z679,(R (R Z5237 u32 32) u96 96),Z679,Z679⟩,⟨(R u1 Z1668 1),Z5754,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R Z2556 u117 117),(R Z6412 u28 28),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3613,(R (R Z7695 u28 28) u116 116),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3864,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z909,(R Z5402 u127 127),Z909,Z909⟩,⟨Z1966,(R Z5872 u127 127),Z1966,Z1966⟩,⟨Z2907,(R Z6634 u99 99),Z2907,Z2907⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4828 u32 32) u96 96),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1126 u94 94),(R (R (R Z5516 u32 32) u93 93) u96 96),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2136,Z6112,Z2136,Z2136⟩,⟨(R u108 Z3116 108),(R Z6957 u116 116),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R (R Z4978 u93 93) u127 127),(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨Z1372,(R (R (R Z5624 u32 32) u96 96) u127 127),Z1372,Z1372⟩,⟨Z2407,(R Z6288 u116 116),Z2407,Z2407⟩,⟨Z3430,(R Z7452 u28 28),Z3430,Z3430⟩⟩,⟨⟨(R u71 Z740 71),Z5278,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1735 u36 36),Z5786,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2620,Z6448,Z2620,Z2620⟩,⟨Z3672,(R (R Z7753 u28 28) u99 99),Z3672,Z3672⟩⟩⟩,⟨⟨⟨Z247,Z4342,Z247,Z247⟩,⟨(R u84 Z997 84),(R Z5426 u93 93),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u7 Z1995 7),Z5988,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2945 57),(R Z6684 u116 116),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z458,(R Z4864 u117 117),Z458,Z458⟩,⟨(R (R (R Z1204 u20 20) u23 23) u32 32),(R Z5552 u93 93),(R (R (R Z1204 u20 20) u23 23) u32 32),(R (R (R Z1204 u20 20) u23 23) u32 32)⟩,⟨Z2206,Z6148,Z2206,Z2206⟩,⟨(R (R Z3234 u61 61) u64 64),Z7079,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u108 Z588 108),Z5018,(R u108 Z588 108),(R u108 Z588 108)⟩,⟨(R u84 Z1429 84),(R (R Z5640 u32 32) u96 96),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R Z2450 u127 127),(R Z6322 u99 99),(R Z2450 u127 127),(R Z2450 u127 127)⟩,⟨Z3489,Z7536,Z3489,Z3489⟩⟩,⟨⟨Z795,(R Z5306 u127 127),Z795,Z795⟩,⟨Z1757,Z5804,Z1757,Z1757⟩,⟨Z2671,Z6500,Z2671,Z2671⟩,⟨Z3735,(R (R Z7780 u99 99) u116 116),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3786,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z849 65),(R (R Z5347 u32 32) u96 96),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1885,(R (R Z5834 u117 117) u127 127),Z1885,Z1885⟩,⟨Z2826,(R Z6548 u28 28),Z2826,Z2826⟩⟩,⟨⟨(R u71 Z322 71),Z4602,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R Z1046 u5 5) u23 23),(R Z5469 u117 117),(R (R Z1046 u5 5) u23 23),(R (R Z1046 u5 5) u23 23)⟩,⟨(R u100 Z2061 100),Z6034,(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6839 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z489,(R Z4893 u127 127),Z489,Z489⟩,⟨(R u121 Z1270 121),(R (R Z5582 u93 93) u117 117),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u108 (R u100 Z2285 100) 108),(R Z6194 u28 28),(R u108 (R u100 Z2285 100) 108),(R u108 (R u100 Z2285 100) 108)⟩,⟨Z3339,(R (R Z7250 u28 28) u99 99),Z3339,Z3339⟩⟩,⟨⟨(R Z647 u69 69),(R (R Z5209 u32 32) u96 96),(R Z647 u69 69),(R Z647 u69 69)⟩,⟨(R (R (R Z1577 u15 15) u23 23) u32 32),Z5741,(R (R (R Z1577 u15 15) u23 23) u32 32),(R (R (R Z1577 u15 15) u23 23) u32 32)⟩,⟨Z2507,(R Z6376 u99 99),Z2507,Z2507⟩,⟨Z3551,Z7622,Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3833,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z894 84),(R Z5381 u127 127),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1928,(R (R Z5859 u117 117) u127 127),Z1928,Z1928⟩,⟨(R (R Z2875 u117 117) u127 127),(R Z6596 u116 116),(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z4786 u32 32) u96 96),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u30 Z1087 30),Z5500,(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨(R u57 Z2097 57),(R Z6074 u99 99),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u121 Z3047 121),Z6889,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z535,Z4950,Z535,Z535⟩,⟨(R Z1339 u94 94),(R (R Z5612 u32 32) u96 96),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u126 Z2380 126),Z6248,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3385,(R (R Z7360 u28 28) u116 116),Z3385,Z3385⟩⟩,⟨⟨Z689,(R (R Z5242 u32 32) u96 96),Z689,Z689⟩,⟨(R u65 Z1695 65),Z5766,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2581 u54 54) u58 58),Z6420,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3635,(R Z7735 u28 28),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3880,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z932,(R Z5407 u127 127),Z932,Z932⟩,⟨Z1973,Z5962,Z1973,Z1973⟩,⟨Z2914,(R (R Z6646 u99 99) u116 116),Z2914,Z2914⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4833 u32 32) u96 96),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u71 Z1161 71),(R (R (R (R Z5520 u32 32) u93 93) u96 96) u127 127),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R Z2160 u44 44) u58 58),Z6120,(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,⟨(R u126 Z3197 126),(R Z6992 u28 28),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z573,(R (R Z4983 u32 32) u96 96),Z573,Z573⟩,⟨Z1384,(R (R (R Z5628 u32 32) u96 96) u117 117),Z1384,Z1384⟩,⟨Z2418,Z6298,Z2418,Z2418⟩,⟨Z3443,(R Z7491 u28 28),Z3443,Z3443⟩⟩,⟨⟨(R u71 Z748 71),Z5285,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u100 Z1740 100),Z5790,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨Z2634,(R Z6456 u28 28),Z2634,Z2634⟩,⟨Z3692,(R (R Z7761 u28 28) u116 116),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R (R Z270 u5 5) u8 8),(R Z4402 u93 93),(R (R Z270 u5 5) u8 8),(R (R Z270 u5 5) u8 8)⟩,⟨(R u84 Z1002 84),(R (R Z5433 u32 32) u96 96),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u71 Z2012 71),Z5996,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z2949 121),(R Z6704 u116 116),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z462,Z4868,Z462,Z462⟩,⟨(R u84 Z1209 84),(R Z5560 u93 93),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R Z2213 u44 44),Z6160,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨(R u126 Z3304 126),(R Z7132 u28 28),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨(R u108 Z592 108),(R Z5035 u127 127),(R u108 Z592 108),(R u108 Z592 108)⟩,⟨(R u30 Z1449 30),(R (R Z5644 u32 32) u96 96),(R u30 Z1449 30),(R u30 Z1449 30)⟩,⟨Z2454,Z6330,Z2454,Z2454⟩,⟨Z3496,(R Z7578 u28 28),Z3496,Z3496⟩⟩,⟨⟨Z806,Z5310,Z806,Z806⟩,⟨Z1782,Z5809,Z1782,Z1782⟩,⟨(R (R Z2691 u20 20) u36 36),(R Z6508 u99 99),(R (R Z2691 u20 20) u36 36),(R (R Z2691 u20 20) u36 36)⟩,⟨Z3750,(R Z7794 u116 116),Z3750,Z3750⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3799,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z856 65),(R (R (R Z5351 u32 32) u96 96) u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1897 u5 5),Z5841,(R Z1897 u5 5),(R Z1897 u5 5)⟩,⟨Z2833,(R Z6560 u28 28),Z2833,Z2833⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4738 u32 32) u96 96),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R Z1070 u69 69) u93 93),Z5479,(R (R Z1070 u69 69) u93 93),(R (R Z1070 u69 69) u93 93)⟩,⟨(R u100 Z2069 100),Z6044,(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨Z3018,(R Z6845 u28 28),Z3018,Z3018⟩⟩,⟨⟨Z493,(R Z4899 u117 117),Z493,Z493⟩,⟨(R Z1282 u93 93),(R (R Z5586 u93 93) u127 127),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨Z2295,(R Z6206 u99 99),Z2295,Z2295⟩,⟨Z3353,(R Z7256 u28 28),Z3353,Z3353⟩⟩,⟨⟨Z652,(R Z5227 u93 93),Z652,Z652⟩,⟨(R (R (R Z1601 u93 93) u96 96) u127 127),(R Z5746 u127 127),(R (R (R Z1601 u93 93) u96 96) u127 127),(R (R (R Z1601 u93 93) u96 96) u127 127)⟩,⟨(R u57 Z2518 57),Z6392,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3575,(R Z7641 u116 116),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3841,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z901 84),(R Z5389 u127 127),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1951,(R Z5863 u117 117),Z1951,Z1951⟩,⟨Z2884,(R Z6604 u99 99),Z2884,Z2884⟩⟩,⟨⟨(R u1 Z392 1),Z4796,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1105,Z5506,Z1105,Z1105⟩,⟨(R u121 Z2115 121),Z6084,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z3060 121),Z6893,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z543,Z4961,Z543,Z543⟩,⟨Z1360,(R (R (R Z5616 u32 32) u96 96) u127 127),Z1360,Z1360⟩,⟨(R u126 Z2390 126),Z6258,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3412,(R Z7413 u28 28),Z3412,Z3412⟩⟩,⟨⟨(R Z699 u94 94),(R (R (R Z5246 u32 32) u96 96) u127 127),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1712,Z5777,Z1712,Z1712⟩,⟨(R Z2607 u116 116),Z6428,(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3645,(R Z7740 u28 28),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R (R (R Z163 u3 3) u8 8) u36 36),Z3884,(R (R (R Z163 u3 3) u8 8) u36 36),(R (R (R Z163 u3 3) u8 8) u36 36)⟩,⟨(R (R (R Z942 u3 3) u20 20) u23 23),(R Z5411 u127 127),(R (R (R Z942 u3 3) u20 20) u23 23),(R (R (R Z942 u3 3) u20 20) u23 23)⟩,⟨Z1977,Z5972,Z1977,Z1977⟩,⟨(R Z2926 u116 116),Z6654,(R Z2926 u116 116),(R Z2926 u116 116)⟩⟩,⟨⟨Z443,(R (R (R Z4837 u32 32) u96 96) u127 127),Z443,Z443⟩,⟨(R u71 Z1169 71),(R (R Z5538 u93 93) u117 117),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2171,(R Z6130 u28 28),Z2171,Z2171⟩,⟨(R u126 Z3202 126),(R (R Z6999 u28 28) u116 116),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z577,(R (R (R Z4987 u32 32) u96 96) u117 117),Z577,Z577⟩,⟨Z1390,(R (R Z5632 u32 32) u96 96),Z1390,Z1390⟩,⟨Z2429,Z6306,Z2429,Z2429⟩,⟨Z3449,(R Z7520 u116 116),Z3449,Z3449⟩⟩,⟨⟨Z758,Z5290,Z758,Z758⟩,⟨(R u100 Z1749 100),Z5794,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R (R Z2660 u99 99) u116 116),Z6472,(R (R Z2660 u99 99) u116 116),(R (R Z2660 u99 99) u116 116)⟩,⟨Z3710,(R (R Z7768 u28 28) u116 116),Z3710,Z3710⟩⟩⟩,⟨⟨⟨Z290,(R (R Z4434 u32 32) u96 96),Z290,Z290⟩,⟨(R u84 Z1010 84),(R (R Z5437 u32 32) u96 96),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u71 Z2023 71),Z6006,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2953 121),(R Z6712 u116 116),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z473,(R Z4875 u127 127),Z473,Z473⟩,⟨(R u84 Z1221 84),(R (R Z5565 u93 93) u127 127),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u108 Z2225 108),Z6168,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3319,(R Z7138 u99 99),Z3319,Z3319⟩⟩,⟨⟨Z606,Z5048,Z606,Z606⟩,⟨Z1461,(R (R (R Z5648 u32 32) u96 96) u117 117),Z1461,Z1461⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),Z6348,(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,⟨Z3503,(R Z7591 u28 28),Z3503,Z3503⟩⟩,⟨⟨Z811,Z5320,Z811,Z811⟩,⟨(R (R Z1790 u3 3) u36 36),(R Z5816 u127 127),(R (R Z1790 u3 3) u36 36),(R (R Z1790 u3 3) u36 36)⟩,⟨Z2738,Z6516,Z2738,Z2738⟩,⟨Z3757,(R Z7822 u99 99),Z3757,Z3757⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3763,(R (R Z7832 u99 99) u116 116),(R u1 Z7 1)⟩,⟨(R u1 Z827 1),(R Z5338 u93 93),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u108 (R u100 Z1862 100) 108),Z5825,(R u108 (R u100 Z1862 100) 108),(R u108 (R u100 Z1862 100) 108)⟩,⟨(R u126 Z2812 126),Z6532,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R Z295 u69 69),(R (R (R Z4454 u32 32) u96 96) u117 117),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R (R u84 Z1020 84) u116 116),(R (R (R Z5442 u32 32) u96 96) u127 127),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R (R Z2052 u8 8) u36 36),Z6020,(R (R Z2052 u8 8) u36 36),(R (R Z2052 u8 8) u36 36)⟩,⟨(R u121 Z2958 121),Z6761,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z482,Z4884,Z482,Z482⟩,⟨(R u57 Z1239 57),(R Z5572 u93 93),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u108 (R u100 Z2273 100) 108),Z6180,(R u108 (R u100 Z2273 100) 108),(R u108 (R u100 Z2273 100) 108)⟩,⟨Z3325,(R Z7200 u116 116),Z3325,Z3325⟩⟩,⟨⟨(R (R Z623 u5 5) u15 15),(R Z5055 u127 127),(R (R Z623 u5 5) u15 15),(R (R Z623 u5 5) u15 15)⟩,⟨(R u62 (R u30 Z1518 30) 62),Z5712,(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨Z2489,Z6358,Z2489,Z2489⟩,⟨Z3521,Z7597,Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z35,Z3818,Z35,Z35⟩,⟨Z884,(R Z5372 u127 127),Z884,Z884⟩,⟨(R Z1919 u69 69),(R Z5852 u127 127),(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R Z2849 u23 23),Z6572,(R Z2849 u23 23),(R Z2849 u23 23)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4747 u117 117),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1076,Z5488,Z1076,Z1076⟩,⟨Z2080,Z6056,Z2080,Z2080⟩,⟨(R u57 Z3029 57),(R Z6854 u116 116),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R (R Z519 u3 3) u15 15),Z4928,(R (R Z519 u3 3) u15 15),(R (R Z519 u3 3) u15 15)⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R Z5603 u32 32) u96 96),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2323,Z6224,Z2323,Z2323⟩,⟨Z3373,Z7280,Z3373,Z3373⟩⟩,⟨⟨Z663,(R Z5233 u93 93),Z663,Z663⟩,⟨Z1659,(R Z5751 u127 127),Z1659,Z1659⟩,⟨(R u121 Z2542 121),Z6406,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3609,Z7659,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3861,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z906 84),Z5397,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1960,(R Z5868 u127 127),Z1960,Z1960⟩,⟨(R (R Z2900 u54 54) u64 64),(R Z6622 u116 116),(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4819 u93 93),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1121,(R (R (R Z5513 u32 32) u93 93) u96 96),Z1121,Z1121⟩,⟨(R u121 Z2125 121),Z6104,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R Z6899 u116 116),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z548,(R (R Z4975 u93 93) u117 117),Z548,Z548⟩,⟨(R Z1366 u28 28),(R (R (R Z5621 u32 32) u96 96) u117 117),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2402,Z6276,Z2402,Z2402⟩,⟨Z3425,(R Z7448 u28 28),Z3425,Z3425⟩⟩,⟨⟨(R u71 Z733 71),Z5270,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1731,(R Z5783 u117 117),Z1731,Z1731⟩,⟨Z2613,(R Z6442 u116 116),Z2613,Z2613⟩,⟨Z3663,(R (R Z7749 u28 28) u99 99),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u84 Z184 84),(R (R Z4262 u32 32) u96 96),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u84 Z950 84),(R Z5422 u93 93),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u7 Z1990 7),Z5982,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2939 57),Z6672,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z454,Z4861,Z454,Z454⟩,⟨Z1177,(R Z5549 u93 93),Z1177,Z1177⟩,⟨Z2200,Z6140,Z2200,Z2200⟩,⟨Z3231,(R Z7043 u28 28),Z3231,Z3231⟩⟩,⟨⟨Z584,Z5015,Z584,Z584⟩,⟨Z1423,(R (R (R Z5637 u32 32) u96 96) u127 127),Z1423,Z1423⟩,⟨Z2440,Z6316,Z2440,Z2440⟩,⟨Z3475,Z7531,Z3475,Z3475⟩⟩,⟨⟨(R (R (R Z783 u8 8) u15 15) u32 32),(R Z5303 u117 117),(R (R (R Z783 u8 8) u15 15) u32 32),(R (R (R Z783 u8 8) u15 15) u32 32)⟩,⟨(R u100 Z1754 100),Z5799,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R Z2665 u99 99),Z6492,(R Z2665 u99 99),(R Z2665 u99 99)⟩,⟨Z3719,Z7775,Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z3780,(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨(R u65 Z843 65),(R (R Z5344 u32 32) u96 96),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1876,(R Z5831 u127 127),Z1876,Z1876⟩,⟨(R u126 Z2818 126),(R (R Z6542 u28 28) u99 99),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 Z319 71),Z4554,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1032,(R Z5460 u117 117),Z1032,Z1032⟩,⟨(R (R Z2056 u8 8) u36 36),Z6028,(R (R Z2056 u8 8) u36 36),(R (R Z2056 u8 8) u36 36)⟩,⟨(R u121 Z2962 121),(R Z6796 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z486,(R Z4890 u117 117),Z486,Z486⟩,⟨(R u57 Z1250 57),(R Z5579 u93 93),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u108 (R u100 Z2279 100) 108),Z6188,(R u108 (R u100 Z2279 100) 108),(R u108 (R u100 Z2279 100) 108)⟩,⟨Z3333,Z7224,Z3333,Z3333⟩⟩,⟨⟨Z632,Z5203,Z632,Z632⟩,⟨Z1553,(R Z5731 u127 127),Z1553,Z1553⟩,⟨(R u108 Z2498 108),Z6368,(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨Z3547,(R Z7615 u99 99),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3827,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z890 u20 20),(R Z5378 u117 117),(R Z890 u20 20),(R Z890 u20 20)⟩,⟨(R (R Z1923 u69 69) u117 117),(R Z5856 u127 127),(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,⟨(R (R Z2872 u117 117) u127 127),Z6584,(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4771 u32 32) u96 96),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u30 Z1081 30),Z5496,(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨(R u57 Z2091 57),(R Z6064 u28 28),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u57 Z3033 57),Z6886,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z529,Z4947,Z529,Z529⟩,⟨(R Z1336 u94 94),(R (R Z5608 u32 32) u96 96),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2345,Z6236,Z2345,Z2345⟩,⟨Z3380,(R Z7353 u28 28),Z3380,Z3380⟩⟩,⟨⟨Z680,(R (R Z5238 u32 32) u96 96),Z680,Z680⟩,⟨(R u1 Z1672 1),(R Z5757 u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2560,Z6414,Z2560,Z2560⟩,⟨Z3620,Z7704,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3866,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z910,Z5403,Z910,Z910⟩,⟨Z1969,Z5956,Z1969,Z1969⟩,⟨Z2908,(R Z6636 u99 99),Z2908,Z2908⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4829 u32 32) u96 96),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1127 u94 94),(R (R (R (R Z5517 u32 32) u93 93) u96 96) u117 117),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2145,Z6114,Z2145,Z2145⟩,⟨(R Z3119 u116 116),(R Z6961 u28 28),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R (R Z570 u28 28) u44 44),(R (R Z4980 u32 32) u96 96),(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨Z1373,(R (R Z5625 u32 32) u96 96),Z1373,Z1373⟩,⟨Z2412,Z6292,Z2412,Z2412⟩,⟨Z3434,Z7453,Z3434,Z3434⟩⟩,⟨⟨(R u71 Z742 71),Z5280,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1736 u36 36),(R Z5787 u127 127),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2623,Z6450,Z2623,Z2623⟩,⟨Z3689,(R Z7754 u28 28),Z3689,Z3689⟩⟩⟩,⟨⟨⟨Z267,Z4350,Z267,Z267⟩,⟨(R u84 Z998 84),(R (R Z5427 u93 93) u117 117),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u7 Z1996 7),(R Z5990 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z2946 57),Z6686,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z459,Z4865,Z459,Z459⟩,⟨(R (R (R Z1205 u8 8) u20 20) u23 23),(R Z5557 u93 93),(R (R (R Z1205 u8 8) u20 20) u23 23),(R (R (R Z1205 u8 8) u20 20) u23 23)⟩,⟨Z2207,Z6150,Z2207,Z2207⟩,⟨(R Z3237 u61 61),(R Z7097 u28 28),(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨Z589,Z5019,Z589,Z589⟩,⟨(R u84 Z1434 84),(R (R Z5641 u32 32) u96 96),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R Z2451 u127 127),(R Z6324 u99 99),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3491,(R Z7537 u116 116),Z3491,Z3491⟩⟩,⟨⟨Z797,(R Z5307 u117 117),Z797,Z797⟩,⟨Z1758,Z5805,Z1758,Z1758⟩,⟨Z2677,Z6502,Z2677,Z2677⟩,⟨Z3737,Z7784,Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3789,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z851 65),(R (R (R Z5348 u32 32) u96 96) u117 117),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1888,(R Z5836 u127 127),Z1888,Z1888⟩,⟨Z2827,(R Z6550 u28 28),Z2827,Z2827⟩⟩,⟨⟨(R u71 Z327 71),Z4630,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R Z1047 u5 5) u23 23),Z5471,(R (R Z1047 u5 5) u23 23),(R (R Z1047 u5 5) u23 23)⟩,⟨(R u100 Z2062 100),Z6036,(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6840 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z490,Z4895,Z490,Z490⟩,⟨(R u121 Z1271 121),(R (R (R Z5583 u93 93) u117 117) u127 127),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u108 (R u100 Z2286 100) 108),(R Z6196 u28 28),(R u108 (R u100 Z2286 100) 108),(R u108 (R u100 Z2286 100) 108)⟩,⟨Z3341,(R Z7252 u28 28),Z3341,Z3341⟩⟩,⟨⟨(R (R Z649 u69 69) u93 93),(R (R (R Z5222 u32 32) u93 93) u96 96),(R (R Z649 u69 69) u93 93),(R (R Z649 u69 69) u93 93)⟩,⟨(R (R (R Z1578 u15 15) u23 23) u32 32),(R Z5743 u117 117),(R (R (R Z1578 u15 15) u23 23) u32 32),(R (R (R Z1578 u15 15) u23 23) u32 32)⟩,⟨(R u57 Z2509 57),Z6380,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3564,Z7624,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3835,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z895,Z5382,Z895,Z895⟩,⟨Z1931,Z5860,Z1931,Z1931⟩,⟨(R Z2876 u127 127),Z6598,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u71 Z370 71),Z4793,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1088,Z5501,Z1088,Z1088⟩,⟨(R u57 Z2099 57),(R Z6076 u99 99),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u121 Z3048 121),Z6890,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z538,(R Z4951 u127 127),Z538,Z538⟩,⟨(R Z1340 u94 94),(R (R (R Z5613 u32 32) u96 96) u117 117),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R u126 Z2382 126),Z6252,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3386,(R (R Z7381 u99 99) u116 116),Z3386,Z3386⟩⟩,⟨⟨Z691,(R (R (R Z5243 u32 32) u96 96) u117 117),Z691,Z691⟩,⟨(R u65 Z1703 65),Z5769,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2582 u54 54) u58 58),(R Z6422 u99 99),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3641,(R Z7736 u28 28),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3881,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R (R Z938 u3 3) u20 20) u23 23),(R Z5408 u117 117),(R (R (R Z938 u3 3) u20 20) u23 23),(R (R (R Z938 u3 3) u20 20) u23 23)⟩,⟨Z1974,Z5964,Z1974,Z1974⟩,⟨Z2920,(R (R Z6648 u99 99) u116 116),Z2920,Z2920⟩⟩,⟨⟨Z436,(R (R (R Z4834 u32 32) u96 96) u117 117),Z436,Z436⟩,⟨(R u71 Z1163 71),(R Z5534 u93 93),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6124,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u126 Z3198 126),(R Z6993 u28 28),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z574,(R (R Z4984 u32 32) u96 96),Z574,Z574⟩,⟨Z1386,(R (R Z5629 u32 32) u96 96),Z1386,Z1386⟩,⟨(R Z2423 u15 15),Z6300,(R Z2423 u15 15),(R Z2423 u15 15)⟩,⟨Z3445,Z7492,Z3445,Z3445⟩⟩,⟨⟨(R u71 Z749 71),Z5286,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u100 Z1741 100),Z5791,(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨Z2635,Z6460,Z2635,Z2635⟩,⟨Z3696,(R Z7762 u28 28),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R (R Z271 u5 5) u8 8),(R (R Z4418 u93 93) u127 127),(R (R Z271 u5 5) u8 8),(R (R Z271 u5 5) u8 8)⟩,⟨(R u84 Z1004 84),(R (R Z5434 u32 32) u96 96),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u71 Z2013 71),Z5998,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z2950 121),Z6706,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z467,Z4869,Z467,Z467⟩,⟨Z1212,(R Z5561 u93 93),Z1212,Z1212⟩,⟨(R u108 Z2219 108),(R Z6162 u116 116),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R (R Z3315 u96 96) u127 127),(R Z7134 u28 28),(R (R Z3315 u96 96) u127 127),(R (R Z3315 u96 96) u127 127)⟩⟩,⟨⟨Z593,Z5042,Z593,Z593⟩,⟨(R u30 Z1450 30),(R (R Z5645 u32 32) u96 96),(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨Z2463,Z6332,Z2463,Z2463⟩,⟨Z3498,(R Z7588 u28 28),Z3498,Z3498⟩⟩,⟨⟨(R Z807 u96 96),(R Z5311 u127 127),(R Z807 u96 96),(R Z807 u96 96)⟩,⟨(R (R Z1787 u3 3) u36 36),(R Z5810 u127 127),(R (R Z1787 u3 3) u36 36),(R (R Z1787 u3 3) u36 36)⟩,⟨(R (R Z2692 u20 20) u36 36),Z6510,(R (R Z2692 u20 20) u36 36),(R (R Z2692 u20 20) u36 36)⟩,⟨Z3752,Z7795,Z3752,Z3752⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3800,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z859,Z5363,Z859,Z859⟩,⟨Z1898,(R Z5842 u127 127),Z1898,Z1898⟩,⟨Z2836,(R (R Z6562 u28 28) u116 116),Z2836,Z2836⟩⟩,⟨⟨(R u71 Z331 71),Z4742,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R Z1072 u69 69) u117 117),(R Z5480 u127 127),(R (R Z1072 u69 69) u117 117),(R (R Z1072 u69 69) u117 117)⟩,⟨Z2070,Z6046,Z2070,Z2070⟩,⟨(R u57 Z3019 57),(R (R Z6846 u28 28) u116 116),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z503,Z4901,Z503,Z503⟩,⟨Z1288,(R (R Z5598 u32 32) u96 96),Z1288,Z1288⟩,⟨Z2308,(R Z6208 u99 99),Z2308,Z2308⟩,⟨Z3355,Z7260,Z3355,Z3355⟩⟩,⟨⟨Z653,(R Z5228 u93 93),Z653,Z653⟩,⟨(R (R (R Z1602 u93 93) u96 96) u127 127),(R Z5747 u117 117),(R (R (R Z1602 u93 93) u96 96) u127 127),(R (R (R Z1602 u93 93) u96 96) u127 127)⟩,⟨(R u57 Z2522 57),(R Z6394 u116 116),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3579,(R Z7643 u28 28),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3854,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z902 84),Z5390,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1953,(R Z5864 u117 117),Z1953,Z1953⟩,⟨Z2885,Z6610,Z2885,Z2885⟩⟩,⟨⟨(R u1 Z398 1),Z4797,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1106,(R Z5508 u127 127),Z1106,Z1106⟩,⟨(R u121 Z2117 121),Z6092,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R Z3069 u127 127),(R Z6894 u99 99),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨Z544,(R (R (R Z4966 u32 32) u93 93) u96 96),Z544,Z544⟩,⟨(R Z1362 u28 28),(R (R Z5617 u32 32) u96 96),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u126 Z2391 126),Z6260,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3413,Z7420,Z3413,Z3413⟩⟩,⟨⟨(R Z701 u94 94),Z5260,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1718,(R Z5779 u117 117),Z1718,Z1718⟩,⟨(R Z2608 u116 116),Z6430,(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3647,(R Z7742 u28 28),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R (R (R (R Z164 u3 3) u8 8) u20 20) u36 36),Z3885,(R (R (R (R Z164 u3 3) u8 8) u20 20) u36 36),(R (R (R (R Z164 u3 3) u8 8) u20 20) u36 36)⟩,⟨(R (R Z943 u3 3) u23 23),Z5415,(R (R Z943 u3 3) u23 23),(R (R Z943 u3 3) u23 23)⟩,⟨(R u7 Z1981 7),Z5974,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R Z2927 u116 116),Z6656,(R Z2927 u116 116),(R Z2927 u116 116)⟩⟩,⟨⟨Z444,Z4853,Z444,Z444⟩,⟨(R u71 Z1171 71),(R Z5540 u93 93),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u108 Z2175 108),(R Z6132 u28 28),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u126 Z3204 126),Z7001,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z578,(R (R Z4988 u32 32) u96 96),Z578,Z578⟩,⟨Z1391,(R (R Z5633 u32 32) u96 96),Z1391,Z1391⟩,⟨Z2431,Z6308,Z2431,Z2431⟩,⟨Z3469,(R Z7522 u28 28),Z3469,Z3469⟩⟩,⟨⟨Z771,(R Z5291 u127 127),Z771,Z771⟩,⟨(R u100 Z1750 100),(R Z5795 u127 127),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R Z2661 u116 116),Z6476,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3712,(R Z7769 u99 99),Z3712,Z3712⟩⟩⟩,⟨⟨⟨Z291,(R (R Z4438 u32 32) u96 96),Z291,Z291⟩,⟨(R u84 Z1013 84),(R (R Z5438 u32 32) u96 96),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R Z2024 u99 99),Z6008,(R Z2024 u99 99),(R Z2024 u99 99)⟩,⟨(R u121 Z2954 121),Z6713,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z476,Z4876,Z476,Z476⟩,⟨Z1224,(R Z5566 u93 93),Z1224,Z1224⟩,⟨Z2228,Z6172,Z2228,Z2228⟩,⟨Z3320,(R Z7143 u116 116),Z3320,Z3320⟩⟩,⟨⟨Z609,(R Z5050 u127 127),Z609,Z609⟩,⟨(R Z1473 u61 61),(R (R (R (R Z5649 u32 32) u96 96) u117 117) u127 127),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R u108 Z2481 108),Z6350,(R u108 Z2481 108),(R u108 Z2481 108)⟩,⟨Z3505,(R Z7592 u28 28),Z3505,Z3505⟩⟩,⟨⟨(R u1 Z814 1),(R (R (R Z5327 u32 32) u93 93) u96 96),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1791 u3 3),Z5817,(R Z1791 u3 3),(R Z1791 u3 3)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6522,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3758,(R Z7824 u99 99),Z3758,Z3758⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3775,(R Z7842 u116 116),(R u1 Z15 1)⟩,⟨(R u1 Z828 1),(R (R Z5341 u32 32) u96 96),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R (R u100 (R Z1867 u99 99) 100) u116 116),(R Z5827 u127 127),(R (R u100 (R Z1867 u99 99) 100) u116 116),(R (R u100 (R Z1867 u99 99) 100) u116 116)⟩,⟨(R u126 Z2813 126),(R Z6534 u28 28),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R Z296 u69 69),(R (R Z4458 u32 32) u96 96),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R (R u84 Z1021 84) u116 116),Z5455,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R (R Z2053 u8 8) u36 36),(R Z6022 u116 116),(R (R Z2053 u8 8) u36 36),(R (R Z2053 u8 8) u36 36)⟩,⟨(R u121 Z2959 121),(R Z6769 u28 28),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z483,Z4887,Z483,Z483⟩,⟨(R u57 Z1242 57),(R (R Z5573 u93 93) u117 117),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u108 Z2274 108),Z6182,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3326,(R Z7205 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R (R Z625 u5 5) u15 15),(R Z5056 u127 127),(R (R Z625 u5 5) u15 15),(R (R Z625 u5 5) u15 15)⟩,⟨(R u62 (R u30 Z1519 30) 62),Z5717,(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨(R u108 Z2491 108),Z6360,(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨Z3524,(R Z7603 u116 116),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3823,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z885 u20 20),Z5375,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R (R Z1920 u69 69) u117 117),(R Z5853 u117 117),(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,⟨(R Z2850 u23 23),(R Z6574 u99 99),(R Z2850 u23 23),(R Z2850 u23 23)⟩⟩,⟨⟨(R u71 Z363 71),Z4748,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1077,Z5492,Z1077,Z1077⟩,⟨Z2083,Z6058,Z2083,Z2083⟩,⟨(R u57 Z3030 57),Z6855,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z520,Z4935,Z520,Z520⟩,⟨Z1317,(R (R (R Z5604 u32 32) u96 96) u117 117),Z1317,Z1317⟩,⟨Z2336,(R Z6226 u116 116),Z2336,Z2336⟩,⟨Z3375,Z7284,Z3375,Z3375⟩⟩,⟨⟨(R u30 Z664 30),(R (R Z5234 u93 93) u127 127),(R u30 Z664 30),(R u30 Z664 30)⟩,⟨(R u1 Z1663 1),(R Z5752 u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2547 121),Z6408,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3610,(R Z7688 u28 28),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3862,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z907,Z5398,Z907,Z907⟩,⟨Z1963,(R Z5869 u117 117),Z1963,Z1963⟩,⟨(R (R Z2902 u54 54) u64 64),Z6628,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4824 u93 93),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1123 u94 94),(R (R (R Z5514 u32 32) u93 93) u96 96),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u121 Z2126 121),Z6108,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),Z6900,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z551,(R Z4976 u93 93),Z551,Z551⟩,⟨Z1367,(R (R Z5622 u32 32) u96 96),Z1367,Z1367⟩,⟨Z2404,Z6284,Z2404,Z2404⟩,⟨Z3427,(R Z7450 u28 28),Z3427,Z3427⟩⟩,⟨⟨(R u71 Z736 71),Z5275,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1732,(R Z5784 u117 117),Z1732,Z1732⟩,⟨Z2616,(R Z6444 u116 116),Z2616,Z2616⟩,⟨Z3665,(R (R Z7751 u28 28) u99 99),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u100 (R u84 Z186 84) 100),(R (R Z4318 u32 32) u96 96),(R u100 (R u84 Z186 84) 100),(R u100 (R u84 Z186 84) 100)⟩,⟨(R u84 Z952 84),(R Z5423 u93 93),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u7 Z1992 7),Z5984,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2940 57),Z6680,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z455,Z4862,Z455,Z455⟩,⟨Z1182,(R (R Z5550 u93 93) u127 127),Z1182,Z1182⟩,⟨Z2202,(R Z6142 u99 99),Z2202,Z2202⟩,⟨(R (R Z3232 u61 61) u64 64),Z7050,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u108 Z585 108),Z5016,(R u108 Z585 108),(R u108 Z585 108)⟩,⟨Z1424,(R (R Z5638 u32 32) u96 96),Z1424,Z1424⟩,⟨(R Z2448 u127 127),Z6318,(R Z2448 u127 127),(R Z2448 u127 127)⟩,⟨Z3486,(R Z7532 u99 99),Z3486,Z3486⟩⟩,⟨⟨Z785,Z5304,Z785,Z785⟩,⟨Z1755,Z5800,Z1755,Z1755⟩,⟨Z2667,(R Z6494 u28 28),Z2667,Z2667⟩,⟨Z3722,(R Z7777 u99 99),Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3782,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u65 Z845 65),(R (R Z5345 u32 32) u96 96),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1879,(R Z5832 u117 117),Z1879,Z1879⟩,⟨(R Z2821 u117 117),(R (R Z6544 u28 28) u99 99),(R Z2821 u117 117),(R Z2821 u117 117)⟩⟩,⟨⟨(R u71 Z320 71),Z4590,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1041,Z5462,Z1041,Z1041⟩,⟨(R u100 Z2057 100),Z6030,(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨(R u121 Z2963 121),(R Z6808 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z487,Z4891,Z487,Z487⟩,⟨(R u57 Z1253 57),(R (R Z5580 u93 93) u127 127),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u108 (R u100 Z2282 100) 108),Z6190,(R u108 (R u100 Z2282 100) 108),(R u108 (R u100 Z2282 100) 108)⟩,⟨Z3335,(R Z7248 u28 28),Z3335,Z3335⟩⟩,⟨⟨Z638,Z5206,Z638,Z638⟩,⟨Z1566,Z5738,Z1566,Z1566⟩,⟨(R u108 Z2499 108),Z6370,(R u108 Z2499 108),(R u108 Z2499 108)⟩,⟨Z3548,(R (R Z7616 u99 99) u116 116),Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3829,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z891 84),Z5379,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1924,(R Z5857 u117 117),Z1924,Z1924⟩,⟨(R (R Z2873 u117 117) u127 127),Z6592,(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4780 u117 117),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1082,Z5497,Z1082,Z1082⟩,⟨(R u57 Z2093 57),Z6068,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u57 Z3034 57),Z6887,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z531,(R Z4948 u117 117),Z531,Z531⟩,⟨(R Z1337 u94 94),(R (R Z5610 u32 32) u96 96),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2346,Z6240,Z2346,Z2346⟩,⟨Z3382,(R Z7354 u28 28),Z3382,Z3382⟩⟩,⟨⟨Z683,(R (R Z5240 u32 32) u96 96),Z683,Z683⟩,⟨(R u65 Z1692 65),Z5759,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2570,Z6416,Z2570,Z2570⟩,⟨Z3632,(R Z7733 u28 28),Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z87,Z3868,Z87,Z87⟩,⟨Z915,Z5405,Z915,Z915⟩,⟨Z1971,Z5958,Z1971,Z1971⟩,⟨Z2912,(R Z6642 u99 99),Z2912,Z2912⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4830 u32 32) u96 96),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1128 u94 94),(R (R (R Z5518 u32 32) u93 93) u96 96),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z6116,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6980 u116 116),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R (R Z571 u28 28) u44 44),(R (R Z4981 u32 32) u96 96),(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨Z1375,(R (R Z5626 u32 32) u96 96),Z1375,Z1375⟩,⟨Z2413,Z6294,Z2413,Z2413⟩,⟨Z3437,Z7456,Z3437,Z3437⟩⟩,⟨⟨(R u71 Z745 71),Z5283,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1738 u36 36),(R Z5788 u127 127),(R Z1738 u36 36),(R Z1738 u36 36)⟩,⟨Z2629,Z6452,Z2629,Z2629⟩,⟨Z3690,(R (R Z7757 u28 28) u116 116),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R (R Z268 u5 5) u8 8),(R (R (R Z4370 u32 32) u93 93) u96 96),(R (R Z268 u5 5) u8 8),(R (R Z268 u5 5) u8 8)⟩,⟨(R u84 Z999 84),(R (R Z5430 u93 93) u127 127),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u7 Z1997 7),(R Z5992 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z2947 57),Z6688,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z460,Z4866,Z460,Z460⟩,⟨(R (R (R Z1206 u8 8) u23 23) u32 32),(R (R Z5558 u93 93) u127 127),(R (R (R Z1206 u8 8) u23 23) u32 32),(R (R (R Z1206 u8 8) u23 23) u32 32)⟩,⟨(R Z2210 u44 44),Z6152,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u126 Z3301 126),Z7098,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R u108 Z590 108),(R Z5020 u127 127),(R u108 Z590 108),(R u108 Z590 108)⟩,⟨(R u84 Z1435 84),(R (R (R Z5642 u32 32) u96 96) u127 127),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R Z2452 u127 127),Z6326,(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3493,Z7538,Z3493,Z3493⟩⟩,⟨⟨Z799,(R Z5308 u117 117),Z799,Z799⟩,⟨Z1763,(R Z5806 u127 127),Z1763,Z1763⟩,⟨(R (R Z2689 u20 20) u36 36),Z6504,(R (R Z2689 u20 20) u36 36),(R (R Z2689 u20 20) u36 36)⟩,⟨Z3738,Z7788,Z3738,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3793,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z853 65),(R (R Z5349 u32 32) u96 96),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1893 u5 5),(R Z5837 u127 127),(R Z1893 u5 5),(R Z1893 u5 5)⟩,⟨Z2828,(R Z6552 u28 28),Z2828,Z2828⟩⟩,⟨⟨(R u71 Z328 71),(R Z4646 u127 127),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R Z1049 u5 5) u23 23),Z5473,(R (R Z1049 u5 5) u23 23),(R (R Z1049 u5 5) u23 23)⟩,⟨(R u100 Z2067 100),Z6040,(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6842 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z491,(R Z4897 u127 127),Z491,Z491⟩,⟨(R u121 Z1276 121),(R Z5584 u93 93),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u108 (R u100 Z2288 100) 108),Z6200,(R u108 (R u100 Z2288 100) 108),(R u108 (R u100 Z2288 100) 108)⟩,⟨Z3351,(R Z7254 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R (R Z650 u69 69) u93 93),(R Z5224 u93 93),(R (R Z650 u69 69) u93 93),(R (R Z650 u69 69) u93 93)⟩,⟨(R (R Z1579 u15 15) u23 23),Z5744,(R (R Z1579 u15 15) u23 23),(R (R Z1579 u15 15) u23 23)⟩,⟨(R u57 Z2512 57),Z6382,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3572,(R Z7630 u116 116),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3837,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z897,Z5383,Z897,Z897⟩,⟨Z1937,(R Z5861 u127 127),Z1937,Z1937⟩,⟨(R (R Z2877 u117 117) u127 127),Z6600,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨Z387,Z4794,Z387,Z387⟩,⟨(R u30 Z1090 30),(R Z5502 u127 127),(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨(R u57 Z2102 57),Z6080,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z3058 121),(R Z6891 u28 28),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z540,(R (R Z4953 u32 32) u96 96),Z540,Z540⟩,⟨Z1341,(R (R Z5614 u32 32) u96 96),Z1341,Z1341⟩,⟨(R u126 Z2384 126),(R Z6254 u28 28),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3388,(R Z7401 u28 28),Z3388,Z3388⟩⟩,⟨⟨Z693,(R (R Z5244 u32 32) u96 96),Z693,Z693⟩,⟨(R u65 Z1704 65),Z5774,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z6424 u99 99),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3642,(R Z7738 u28 28),Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z141,Z3882,Z141,Z141⟩,⟨(R (R (R Z940 u3 3) u20 20) u23 23),Z5409,(R (R (R Z940 u3 3) u20 20) u23 23),(R (R (R Z940 u3 3) u20 20) u23 23)⟩,⟨Z1975,Z5966,Z1975,Z1975⟩,⟨Z2924,(R Z6650 u99 99),Z2924,Z2924⟩⟩,⟨⟨Z440,(R (R Z4835 u32 32) u96 96),Z440,Z440⟩,⟨(R u71 Z1165 71),(R Z5535 u93 93),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z6126,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨(R u126 Z3200 126),(R Z6995 u28 28),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z575,(R (R Z4985 u32 32) u96 96),Z575,Z575⟩,⟨Z1388,(R (R Z5630 u32 32) u96 96),Z1388,Z1388⟩,⟨(R Z2425 u15 15),Z6302,(R Z2425 u15 15),(R Z2425 u15 15)⟩,⟨Z3446,(R Z7510 u116 116),Z3446,Z3446⟩⟩,⟨⟨(R u71 Z751 71),Z5287,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1744,(R Z5792 u117 117),Z1744,Z1744⟩,⟨Z2652,Z6464,Z2652,Z2652⟩,⟨Z3707,(R (R Z7766 u28 28) u116 116),Z3707,Z3707⟩⟩⟩,⟨⟨⟨Z287,(R (R Z4426 u32 32) u96 96),Z287,Z287⟩,⟨(R u84 Z1007 84),(R (R Z5435 u32 32) u96 96),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u71 Z2018 71),(R Z6002 u99 99),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2951 121),Z6708,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z469,Z4870,Z469,Z469⟩,⟨(R u84 Z1215 84),(R (R Z5562 u93 93) u117 117),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u108 Z2221 108),(R Z6164 u116 116),(R u108 Z2221 108),(R u108 Z2221 108)⟩,⟨Z3317,(R (R Z7135 u28 28) u116 116),Z3317,Z3317⟩⟩,⟨⟨Z599,Z5044,Z599,Z599⟩,⟨(R u30 Z1455 30),(R (R (R Z5646 u32 32) u96 96) u127 127),(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z6340,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3500,(R Z7589 u28 28),Z3500,Z3500⟩⟩,⟨⟨(R Z809 u96 96),(R Z5312 u127 127),(R Z809 u96 96),(R Z809 u96 96)⟩,⟨(R (R Z1788 u3 3) u36 36),(R Z5812 u117 117),(R (R Z1788 u3 3) u36 36),(R (R Z1788 u3 3) u36 36)⟩,⟨Z2732,Z6512,Z2732,Z2732⟩,⟨Z3754,(R Z7796 u116 116),Z3754,Z3754⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3803,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z864,Z5366,Z864,Z864⟩,⟨Z1899,(R Z5846 u127 127),Z1899,Z1899⟩,⟨Z2837,(R (R Z6564 u28 28) u116 116),Z2837,Z2837⟩⟩,⟨⟨(R u71 Z332 71),Z4744,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R (R Z1073 u69 69) u93 93) u117 117),Z5483,(R (R (R Z1073 u69 69) u93 93) u117 117),(R (R (R Z1073 u69 69) u93 93) u117 117)⟩,⟨Z2072,Z6048,Z2072,Z2072⟩,⟨(R u57 Z3020 57),(R Z6847 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z509,(R Z4903 u127 127),Z509,Z509⟩,⟨(R u30 Z1293 30),(R (R Z5599 u32 32) u96 96),(R u30 Z1293 30),(R u30 Z1293 30)⟩,⟨Z2310,Z6212,Z2310,Z2310⟩,⟨Z3357,(R Z7263 u116 116),Z3357,Z3357⟩⟩,⟨⟨Z654,(R Z5230 u93 93),Z654,Z654⟩,⟨(R (R (R Z1603 u93 93) u96 96) u127 127),(R Z5748 u117 117),(R (R (R Z1603 u93 93) u96 96) u127 127),(R (R (R Z1603 u93 93) u96 96) u127 127)⟩,⟨(R u57 Z2524 57),(R Z6396 u116 116),(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3591,(R Z7647 u28 28),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3858,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z903 84),Z5392,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1954,(R (R Z5865 u117 117) u127 127),Z1954,Z1954⟩,⟨Z2888,Z6612,Z2888,Z2888⟩⟩,⟨⟨(R u1 Z402 1),(R Z4798 u127 127),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1108,(R (R (R Z5510 u32 32) u93 93) u96 96),Z1108,Z1108⟩,⟨(R u121 Z2119 121),(R Z6094 u116 116),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3071,Z6895,Z3071,Z3071⟩⟩,⟨⟨Z545,(R Z4968 u93 93),Z545,Z545⟩,⟨(R Z1363 u28 28),(R (R Z5618 u32 32) u96 96),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u126 Z2393 126),Z6264,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3415,(R Z7434 u28 28),Z3415,Z3415⟩⟩,⟨⟨(R Z702 u94 94),Z5263,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1720,Z5780,Z1720,Z1720⟩,⟨(R Z2610 u116 116),Z6432,(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3649,(R Z7743 u28 28),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R (R (R Z165 u3 3) u20 20) u36 36),(R (R Z3998 u32 32) u96 96),(R (R (R Z165 u3 3) u20 20) u36 36),(R (R (R Z165 u3 3) u20 20) u36 36)⟩,⟨(R u84 Z945 84),(R Z5416 u127 127),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u7 Z1984 7),Z5976,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2928,Z6664,Z2928,Z2928⟩⟩,⟨⟨Z447,Z4854,Z447,Z447⟩,⟨(R u71 Z1172 71),(R (R Z5541 u93 93) u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u108 Z2177 108),Z6134,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u126 Z3205 126),Z7006,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u108 Z579 108),(R (R Z4989 u32 32) u96 96),(R u108 Z579 108),(R u108 Z579 108)⟩,⟨Z1392,(R (R (R Z5634 u32 32) u96 96) u117 117),Z1392,Z1392⟩,⟨Z2432,(R Z6310 u28 28),Z2432,Z2432⟩,⟨Z3470,(R Z7526 u28 28),Z3470,Z3470⟩⟩,⟨⟨(R (R (R Z779 u8 8) u15 15) u32 32),Z5293,(R (R (R Z779 u8 8) u15 15) u32 32),(R (R (R Z779 u8 8) u15 15) u32 32)⟩,⟨(R u100 Z1751 100),Z5796,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R (R Z2662 u99 99) u116 116),Z6484,(R (R Z2662 u99 99) u116 116),(R (R Z2662 u99 99) u116 116)⟩,⟨Z3713,Z7771,Z3713,Z3713⟩⟩⟩,⟨⟨⟨Z292,(R (R Z4442 u32 32) u96 96),Z292,Z292⟩,⟨(R u84 Z1017 84),(R (R (R Z5439 u32 32) u96 96) u117 117),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z2030,Z6010,Z2030,Z2030⟩,⟨(R u121 Z2955 121),(R Z6738 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z477,Z4881,Z477,Z477⟩,⟨(R u84 Z1227 84),(R (R Z5568 u93 93) u117 117),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R Z2241 u99 99),Z6174,(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3321,Z7188,Z3321,Z3321⟩⟩,⟨⟨Z618,(R Z5051 u117 117),Z618,Z618⟩,⟨(R u62 (R u30 Z1507 30) 62),(R (R Z5650 u32 32) u96 96),(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨(R u108 Z2485 108),Z6352,(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3506,(R Z7594 u28 28),Z3506,Z3506⟩⟩,⟨⟨(R u1 Z817 1),(R Z5333 u93 93),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u108 (R u100 Z1855 100) 108),Z5818,(R u108 (R u100 Z1855 100) 108),(R u108 (R u100 Z1855 100) 108)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6524,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3759,(R Z7826 u99 99),Z3759,Z3759⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42822 ok42822)
