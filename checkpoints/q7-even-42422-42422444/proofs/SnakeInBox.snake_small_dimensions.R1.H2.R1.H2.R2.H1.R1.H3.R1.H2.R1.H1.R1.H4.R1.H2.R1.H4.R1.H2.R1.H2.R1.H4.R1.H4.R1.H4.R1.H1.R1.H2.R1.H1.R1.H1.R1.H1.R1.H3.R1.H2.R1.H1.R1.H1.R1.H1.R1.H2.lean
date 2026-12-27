import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s33900 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1106010) (lf 972868784883105830) (lf 90117)) (node (lf 88859811120685952352403462) (lf 954862083760619572) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 6376005711) (lf 16643981414) (lf 6376005711) (lf 6376005711)) (node (lf 7986798647) (lf 134706148212846) (lf 7986798647) (lf 7986798647))) (node (node (lf 221195) (lf 105563586084892) (lf 8191246185913173721150) (lf 221195)) (node (lf 4228243495) (lf 136351656640566) (lf 4228243495) (lf 4228243495)) (node (lf 1761367) (lf 1130525561656688652) (lf 1761367) (lf 1761367)) (node (lf 3309861) (lf 972852292208689160) (lf 3309861) (lf 3309861))) (node (node (lf 12013756563) (lf 1116998271979421736) (lf 12013756563) (lf 12013756563)) (node (lf 171531867422760) (lf 117660629893206) (lf 171531867422760) (lf 171531867422760)) (node (lf 1008928926440472734) (lf 1103490771363348516) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3440993) (lf 936825693676109836) (lf 3440993) (lf 3440993))) (node (node (lf 6375858207) (lf 1053947877464555564) (lf 6375858207) (lf 6375858207)) (node (lf 963883583311200390) (lf 1117009263874310228) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 62129856929895) (lf 138004682096688) (lf 62129856929895) (lf 62129856929895)) (node (lf 810742500255236140) (lf 127556100014102) (lf 810742500255236140) (lf 810742500255236140)))) (node (node (node (lf 1597573) (lf 864783497901178908) (lf 8191246172719034187814) (lf 1597573)) (node (lf 26940786647049) (lf 12080431156) (lf 26940786647049) (lf 26940786647049)) (node (lf 16040714439) (lf 137997836271624) (lf 16040714439) (lf 16040714439)) (node (lf 208915397509180) (lf 7305577260705321746440) (lf 208915397509180) (lf 208915397509180))) (node (node (lf 112711552835717) (lf 1008892085149630492) (lf 8191291226307494019142) (lf 112711552835717)) (node (lf 11216124826914660876304) (lf 1008922871206674490) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 1108007568621101266) (lf 1130517865612050452) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 3424565) (lf 7453376393276635529224) (lf 3424565) (lf 3424565))) (node (node (lf 12147925125) (lf 92365688356904) (lf 12147925125) (lf 12147925125)) (node (lf 4094009373) (lf 131954281152612) (lf 4094009373) (lf 4094009373)) (node (lf 6913040483) (lf 1130507971215212582) (lf 6913040483) (lf 6913040483)) (node (lf 3457387) (lf 972858889278242836) (lf 3457387) (lf 3457387))) (node (node (lf 1843345) (lf 1008900881242652716) (lf 1843345) (lf 1843345)) (node (lf 1477229060987322376) (lf 14362034262) (lf 1477229060987322376) (lf 1477229060987322376)) (node (lf 202317723467824) (lf 1103496271069052996) (lf 202317723467824) (lf 202317723467824)) (node (lf 1116991672963498036) (lf 1071975465952673814) (lf 1116991672963498036) (lf 1116991672963498036)))) (node (node (node (lf 4630585349) (lf 6715425576528734748700) (lf 127554757722154) (lf 4630585349)) (node (lf 90068884532267570048622602) (lf 963875885588070454) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 132505178579089) (lf 936823497136144392) (lf 132505178579089) (lf 132505178579089)) (node (lf 3482023) (lf 693629112627183624) (lf 3482023) (lf 3482023))) (node (node (lf 1302673) (lf 774711501729923112) (lf 1071984269562069086) (lf 1302673)) (node (lf 93091568025196665124454420) (lf 123152013983802) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 136903762043093) (lf 138001863180310) (lf 136903762043093) (lf 136903762043093)) (node (lf 3350935) (lf 8781650052977196253192) (lf 3350935) (lf 3350935))) (node (node (lf 1777801) (lf 9150666016837537234984) (lf 1777801) (lf 1777801)) (node (lf 4765294659) (lf 9150548943038434689100) (lf 4765294659) (lf 4765294659)) (node (lf 13208400238163494748198) (lf 127554489901094) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3449251) (lf 1044943975133790228) (lf 3449251) (lf 3449251))) (node (node (lf 12013887651) (lf 819754094268170292) (lf 12013887651) (lf 12013887651)) (node (lf 1053955576194228362) (lf 15033172058) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 811091) (lf 972886379418288198) (lf 811091) (lf 811091)) (node (lf 136348502523962) (lf 7674737332057157451802) (lf 136348502523962) (lf 136348502523962)))) (node (node (node (lf 13221798021) (lf 9150404801462079504412) (lf 127556100014128) (lf 13221798021)) (node (lf 26941055082509) (lf 8265105215404137693238) (lf 26941055082509) (lf 26941055082509)) (node (lf 14430134419) (lf 1130488178260787212) (lf 14430134419) (lf 14430134419)) (node (lf 3293455) (lf 7453232278088559411208) (lf 3293455) (lf 3293455))) (node (node (lf 5435957261) (lf 9150404808059149271080) (lf 5435957261) (lf 5435957261)) (node (lf 105015642841255) (lf 112163071754316) (lf 105015642841255) (lf 105015642841255)) (node (lf 15101305045) (lf 137999044444186) (lf 15101305045) (lf 15101305045)) (node (lf 3391829) (lf 8781316788803793485836) (lf 3391829) (lf 3391829))) (node (node (lf 33537051025429) (lf 105564659466284) (lf 33537051025429) (lf 33537051025429)) (node (lf 6778560517) (lf 136353133035596) (lf 6778560517) (lf 6778560517)) (node (lf 131407411962027) (lf 138001460478000) (lf 131407411962027) (lf 131407411962027)) (node (lf 1116978478823964700) (lf 972868784883023894) (lf 1116978478823964700) (lf 1116978478823964700))) (node (node (lf 95119098552453) (lf 954868686199095348) (lf 95119098552453) (lf 95119098552453)) (node (lf 121510062301381) (lf 15033221216) (lf 121510062301381) (lf 121510062301381)) (node (lf 1859763) (lf 1130525566220091472) (lf 1859763) (lf 1859763)) (node (lf 963886877550231636) (lf 127554355068964) (lf 963886877550231636) (lf 963886877550231636))))) (node (node (node (node (lf 286727) (lf 9060532324) (lf 7453340380972290916390) (lf 286727)) (node (lf 783718705347707014) (lf 116560312827956) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 7449731147) (lf 137998105485324) (lf 7449731147) (lf 7449731147)) (node (lf 16577650871) (lf 5682227753418909384712) (lf 16577650871) (lf 16577650871))) (node (node (lf 1269899) (lf 918820092736274460) (lf 7674737355146901635140) (lf 1269899)) (node (lf 12819226795) (lf 123158187999290) (lf 12819226795) (lf 12819226795)) (node (lf 48934106488855) (lf 137998641578004) (lf 48934106488855) (lf 48934106488855)) (node (lf 3260711) (lf 7231979435594699227144) (lf 3260711) (lf 3260711))) (node (node (lf 46731190509587) (lf 918826689671823400) (lf 46731190509587) (lf 46731190509587)) (node (lf 34638576115739) (lf 1117010368217940054) (lf 34638576115739) (lf 34638576115739)) (node (lf 122609909481630) (lf 936838890701586468) (lf 122609909481630) (lf 122609909481630)) (node (lf 3375461) (lf 8191237151226128269324) (lf 3375461) (lf 3375461))) (node (node (lf 12819095707) (lf 8633995055385167888428) (lf 12819095707) (lf 12819095707)) (node (lf 963883583311200390) (lf 1117009263874326612) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 13503521126143398363182) (lf 1130512370872401982) (lf 13503521126143398363182) (lf 13503521126143398363182)) (node (lf 94564040146951) (lf 972885277557686294) (lf 94564040146951) (lf 94564040146951)))) (node (node (node (lf 1597575) (lf 756690506150641692) (lf 8191264187117543702566) (lf 1597575)) (node (lf 128104447402149) (lf 136351522422836) (lf 128104447402149) (lf 128104447402149)) (node (lf 62127843434573) (lf 1103473177297993736) (lf 62127843434573) (lf 62127843434573)) (node (lf 2007261) (lf 747672307484508168) (lf 2007261) (lf 2007261))) (node (node (lf 7527046280383705464964) (lf 1080949679992897564) (lf 8781623065464292442182) (lf 7527046280383705464964)) (node (lf 3959873587) (lf 14227767354) (lf 3959873587) (lf 3959873587)) (node (lf 1777753) (lf 138004279754772) (lf 1777753) (lf 1777753)) (node (lf 3211577) (lf 1044943974328483848) (lf 3211577) (lf 3211577))) (node (node (lf 117108525670533) (lf 11275026472) (lf 117108525670533) (lf 117108525670533)) (node (lf 1432179319744348190) (lf 136352327729254) (lf 1432179319744348190) (lf 1432179319744348190)) (node (lf 15772442819) (lf 1130512369261789222) (lf 15772442819) (lf 15772442819)) (node (lf 3408241) (lf 7969741118750436147220) (lf 3408241) (lf 3408241))) (node (node (lf 1335331) (lf 123156845821996) (lf 1335331) (lf 1335331)) (node (lf 58829979639883) (lf 123159664394326) (lf 58829979639883) (lf 58829979639883)) (node (lf 132507124990184) (lf 972885279906660420) (lf 132507124990184) (lf 132507124990184)) (node (lf 12080734260) (lf 7305658335394219212826) (lf 12080734260) (lf 12080734260)))) (node (node (node (lf 2483200005) (lf 7896017197248293535772) (lf 7453376411968333201450) (lf 2483200005)) (node (lf 783720904639398026) (lf 105565330915382) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1080978823360118928) (lf 1130522262853320712) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 3211529) (lf 7969687068957837836296) (lf 3211529) (lf 3211529))) (node (node (lf 1433739) (lf 864790095776350248) (lf 1433739) (lf 1433739)) (node (lf 1098977826827436180) (lf 819258) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 16711885015) (lf 138002265882646) (lf 16711885015) (lf 16711885015)) (node (lf 3260743) (lf 6051198665889813790732) (lf 3260743) (lf 3260743))) (node (node (lf 50031738740763) (lf 7896017206044386557996) (lf 50031738740763) (lf 50031738740763)) (node (lf 14161584323) (lf 9150593979034708475980) (lf 14161584323) (lf 14161584323)) (node (lf 16108036264) (lf 134701583302698) (lf 16108036264) (lf 16108036264)) (node (lf 3219847) (lf 1044953870738587668) (lf 3219847) (lf 3219847))) (node (node (lf 55528357404707) (lf 100067638165556) (lf 55528357404707) (lf 55528357404707)) (node (lf 44535388921925) (lf 136347495743578) (lf 44535388921925) (lf 44535388921925)) (node (lf 2056437) (lf 138004280164422) (lf 2056437) (lf 2056437)) (node (lf 112163072073804) (lf 1044949473094664218) (lf 112163072073804) (lf 112163072073804)))) (node (node (node (lf 319495) (lf 1008892084880883740) (lf 936857579513495600) (lf 319495)) (node (lf 129753983303844) (lf 100062403969078) (lf 129753983303844) (lf 129753983303844)) (node (lf 46734814781461) (lf 1130496974353940492) (lf 46734814781461) (lf 46734814781461)) (node (lf 3211543) (lf 1044926382142177288) (lf 3211543) (lf 3211543))) (node (node (lf 9731940489) (lf 1008898681950650408) (lf 9731940489) (lf 9731940489)) (node (lf 135252682399922) (lf 13691781196) (lf 135252682399922) (lf 135252682399922)) (node (lf 14832803997) (lf 1130512368456482842) (lf 14832803997) (lf 14832803997)) (node (lf 3539285) (lf 7453178237092054122508) (lf 3539285) (lf 3539285))) (node (node (lf 10537361557) (lf 94564711350316) (lf 10537361557) (lf 10537361557)) (node (lf 116561924366530) (lf 8855401042256591503444) (lf 116561924366530) (lf 116561924366530)) (node (lf 9224444023324234498218) (lf 138001997414448) (lf 9224444023324234498218) (lf 9224444023324234498218)) (node (lf 819747500218302504) (lf 909820588183601174) (lf 819747500218302504) (lf 819747500218302504))) (node (node (lf 810742502202319010) (lf 105565196681268) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 130306155323533) (lf 131956428636256) (lf 130306155323533) (lf 130306155323533)) (node (lf 991349) (lf 1130534362313244752) (lf 991349) (lf 991349)) (node (lf 1117009264881107028) (lf 7969885242734605287460) (lf 1117009264881107028) (lf 1117009264881107028))))) (node (node (node (node (lf 286739) (lf 136348770959462) (lf 7305793449980110340134) (lf 286739)) (node (lf 1384489) (lf 12080332852) (lf 1384489) (lf 1384489)) (node (lf 14027448523) (lf 138003608412254) (lf 14027448523) (lf 14027448523)) (node (lf 136905708437736) (lf 7305541231908302716936) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 42334217805837) (lf 8855392004271011168284) (lf 7969930296323065118788) (lf 42334217805837)) (node (lf 16040583343) (lf 136352327729210) (lf 16040583343) (lf 16040583343)) (node (lf 103367511432038939215151174) (lf 134700106907668) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3195179) (lf 7969849198544423469064) (lf 3195179) (lf 3195179))) (node (node (lf 10182981046450943836164) (lf 7896161319033439420456) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 94905178124558541550665754) (lf 12885737562) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 193520556818512) (lf 1130525563267301412) (lf 193520556818512) (lf 193520556818512)) (node (lf 3506533) (lf 7969903243938975268876) (lf 3506533) (lf 3506533))) (node (node (lf 1581215) (lf 9150539918246993887276) (lf 1581215) (lf 1581215)) (node (lf 5973352519) (lf 9150666041026793046100) (lf 5973352519) (lf 5973352519)) (node (lf 131957436268718) (lf 1103500668712976446) (lf 131957436268718) (lf 131957436268718)) (node (lf 11543830572) (lf 972886377069330454) (lf 11543830572) (lf 11543830572)))) (node (node (node (lf 1335443) (lf 864785696924467228) (lf 8191291208715307974694) (lf 1335443)) (node (lf 127554691580068) (lf 100061598400566) (lf 127554691580068) (lf 127554691580068)) (node (lf 7584096337) (lf 134699301601288) (lf 7584096337) (lf 7584096337)) (node (lf 3187075) (lf 891787497707847688) (lf 3187075) (lf 3187075))) (node (node (lf 253969) (lf 9150638988642703196188) (lf 8781587038866296668234) (lf 253969)) (node (lf 12148170899) (lf 14362001466) (lf 12148170899) (lf 12148170899)) (node (lf 6510288983) (lf 134701314785302) (lf 6510288983) (lf 6510288983)) (node (lf 3359035) (lf 7969930263337716285448) (lf 3359035) (lf 3359035))) (node (node (lf 10256632915856606773254) (lf 9150593959243499175976) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 864796144030826654) (lf 1117024661869101168) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1603345245797105700) (lf 1130514568285077542) (lf 1603345245797105700) (lf 1603345245797105700)) (node (lf 3359091) (lf 7453250299084138692628) (lf 3359091) (lf 3359091))) (node (node (lf 6644097059) (lf 11543560236) (lf 6644097059) (lf 6644097059)) (node (lf 99740291233317385855918090) (lf 1080981565830119510) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 974965) (lf 134705745264708) (lf 974965) (lf 974965)) (node (lf 100064618561590) (lf 7453250302382673575962) (lf 100064618561590) (lf 100064618561590)))) (node (node (node (lf 10000343173) (lf 8855247889082935050268) (lf 7674755355251759988778) (lf 10000343173)) (node (lf 1053937981793255562) (lf 7822338321638029361206) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 5839167571) (lf 138004279656456) (lf 5839167571) (lf 5839167571)) (node (lf 3178765) (lf 7305649318299359805448) (lf 3178765) (lf 3178765))) (node (node (lf 1695879) (lf 9150395800859894513704) (lf 1695879) (lf 1695879)) (node (lf 3691405335) (lf 1117021358502264890) (lf 3691405335) (lf 3691405335)) (node (lf 16711950553) (lf 138003205521430) (lf 16711950553) (lf 16711950553)) (node (lf 3457353) (lf 7010429357724455305228) (lf 3457353) (lf 3457353))) (node (node (lf 85232590957989897477251082) (lf 9150395803058917769260) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 15235342531) (lf 1117004865827799116) (lf 15235342531) (lf 15235342531)) (node (lf 1925227) (lf 1130512369530224682) (lf 1925227) (lf 1925227)) (node (lf 3441021) (lf 909811792090447894) (lf 3441021) (lf 3441021))) (node (node (lf 55528894341157) (lf 98962086772788) (lf 55528894341157) (lf 55528894341157)) (node (lf 1495239061920104516) (lf 16107044954) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 2056439) (lf 1130517869235929162) (lf 2056439) (lf 2056439)) (node (lf 12886040676) (lf 7231871364596804927524) (lf 12886040676) (lf 12886040676)))) (node (node (node (lf 1630343) (lf 1080949679992553500) (lf 999917870841004080) (lf 1630343)) (node (lf 1433647) (lf 9150593966940080570422) (lf 1433647) (lf 1433647)) (node (lf 12544308434414017740820) (lf 1103490769752735756) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3162395) (lf 7305676339897124077576) (lf 3162395) (lf 3162395))) (node (node (lf 14026940553) (lf 11274764328) (lf 14026940553) (lf 14026940553)) (node (lf 3691421737) (lf 116561118265428) (lf 3691421737) (lf 3691421737)) (node (lf 53332690034775) (lf 138004279803930) (lf 53332690034775) (lf 53332690034775)) (node (lf 3473751) (lf 7453232280287582666764) (lf 3473751) (lf 3473751))) (node (node (lf 14832345229) (lf 11543199788) (lf 14832345229) (lf 14832345229)) (node (lf 954875284410613892) (lf 1117009263874228308) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 16175177963) (lf 134704670638128) (lf 16175177963) (lf 16175177963)) (node (lf 963862688294420520) (lf 114354578391062) (lf 963862688294420520) (lf 963862688294420520))) (node (node (lf 810742502202318980) (lf 12886376500) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 8117504253868195217548) (lf 1117021358502264932) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 2040053) (lf 138004280311896) (lf 2040053) (lf 2040053)) (node (lf 117654589980683) (lf 1044953871812329508) (lf 117654589980683) (lf 117654589980683))))) (node (node (node (node (lf 1106053) (lf 16644104312) (lf 8191237165519779430438) (lf 1106053)) (node (lf 3288670247) (lf 1116991671688265780) (lf 3288670247) (lf 3288670247)) (node (lf 13893198023) (lf 1103463281693196296) (lf 13893198023) (lf 13893198023)) (node (lf 1007723) (lf 8781280757807751200776) (lf 1007723) (lf 1007723))) (node (node (lf 81000834017453136398098442) (lf 8855401011470265925660) (lf 1044953873959813188) (lf 81000834017453136398098442)) (node (lf 11216124826914795126824) (lf 112156897542202) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 122610110881991) (lf 1103490770289606676) (lf 122610110881991) (lf 122610110881991)) (node (lf 3211569) (lf 7969876220142187741192) (lf 3211569) (lf 3211569))) (node (node (lf 99516339626131) (lf 116559507521576) (lf 99516339626131) (lf 99516339626131)) (node (lf 4094124077) (lf 123158188048480) (lf 4094124077) (lf 4094124077)) (node (lf 15101321425) (lf 1130496976098770982) (lf 15101321425) (lf 15101321425)) (node (lf 3457383) (lf 1071984264059142156) (lf 3457383) (lf 3457383))) (node (node (lf 1843357) (lf 8634040091381441675308) (lf 1843357) (lf 1843357)) (node (lf 5436383241) (lf 117654455795798) (lf 5436383241) (lf 5436383241)) (node (lf 1974385) (lf 1130534361105285182) (lf 1974385) (lf 1974385)) (node (lf 105565196288011) (lf 972891874627551254) (lf 105565196288011) (lf 105565196288011)))) (node (node (node (lf 1089541) (lf 774704904525938716) (lf 1044957170481479718) (lf 1089541)) (node (lf 58827831877675) (lf 1116992771199549494) (lf 58827831877675) (lf 58827831877675)) (node (lf 132505178595533) (lf 1103489669972656136) (lf 132505178595533) (lf 132505178595533)) (node (lf 3252619) (lf 999873890375352328) (lf 3252619) (lf 3252619))) (node (node (lf 647199) (lf 136349911810076) (lf 1044957173300052048) (lf 647199)) (node (lf 3557187621) (lf 128649974726714) (lf 3557187621) (lf 3557187621)) (node (lf 66526963769429) (lf 16844718102) (lf 66526963769429) (lf 66526963769429)) (node (lf 3211583) (lf 8191327221019652587528) (lf 3211583) (lf 3211583))) (node (node (lf 84023517546408279781031942) (lf 1116985074618515496) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 864796144030826654) (lf 8634031101774372962380) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 65428391780391) (lf 1130522264866586662) (lf 65428391780391) (lf 65428391780391)) (node (lf 3252619) (lf 7674728321559367811092) (lf 3252619) (lf 3252619))) (node (node (lf 15235063971) (lf 136350985551916) (lf 15235063971) (lf 15235063971)) (node (lf 129206375243971) (lf 128657222615126) (lf 129206375243971) (lf 129206375243971)) (node (lf 974899) (lf 1130514570432561222) (lf 974899) (lf 974899)) (node (lf 12885377031) (lf 999883785980215322) (lf 12885377031) (lf 12885377031)))) (node (node (node (lf 11074117765) (lf 864791194482688028) (lf 1044949474168406058) (lf 11074117765)) (node (lf 26941055131661) (lf 112162400469046) (lf 26941055131661) (lf 26941055131661)) (node (lf 14430150867) (lf 1103463281961631756) (lf 14430150867) (lf 14430150867)) (node (lf 3162383) (lf 6272640657369000624136) (lf 3162383) (lf 3162383))) (node (node (lf 7600842271574581133446) (lf 7822239234749645635624) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 7986405399) (lf 16643981370) (lf 7986405399) (lf 7986405399)) (node (lf 50033349713947) (lf 138004682096662) (lf 50033349713947) (lf 50033349713947)) (node (lf 3457357) (lf 7674512144379207122956) (lf 3457357) (lf 3457357))) (node (node (lf 85772310036618) (lf 819749696221659180) (lf 85772310036618) (lf 85772310036618)) (node (lf 55531042021443) (lf 9150639015030982262860) (lf 55531042021443) (lf 55531042021443)) (node (lf 13355992209000575549514) (lf 1130525563669954602) (lf 13355992209000575549514) (lf 13355992209000575549514)) (node (lf 3383707) (lf 882796790993436694) (lf 3383707) (lf 3383707))) (node (node (lf 95119098552483) (lf 1080962874132086836) (lf 95119098552483) (lf 95119098552483)) (node (lf 121510062301387) (lf 1080987063388242016) (lf 121510062301387) (lf 121510062301387)) (node (lf 2056419) (lf 1130534361910591562) (lf 2056419) (lf 2056419)) (node (lf 1572875) (lf 7453250307880231714852) (lf 1572875) (lf 1572875)))) (node (node (node (lf 11342520453) (lf 954868684588482588) (lf 7305793463174249873470) (lf 11342520453)) (node (lf 7449485359) (lf 12214648886) (lf 7449485359) (lf 7449485359)) (node (lf 9003002018649834406036) (lf 1130517865075179532) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3440925) (lf 882780298319101960) (lf 3440925) (lf 3440925))) (node (node (lf 1812111379) (lf 1008911880922333224) (lf 1812111379) (lf 1812111379)) (node (lf 171527438237736) (lf 1117009268706312276) (lf 171527438237736) (lf 171527438237736)) (node (lf 12913148743045081579550) (lf 1130496975964553252) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3277151) (lf 7231889365801174908940) (lf 3277151) (lf 3277151))) (node (node (lf 4228112411) (lf 105564659728428) (lf 4228112411) (lf 4228112411)) (node (lf 47834057990211) (lf 8634085149367948017748) (lf 47834057990211) (lf 47834057990211)) (node (lf 16175177901) (lf 16443572272) (lf 16175177901) (lf 16175177901)) (node (lf 92365822165003) (lf 891817184522125334) (lf 92365822165003) (lf 92365822165003))) (node (node (lf 56628540203047) (lf 9150503893848021368884) (lf 56628540203047) (lf 56628540203047)) (node (lf 8707854109071898083468) (lf 1117021358502264934) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 8121147495) (lf 138004280361054) (lf 8121147495) (lf 8121147495)) (node (lf 14362001419) (lf 882796790993518630) (lf 14362001419) (lf 14362001419)))))) (node (node (node (node (node (lf 155653) (lf 123154631278688) (lf 999890383049981990) (lf 155653)) (node (lf 100616656707747) (lf 954862083894837300) (lf 100616656707747) (lf 100616656707747)) (node (lf 7449747535) (lf 131957099724906) (lf 7449747535) (lf 7449747535)) (node (lf 7986667575) (lf 138004683096174) (lf 7986667575) (lf 7986667575))) (node (node (lf 352267) (lf 1116998271174115356) (lf 7969930293024530235454) (lf 352267)) (node (lf 7449468967) (lf 112163071557690) (lf 7449468967) (lf 7449468967)) (node (lf 48934106587159) (lf 134705744805900) (lf 48934106587159) (lf 48934106587159)) (node (lf 3162407) (lf 999873890375565320) (lf 3162407) (lf 3162407))) (node (node (lf 14161240211) (lf 12886278184) (lf 14161240211) (lf 14161240211)) (node (lf 34638710399019) (lf 117660629909590) (lf 34638710399019) (lf 34638710399019)) (node (lf 123160269340830) (lf 1130512369127571492) (lf 123160269340830) (lf 123160269340830)) (node (lf 3473761) (lf 972854491231944716) (lf 3473761) (lf 3473761))) (node (node (lf 1302683) (lf 1080969475228827692) (lf 1302683) (lf 1302683)) (node (lf 113263053914246) (lf 14227898452) (lf 113263053914246) (lf 113263053914246)) (node (lf 62129856929871) (lf 1103489673596534846) (lf 62129856929871) (lf 62129856929871)) (node (lf 94561892663303) (lf 891820483057057814) (lf 94561892663303) (lf 94561892663303)))) (node (node (node (lf 1138823) (lf 7895963154052764991516) (lf 1044943976341749798) (lf 1138823)) (node (lf 2751766537) (lf 128654940913716) (lf 2751766537) (lf 2751766537)) (node (lf 16040845519) (lf 1130488177992351752) (lf 16040845519) (lf 16040845519)) (node (lf 2056429) (lf 7674512142180183867400) (lf 2056429) (lf 2056429))) (node (node (lf 112711552966797) (lf 9150593952646429409308) (lf 1044949476047454278) (lf 112711552966797)) (node (lf 1466419) (lf 116555078336570) (lf 1466419) (lf 1466419)) (node (lf 1108004270019068102) (lf 1103500665894404116) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 3473717) (lf 7674737322161552801800) (lf 3473717) (lf 3473717))) (node (node (lf 14295408773) (lf 92365822574632) (lf 14295408773) (lf 14295408773)) (node (lf 1564735) (lf 136352327729252) (lf 1564735) (lf 1564735)) (node (lf 7181475939) (lf 1103489671985922086) (lf 7181475939) (lf 7181475939)) (node (lf 3285391) (lf 7453178241490100633620) (lf 3285391) (lf 3285391))) (node (node (lf 1843393) (lf 1008900881376870444) (lf 1843393) (lf 1843393)) (node (lf 1477229061658411016) (lf 1008923971121053782) (lf 1477229061658411016) (lf 1477229061658411016)) (node (lf 132507192074449) (lf 936856482887630916) (lf 132507192074449) (lf 132507192074449)) (node (lf 12080021511) (lf 130857453862934) (lf 12080021511) (lf 12080021511)))) (node (node (node (lf 1409392645) (lf 810733698726395932) (lf 7453340383171314171946) (lf 1409392645)) (node (lf 90068884532267569981440010) (lf 105565330817078) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 132506252353681) (lf 1103496267042521096) (lf 132506252353681) (lf 132506252353681)) (node (lf 3514795) (lf 7305604282303086018568) (lf 3514795) (lf 3514795))) (node (node (lf 1433745) (lf 8633850937998068514856) (lf 1433745) (lf 1433745)) (node (lf 99517816152213) (lf 1117015860944044090) (lf 99517816152213) (lf 99517816152213)) (node (lf 14564384981) (lf 134703462531094) (lf 14564384981) (lf 14564384981)) (node (lf 3547567) (lf 1071984263790706696) (lf 3547567) (lf 3547567))) (node (node (lf 14496727176) (lf 131952670539816) (lf 14496727176) (lf 14496727176)) (node (lf 5033746499) (lf 117661435084876) (lf 5033746499) (lf 5033746499)) (node (lf 136905372803241) (lf 138004279902246) (lf 136905372803241) (lf 136905372803241)) (node (lf 3473785) (lf 7969930269934786052116) (lf 3473785) (lf 3473785))) (node (node (lf 15235113123) (lf 8264961099116549947444) (lf 15235113123) (lf 15235113123)) (node (lf 1053954476615417994) (lf 136347495727194) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 811059) (lf 1103503967784779846) (lf 811059) (lf 811059)) (node (lf 136348770959418) (lf 7969885237237047148570) (lf 136348770959418) (lf 136348770959418)))) (node (node (node (lf 7231862348606289805445) (lf 100066027552796) (lf 891820483057057840) (lf 7231862348606289805445)) (node (lf 95119232770189) (lf 963870382527004726) (lf 95119232770189) (lf 95119232770189)) (node (lf 963886882651390098) (lf 738667312957390860) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 3195157) (lf 7674593206973476683784) (lf 3195157) (lf 3195157))) (node (node (lf 3288473609) (lf 100066832859176) (lf 3288473609) (lf 3288473609)) (node (lf 135802505322663) (lf 112163071770700) (lf 135802505322663) (lf 135802505322663)) (node (lf 15101305037) (lf 1130507970409906202) (lf 15101305037) (lf 15101305037)) (node (lf 3424597) (lf 909804095509020684) (lf 3424597) (lf 3424597))) (node (node (lf 33537051025421) (lf 918828887084318764) (lf 33537051025421) (lf 33537051025421)) (node (lf 55531042086981) (lf 8265105231896812109908) (lf 55531042086981) (lf 55531042086981)) (node (lf 131407411765419) (lf 134703328297008) (lf 131407411765419) (lf 131407411765419)) (node (lf 10470088732) (lf 999890383049900054) (lf 10470088732) (lf 10470088732))) (node (node (lf 99517145063557) (lf 963875885453852724) (lf 99517145063557) (lf 99517145063557)) (node (lf 130306155323589) (lf 9150639026026098540640) (lf 130306155323589) (lf 130306155323589)) (node (lf 1728691) (lf 134705745363024) (lf 1728691) (lf 1728691)) (node (lf 1008922874092453972) (lf 7305793448880598712356) (lf 1008922874092453972) (lf 1008922874092453972))))) (node (node (node (node (lf 155659) (lf 136348502524004) (lf 7969849215037097885734) (lf 155659)) (node (lf 819747502366670982) (lf 8265105214304626065460) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 6375989319) (lf 137999045009434) (lf 6375989319) (lf 6375989319)) (node (lf 2039929) (lf 6124949611188743929864) (lf 2039929) (lf 2039929))) (node (node (lf 1400971) (lf 9150503880653881835548) (lf 7969885260326791331908) (lf 1400971)) (node (lf 16040452267) (lf 12885721146) (lf 16040452267) (lf 16040452267)) (node (lf 52232641470487) (lf 1130488178797658132) (lf 52232641470487) (lf 52232641470487)) (node (lf 3309863) (lf 7305766411889671651336) (lf 3309863) (lf 3309863))) (node (node (lf 46731190509573) (lf 8855355982071061905448) (lf 46731190509573) (lf 46731190509573)) (node (lf 34638576050203) (lf 14362869846) (lf 34638576050203) (lf 34638576050203)) (node (lf 1843297) (lf 1130517866685792292) (lf 1843297) (lf 1843297)) (node (lf 3391845) (lf 7674737324360576057356) (lf 3391845) (lf 3391845))) (node (node (lf 14966579355) (lf 9150503889449974857772) (lf 14966579355) (lf 14966579355)) (node (lf 5436399685) (lf 14227914836) (lf 5436399685) (lf 5436399685)) (node (lf 132507192090831) (lf 1130514569895690302) (lf 132507192090831) (lf 132507192090831)) (node (lf 94567060422700) (lf 999906875724562454) (lf 94567060422700) (lf 94567060422700)))) (node (node (node (lf 1204363) (lf 9150341751067296202780) (lf 1044946175365038118) (lf 1204363)) (node (lf 128104447402121) (lf 105565330554934) (lf 128104447402121) (lf 128104447402121)) (node (lf 6510223437) (lf 1130494775062216712) (lf 6510223437) (lf 6510223437)) (node (lf 1941725) (lf 765686706262425608) (lf 1941725) (lf 1941725))) (node (node (lf 7527046286980976582794) (lf 1116978477548732444) (lf 1044957172628963398) (lf 7527046286980976582794)) (node (lf 3691405331) (lf 1008923970718318650) (lf 3691405331) (lf 3691405331)) (node (lf 53332287348821) (lf 1130534358286712852) (lf 53332287348821) (lf 53332287348821)) (node (lf 3227961) (lf 8781541966586139164680) (lf 3227961) (lf 3227961))) (node (node (lf 117110136348821) (lf 1008898682219397160) (lf 117110136348821) (lf 117110136348821)) (node (lf 11732412989545260630046) (lf 1572966) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 15772442787) (lf 909818392046288934) (lf 15772442787) (lf 15772442787)) (node (lf 3441009) (lf 8191102047635353419796) (lf 3441009) (lf 3441009))) (node (node (lf 2617548835) (lf 1116987273641754668) (lf 2617548835) (lf 2617548835)) (node (lf 58829979607107) (lf 1117010363385938006) (lf 58829979607107) (lf 58829979607107)) (node (lf 132507124990160) (lf 1130522266879852612) (lf 132507124990160) (lf 132507124990160)) (node (lf 100064618299446) (lf 7453232287984164061210) (lf 100064618299446) (lf 100064618299446)))) (node (node (node (lf 4630683653) (lf 8264952078723155656732) (lf 7674737340853250474026) (lf 4630683653)) (node (lf 8633859947400709554314) (lf 1080969475899916342) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1080987069898670224) (lf 1103503963624030216) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 3227913) (lf 8781343808202534502408) (lf 3227913) (lf 3227913))) (node (node (lf 1695883) (lf 7822230227550390878248) (lf 1695883) (lf 1695883)) (node (lf 134152566636692) (lf 136347495743546) (lf 134152566636692) (lf 134152566636692)) (node (lf 136904298930389) (lf 134704133701654) (lf 136904298930389) (lf 136904298930389)) (node (lf 3293511) (lf 6124985642184786214924) (lf 3293511) (lf 3293511))) (node (node (lf 50031738707987) (lf 8264952087519248678956) (lf 50031738707987) (lf 50031738707987)) (node (lf 15235326147) (lf 123158993305676) (lf 15235326147) (lf 15235326147)) (node (lf 16644907176) (lf 138000118186026) (lf 16644907176) (lf 16644907176)) (node (lf 3375485) (lf 1044957169273520148) (lf 3375485) (lf 3375485))) (node (node (lf 29140078370853) (lf 105565196337204) (lf 29140078370853) (lf 29140078370853)) (node (lf 44535388921869) (lf 835674) (lf 44535388921869) (lf 44535388921869)) (node (lf 2007267) (lf 1103512763877933126) (lf 2007267) (lf 2007267)) (node (lf 116561118584916) (lf 8191327230915257237530) (lf 116561118584916) (lf 116561118584916)))) (node (node (node (lf 581639) (lf 85768618328092) (lf 972886377069330480) (lf 581639)) (node (lf 129753983303820) (lf 1053942375477100598) (lf 129753983303820) (lf 129753983303820)) (node (lf 48933972254741) (lf 137998104920076) (lf 48933972254741) (lf 48933972254741)) (node (lf 3227927) (lf 8781397851398063046664) (lf 3227927) (lf 3227927))) (node (node (lf 1187981) (lf 92365688094760) (lf 1187981) (lf 1187981)) (node (lf 135252212596902) (lf 963886881375436884) (lf 135252212596902) (lf 135252212596902)) (node (lf 14832738461) (lf 1130514567479771162) (lf 14832738461) (lf 14832738461)) (node (lf 3359063) (lf 7674539165976971395084) (lf 3359063) (lf 3359063))) (node (node (lf 10537361549) (lf 94564845568044) (lf 10537361549) (lf 10537361549)) (node (lf 954875284410613892) (lf 9150548947436481200212) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 9224444023324234301610) (lf 138002265882672) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 92368036905000) (lf 972870983906312214) (lf 92368036905000) (lf 92368036905000))) (node (node (lf 774711505958748292) (lf 105565196697652) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 121509793800333) (lf 136354475212896) (lf 121509793800333) (lf 121509793800333)) (node (lf 958565) (lf 1103503968992739416) (lf 958565) (lf 958565)) (node (lf 1117009265149542484) (lf 1044943976207532068) (lf 1117009265149542484) (lf 1117009265149542484))))) (node (node (node (node (lf 548883) (lf 1106022) (lf 7453367402570055188518) (lf 548883)) (node (lf 26940786663461) (lf 1008905279423381556) (lf 26940786663461) (lf 26940786663461)) (node (lf 14027448519) (lf 16443572347) (lf 14027448519) (lf 14027448519)) (node (lf 136905708437720) (lf 7453115184498247565320) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 80999653353768227677749252) (lf 9150539909450900865052) (lf 8191291225207982391364) (lf 80999653353768227677749252)) (node (lf 1071961176664260774) (lf 1572922) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 103367511405016791359471638) (lf 137998641790996) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3244331) (lf 7305793433487435923464) (lf 3244331) (lf 3244331))) (node (node (lf 10537312403) (lf 8265096200508301541416) (lf 10537312403) (lf 10537312403)) (node (lf 94905178124558541550600218) (lf 136352327729242) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 193520556769360) (lf 134705745002532) (lf 193520556769360) (lf 193520556769360)) (node (lf 3539301) (lf 7969930265536739541004) (lf 3539301) (lf 3539301))) (node (node (lf 1843359) (lf 116559775957036) (lf 1843359) (lf 1843359)) (node (lf 5436399625) (lf 131955623329876) (lf 5436399625) (lf 5436399625)) (node (lf 1080995317913600174) (lf 1130522266477199422) (lf 1080995317913600174) (lf 1080995317913600174)) (node (lf 11543863340) (lf 999907975236206614) (lf 11543863340) (lf 11543863340)))) (node (node (node (lf 1597587) (lf 7527046286976412385308) (lf 1044949473899970598) (lf 1597587)) (node (lf 127554691580040) (lf 1008906378532044854) (lf 127554691580040) (lf 127554691580040)) (node (lf 6510223377) (lf 137997836484616) (lf 6510223377) (lf 6510223377)) (node (lf 3195139) (lf 909801896485765128) (lf 3195139) (lf 3195139))) (node (node (lf 385041) (lf 128653330300956) (lf 1071984268219891786) (lf 385041)) (node (lf 12282388643) (lf 123151745499194) (lf 12282388643) (lf 12282388643)) (node (lf 66526963769431) (lf 137999849668630) (lf 66526963769431) (lf 66526963769431)) (node (lf 3391803) (lf 8191291192222633558024) (lf 3391803) (lf 3391803))) (node (node (lf 10256777031044682629126) (lf 123156577386536) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 105565935550638) (lf 16107700336) (lf 105565935550638) (lf 105565935550638)) (node (lf 13134604253569890156580) (lf 1103496269055787046) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3391859) (lf 909808493555744788) (lf 3391859) (lf 3391859))) (node (node (lf 6644129827) (lf 9150638997438796218412) (lf 6644129827) (lf 6644129827)) (node (lf 99740291233317385788735498) (lf 1117010363385954390) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1007735) (lf 138004280148036) (lf 1007735) (lf 1007735)) (node (lf 1008906381149601846) (lf 7969759136447480545306) (lf 1008906381149601846) (lf 1008906381149601846)))) (node (node (node (lf 11074084997) (lf 9150395794262824747036) (lf 8191264189316566958122) (lf 11074084997)) (node (lf 1417261) (lf 7896125297933001785398) (lf 1417261) (lf 1417261)) (node (lf 6107603027) (lf 1103512759717183496) (lf 6107603027) (lf 6107603027)) (node (lf 3195149) (lf 7674584199774221926408) (lf 3195149) (lf 3195149))) (node (node (lf 1433759) (lf 98967321215016) (lf 1433759) (lf 1433759)) (node (lf 4228309031) (lf 15704342586) (lf 4228309031) (lf 4228309031)) (node (lf 1117015867454570708) (lf 138003608223766) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3490121) (lf 7231790286609372577804) (lf 3490121) (lf 3490121))) (node (node (lf 85232590957989897410068490) (lf 98967589650476) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 8338874188302428700867) (lf 13691027532) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 61030076801099) (lf 1130514568553513002) (lf 61030076801099) (lf 61030076801099)) (node (lf 3473789) (lf 882795691481792534) (lf 3473789) (lf 3473789))) (node (node (lf 55528357404677) (lf 1008905279020417076) (lf 55528357404677) (lf 55528357404677)) (node (lf 1495239061920104460) (lf 16643981402) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 2023651) (lf 1130522267282505802) (lf 2023651) (lf 2023651)) (node (lf 136352327852152) (lf 7305658340891777351716) (lf 136352327852152) (lf 136352327852152)))) (node (node (node (lf 1122313) (lf 1116978477548388380) (lf 127557845057584) (lf 1122313)) (node (lf 3288719403) (lf 123157516910646) (lf 3288719403) (lf 3288719403)) (node (lf 12544308436063486509076) (lf 1130512367516958732) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 3195163) (lf 7453250292487068925960) (lf 3195163) (lf 3195163))) (node (node (lf 1712273) (lf 918839888374759464) (lf 1712273) (lf 1712273)) (node (lf 8120623157) (lf 116561118281812) (lf 8120623157) (lf 8120623157)) (node (lf 53332690001951) (lf 1130534358689366042) (lf 53332690001951) (lf 53332690001951)) (node (lf 3490135) (lf 7674593209172499939340) (lf 3490135) (lf 3490135))) (node (node (lf 990878240020267148) (lf 918839888643194924) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 116561924366468) (lf 14227816532) (lf 116561924366468) (lf 116561924366468)) (node (lf 15906726093) (lf 138003205521456) (lf 15906726093) (lf 15906726093)) (node (lf 963862688562855976) (lf 118753161773078) (lf 963862688562855976) (lf 963862688562855976))) (node (node (lf 1368103) (lf 7822338320538517733428) (lf 1368103) (lf 1368103)) (node (lf 8707800064226900869260) (lf 15704342628) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 2007253) (lf 1103512765085892696) (lf 2007253) (lf 2007253)) (node (lf 1117010364392734806) (lf 1044957170347261988) (lf 1117010364392734806) (lf 1117010364392734806))))) (node (node (node (node (lf 1138821) (lf 16644137080) (lf 1044942876830105638) (lf 1138821)) (node (lf 26940786663433) (lf 12080414772) (lf 26940786663433) (lf 26940786663433)) (node (lf 14966972619) (lf 666607519896076296) (lf 14966972619) (lf 14966972619)) (node (lf 1007707) (lf 666607513118081032) (lf 1007707) (lf 1007707))) (node (node (lf 112711552868493) (lf 9150548916650155622428) (lf 8781623064364780814404) (lf 112711552868493)) (node (lf 91882494582086001678942224) (lf 112157031759930) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 135804250415303) (lf 1130512368053829652) (lf 135804250415303) (lf 135804250415303)) (node (lf 3244337) (lf 8191237149027105013768) (lf 3244337) (lf 3244337))) (node (node (lf 117110136283283) (lf 8265105207707556298792) (lf 117110136283283) (lf 117110136283283)) (node (lf 4094124061) (lf 1117015865776078944) (lf 4094124061) (lf 4094124061)) (node (lf 15101305041) (lf 134701314867238) (lf 15101305041) (lf 15101305041)) (node (lf 3359083) (lf 747678904554274836) (lf 3359083) (lf 3359083))) (node (node (lf 12953297041) (lf 117659287601196) (lf 12953297041) (lf 12953297041)) (node (lf 5973254153) (lf 1053959967663145046) (lf 5973254153) (lf 5973254153)) (node (lf 62129856716849) (lf 1103490773510832196) (lf 62129856716849) (lf 62129856716849)) (node (lf 105565197000756) (lf 999913472794427414) (lf 105565197000756) (lf 105565197000756)))) (node (node (node (lf 872488965) (lf 774704904660156444) (lf 1071984265803972646) (lf 872488965)) (node (lf 58827831894059) (lf 12214288438) (lf 58827831894059) (lf 58827831894059)) (node (lf 132506252353743) (lf 1103490769484300296) (lf 132506252353743) (lf 132506252353743)) (node (lf 3293443) (lf 1071931485487022088) (lf 3293443) (lf 3293443))) (node (node (lf 81605370723245044590002182) (lf 864785697729773608) (lf 8781650092559614853200) (lf 81605370723245044590002182)) (node (lf 4094074917) (lf 131948912263226) (lf 4094074917) (lf 4094074917)) (node (lf 8120901717) (lf 134702925594646) (lf 8120901717) (lf 8120901717)) (node (lf 3244351) (lf 1044953869933281288) (lf 3244351) (lf 3244351))) (node (node (lf 1220745) (lf 11275124776) (lf 1220745) (lf 1220745)) (node (lf 105015575691422) (lf 8855392030659290234956) (lf 105015575691422) (lf 105015575691422)) (node (lf 61029808136231) (lf 1130525563401519142) (lf 61029808136231) (lf 61029808136231)) (node (lf 3375481) (lf 7969876226739257507860) (lf 3375481) (lf 3375481))) (node (node (lf 11476983971) (lf 819754092120686644) (lf 11476983971) (lf 11476983971)) (node (lf 129206509461699) (lf 131955757547606) (lf 129206509461699) (lf 129206509461699)) (node (lf 1007715) (lf 1103496271203270726) (lf 1007715) (lf 1007715)) (node (lf 112159246352442) (lf 127553683980314) (lf 112159246352442) (lf 112159246352442)))) (node (node (node (lf 13221601413) (lf 7896026204447548293148) (lf 8191327239711350259754) (lf 13221601413)) (node (lf 33538124898341) (lf 8265096208204882935862) (lf 33538124898341) (lf 33538124898341)) (node (lf 14295916739) (lf 666609718919331852) (lf 14295916739) (lf 14295916739)) (node (lf 3211535) (lf 747672308155727880) (lf 3211535) (lf 3211535))) (node (node (lf 1187857) (lf 819747497198403624) (lf 1187857) (lf 1187857)) (node (lf 34638307680295) (lf 954875284074168396) (lf 34638307680295) (lf 34638307680295)) (node (lf 12765696389844703002698) (lf 1130493676758532122) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3490125) (lf 7969660049559096819724) (lf 3490125) (lf 3490125))) (node (node (lf 86871821664394) (lf 819749697026965548) (lf 86871821664394) (lf 86871821664394)) (node (lf 5704884293) (lf 128656551526476) (lf 5704884293) (lf 5704884293)) (node (lf 13355992209000575549482) (lf 138004279935018) (lf 13355992209000575549482) (lf 13355992209000575549482)) (node (lf 756690508365234204) (lf 891803990382395414) (lf 756690508365234204) (lf 756690508365234204))) (node (node (lf 99517145063587) (lf 1116991671687921716) (lf 99517145063587) (lf 99517145063587)) (node (lf 114912724082829) (lf 1117015860944076896) (lf 114912724082829) (lf 114912724082829)) (node (lf 2056403) (lf 1103500669920936016) (lf 2056403) (lf 2056403)) (node (lf 1573003) (lf 7969759141945038684196) (lf 1573003) (lf 1573003)))) (node (node (node (lf 11342585993) (lf 963875883843239964) (lf 7969876249829001691198) (lf 11342585993)) (node (lf 3154468903) (lf 8855491097756464660534) (lf 3154468903) (lf 3154468903)) (node (lf 9002984002601856041108) (lf 1103500665357533196) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3522845) (lf 891787497708060680) (lf 3522845) (lf 3522845))) (node (node (lf 1812127763) (lf 105564391374888) (lf 1812127763) (lf 1812127763)) (node (lf 171531867439156) (lf 14228652116) (lf 171531867439156) (lf 171531867439156)) (node (lf 123710025162959) (lf 137999715532836) (lf 123710025162959) (lf 123710025162959)) (node (lf 3318163) (lf 7453250294686092181516) (lf 3318163) (lf 3318163))) (node (node (lf 6375596059) (lf 1008911881190768684) (lf 6375596059) (lf 6375596059)) (node (lf 56630687948871) (lf 8855446078252865290324) (lf 56630687948871) (lf 56630687948871)) (node (lf 15906480301) (lf 15570264112) (lf 15906480301) (lf 15906480301)) (node (lf 1053934681110429736) (lf 909831583300042774) (lf 1053934681110429736) (lf 1053934681110429736))) (node (node (lf 88858040197222780681601030) (lf 112162266251316) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1695823) (lf 15704342630) (lf 1695823) (lf 1695823)) (node (lf 8121147479) (lf 1103512765488545886) (lf 8121147479) (lf 8121147479)) (node (lf 14362435670) (lf 891803990382477350) (lf 14362435670) (lf 14362435670)))))) (node (node (node (node (node (lf 286725) (lf 15033491552) (lf 127554489286694) (lf 286725)) (node (lf 100617059377319) (lf 8855392017465150701620) (lf 100617059377319) (lf 100617059377319)) (node (lf 5302214727) (lf 136355146301546) (lf 5302214727) (lf 5302214727)) (node (lf 16712130775) (lf 5460866824533992112136) (lf 16712130775) (lf 16712130775))) (node (node (lf 614411) (lf 12886179868) (lf 8191327250706466537534) (lf 614411)) (node (lf 7449600047) (lf 116561118134330) (lf 7449600047) (lf 7449600047)) (node (lf 52232775721031) (lf 138004279689228) (lf 52232775721031) (lf 52232775721031)) (node (lf 3211559) (lf 127552476020744) (lf 3211559) (lf 3211559))) (node (node (lf 945853788618653843) (lf 7822338313941447966760) (lf 945853788618653843) (lf 945853788618653843)) (node (lf 34638710399003) (lf 1053959973434638422) (lf 34638710399003) (lf 34638710399003)) (node (lf 123160269275294) (lf 1130514568150859812) (lf 123160269275294) (lf 123160269275294)) (node (lf 3490145) (lf 7674728317161321299980) (lf 3490145) (lf 3490145))) (node (node (lf 1564831) (lf 1116998272247857196) (lf 1564831) (lf 1564831)) (node (lf 117661100425350) (lf 1053958868151615572) (lf 117661100425350) (lf 117661100425350)) (node (lf 62129856897071) (lf 1130511271360757822) (lf 62129856897071) (lf 62129856897071)) (node (lf 94567328596012) (lf 909834881834975254) (lf 94567328596012) (lf 94567328596012)))) (node (node (node (lf 1204359) (lf 8264898035527627112476) (lf 7674755353052736733222) (lf 1204359)) (node (lf 3288670217) (lf 9150666023434607001652) (lf 3288670217) (lf 3288670217)) (node (lf 8781650092566125297862) (lf 1103472077786349576) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 2056413) (lf 1044916486537379848) (lf 2056413) (lf 2056413))) (node (node (lf 6346382602072256233604) (lf 123155772080156) (lf 8191327255104513048646) (lf 6346382602072256233604)) (node (lf 3691421747) (lf 1080980466318344250) (lf 3691421747) (lf 3691421747)) (node (lf 1108007568621101254) (lf 1130525562193559572) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 3522869) (lf 7969885227341442498568) (lf 3522869) (lf 3522869))) (node (node (lf 14295670933) (lf 1053934678895706152) (lf 14295670933) (lf 14295670933)) (node (lf 11732412989545260630046) (lf 1572964) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 7181492323) (lf 1130511269750145062) (lf 7181492323) (lf 7181492323)) (node (lf 3309935) (lf 7305658332095684329492) (lf 3309935) (lf 3309935))) (node (node (lf 15101075601) (lf 8855446056262632734764) (lf 15101075601) (lf 15101075601)) (node (lf 1663051) (lf 8634085150467459645526) (lf 1663051) (lf 1663051)) (node (lf 132507057856721) (lf 1130517868833275972) (lf 132507057856721) (lf 132507057856721)) (node (lf 12080701492) (lf 747682203760377882) (lf 12080701492) (lf 12080701492)))) (node (node (node (lf 2483134469) (lf 864790094971043868) (lf 7305793452179133595690) (lf 2483134469)) (node (lf 129204361732267) (lf 1008911881861857334) (lf 129204361732267) (lf 129204361732267)) (node (lf 1080987069898670284) (lf 1130517864806744072) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 3383707) (lf 7453178234893030866952) (lf 3383707) (lf 3383707))) (node (node (lf 1695889) (lf 9150359772062875484200) (lf 1695889) (lf 1695889)) (node (lf 134152566751396) (lf 15033172026) (lf 134152566751396) (lf 134152566751396)) (node (lf 136904298930391) (lf 138001997414422) (lf 136904298930391) (lf 136904298930391)) (node (lf 3162439) (lf 666609712141336588) (lf 3162439) (lf 3162439))) (node (node (lf 1269787) (lf 136350717116456) (lf 1269787) (lf 1269787)) (node (lf 13356277955) (lf 1117004865827717196) (lf 13356277955) (lf 13356277955)) (node (lf 16644964585) (lf 1103512761730449446) (lf 16644964585) (lf 16644964585)) (node (lf 3506553) (lf 1044949472692011028) (lf 3506553) (lf 3506553))) (node (node (lf 8338730055520019054755) (lf 819754094939258932) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1053955576127045770) (lf 819290) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 111830139851395718072385586) (lf 1130525565549002822) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (node (lf 1105978) (lf 8191264180520473935898) (lf 1105978) (lf 1105978)))) (node (node (node (lf 73735) (lf 105563585724444) (lf 936856480001851440) (lf 73735)) (node (lf 130303739076749) (lf 9150548930943806783542) (lf 130303739076749) (lf 130303739076749)) (node (lf 1744981) (lf 1130493675819008012) (lf 1744981) (lf 1744981)) (node (lf 3227925) (lf 7969741112153366380552) (lf 3227925) (lf 3227925))) (node (node (lf 5435957257) (lf 105564391030824) (lf 5435957257) (lf 5435957257)) (node (lf 104465887019174) (lf 1080976073640771660) (lf 104465887019174) (lf 104465887019174)) (node (lf 15101304989) (lf 1103489671180615706) (lf 15101304989) (lf 15101304989)) (node (lf 3473749) (lf 972854491231731724) (lf 3473749) (lf 3473749))) (node (node (lf 1279055281468424212) (lf 94564040261676) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 117111747289283) (lf 963886875201421396) (lf 117111747289283) (lf 117111747289283)) (node (lf 129207851638955) (lf 138001863180336) (lf 129207851638955) (lf 129207851638955)) (node (lf 774711504212951080) (lf 127554489204758) (lf 774711504212951080) (lf 774711504212951080))) (node (node (lf 99517413499013) (lf 105565196599348) (lf 99517413499013) (lf 99517413499013)) (node (lf 114912724033677) (lf 128657893703776) (lf 114912724033677) (lf 114912724033677)) (node (lf 9224480056518695862450) (lf 138004280246352) (lf 9224480056518695862450) (lf 9224480056518695862450)) (node (lf 116557293076564) (lf 8191237164420267802660) (lf 116557293076564) (lf 116557293076564))))) (node (node (node (node (lf 286731) (lf 136348770959460) (lf 8191210143922015158310) (lf 286731)) (node (lf 819750800968704134) (lf 9150548929844295155764) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 7449731143) (lf 138000118751274) (lf 7449731143) (lf 7449731143)) (node (lf 1693419988264583256) (lf 630578717843881992) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1663115) (lf 112160655638556) (lf 1044943978355015748) (lf 1663115)) (node (lf 12819226791) (lf 128655746220090) (lf 12819226791) (lf 12819226791)) (node (lf 52232641372183) (lf 1130494775867523092) (lf 52232641372183) (lf 52232641372183)) (node (lf 3326247) (lf 7453340364479616499720) (lf 3326247) (lf 3326247))) (node (node (lf 46732801187861) (lf 9150503887250951602216) (lf 46732801187861) (lf 46732801187861)) (node (lf 32439015923739) (lf 123158187999322) (lf 32439015923739) (lf 32439015923739)) (node (lf 1585320401457315920) (lf 1103500666968145956) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3424613) (lf 7969885229540465754124) (lf 3424613) (lf 3424613))) (node (node (lf 14966841503) (lf 8265096202707324796972) (lf 14966841503) (lf 14966841503)) (node (lf 5973270597) (lf 9150639019429028773972) (lf 5973270597) (lf 5973270597)) (node (lf 132507192090799) (lf 1103496270666399806) (lf 132507192090799) (lf 132507192090799)) (node (lf 94567328858156) (lf 1071964470836232214) (lf 94567328858156) (lf 94567328858156)))) (node (node (node (lf 1335435) (lf 6641602571436743295004) (lf 8781559997477323096102) (lf 1335435)) (node (lf 128104447385737) (lf 918834384642457654) (lf 128104447385737) (lf 128104447385737)) (node (lf 7583965261) (lf 1103475376321282056) (lf 7583965261) (lf 7583965261)) (node (lf 137455329968348) (lf 74770012094472) (lf 137455329968348) (lf 137455329968348))) (node (node (lf 7527046286980775231620) (lf 10469802012) (lf 1071984267951456326) (lf 7527046286980775231620)) (node (lf 12282405043) (lf 117654455763002) (lf 12282405043) (lf 12282405043)) (node (lf 5973401685) (lf 137999044263958) (lf 5973401685) (lf 5973401685)) (node (lf 3277113) (lf 7674755336560062316552) (lf 3277113) (lf 3277113))) (node (node (lf 117110136283269) (lf 1008898682353614888) (lf 117110136283269) (lf 117110136283269)) (node (lf 106115691372719) (lf 1117021363334217834) (lf 106115691372719) (lf 106115691372719)) (node (lf 55531981545509) (lf 1103492970520854566) (lf 55531981545509) (lf 55531981545509)) (node (lf 3457393) (lf 1044926382947483668) (lf 3457393) (lf 3457393))) (node (node (lf 2885984291) (lf 11543543852) (lf 2885984291) (lf 2885984291)) (node (lf 99739700883462732043010058) (lf 14362116182) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 132507124957392) (lf 1103503967650562116) (lf 132507124957392) (lf 132507124957392)) (node (lf 954863185621057590) (lf 8191102050933888303130) (lf 954863185621057590) (lf 954863185621057590)))) (node (node (node (lf 4630814725) (lf 810733701544968220) (lf 7969885246033140170794) (lf 4630814725)) (node (lf 1053937981860438154) (lf 1116998272918945846) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 1080987069898653840) (lf 1130525561388253192) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 3260681) (lf 6125057697579801018376) (lf 3260681) (lf 3260681))) (node (node (lf 1302663) (lf 8264952085320225423400) (lf 1302663) (lf 1302663)) (node (lf 1499191) (lf 835642) (lf 1499191) (lf 1499191)) (node (lf 15101272277) (lf 138002668584982) (lf 15101272277) (lf 15101272277)) (node (lf 3342663) (lf 6272559594774731063308) (lf 3342663) (lf 3342663))) (node (node (lf 85231410240267290920763402) (lf 810742497637990444) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 13624729795) (lf 112157031956556) (lf 13624729795) (lf 13624729795)) (node (lf 136355549880488) (lf 1130507971483648042) (lf 136355549880488) (lf 136355549880488)) (node (lf 3391869) (lf 747682203089190934) (lf 3391869) (lf 3391869))) (node (node (lf 55528357437477) (lf 954862082686664756) (lf 55528357437477) (lf 55528357437477)) (node (lf 42336231399437) (lf 1080992560946430042) (lf 42336231399437) (lf 42336231399437)) (node (lf 2007251) (lf 1130534361642156102) (lf 2007251) (lf 2007251)) (node (lf 117660630212694) (lf 1044953871141240858) (lf 117660630212694) (lf 117660630212694)))) (node (node (node (lf 1122439) (lf 85768752545820) (lf 972891874627551280) (lf 1122439)) (node (lf 1062944631225090188) (lf 12214550582) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 12544308436063486623812) (lf 1130507969470382092) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 3277079) (lf 765686706665242632) (lf 3277079) (lf 3277079))) (node (node (lf 14026940557) (lf 1080956277062320168) (lf 14026940557) (lf 14026940557)) (node (lf 135252682399910) (lf 116561118183508) (lf 135252682399910) (lf 135252682399910)) (node (lf 1008927826794610844) (lf 1130517866014703642) (lf 1008927826794610844) (lf 1008927826794610844)) (node (lf 3408215) (lf 7969732107153134878732) (lf 3408215) (lf 3408215))) (node (node (lf 86322065875085) (lf 1053936877918699564) (lf 86322065875085) (lf 86322065875085)) (node (lf 112163408068740) (lf 117661971955796) (lf 112163408068740) (lf 112163408068740)) (node (lf 9224435015574619766954) (lf 134704133701680) (lf 9224435015574619766954) (lf 9224435015574619766954)) (node (lf 954855489039663144) (lf 107756703318038) (lf 954855489039663144) (lf 954855489039663144))) (node (node (lf 810740302977712260) (lf 1080969475765698612) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 130305886822541) (lf 136347495743588) (lf 130305886822541) (lf 130305886822541)) (node (lf 958549) (lf 134705745428568) (lf 958549) (lf 958549)) (node (lf 14228185172) (lf 7969930278730879074340) (lf 14228185172) (lf 14228185172))))) (node (node (node (node (lf 548899) (lf 15704612970) (lf 7674728331454972461094) (lf 548899)) (node (lf 2751782949) (lf 9150593965840568942644) (lf 2751782949) (lf 2751782949)) (node (lf 14966989007) (lf 1103458883646619656) (lf 14966989007) (lf 14966989007)) (node (lf 136905574121688) (lf 7674476113383164837896) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 81000833945388945089052676) (lf 116558702215196) (lf 1044949475913236548) (lf 81000833945388945089052676)) (node (lf 62125695672361) (lf 963882476215304250) (lf 62125695672361) (lf 62125695672361)) (node (lf 103367511432038389123694614) (lf 1130507970007253012) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 3309867) (lf 7453367386077380771848) (lf 3309867) (lf 3309867))) (node (node (lf 12147925139) (lf 954855486690852904) (lf 12147925139) (lf 12147925139)) (node (lf 94905178115550791936065562) (lf 1572954) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 123710025179345) (lf 1103512761596231716) (lf 123710025179345) (lf 123710025179345)) (node (lf 3359079) (lf 1044949472155140108) (lf 3359079) (lf 3359079))) (node (node (lf 1286289) (lf 963864884297777196) (lf 1286289) (lf 1286289)) (node (lf 5973270537) (lf 136353669906516) (lf 5973270537) (lf 5973270537)) (node (lf 131957436039342) (lf 1130525565012131902) (lf 131957436039342) (lf 131957436039342)) (node (lf 98965375107124) (lf 936859778536783894) (lf 98965375107124) (lf 98965375107124)))) (node (node (node (lf 1597603) (lf 7895981168451274506268) (lf 8191327237512327004198) (lf 1597603)) (node (lf 127554691563656) (lf 100062269489206) (lf 127554691563656) (lf 127554691563656)) (node (lf 101553901350691461298487312) (lf 1103486371437723656) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 3219847) (lf 936823494652641288) (lf 3219847) (lf 3219847))) (node (node (lf 253963) (lf 9150666010240467468316) (lf 8191327260602071187536) (lf 253963)) (node (lf 12282388627) (lf 6711623738) (lf 12282388627) (lf 12282388627)) (node (lf 8120901719) (lf 138000118136854) (lf 8120901719) (lf 8120901719)) (node (lf 3473723) (lf 1044949471886704648) (lf 3473723) (lf 3473723))) (node (node (lf 10256777044238822162438) (lf 1116985074618499112) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 105565935550622) (lf 16644571256) (lf 105565935550622) (lf 105565935550622)) (node (lf 1603345245796859940) (lf 1130517866820010022) (lf 1603345245796859940) (lf 1603345245796859940)) (node (lf 3473779) (lf 1071938082557001748) (lf 3473779) (lf 3473779))) (node (node (lf 11208532131) (lf 128654404042796) (lf 11208532131) (lf 11208532131)) (node (lf 113813212455107) (lf 14362132566) (lf 113813212455107) (lf 113813212455107)) (node (lf 974947) (lf 1103512763743715396) (lf 974947) (lf 974947)) (node (lf 100064618659894) (lf 891797393312710682) (lf 100064618659894) (lf 100064618659894)))) (node (node (node (lf 13221568645) (lf 98966515908636) (lf 1044946175633473578) (lf 13221568645)) (node (lf 26941055131685) (lf 918834386253217846) (lf 26941055131685) (lf 26941055131685)) (node (lf 5704933443) (lf 1130534357481406472) (lf 5704933443) (lf 5704933443)) (node (lf 3244301) (lf 7969732104954111623176) (lf 3244301) (lf 3244301))) (node (node (lf 1695903) (lf 864791195287994408) (lf 1695903) (lf 1695903)) (node (lf 4228309015) (lf 1117024657037197370) (lf 4228309015) (lf 4228309015)) (node (lf 52232909905947) (lf 16846225430) (lf 52232909905947) (lf 52232909905947)) (node (lf 3195211) (lf 7305577262904345001996) (lf 3195211) (lf 3195211))) (node (node (lf 711654513434574986) (lf 819749694074175532) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 1613893) (lf 1117004865827815500) (lf 1613893) (lf 1613893)) (node (lf 61030076604459) (lf 1130517867088445482) (lf 61030076604459) (lf 61030076604459)) (node (lf 3506557) (lf 891802890870751254) (lf 3506557) (lf 3506557))) (node (node (lf 88253503491431971867082756) (lf 98962757861428) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1495239061920055308) (lf 123152148234336) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 2023635) (lf 1130525565817438282) (lf 2023635) (lf 2023635)) (node (lf 136352327884920) (lf 7453232293481722200100) (lf 136352327884920) (lf 136352327884920)))) (node (node (node (lf 2751602697) (lf 10469457948) (lf 127558247759920) (lf 2751602697)) (node (lf 3288719399) (lf 12214632502) (lf 3288719399) (lf 3288719399)) (node (lf 121510330671253) (lf 1130514566540247052) (lf 121510330671253) (lf 121510330671253)) (node (lf 3244315) (lf 7674611221371986198536) (lf 3244315) (lf 3244315))) (node (node (lf 1204243) (lf 954868685393788968) (lf 1204243) (lf 1204243)) (node (lf 8120623145) (lf 1053958873923010644) (lf 8120623145) (lf 8120623145)) (node (lf 52232909938767) (lf 1103473179177041956) (lf 52232909938767) (lf 52232909938767)) (node (lf 3359067) (lf 7969741114352389636108) (lf 3359067) (lf 3359067))) (node (node (lf 1302559) (lf 954868685662224428) (lf 1302559) (lf 1302559)) (node (lf 1630279) (lf 1008922871475208276) (lf 1630279) (lf 1630279)) (node (lf 15906726061) (lf 134705073340464) (lf 15906726061) (lf 15906726061)) (node (lf 92368037249064) (lf 15569649686) (lf 92368037249064) (lf 92368037249064))) (node (node (lf 56628540153895) (lf 918833286875807796) (lf 56628540153895) (lf 56628540153895)) (node (lf 8707854109071898132620) (lf 16107044964) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 2007221) (lf 1130534362850115672) (lf 2007221) (lf 2007221)) (node (lf 1117010364661170262) (lf 7453250308979743342630) (lf 1117010364661170262) (lf 1117010364661170262))))) (node (node (node (node (lf 1204357) (lf 6346436651858344083484) (lf 7674737338654227218470) (lf 1204357)) (node (lf 2751782921) (lf 1080962874132447284) (lf 2751782921) (lf 2751782921)) (node (lf 16040714443) (lf 1130484879457419272) (lf 16040714443) (lf 16040714443)) (node (lf 1007675) (lf 6124985639985762959368) (lf 1007675) (lf 1007675))) (node (node (lf 95118293049477) (lf 117658213859356) (lf 7674755370644922777670) (lf 95118293049477)) (node (lf 11216124826914795126800) (lf 1117004865827602490) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 9076798002144061571270) (lf 1130514567077117972) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3260721) (lf 1044942874816839688) (lf 3260721) (lf 3260721))) (node (node (lf 12147990677) (lf 963862685945610280) (lf 12147990677) (lf 12147990677)) (node (lf 4094074925) (lf 15033958496) (lf 4094074925) (lf 4094074925)) (node (lf 15101272273) (lf 137999849750566) (lf 15101272273) (lf 15101272273)) (node (lf 3391851) (lf 891794094777614356) (lf 3391851) (lf 3391851))) (node (node (lf 15101075613) (lf 94564845830188) (lf 15101075613) (lf 15101075613)) (node (lf 5973352457) (lf 1080981565830021206) (lf 5973352457) (lf 5973352457)) (node (lf 202317723713616) (lf 1130512371275055172) (lf 202317723713616) (lf 202317723713616)) (node (lf 98965107032116) (lf 1071971067906097174) (lf 98965107032116) (lf 98965107032116)))) (node (node (node (lf 1409359877) (lf 8633850931400998748188) (lf 909820588183650346) (lf 1409359877)) (node (lf 90067113590792198824411146) (lf 918839889314283574) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 132506252353741) (lf 1103492968507588616) (lf 132506252353741) (lf 132506252353741)) (node (lf 3318163) (lf 6125012661583527231496) (lf 3318163) (lf 3318163))) (node (node (lf 1187979) (lf 7822194198753371848744) (lf 1071984268622544976) (lf 1187979)) (node (lf 4094074901) (lf 136347495645242) (lf 4094074901) (lf 4094074901)) (node (lf 8120967257) (lf 138001460477974) (lf 8120967257) (lf 8120967257)) (node (lf 3277119) (lf 8781623031379431981064) (lf 3277119) (lf 3277119))) (node (node (lf 1777813) (lf 8855491090059883266088) (lf 1777813) (lf 1777813)) (node (lf 1581246) (lf 9150539935839179931724) (lf 1581246) (lf 1581246)) (node (lf 13208400242012121219142) (lf 127554489851942) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3408249) (lf 7674737328758622568468) (lf 3408249) (lf 3408249))) (node (node (lf 12013854883) (lf 864791196093300788) (lf 12013854883) (lf 12013854883)) (node (lf 927853687049044106) (lf 136353804124246) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1007699) (lf 1130517868967493702) (lf 1007699) (lf 1007699)) (node (lf 9328869434) (lf 7453340374375221149722) (lf 9328869434) (lf 9328869434)))) (node (node (node (lf 11074183301) (lf 819740900799725596) (lf 1044953872214982698) (lf 11074183301)) (node (lf 24741897609229) (lf 9150539923744552026166) (lf 24741897609229) (lf 24741897609229)) (node (lf 14295916691) (lf 1130484879725854732) (lf 14295916691) (lf 14295916691)) (node (lf 3244303) (lf 7231871349203642138632) (lf 3244303) (lf 3244303))) (node (node (lf 1140957193) (lf 8264961092519480180776) (lf 1140957193) (lf 1140957193)) (node (lf 34638307581975) (lf 963882483328925772) (lf 34638307581975) (lf 34638307581975)) (node (lf 12765696389844703002650) (lf 1130494776270176282) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3178833) (lf 8191020978444014092300) (lf 3178833) (lf 3178833))) (node (node (lf 1286173) (lf 8633895976193365557292) (lf 1286173) (lf 1286173)) (node (lf 6778626117) (lf 9150666036628746534988) (lf 6778626117) (lf 6778626117)) (node (lf 13355992207350703931434) (lf 1103512761998884906) (lf 13355992207350703931434) (lf 13355992207350703931434)) (node (lf 774704907143184412) (lf 909818389160312854) (lf 774704907143184412) (lf 774704907143184412))) (node (node (lf 99517413499043) (lf 12080070708) (lf 99517413499043) (lf 99517413499043)) (node (lf 112713566560397) (lf 15033204832) (lf 112713566560397) (lf 112713566560397)) (node (lf 2056371) (lf 972891876976427088) (lf 2056371) (lf 2056371)) (node (lf 1117004866834595916) (lf 909817289648767012) (lf 1117004866834595916) (lf 1117004866834595916)))) (node (node (node (lf 756683911430455428) (lf 1008911880117026844) (lf 7674737351848366751806) (lf 756683911430455428)) (node (lf 4228243499) (lf 128655075131446) (lf 4228243499) (lf 4228243499)) (node (lf 9003002017000365523092) (lf 1130522263121756172) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3195173) (lf 909801896485978120) (lf 3195173) (lf 3195173))) (node (node (lf 10403094675) (lf 105564391391272) (lf 10403094675) (lf 10403094675)) (node (lf 1405189058061565992) (lf 117660629811286) (lf 1405189058061565992) (lf 1405189058061565992)) (node (lf 123710025162911) (lf 1130507971080994852) (lf 123710025162911) (lf 123710025162911)) (node (lf 3375457) (lf 7674611223571009454092) (lf 3375457) (lf 3375457))) (node (node (lf 4228112407) (lf 105564659810348) (lf 4228112407) (lf 4228112407)) (node (lf 98531217821735768159698950) (lf 9150593983432754987092) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1080994218401956012) (lf 16846225456) (lf 1080994218401956012) (lf 1080994218401956012)) (node (lf 1116985075625295912) (lf 972881979022753814) (lf 1116985075625295912) (lf 1116985075625295912))) (node (node (lf 88859811084653856798556166) (lf 7896161325630509187124) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5436465227) (lf 1117024657037197414) (lf 5436465227) (lf 5436465227)) (node (lf 8121147447) (lf 1130534363252768862) (lf 8121147447) (lf 8121147447)) (node (lf 136348502523994) (lf 909818389160394790) (lf 136348502523994) (lf 136348502523994)))))) (node (node (node (node (node (lf 548869) (lf 15033524320) (lf 7305766428382346068006) (lf 548869)) (node (lf 6715398561535624495238) (lf 9150539922645040398388) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 6375989323) (lf 136355548954736) (lf 6375989323) (lf 6375989323)) (node (lf 16712130743) (lf 630578716099051528) (lf 16712130743) (lf 16712130743))) (node (node (lf 1155211) (lf 918820091930968092) (lf 1044953873557159998) (lf 1155211)) (node (lf 11745452199) (lf 12885639226) (lf 11745452199) (lf 11745452199)) (node (lf 52232775720983) (lf 1130534357749841932) (lf 52232775720983) (lf 52232775720983)) (node (lf 3227943) (lf 1071931485487235080) (lf 3227943) (lf 3227943))) (node (node (lf 1220629) (lf 8265060171711282511912) (lf 1220629) (lf 1220629)) (node (lf 33539064422427) (lf 1080981571198910550) (lf 33539064422427) (lf 33539064422427)) (node (lf 1008928926440472734) (lf 1103496268921569316) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3514795) (lf 7969876222341210996748) (lf 3514795) (lf 3514795))) (node (node (lf 1826975) (lf 12886310956) (lf 1826975) (lf 1826975)) (node (lf 117661570228358) (lf 1080980466318491732) (lf 117661570228358) (lf 117661570228358)) (node (lf 61030076833871) (lf 1103490773108179006) (lf 61030076833871) (lf 61030076833871)) (node (lf 105564660129836) (lf 936856480001851414) (lf 105564660129836) (lf 105564660129836)))) (node (node (node (lf 1335431) (lf 756690506016423964) (lf 7969903258232626429990) (lf 1335431)) (node (lf 92919941079177) (lf 131953475846196) (lf 92919941079177) (lf 92919941079177)) (node (lf 1712209) (lf 1130493675550572552) (lf 1712209) (lf 1712209)) (node (lf 2007277) (lf 693629111150755848) (lf 2007277) (lf 2007277))) (node (node (lf 7526974222789667537028) (lf 85768752889884) (lf 1044953874094030918) (lf 7526974222789667537028)) (node (lf 3959857203) (lf 1117009263874179130) (lf 3959857203) (lf 3959857203)) (node (lf 1108007568553951430) (lf 134705744871444) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3178809) (lf 8191246156226359771144) (lf 3178809) (lf 3178809))) (node (node (lf 99516339626117) (lf 1080956277062582312) (lf 99516339626117) (lf 99516339626117)) (node (lf 1432179320012783646) (lf 128655746220134) (lf 1432179320012783646) (lf 1432179320012783646)) (node (lf 6913024067) (lf 1103490771497566246) (lf 6913024067) (lf 6913024067)) (node (lf 3375473) (lf 7453232284685629177876) (lf 3375473) (lf 3375473))) (node (node (lf 1008911880251736208) (lf 9150593961442522431532) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 58829979623499) (lf 9150593984532266614870) (lf 58829979623499) (lf 58829979623499)) (node (lf 1085498367919587536) (lf 1103500669115629636) (lf 1085498367919587536) (lf 1085498367919587536)) (node (lf 12080021515) (lf 7231871359099246788634) (lf 12080021515) (lf 12080021515)))) (node (node (node (lf 4630618117) (lf 7822230220953321111580) (lf 7674728333653995716650) (lf 4630618117)) (node (lf 129204227498147) (lf 105565330898998) (lf 129204227498147) (lf 129204227498147)) (node (lf 1008921229322190992) (lf 1103500665089097736) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3178761) (lf 7674539163777948139528) (lf 3178761) (lf 3178761))) (node (node (lf 1302667) (lf 94569274638376) (lf 1302667) (lf 1302667)) (node (lf 134152566751380) (lf 136347495727162) (lf 134152566751380) (lf 134152566751380)) (node (lf 15101272279) (lf 134703730999318) (lf 15101272279) (lf 15101272279)) (node (lf 3227975) (lf 5682263784414951669772) (lf 3227975) (lf 3227975))) (node (node (lf 50031738724379) (lf 864790096044785708) (lf 50031738724379) (lf 50031738724379)) (node (lf 13624713411) (lf 13690945612) (lf 13624713411) (lf 13624713411)) (node (lf 136355549880488) (lf 1130534359494672422) (lf 136355549880488) (lf 136355549880488)) (node (lf 3187075) (lf 8191327227616722354196) (lf 3187075) (lf 3187075))) (node (node (lf 1351717) (lf 9150404814656219037748) (lf 1351717) (lf 1351717)) (node (lf 1679437) (lf 128649974825050) (lf 1679437) (lf 1679437)) (node (lf 2023669) (lf 134705745281094) (lf 2023669) (lf 2023669)) (node (lf 475147) (lf 7969930273233320935450) (lf 475147) (lf 475147)))) (node (node (node (lf 188423) (lf 954848888547131420) (lf 972885277557686320) (lf 188423)) (node (lf 95119165653132) (lf 117659958689846) (lf 95119165653132) (lf 95119165653132)) (node (lf 48933972369477) (lf 1130494775330652172) (lf 48933972369477) (lf 48933972369477)) (node (lf 3162391) (lf 8191102041038283653128) (lf 3162391) (lf 3162391))) (node (node (lf 5436219409) (lf 918826688061063208) (lf 5436219409) (lf 5436219409)) (node (lf 1107989974220161190) (lf 1117004870659801164) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 14832804045) (lf 1130511268944838682) (lf 14832804045) (lf 14832804045)) (node (lf 3490133) (lf 6272586616372495335436) (lf 3490133) (lf 3490133))) (node (node (lf 1279055281468375052) (lf 1008900880973905964) (lf 1279055281468375052) (lf 1279055281468375052)) (node (lf 117111747289221) (lf 8634040113371674230868) (lf 117111747289221) (lf 117111747289221)) (node (lf 9224444023324234498250) (lf 134703462531120) (lf 9224444023324234498250) (lf 9224444023324234498250)) (node (lf 810740301231980584) (lf 93461709930518) (lf 810740301231980584) (lf 810740301231980584))) (node (node (lf 6641602578041397330052) (lf 1008911881727639604) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 121510062301325) (lf 9150666047623862812768) (lf 121510062301325) (lf 121510062301325)) (node (lf 2007157) (lf 1103512764549021776) (lf 2007157) (lf 2007157)) (node (lf 116557561512020) (lf 7674737337554715590692) (lf 116557561512020) (lf 116557561512020))))) (node (node (node (node (lf 548875) (lf 1138788) (lf 1044939578295173158) (lf 548875)) (node (lf 819750800901554310) (lf 117659824472116) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 7449862223) (lf 138002266234954) (lf 7449862223) (lf 7449862223)) (node (lf 136905775456473) (lf 7231754255613330292744) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 1155085) (lf 954848889755303964) (lf 8781541999571487998020) (lf 1155085)) (node (lf 16040452263) (lf 131954281152570) (lf 16040452263) (lf 16040452263)) (node (lf 65427317907479) (lf 1130496974890811412) (lf 65427317907479) (lf 65427317907479)) (node (lf 3162411) (lf 7674701293364533772296) (lf 3162411) (lf 3162411))) (node (node (lf 10182836931262867980292) (lf 112161460944936) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 94905178124558541550665770) (lf 12885721178) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 193520556818520) (lf 1103503965503078436) (lf 193520556818520) (lf 193520556818520)) (node (lf 3457381) (lf 7674755338759085572108) (lf 3457381) (lf 3457381))) (node (node (lf 1302685) (lf 954857685848326188) (lf 1302685) (lf 1302685)) (node (lf 4765294601) (lf 128657088397396) (lf 4765294601) (lf 4765294601)) (node (lf 131957436268750) (lf 1130517868430622782) (lf 131957436268750) (lf 131957436268750)) (node (lf 11543085063) (lf 936857579513495574) (lf 11543085063) (lf 11543085063)))) (node (node (node (lf 1597579) (lf 774704901707366428) (lf 7969930279830390702118) (lf 1597579)) (node (lf 92919873962120) (lf 963870381587251254) (lf 92919873962120) (lf 92919873962120)) (node (lf 62128917192781) (lf 1130496974085505032) (lf 62128917192781) (lf 62128917192781)) (node (lf 3162371) (lf 882780298318888968) (lf 3162371) (lf 3162371))) (node (node (lf 139271) (lf 10469818396) (lf 8191291228506517274698) (lf 139271)) (node (lf 12148170915) (lf 1117010363385823290) (lf 12148170915) (lf 12148170915)) (node (lf 66526426882133) (lf 137999715434518) (lf 66526426882133) (lf 66526426882133)) (node (lf 3309881) (lf 7969903241739952013320) (lf 3309881) (lf 3309881))) (node (node (lf 7822230220957683957892) (lf 8855446054063609479208) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 106115691372703) (lf 15705047146) (lf 106115691372703) (lf 106115691372703)) (node (lf 1603345245797105732) (lf 909818392448942118) (lf 1603345245797105732) (lf 1603345245797105732)) (node (lf 3482023) (lf 765693303735009300) (lf 3482023) (lf 3482023))) (node (node (lf 2886000675) (lf 1116987273641771052) (lf 2886000675) (lf 2886000675)) (node (lf 99740291179273090748661770) (lf 1053959967663243350) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 132506990739664) (lf 1130525565414785092) (lf 132506990739664) (lf 132506990739664)) (node (lf 963870384875814966) (lf 1044926383350136858) (lf 963870384875814966) (lf 963870384875814966)))) (node (node (node (lf 9463472261) (lf 810733701679185948) (lf 8781541985277836836906) (lf 9463472261)) (node (lf 1053936882281627786) (lf 12886392886) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 1728595) (lf 134705744773128) (lf 1728595) (lf 1728595)) (node (lf 3293449) (lf 738665108900970504) (lf 3293449) (lf 3293449))) (node (node (lf 1433735) (lf 810740298614734888) (lf 1433735) (lf 1433735)) (node (lf 3691405351) (lf 1080992560946430010) (lf 3691405351) (lf 3691405351)) (node (lf 16711885013) (lf 134704670638102) (lf 16711885013) (lf 16711885013)) (node (lf 3408201) (lf 666609713886167052) (lf 3408201) (lf 3408201))) (node (node (lf 85232590831888008332066826) (lf 8633886968994110799916) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 14161600707) (lf 1080976068271964236) (lf 14161600707) (lf 14161600707)) (node (lf 136355549880488) (lf 1130511270018580522) (lf 136355549880488) (lf 136355549880488)) (node (lf 3416479) (lf 84665616777238) (lf 3416479) (lf 3416479))) (node (node (lf 55528894308389) (lf 963869282075623476) (lf 55528894308389) (lf 55528894308389)) (node (lf 44535388872717) (lf 15704342618) (lf 44535388872717) (lf 44535388872717)) (node (lf 2007219) (lf 1103496271471706186) (lf 2007219) (lf 2007219)) (node (lf 123158188351584) (lf 747687701318516772) (lf 123158188351584) (lf 123158188351584)))) (node (node (node (lf 1368199) (lf 1053928081825677340) (lf 127557308121136) (lf 1368199)) (node (lf 129753983254668) (lf 1008906378800791606) (lf 129753983254668) (lf 129753983254668)) (node (lf 12544308436063486623764) (lf 1103489670241091596) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 3293463) (lf 7231889363602151653384) (lf 3293463) (lf 3293463))) (node (node (lf 1187977) (lf 1116985074618155048) (lf 1187977) (lf 1187977)) (node (lf 1107989974220161190) (lf 1008922877649223764) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1826911) (lf 1130525562596212762) (lf 1826911) (lf 1826911)) (node (lf 3424599) (lf 7231871351402665394188) (lf 3424599) (lf 3424599))) (node (node (lf 10537312397) (lf 1116987273641410604) (lf 10537312397) (lf 10537312397)) (node (lf 116561454579844) (lf 1080980466318393428) (lf 116561454579844) (lf 116561454579844)) (node (lf 9224444022773874507946) (lf 138002668585008) (lf 9224444022773874507946) (lf 9224444022773874507946)) (node (lf 954855489308098600) (lf 111055640854550) (lf 954855489308098600) (lf 954855489308098600))) (node (node (lf 810742502000967812) (lf 1116998272784728116) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 8707854109071898132676) (lf 835684) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 958517) (lf 127557845344344) (lf 958517) (lf 958517)) (node (lf 1008923973604081750) (lf 8191327236412815376420) (lf 1008923973604081750) (lf 1008923973604081750))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1117024658043895920) (lf 7969876236634862157862) (lf 77978150488493595035746308)) (node (lf 22542605918217) (lf 123157382692916) (lf 22542605918217) (lf 22542605918217)) (node (lf 16040730831) (lf 1130480481410842632) (lf 16040730831) (lf 16040730831)) (node (lf 2056315) (lf 7969624018563054534664) (lf 2056315) (lf 2056315))) (node (node (lf 81000834017446539126980612) (lf 8265105201110486532124) (lf 8191327254005001420868) (lf 81000834017446539126980612)) (node (lf 11215841098488869093392) (lf 112156226453562) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 119311441748167) (lf 1103489670777962516) (lf 119311441748167) (lf 119311441748167)) (node (lf 3178801) (lf 7674728314962298044424) (lf 3178801) (lf 3178801))) (node (node (lf 14295408787) (lf 9150539916047970631720) (lf 14295408787) (lf 14295408787)) (node (lf 4094124085) (lf 123158188032096) (lf 4094124085) (lf 4094124085)) (node (lf 15101321433) (lf 1130534359360454692) (lf 15101321433) (lf 15101321433)) (node (lf 3408231) (lf 1044953870201716748) (lf 3408231) (lf 3408231))) (node (node (lf 1581213) (lf 8265105209906579554348) (lf 1581213) (lf 1581213)) (node (lf 5973352517) (lf 1008923970718351446) (lf 5973352517) (lf 5973352517)) (node (lf 131407344681134) (lf 138004280098878) (lf 131407344681134) (lf 131407344681134)) (node (lf 105565196288007) (lf 127556905418774) (lf 105565196288007) (lf 105565196288007)))) (node (node (node (lf 7158066364012550996100) (lf 8264916049926136627228) (lf 1044953871946547238) (lf 7158066364012550996100)) (node (lf 1400875) (lf 100062403706934) (lf 1400875) (lf 1400875)) (node (lf 123709085573325) (lf 1130507969201946632) (lf 123709085573325) (lf 123709085573325)) (node (lf 3227907) (lf 972852292208476168) (lf 3227907) (lf 3227907))) (node (node (lf 385055) (lf 131951865233436) (lf 1044953874765119568) (lf 385055)) (node (lf 1482805) (lf 6845841466) (lf 1482805) (lf 1482805)) (node (lf 6510288981) (lf 16442064918) (lf 6510288981) (lf 6510288981)) (node (lf 3522875) (lf 8781587002582412951560) (lf 3522875) (lf 3522875))) (node (node (lf 10256777044239291965446) (lf 11275108392) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 105565935485086) (lf 954875278034370636) (lf 105565935485086) (lf 105565935485086)) (node (lf 61029808365607) (lf 1103500667102363686) (lf 61029808365607) (lf 61029808365607)) (node (lf 3506547) (lf 7305793440084505690132) (lf 3506547) (lf 3506547))) (node (node (lf 11476967587) (lf 131952938975276) (lf 11476967587) (lf 11476967587)) (node (lf 129206509478091) (lf 9150639020528540401750) (lf 129206509478091) (lf 129206509478091)) (node (lf 974931) (lf 1130534361507938372) (lf 974931) (lf 974931)) (node (lf 12214919222) (lf 909811792090628122) (lf 12214919222) (lf 12214919222)))) (node (node (node (lf 10000375941) (lf 819740897981153308) (lf 8781559999676346351658) (lf 10000375941)) (node (lf 33538393350187) (lf 8633995060882726027318) (lf 33538393350187) (lf 33538393350187)) (node (lf 6107619411) (lf 666609718516678668) (lf 6107619411) (lf 6107619411)) (node (lf 3293453) (lf 1044925282630533128) (lf 3293453) (lf 3293453))) (node (node (lf 1695919) (lf 7527091329569755938856) (lf 1695919) (lf 1695919)) (node (lf 3691307031) (lf 16107044922) (lf 3691307031) (lf 3691307031)) (node (lf 52232909840411) (lf 134706147213334) (lf 52232909840411) (lf 52232909840411)) (node (lf 3244363) (lf 7453151215494289850380) (lf 3244363) (lf 3244363))) (node (node (lf 86871888846986) (lf 7896026213243641315372) (lf 86871888846986) (lf 86871888846986)) (node (lf 6778560579) (lf 13691043916) (lf 6778560579) (lf 6778560579)) (node (lf 58830516477995) (lf 1130522265135022122) (lf 58830516477995) (lf 58830516477995)) (node (lf 3539325) (lf 909817289648668694) (lf 3539325) (lf 3539325))) (node (node (lf 88255274378863047984037892) (lf 98962892079156) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 114912724082885) (lf 1053965465221365856) (lf 114912724082885) (lf 114912724082885)) (node (lf 2023603) (lf 138004280197194) (lf 2023603) (lf 2023603)) (node (lf 1572999) (lf 1044926384021225508) (lf 1572999) (lf 1572999)))) (node (node (node (lf 9740061023700435124228) (lf 918839887569453084) (lf 130857453862960) (lf 9740061023700435124228)) (node (lf 4228259887) (lf 1053942375477198902) (lf 4228259887) (lf 4228259887)) (node (lf 9003002018649834406084) (lf 1103496267310956556) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3293467) (lf 7969759126551875895304) (lf 3293467) (lf 3293467))) (node (node (lf 1543675923) (lf 963875884648546344) (lf 1543675923) (lf 1543675923)) (node (lf 8120606761) (lf 1080980471687282772) (lf 8120606761) (lf 8120606761)) (node (lf 12913153249393756454942) (lf 1130494776941264932) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3391835) (lf 8191102043237306908684) (lf 3391835) (lf 3391835))) (node (node (lf 2080595991) (lf 963875884916981804) (lf 2080595991) (lf 2080595991)) (node (lf 6912925767) (lf 1008922871609426004) (lf 6912925767) (lf 6912925767)) (node (lf 16175177933) (lf 138003608223792) (lf 16175177933) (lf 16175177933)) (node (lf 92368037265448) (lf 130849266073622) (lf 92368037265448) (lf 92368037265448))) (node (node (lf 56628540137507) (lf 8855355988668131672116) (lf 56628540137507) (lf 56628540137507)) (node (lf 8707854107422429315212) (lf 16643981412) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2023543) (lf 134705745477726) (lf 2023543) (lf 2023543)) (node (lf 14362402902) (lf 8191120071929467584550) (lf 14362402902) (lf 14362402902))))) (node (node (node (node (lf 1335429) (lf 756690503197851676) (lf 7969885243834116915238) (lf 1335429)) (node (lf 3288670245) (lf 1116991671688282164) (lf 3288670245) (lf 3288670245)) (node (lf 14966972615) (lf 134699301388296) (lf 14966972615) (lf 14966972615)) (node (lf 2056427) (lf 7231790284410349322248) (lf 2056427) (lf 2056427))) (node (node (lf 112710479093893) (lf 10469720092) (lf 7969930297422576746566) (lf 112710479093893)) (node (lf 11216124826914795094032) (lf 13690830906) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 999917878962176198) (lf 1103496267847827476) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 3309873) (lf 8781532959386884407304) (lf 3309873) (lf 3309873))) (node (node (lf 14295474325) (lf 117659019165736) (lf 14295474325) (lf 14295474325)) (node (lf 4094074909) (lf 12885737572) (lf 4094074909) (lf 4094074909)) (node (lf 1013431976714764496) (lf 1103486373450989606) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3441003) (lf 909808493555531796) (lf 3441003) (lf 3441003))) (node (node (lf 1581201) (lf 1053936877918961708) (lf 1581201) (lf 1581201)) (node (lf 1477229061658427460) (lf 1117010363385856086) (lf 1477229061658427460) (lf 1477229061658427460)) (node (lf 202317723713584) (lf 1130514570298343492) (lf 202317723713584) (lf 202317723713584)) (node (lf 1116991672695062580) (lf 127557845057558) (lf 1116991672695062580) (lf 1116991672695062580)))) (node (node (node (lf 2483101701) (lf 9150359765465805717532) (lf 972870983906361386) (lf 2483101701)) (node (lf 90068884478223274941366282) (lf 954868686333313078) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 123709085556881) (lf 1130514566271811592) (lf 123709085556881) (lf 123709085556881)) (node (lf 3416479) (lf 6272586614173472079880) (lf 3416479) (lf 3416479))) (node (node (lf 1187975) (lf 7895981175048344272936) (lf 1071984269159415896) (lf 1187975)) (node (lf 3557072917) (lf 737338) (lf 3557072917) (lf 3557072917)) (node (lf 123709622509781) (lf 134703328296982) (lf 123709622509781) (lf 123709622509781)) (node (lf 3309887) (lf 1044957168468213768) (lf 3309887) (lf 3309887))) (node (node (lf 14563844233) (lf 128654135607336) (lf 14563844233) (lf 14563844233)) (node (lf 1597507) (lf 116561923440716) (lf 1597507) (lf 1597507)) (node (lf 13208400242012121219110) (lf 134705745018918) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3424633) (lf 7969885233938512265236) (lf 3424633) (lf 3424633))) (node (node (lf 15235080355) (lf 7822239241346715402292) (lf 15235080355) (lf 15235080355)) (node (lf 8634004080183119200394) (lf 123152013983834) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1007667) (lf 1103500669249847366) (lf 1007667) (lf 1007667)) (node (lf 9060515898) (lf 7674728324857902694426) (lf 9060515898) (lf 9060515898)))) (node (node (node (lf 13221666949) (lf 819740900933943324) (lf 909831583300042800) (lf 13221666949)) (node (lf 33538393350181) (lf 116560447045686) (lf 33538393350181) (lf 33538393350181)) (node (lf 14430134467) (lf 137998104707084) (lf 14430134467) (lf 14430134467)) (node (lf 3260687) (lf 7305658325498614562824) (lf 3260687) (lf 3260687))) (node (node (lf 3288473613) (lf 819747497869492264) (lf 3288473613) (lf 3288473613)) (node (lf 65425170161703) (lf 112163071672396) (lf 65425170161703) (lf 65425170161703)) (node (lf 12765696388194831515674) (lf 1130496975293464602) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3375445) (lf 1044916486805815308) (lf 3375445) (lf 3375445))) (node (node (lf 15944730714125) (lf 100067101294636) (lf 15944730714125) (lf 15944730714125)) (node (lf 6778691653) (lf 131955086458956) (lf 6778691653) (lf 6778691653)) (node (lf 131407546245347) (lf 1130534359763107882) (lf 131407546245347) (lf 131407546245347)) (node (lf 1116978478555529244) (lf 936839987327189014) (lf 1116978478555529244) (lf 1116978478555529244))) (node (node (lf 99517413531813) (lf 918839889180065844) (lf 99517413531813) (lf 99517413531813)) (node (lf 121509793849485) (lf 1117015860944093280) (lf 121509793849485) (lf 121509793849485)) (node (lf 1859795) (lf 1103503968455868496) (lf 1859795) (lf 1859795)) (node (lf 1117004867103031372) (lf 972867685371478052) (lf 1117004867103031372) (lf 1117004867103031372)))) (node (node (node (lf 106507) (lf 105563586068508) (lf 7969885257028256448574) (lf 106507)) (node (lf 7449468971) (lf 131953610063926) (lf 7449468971) (lf 7449468971)) (node (lf 9003002018649834291348) (lf 1103503963892465676) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3227941) (lf 936823494652854280) (lf 3227941) (lf 3227941))) (node (node (lf 14161191059) (lf 1053947877196120104) (lf 14161191059) (lf 14161191059)) (node (lf 171531867439144) (lf 1008923977160851542) (lf 171531867439144) (lf 171531867439144)) (node (lf 123160269340878) (lf 1103489671851704356) (lf 123160269340878) (lf 123160269340878)) (node (lf 3408225) (lf 7969759128750899150860) (lf 3408225) (lf 3408225))) (node (node (lf 6375596055) (lf 105564659826732) (lf 6375596055) (lf 6375596055)) (node (lf 118211393151171) (lf 123159530176596) (lf 118211393151171) (lf 118211393151171)) (node (lf 1957999) (lf 134706147213360) (lf 1957999) (lf 1957999)) (node (lf 11275427880) (lf 999903577189629974) (lf 11275427880) (lf 11275427880))) (node (node (lf 88859811120685952419553286) (lf 8265096207105371308084) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 5436465223) (lf 16107044966) (lf 5436465223) (lf 5436465223)) (node (lf 7986798679) (lf 130857453920366) (lf 7986798679) (lf 7986798679)) (node (lf 136348770959450) (lf 936839987327270950) (lf 136348770959450) (lf 136348770959450)))))))
set_option maxRecDepth 524288 in
private def p33900 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x469e0dd8250932b457468b8d47042a26528cfc2cd233946468918296932b36048ae8d171a8e06ac8cc8087015e188c30f827504d20a241288031133e33cc0c28994a31b09d40349172a2bb06148ae51758422081c1668130a2bb46640578d8104c6357c139808304a646340ae918f19e6467c8ae8cd92322019c0bb8c5501c645b68b691731bd245a48ba515da33202bc1318d5f1a8e06bc8cf918d02ba463c6798d8104e626560348cd922ba0b5c0bb8994a33f36048cf82191a8d467e6c08225232231528c6cd81233e31541129199234633cc8c682cd233e315403291a70c62199c66c915d235305dc09851a7a33202bc6c0919f18aa038c1318d5f04e6094c8d2c697052d468e0b5918ea31b46640578d81233e3154071806504c6357c139825306760a346a38225035e0a5c34b86310d0646340fd51a1807a01da8cfc5db0ba246446a3919f06660cec06b81970282068c66c8df50a0a0b5c6fe84a1090e216a8cfc3352323466402c806d2322089c03e519d852e448c0fd519b8e8e1a0a8ccc0af232f188c30f826b04de022c14481f0a32302bc311861f017a030c075826b04de07c60db8250815f46246af81f11b02096464380eb2312357c6c081f104b2321c04382551a2e0164052816b19e605740f891891abe360412c8c87010e095468b8059014a05bc65580a904e6020c07c80af19b2019c0bb9191026219ac31c865d0176464c8b48dd9232b37f48c2c3fd2309464e30f912907ba0f6c6e68db7071637a2362c7470d8902be6c080e71bd243a46fe8cd909de02c4057818503e246246af80830c3e176c2e8915d232204c433486350ce605340a7823909ae37648948dcd094e12345dc5191830a0b3416b833b051a351a8c7c08902ad45962ee85d100de0bac8b2518b8c62191c03b499f8312456a4cac13103f6256633687230d111e46071878f826201dc3c5c6670e8e191a3c4c7490cc507c60c281f1042226b42ee85d10b921e2419d878b058a0b1c02e81eb036a0baa3c5c21103d2254c0e78d168f1307c41468d47043236020f8c185231633643c891891abe1e3c4b2861f133e08ec3c5878d0f1207c404185db0ba236048b68de921d203cc6fe80d908263734253848d13291e463c7828d065a351c16b89588f1f1e443c7828d065a351c4af918d85ae33623c8c79123170cdc1468335066525c63ac87308f23187c2ed85d1031a06246fe8cd919e6135c6ec9129231637323c7c1852312357c4b8861f136a08ec3c7808303e236048b68de90f261e442ed85d121d203cc6fe80d90826373466c918b894e12344cd51898c3e45ee045917aa30f0f6c1e0515d81ea03ec8ae5185a1d237a2889c08d2225460e0338130a30318f4345517f866e0a34175471d8e9e1c728bec68b017618f4330517b851209328bcc1990a0945d68748dfc83e345e48ba8cf283d307a400f81f0a2f305d405a80b1135a02240ab815b02d205740b5801d006203d46558c870086024c32986550c6a18e434c866522f208440f58d17039e043a8bcc0b701620a5c6c05177835e07ea8bac17719b145ce14b917181761a5c8b7c7470cb145b630f80e7052e1a5c318865901760ff41ff9166a2d7015c05251698c3e102c20391679b9a44a46ec5165819a033c19d51638182030c19d516180de0a340da82068e5b01bc14681b504111906320872ca2bf0154875515d99e6456e044815aa2b3176c2e88383070a107c25043358bba17441754333866a034c19951578c3e0a442cb80d5066d4556311861f065a16a42d784c1882e165a0dfc5f30982184a0dec1bd037e17928a9c4cf2269190e3218744a1c717cc316474d8bf2183231fc63f0e9a438a8a8c60d0bd2453e8a0873ca29b047489ec5f522791916322914b8e9618828a4d1430a19451e2ff8377092144f615682c6a277063489e83368a231884288913b0e9945163039134a2871bfc8a0c63f0e9a188289fc05903d544f606b8506a2771d3c37f51398be6116426184e9023e11e289bc605099244d62f886128cf319e4371c7410dc51bd63ac86f4a267124436f86eb8eb21baa350c7410d4144c6144824884970a1c125512f8c1a1434226c73f0e821c02222c445018a1132896c5ed095a1144236512b811606dc144824aa253023420c834d0789449e2fa82c4a24b0a6c891c6830e8e1a5a890c3911d51447e364911d8e4619b288dc0cb01a200da88cc5eb0a6a445e310870d0e821d4288ac07108320e02889c41b0789444630284fea21f108c06c510d89c60fd2885c5d30bbe1282884c415220f061c280510587fa10d2881d0e921e1440627183f8a1ff15ec31646158be2185287ec51921f7105422550f981a6069a87bc61f15a51296036822d00f9127e25285d5093d43d628d862ca1e7105422580c10a0943c661f84d71899439e046834721cd43be209850380e20d141c144ff8a06035427f50ed8826112a875c06d01e201f2874c1870a32105428250e787ae10441de50e588260e02871c5e90c414386275862ca1bf1d643a550dd8376092286dc73d0e171d3c38550d98bb617342bd90d789c618b286ac61b074e137a869c45b08ba00da868c1bb050e083a867c61b09e2115c26d50cd896210ac86150cb896a12f457f50c9896a12f453050c7961212c458d460d8bd21832862c42d08622d22861c377073d) (ReplayFast.packedGroup 6 0x18e434382d700d2187c0fd91770352352c4c4c28904a1256e8d191ca8f2702bc3c881a51a3a0a0c034919718d6462403f8d4b0f260ccc4ad8989030a02ec19d80d71972472c0bf918f1aee06760ce8504931306bc03f828300d2084430f86590cb6197431886350c72191c348868703fa14ec6be8d69225235ac2aa823f04ba33ec1168c33007601da4adc793232e46246a58c6b034a347405780e101ba35bc619895b045a35f24adcc6b19f609744c48d690a76256c16b8cb8931331ac31286230c3e44a48778d6b1aca0fdc2aa83cd13111e4e0d283348f23187c204840d0ebb35ac8948d68834b02bc1468791232e1d7464281a502ea0cdc3c991e523951e4e0ba80b104fe020c108806f133209643c982970d2e1a6431886350d1e194c6f290e901e6473406c918f02d210440ae8093000a010c11f8555193937960ba86230b5626dc2cd8ccd1bca05dc114822b19da342c8c7815d236126660ba91d318bd06960578c8504fe020c3ae82110f22465c8c4828d00de061419b833b059a46f40d28c5f133209546328227182e47c4201840f18f243a4640499998be019c13f80830c3e176c2e8879323aa31e487480f319020364208841318ea31cc2538555091a26620d2c25900120fec201840f0f26036407981a50a0a37828dec27f010608446358cb9238a43a46b7840323ee46f461951c5997209fc04182111aee103c8fb8c33044e471467d915b231e05a407a91c3192547de03391f3807603748b751c58422089c09d91c48013020c12c80df0011478e8948dc4990b1d743c89197231202bc6a58c6923c6037c03f827904220a340c28c8506760b3465a800923e20984617822719f1478e3c8919723120a340ba91e3066d1d763c8919723120a34057875d1a9631a413c807f01be061419b833b059a32d449e8c85235a478e8f291c8a35b019c8d64c858806103c6aa90e91ab124f607a80fb133e337a3aed1e3015e09fc0418791232e0a3403786230c3e061419b833b059a1d7462f8c8504aa31948f985ab18f2166c8fa8c17044a24f411c88eca3eb03bc3c651f3a1d23204207817f23e2305c02990eaa3e3019c07182250176196432e86310c72191c33591ef80ee000c0984c8580ce09fc04191d323aa31e407991ef044a321460b51ef8c3e1d9446180d90aaa104463a4c85843e321463291d780a612928eac0e70806475214ec29d0175474e0bb91e518c11d7612c875d118e46fe03791cf043e03bc657878d80a601f23aec259010601bc03391bf02ee231c112875d01e603bc8eb840318891d7606f825904fe020c8e980d90f1a1e140a381970eb9474e07d817700ce0fec8d651bf80de47944638225237e308c66d80ef00a6474a8d8c0df008a46c48f6c093052e47ae32991e98e921a628f1c0af0f220a340378c6b030a0cdc19d82cd23c632e4033827f010643a46b780e10806479467091cb23cf03ec8d651e3997209fc0418d77081e478c67091e5832e463a8f1c17f00ce03ec8f2866b23c618e40af865d192602ec06e813b186547960bf9182a3c719a433586350c7219cc32e814f0176135c06d80e11ad635bc8f0c08d082203623c8c1850f2146b68d680baa3bf1ce433551dd80de08228edc66b23b31ce432e51ad8cbe314688e81308f230a340758791036a0164043915d00de02bc19d80d9234646b41298c51042208228ebc279238231148eac0bb0b360a76330829d0c7b18f434f51d384223384112807d184547461128c22a39f08946104c518c46187c62891c923964734874841b0b56473c0bb8ccd1992166c2aa8acf02922f328e7c61f19da33ac2cd8555127a08a467851cda39a33bc0bf8caca39b05dc0bd8cd298a30b346288ce1197203ec8e682291af9473603381b50262199c31886a705f20adc0f64c51a38e0fec0da806f0012038c6288c2f044e0822628c0e3239a089c1148c50a39b038c037861f00fa308c8e08411220630fc2aa8924801309e430f829722e61a5c004806700d618c465a8cc50d1e44a411f85551991471e040808319bd470607380e3188946b60da80590bba17248b582c703dd1e46146808722ba01bc05786230bba172413491ad030a0cdc19d82cd058a03ac06c91a3236645ac3c891c112a60afc2ee85db020a324c6448c8b04f205dc04083fb00ce03ec8b980e701c6470c04385db0bb23074650804f0822104c054911b07ca0d4a8e0ccdb238e47023c8c791238e472412a91cb99c205dc65c51c999be05dc65a51c7995e05dc66d47918c4609a48b591c50f22336c8e0c081238147166708cfb1972324c07d91c2a2d7021c0b7916aa387019c15f82f9026246e43534791810e095466f8cb500ce03ec0cb80a50072013c3c88c2ea3830fec3118269010e17742ed8cfb195e336c67c806701f6470405480a5078e05bc082911b067e0ed40988d050cd2155431a86d5075d47060338039009e1e4461351b98e8e199a8d9d1b9009e46ca8dfc21f19c146f61158d7ca2df01dc05d916f0c8d46ee2468138a373188c146808722ba09a419b91b781d646d60cb80a4a36746c467d8225184d46c610f8223186546b600f8623051a021c8ae826901d602948d680d5235f065c19b51ad810e0a3403791ab830a03628d3c23911e146660c2833aa2bb187c8d340af8c46187c0579199010e45744ca828d04d2)) (q (ReplayFast.packedGroup 6 0x34ea104c291240e0cd48b291890c3e16442cb82090b320fec20b8423006206d44cf91c7239a231c8df91b300ce087c67c8c651a1609cc070829ca437188c30f90e9084616bc2c952078522187c8e1c0d50b2d0cd60048291233246241508334a383187c2cb51bb882e036249ec3931aa918de21185048543002414882110c3e455c0c2833b059a16442cb859922aa168c2108423045208ac8e0920705421a6c39c86370cd624f413991c2927b019c6ac8d51127a05fc8dd51c380ce0a4430f85970846108420e8083238647340bf899f1b8a31346888dd501ea06b401f92158686005a903cccd198a0e4c61051f7844233da8f4c0e92401472607e899ea387187c2c885970b320fec14e468f8e8e1a3a3c9c793246631a28dac5150945469630f8d53225235428c6c61f231a469c49f510381160a2430f824d04a646326a1c61f07820f6c1e3803b01293356034917703fe14ec6a84bafa3b245da534c7390d0d253e0988cb490bf038c06f8c168f27098412c8cf88c971ce4325463580d2086c8d046318c3e10242068d31225234a2186c0670176476c09c4009834a02bc1088793061a18d40048d30833b120424685091a75002630f91291a5210346598067243e09e42ee85d105d60ccc0c2922701ae0a240ce8d190012020c63380bb190a196469a86310b36486a31ac635015e1e4c0d2861f0bba17441758333244e032406b8289129e44a41e28033068e267c42f8cc519820e3c1c68c210282334251bc0e70175217e30f912904220b5c5d78d5119be14ec5348a37028e065c42f4baf80d209e48bb86830c621a5c5d780e701be0f6c29d8a78929f069491382890ba21774175833322c601a431a830d015e1e4c13c82110c4633244a782d7035e07ec34186310d2e375c5d780e301be30fc63a822d04d248c25d7c279052e08e451d4a6b8eb21ac231ac1a50bba174431a82eb066518d60d2863514d648a465a4a6b8c6a0c340d280af129e29ac9148d1894ef035419d4a6b8c3e44a42ee85d105d629ac1448a771aa129ae30f9129011a176c2e8833b01aa06341e284a7006a09446a88d590a7612345d7494fa452354a31ac30d015e1e4c13c8211034a17742e8808305d6458c91380c9129e33246988067035e0b5c8bb86850c6a1a4411f825304aa09646828a6b18e9253e0d2922701ae06142e885dd05d6458c11b8083015e1e4c13c82110c3e44a466a8d431966253c694819d045a10348fb8c2a9a87187c8948d4294ef14ec16b8a769a8709e41088d43198a14ec90391869a8717442ee82eb05ae48b266ac5d10bba0bac9168d4305ae33521edc61f011a44a41e08c7307b636f253dc1af12bb08fc3478631234918e634891e905350c3691580af08121e4c10881a50bba1744175833322c6061491380c9051218e465a895d0012317c8d18cad061a094c12a8caf14d701648da430d8aaa09e4108830d230d257605781a5244e0a2431c8cb50aaa06143c9861f12ba468c8cb921d18bd257605880af034a489c1448639196a15549158409010a1e4c13c82110c4632b48e690e90b5625746664639834a489c14481850ba21774175833324561e4c05786230c3e18e40bb82d723ca47248e6855521d216ac676859b14f525762cd92148c73069491382890ba217741758185245601a40578409074a02143c982790422187c16b91f1245e25746178555001245dc5358c170d0e468c31c8c230cba440c8e080ba92bb489c14485d10bba0bac199916308120844311861f045a09a4918813b23861554004895d2467095463251c3927a33e48e18c8ea463065c900522fa45a15546ad522d8c3e29f2915c0af081202143c98279042206942ee85d1196648a468c855505d60ccc8b18185244e035c4a7819d23ee30ac1168d42a3ef019c07180bb22e647dc32c825318ce18c48b58647234232320cec17702fe337469d819d231d253e68c86230c3e17742e4826919ee08bc1628255129e0afc09d8c8ca4530a24913c5dd0ba206148de52259a6214ec6dc5223a3d6025a910c7490ca545c68b8829aa43f039c06f8d35190a319a90ec259136948560d780690c3e2f3490a863124371a5c14f5219859a45da90bc61f19ba33ac29d912919d1437e2e2862121be1cc290ac6590d1e02ec0a48242861b14dc29c85550c46187c30b89b5179e43dc13481df09b20c340e38a2317e617bc29889718b8a25c4384521389ae2f3a908d1170a611d463a88620a41f01640525187810601a40d79187047e1a14906c7490d2147668ec8686a41701a48c3520986ba4462903c61f159a08e45fd51259a6230fc8c380e32249481632c87470ca1480e06f826105354806043804f0149229e41d884f03a2229a642c411190947fe204840d1b7147f631c91fb8cba02ea8fcc7390d8d474e34586fb0d954716034806b1a5146c60d48250a30f06bc0fe4c85810e187c8c34c51990a07ea4adcc510d111e4e0d28d1d015e1e4c0c291c51a9606bc65c895b01620a0c034821105ae468c0fd8ce1190b1a2407d8c5093330d0c246837c92b71e4c04380af0f22069468e828300d208444ad8175031232e467080811331256e3c98087034a347405791b112b632128e2c5dd0ba20a248dec2eb067546c630f8081010633846a5915b051237960188250990b32e43c8828300d208444ccc0bb0cba) (ReplayFast.packedGroup 6 0x61c6604c51830e338c6cc8d4d1b2a32f407d8c5102ea490430f8d8b249e44a41668d8924db123418651ffa3fe37342028dd8a4d709644c352698cb202ea933cc851b15499692b82771a99497e8e38cdf035e45f28c5d18b0cb1490630f84070816362c8948d88a47f48fc14182851a4148fe6a382811b31478e1c78db69983478c6ea4caf868e0e3c6734ab99a9e0e3c8d242db85be0b6c86f474b8aaa2ae2150c1870542060c0ba80d3018e019430f8cad1966334c040874b2482330465a8251006a06dc6578217248e3364141923f01aa033429d83831989490e0698596a2fb45f40fe4cc185420354069861f1982165c66c523f83fa1a2c37d86610176038c65c4cc18542061c6698183195a187c6608cc918a3135c2aa8bce8e97034c063861f035206bc1288cb4854317742e8925f0e960c8c16e82ef043a0a8491f82dd0502034c0328a3b061631440fd81ab03e131460ba8c50a47f497c3a582dd0bba174419182ef043a0a8403280e3248e48fc0c38dfd01020a049218d59061628ea921c17501aa034c063861f04a2093401a8253078a45cc2048dd4a47f019414082dd043a038c92382a10102060c0ba80d3018e28ec91f840f248548fe30f916d2462094c12642a18502060c0ba80d3018e0a84628c6870e721aec194474f81c60a7a3a5d25f043a060c3a78ce30e96497a3a7c0d3244d1d2e16b874a8e671d3c39985c48e971d2c0ba8065247e3142931d2271b294986071878ea333024c8cc868aa4bf034c9138d210306337492f8d1906160644549525f830e34ec06992271a4217742e882ef0306337406a80c70c3e094401a83c51a62135c16a8a6ca4bb019410b803f00ed496e1858324a4b3192c34d474b81a6031c30f81a9035e1d2a92bc27d04e63582646c3c51b8a0d1c1c78dae82db00ec01e8c6702da323292ac38f1a49494e1428d5ea4a30b546c5524f81aa034c06680c70c3e362c1e28035041d49362468ab0a4970b546a6524985aa3662660c0d5018e187c89483c5198a0d1c1c78cc0a48f035406991c08f1f01948f786fb0d1607ec00880050f1d47be032864f0cde47ba4adc95b22ed49162079168a3b347640ff524381760ca432f87230d79490630f8407081633248948cc4a47f09d46b0523b9ac20b7465c52398cc208f467dc6fb0d2907c630f8cfb1a96022c0f8523199e60c2c6af46cd836e09aa360c6c10d99481690280ba9a17342c087522f9a960c2c6b0522d81164552915c64b0ca9481e07d8130a3a3115c27884dca36713c45ee499f810608f20abcc611916055c2ee85d10306468c8cb82e882af267c8d98157044a33ea4cfcc8b0112055c1088c610b9217748e8899f2462079a4cfc5dd0ba200c40da899f05dd4746044801d0306056a8d9c22302ad4576311826ea2ab187c8aa46b38e9e1aca645cce122ba322c0ab813b23a146c61c98ceca35f0e4c67451998df6195a8aec15722ba0bdc8cc8141184608946705199820e18942e485d10c3e176c23c8613171a2cb408681971161457608385dd0b920b1c30f8a22a2ab06ec14382508c87190c3734c6198c248b287bc1850b9217748e4899f23460b1c018801d232e079a37bc74f0ded31860ab861f18c20bd46024c618c3e20545e781570b9217742e882f10c26288c26484d1058e2ee427f8be5022a0474278815919dd1cfe3a0873e9817198405d41578c3e055c49f4acf995a472464446e18e9e1b823a5c2511a990cd610282e68627166c567415782ae48aa150c0690c3e45dc0fd91b119bd055e189815719c20a8466e827500d20cd48cb80870012487430f916501d6061419d80d9059a107420b8ceb19da02140738a7b052e337c34d82510e7206a434381fa85430cd48cb8087243a45741504157a43a02240ab4313862643da358c6230cc710f42d54157831246bc0ab431384a617742e8861f0cc6462490e8313247206248fa82eb066e00249038d4b0b2209748aa822919f50c4e18986b10eb21d2c18c8c0b2365198e630922f233248fc91d8662a47f0b3491c923d85ae32f291acd8b08123662914c0890c3e48d2331c2cd247232f4033808904a617242e8861f1a4248f467e8227036a08a461b824f0c22358490f8d4d01c6096403b8c6d0c9205b43a48c950cc603dc91482f3165948f616692390112094c30f923f22b6034c126923ca47f0b3491c808904a6187c018824f247b353412a8d60a4770b3419e9239a43a48de0c4833aa33348bc67182cd243a466291ac24f049a00c4069915aa46706a41274313a45e0c4a918c2c7030603f40ad522f864648ae30f833d165d31862ee85d10c3e0ba453e4313863217242ee85d10c2e187c188831305520a9c53e8a23058e31848e482e898c317742e88ce318c20bac8abd157034948a6044816d192a043c0ae815702b2030400e80a482db02240b6521f811200ec01e8c6d192a05b607e816d02b131861298ce104b209546308cdb00b246de04391b6a43b0a4400452078312468c63551f5831217742e8861f00120a4419d833705d616448d1915504521e4a8dfc0eb22d5191632286b0a367185c31050f18c3e0a4420b85a30b25342e33187490c91082619a8209118d33e666f855519d5082610481a5066a459410c821f044a33dc8fa8c2a841317742e88291240e0cec10482ea98cb43c4611429d8432))) (q (q (ReplayFast.packedGroup 6 0x5ec0408c5105b637e2628c0e31ad514e601184d709aa49140bd80811ba2039462885391aa632346c5828d243a462e6988d6b1b93086c8c64539a48a02040bd8dd101ca019413880bb0cc21bec39280c91bb2303c30b8623051245546c58d310b5635ac2cd8ad70b120c2418285378a7214dc86f4c5189ae374407280231bb249140bd8081054201946e48df91aa609fc05d865d0e7219ac6288db39b66362a6fcc0650c3e022c8aa82511a62009c01a81a9036e0a0c682821722fa0e0c9124dc989ae374407280231bb249140bd808105420194212837505b6354c13f80bb0cba1ce43358c8d250636ce19d82cd1b65323626b8c519bb23744311830b0b562b5c2cd8d6a8aaf0b4c69842db8196008c26b8dd9248a05ec04080650c3e45541288d31036e0a0c68280bb042e00fc8c540238c3e3144011808d22521074646402398a2008c20b861f0b1e168c6fc402398a2375426c8c110046020403286170c3e378407283fd1b92035c138828f05220a2c6bb8d3b1b2a356410d81af02f202ec32d865d0b1e1d2439c85990d221a1c8b8824322ee095c2ab82da9b9337248e04dd784360a7c89191769b9331446f08421072637126d9d207250d3146628926301ae032426b861f1bae44a41e083d724e6168c6e4838f1b653496032840b23fa34926b2c0e301ba31aa692c0650d0e0e3c6928d65035e086c0fe4ab989ae2ae26ebc0d71bae49ce30f858e98a3498c1488c5125060e4c6c74c51a4c60a3c13880d70192135426b817b0046020430f8c5124f644a41e2834724e60e4c947c3991b3949ce9398dbca50b086c8be527b80ca185c30f8c0f1ba235ac69880e5080206bc10d80bb22fa196432d865d0e8e1d2439c858f0d2e1a4434385990536090c0fd82570a4a0b6a628d2630516033c26b8c50a483187c9205273871e3692931c61f0b2e008c26b8421083a49cc6dc5241811a0f1401492409baf168c6eb52158c3e022c12880272429490630f808d250a0f0290ac6230c3e022c126825101b206dc9474c51a4f64692011c1490296314401180cf052248546ca402399a60204150861f0046365419d82cd24c648b46bb8d5901c6089413991ef23e21bec1fd869f0b2648162cc829e8047187c18592151ab2009c011825098a3051c0a4808100ca314494a8427253209c4148828b24ce35349208d6101ba00ec12c920501254a6694a84170542187c2c99299011a0f041e28441253700a406c5299a52a105c30f85930b46135c6eb529598a21894311861f252a023420e83c1078a0d1c1fc808f25320a44933839325054a6694a841d23814a5e12a8208a52b314426b814901020a849438d8b1ba20a4419d8401059a489c9168d6b1aa6493613991f098a3135c30f830b249a009c0118029019e03441288c50a42b020415086230c3e0c2c6ac808b22aa0a2c126928d04a234ec6ea81a9036e0a04688803f242a378420b9294a42b019430f80e507fa02ec32d85970e92108431992151b894a1622080d8a49b135c185924d25020a2c9469284a52b0364947c0ed04dd4a36045861f0516094401a841d07894a1630f8db90842165a926c30b09ae051c0a480810542019430f840b24f6109c0798417249a354c945808d0782037401d80d9078e02541389204a4f7135c15086250c46187c192808d083a0f041e2834707f203ac1c980d905163552926c4171737187c1458596864b0e4c6e842a183060c940718ce117360a8455f5247890204ca150c18505420c94071922d245d2e6e5cd80d5064a038c06e80e507b635ac5cd818701a6035415091c1250a48b4940818525060c2c30f855503222a325cdc187030a0c9407280dd054248b4923924d24f64a245cd527f9bfa123466c4b9b8bb617441ba84a70c3e365465e8d991b1e31b42468c8524fe2e6a93dc5db0ba20dd4253927aa49b176c0c385d106ea129c0c2832501ca037407182a1245a4a2c946926706164934947929389ae35da926d24d190232146f05291990e32146f4528fa4e63752933cd951b1e31b426b9266a51b4a1c62f8c8519994a2e6ac8c691aaa135c6428d5287670eac1d9528986162afa8b4c30b0c3e45a2943ccd309ae3322942cdfd09ae459a93ed25324f9459e30f9166a507187c6c48d952252135c6c55281a34a135c6ac527f8aaa362a93ecd4d04fe36626c2c38f068e361293dccb51ab212345d05279891a04ca93bc3c7078149d6916893ca4e7176c27785d106ea129c55f8ab109ae1234664527182ae33e667c8cf2876715541d9525384fa494a937c38f1a9d493e240924981f604ca628c3c51aa50c96150832518a2358492381a498a30c946288791248e36028b4c55515a50eae13e830b002600540a983ab048531460c182a1245a471c1928d4b04fa05d403280bb0cbe1c8c35e8183064a33841508175245a352c13e848f86160c9a192c0d501a6187c2cb8183054248b48e3861f034a499462882a1245a0694932832522d21024247516983060a8491691c7034a49940ba80650176197c39186bd064e45a465a830b195945a60c182a1245a471c0d2926502ea019405d865f0e461af416a8328864b060c150922d238e05d40329231030e33646fe91690176197c39186bd24920c922a9c255052d123e30f840f249d122e07d84d70aa6054c27c8309091e122c86f524f881a) (ReplayFast.packedGroup 6 0xe4c0a544d9882a24f226ac48f0046135426c802302f20a1404080650176197439c866b0a6e340e15080651a52107c6598cd5a49e142229bc08b050a019405d865d0e7219ac32c87470d2e0c8c150861f0a6e033c06b85090902303c24c8c11043633541278cf784a60a5a66ac03522b13046032923b026e32e2607c08b0cb21d1c34b86470c3e35a410d8c0904a6093c0db925d1a05302614282968a6f022c15086230c3e09341288253004e06dc1378537083e03ac06c45378cb21d1c34b82851ad2086c14b44d9850a02040bc80650176197439c86870cb21d1c323837509b234c49128d6b043607f4002807689b3020403280bb0542136468e853701ae14141ca8393156334e428a8d348a6f022c32c87470c8e019430f8251036e33dc01f822100ed13661a1808b00ca02ec32e87390d8e0a8430f853b07260df4240850901ae10541288d6f03524a1226ac285010205e403280bb0cba1ce436382a11aa6346426c8d51083e135465a44d9854201941a1853b06fa0e4c2408d55082a1422247c023061237648c28d5f011645546a38323247e05e404082a1091e373420f8cd909ab142407d82dd09020c32247c2a1072a0e4c6fa8de9082a145428243098c3e108c1848327851e165a184c42302f207dc5cd8d191a9632d416fc21b04ff0b743c741f784ee0a0468e41b188461424240817901022e6c68c80991969052e6aa85151aad026607d82dd0619008e04c80230c3e44a46e2838f072636bc8738de08047026401180e31aed008e01180991bfa37542048081028a0a84032814b1b2a06c46ac827f0aaa07dc69d828d06760b348e691e7250d07de01180990c3e35dc004821b127d06c615080650c3e022c8aa8289231234ec128833b04a60a0c0d481b7059a344410b81fb0d061d1c34b82971aed052e01180991bfa052c91691691ab1052e04c8d3b004637f4204808102f2019414280bb0cbe1c8c35e84d91822185c6bb821b064e02040bc828506120c1429b81b08133008c0a5809903ee0b7c24780dd01ca0694933448f8132008c0a581f705be0cac13f808d248a05ec04080650c3e02ec32c87470ca206946b092830726363c247926685bf05ec040830b09aa491413e806505bd123e12c841124ee31ca0fbc14b09aa008c0a5809903ee123c195808d0c3e035c1e2834704e244a4922817b01022ac46928ab98a764952247c23706460a4a0fbc14b09aa026401181f7065609fc30f814b22520234922817b01020a8403280bb0cba1ce43438ab10726123c20883c5005203cc06c4ab19b1234a46b480091b91123e13f82a100ca34d46c781af0a760cec166820083ef008c0a5809902f6020418581f70c3e2b4c566858115ae188c15085ab082249020fbc1f701ba039494841f79a8e09f492280650176197c39186bd03ed0b6e94d83c48133008c04c82db245a06946a642db8132052c046861f05b6123c06b8289078a3614941448f85b6008c04c832b0296303c247853984f20a0c68e448f8c3e0234128803507860f1c1e28411049a094c894924502f6020403280bb0cb21d1c3288c73091e0f7429c432b815e366216dc0990c3e052c8948023248a05ec04080651abe34646a682830656303c8fe82da8657052c046861f01ae0f141a38ab885b71a1c14182a106760b3410e8cd48133052c046861f05b6035c1e28347013248b493792808133052c046861f05b6035c1e2803504e20cac127809909ab038c0728d65190a35ba04cc2530046174430f814b225202341e2834707821354922817b0bb6323429c8427190a02645698acd0b022b5c21e8ac509e2129c55840998102019405d86590e8e194430f808d07820f1c30b814706120c1404c8d4318ce3024635853b043606c229cc6250c46187c1fc85ab014614e40a38ad3159a160456b45398c3e14e2646d1e31b990cae01192811abe0e4c19580dd25150b6e0a58c0f05b648b4940927521ce49ba607c08d0542187c06d80e301ba03949458251004e03642088d6e85b7008c191923f0c3e052c894808d248a05ec04080650c4602ec32c87470ca20b6c195824d04a200d41e283c30822303c0a38ad3159a16042d58ad698e700ec04b4c0f878e094c03280bb0cb21d1c32886230c3e026424780a30b5614e645b88b30b0222ba247cc79072631ca195c023248a02040bd8323247e019405d86590e8e194430f814b011a4a0468c853b159a051c1c98d552516104401d927701290b6e04680810c3e357c126825104a600d40db83c31a2e0f1c8c9803f012e321a0a5c4d7004649140bd808105b6052c6a9832b1b160a3490e8c5123150cae26b814b1aa60b6c1388023248a05ec0408065061635ac07182df8176197c39186bd064d052e16d82710192008c26b924502f60204032828922aa362c6988d6b01c602ec32f87230d7a052c0fbc2d30655052e0119245010205ec16d827100ca135c6b580e30176196c3a4863301924554698821b1bb20a246c580d7019e14e460784d50c2e052c1848305036248948778d9f00820e1c1c18481067e005c0fb830d250d06c605d865d0e721a1c8be81ff03620b7c86f42db8046135c6ec82db1aa609fc922817b010201942478c510175123e01184d705b6354c0bd82a100ca197439c866b1b66197c39186bd1bb209fc0bd848e85b7008c26b8dd9248a)) (q (ReplayFast.packedGroup 6 0x109c31185ab01ae032c30f8baf049a094c6818d431a8d340e0408c1180ca086c8b94baf8102019405d865b0e921b543488673084e188c0a885ab0726008c0a28d430757459c6af923107562aec21683ac8e4b350c6e644f7884e188c0a885ab00460204032861f1ac236046ab8179050a022c8aa80bb1a3a197439c866b1a0616246bb8baf09ed162615085090902304227bc1790102019414280bb0cc21bec392865f0e461be401184f708621622681c08b22aa347411b828502f2008c04080650c3e035c12881f10352085c8be8baf979e16045e84151872602040a282a102a20a4419d82cd1a062ebc9168ab9084610848e68cc5249a35425d7cd0318120a84148833b059a02040328423084234a46e2821b04ea05ec88180bb175e3542681cd69084230220a8c393004605449168ab90842340a0a8c15102f2353e0bb8cbc82a30e4c6cc8d9d00460204032861f1a9e362469091291736086c13a8d8b1a9a02ec32d87490b2e163c33986d50192030c2cc917104a6096412a8c6d19fa016405480a5078e05741d8823902a1353e0119289072636646ce8b9b1aa201c41cc8383068a353a6cec08100ca187c06b8423084233546948d890502086c05d86590e8e1a5c90285909b33008c6b484211b272e6c6ab4d8f9a860caa0a4cd1d029236026c2cd8b0aaa2f326abd22f157d350e2cd8bd09a7335dc2468cb8924f166c11289268a7348fc29c89949a2f035c065861f04a209340d482532339303620b84211b791d2e21184171bc1122e30f8dc51ab237f4894830b0e963752182d22d0102185c30f8abf179e0c2c18291a5181a122c65a4d039b124a246a84cd582f205ec6ca43dba3b202ea1e0c27b22ed0c963a486d4852702341e0414b8c3e10041fe8cc0829314ec5e5402380460a4c30f8325029233541468597034905260a483db0046340c0a590e90afe0024040861f1a6a35bc6de8ccd043644a40bb8dd1081246348818d548297340c2bf83db0296187c6c48d17225248d2681c32502960cac6048cd58046052c5588149864a052c0a48ab90656100c0d28d6104f23352363c4c70945052621383db00460a8419285090902052c31186c70656100c68b85ab0a7200246928499244e0a2469c859b1a0605dc0a48cb3043623b2681c4030102019405d865d0e7219ac681839d043646346ab4d398102051468e91cb197203ec16b830c9a4b109c31185ab1a5235a410d859b1285345e91f8cd580460a8419285090902052c0408065197a03ec0bb8c8d8176476c09946c7864a1b1c604c61f181d1b1e1ed802305420c94284814b1b1212641ce8d9287b7008c15083250a0a052c1c983db157206941ca8c0887b70e4c192814b004602040328c8d065610341ed85390d8e1ce432e80bb029243a469a853b159932361c9802305420c94282814b0c3e0e546048c0f8522165a604cd8f0a2a364a558d0e91b1d0f6e150850507b60cfc1a184d5127b187c29bc08d078913668b280d887b71034150850909021414032837d072a14ec55843258296008c3118415083e108c19583db1b120c946b485ab034a00242cd8d290436250a1edc14b0046108c19584150726363c6b781a5001234d429d821b1275052e011814b0527038c0728292864b105420f8dbc852743a46b7414b8526052c19243278c3e100c1939166864b023430f802308360f141a391291b3a0e648748dbc8297052c011829307fe023430f841b078a0d1c15083250a09052e01182a10526106c282808d0c3e0f141a383c1078e44a40a5827d02f2020403280bb0cb21d1c32884d91b3a01046b4839907b6096404b44d987260c961ca838f1b5614546d2429382960c2c011829307f60c9429b8ab91bb2100c26c453799920c8c2ee85d11a620bbc16e8a3a864b008c0a5829306160ea415083fb0a0a187c0d18a8c8527052c13e81790046020415080650176197439c866b05260c948b48db9083e335466443258526052c13e808102f2019405d865d0e7219ac01182a1064a1424240893d1572340c29b809919912ae630f8326927b0a841928509090201949248cd88a6f008c15083250a0a142c2848481029609f4040817900ca02ec32e87390cd6196c3a486910cb21d1c36e830b0c3e340c0d78243074e026466c858f0b324414666843d153d02660bc808101310c9620f84231b990a4e0a5802305420a4c8b483250a0a13561ca83931ba614546e8432582960a4c8b48023082a0c92149c29300460a8449e80d7051e14141ca839309a90a4e0a5827d010205e403280bb0cb21d1c34b82370646008c150861f0726123c29b850505260e542c78599157214542d18df0957334d46b7821b053d24f601183930a6f0a8430f848f0a0a0e542cb84d59bd214546fa448f882a108c6f4414b82f2008c040861f091e0e94046912908360f041e283c7006a0d1c26a814b22aa4a3412782530a6e459c6948d691b3a100c10d804107b6488c60445378c3e44a42068c8c89ab0a8420d85090902023430f83c5068e0cfc894832300ca052c8aa928d247e02ec32e87390d8e323426a8c0f1a5113560328ab906f9052e20d83a502964692247c023091e1354201840909b343a46e844d5891e0a140bc802301020a8403280bb0cba1ce433584d5245a13646a8841f19aa32d226cd22d09b2052e1508505072a) (q (ReplayFast.packedGroup 6 0x248e30f80d704a2248a27cc37523fe008c3118cf319c233ac66e853b09f201d487485ab19da166c5ff44f98a7602140118ce10436038c03282d307b513061c983b283e307c455c81f1054213040be80751736142424c90e919a20e7466644c183e22f1c04482a11462056c07e91c1051603d40fb806509f2142424084c11a3232cc69880830266199c33687470e46191c32f8ab7017513060f882a109822f1c0448a3102b6009401981f7179a0e0c6b44ab787fa43a455b44f983e213045e380890542056c012803309f20e0c69444f983e213045e38089054228c40ad802501ea00cc0fb84f9179b086c1c1827f198913e66b58d69247632e427c8085061a12041c442df85be33125e3c1f70046338466e80e3043632b40be827e898307c455c81f106ea13045cd8a3103ee470414584051ad62ebe69882df19912e6e15085d10bb61b1c03a4a318542468c6b244058686101404281f701120a840ad80f500ca02ec32c865b0cba1d1c3a487390c8e18cc33586870eba28c40ceccb3033a04ca518c0890542056c07e80f500ca06bc00b803d1926322410d82dd22ed1d7604482a102b603f46a58c8f0c6a3462363c5090d8e1412260c1f10046187c678858f0b4646c20f8c2a100ca187c06580d101ae0fec20b84230842130403a8a3102b600c407a80fd04a22aec0f88d691b72331464d8085007a02ec32c865d0e8e1ce4323866b0c6a01dc0988d2904220b3410341f181ae032c1508a3102b600c406881f10eb92aee92b92651a951d7606b861f01960a84518815b0062094407e80f5084601d420b84c107f601940fb875d010602ec32c87470c8e0e4c55bc4c11a6a328431a8d6e9463008c4cec417084246bc676499587063732493c0890542056c07a802302ae019404284090aaa346465a82dd026219b4391865f017603743c8d1a318d1136603a80890542056c07a80651abe37f43c88083248a19b4391865f0176037426c4925804649c2247c08306190ece06b80cb0046055c150861f082a123c20d8ced1ba2056c2aa803104a23552184c3b30611248e1fd802302ae01943ae80830176197439c866b0f221554698858919911e460328cd90b12351a3aec3fb01ae032c03281811a3232d404282dd0176476c4a746f982fa336466486d58aaa32d22c4c2dd026113668d18c868767357c29d8d188613346465a82dd14f107c62ee85d105d2083a0a4c0230542187c6718d4d011205220c0c0230542187c6758d53029337940ad407582fa060466940238542187c011814901b6038c07283b31aca35bc0438c8518a21364057800903e235a420983091a96155403a892489b30a4420b84d8898303940718d6e8293008c0a483b30b1202bc0d28009098218c410d89288b130ecc0a483fb181114e60328dd689f335ac2038d7689ef187c66044c18f2236020a5c3fb1735052601181490766052c00482251251122e032821b1a2d052e1d9814902960a8430f82910676122c13984f709820b340408d3515723334606874b01f605dc93644f78292122c13982a107660a4419d82cd02960204032861f043645dc34586830df61d1c330869701760a7c0bd85990e96164a245c2a107660a440a4814b0916105c87883091ab5122e150833b059a019430f8d55011645548c482511a6a094c0d4821b04ea46721d9c02307550ec6037838687570cf458a4151849e094c8b841498296008c150861f1ade05240a88d81034a002468e81f11ad20c1420983091a96155410e892486130a2490a41f1834a34740048d810c46187c29d8bc7156e248c10b81f1046e155411c8d6b133a321413541f19a960a240f841518292052c6b790f11af905260a58d6f004602040328d6102f205446c082850176196c32e865f0e921ce439186730d221b5433586f9029235a41828309245a0ecc6a54309882601c46b08179004634742c48d7709f212041c3414982a2008c0a4922d1aad05460a58d6f082e008c6c9414b804617742e8861f02a20fec1ff840307fa052c8b3832718120ec48948d8b1a620eac18443b187fe0ff41fd861f1b7202341e28347251d0eae1778cc906160b7451843058c3e1d720a8c4270046188c0a885ab060a06944ca8009124e0e4c0a88305034a26540048d250a72109c31185ab010205140328d1d0756472c05d43ab8542019430f865b0cba1d2439c86d50d0e0eac6a5808b0512094419d81f103520b3410b81fa8757187c8948d6b004602042aa83b1085a2f32182c4270c4605442d5802309ee350c0a88305245a49f4040806500460e4c21386230b5613dc24581790176196c3a486d50d2219cc0a283aa860b054427b84270c4616ac01183051b1d1c961299232860b054427b84270c4616ac0118d4302a248fc0118393084e188c2d584f70e4a01c41828d47073236dc1a283810902026466c430589ee109c31181510b560e4c0118baf245a49f424581790609122e30f832b1b1235342cd91291b090c1604080650176197c39186f90cb61d2436a86910ce648b4213862302a216ac1c98023028a2aec20f848b060a0eaa55dcdcd1aa2166c1858aba975f13dc213862302a216ac1c980230e4a107c66a861f00460e4c0a884270c4616ac27b8725225248fc06b80cb010201945d7832b1a42362c2cd821b179a45c42aa8253049a35325d7c02302a2) (ReplayFast.packedGroup 6 0x86c30f816d225233a41d2814902ae06740578009242e469c4609197190a46c20cec151016202dc0a482a10c3e0a4420e833b0b260b342cc853882db0524150861f02da02240ad8031131205b404482a102b6007401881490046055c0ce80af00120c248d1919704121e4c0f382b703e2155412c8c7483e30224150815b01ea463c0ae8149239205440588c8f0eba00f4685419d82920a44913416d82a202c405b814900460a84032861f19ba338410d816d01164624144825104a60cec0d4919e82db008c0a880b1016e0524150861f124a337c148833b059a14e42cc899d0b2505460a4815103e205b40c0c327034905b60a8808d0542187c0b6815b00660f1406b819c82db054430f91290292008c0328cdd19d2338410d827502da02bc004840d0a76497c3bc910282a307c40a4815105420a3419b922d030247940118cdf04e633820c0c14902a20a84146833700de019416f8089231e056c07a819b01b20fec1c080bb010602140c0438182920a84146833b059a019432c865d0e8e1ce4323866b02620524011806500e62b3c65c91cf23410b7e0a4815105420a3419d82cd245a008c49291c7195a338416f91f082a305440f8ca3101c6008c670415182920a842ee85d102a209c48de415182920a8430f81510112056c018898903e20524011815700ca01cc1c080af00120c2420684090c62161c2c191a5043623c411c9124870307c41fd8c09029107c60a4819d051207c404180851aa507c60118157029205440ce828905220c24057921d00ca02ec32c87470c8e1d742aa8dc91a610676913814882a3008c6708ceb19ba054420383fd19de43a467641518436008c675808502920a8403280bb220619744928cdf0e720a4434392190675052601182a100ca187c0a88ce3197a02240ad8a31006200cc07a819d1b1644a41e28d8901ae0fec20e841108360524128927d1b2a020c0bf8381017506760118151197a338c04482a102b603d401280311462487c0ab8085033a34849168d4d15761554195828f05be07c40bf8d95060b108c55c41f180ca07c405d42df87f62ae20f8c0650cb219743a387390c8e19ac8ba8076833b02140118151197a338c04482a102b603f464a918f02ba28c490f8d610c6a19243a48653033a05fc6ca8ab1234631b41e58094833b05446b08023197a338c04482a102b603f464a8a310c6a191c3a386670cb209d404280f500ca02ec09983fb080e12042848d9482a3187c0a8912903e248b455d832705be187c894808d074a008c15080650ba2188c2ed819d22ce0c1467491a501c6056c0418033078a0f0c1fd841108360f1c05d8dbd0b5613dc25386590b36350c3a38bbb0dba13c421a419d8c3e02341508065033a056c518803301ea0f141fd841108360e0405d808300fe1e421c0c0650cba1ce43358393199a49e46f04327883a2ae20f8c61f02a244a40f882df80ea106c5cd41f183ee187c0a89129074a07c41828d2901c60b7a0f8c1510c3e44a404682a10bba17442ed819d02b60bbc01983c50726104420d8ccd1a6a378425382dd091a299a0cec023033a32bc49e419d804610448d8416d8c3e44a401182a1083a24f4019834722b6339c1c78ce882a3008c0ab81f102a248b437c81f102a248b449280890542056c07e80f5006600c45189253033a01940b68db9199232746a9803d01060e0405d83fb064e49146e890e91ba90e0603780650cb219743a387390c8e19ac03b81330262084424082cd070105b60f88151245a249404482a102b603f407a8033006228c4929819d00ca02140b683db017505b60118157245a136403780650cb219743a387390c8e19ac0b685551aa2323c4a7803d059a01dc099821109020e0610380d7070105b632e87390cd601bc0328dcd026612041c24151833a07c4150923f02a2463c0b6817d00ea331420f917882db07c40ce923f02a228c40b68baf060905b60f8923f033a05440448a310542056c01880f512460ecc0b683db880e10248ca416da452094c04280890542056c07a918f02ba28c403280bb0cb219743a387390ca2191c33583db080a05b40498c6700ee098c8fb4405810a1fc21edc0651972162468e43b381120a840ad8033004a249c4ca4151804633cc4928ce119d63374042840902a205f465641518436038c045802302ae019430f80bb0cba1ce43438cad05ba0f6c0fd8581035205420cec1f10046055c0ce922d124a28c437c89250542494c1ba91ff080a13041c984d507661412260c0890542056c07a92530046055c032808509b202ec32e87390cd613049238508880b249404482a102b603d41ba91ff0046055c0328405010a02ec32e87390cd6136427c855524fe04ca27cc06524f2356226cc6d519b110160328d5319923754041848d19190c266b58d4b0aaa36020cec375033a01d42608b9a833b07c491f84f901120a840ad80f50062174451883750bb6248c36381f1247e13e40448a310542056c01880f512460dd48ff806509b202ec32e87390cd606740f8923f09f2136404482a102b603d42ee85d105de28c41ba91ff0612101491487f184a6304226cc5db0ba20dd425380851bb233246ea9225091a1fc2202cd6b247632e469c808506190c2627c808914620a840ad803101ea248c1ba91ff00ca101418484d91ad6020c0d792252509))))) (q (q (q (ReplayFast.packedGroup 6 0x48b413580b102a20524113879305aa257a0a4c099067a060c8d181450bba17441748c6100ea02c40d2808902b600740d882d50291054604c833d0306468c0a285dd0ba20ba46308075245a02c40d280ef0112056c01286250c460c2416a828f0292036420b83f48163188c916826b1972317c9358cb480eb02640a285dd0ba20ba4630833d162a0ea40d280890306056c07a918f2346021431285c90c46176c058815103ee05241fa90e9028201d430984a1033208f4098866d0e46197c05d824d01be07c463e424d9aee35cc24390c914c908f62e885c90c2633440f8d0c9218d06c6312862321d60fd20d2c0850306463c0b4815d2346008c6198c2110be305c60e827700ce05f402181a50126194c3a4865b078a02ec622840721d231320d2c02304a609649148c2e82db00cc00e836e8293052458a414b80da01f20a4c3a714b102c60338069196502660118623013248b40588c2319be05241478ce10296089c19e8cdb04d209544c3414b99c2338c03785dd0ba20cf465682e905aa081c46a81b5043e336a058c0990162069405880991ac248b46a68d8b0bba1744311861f05d2052c195855502da33f41348255043e230a0b6c023186e03bc037878c829735849168d4d00de188c1478207036a33f41348255043e231a058c099245a17742e8862301620c2c0d8816d0456089c19e8269049a07c414e82e9029608f214ec28f243509366b5829d1a0907c6185824d03e2344414ec25512c109366bb81f189ae2a1a0d8c0b1061602642ee85d1067a0ba40f8823d029606c4664423d99b20b5451541f1851e01bc2ee85d105d208320d8d251145505b6058830b013248b40b6833d150e008c1828c6482db008c6198c3f0c4631540b690e90b5607c2058c099245a008c61780b1004602649168c2f0b9217742e8833d196a0ba40a0813b2496184c1638a4d11aa0bdc4de41a5804630dc1158d9682a706d40f540b18456356a04cc09919ba338c2ee85d1067a06c204cc0810132362c6908d6100d209d40a98ab11a9e02c41e24153804630dc0778d210b9217742e88d9509ae365c17391d7027633f41628c95057e48f44e040b18cba1ce43358cbd01f60b5c0984099810205e40fb809902a643a40588d311ad637646e880690806039c05d865d0e7219ac6648557240d02c604c862302a643a42d585dd0ba20cf4058823d05ce2ccc2cd81a51a6908f619e85dd0ba206c468e414b8c3e052a058c1f702f2020430f8d811a8e37a403483fd01ce02ec32d865d0e921ce433986910d0e08f404580b1043245b439281fa847b008c62a80ef02f202046af9231035e08f41298259190e48048df815d05be32aa0f8c0230c3e30bc622830b0aaa0c4a0a9c5dd0ba20cf40a9833d0bba17440f88d3b03630b9c0d2c2d3149d05b60118c2f18ca4a220a9cd3105de332416e8a4e829715541858a8c813307dc0bc80810c46187c04c808b051609341288253004e06dc13780eb034a052c06c816d082e10846988d6b1a0a37448e2821302a5069630f80990516470a0b6c6230c3e0264045828b049a09440db826f01d6009c12981f702f202040a580d9084610848e2816d0756135c3a5829d02a7039c8b940998c3e0264057c0d5248502662ee85d10132354c18582e7067a155c5154099813243a40d281b105420f0c1d5830b01e643a40fb817909ae02bc3a486b921d205e40a9925a815f02043398691064e02ba1e1d0e9004631941d542a1861607dc0bc80810c46187c13582a104b2037c4b2878312da135c1d48d3b017606bc91c41b1a1d205b20d2d0e90349067632f80ba82db07c46bb409983ee05e404085c90bba17440ce80991a6a346468e83fd01ce0c2c0b684230a0a145c0d883c304a60b9c19e86130f7245cc51583b385ea2a420d8cd1d1a3234d4312862304d60fd463383cb04b2258a0b6c1f11a7502660ce816d0846141404c81b107660f0a1e2c3fd146d0f0e077819924010ece0d7830b03ee05e40408253047a1a443a482d307031ae492d41b183ee352c6aa80e7036102662118509090207dc31286230c3e09ac1fa8381061602646b78c7904b225b44b283a712c502661fe83b318d6039c04c8c5e87670ff418580e1079602644b1825919710e060fb8d4b18d2355406f81b187fa06c20b6c06903ee05e40b681a5061606bc0f88de107fa03bc0408d7701ce02ec32d87490ce61a4411e832784a648048df815d194a0b7e07c814c834b07c46ac416d8c4a188c13583f502da0c2c15081a51ade378412c84d712c90a8664081f189ae0eaa0d2c3cb12c62a5c12c929282db31a46ac8d5509ae05b20cec1f702f202040118c2b188a30bc619806901ce0ff405d865f0e461af40bc802324b60b746104181882a03620b6c3cb168d055e108807c82a30b4c0a8415389ae4a1c16e8d3a82a30b54659414999f2322a058c2d31a8d02be11e8011035e054c69884d71a75008e057802303020522057c14900460a8491680af2346465c058820923ea43dc3c940b1804605240d282a1015e0224146806f231e0cdc0cd80d90846054465c817f1aed02be011922d02a24734182892480470524150861f02da0234011815b00660f1406b9226804705b40468151016202dc0a480230542187c66e8ce1015e337c144833b04a20b3401a848b078902be0118ce119ba) (ReplayFast.packedGroup 6 0x9cc01f8255035a1aae11f869302af192c03b407d80fa087c8158fd51eba0f6c0ab86a581ce409203ec14900fa19d60cb8332809309cc12a80490ce901f66988d2d009e03ac8f480a704a615ec7ae807d01ce409434fc3e70c5919d60d682bf047e075433a86928d2f03cc22342ed94d20f02172c2e50bae0bb204cc06901311a56139895c853b008414e469180fe47b2345c06922f914e613a85388d0f101c4cc468380fe31ca340c27b230d008e0118c648cff0e74890407780ca01da2aec6190ab9156e30c855a8ab318642ac44db8c36136a299c5eb0a6507ee03481fa812f01fc04b423f810608fa0a7c081029d024e03f8092875f02141d7437d80d60df2100c069040107f603481fc83ff01a40ff413980ce04e2099c067026504d60338134826f019c09b43ad810a0eb204ac07f01290b062f782c088e717b423944718bda11c2237c5ed08dd090e0418242861f187418744df8c36137a26ec61b09b90c5630e831486231874188446d8bda11b2120c083048114d62f585348a5f17ac29745318bd614c233ec7410ddd19ee3a0870c8cef1ce435546758e7219fa332c7390cc919ce3a392688ad71d1c2b546718d861ada336c6c30d4919ae361867a8ccf1c1c38246618e0e1bca32fc7070dcd197638386da8cb71c1c36946598e5e1c82329c72f0e31194639786d88c771cbc36846358e5e1c3a2b7c7590add18ce3ac871a8c631d6438a462f8df61aba310c6fb0d01184e39186ac8adb1d242b646118e9219f22e4c7570c4117163aa86208b131d4c31045878e6e17122c1c7350b8915be39885c4802f18ec00b456d8c66005a2b5c62f002d0f0603483c08ad303ec03391a88763104c1d845678c3647420dfc605037d092e045824a8aaf022c89844a580c2129227cc07121c913de07890ec89eb03cc87e43bd811a0ef2056c087015902a604380a8859317d4164420780de081a1dfc08d077d136630f8568841f01bc107420b80de082a106c06f0419094604582508493022c12444d581164372127c08b049d11e62f984788983187c2b6438380e20e0a053c087014d029604380a48157021c055447f8be611fa23dc5f308f511de2f9847688fb17cc23e448b8c3e15aa22ac61f0add10d630f8566858f17d416342cb8bea0b2a214c5f10c210556044815482b302240ac438580e20e121c3c071070d10161a6911487b703c48eb43c580de43421e1c02318990eae0118c488753008c61f4389804630ca1c0c023185d0de60118c268657008c60b43138046308a0abc04f01d201b40ab81491f56013c0748ffd1fea01f412a8312864f0fa431643139faa1294815407d8282409c0c2804f01d201b404380fb02ee019c7fe82730106257414b9173062606b434d83fb02ba3f5439c80d900fa4804116866b05220994099902d090e475481490250b5243f2189c18501f605dc033829722e61a6c34f83fb0e721bec06c866b0cee0a44099814f205a120427a91d52052409428c91068613115486f43058a5200da177c5730c590b7e071863483e33f64116905482f315ec134414d8ae60fba0a4c149029a402482f90431ef63ef40a8c0fb02ee09d403482d70432256a0a6c14d1f6e3ff481e8f6f01020c2c14081af04861a4c39c866b05bd05360f8814d02a23ec47b480ef05ba0c2205dc0df00d201b40d5821304c201140fd868b0d061bec3a386610c76195c33786970176005c04b813905360cfc1bc842909024124872905082a309dc04181af02f205447a84179835e020c034827705ba0bbc16e81af010601a413b830b02f2090a177cee904b208fc0bcc2ef0d25053613b8ff51f563d74778808302f20c2c07d825904821a5437d8677029a057c09d8f2683e307c41828fb11ed20b74074830985be19b4391868900d209dc10c81fb03563f648eb9054860b09dc1828f5102fa0b7409842ef8e721a1c1774131835e020c03480e9043245dc34586870df61ce43378693026208fc07b825322d63c8a182c1af010609dc0a8c30b04861a4c39c868700d209dc0a882ef843245da16fc17900d20b7490341f183e23eaa162c519221107c67ae806702f23fd418580e904ee0b7c0ae82c503e21a4a16fcf5d01f6019c0bc830b0106053433a81f18e7219ac0a89206829305240f88fbc853b00d40f7414982923ff47fa8e611f563d740a8829c858b020c0438243048206b4129920f1fa90a760bc806504ee481c33587390d76496a0a4c15105020a747228fb71ea2038c10d8148853b0a040408179053a0c2c0d782430d221d241c0429d853a40f2150c07107110a7614081791ed239cc126c21b24c108f6079844883ef1bec35f415b8432056a0f8d00920be3a347bd827501c6086c0d8c177034b0b5c3c7415b843a39f20a8c2d305aa3d720a4c17d0f1d02c632887470ce101d603a833d0bba17441748cc924a2293a04cd1770472464203ac099028a17742e882e918c202240c1815b0062009403a80b1245a35342aa832b051e083a058c0990306468c03a8c6d231e05a464a8043197a019c6b08023186e05740428d2105ae086405881491a9a48a48ae822d1b2d052613a80df22ee09648cc40b180ea358410c8099028a32f416b8023186e02240c1815b003a468c2ee85d105d231840d888db074e235a03ac0990306468c2ee85d105d20cf431181a500ea)) (q (ReplayFast.packedGroup 6 0x1d4e33d871e8e97071c893437380be0db21b4c36900420dca3a4c3dd068e0daa3a3c65f0b891d0630291348e731b84385852f0b8211b239bc6e108d91cd630f862c8e631824253472f855a1c6a392c45908f51c8e22c84788e430ab4164471b8c120ba238cc5f50c591c5637f850c8e1f182426184a08e1b1b8c237470785120cda382c1df06511bee2e3862c8df304ac16446f3823e11e2377d14b054e29ac18a46e782560b2a36ec289246d1b2e03486cb23f246048fd800d03f91b6e04284090ce51b6602d80a685270a4c29b83472201079e07981e68dab039406e80e31e0106060c380f303011b4e033848d0d0e447c09c46d18bea07b2363c6c720d60e6c83146c7871e0e5483346c3809e029a35fc57b07ed1af616a91828d7704040aa416981fa060c0b481548d6f07a40f582af058d18e612a81ad0c710c1629583048d5b139c87146ab86a20d3c2f2469389c60fba347c2dd01ee0f044ac91828d0308741e0466586920daa32bc4130705195622c84768c93061419b464588420e0a194c2ad224d0bb62b984c085bf0b5c1e041f783ee0ca20f3c519034d06c60c381a68293139c31640bb831a02ea098c58b01b1011e0238fb7207a3ff40a4815b0261069601e80768293011c7fe80ef0292084410a8fdd02bb014c0a54149808e40f47fe8fb702631adc7b7407d86920dba028c645061d011e03e804704323ec413a805101ce038c8288e7302623da42b4866f230207ec0d582ed1fb1014603e804704323ec413a80511ce606c47b4410f868a0a8205dc291221d01460238fb102923bec02881a50175014601c805100a63cc47ec80f902be098415f80938126043c33286548177011c0a48efb00fa08647d8808104ea04ec7b48f3101f60b5c2b4815f0086057405d86690cde3f6491087892302024c08781fb04a60adc0d481e683e315c4260415d81f2020413a82d7017607c20a4c14900fa011c10c8fb104ea04c40ae81a582ee3da20aec13b1e6203e404380ef010201a416f81fb03563f640ae91fb23be06920aec15d20a20bb61ed905485bf1a2488e81a5a3063da2098c2d71ed1011e03e81af04ea04c412c823f0d2629a402382190c9104c603e804704323ba40d78275026246fc129823f1ea21a4c16b82ec8263011c774807d043205240988e4505be3c8a098c13102763c8c7a88219009e03ac0d7827501ee0b5c0bf83c11f8a1a14344920d223a08fc09a8253090202940cc8197227504c610c8275026204ec72280e3034a3d42098cf23043204c472282df85be191c8cd864987820b5c7a841319ea209d416b81308ad70b3419d45278d8e0f02201c2d70ad102561e7809487d3139c23c407d9f5601f47fa437b8826111a193c5a50c5905760ae83ff00e24122184c34509320a8216cc34506d5099601a836c848717c43164171891a04e20aec40102ba0634829415d87f6100c06c829120ad053614885948093130429581ee808f01f410c8049008e038c03e81af04e61b0c12c803b0d550126023804900f9044621085028093038c02491bf04a60b62024c0492302193c16f86ba8093053402c80eb035e01a4139808303f6482c30086b7059e05c432386490d1e1e2411f824304a6095c30e80a502ba3c7c07c803d021e15ac08885ef009105c616f8f1e829b1ab435b8f568093149c184404780fa011c06f86c3008e01f435f813b009e039c06d807d00920534193817106f609941f480a886f71adc35e4327829a013c05383e70d6e0c9a0a6c6b71f29012635b8f5700923c7a023c07d029a06bc03482730106195c70982590d0208fc3498cfb23be38cc0bb80fb0266302c240837b07f63a84150833f068a005c0238e948caf04ec32b46c78d12184c17c46578d86096432b46c38d6e3b8a32bc1af04e608fc67d86570d6e3c7c771804302be024a31cc2730c7208fa0a6c07d029a1afe35b8e328d230e44750414d81d601f4027869104a609548f480a902e2065c35b814d1ead1af66638cc90c5905367cb822d07b612940a688fe864f332466383271f291aee78f86b785ae0f044ac85688d5f0a4406c469585220cc2348c07d04e6020c53d46618cc2161a241d1b90ad10c1e074814a85b309cc04182970d2a1a6c002815685a30d141b742418aea09aa0d9c08304aa06b434a407d80fa3bc412c80df03661aec09d8f2702be03e402180930caa19948ef8f5d0ad20bc408741b39de2037c12c827303663c9c0af80430d2106ce77880df04b234bc69582730276398401d813d00ee3d74813864702ee03ec33a91b90d1e0b4416c8133048208fc24183070366437a352c2cd067101f60a482730106021c075807d0d5e087c7ea82251cc240ac35b83db0d491aee1128e608d5f01f416681490d5e3c9c0248fd50d76039c07190251cc20f6c81546bb859a03ac043827301061adc730803d00ee191c8dc85691eb90d261a583490bc91ae6132862c8d6f0b340c2806d1eba019c0bb8569223a06741fd80d9052240b42078403205243a481246af84e646fc09d82531cc2038c7ae817723de15a467d911d047e193400280768ceb01dc3c5856880fb01f4730822500fa398407180eb02921ab47ea80590cea3c9c0b780a70d5e04f403b902700820e7480983e5204919d67ea80e3007a01dc33a86af8c9e18f402c80eb04e633dc05246ad81c6) (q (ReplayFast.packedGroup 6 0x6ec1254d3188361412697c5730a520ee421a4d2d807a038c03b4591836a083a2c7c58f01ae1642695c05b014934a6273847c9a4b17342e384a69a43114c2364d1d8dfe144a39bc4530e6d053e0d5814e9a331a140fe4d17a286144a198c2cd06613446038849f01a203342824d0b82fe12340994d0586be12b48454d03a11a0e648514cfd82fa09fa67dc083035e15b204ac04b012933e61c58e34812f098404b46438c86183267bc5e30bae129a339c0e3043609d433988ff0c8e000c03b4cf3a11a0e6c8534cf1871e0e5484c4cef872a0e4c85b4ced835e1a2a675c27b2415070e30481c28d33184434c4ce99d520e3474e4ce7871a39ea671c01306f9053e109814e99c317cc1b74cdfa52e0e021e6cead079a385266ed0a3073a429a66dc56f0e7533662ef85d30945331e6638e6899ab17d48704cd38746196c3a2427f850209fa668c57b01460fe24cec177133933360e885348ed315dc2b883be89af1da426784d7027a1da2662c5210a5d135e66284d7005200641b78cc0998b135c6628ccd09ae01c40378393073231548084ccd807a039430580710052006410e80770c9a184c17f82d706de0e4c1cc8f82998b1da42648cc501a2033403680290032141c1b78e9a998b135c06880cd00e201b41c585071d4d33060388cc107260e6479b4cc180e201b4710838b1c3d3156014801906dd1ed61c98ebe8f5b181421447698ed2135c038806d0f5a3ae41c990a48eef1144236476989ae1eb489a8071093e181c3bb839d0ed11dde3d7839119991dc6038845909451da6038806d1d7238e42448ea689af135c038806f00da1eb424f87691d7238e47338ea705ae12248a287ae8ed3135c89a84d70f5a01c424f80d1017e181c30a8cc10ed2150c2258cc518aa1ed23b4c7710ed21ddc1bb8ccc998301bc10e822520051eb606880cd0e82141a09cc20112b204e23cec0d1017e112c2bb84468de342ac29d90c089af13243ce87ad01a20334038806f00da141c662854309ae399c8109003044a330226bc7ad0f3a03340688507198a150c2548cd109ae133c3784cd180e201b475990a1043a3302662c0d1019e02fc038806f0896165481890a10a7642ea3cec7ad0c1e034406680bf00e201b40148019099e13242838cd10f3a112c75990a106de0e3c849479d8052006401385430eee1ed43f2880906de33141af81ed0f3a073c7f24cd180de00a400c87e510120dbc1af901905ae3e2a62ac06f18a91eb626484cf0952332466887ad0f69334606680d10992141c666881306ee1fda666c07100de3e4c16b90209993181c2144cc784263a12662c06f055a0baa3d9c37720451eb63d987af197a1eb2660c3770ee11db6037876d044a088c7e7476d80de01b472d821f1c991bc6014801906de01b437887e510121ddc1af8219043a39e2378c06d0de214ec1bb87710432087474346f199821dc43b6877508a20d7c8a3839f0c761bc2660c07100da086410e8e7a8cc317fc3309146997b11448a3850d0dd61bf262ad03105ae3e6a26bc0d1017e31520a7c2750d1502c62ef85e303890256070817b02be135c04a80b1029d32e62748476996b446c1c14cb3818a030c2cb414f81f2057c0a74caf837a081a656c17701f604e2655c06702fe302a0b5c0eb02d60292652c5f521fd328639e870b0a5d32761af8c9b8a4614ba64ac35d0a5d324e0c28924991f12dc646c35f0e7111a62e084690a65321e1908c86991714bc1e88c898cba1c42643c0911903162432883d498fb15ec051826a8cf3059c33c847098f3016c056472b8cf61caa63ac0870116099a639c35508f531b609d82ca98d7032c064808d0116174c6194c698f4204343b04c679ea60b5c7e84c65885a1672630c5210bd6437a62fcf7f05ae403262ac5a308953146215850c989b134489a44c5898a1d02613c4e3184d31260468087005e006c2b98c2e988b0d8c29745878b0e30fe32f846c986f13ac1fa4c33898211542b885948623051c1884c278aee309a617c36f07ed1a8e31a86a2981b021c0458c0c9857138425f8722984f0234043843d07e9308e29185309843114c2374c1d8cda1ba260bc03b00ed30462c486410b3930362bc826a8d6b08e418a855b0cb21ad2604c0911dd52f362c48bc78c6a14ba5d7c1cd0fe12e6e043808b04d5014630e831900a12b3e06380c915770cec19e4ab983be09b255bc44b07e92ac6015801b0bea17cc0974a878c8611ba386c70d0ea129ee3a3846c94d717a4306873d146f1c2c8a085bb0a61245614381bb23b9241648a835d1209070e22c84770942128c20f850280a308e402841c18382070c2f24a31836a08a48ee49c18a2e141a1a1c409068614ec1be499d81f623fa4ccc121059526560c48154931310841c3496392c63a1410e900492c708641128e6892bb148c299495b9e663cd42aa8f2e929f03cc0758ed8875b135c1d64927873a0e647c4492581160a2406c49238ae6136247fc067191908fe13981ad04aa08fa46dc0d7018a235e8ee801f0295230e2cd829e9183126420f83868eaf10643ab433183120a241984875863e21d242fc2d51ec11fc629085308f731144255846e8f2718c43844791823a0b1a379c4e90de51e362eb8789824a0b1a3c1c5d7058d1de627084768ebb03f40aa47598ae218b23abc34d07051d5623b85d52269) (ReplayFast.packedGroup 6 0x4656229845716d5095e2c08256887f10fc21b80d8a32713a423c513f836e44fa82bc35520ad46461b2847ca31b01841b6918b806a07aa8c3c1db03c600da8c2c8d305e6238a850c9f105e6293a521d0a113e1279609e84a28b3f25c43f842c99486279212bc5eb04ae45048a58ee90e5218cc2cf82550ab5096e0f182c884af095c394870b0e3a308c12d855a8e3f1c7c2ad517d8c1a436c61147538e161b84611875308dd45e6375873a918f074446351779bca257216dc08d05b545d633d87f0a2e7196c38848c7918e254a819c4eb20651d4e08381c70591097e114842884af148c2cf825704be1d4c2ad4f7b8bd63dea8b6c11f099e11e22adc5230ab545ae39585a09b9310c46478dc888c700d4231516988e2379464d516783a21fc28b2c4b71f2d457635582a0a2b317ac77451559bca14d28a1c4a10946107c282513b885a0f42898c0c50a0d44a606a8446a24b117c2f244dd8dea1372393c6310e4d448630c8c04a23f17ec321912ca22b1d0c329853ea21f114c86a51098b6e29ea829c61920a540ae81589ee9e633cc44de4cdb8bd217e42928cdb0e99441625e8b7ea20712dc53850ff94ba0bc448b48d985ee0bcc46c50fd897a2bba87bd0f1142a12dc50350f1897a12ec4ff4a5b8976296a876ca4d05e2240246ac2f705e62352872c2f711e92ade043808d017a032c55b4ba7974e12dc25e90e4974f43b425d8ba6a1db2d8c25a8b7ca1d701b40a14ba7895a2e9a872c4b116d5438e2fe85f914f14126274811f099e412423c47158ace13c438a50dd942213c450750d18112021c0b950bb874e42ea1fcc3f907ed43262fd85fd14c1431e17987b6a07b13a481e50bb89e21c5486750a1863a261a82fc06723cd415e2278476948b2c6c1798a44a0ab0bcc53644df828a137a81ec4cf2079414e30d8bcea0a3074418e911898c70244631504b899e3012824c5d522a5411e2fe8a7ca087015c052503d823e11fa819c577048516fe2df82c08d430c744bf45c38d42170c160502d863a20fa815c31d130940a6261849ca04f0c7c18e883891bf0bcc17b88dea04b13a408f847ca04712f42989021a1b61832793cf270ea1406e1798a58a02715dc2d5500d8af216aa804c4511f2f0d7c7cb4c3f987e1c427fec453173f11445cf48bb83a2073c45d4f619ec221127fac31f063a20c27f2c2f314e93f7625b835f08d93f661b187389fab233c17a89c49f2f3e5c372846c9f170c747c54f9b89c63e6a7e8c48d1db93cd679a8710918f073c4634fc58e86194c29e4fbd854a18042b74a7b8bda29ea7dbc2f310c536de30c8db69f6318242504fab8c0e3e4a7cdc43d0a3d36de2f68db70ea13e5e31a8c9a9f27150c2144f8b83a23ba27bdc5230c322f327b4c32112a53d8619089469ebb107406c4f5780b2029a7a9caf9147f28fc4f04f518a463252351c6a305813cde17b88f89e6b197c2394f338bf62c2a798c2f511913cbe11a80e904dd36be2088dae9e4f19ec64a4f23863e22b21dfc411077d3c7e78f84b717493c7e2558be49e0316ec29747478e8e11ca77dc3630eed3bc61a68419077d3bae30c91409733114c2288b989dd3186429192109dc70a442d54ea78bf617f453343f98a6e10441fc444d8a1e1134306471f8e3e19ec64d4ea18bd217ac50c4e8d897a12d45d24e85862e2a3a73ec189066d1c5637b87149ce70bdc4814e45804207b251fc2f3147d290e1798a429c3f117c01b4dfd88e611b415f84689bf3063c06c4df58b6a183243ac31710e937a62388de58cbe1c426f0c0f30895376633385129baf0c7c4414dd5863e22e26e9c521179937462188d169b9b0c7c4574dc98e5216726e2c4610bc936f61af87390e7936e6030836e9b6f19ec64e46fd8dea1bf26d9c4391b5f10742d546ef8bde1bba6d5c581171536961bb853c9b3f18342fd8a0e9b3b04343dc4d9986be44b26cbc4270b5536562f7810d0e19276618b831f10d12146428831b13b11d4e3a985309b271cf43064d8f93960c6c4224d8b93c20c7c43c4b6589622d925b3c4b116cd36260dd828704a103f607e812e90cf0c5c18f88668ddf0c5c30e86ee9b0b0c5c18f88649b0317f44e44cfb93aa0c6c4264cdd897212ac50646b586321ad2461c0e71185070e26181c28da705fc369468f82fa1a3a126c275049914e60718538812f109c66e4045808a025a679c06919f533c66788cf29383061c4e046bd82fa1af2343c06b0d0d34c60c58d309a2330ac6884cd189d63342624c4e3189135f6147820e8d2b063434a41e7830e079a341c0dd0d050c1e0ac80330c3e463c06a8537031201d2014c61f019e00a4068853700de489c03a404f809e0c1a26ac28709a935de8259047071e39d26b9c05903dd35be2118d6b85160362184c41f061135a6217850c9acb133428f4d618bde187418b85888eab18ac3aa4d5f899644d26adc031003a07b26acc39d07360e54819901b21de408a6abc1b50415355616b8d509aa7178c1754d51835608540fd4d4f884635360c685049a970174097480d950a0c6c43c47df863e0c844a847618f4220343b087df021a0d8c64b4d0389c211e2677c5ff0bf6300266ec3931a0519fe66e8eb50cfe3aea66eccef19b9351e30482ea9a870d745ab4d3b97120d8c5aa46c383560a040fd40e981d21b0a69cc1b703d534d61a284f88497)))) (q (q (ReplayFast.packedGroup 6 0x17d444b8a0b021a2d8a746c5f30bea2bac4f1810d10f52f8e7468be2995f0a34657528d8bd6445a945c2a3224d3f9e39c8d929ca7394c1ca8fe684cb007c132528980ae02b28b5c2af224d419e1cc90669b8b371401b4cc7844608948b585348d331a646638e568d331a6410d82171fc11a667eb8221200906b60718273035a00fc12a8221052e1a640ea525fa4ba088492f528788b24a1630484a2a25f17ec278912ea50718ac135470f88b21c3a940cc9d0976408293fcc2b09c212fc93ec05f08ed44ce3bb8451226549ae211926aa4f713a423e4693887a1a4a8ddc08b051646ea173c5d505cd49e61468206a4ef0a2c128527588260e1a939d273042a087c80252739fc208647eb52718a861852937c0f30a3d2346769838d1da9231649a88d103a22312936c1cb039a286292ec03f24b949ae1488592a4d300bc1b6526781f604ca932c1c10491498e12c8273052d49861a5836ca4bf496414b525d844201da92dc1d11f95495600e92549dcf020c0408ee699e709ec67952579d9e3b240d98ecca4ab00cc1b6500785ae401a68cc1bb050e081a345c1e902a60056156805d058d003e00780150d1533ce6798d18a4a315e4134520f947a0bcc4ef458b8b161aba287c4f10a1d474603081eea37b47dc01b8115058d42c615691bd241d3f2e2f58a6b0b6a16cc9084fb98bc6175c2504fb5885a0d74395c59d0e5614ba7a7c125059536be1af84bb1033408429a48139b5e162c21a4801878a08c22adc5230c6a19642ad85308fef018477647c5880e100420790b08dd30604209849c8d030b5c340466b81160a1c06c417182fe05c226bcfb51e9e12347dc41678c3a0c6c8a841658dc21b3a0a4c577029105563fb816502aa1e942fd84a90f8a187418b915082cb1fdc0aa813d1032055440284d7099e1fb43d287d700e201b40cb8763063e04343dc86e90cd605940b388011c361234710480180e2037401d88011e3a0ddc409480180e201bc2468f25043a0b5c33a415580da050c92887f7218e20140aa84b322a620620aad25101a2033428391d10fae047c0aa87630f8a3f2c0a38800a4a3009400c812f032e1f5a8fac3a50869431e92b90c724aa49443fb880108ae204c8fa874ca4af201425e925082ab0334012819702a9159e0a38566a4ab431c8e8525388a21242803c2d5200d494640c90c7249f474426b4f6385aa0b4c7b150c78c0a431c40c524d821a11ca863c7a50c12431a925c5e10ba60baa3c9c7930a814926151856ea48f1144543ca870c19156e2ad81c7046e09a28b6c5790b513fd6053826e9b1f44f40f64d859b0a363a6ebcdd713dd230e13c88c2849b0b5c12646bf81461afa7b0c4e922d93a867fa8f60808b037c02243f38bde3a8211dc6071899026611d809887e30fcc31583f08d870b4c36151d38a760d0c8e981fea48b01dc00281fc933b02044ce52438bd6450251bc5eb146d49060ef912686d7017c1b551bb81e646ea91fc1c70a69340e2668d02a47b187418d9140a47712ec25e8b78a473021c04683f6a46f33c475d52359cfa0ba2919c4a3240e12826e2d1e71b8929162ea85d70209279e52289e6a46317842e982e8a45f080c0e2522d88a611c2914c13f046548960c68336a20710442234a5b94b6440a911c4e9023e434290dc0bf01a2111a892c60922493cc66778f30a37b06d46a351898b1a16aa81fc4bb23790cae25e88cc84130e24104832a9fb7186c30e8abe9ddb023490d425d9dda40fc781825d1fbd3bb6776825504c23bfa776ceed04b23f6a894c4150a0d0e0606091288413462410482590701487e0db824ea4370d1c01b5219897a12ec550521781ee04ca8e6d1cd16c1129e21084a6a2f70a241284cdf8c3e45ec66f493d927a01d290ac5e3058d296e25e8a5aa33303048cc520f9a8e1c6c905c28d23b9481e20f8382a40b12344ce505b9d72416c8388539206941a673f9065071e41a28cac6570c8a16b25cfd195173e2dc28f6c5af23da16a2900c917096e24c2549c319152547fe8fb8790a3fb0d1465a50e5868a47da47bc9e305ee23da855d0e513c11ed685587b5217137163048dc4a3f313042c682488233046401b51f7855e0ac401b51e78566479a4d3ccb30b5526464d384b7132147d68bc9146a3db105c22351e7856a00da8f2c415088d478e2cb85ac8ce74174843830b1f9901a60348672a3b710ac28951d996960e9c5e051d5888e16aa79bcf3713cd2e5e2288b96a3a3201440084f10fed39ce4f88e731669473e0b9818f22b547168e29105897644128e6c35b172930de0518c36a397047416542e78bc60b9a8e4c73109a5440e8818a5ca38f43f457c84b7163543f625d90fca38b2e5425b8bea96bf10ac5af4df9832a37e235fc4eb0d7d470e17a88e89e6f3cdc58d50ed885643b2798c5f91769235646a8f30a1db0d6c25b90908e6b15d439a4f31a1da27ba46ac8d51e61470686387a4a22712d45854f8b8bd63e2c5144293a21a0a4c1da9112a37b12d45754f879f0e38bc1c98f82a3633ccc306455d846e15728d7c5d508ed1396272862c8abb0e942ae51a98186030419c51a783a2073c46251a58bae44d28d1c34507092e762298451173946868c3912695fb114c2288afc9b4b16046d2519f8afa18b28cec2370e3d45de8bb8d20a02710f480944dd89ba452a8ccc0c50a11) (ReplayFast.packedGroup 6 0x20c6764d7987b63b7a109c21304363b7c7648e051aba0f6c76c4d5d84320a0c29d8ec505ae230c89181fe9a8b09347624d3f8a760d04206837c894f129c74c83932121129e1c5838f1d61126e2bc84a6892f126c24b85e49a3f347c1064d3b8a42150268fc5910469335e8f3871a996313ac1f74bed9a762fb2634ce011b8e14ec69f474980b617cc3a44c5f8be64a9a619c05f025d304e02a814a96c7016c94a4b2d868e0dba55ccf6318bd146e28d8696943307444c348c9919222ec47d49bf87260e2c74e4795803e1e0601a836e8d6b14940a386b48d931b243ca83190f01205608e90d08fe7023404581f08fa7186440a47d1885e144a3dec451095e11ba3c2c08701162ae23c1c61b0c3a1ef2364c317063a1e12352c57b21c11a1e30a813f0f0610a2310c13f058d075606580c9011a022c61941339cb2155473540fb82ee03ec24686870d9244740994017802e18840ea468383be472a2f3c5790485162e2fd84fba042326a253c1df04d111ae1b18c9a85fb313c6588de281a310740a6409981a2026453e410ba4561a0a04cc4fb013231a42f886270bea16ac235879f02160cf40cf8191052202ec06c84211a49042e19a809901a213ec235810b0be217d42f98a071432189c2d5835f05fa026427d846b0bea17c43cf86270b5615fc63481850522129c06c42fd8be217d450c8a1f0a4217cc503857f0b9e1c6c17e410b8be217d42f98a071432189c2d5857f0b9e0654429835f02162d8c38d852105fb271c30088d503e614fc39c8716821717cc2f885f5140e0654429810b034203bc06d80c50182030c50c86270b560d7c3e882110b1601dc32686130d4a0bf22c5cc390a06353c692446b813217cc2f885e70fd20afc15e86270b5631a43e9858b08d51f4e04c85f10be62be22f3c0990be204342f388ab032e4a822f3c2bf057a179c774810d0c4e16ac04c8c690be21f4c3af88b11106162e19e819f0322162a3e9c6270b9617c40cb87d318262cb227dc09918d2172c2f885e70c4e17d45068bab09f61fcc15e82bf1dd22edc4df8c13a312204c6fc49bf94fa034604c85f10bea03445068bab057a0afc5d985e70fe2304c88b40d18c4e16bc04c833501a20afc6f681411a3d03462f885f5137d026606880990bea27c23e8c5f10a95034617980990b8e173c2f98cd71602291c3e88af105d61c6c086828d10fe06540684cd7866a0af415f8fca912f0edc21a4099a1b60cf40c281a3033e02641968897030a17c42f985cd01a200b400d802b005e032c2828cb5239103462e385cf05d601bc0c283350c4e036406884a70b5629f466b40998c4e02642bf85ab0be20cd42a28cd79bda35e46f1814101ce313c11281a524b2230a53ec5f10a891abe2a28de28133436c19e81850bea470404c80c90675026619a833d033e06142e58627094e1abc0a080d919260a3414884d91aba35146298cd71bce35fc10c82d701ca28ec04c8a7c8d5f4a3c3578df2894f17c431380d10b56151470040d181a2171c2e680bb094d436e0cb85f30bea283c5b6810d11393cde86d87f09a3f378c6898c4f19770e4c1cc929f1b8d32c61c98dc6937f28946f68de30862131c50a48d9871e369a46ac8d51a3e0b5c65d48d585aa0b4c658433591aa3cdc19a48cb8be217cc2fa88cb21fe281a465c5f311b217cc2fa89bf05ea232a79bc4a92522225e2e385cd22850cd646a83350be217d49548897032e3cdc25c8b08912f0cd495488d5112e12e427d517f81ca038c6b64e8d897a244a644c0f7026923560d183350b9e17c42fa8c8911aa45fc38d4c898332068c74643d587aa322429a52a98be217cc2fa891116d60bdc4fe52a58bea014c0f681b703d2189c027826a88d717c42f9846a866b0cd4949c1a325254a7e6d88061252911ae9528b8c887f068c2518ba6866b4a7c03c8335252a10fc94f8079066a4a5425485c70be217cc2e684a3174e066427d443f8952171c2e684a325590cd694f807b00da0cd431485c70b9e17c42f986270bea4aa46d8846b071a0e5c7a98dc71bc60bac27b84130892064c1029239087d4aa694f807b23ae08ac95485c70b9e17c42f985f519fe11ac1758f52a5534ad415f92a8a56b173c2f885f30bea351c95a846b1ea54ad62f885f30bea348c15f8f530976271c16b8cbea5670e6c1ce8da0a55f0e546cd52ab813609ba954c5f10bea4ab450652a787ca0da2951c3e50db14a862f88b2289f717c42fa92a6866b4a4c0d19293254212a4955928f254613ec0c9833501b113ee31484fb0876147a951c4a925450cd694992a90be20cd40cc92af117217c42f985f514524ac60868b94a55f17cc2fa8a3ea55b17cc81f52ab8be217cc5de84bb16d90cd62e385cf06694aa6949833322ff064c2e385cf22fd28fe25d8a3ea54f28342f885f316d6043444d52a58be217cc2f38ee917014a8e2e385cd005e032c1c184a28dd34a4494785c70b9a1ba406c52a180f64a7e254929d820e050a87bc5f50be217cc87b899103a24a6e5c084b717b54a6625d929887f318a42e585f30c4e022c00d802f010e023405e80cb09820dbc1fc8446a53312f45ba529780aa0b4294ac5f305a14a4e2f885f323894a462e385cd030e1282634c1070c5217c42f985f521a231a43f5528f8b8e173403884a296c717c42f985f51712043450f48978be6)) (q (ReplayFast.packedGroup 6 0x38140188e6b23b9039620c8ed50726003c76e80250056060476c40399dae439c769400f917a03947638039001e0b3436e8ecd01063b140bf84191daa1234080c0b301ea23fa007c00f1d9600e41468ec502fe106476a848d01ca3b1c0818101016603d40188c5d18b222f41868083010a3b3476b8d89041e159417185e4807322f476884191daa03d4762803902e2477c0078ecb02fe12340728ec70202019c0598031061a09f47668287041e1c6c3fc400f9d9e3b140bf84191daa123405980f509aa003c77088ff0062020c0428ecd1dae158c93b400f89aa3b140bf84191daa1234059853b04261b2c007837c828b102c90240e580563b3c0a2802503ee039406c84191daa053c1ff894e829f053c7688ecf028a07dc2b58ecf09aa1af20a7cecf033a3b2c76282dd029d03960728ee10832080476a414f828a135435e84191daa009401581f707f60ffc4a780d8828b13540728ee1033a3b2c0a28a451d8a106476a81f701ae0a4476882dd0d7a102c1ff8edd1db2142431b8461236903960ce8ecb1d8a05dc04084191daa02cc29d840d01ca3b3c26a814f0d86381416e86751da1039620c8ed5033a3b2c29d8ec503560b5c07241ab9d8a067476582d70d85039620c8ed51d8a03d4012802b03ee036c07280d91db210542088edd0da63b5a0cec8bd028a22fc762819d051a1a74768419d81023b140bb80b300ce051445f819d223a106476a80f5006207dc10791dd059a08fc18681711db212042448edd03563b6a45fc4191daa0094015803103ee0fec206840b1dc23b74147820f01b20ad40828461233122f626a8ece8d87106476a840d0d7b3b14040817701ea02cc8d6469d82ee020403380b301ea067488e8039230519d61448ecf1d9a135410d8cec883300cc1c18419059a3b1401880d7041e13e616b8eca883313e420f8edd1d8a0fec0bf84131db2039407a80b308323b5c04291ac89f300cc1c143039dba1264344414f89aa14ec0a78ec91aba35e476c427b84323b3a11fce6b238102ce138803104f6083c15a82cd09f23b8411f827b016609c40188c5d18b247741088ecf04e609dc7668ed10ac20b8c2f28ec502063b1c1818675007e3b245188ede847f09c40188251047e3b32344c39d1db50396072830283ef0c0c0fb81851da109ee8108eca83ef3b140fb8ecb043a07dc765817504f609fa0e0c1c104a107de0fb8ece8aa70354060844a83ef07dc26ac0e30607004470241f783ee1a6c325868883ef135418181f70d0a3b241e28ecd04e6154a344c6891c0a39ac181468986063b7c1148ecf1d92038c92e44d586061354342c2291dbd13567648ecf0022381401f82cd03ee038c03b864723721a1426a8ed08d0b06246bf8ec489ab038c13b925f04a6095426a8ecc8c230e1c76a43038606061476881831d8e07dc0dd8ecd0616064447241f783ee084406080d311ad07de0698e051dbe28c40fb44f984f23b3a181c0d323b90a0632391b90d7909ee0718ece847f09cc76741f784463b220ebc3931da906ae28a9128826b184c34e403985aa3b12008cedf026a3b540088ed100723b3a09ac0ef026a3b2c11591170042052a09ac0ef23ae3b2409a821103ae3b4436186890c26447476782d31d8a06ac76d8ed102fa0bfc25a8136826b075c76880ef0282304c0a58edb1da60084762864502fa3b841cb8ed9224613e201cc8bf1d9600e46714011826a3b840fb8ecb0022080620b8e9883ef03bc0fb8e6b029507de735801f2415075e1008010835705f413b81411c0a038c11281f723dd02261298298807303bc8eb8ec904221b0c534869b0d124474342920d1d9e0b4c14081ab026a3b8401c8ecd01160a2c04480d50306396411f408980da46ec74c4039826a03bc8eb8ec918ae316c12a899f05320a5c18180e71821004607791d71d9206ac0f9806d030a324c766827b0072084400881fb0d1244740eb8ed5026a3b8414880d91bce022411fccad1d8d075e03680ef19263b348eb8ec900723b3c13d81ab042207cc0c2801103f61a14906823f02723b842aa87571dad00e603680ef19263b3413d91d71d9206ac0a08c1302963b6c769802100723b1416b82151d9e099c0fd82550d0a234430882a103ae1c941af88bc84030804765822b11b5080620c8413083e0fec03680ef030a04e47708ecf050603bc8eb8ed7010a3b7476c821901ce3b240d581f300223b140fd9181195504e61488645084200bc06c40119d960b5c762400d82fa019c16e800d23f60c34534801104010036005800d027147261468d5d1d9547061c98e04a31346e41e282cd026e3b12656ccad1d89448e240828322463b7c1ed8d551d91448e344911d05ae04da88bc8db070543fe1c983951db2145476d427d810609f48fd50e1821e436e1cc8ed2a04309d47674fd180de317462c925d00ee3b2401c81b5008200dc1a48ed29ec700d41c14ee9836a089c8ee4e999bf23b62735c22b1dbd22fe09a8ee101de01b41ba828f045624548ee820d14620504766802d05663b241338edb04aa3b1410f8489117e127c05d871a826b379c7628ecf026a3b2c1158ce382823b6c0778c13071a3b4a09ac279081a084c29d82d703fe1a24346911d0d82338c09a4de79d8a12246f34e5981de01b406c8ec5030e3f426fcc393072238146f3c1411db535fe2b48ec699db) (q (ReplayFast.packedGroup 6 0x2afa0b1c2e120a6058c27384a905ba454418d8a9e85bb17ec2618b4282c7414c181842b02c60b745e2430389c218ac1818427085a2fa45ee8523192a1c2431985590afe16aa181c4e106060f441ae8bdc860717a4328858906362b120b1d053095210ac2f4830307a6058c2db860d1bb21d120b1cd1702c6144c37e90d486071944381851285c322cc273888d09c22294215889f074e22b416ec35d0a46322a140c0350492093c1458d2e84ff12e48a8427d87ce0c9a13dc031003a07aa13bc57721ad08fe2bc81e104dd084e30f8758840315e42d741318b1a04c20fec3671a51005600a832883ef16dc2d9870c83af17e45e541bb80ba014c0a141b3855a351a0cdc57b04dd055e046806f051e3d720a7c4f11775040e2ea85e305d1040625383991d4903d6290872a81cb15c4930843481b7130c39140bf8b02167205cd21d066d02d62578efa810b0d5491f40258bae1e42008c18d0a0d00362bd8c3680170a448d5400780b63bb2002c58f0b2a10742604001800a001c4a780111c0a3b3c0eb800104ee3b441398ecd04ea3b2c05b800701b6031405e80111c0a003462e8c59078a0b84171915d09023f448c486468003001c000894f004a3b540088e050802040c76e4005802200147024001802238140008005844a3b3a000c0b500023b2c0028ec5000e036c0088e0500ca45bc001803f235a3b2416680b8800b00340fb808122b63b1a000c00b010a000405f8646800309ec00380db0022381403b80b50002001205fd1b91d8a001c006819b08060402042c27b0016021400280b5800e3b144a7817f1dba004470283991da637e41ce8ed506123b6a002cecf04f63b1400380db018a0044702806523f645bc0348a69000a12040fe83770c210216762800701b600447028083010202d47668ec706621e3a005cecf010a0044702800b0442086c07a8ec9036a3b2a005c00701b600447028ec51da205f4005827f1d95002e04280111c0a002c01f8ec9017306d400380c30171002e7628ed102fa00447028065000e036c8b780851da23b14041800100163b3405f8ec9036e03d414080e481eb001c06180111c0a084410d82071d95039600380db002201dc70240bf9da20044702800b1d8a05f400380db05aa055a042ced101ca3b2c07a814f1da600340418ecd0376021476b8007017e1fdc764800b059a3b140be80db002238147678157a3061e2c92e414f800e253c00883991c0903d6762817d0022381416691f11d9d03960f982e481731a14103400f896612e45754007800e3b54072800f083e053a007c0b9001e3b640038ed50022438470240b981ca003c76c80071daa00447028ec502fe0c0a007c0f5000e3b540088e051d9e003c765821b09aa43bc76980410172055c36b40b9800e3b542098383067e06cc76b8ee103ee01c41098201124a3b342aa8edf0172317462c83af078e11241bd85a521e9084e767800f1d9609d426a81b31dae02140088e0500ca02e40038ed5043643bc769804122dd0806768817d1d8906ce00387571da9053e762817f1db9001e00380b981720392003cec5000e003c27c4007801e3b2c6fc8ed9029e00447028ecf043609d40ff919b0c8e1a3436080e509aa0e5476d8077000e0df42408ec502fe3b7420a89c0829f14ec07a8ee081cb3b3c0078ecb00220392007c0111c0a053c76c81d7029e3b6400780d70022381428190da829f3b7c00782871d9a020c1468ed1051e3b841388ecf002238140a78ed50eae3b5c2048555036608a46ab82cd1d8a05f48f841b39d9a13540088e051d9208840d9414f8402053c8738ed6829f003c1438ecd051e3b8476784d50aaa053c108822924ad053e00782871d9a0a3c770855504023b3c26a814f24ae06d40308d8f1aad080600882011c09053e00882251c09003e0378ecf002238140fb800f1db2478476b82131daa08940a74213801e3b6403781f7082603640178656829f003c76c806f1d9e07dc1d2814f1dba105433580d91d9a03d47708555042610540088e0521fe112a109c0f51dbe3b3426a85990b4a18e42458ec904521dea0a7c00f1db23b3c76f80f51dc2053c13c84d50022381403286db0c8e28c492e8ec8801f3b7c109800e82e309cc0b842139d9e13540088e0500ca28c40818ec91dba00fc110840104263b8413c814f0eae3b5c042916e842707dc21081aa84030e3c76941bd87ae11220d5c07101b200bc1c1419d837a47720b8c2550535053e0bf8ec4820723043444101932a3b1a07acedf0b46105c07a80c30b2903d676785a3082e03d476d859509aa09c4148828b051e3b447668ecb05a608641e08a690d360a5c12a8ec907b638141cd83951da6044476a40f58b46105c28e844a81cb351470240b38892138c22540398aea09ba006c4191daa0034012c40b07fe3b748748ed8801f37e476a400d88323b540078edd001a00940158102801b04040728ecb08323b5476280b3117a03d4770853b001a3b441448ecf1d9a084c8e48ceb1db21a3436083431a7e00e207ac10101ca3b2c76280b301ea0a441458ed11d9a05f416e848e8203106476a8ec509123b6c240800f1dba009401581010207060474c410181ae2702072c0e51d8a035c0078edd08323b5408084810912270476d410181ca3b3c26a8ec5051a3b440be82871d9a020c08040e581ca) (ReplayFast.packedGroup 6 0x1eac3b587c08f7f0494165806110d244f4567878905623a4c4aa8a330f7e00da3b5c2f50ed528ce09283550f12175c8a985e3132a2a640cb8969158e10ac43585e9190e186c55a4955824a0b2c030835510d244f456787890bae454c0e382b10bc63a4c4aa896f0f8200dc4ca8197153a21cc4b3c42b01220f524aac125059644f456787890562178c749806106aa071c25e8967006e2654519842b12aa0f54274808f239d259e4b387aa946728b44b3c5fd1031255625e85eb0a6a206431a85b30bfa16244aa832110ad21a6092913d0f12175c8a982cb038e178c5198ac31d3217f41aa8ac11d4620644b3835509521bcc55988690c363b1619091189d4704943c4913d0bae454c5618ea314653a663c48125227a28cc2eb915315863a64751cd7923853a6609282cb0f12178c2eb9153158611ec93d88690952259c1908ac11d2f071c7e54e93855e1e22438c9a3132e468c1bb90ac8b3b0c7c43842178a42085a2acc5810ab21672735d0dd142d089e02982270296030c7744e59a132429c1c590b690e3493408688709c3f09cc13c904e9c0b020482f4dc5818e0cda66cc609094633642ed85e31b892e062f585ed170137e6869847c9b8b44946e2414581020512576caed091a121c83f4aeda10212248424a2b855a0ba247dc45715d923967b38f770aaa3dba1d9c31b14560ecc4724821948e2c8c17a88fa8127208442c82f51105010e06f8043012537d60c3851e842f18d431d86530a660e8410b85409bcf181c8a946d987d61b626ecc9df063e21da6d9c31b062e214a221c4430b55363e30e8ad89aff15d4295824709b135e60ef82ca9adf022c6b74b4d83121aea59bcb3706be2d326b5c33d033e002a6aec521039e14ca6a9c5290a56292a2acc3c90ab105460a88fcc9a8b052c06182069a7f0b5c7c0482f862e20ba695c8c71a2f234c0e681cf12a52d3e2878b4e82a33e7c839905d02a240da685c62b098133ce82c8f1504b241ba07cc04301be0964049c0f902be024a676c2cb03be0574060915a99d70d8c79a8c4499c712142438f7899630fd469583ee82cb12b48968165073d25c6656852112e132b62908c949943091c295922e8cc312c422b84f10cc1041615a81049917091c29581c493a3186c30e89d098bb17ac91e4c5b808a47ac9014c5988b2036c261894f14960d1423b4c578b561512628c0ef02b930de00d9268983b0e0c3984887a3b6221a60bc41d077913f627e8fb098233b8c19b4c0b806600840974c07949e0bd44814bcf80c20b425adc1d903c200da06ec0dd182d2d1e22c8778967710f42d742679b12099a4ecd20f15cd1dc6863877090e3307416041c18bae173c2ee85e3038121464288317063e21c24e1c4bd1385273e18f831b139d274e4ec884b13b20c6c4e94b13862e450255fc5fb08ae13c43069179092105262f981488a1b0e7c367863b0e161d0c2864a4b822e048c01b46db81e61b6a0b1c4e902c5291606f9262938317e469d48138ae2204a391c4e10e450c2630f8308933f098c89f499589ce4642104d19704111a4e2bb8692929f130c94343038c163cc20b7c16f060501fe03f8ee6920b116493f40ed81da4a8a2c3c5ed0b0d1d862fa876091b715c48fc48d78af209ba468c28323a5095e30c8256918f0adc46348c18aee36ca45fc345069e11f245ec4051a6a0fd244fc435098210846b5488581d61b62164c2c9162505f60bb926680cf019c0be8c0a837b10440de44a78baa354a080c101094e0e541c8838d1d2d0406080888507360e5c7514885a1120e7474941018202422a265c4e10996147a432c28d041920c61b184b91fcd1fe609280da8f1717a43a891510cf616d464a4781897a314437f87010e161cfc286cdf51929136e28684db084e0e946584759a2e643323a3c60306ee14840fa85408e0718ec381472ba2a218342dd8ca08e1b17b43864723899611e237ec6cb1b3113760a384dc8dbb0e2c29e46db882e002a369c5eb0da51b5e1c290a68da7148479346cb9bca14ba362c3210ea114f6290853c8203040484f46c3a4de112428f46c180c21e040f746bd86d20dbc02d910c8c8f10c4861440b93da292c1798b3086fb428459a41f99802301c2c08c04826f01fc03291f28027037401d80770c8e46e4362807f00ca05fc2058d0b091a45bc009813703f20df234ecafb021a2212346c211122a258a344c4c1086a0a2c2ca468589ce11da33ac51d0d2d19ae15383170581194617482eb051a067231cc22f0c670a3410741af835e33ca308d1a5224d16360e391ca8ad744f4194812102a5159625b835f1bf907c618281f08a1f0d7c1ae8b3a8a0f12c4278914889f320c418c886489ab0c8418d896e891f01c487244198bda1d1a204ce9707963a521e8c3d112120d6c48243d380be01f21e8c35f12090eb620383ac878302f406381a6874f3c043a8434387323aea07fc0ff1c3d0cc6102832d05c90c3625a83771f8a1d32184c57504850c0e07582e180ae029a0b1c16305c2133c2618bbc85c3058c27382e1099e2d82170c2e102c613842548303099e10ac85d8bd28607133c5f542e1a096058e0b18bcf09ce2d6c2708be50952130c5dc82dd885644ba0b1c2e102c6139c82982dd09c247645a384a909862d0c2fd860d0e8a199c28742dd89c2139c8ec85e909520e9c2158d170636)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x57a37cc07100da330479e8f39071e388a00cc7d700e201b437c8869100a0064315833d0f621db4218842b102e1f742d584e709d6353c3f48c550ebe0404269813d110e3304163810d0f3d1ec637c801910d22014213921b09ce1ebe3fe87e908a612dc28986ff0dc23f74405476d8f7e01bc0368fff043a39fa00cc21100de01b44b1876d0032153a37cc7d703461be403787af09a61f844558225043a40023d7c2f50f6e0bdc03781b30f491be637c88690ee2055417a8125227a1eba3b8c4c30ee2344237cc869100a12cc2fd848102aa0bd4092913d089a13c43d8402782561be42f18478803300a400c80270f761eac0f548ab80da01bc73282191d01221e0388cf6910b15dc38c47bb8032009c0f6476d8f7608743b647bf80de01b411287be90e308e438f482b80de01b441546fd86be148437e486983461f5a34cc5470d31216e5768f7e909b028c0cd483f904a1b92419c61919b51dc609287709057077c11748258a422f1a411c12b242a49ea3f0c4bb096a1f823dfc2191cc51eee036876d042a1ed610c8e4e8f5715e438c478985aa0b4c7b247818a4244523b5cd3f201d1c568038f7905a63d6a379c4af0eed16865768f7c81db17ac6e940cfa04e2534190884c819b010c87581a309860552021c789059603b489e82b10086461c06780cd1575058e2fd85fd0f5d010e3c485e3132a065c02184c3099e1334254809102c616845ed8b51175622ac2158bc3028e1c522d0c0911af2010c26782cb0f12178c4ca819705ba18740e3849da4122d821dec35d12cd0b7618c831b107d058e6bc87890bc626540cb804309861334048861d227a17a40b185fb0bfa43245318a5312ae216c215835d190d058e1658d790f12178c4ca8197008612a4048861d038e45440b18319063620cc1ae883882c718748a883190636206441c415182a21e242f181250596058c127847c82c7054402181250f12178c2eb85e10bba3a4c16585f30c56139c0f5802102c61a341de841d01ae092426c424f80c21ada0a8c0ed0f120ac42f18e93024a0b2c0f28037132a054445f834d09d20cf431585e10596067c0c88f57113e0e0494141518f12178c2eb9153008603b409282cb1af2152c0a8913d1aae0ac474981e5098612a46818091033e065c6288963067a178c01b89951eae31442f0824f0aea10d426c83bb1925093e8b685e3006e26540e38381250637e41aa844509fe0b740fc824e82a30544092913d0f020cf216ec49d1256242449082dd1239127630e853522321c4418d87b50cce209444384f11045093e4a08939126a24342908fb482a30a4419e40ed824a44f45674043824a44f48758acf024a0b2c3c485e308f60184247847909ce18ac37982b102b2340c04885d722a644f474985f30fee010c076876b02a235e42d041518bc2175c2ee85e30d1a093c19e80610d6e17a42eb82a30bc60c8c3d5926b093a050c113822d02a22f8c02884b5132d1eae19185e90a8a18cc251815117c6014443889a50b02268a3b5c2cb227a178c2eb82b10c5603b43fb85e10bba16846bc868d049e0cf42a286330ed51e060c8833a8ed712f40a8468d886a130414592648b4318ac03085e103d6168421a84c11ad60cf41448a768b430cf41c0888504d50e0614481c081db067c8f684a50285010e16582b102b244f415b8beb008603b41c0833d0d2e0f5606b833a858b0a4419d40ed9af231e416581c7056205645f583550c3a03b416288ab178626ac215814718110b1630e82c5107e0c6488c40ed9316222c7628b50808701840e381eb00862d14486888b028e03b4519854f16ba10c47e440438856010c4558bc3126a051c1ea80ed81da1a321eac54b1f91010e21583550c3a14d41ea870b0e52010c18d91188087023c129882b0d1a28cc2a788b51f923d1402185a0858b0c6c0afc61d223102460d187890bae454c2f18125059621a43b5847b24f634a4261815f1af2078c0568781158e2a744398aaf157a25bc1ae842b09e2024478282c51e111e0609282cb02be1e243b58869227a2b3c0e385e3024a34a423d84a909861e0415887ab0f762a543df91868f5710ac3d54781956a2a5c21587808f7f17ec306873d0dee17842f18abf219e0dd41d2835282bf1e242f181250ed611ec26184a91a5221a42eb91530596071c151913d02be109c3d58ac714722a745578abd0bd6180c30d845712e22b2a3d5c781156a44bc55647818f0228bc54a85fd0a191e062fd912f152e14361ae881882bf1e242f181250ed649ec15881591a5221a42eb91530596071c0af812508f612a4694913d0f02143451a82f511d51e06215878114591436092913d0a1a1efc1ae878185ea239a286c7ab145a1e041ba850c82bf2b1c54e887308560d741ea8fbf02be3ce204bc8ef012e26fc75448ef9d6a42541c790a28f7f28b41ae8a348ed721a4092913d159e1e242eb91530596071c15885e31d260adc1aa80610f7e094c6bc876b132a255456388ef153a10ac1ea8535011e1c2c394868d14662b542a78cc71e8a168475a8219008635146768fae9467152c100468d888a457c2bc826b0a961a324aac869024a0b2c749913d0f12178c2eb82b122a62b3c03087bf1af21dac4ca848f06aa071c25e87ab0f0312f45168a3510321e042fd84ef205228ba3d5c5fd05ea2064475476b806e) (ReplayFast.packedGroup 6 0xb2a05ac5fd010a003c306873d0e3a1c2c05a8ad50dce308c55681c72396290a05ac5fd010a003c306873d016a251c58040b58c16021417a8a8d0bfa003c306873d0dc21cec17986190bd21ee408386e70ea602d2546cf5311ea04746bc8a8c95db3d4456d4ad58dc225c6083811d05e627843dc89e2928f2b747ec8aea810b432c2fe80850c7f183439e86190c7d02162fe860d0e7a1c74385811f0c161b9c291917d193602140e38355148615747a889d88dcf182c4b889e91af22082042c0850dcd003666887b7001923262bc80c3038209a245dc8bb119207344a340b593c6277c05a89e0958f17e413f4a89970a32b459c40bf886202fa0a3cb0d028e2a22558cf511bb12ab68be852309f6071c1aa855c869f0e141a784768dbb160436e80be8ec317c43b0476389721d8a4cac3191559009e2748026932317a45c045b188b6265226ec61d09b90e9e2f583a68a0f186c283406580ca45ba0fbc5b103ed1d8655887608b1712d42c5496d81c6497a492c5ef1f791ba607986e890df2494594475b90de2642066c5ff019915763ad855d0d7d21be25d84bd131920f641e8321063221ba41ec96d063620f255fc4bb10192a364ba831915091d4e2918752930321f418d8a888ea71144924875292e7260418c8a8c90f325d4190887890ef21dc190897295072a0c26f880c95072a0c18d8876957b35e40ef81791b1204ec1174abb8af64aaa54ac5dd24812a2e865915094a30d7c528409f813e018a12dc5f507a6096c03e4085810a208a524c1c722f928b60648dc493db112c1f84969824a485468148fba0ba149c81b486b91f62baa226c7b108991a8635089ea907320e4435832112d120e618c831b107126864d08a8a93ab3a144f649a1863621fa226c7bb006211324ccc1251855210e0f18998905b3da44168319108525f608687bc910327ac18f888091df23bc43f423f98421ef45d0409d813a08fa4b5c01f03b23fd24a6c579145a4942450cd1f04651ad645089a117ae2efc35a8bd490db25f443f483b90da20ec18d896a90db0c8418c886c924b292417989ea903b0c7c18e881c8b2308d41198591051a0cf20c4cb4d0312049e3ae82c68233049c0f181db0231049e89382cb024e1ec2400ca9513aa0c644a641198f620464163449b924a0cf436d85ae862b126c0ef8800855328b4134423981d609aa0a3c2a90472051c18a4ab58af61ab2547c4c308b2139c0b187e101b5046e3d8811b058d25f6190897c9307260c18c8a8e956716f42364aad86420c744214a99854e167254bc4bb15e127a617989e8952b0c5c18e8968950f245413446518bc21942517c461145d294e3ce8a5294d704f428f4a638c3224fa529c7e11a05292e27084231ac928d609885ac94671874554400f801e2bfc2578aee945f18249194a2d9eae09aa4dfc4f117c108068b68201134b1b6c19e4997888210e406c497192fa0c645454961863e365227cc4f906360c844b04967806a00840f540c1818244c24abc93712ab0bdc50d412d8c4e16ba08dc12d023524f62738921127311e423b83650fc12486273845b0f3a1f841b3847e910f09a4443826a920b2414490492ba4fa11e2492c62b0b5124861b68b46923b02e449e490d8342002a08dc11b006d242615a82ea91df0c7c4f448e78b5216b42bb8696917f15dc59d48ab897e2d1a44fc321248520262bb8cd4879b202405183cc82e713ac0b9488780b207b2434c5eb17990546030879c808704940218150905718ac1374721824a1c8240bc1252279202e06190f8879b13a423c845d239d057e0af83cd07920f3c709480989d211e423f845d08b60db402d91ce803300646fc4805803235ba3fec01919b11fde00c8d6a8fdb00646a94151803205423f4c01918b11f9600c8b5a8fc3006452547dd8032227a36dc0190db507c600c81f081ff006407f4131803204c209cc0190271001e00c80068faf00643fb400b8032002a3e0c01919ad1efe00c91fe8f7700648de47b780323bb23d8c01923ed1ebe00c91e68f4b0064649479f803224920c0c019030102ee00c80ba81b3006406c4037803200da3cec01921a51df60e38c228b6f0d8c2db84de8eeb089472e47718af6090a3b6c5f5055a45723b1c363106216de2da85b7187e14ba26fcfd91b2505ce05186bf02e60e9426f475f827a35e23adc57b014609b22c6c58d1845118e01884628df317cc10945e58bca0c1600c8304889b00648d04409988a379477d416386ca1a1208cc019024e04620afc4091c1d05561c79014803300644349137249e0062066c5251b4901be2d985bd150d00a61af8c6680331f5c0d1801900de00a43ce86ad243501be4028019084e01bc3d74091896e01c66468d1c80df201421384bd0a261c0439f86ff0dc21d3430688090fca16dc7ee406d86aa446200cc86900de1dc40af807100de0064036814309521f5c0cb8155059644f404881c702c603343ad831b14d61dd2066c0cd0fad057e038806f00321f5c066877c80e301bc3b8806f024a0552037c07100da057c09e87d700da065c434814309a612a4402806f18aa1be43af913d058e221c277844d0bfa1eda3afc7a50fda04343b1415f98aa0402037c7d700de065c3af406f8fd201c4036806f00321df41178c55020204f40e380190efa1be4086879f10561f0426a880b06be)) (q (ReplayFast.packedGroup 6 0xd4a16dc1a305b51d7e7378e9f0aaa3a52373c399071e3e3a31cc639067906960d2864d0c260c02311c05f00c20b2a189ce7f1c8e39d407c8e2285b70c4c10882b706021a9c33b86130c5e46e434d864d084a210c1d482db228a44d456785d50ba6113419e81910c4604041ea83868c4b0e6c1ce80dd1e09188e6f0927508220d4a2bec0411e0d0b6e3af83b505b615f4421819f0ebe02942fa833d041213b431643b5833e154c19e813d227a1b9a16dc843033e1d7c052821107e20234202844d076a13fc15b833d032204f43d2812705b6069403f8271051a188c20180e107fe39ec7218e7101f238821ffc38b07fe3e1c6558e9a8807381c70584031c11188e6bb9069148a3852189d1a306d2084415b8843033e2af418080a506de1aa435386770c260d1c192919b0d3619342128313095244d430885d1045a163c19e912b0f7a188c1ca839d01ba3c2a311c6230722384473d8a451ce1188e75b8ead0aaa39d2212c615075b10a42eb813d058d0c4e18983a9845a0d260a086108627210c1b78347033e0da455e80a523460844189862507c20d2489a8611222208a42c78425067a1ad43d280dd1dca3bd43408efe8693210c1a4836e8627210c1b78347067e067c1b483c70c460f8c87d824307860c1c18983ad0751188e0cf8369157a210c05291a30422188c2c786b501ba3c4c1c98f0c8d6b3ac474088c31d79188e421836f068e067c1b48abd014a0fd431183498bea183c1a486b50e1304f416546b590860dbc1b48347157a067c05291a306aa08440e382c3034a1ad43be879b0e122fd235ac7990b021ad430c87990862211407a88388f33186441d884516ee1e645ea4845886231046e841a58daa03740d28000906733c46744831a17e41cc2cd90b6829f053c5f448218bc20d4a318c6310dbd20365ca8bbd17ee11448b247bd87c60f84121479b96f61e645ec414f829e2f423cbc0d714ed00460c683d500211ad616382cb0bc60a8c2f081c706a60d543cb87990d6a2b023cccf9722ee2e5a3cbc98d16ea21c4550470999361c2437a8797173a45923cbcb69154a159c5b7477d9152226480488908ea7010c89b81a30e973c7c5b38b788dcf0f5422546bb88622e945bc8bd70cb30d7c8aa8d988c7f17b42c4863506be14bc2e08a7a8b3f3cd4662458d885a16320b2c35b02c916361ad837702c9156657884af160102162fd80848a4b07dc8a844b98bf612cc8a8446b87920f3c7884017802e293a233c355014d0e9e39e873f0e160e9a00bc017165d0ece29785c108e109fe25784de8127022c043826c802f2c9485080170126058413f8afa824f1aec093427f8bfa4a020b0c4e70ff1029e26184590d09024e00b809304fe029c0cc89990c3217a427c85890c6a2bec574846b1649029e25c81610766024c30c85fd0c1617a42c6863f22821d442c482f50e5219ec32c859f014e490429282a3164a148c7bd90df08ce2b6c2ac8af28b3f208447a846b11e509fe17989f082c3167c1d985fd02c22afc30641618bfa1cf4385827f25021c2c13f85e910fe2a5c0b08b0e8b3f12e42c6c683180d149657b8b2108d62b9225cc60b13b20ecc2fe89e9147e0d7427d43b38766024c00b88ab06aa26647bd89e88767024c00b9139133236120a3c33300e9024e04983b30a4a13e425e887d12f618642f485c90ce2051a1d9c525002e44e487e40938126167c00b85250c16471c254860b024a35e439283551ef62082049c59f0b1a1494049880d09722602049c60b024a35e41d980928b3f149430584bd13cd1636292858d0d06167c25c82f511f1167e341801722720bd447a458d802e44e4292860b13ce12e47a9458b95b6348456f45258bfa18fc2c680170b1614944d041618dc2058461045258bfa183439e917d038e2a0c26185248b1b18642fe91510b1604742fe86e70c1a1cf4385858c8b17162c2fe860b13ce27a47a98831241d162e2fe863f002e44e42fe860d0e7a1c2c3a945258bd20494945859e814f2a540534361809e09ba1abc45712490aae12a896c810b14941864017810a18642fe860b002e0aac1ab8b0110422bc422884af163e20cc8a882a3248221b2053c5f50af235e40ef924104ee048413788c9014d0d5e2fe8017055617a41ab83610e7a40fc30643618a461864385873318460a8c3a541618dee2b847758161221d0d5e57e886a8557005c4b4877c802f17f4305801713d24a047a9401793d20bcc3cd87970f32278c042884505ea1df427084cd0c3217f430585e9096a162c8be860d06aa0d741b083570e7a1cec23b89d90e1624843de81a90556227c00b47bd8c32148c29790570add1df604285fd0efa0bd44b890cb0c32183439e870b13961ef4545886d193a21e23ded0cb0c1a1cf438588ef0dc218643de8a8a9397182c4108c9d11e925c63be90cb010a17f430c85e90c1a1cf44b884f9228125c6092860b1af23d3c524882091df2c0464e8aea8f7b35e408387bd10191df604285fd21960bcc422860d0e7a17a491e89ca8ea72ac4477459f8a46186438587331936113c63940858332021213fcaed15e102d60e3884c810b17f4042800f0b3e183439e870b0dc202d44b8827e816b17f404280b50b3f186430585e915de2bfc4f38451023a0b1c16582a3038e2c6458b85250b3d09fe30c85fd0c1609fc7a98af10efa) (ReplayFast.packedGroup 6 0x48da127c2c70bae10a40d184d30285080619e80e1002204f430a81a300ba0adc0f2912b174e054c4b1889883cb3034100403b87b2440a008c0110ce631b2008c0110076077619481a9a24e0abc31c403b867a062407080111086067c0ef80a5067a44ac11485430346134c5d381910422166415b803b026a262414883df067618dc166905b052e1b54201852704ea3dac82681451f6504d610885ab0aee0da407d813501f20b5c4938f9880770eac2fa832700760f841b440118022152a01dc6870b320adc93a82db007604d671b813385ae0a5a01dc6c704ea0ea401d857c81f7399480b8399205d03e610e852705f2184c32680dd1df20e6477e4011802221c2023c797070d00460708135034604cc3a9833d03521adc010838500b244f446482c7049e17740c48acf2256067c07c815500221e5c29b800b01f6011a07cc33d031217d415b85a303ca011c00880f901f724fc10e82191c5a39ec7438e831c8214ec07d40f983ba011c008921301f107767d48fa7071e38f20d4c05d027a054c343893e826b04cc3a980e103ba1552099c0e10c1604d42549145226a23242e885d7058e017426b81eb101a34e48df803503520e1409941fb9cf239fc73d8e871c1a0f3c29d8b3682b7086410e815a83cb07941934133895216642fa82b70202168c19381e502660efc13a821906021a9c33b919b0d3607ec14f82d701c6037c70343bf89521b1c673875e83cb0f641df4133895204cc0f283951c3e1b1a26bc33d095244d40cf81910ba245142fa84d685f70bec73183911cbd0bee1ca839d203904d607082fb228a44d446485d7058e01742aa81eb101a34e401a81348d0f1a1c10c821d1d011a1e7328225200104d68a291350bae0b1c1c2833d237e06440d1860b0b320adc08085a305b600443cb833b0a6e100c138879b0432038c09a42db85b639922b4c56905ae0b4c7be456990be402a2aad145075617d419e8191033e135e1ea827c88073a047b9906b20e23c0c10e801287bf399480f8393205d09f62bc8c0d0f4a002c13582a904fa403217dc0e10346182c2cc82b70c1e077413d88ed119204f435b921f049e008402c8385067a06440ac801106761e5c29b827105220bea07ccf2b20063eb477b80f91fed0ea6071821b07030a7c92c807685f7079417d821906021a9c33b91b90d360a7c07180df08050bee4ad88e505ae0bec35391b90ad2135c64441e5826607940718225026b0a7c09a830083cb3fe41c78ffa83bb038460681dd03ca15e419e819f027a1eec16385e30bba17841c085e7129a21ac13583e707be4034093c98906a503860d180e118da049c070874b0692134c1d483ad03be22444c88bf1136622c45db8b8d1bde366437186c4875b314463643a981c20ea41168c6c875303846368c5101c10d261a483a90d0d03860d180e1075a08d4093874b0aaa134c1d680e103be37bc35a874b107a1c2460246b583be210c10882b7059a0be4309864d10fe067c052455581c20eb42148cc90bae449c0ed877c82ab05542aa40e1834603841658127027a18443a5889f17e222c45db8b8d15a20d7c228861d063629ea070c89f038e049c47780e1075a084415b8127113e0c04309864d0cee1a6c0d1874b03be078c0e383b5033e163c05286b501ba300c35d8f1281c30eb410882b7113e0c0433b869b0d4e46e40d181df0452078c26983b5033e0cf405281910f7a04f489581a50312100c18980e10b1e1e5c19d8011070e09c43cc8845052e230c16b8e2c8e13411c8a843ad875a0adc38488f306520b2c2a781ac91e70eb4384854f016d1c262a48614875b0eb4384480da3160dba1d6c80d038e049c1d688ef976e2e3432c8bf0875b15241d648ed855a1a2c17548c9a2c20cf2241d0991d7648dc1cc9275216d0b6e80b838f203d049e16d8127090631b4448c60b056e089c0d18ba709a640dc839821918a2077c448908705a6487c47d4891a06e44ac10388fa8ce708b46284127824e120c11a82b705b6182c09383290596120c0d6c1a3027a05a45d38fcd1f3e3aec7f8817720e606b4126905d1a3240da241c89f05b50a5e17c85270d4e38ac2418e3e824f0b6c30582b7113e067c0d18ba709a602dc10881e303b6077c052887f0c9a184c17c82cd1f3e0b5c16a90370c66421a05bc1a309a62e9c75d82b720e6089405b81bb1f3e054c69c8890816f41cc07182250346064415b825303ba02dc093903704ea0a5c34d867705f2081e16b8f9e824f458468c8207024e035c14786731bc220c447648a981c609d414b869b0c9629a492240b781c6089415b82cd05f219dc3178f9f0d3647bc05b8296901b182c406489f8c16151244ccf9f112340dc16b88fa901b068c26942db83460b6c4068bea90ff3aec06e8f168edb0ab42fa876d0d56446a16dc2db08490d26628834890fb0894111821d1f9d15562aa8e6290e30b2c09e86108aab39741c58e5e82b7056c74385551cd921ae1b48ca507d64a0a16dc2db0a91211670c8e3b1c963adc7558ec101c205120aac15507320e4c808415582aa407201ecef307323bba000c03d0076000241dce0f1c2a0e2c70847bd855a181c175479b9cee3af42aa8eae8f3338a471e8e5f028a399a099c1331cc11df611984118c660cf21dad2750346210c1da84451bc244d406584110baa17442e9844d0f7a))) (q (q (ReplayFast.packedGroup 6 0x267c2bd833f09820542023c07f0a9a011c02e82d101f1011e03f854d159e004489382af002604843dd837f1bc203e201ec001002200f419e8047012b15dc6a790e90b5500f6008807f0a9a025401e806102be025a01ec011007a057e27a8046807b010c567807f0a9a02546ab803d00020b1c3d882af03d615ec4b185e1012e19fc59684a9038e00440a88d2f0d12108c0234155a1c620620a8d05302aa24fc871917d22a2209c18d88ea807b01fc008803d02a1056e25d8e8c82ab250448b8931126a07e46e4403da1e600f20a8c54d027a19fa04ac0110596449c2f185d713c901fe03f8095224d01fe157807e826f438c0fd915081570a3419d4001802244dc00880ab0652000485882ad002218242fa86ab002a0ca40ed8cb5240e00ac23081371f61000605580110c120ab400a8001088a17d42a280430cca025a055c0ab226e004209bc5f5092e0d443dd413586d2025a07dd0c516ba10ac5f340ab8002010c05580fb0267025416540fb888a0da42a280f9827a0a5a055c0ab058e17d400080430bae178c2a780f903ba258a07cc44506d20f4418990948157010c00084450242153c09e82d8812b076c03fc5450ef9000600891370001011e01e8cf7058d00f609e849e8027188c2474001802217d419e819f00020ca489e8015055a06cc196813d06f60ebc0658c0d0d1608a48f6862b02a100060218369067a067c00887970d2e061419d82910b5615c4144894d01560a3413881890086166424082b700fe0b2c0a18047000203ec24c8ef1002603e41d48f6d07323dc2009c6d5002600f43e2809502fe267409b82251f49025678d83d51eb23d7c04a8f4c81f705540bd83d8808f15c415b80470a0a057c1da83cf02660b5c0ad8a56808f15c43b48ef112ce05540238211026503860d280fa80ff1a5c0cf894d015601fc2d68599090204f407085050a96084409a82590daa05f212cc2590eb50dee1bd91e5093d0f660aa83d907260e64822853920c50f666bb853920d103e615b82d701f10f567ca83991f090f3e70d8e331c7238bc7038e27012a38d21dac0131cc6387471e8e611c16025472e43af8c120bac0da87fd14621aac8ca417d834a09d414f869b0c7a192c8ef862502fa0e5c7178e9b080232aa0bece3502fa391a070c0e1075e0e6c1ce9064875f39fc1cb8e7881c30384740434980c2203216cc67f05b20a5a1a1c833246d09661a183971cde39e412c8e0e868739fc70a82591ce90a5e14b833f867e0e6c1cb8eb4867f3a741ce9094864b15dc38c83e1022216aa189c313085610c44854313925e10b448341518426478a008c1970021009e1278369186e0994095802702a211e2161c4131bc10a5e84c8343216d093e27484eb06d108260a4836c83f720f48be88388023010c008411b8c4602341a3811a83bb32bc19e417b85ae011e7c386e7008d004e0099030808f33e4718403ba42a11ea009ce6707324062008c011059604ec0094011802600ec0ef91e9008e00420b4c08d07721132023c1a306922e9c269822d04b63c5c023844506d242dc84c83cf0716429c4c48831169d011e116825b0692068c5d384d300f6077c0ed805302d205ec1b780330a52011c2ab833c82f742dc84c83f10716101485341698896032c20b8d2f089905162ab800b08a9037e72f838d1cb9004e01d801303b9011e1b487b705d9004e01d80110bea076c00985710426068c0cf8145049e16a48f685af01be04f44c483e1008d05160c8819f03460cf42b881df03b6210c2a1822909a6050c08a82c3028a2b3c2268131060a16ac69788130d2d05162b882eb0aae174c1d587f310261fda009c03b03b6004c0d1823301be134c5d386b50821037e664877c808f2e9c91b40138a8a00ec0d1822903be076c42182110022154415b860b076a1ef40cf833d159e0294226833f0a52011c89a814303f62f3c1b48b2d078e15cc344911102d20fec06f82fb06021aa419283af00260e743484013a15e3ab47878f950026427206fc3df041205ec7248ea51c2e3a0471b8eb901be09d40a2417b87263f0c7c890a520d605ec1264209a0da3ac47cc909f1f8e42d413a86d5028907ee2948101080a26242ab8454834b0694731839b202906961ce83971cb9011e008803b108608a43de8acf089a14a40ef819f014a064419e83b50c16068c0ed813d058e178c5a680470aae06941b48b2d05d9069601d833d03b6077c2ab80110a522b3c10882b706a60ee41dd850100160364138807f02aa0694180829703f620ec31782d70626037c1ff8e3080770eb401d40b7a18a2d745c890ed17cd00ee01d8209016e00ec1278115024200442b8819f032207940d68131005a07aa01dc011016e152c0d185f5042615c40cf819107aa04f489a85d318d600ea1eac5f5042615c489e82c7159e178401dc131086a00ec2d541ad9a720eaa05bc0b706520adc16583d5035a153c1eac0b710e1001600284d8877f294452a428b8516092205bc549084a02da1d5c4d90916023418242e39caa3fb41c98fe88403017c1b740e1a0ce41b2008c0e10022080412dc13b03460cf489e8191159e096c16285ac84b71b6c1ea88e68403004410082350413449c12783290bae10a415b81ac84030044127811500ba0b0c100924103460cf40ed91bf027a08cc1048615174e1df4171876d04b6) (ReplayFast.packedGroup 6 0x208c34180011fb6046e4c38a93023504d61a38135002a208c0009137164a2bec58586fd165504d61a38015104611142a2813502820c92013c00106660054013815500ea0624275881502320d1414588090b1d06260138645002a009c0aa803506a235f40c481a5062649c47c985430bae48a416341a58d06054a0c4c0270312108489b8386831300540108683004e00042a28345104600d46be8445076a0b740548141059606220aac08d069a0462013c00106660054013815500ea20240d242af8b12106453d863508d1077e0ef884c851715cc27592390d7e046429480b7850202da0d2c015004e13ac2fa81a50b1d0556013801502aa0a2c81985d11f250a2e00a808d0232009c00083b90515055600a808d02320ee42c7411d823a473a013c015004e0554012c0251f2505560138155002a210c3c8811d0bc6178415782b11ec20da41a987bf2236022c06490d11a16164a1dac0c3018a165207cc58f060a15842af80c901f1009e00080150f2217843418155055e009c0a9828a804f00548e583b5088a009c1d743bf9b1e44645fb43b58a8a050416e43b38a52054a16ec8a1051e08ca0aac0150f22175c0aa913502aa132400a808d02320d1c41182dc82ab00548e5808d02320d1c20e81550d2e0eba0aac4a9000200548e581c7011a04641a38823164a2cd457d835f02a90ebe080822d06490ea694c929a86f72e4c6d58b8e80a301445f043259cb20c9484a839121190cfe30d8a6c864b0e5c1c690a285b30e1c103c0c501aa069a0c4c3691cb242dc84c90370eae11ac10383be802b000400a81df1e9e35e40c48325020e0b62192c4d10c210b665928afb165617ac1af8cc50e2219ec32f847308e212dc2de89810ea1062600a800103be3d3c6bc8107031109f61f5826e83132c9459a8afb05960d7c23986e50cbe18d43a2860d0b6a14ba00ac01505b209f44b480010626134430881c709f20624592431380020a2e00b8b3484fb25a44218169189209f422681db0a520a2a176c75122b2446433d835f15110b66000801512d213e47ed811a85972cd425d8afa80770b6488c4015862600ec000801505da13e482985eb0ea21b8c33d82cb020e2bec1af83b28627000459242ed838e13e40c4d0530bd61d4433d87f1171632745fd411b964a2cac9468188802b046c01d82ed04fa076c0f1801502d23e4c2e9815284fb187c16591270242178c2eb85e104f90bbe2f587510cf644643f88d4285db00ec00084f9164a17ac59581890e2218d432f85890c3a16f457d8fdd15890b760008b2516560624388865f15f63664585411b82360b0a00ac61f03c6076c2fa81690ae60a2c2f085d30a520b1c1e980150f750a2e2b982ed051610d208dc03b000213e408d81c7164a47147e542d986ba0d7c59e411ba24e17842eb85dd0bc60b2c090810700760b0c00084f9002e09f48e3811a8587000459a411b9fb6046a13ec5f502d215cc346411b8bd2450439e811b0c1a07dc5c1411b8f1618fc59f403b8002049416385d70076454c59a403b824a3d3c0ed8001002e00ec25484c309f209f201dc2c70bc2175c2ee85e30bea11e401d862b02361a3213ecea71fb6454212dc86d10ee16dc43c42598642220a0fdc06f0a4907762ef81d50f3906a63f981310755069630f82ee831314842978cad06be2b6a0bed0831d220e4c83f417b8bd648420afc61f0d59054e2b888db08690546748838f20fd051661187f117f104de7fe870c82672eb48d98bc481ff01d430f858f001103e629483ab2236165205bc3b905d9025e294845480a718745644051979613c45da4013a18200465f58bd309e22ef2000c1a30002004409d913c8023004c0cb80108027000409d80ef0596475c12d4011800200441d68001027635e2008c001012e31440008097044e014c56791e900220adc108822d03b61eb407c82c70bc60a8c2eb85e10f62010c03d8991067a0c8c2ab80ff09ee004c1bf875707e205140a088990eb6014405b8cf281ff050425140f98276000204bcc6d000102562b980048003065c000407f822219fa000c1a3000101f625f88ab068a2412000c0010bba0b1c2e885db00220cf40c280948003004489b8000808f00bc1b78014807b152c0f24001807a0ca400087052162004200ac08700fe2ada000c011007a18241568015227a0ca400085f5008e025c19e8149027a0cb403e83af05d600bc11491950685025e01e80110c120ab400a913d065200042fa81db008601f4397832f012e021c04680bd019627b204bc60901fe025609e914280ff023405e80cb01660fc2023c153036500f600085f5007a011c2bb8885064a0cf40c28acf0eae025c24d81390b5610e413e8047000215dc4428acf0936152c0238001007a0c943ab8097159e0cf40c28043035201fc421844d0272071c1638d2f0546025204bc44101d60fc204ac991064602543ad80512536301404b915880a348ec0289218812b0254602809722b22fda04bc2dd09aa21ca04ad053026d01fe02180470b2206a40ef81c7042200f43ab801100020cf42bb8acf012a06141928599056e04f48df910b07e2110421c89970b461e7c3ee8271238a3f6c09b83010cee184c34d864d180a1e6c06e874f1e05011e01e804300022b3c3ab82c3008e0b2c16381c70bc2004c1f88059026615346ab89630d6e)) (q (ReplayFast.packedGroup 6 0xbdc42a4473908e0c6c4e6444d83f60c4c01c844d0652234a22ac4bd074d0c4e01c81fb06520c4c17b89d10bd21d4433d84548627234c18984398c3a10e2189c90f0da624ea177c93305ee285a12bcd171f9507ee01c825708e505a62b880d3051205a2085c9bb0636210201cc1a300722f7445684bd002a286c18f805322a217e45f7403983f6068c08580390a4d042e00a8501063e12f4452403986260bbc0d181fb0bd212f45f4810b06ba3dec5f280391fb6023c6404313834607ec00a8501097a26a418981d10b76482226ac1d118c50c4e452831f135207440bd861b1781099e26a8235046203a413342ef83f612a40b781a303f6005418982ee8a4f12f45a542ef834607ec29384bd135207441778ac48a4f0054280c4bd142d05be46b80e902de050a0fdc1fb10ea07ec00a885509af0c6c4ee41fb83f6068c26b83a70a02187454f450196960bcc25c8a59168613e60c883aa89af00541d389fa89ab15d479741fb89aa068c30583a909aa135c79184d709aa22b45c1810d03f5135e26a8015143513560d1910509a9046629080f9021a0462208c5750821135626b84f9063e135444644f99f960e9c59f82bf03f513761b1825e874f0d741d3860d0b661e2a26bc0150346285c504876313f513562db8894897f367c42a89dd18ba1cf2255c8c71f9510961af84248937237c7ea432192920c8442444978b7e4462247cf2319f504662de811889171b747a889f488e711cc8c2447d8efe0bdc3d4447385ee0bd44e442ef8c3a0bba0d6c521035900ce0198a2e88e30054858416388b6058a235c61b0cc111a618d84dc82ef05dc702430d8bf60c3222ac9fb195a2882226c31f062e207a221c355003110e617b88f0885b245434c442993ea0d8c50140cf819e4502212c4bb223d107625d835b04bd1046632913b0afe47d2201c8fd05ee27aa1ffcd8522a2186459743e789c2070a1ecc6191771097e2f4825f0e7a18342d9910884bf1b8412f43d58976362a1e9c69d13e10dee25d837a87a3131c0a143cf8c1639ca1a8c5df0bb21942094c4bd06a10076274801d0252473a1dfca27062e2b5a1ddc5fb05ee247a1d9c82d132a0c7c41743ab88b2130c304914286a7050c942805523f90d4625a8ba8869b273c424432b863e0c5c42b431586560bdc179831486570cac17a89c2862b12f446e4313897a0c4c41b831d10950c4e190831f12950c46218810b885a2d2a06ec10b01b90b7658583771655062e0c580d88563064c0d08130852b03bc609425f9566450212cc43d14d5095e00081e3802a301a0edc61f0bc906260c4890083af0d0c2d1810083ab130c392418983122cc208ac115024200da0d6c60103ea1e4c5d74189852a26120a9c57901860a24154826b07ce16aa0a8c0150416355c8b5414588ae318209bc61b0c3a259205bc27b0359025e441831b1521005604b825f0029025e158801503b6095c05b8001002a1c1427c81511b1e09640a281d7020e06240f18991012e2e9c3a8914b0dc61bd416e81370625025e2bb8096826f04dc1884145816e0054382825902a6062205bc189038e054405b81f90b1e000400a870509f215146ff8d8f0ea219ec0a28bf6816f09642b980150e0a075c08a81210042075405b844c8627224c44d87b911450c465b58b710ace2df216ecaa7155e1ee456142cba2ea1d4212cc2590563453400a4259802a096412fc60704be062212cc151002a1c1412b8d8f000213e40c481c704b10a2e5b086d31801097e12f87bc84b326442c483bf0c6a2fb43f88bf684af04940eb424f97662e242558bde849314cc4ae852117f1077e290811882a305443828014814b006c0ef409789c602940958096814b04ac0524151802a205c00a815103b7000439781b3040a19220b4c13109b1054e0f181db000244f408a8169034a054c516923083bf00bc1b79238834b0c1405b803682a3062400a914d02a200040d241dd95c60d8c57941a5838e06920ebd13d002906967ed84f90bd21d4433d85590fe22caa0c4c3290029054600a914d02a1057e290853e82ab108c34441519fb6000427c80150bd217248a886710b720c0c2fc81d70e5e2b344578323062104d62b9815e825732cc221411b84b2261208cc3631bd2311207cc3631ba502a606b820e812f10f48808b2d196101d64c492750b4d00862958020804f01d4013815080eb41e4744839520f5009e1cd838d1d1500960ee847c80430c1407c808b0755005601081990029008600a802102320004911881509d618ac3c2808b003600ac01383ab0151008600a8075004e025c0108001002e009459a4021862a008204bc01500ea009c04b4021804200cc01a8d2f0ae20ecc1d583bb0492030c8ea40978002150c59a8b2b164a005c2b88529086a0d1c41182cb15f636f43a64075802a01d40138d2f03be000408d8355012d046e0008015004e01d46978b2503be208c57d835f012f2c942f58b2b20a6261c6628635012e17ac2c4825712e5025e82989830b1101d600a8683002a009c03a8155068a208c00080970153414c08d409786a200840198035012d01d600a80a900020ccc09a8075031217d40954189826a005408e87908257093c1b4812b1af2467a08ec5e3104102a60108033006a009c00a85290312025e21a80970c5615d412480c3015204720c4c015068e) (q (ReplayFast.packedGroup 6 0x134c6f740079e66060c08f84e906460274865860d0e7a1c2c0038b2f047e326c1018442800f060c1918195001a001c63e818f048a265c51a400783060c8c08f84e9013a0c9c79990cb0c1a1d0c3298579001a08c413781f30406006492a800701ca15fc0af8b2a864f027427481d9003249543eb91cf04c607c2191c4e9023e17cc79990cb0c1a1cf43a1873b0e161c7432986410e6a2cbc30c85231846326c0e383550aba17ac1aa835d0a5a49ec227856f0572288c24589f6861f183439e870b0fe2143457143058a4e490a0c1d0cb0b16361455a86170305018e03c806285e7071c2ab42a3815e024a0f6c4710651079e39682ea82573ccc007812a8377119c0dd87c10f5e1cb46a3400d8c1600342a54139833e2532097c4bf07764542057c02d003607b2006c0af001a227c2bc84c7006606840cc83e7025e00e413490d90cc63e6c27e8804825f15e400a81e1045208b46a383d1060a04ba006c0af001a227c19e832f065a30342bc819f0362265c2d581390c6e04c439882b1094d06c60cf81970af200e44b581e1023b08a408e400d85e6079c057800d03e608a455d884d21fa2bec1af8b2b0e9a1cf43a186e10ca611b44e0844f06ea06c4398400d815e079c44f801505e643f42bd82e51a8e0c8c151800d109a09a46c2823715f60d7c1e086cf0c761acc3a1830f0e9a2b32006cd470566173c2ee8609121207842d984eb064e0032179c1e7015e070e27381c283cf079c87e82510c1a1cf437082f309ad0f0617284a7045e0a2403992250e620dd41d042f3a1fa094426f8afa84a317e417941e783ce44e405741e7815e00543058039038e076411481e71b0a43f47e541e785ca1c3c6a781e707821fa43158c56815f02bc0cb8251015e13960c7884d18fa08a41ffc70705c90946057819704a10d961af835d15b50cae0c282e4860b17742e784e484a3094400a903f1e6617ac306873d084a137c2a889e084a302bc30585450af2066427486f9047e08a4102820304a209a211fd0cb1e662cbc27d8355094e4092057c0af047e15ec0c881a3002a182c2a28303067a30340cf832d132e16ac2bf813105620ad45d3860d0e7a1d0c370855b14462ee45c7897d11650ad69138ab4856308a46c49250847f02bc01c82290c1607640f08545023b06442bc833d181a067c154832d01b245ec40985d312120c12023c01b008d02be08e860b0a8a15e415a83650656198c1ff82b1015d04ae57d8643047d02be2bc86631e6604ac05781570d260d5481f860d09f61cf458286e10eee2bd21ffc2b1015e10f42bc8c1105c90cae00a811d207e3ccc306873d0dc20caa1b2c08b003600bc043808d250630ba15ac0151e66047481f8039038e076e21281db09be362a0edd03f1f95060e2f5914f236105a63ce847706aa36142aa411d8c1615142bc85a7023a309c21e86631496243429f8597027f0814172411d802a3ccc86585a70c1615143ed85b3027e08ac102820307fe0474031c0a102460d9c031411d8f3a04742e98127006e1f840828183231d049e1b28d2f0772049a08ec79d023a0ad408b9235020904763ce85f3006e076c1b28d2f0772262408e413f802a432c79987db045e01ec03c83ff027e0acc645413f8f3a16b409f85b105ca492c01b81691cfa04122d9c22905ca202c32445ad89ce24e22d3c0151b0a00e40e391131f95164e27086f88b17432c01c81c71e6615f6306873d0e16155a05ac73d0e162bcc05a87f080df45447e582bf00dd09fe799800f0c1a1cf44a38afb04fe2ba22b0c2bb0ea1157e15d85588637183439e870b0fe228dc427831b13ad1566370870b0fe214c451b85c1063e0af4237888e8aaf1fc44408fca823300546c2811915d107162ea85d308ee07141aa919c8aab149c88c404983de06dc024415582aa10d22a8c313150915363a885c302f503e60cb80f88713337c1c445398ba21bea282c5730a0a18dc44b450191b236fa1b1c3631545119e01a8e448627187458942f38a722d5a07cc0f90215059e79b874c8217182c1898c0681f3000407c82f30216068c280410b81f20bcc2fe89dd02ce215207cc1a301f212f453940f98a9a042c0d180f9139229cc51d861d1ac212e48a8863514ce16d4233852e8a9b042c4e488631476297c30e810d0a4914fe2f984e304251156606833d030a067c0988d970a2507ee30d81fa87a7187c0a4432b963a2bec1e987b91615078e2f59141146e27440e8813682170cac08540f981f211540f1453997c21d8c5c544d789ae2b6c1af858a8a57222491e8a9a88ab000407cc45501f2406a22ac9fb01f3428407c852b05e60c7c0d1845514e514ae0d18039038e36042958a168a6f18343a286670fa114ae5108521204514a613291d081f33edc42a4039807203e459243578406351a07cc357065203e213fc5fb04fd03e601c8d8501f113761af825e884b2b6c2128adc89af12ec56d40f980722ba407c803908aa2c72257d0fd074d03e601c835701f201f426b8b0a81f300e42f480f88233005408c84d715d504662f484dd095e278c43d8119160503e62938afb01f22caa293c61b162901f603e894e86af00e41ab8c0689af12d41d3444d93c60bcc52043578072182c189c01506f907ee2908356807307ec194831312aa00e449b831383f60c4c226832905ee135c0fd8329089a) (ReplayFast.packedGroup 6 0x18d40b384bb023227820c1c007030506ae0cc81aa83771c2c3708dfc83570034003812b030743f40b3ca431f96286426e8a0882bf0acc1ab412b838601f404e400d801a04ac799914d207e0054003860d0e7a240c0af81cd1f96323443c415f991a25d2095c817001b003481f91b11b7a2bea08ccaf322ce25d2023c60d0e7a1c2c27d8ccd1445003600688f70bf612d4306800708061cf438588bb0fe1003608c8047001a001c095812f8aee139c2f984cd087a058c7cd8df5034232c420d891d04ed046608c88f7008e001c25a8ea111763f2a08cc00d0c1604ac266893d0406151411881c722263ccc306873d0e1614d41aa81188257432c799860d0e7a001c02380a19d420c12023c00d000e182c08f85b1008e07a447b88bb0806152c1c283771fd5011e0cc90cb000e0b341088f330c1a1cf438580a121963ccc30687430ca6011c4f589e305f214841bb830d0d4e1504141919b1aa1011e0e8897f0a42011a050cfcb0fe21a82023c5eb03a20ae44bf897712f611ac4bc400d800e0034023914d207e00e40e3825b1f95011e0068007207e109452183a6801b001c00684cd09c2011c00a8721024a463423f4047801a001c0cc803909c21334294877908fe116c3f081b5094d003640b8f332196001c306800d0e7a1a8438587f1195a0aec4ef400d8c1a078c39e4007800e0004003832908e23ccc2fa800d0142044c02381c7207e45f46d78af48227138c39a40a1800e0004003832908e2011c0e38303207e183439e870b0a6a059c0ee4047801a25a4003400d800e0004003913d024a0ca408384710255001e00381a3000e065c097800d008e001c01c857b02260cb4197857b0226024c13782690136028448a879f1a8e129c92587af038214141bf8730825f00340238007038e04bc25481f2825f02bc0dd400d800e065c129800d000e057c02380390af609bc0278269122a182c0f2842d060604a4306873d0e16060c00380390c1600340f2857b04de013c134842d025e0aec469412f825e10e425f41839fc2395c7eb87f11151057e0038197008e04a418181c702ce0c6c7e582f7063e20a2023c00702be00340c18169032207940ed857b008e06ac11a8079028208fe30480332286117c01b41ab800e057c00681830322071c0d581f382ce065c7e58dcd1441076e003815f001a060c0ed819704cd076e12881910bd6071c0d5860d0e7a1c2c3f8853508522cdc189836283570cc42548033033e06ac1138143032e352a0d5cd47094e3ee4942920706fe06aa0afc00d000e060c30581e50422094c2f582cd06062e9c269860d20e637bc3a1873f0ca6076c11f82311fe207cc5ff815f04f20a6434d86770ac20be211fc1db001a001c0c181e5038e182c1818ba70c1a1cf438587f117fd076e006800703b615ec0c1860b06062e9c30687430ca61cf439f84d31bde37c46f6823f038e08c4137884d03e609fc0af857f0d3e20c213fc5eb0ea2157c510423f801a001c305830303062e9c0cb860d0e7a156418d41db8306182c5d384d303ca11141b490990a1e20c44c48324830707940c883ab030615ec2738ab7060605a449e84a90c1a1cf43858169127a076c0a0823483b705a449e81c703c214d43ce8355027a34a20c1c19703220eac01c81c7060617ac094860d0e7a1c2c3f8850d0a5504fe32f8fdc81cb0a540a14007800e066400380e507ce149c122813f0bf2060c3a6873d0e1608fa0c1c3d501d904fe293888115e612ec31f40e5879e001c0cc8007001a039445f8f330072071c09f903f03b504fe003800d01ca15e42d7843b0b52164c2cb8c0f027d039600381991e66001c00680e511ee12d4306873d0dc2060c201837704fe42ac1af86f284ff13340b186d6830700e40e3830e81cb3ccc003800d04a6084407283c70af6138c0c18087011a029491c83f5099a0d5421387cd096a3c5c30680dd19a5060e0728f33030640fc8d8873d0e1608fc122c35f15f508fe66288810e55060e0c1819583c2018a0c1c00d000e13340b18a5302d3080c0ec82308233129c34240e5800e00e40ec81e102321334072802f017a032c61b82a108920eba072c039038e001c26684e102d1001e30580071ce5003e63e800f040a0a24172400f8c9205cc38d40078422001c07291390c120034129800f078e028c87e81731a8e0ba48ab86a51bda320c0a080dd189d05ce2ee85cf0d49003e00380e5227243f4128860d0e7a1c2c00785eb0a4e450464682bb1411039630580e51ce5044e54382e481cb001c072802d003600ac0178087011a02f40658c0d1b0a32d4225894f06de12bc1f887c881cb003400380e5022615ec0b98195046a08c4134807903e636240c1857f165617e43c0874c832b081411841839afe34bc3e0803708c20cdc91280d5183905ce6c28e970227001c04e90fc81cb001c04e8039038e43f4128857c813b1c3c0c383aa800f001c045809d244631f413f409d813a3034003409d9e66003407280071e66432c306873d0e1602742bd84e7156d001e00383ce816b0aec50e409d85e600e2007c7f115c6137c5794007813a001c0078f330c1a1cf438586f704fe02d439c8355109a071c3f885310b82044c8be8b2682271afc1dc87e5022605cc588409d800e003c006860b0bd646c404e873c81cb003c305860d0e7a17ac04ecd852282))))) (q (q (q (ReplayFast.packedGroup 6 0x760c8801d09ce011c198809c808f15dc0c88123022e379c3f681a51026080c023807b05ca1e7c0d44047834a080c00a83b31b1e041c024401d802a0ecc0c88de707560072019c013004a379c0038033008e15140b4813d1279011e0c88de70756004427f844501f6151485c40338026003400380331bce041c0e180150766011a019c00d0026048c0568de7000e00ca024c015023e08ba019c01501420ecc00c4013800e0094006803300260124068833d03ca2ad419682b1244d03462738191231e0274196820501a102762bb8997134e0272068c19105ce0fa40cf8102813b15dc4cb80d9118232c2024c0d10af20cf409c819f12d645ea009c0071bce00cc04e84e701b615142c781f9002500ce6f38007001a005430f80490066052400e80ff9b662b62068c0150766379c019801c80930094006809d0b6201240ca81910f5e018c01b879d0173463c08240499bce001c04e84e701b615cc2d88211059a0bfc309864d0d4e466c00a8545070a13fc0088f4b01fe3fcc05c8ebf00f2089c172804920ea40e406882750de207fa05ccd2d20e902766f38445000e03ec0198545002213fc85c402581720092037c12302121f82012c06f004a02740938123000e059c267860702c624f4084c7af0211049e0e187ed0252116c093409d801a001c09b80151f56375c04e801c826f001c006806f004a04dc6f3858f088a15140fc80fb217904de2ba87ed026e253c387875702a904de00a8d851bce0072094c11702461f843f287af1941009601280b99f56001c59a401d8bd600746c785eb22961bd436980b8804b01bc0038137004a04a40b3c58f0a8a07e47018ab4802713fc009402580de04dc2d8802506ce059c3d784cf127a018e0ec8ca0804b16c42738d290bc611743f28063194200920b3c007026e139c6c780db0a8a003400a8dd706aa13fc0088f4b02b717ac88c8dd3057e287a09bc00d006600540038de7088a17ac6eb854509fe363c008801d21723d2c29090c502f60afc512411f838e02c2037c007023e3eac00a806f180a3e2c4dc406f823e0f4c037411f80de001c00681c3002a3a8408f81071bce011e6c780b1038e011c4dc411f800e003403781c3002a047c094c4cf07d2031c49e411f89fe3a842f58d8f002215142c48f4b0c6a03fc3f88b2881ff071c15f804712a102e65a08b49153a222c2b38b4480df379c03740b18bd6162431a87f10382287a037c00d000e0054058928900de028605088b917d626e45b081c7077901be75080198072006403740b1800e003400a80b10067057c22c84c303aa00cc1a940b19d4217ac6c7801d003317ac2c4863500721fc400c835d1315007600e8bde814322e451489b909aa2d8201cc5eb0072374c4d7401983a214b464a89f8801b065c006806d0031027e08f84cf079901b627485f3031e15ec316853902e602e41744019801a01b40ec81e10f3a047c274801924aa1f5c7b081c7227217cc003809f09d200641aa80070df20924388865b06aa2fac6008bbd219a2d8204fc4450a8a1cd407f81f90b1e1ae485e90b31e3243141e58b5c80db4124006913909d217cc00384ff002201b42bc826909d21be46c4832b07fd01b62a2873503f2163c860400d832e003200ecbc916aa2ecc2158506801b0034003801d013e071c00a8a431fb626e4036903c813f001c05089b8803b001c006809f0162178c2ea8015003a042610182ea803b35cc00e879c81633f6c00a8a43038e047c0368d28813f027c05880c70f39027e08f807906ce027a063c203094d02c60508d8f002a40ac08f8d2906aa00e2050c4cf1ec224f410180b106561c1c173404789fe00442a28ff303a228a201cc5eb008d003600a8007007200344dc903d06aa290c09b85eb1ba626c201cc015038e00e48158d8f093900e600a85292079003608f84e9002a001c2f58039095211fc1aa800d1f5640ac6c78046801b001c824913909fe0054008800d13dd00e600a800700723eac6c78a290bd600547d5902b0b1218d482881d10fe201be1ae8b54808f374c8288a1e8073412489c801509fe40ac0088d8f24861bfc0068a25142a35a44fc400d83a215147f94007800e003401c801b005a07ac194847c8073011c0d18038808f011c8828047000e005401c8211059a065c0374047801a001c06383ab0f060054364880709721fea01cc007001a006c016801503de028408487cb09761f2c3c3801b005a07bc043808b033200e4624825d098e1f342fd835f008d04260cc80390386021c26687870116097425a87cc814300540c1800d0f9e031c91180a10e7a04a425981088253031c30685fb02130eac3e640a1800e0282006c00d000200340d181090252059c0ad82f721e1059e003810902ce0ecc0d94109821204a4882411982be050c03c8191047d0426094821102ce001c166806f87663f2c0378a090f4e1e8c4a982f910aa277412f81d303921aa430e83590ada0424292406f9f96046403782bf03ee264a037c11900de264a094c1ab025604a20d5c167000e06aa081c13d0b620b940818205040607f4082911b01b106ae09583b303560ecc08c89a9133604dc25c41c18bd615320d9c4ab04ad06ae50b8a0f13ba187425c4167832e003208cc31d24b500360068007023206cc00a856a8233001c006812b0bd606ac75085270b12) (ReplayFast.packedGroup 6 0x32405e801b005a44dc0a5800f23ba01ba007c7670ede1dcc007835f1b321dec3728635199a1d942ba82a2809308ec02480ad8652181c006808b855a079c51540498c0e00346f38049226a44dc25480ad01162bbc063835f01a2282c50980b19b320ddc2ff80b081a30d7c58c8aff1aba37946cc40c7925a1bf448d408b8c0e44dc2f8833d03220cb40cf80d906a2204c04540ad81a202b40638607226a12a489b8103141e0d7c6cc86e514420ddc2ff8216820744dc585835f1b321b9431a8d5d165503460568de715f502b60638607009244d425491371bce17c4006833d0322065c196819f01b20d4440980ad01a2288c6db800f069903461af81cf10ea36dc5698a991165031e6f391370c0e44d425480c7001a0b34469835f03761b3c3768717123e24ec22883770bfe494c29090c30742124c29e854109e610cc141878e809344dc02440b5896e02d2063c00d123101266f3800d228a12a402480c716fe285c5d480cb839e1962063c8e91226233430e80d0809345142548049018e032c51383bf039e0242068c3170c7d032e8a284a90169031e5c98a0916da031c18b8aa8818f10c42f5850716e501260068943001a012448c40bf94f6170443440b586be323c21886cf198e0e8a058c2170dc902462f58090815b17ac5548b8b14122db415380a18a4211ac5b9409186be02d2045cba917ca003c5bf406f80de21f43da8e4c80df087c10a82231cb5004e88c817b0a42004a031c6a30fe1011e1598062806715cc06283b7086e32c2017c35d0eb232b200cc3e906da11ea006c015000e003400c802f0346065c019860722a601ba019cdb30f8500be00c8015001a1b2460680071b0a06649118afb0faa0d7c02340198122068c00680cb017a0234043802f0036022c2f580331f5644dc303915308960dbc1f88019048231d43e981c705d90246048823b001a0276003881a812300cc89b800d017a032c0198fab08960234043802f003602441b783f1013a02843f186fd0fdd028601287ca813b1f9c4018013014102466f38033801a001c40880150f421f0c30e8091005e00ac00d802d196a253c01987ea81231fd430e82a70ffe17fc0a2400d801a068c003800d04762cd200ec4ad0209003e22884ad1f2d0036006800f003a01be037914509523eac00a819710a2274c048843100e10246433847280df001c00a819701fd00e601c89510632276a01cc31d062e25ba00ec007001a00747d58d8f01a200ce1af85eb1ba618fc25b8bde803b001c007800d002a007489b815f1b1e15145ca863f0952046408380b1038e064411a8079047d0076003800d003a45142548033004a2f8437e863f0c3a2aaa019c00d000e00748a284a9172628cc5bf85eb1ba100762698ba70a8a00746f7863e804b0d7c050401d89a62e9c2a28b9116d62e2404e80c68033001c2f5801d228a12a400c835f004a3314388867b0cbe11b42de8750804b0d7c00a80a1020500662228369002a00640128a0313fe27cc50284311b461b4a012c44506d217ac01280330072374a012c44506d2263c5c3803920a10076222836909a60072007c007002a01bc7d58091001a2be46eb902b004a003c59489ef0a420af48e38ceb15cd00960038015001a02440378fab017e0094372882516510246048835f01590246003806f1f562fac003800d00de3eac0688091180103467d58b94819b13ac05184e501a2429a048c015012228a2056c00d00de3eac05640bf86be2be2037c06f001a091203ec07d017d031e5d384d316fa2dac5c483770862120c85384f7216d01be0639137019a0034037801513a903360639137019a028408e80ed0c3a1bf4555411d974612b4896863f02131b942dd8bc6820b11442ff85868207284c5d189a303a21962050c5eb01421d4437185890c6a14bc2e08fdc81a3101445e83f6819b00342f58b8b1466374a063c00d000e2cc457c80491635009658d8af9018e00943bb8a0c818f0af43dc8b08816b0abc2dd85bd187e14ca056c007172902862dd85bd0d963f7204ec3772346429a048c4b7012233142de813f0e2102462f58419057e0aba03ec7270199011e023913700df2bec03786fd00922ea2037cb19009310c40484047802a2bdc89b8b07095a1ddc37286350cb2331405a40398622368a019c44506d200cc6d18b5f17d100ce2f585890ea218d43718cc5176244b45c34025942a3374503401da39a2e9c07d909080330d7c1ae8b3e80270d7459b400d801a068c00684cd0026066400c893d040604bc0ec80c7045e04ec6814019801a08ec00a80070332375c6c7828a8027003400380130032065426681630f5e24f4031815f0406076411d84e10b1e07e42a28385215a42fc0638d0300de07147d18489176d0066003800d002608ec26684e1002a17ac0cc807d0a8a375c00c8123003a1f843ce877906aa0d2c6c785c52282374c7bd865d0e522d545fe841117f1007601a8265235e01ba00cc4cd09c20054681847f08b6363c1aa91a306da056c7a080791e920e547124013801a001c00c823b099a24f41018013020e005481585450462071c6c780b08033001c006823b002a40ac6c78018802708ec6c784cd09c211fc1aa8015205600e2006c007001a00946f38013024600cc0c8801d0af207940cf813d02760eac00884ff07862ad44b5811d02dd)) (q (ReplayFast.packedGroup 6 0x141a0bed145226a175408381350e461d0427f81210bae0b1c0fa82f1142e39ac258903482e724641788a08826b219419e400d826a04340068741032e2272006d1350bae041c163819708ca1bf4006416f88a2286c3a386311fb904d689a85d7020e0b1c3a08a0f0dfa286a097c6150a8604d2090d1350bae041c16385d10baa1d048a28a6714f227240908a7502de297c086812f10c640cc52c416f8e460fa4539802f14b1048689a85d7020e0b1c8a289c90bde1d0453385d5032e218c086831f14be1c8c1f48a7302420cfc28884f114d905a671b8eb9091a3a9201dc5eb0075059e190831d063e20d20b1c2210205057e0af8e79043a3fe20afc2190ee900c6600800501f200da015c031005624f40b6415b800a0df2089c0f3022504a62fc812881a303441e7410b800a042a0aac0051195054e00282c8829b0a440a94145882e292a09fc00513cd04de37e8b7e826b454c26780e50baa11ea099cdc7071e36c2097cd991bca32b2095cd1922c209a205ec0bd138d04a62ff8bbc824f00144ec41239a5624dc4d681cb1435048652c842f14fd047e002927906790476002840a82370ccc0618569149d030e48180c3044a088c6ab8fde8187046c105820d003e030c0a5411b9d02087c6ab8e54823308246dc41158846303a089c51923c9040e13080dc81a732a4653862c81a3001407c849a819f001407c40cd85e203260028a8080ff01fc14b40c7802a0eb2056c17d005b02b401640bd90c2043452e40338066168205cc005089a2c2205bc7890ed502b61ce839520f9027e17d83de813b00141074097918a025c93691a712a1025e49a926d1355006e00d87df10a502360028332811749c42a181410b2102161718e53073a0e44728406d87b616aa029c087011a0fd2008c01101f204ca023c2970cae0d0a01bc00510dd00ce671885a805b3a2c1c88e8e800f08b41374005800e00144074007806600040028b25032e001a009c4311979003e11c82a8800f001c0078005226e255c5fb400f800e00144ab808b0c0e45148a984a9000a014c5c18b991436258445640078066068c0078005000e004c89c802d14362e0c5a98ac9062e1072009c005164a003c002860b000e13e4009402d806e0014007800702be2a3c30580138752014c2479151170600340fb400f800a001c89b8bf6800f001459281a3000a2c940098007001e00b40d881e4805b001c007833d065a07940c28013060600147d58579132e40342bf802d174e183439e8745012e2eb450d8bef17061b843338197010a25f422a88b2805b0cb409a82b10569004e05b8007800a004c0168007000a02b201bc005032e2c92016c00517ea00145d680071bce0014677802d000a2d4c5ee853717ed00b62588bdc800f001c002801383462c92003c00f000e065c009802d09a600145808b17096215ec0668377163d00b6036800e802700145d6800517ba003c0038005013e15ec0168bef170602745e24007806600140038013174e2fdc5d6800d17060c0c9234013801e004c0028bf517ba2eb45f7807d17e5004e0c88047032a1e7409385b1017200da003c0050c0e454c8a280070952123c009400f800a2c940d1800e816f00147d58bf6815b2eb45fa8b8316a616345f7400f812e02b400280531002003c5f78ac7170502b6095800f097a0c0c306873d000a2c9400785e9000a014c0cb80ce813b13c422985ff228e0ddc376867d22661bdc380835509b5025e0028bdc801f003c045c00517ed012630d8ba0801f003c019c005164900b625b8b64801f003c0168fab03d1004e0298012801f181c8a99137005a3eac8a285f1000a050419e832d126e00cc007806e807717bc467403387120de2016c005228a181c029880122a6001c254801397ba37445fa400f801e4772006c8ad001a286a007c463033900360868b82800f17b42f78a00800b0014007809c800b00b40f6802d0092003c0068007015a031c002913d020e04940098033173e00ec8e680d322d22be201dc57909c614e40454033801e001c016800d009202b406380050026163c0fc8547120200cc1138ec3044a02f2019c58f03f240ec10c80bc802744f409281c7229a17d40898d8f012e004a002c0c7038e02b4016914d0092003c2fa800d000e259c08d80c90242049408a81b9000a448406880330186410c01d9121002610f412c8577052500ce890811b0066165c211841714d600ee27180128067034489080330d6209da019c11b0025001669c827b12ce071c30f80050ae209dc0f88c17016d001608d8547031235ec01d84e30ae600cc491814d02f600142908aca81a72e345fc81df16b103462a3818901790126016832908e200b4194913d020e003c0568007229a04940e38d8f012e012205ec58f0179032689e802c818f0ca40164005a0c241041858fbb0eba034c06a9231000a165405ec1f920ed02b6000802c809317ac0bd87510b8214843718b89049e11ba016c00d001e39cc0d1800f000e28a4024819700590126007800d1ce500b60078007005a363c2f580ff0ea21b8c2c486350092228c2b288928093003c00380ff001a25140e792b1038100b6003800f1b1e003c003802d1baa17ac0e0817b2232041c2e08355117207540088ad908d22f4a016c00f001a001c0e7894480371f7c816400f815a379c0068049015e) (q (ReplayFast.packedGroup 6 0x3604282a500fa17bc028800d034605f200ec1a316fd00360288085054a003400e802f00c50076290835f1b520072042c02f0092451453f407d805e003402491350baa1d043bc84ff029e1a14048844500fa3ae485a8399212d01f603e839b072e3aca03ed093073a3a6a017c615005e150c49b802f228a0bc453a402fa26a175400681a30c2a065c02885d10e82451404a807d010a027c5d787110cbe0bc45338d99005d027e178895e810b0bc4539407d810a01f204ac33d0bce06140a6833a810b17bc2a182a500df148448f893308d624a2017c02f14be1a1452c400d856e185489a85d10e8200342a182952346065c0158143186611d42f381e900de1694091808480df44d42e8800d0c2a150c14a802b0286065c15b8c3308ea090a006c00d00c701245fa400d809245140068a7f001a0adc89a85d10c2a45142a1829500c60cf42bc812b00fa01bc0308467023101f62a188e280c718548a28543052a003415b81e9026a01bc471400d86aa0adc30a82f1001a150c14a81970056050c61984750c2a150c89a85d10bce207402885f10426298c076400d80a214841aa8049001a018c29987130cda19ac56b406380920bc44a181c703a226dc89a85d100c61dc42bd827c80c744d42ea914506d2099431c813b01de464c23c86d91055012630a80a100c601f40d18741234602a4028800d226a17540248ba906ee12b45bf809508ea0a541158120809301f4050835500a244d42ea8741096212dc5b68f61113a0c7c0248182812b04ec23c406380fa02a415280a106aa01440068741032e025425884b7113a2db418f8bad0286148403181d110d211d44cd830907b1025605480a10346065c3a09135001a014415282f10ba24514452893301ca0c7c5ee814300c6074423a81c713521dc41328638805b0b4c016407d826e068c05480a106aa0adc028874100fa0bc4499891f0862191c381851280fb065c02891350ba21d042f8802b028630cc23a809f048618541149145078a166402891350ba617443a0833d0c720a3413280950ee20fb412e89a9133601f44da409fa3460d542cc862d02e603d404f417387c6111207ac2d71f2238dc1bb853b072603d45d6402b8056495209bc0a90142003430a8295027608ac79482d71e41038616a82d720fe18cc80f40a98e82451453380a106aa014453a85210a5e1c4432d81a314e612c432340a180a244d42ea8741228a02845338a75015229cc3bc86fd14bd02a60178a590dfa1a1452f40a1a26a175407082a50bde01440068741228a02845d6852101522db425b835f1e6a14ba054c6851ec22d0c024889d063e1b4a050c599086212c41bb80a1213e02a481782d71f3102861bb84b10a1649d42a98445211644a434290a5014213c41af8bc482433c9416b8f1c81c30adc89a805101c217543a08091034603965d4813717b903862cc8051226a174c30a8741228a048407085850b0205cc3ab838501ca050a0b9c0e102e6037c1e2819d02f206548268f9105aa009c4328229031e3fa20cec37703462ea20bcc3c5020238c473882d5004e21941148e511cf609540d1844502f226a20cac3c507360e548228f8305aa009c43282291fc6063e15586c682e70b5c29d8f911c620e6c7c140df85b6037c1cd8395202104863a08989076a040420b81a30895038607081212152426c1c78ebc8243048484783951d3d04861c6839b1d55038693a80a901c20b5c7c68fa1072e3e72072c1970346302c5f28755086902a61c28387006a02a2048c13b08f5014689a85d503460394090800d0ba21d048a2818f24e202445da8bef17c226c45ff84b10862144c37f8c8f17162ad46a184ff00a2425a048c31d04a62ed45f78be102e6074425880911a861a145c5418f927604848a282f114f103960728355024200348a2818f02e62fba0c7c121063a26c20b9c173199a26c20b9c17303a226c20b9c7130cda0b041528a7881cb068c5f091350ba2068c0729271031e1d040b9800d17fe10c47a184b11769063e22283e10ee105ce072835502420adc00691350ba2451409d8173156a099431c81c7031e14d45f7418f8e2619b43358acc83130c7c7bd417383120802072c121056e44d42e885f102e603940c4836b0ee21a942bd83eb1866356c1374189832e302a0b9c615052a152489a85d10bce059e23a8142825f29e4178893a82430004510400d824244d42eb8107058e00345104121824200340cb88af021a2e2a090c107025e003408391350bae0b1c51091350baa041c8c9800d115e17bc08391350baa0034391874100a20fa418f8be117fe2d5c5e5842f0c361442006c121226a175c08382c70c2a1d04006817302ce150c0c4891105e227f20c4c167020e04ba0b3c74102e6003489a85d7020e0b1c30a85d516da464c23c83e908f618ac02483550a924a7411680e904de059c0c1c0ed175905ce006810702e644d42eb82c70baa1d041bb8a090e4611ec50b84ff1cd6468c25890a482e700340908107226a17542f782a5034605cc1f4817d96fe02860508b8282e7068c006817302fa2dfa0b9c10702e61d0489a85d50242185423d91a3028608ac1168377057e3f4c16b8f5482fb2e0c0178b3e82e7003409091350bae041c1638173226a175c08382c70baa1c8c1f4817d1266234c48789290bde0af40978943085e) (ReplayFast.packedGroup 6 0x1a460f80310c4e16ac03480c3199634940888399197d030e03480310c4e16ac4c48c1f19960e4c66140698062189c2d580691312046c09080c30be217cc2fa81231896311c09a8c3a8247189c2d589890be217cc2fa81230726376c6ef813589a61234095c1a30171048e00285f10be6189c6e18dbf1ace05fc269824d03260684693828f041e055c01a86bc8243366c6d083931871046e01886270b5601a44c485f10be60d540eb84d303460242034c11b024201a40bf8ddf0732312a090cd6d073230c2034c5f30c4e18a40188d250eae16ac08883ef0be2046c8e68645006a12040348c43187a0f240288b5280d30e646ef8dcf080e02740348d32823700c431385ab1a4a191401a81110902368461c8d631b5a10040bf80691a460276147809c818718a42e385f10be61734254851f09422e9a030d17f01ce30c202fc5f10be60cd42408ba680630184018805f0be21aba02fc5f100be151465d405f824217c4018805f0186046c2a78de2823717c42a78cba818717c4061405f8be2017c061c54f189d017e2f880310236153c6f180c300bd012631385f5036a0122090ca7d046901362f885f5009a2c8a08dc0310be2153c17e40f58ac6092a062c0f30f49017e68985f10c4e17d413780c4806300c42f880f50a8a017a072c28d1851017e6278d131bda017c07241199ec635f2087c18d067103d62f885f301e613d428e844b09a6104c69240e58be60e6c1ca8d9b1ace0da41f28221078e040c63840d38be6441487b405f882618a431380e5021e4a54240805f066a034a026c1d113dd00fe01f8c39009a3092024c88703d100c60e384270062012461c811906ea104c07a85f10be617d45928afb0a6a1c4432d865f073e12b419a922d02a504662f885450265012602480618be2151462740498be60da42fa8049053a094c01385f1078e0f9406e8545190501260308ce0807701842f986270bea07a423386d106e20f940244031823217d40f485f1000a009c73980d1119224d42a7803b006104662f98091067a001408c81b50c6504662f88545046503d60d18de081df17cc04840e5873636c201fc041007e33fa061cb630185037e04b8d0c819f0b5452640118be20042066c5f1130903260cc80c798160802062c0d1012d030e1cc8db0818330a461d853b18a502de2f983990726366c04c83470402326205ac859021a26f2058c4e30149004e2788012815320fc3bb401d9b72007204ac17f0129019e25b863e80c7018c033406580c60192034c06300d1025603188fe811b018c8b84075876a163c20b81bd0d1101ce53884b114c9009e039800502a202c417a80a9145202a403a8a17004e01cc10880050142133c06187410962278a03ac0270152133403a8094804f02a40138a27016a02c405482f51452282400684d1011a286a05ac0a913e101ce01382110a9201ca046c0b5142d01d600689f080e702c403982d704323dd2039c07500e6258a03ac0750162001419980b680eb067c1088e6902ba49ca013c0750002009a016d18d03a9009e01380b105ea2cd2013c0750192175c01386150c42009c03a800502a2258a013c075004e031c0648b250ba2032c03a85f5000a054413b836506d2057a013c0c90c1e01d400282110bae181408d80cb01620544893802702ba03148d480c1070e2ae438a848515d612dc57f402780ea03242eb9127000a054430782110c0a046c3c885d1019602c40468207070e00b401387ab069100b6013836907c200b2013c0df05a6009a016c02d05f503265928b2b226a1324585807501962bec05887470c62366203ac0a913e201d405880a90422152c00691370142134450b8a21141e05bc504407581520844002807510ca0cf44f84075842201d42bc80c880eb02c405482f500ea08440f280c983d249ca03ac9ef13d61eb40fa89e300ea1eca054c2f7015102c60588211000a0324000810b166a131426880cb14ce297c256811a8193084400289c901a202a2058c0050192182c05489c9000a032453980cb14be12dc53c8a75226e0d7c0588a668193084406480cd00020342066cb2500a20322065c78d22a502a606680a905e2001489b80a114ea297c0658a6681530bc40028a4e8143133c006409f9fde0afc7a340958422034404a82f11451025610880d1019101be0378929000a29b404a82f1142102560008b1480df2f145e58b1500de2f4c0069137099e2e8437e8b7280df0054508800520a900ee04a823312c600ec7348d59206e401469e8d41027a3cb4696864d0c260c0415f82bd059624da01dc0050466258c471823312c6025400081a3059e00ec4a287ad00de24da04ac0010466258c0f281a3000a0c5417785f9128618343a286670862144a048c2451649021620a818a8107000400c406380c61f62040c005078901f6268800c80c700043e387a70102020c3774051819e042a00cc05103aa130c615913908b2018c02a80ef0032069c1a28187093d018e261814280a304940ad40498d9a09ba017c061003100761b4836f00b6066a006c001001a1d045078615003a00042a1800d11a60074000800d00a244d42e891451392286c1bb81ad032e02544a9401d800201440068741141e0ddc00e81a3142e10c42588e6b09fe429493a90b4803b0004513800d8e8200bc0248bbb00fa003425684b10039)))) (q (q (ReplayFast.packedGroup 6 0x47c014400b8016068c085800b0332002c2f885f50be6068c57d803b000639cc03d8079000a171c2e6801102da0b446198141094602e42568ca31b7e333c05e848d05aa37ac05d8d908023002c2f981a315f603bc00181410276004201dc5f30c4e02c40cc8c370ec1002e00580318282000a012c0050be232fc0678d828017001400185c70be217cc2e6803100f6002c5d391c7067a2b3c05d84a08017000c018807b000a00940288b25159e002a012c003006201ec2f985f10bea00ec043800b027e2c9457d803f20560092005c003067a269405d813b001637ac6518ccf084202642468dbe807f000c01880790be217cc2fa80ef1b4e0da41b78b6301460f946df8c0b194602641bb8c008077000c018807b0c4e31ec01f803b04dd00fe6b880030be217d401f8d0d04c2254415f813b194500fe001803ba3ae37b2018c027000617c42f986270bea013c95280d104de480406f401d800617cc94b40038006010400e803b072a0e6c1ce8031007e10f46dd40038082007401d80030062146431380448083007401d84a90062171c2f885f30c4e17345d384a3008201162d581112565010600e84a9028600742e384a90be617c45d385cd0006128c20a85f5238e065c60583828077307c01d801d0062189c2d58c4307220e5c61d8111187100ee00e84a9000a000c31485f10be6189c28c8113174e471c52d80a50dd20cf416b80e4803b000c018803b188e011461d801d18720e2c1a08c4f1886105428a85a307f2307c01380ef067a04f40c080c518320a34616804b01ee30a406081ae803b00ec60f85f306d200ec6238045187601ac61880310c4e0104024801d07ca016c3a485ab18860dbc030805900c609d41398c29010230b2031cc25187a0ff41088c31000600c42cc85cb0c4e01941408c2d098205c408a863d00c630d2032c211000600c42cc862704a62aec134808d02ea201202cc5f300b60dbc018862706d20f942d58041042218a4052816d000617d414e82290136028c1318c29017630cc6168c350d1e306200ec0490076010410885f306d20f1c6238045187630c401885990b9617c431385f5182a00742d58c5320260f5c13c84d3187a10d462d8481184a36e414e8229006a09ac614917b11aa234200ecc150be60da41e38c310062166431486270b460fd41a38db9003a309462d827504e630a407a8c2c809300ec62740418be2152c627403b800600ec20f8041008a140c6d34045800600c4313849900b214544c485aa808300ec00185f10be60e6402480411ae2126428a84d28083000c01d8399009200c4022843d00b237b42d18df304f201042cc85f10a96084403240598be217cc24c84d28093000c01886270b56376c24c8988808b044c001403b800600ec01f8399071e044c6dd403f8be60da40018113024100ee01d803f071e359c0188133073236ec2d18dcb04f21664013838f1ace0104032403f808a04cc2f986270c52029400180310be204846b18d9b0a2a110407185a309a636d42408279081a32fc4ce8ce5010a00fc1088221043633fc6918287009100fe6b180310b4636d413c859900b200fc03240599ac600c42d18db504f2038c00185990be617d403b8c6f00b2023c12980a3053603f434d8c970c9634b2047c05902d501de3148627011e34c41fb403b878e17cc2fa80771b7e359c04883e518e200ec06e825304c21b04680403b9ace0844110803b1a0102466b380e30be6189c31480a5000600c42d58091198602541fa805b06de00d404e8d27043633f46c380eb017502562f985f109a6120405b8dba8123145c001407780060e4c03b85170be60e4c03b83c70be2134c0488d6d199602546e783470e9236e463b81631a0d02561c980310c4e16ac09685f30c52029400183a507ea016c1b7803522fe173c2f8854b013a08446998d4719fa363434a819f01750246874800280ef000c01885c70b9a376c21e84a309fd01a629d8c00808b14041cd92ae8023369c64b84ad0669000e0228069006216642e385cd002212042508d25082601dc0018041004e131c1fc80ef067a067c0c880c5027a0364138828d00ca32dc68d8c911a9205fc90b89590d0101960718380800700c403480450b8e173400884a11a4a01dc20984810122358c0718027000a32fc0bf824d1a4604646da8279081e02540018064812301a400890ef1a4901de20985f31aea009c33a83c700ee36b45b183451b7231fc0818d0e80ef009c6ba80e30b32010403b8df70c9e168c31e8dfb04f20a7a008c04500d200c400880911bd649d46e185f10be6134c1c7843d06d236b2048c011008a01a41ca8dc31a6a0e6c6d64011808a01a4061801101220e5466140919a6a0e6c65f40118186011403480310be217cc0088ccf0122134c1c7843d06d232fa061c04500d200c40bf8011090e12340488d711b7e09341d88d36812317c42f984d3084e17c42f985f5087a068c093816515f5004604885f10bea001400880b88123068c2f885f5017101162e385f10be617d42e68c4b183e011462384a1090e04ac5d3404580d201142f885f30a3a134a022cc4b00d2349426384130902307c0bf85f307f204f434b8c19078e485c334866f244246040228c39012203cc013833d0322031406c8c2d051a0b7c6144045986217cc5b183451b7230540228c2480d3) (ReplayFast.packedGroup 6 0x22da011c7771b3a0d7c413402186be167a00ec01d0002286a00ec00f003a00847d5808a8043000401388d2803b003c000807d142e007400f80010032282200fc00f086200342548070803b0004513401ba26e003a00cc0a1001d005671882d51d1500465858afb05ba12b48994001800200540054007801e185400784e70c56032c00c80070a8644d42ea801100360db423a846706c2050a003c549001e006489a85d5003611d427484e70c56050c074800680330064007800d1649006600784e1001a139c06584e91d42379c037861b001217ac8a5801d223221a407685c10032229c2348acc803b003c0658009001a0d7458589df147a07ec571401b80121de423b8cb90d0a007400f800f0c2a006c074822d1055007e007927108890076007800d0015006e007800d05b2040200bd135001d00464958017002211ea00bc92b00aa059a008c05d00ae20aa007c0170346001400d8025001e01bc00e845700ca0ddc00480590022148402f801b07e604a401e85830e66194c37685410922125416b8068803b003c00480488037010c007c01700da007c0078ac50076007415b806300be006a00fc0170346011400883170c3a019c020401d832e005a00dc067002100664df8bb4801f068c00b4009837e00642618023004244e400d81bf08b2002400e8029022e00b4342801f088a18ac19e8b9b0276067c0c2800f0fca04041bf879e805b006c0148355020e06fc00080252272071c00885350e2619b40318496805306fc00080252272006c0e3801103aa0d5402f80372231007600084c300361164233801d005e075200ec01b0002119c05781bf004200242a78025098644e400887e1037206dc09d804706aa0dcc00e857b0062136403a807e804706fc0d180188043006c010801502c204940164021837e006c0e38011007201942908fdb02f5006e7a780790346006a00ec0371ef5006e0df801d0036018421384e7004215ec02991391e9e009400880a701b62a3c022835500a210c40188189009900867a78079003a006c0df81a30052018200ecf4f00f23d3c00e81bf001200a200dc1bf0106006c0df801108b2008c2739139009e016c03584c3014e24ac1aa802b07ae0f8c7bd804b006210dc010868880d7013c011801b000a029c1eb806a809f008c89c81bf09ce006c0088005014e036c1aa83d707c6013c004844100722b3c7bd80310fda10d40c88130809f068c025c0a706aa139c06d81bf00222adc54780770051008e00d804f088a00760df801d0022012c011404f834601e200dc01b09ce1fe40df80a706aa44e406d8011009e15ec0498a8f00ef014401880631ef501462bd8093048e1fb413683dd0981013e00d84e70ff200a60df80a706aa008e008803900be44640148010803706fc89c804f03aa007c08381250c5601bc30d80510036008a028d139037e0064137819f05c1008e008802306ba01da011c02303820142027c1bf010644e402781bf00c500de18f8036809f06fc1aa801100de186c0274079837e056a03bc01100ca03b4684802980520092025c35d009501ce0398fc1073a390a039c391072a391a036c001004900a60e8802880d7051c0a44059808a13c4024404f81da019201fcb0b05ba2bec6828b24807b0a9c152803e804701440e88058803b002400c401780d6056a004c1a3007a15e419e8185000a002416285aa80130cf40c28197002e30342bc86db001200740a6899709d9005e00281a30af2005c011854b0b5d008e00b8197067a01bc3cb91631a9a111c55a8307232e32140278022802f0cf42bc8017201a002400e8ab50f2e146a00bc191033e065c0088c0d0afe04c40188017027208dc025835d0e3d00460088bf680d700441614069802201ca032c011180100e600880388037004400d4063802203fa030c01101f5017e0088d8e80b700446eb40598022262a028c01113f1013600888b4809700445b0404980222ef2022c01117d501060088b94807f004451c403b80222a9a01bc011117100c60088c04805300444dc4025945200460028010803f130c32a4003800643d200ec0030c590046008810a802f000c273857b067a084c3568797181e0022008c01101f23f92008c00101f2286a005c0271205000e008800b000617cc31380170b56007c00e805505a229f46e383911bc5007e00b801100060e5c07781a30276017c64f401d8016189c00b85ab0be217d46d08db51ac6007c2cd81a30239005e0028011000617c42f980f1002e00742098029238e03bc57d84bb0076064c65f802501b2293416b828d1a4500a69498010802f004425485c70be217cc2e68017005210fc0774017800603c4008800b0be217cc313805506d20dbc6978017044e12942d48c6918020dec70040178006457c2f98369002e004400580030be217cc68a8d011a2629f4115901319ea441403440298016000c2f885f51b3636c400f81a31ce608ac69180370a7636d200fc0110006017c09d8c96802f0014008800b000617cc313805506d20dbc62f8d2f04de034c0d18017009a0332008c0311bda29f400580311be635c413c8ccf0006189c2cc85a90b5601b40788d0d002208441158d371aaa01e4534869b240631ec62f8da701de02248db40118006013c0a58c13003e189c13785f10bea001401380d11ce605544708935012e)) (q (ReplayFast.packedGroup 5 0xe0238027000e013c0c9800f0baa174423b8009000e142402480030d85013e0208027003e0024029804700023784883802100aa4294037804f0079015600f80090726017401e805902d204ec116806f009e027a013c01b00a600140238001070e009401384271bc206640c9803d00260ddc01a805506be0e7c367805b8e6e01ba02acdc108a227144b0885c806b3e4416a82d720fe02ac80f4027804a00140298387006a01747c880e10002011c0028025004201740298387004e066402a80130276016a02ec3770079016e0258f3e804f29fc2188b7f14c2009c5374059942e10c450e40558002050c063810080a7014c02a8481095a004c01681930a12012202bc0e71cf5015601e80090032008c25b801280a7011c6f08019007a011c6f0800f0ba2175407980b3047a12b4009800308ed0146256801280070f8c0014035806a0e0c0284045808a00041c28c0b028501463ca8045007d013e27880228023004c1af802e801b0034008403f801a00fa026c00d05b9012e00680b4801f313400740498996003a023d271001d01163a0800e8087132400740418c2a003a01ec00d161500ee00689f0807300345234037801a293a018c00d166500be0068b248053133c0074021801a003c01084c900522c2a010c00d005e37740008b2b13e22c940108b0b06ee427c8d1801f048a4242010c00d00122bec1af8021057a02fa017c00f001a00bc00484c515f612dc011402f805e00340078b0b095a2bec00384b1072a0ddc2448b19189a175423c813b1c6900be007800d161612b457d801f000a00b42658f8f149e003400282d705aa407483e828d021d00b625880228053003c00684a9099e2bec592835f0eee1b9431d90c3004b0034595400b801a002a011c00d1639007e003800923460d3a00ecd5f001d0066262800e80272bec006c00f0032068c0098b7f001a12a400f84310a261bfc00e802d063e2e0c5199242803f00640148b930027003c0069137034612a4011802f003e00941af8bdd002601ba00fc1a31752007c5d640258eee0094372402f83462f8400f8bee804b18ec31a8cc5218610c45ee4023801e003409e8141005244dc00280230422065c00e84a9004a22dc53f8bff17ea2eec18f82a50c020d7c290840908a216742c3867903a2037460d402d8032065c44a4029801e00140458022804f0d7c0544023801e44dc013891f004e006448c8029004e065c011800f0dbe1bac372865308a200b430182cd004e007400684a9025e0ddc24982d71a7624da014c00f004e00a2016c027000a238a011c00f003a00342548022805301f44994025832e007400c8b93021a) (q (ReplayFast.packedGroup 3 0x6640208007003200f4028801300061e5c004835f06b6003c11585690071003e0018007008a040421b8b52801306640048007003200f4028801300061e5c83d8f3b00023e2416a804a8013000400380c9003204ec0cc8045007d001e004804d003e001c004800307f6003c0108427073a0054002803d0f2e00b400e8199028a175423c8477005604ec0ac80ad1c623aac039828500ae05da00ac041001e00841ce801f00060b343cb871504560052010c00f0082007c004800301ae011c01084f5004e0b343cb87150456083c00a839b007a00cc01682d5086e09947c14027800a00da007c01f000603540028035006d) (ReplayFast.packedGroup 2 0x140018001008600f2000c0030952000401b8025007600bc15285210052004c228835f08da042408240038016001400180070021000e00180470012008c21880308013002400180070026008c289805b0dfd00260038051003600f2001c0170bee0064001800700120d541b484e3086e147c277800c8013)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33900 : (runProg 6 (evenMask 217) (s33900,get4 s33900 0) p33900).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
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
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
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
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4378 := (m.poolC true [28, 37] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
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
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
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
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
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
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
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
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5947 := (m.poolC false [51] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6009 := (m.poolC false [3, 39] [57] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6383 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6425 := (m.poolC false [18, 36] [57] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6427 := (m.poolC false [18, 36] [60] 0 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6441 := (m.poolC false [18, 51] [57] 0 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6443 := (m.poolC false [18, 51] [60] 0 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6615 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6709 := (m.poolC false [51, 54] [57] 0 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h32 h36 h46 h52 h54 h63 h64 h75 h76 h80 h88 h93 h94 h100 h109 h114 h115 h127 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u16 := (R u80 Z758 80)
  have u92 := (R u28 Z1394 28)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have good : Claims4 f s33900 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R (R Z4646 u63 63) u109 109) u127 127),(R Z7584 u88 88),(R u1 Z4 1)⟩,⟨Z943,(R Z5376 u114 114),Z943,Z943⟩,⟨(R u7 Z1986 7),(R (R (R Z5868 u63 63) u115 115) u127 127),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z3033 57),(R Z6710 u52 52),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4986 u32 32) u115 115),Z7779,(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1146 7),(R (R Z5508 u63 63) u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2189,Z6092,Z2189,Z2189⟩,⟨Z3495,(R Z6835 u88 88),Z3495,Z3495⟩⟩,⟨⟨(R u65 Z430 65),(R Z5125 u32 32),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R u28 (R Z1420 u12 12) 28) u32 32),(R (R Z5619 u32 32) u114 114),(R (R u28 (R Z1420 u12 12) 28) u32 32),(R (R u28 (R Z1420 u12 12) 28) u32 32)⟩,⟨(R Z2449 u109 109),Z6374,(R Z2449 u109 109),(R Z2449 u109 109)⟩,⟨Z3760,(R Z6987 u88 88),Z3760,Z3760⟩⟩,⟨⟨(R u7 Z725 7),(R Z5243 u32 32),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1813 u100 100),(R Z5777 u114 114),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2826,(R Z6532 u88 88),Z2826,Z2826⟩,⟨Z4192,(R (R Z7263 u52 52) u75 75),Z4192,Z4192⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z4908 u32 32),Z7615,(R u65 Z23 65)⟩,⟨Z982,(R (R (R Z5411 u63 63) u115 115) u127 127),Z982,Z982⟩,⟨(R u71 Z2022 71),(R Z5964 u75 75),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R u62 (R (R Z3194 u46 46) u54 54) 62) u64 64),Z6741,(R (R u62 (R (R Z3194 u46 46) u54 54) 62) u64 64),(R (R u62 (R (R Z3194 u46 46) u54 54) 62) u64 64)⟩⟩,⟨⟨Z292,(R Z5036 u114 114),Z7824,Z292⟩,⟨(R Z1208 u32 32),(R Z5544 u93 93),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R Z2238 u75 75),Z6152,(R Z2238 u75 75),(R Z2238 u75 75)⟩,⟨Z3566,Z6863,Z3566,Z3566⟩⟩,⟨⟨(R u76 Z480 76),(R (R Z5166 u109 109) u114 114),(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R u62 Z1520 62),(R (R Z5640 u32 32) u114 114),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u57 Z2509 57),Z6416,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3806,(R Z7049 u75 75),Z3806,Z3806⟩⟩,⟨⟨(R u80 (R u76 Z802 76) 80),(R Z5292 u114 114),(R u80 (R u76 Z802 76) 80),(R u80 (R u76 Z802 76) 80)⟩,⟨(R (R u36 Z1842 36) u52 52),(R (R (R Z5795 u63 63) u109 109) u127 127),(R (R u36 Z1842 36) u52 52),(R (R u36 Z1842 36) u52 52)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z6610,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩,⟨Z4308,(R Z7289 u75 75),Z4308,Z4308⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4937,(R (R Z7641 u52 52) u88 88),(R u1 Z39 1)⟩,⟨Z1047,(R Z5434 u32 32),Z1047,Z1047⟩,⟨Z2072,Z6009,Z2072,Z2072⟩,⟨Z3335,(R Z6768 u88 88),Z3335,Z3335⟩⟩,⟨⟨(R u71 Z320 71),(R Z5068 u115 115),(R Z7852 u52 52),(R u71 Z320 71)⟩,⟨Z1313,(R (R Z5566 u93 93) u114 114),Z1313,Z1313⟩,⟨Z2271,(R Z6204 u75 75),Z2271,Z2271⟩,⟨Z3613,Z6882,Z3613,Z3613⟩⟩,⟨⟨(R u80 (R u76 Z590 76) 80),Z5190,(R u80 (R u76 Z590 76) 80),(R u80 (R u76 Z590 76) 80)⟩,⟨(R u1 Z1663 1),Z5723,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2637 u52 52),(R Z6443 u52 52),(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3861,(R Z7156 u52 52),Z3861,Z3861⟩⟩,⟨⟨(R u65 Z854 65),(R Z5319 u109 109),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1921 u109 109),(R (R (R Z5822 u63 63) u109 109) u127 127),(R Z1921 u109 109),(R Z1921 u109 109)⟩,⟨(R u57 Z2945 57),Z6639,(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨(R Z4414 u93 93),Z7378,(R Z4414 u93 93),(R Z4414 u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4964,(R (R Z7703 u52 52) u88 88),(R u65 Z71 65)⟩,⟨Z1088,Z5474,Z1088,Z1088⟩,⟨(R u121 Z2125 121),Z6040,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3388,Z6812,Z3388,Z3388⟩⟩,⟨⟨(R u7 Z338 7),Z5100,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1378,(R (R Z5602 u32 32) u114 114),Z1378,Z1378⟩,⟨(R u126 Z2386 126),(R Z6252 u88 88),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3708,Z6900,Z3708,Z3708⟩⟩,⟨⟨Z658,(R (R Z5222 u32 32) u93 93),Z658,Z658⟩,⟨(R u36 Z1728 36),(R (R Z5752 u63 63) u127 127),(R u36 Z1728 36),(R u36 Z1728 36)⟩,⟨Z2758,(R Z6500 u88 88),Z2758,Z2758⟩,⟨Z4116,(R Z7223 u75 75),Z4116,Z4116⟩⟩,⟨⟨Z902,(R Z5342 u32 32),Z902,Z902⟩,⟨Z1961,(R (R (R Z5846 u63 63) u115 115) u127 127),Z1961,Z1961⟩,⟨(R u121 Z2962 121),Z6680,(R u121 Z2962 121),(R u121 Z2962 121)⟩,⟨Z4554,(R (R Z7520 u52 52) u88 88),Z4554,Z4554⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R Z4674 u114 114) u115 115),Z7599,(R u1 Z10 1)⟩,⟨(R Z966 u115 115),(R (R Z5381 u63 63) u127 127),(R Z966 u115 115),(R Z966 u115 115)⟩,⟨(R u7 Z1993 7),Z5878,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z3060 121),Z6715,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5007 u115 115),Z7798,(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1169 71),(R (R Z5514 u32 32) u93 93),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2198,(R Z6104 u75 75),Z2198,Z2198⟩,⟨Z3503,Z6848,Z3503,Z3503⟩⟩,⟨⟨Z447,(R Z5142 u114 114),Z447,Z447⟩,⟨Z1459,(R Z5623 u32 32),Z1459,Z1459⟩,⟨(R (R Z2453 u109 109) u127 127),Z6383,(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,⟨Z3775,Z7013,Z3775,Z3775⟩⟩,⟨⟨(R u71 Z745 71),Z5264,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1817 u115 115),(R Z5781 u115 115),(R Z1817 u115 115),(R Z1817 u115 115)⟩,⟨(R Z2850 u63 63),Z6576,(R Z2850 u63 63),(R Z2850 u63 63)⟩,⟨(R Z4221 u109 109),(R Z7268 u75 75),(R Z4221 u109 109),(R Z4221 u109 109)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4916 u115 115),Z7620,(R u65 Z27 65)⟩,⟨Z1000,(R (R Z5417 u63 63) u127 127),Z1000,Z1000⟩,⟨Z2033,Z5978,Z2033,Z2033⟩,⟨(R u126 Z3205 126),(R Z6751 u75 75),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z296,(R Z5044 u114 114),Z7829,Z296⟩,⟨(R u57 Z1248 57),(R (R (R Z5550 u63 63) u93 93) u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2242,(R Z6164 u52 52),Z2242,Z2242⟩,⟨Z3582,(R Z6867 u52 52),Z3582,Z3582⟩⟩,⟨⟨Z484,(R (R (R Z5171 u63 63) u109 109) u127 127),Z484,Z484⟩,⟨(R (R Z1578 u32 32) u63 63),(R (R Z5645 u32 32) u115 115),(R (R Z1578 u32 32) u63 63),(R (R Z1578 u32 32) u63 63)⟩,⟨(R u121 Z2550 121),Z6424,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3827,Z7103,Z3827,Z3827⟩⟩,⟨⟨Z811,(R (R Z5297 u63 63) u127 127),Z811,Z811⟩,⟨Z1885,(R (R Z5801 u63 63) u127 127),Z1885,Z1885⟩,⟨(R (R Z2926 u88 88) u128 128),Z6615,(R (R Z2926 u88 88) u128 128),(R (R Z2926 u88 88) u128 128)⟩,⟨(R (R Z4312 u63 63) u127 127),Z7325,(R (R Z4312 u63 63) u127 127),(R (R Z4312 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4943,Z7667,(R u1 Z43 1)⟩,⟨(R Z1070 u93 93),(R (R Z5438 u32 32) u115 115),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R Z2079 u100 100),Z6016,(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨Z3352,Z6775,Z3352,Z3352⟩⟩,⟨⟨(R u71 Z325 71),(R Z5075 u32 32),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1339 u94 94),(R (R (R (R Z5576 u63 63) u93 93) u114 114) u127 127),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u76 Z2278 76),(R Z6212 u75 75),(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3647,Z6887,Z3647,Z3647⟩⟩,⟨⟨Z615,Z5199,Z615,Z615⟩,⟨(R u65 Z1694 65),Z5736,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R (R Z2715 u100 100) u114 114) u115 115),(R Z6450 u88 88),(R (R (R Z2715 u100 100) u114 114) u115 115),(R (R (R Z2715 u100 100) u114 114) u115 115)⟩,⟨Z3868,(R Z7168 u52 52),Z3868,Z3868⟩⟩,⟨⟨Z871,(R (R Z5326 u63 63) u127 127),Z871,Z871⟩,⟨Z1925,(R (R Z5830 u109 109) u115 115),Z1925,Z1925⟩,⟨(R u121 Z2950 121),(R Z6648 u52 52),(R u121 Z2950 121),(R u121 Z2950 121)⟩,⟨(R Z4428 u32 32),(R Z7390 u52 52),(R Z4428 u32 32),(R Z4428 u32 32)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4972 u93 93),(R Z7713 u88 88),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1124 u88 88) u94 94),(R (R Z5483 u109 109) u115 115),(R (R Z1124 u88 88) u94 94),(R (R Z1124 u88 88) u94 94)⟩,⟨Z2145,Z6056,Z2145,Z2145⟩,⟨Z3424,(R Z6816 u52 52),Z3424,Z3424⟩⟩,⟨⟨(R u71 Z361 71),(R Z5108 u93 93),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1390 u75 75) u92 92),(R (R (R Z5607 u32 32) u63 63) u127 127),(R (R Z1390 u75 75) u92 92),(R (R Z1390 u75 75) u92 92)⟩,⟨(R u126 Z2393 126),Z6268,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3715,Z6926,Z3715,Z3715⟩⟩,⟨⟨(R u80 Z679 80),(R (R Z5229 u93 93) u114 114),(R u80 Z679 80),(R u80 Z679 80)⟩,⟨(R (R Z1759 u100 100) u114 114),Z5758,(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,⟨Z2767,(R Z6508 u88 88),Z2767,Z2767⟩,⟨Z4130,(R Z7232 u75 75),Z4130,Z4130⟩⟩,⟨⟨(R Z912 u114 114),(R (R Z5346 u32 32) u114 114),(R Z912 u114 114),(R Z912 u114 114)⟩,⟨Z1966,(R (R Z5851 u63 63) u127 127),Z1966,Z1966⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6688,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,⟨Z4582,Z7548,Z4582,Z4582⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4704 u115 115),Z7605,(R u1 Z15 1)⟩,⟨Z970,(R (R (R Z5396 u63 63) u109 109) u127 127),Z970,Z970⟩,⟨(R u71 Z2007 71),Z5942,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R Z3119 u92 92) u128 128),Z6724,(R (R Z3119 u92 92) u128 128),(R (R Z3119 u92 92) u128 128)⟩⟩,⟨⟨Z267,Z5018,Z7808,Z267⟩,⟨(R u71 Z1175 71),(R (R Z5519 u32 32) u93 93),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2210,(R Z6126 u88 88),Z2210,Z2210⟩,⟨Z3519,Z6852,Z3519,Z3519⟩⟩,⟨⟨(R Z462 u12 12),Z5148,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1470,(R (R (R Z5627 u32 32) u109 109) u115 115),Z1470,Z1470⟩,⟨(R (R (R Z2478 u16 16) u46 46) u64 64),Z6392,(R (R (R Z2478 u16 16) u46 46) u64 64),(R (R (R Z2478 u16 16) u46 46) u64 64)⟩,⟨Z3782,Z7023,Z3782,Z3782⟩⟩,⟨⟨(R u80 (R u76 Z790 76) 80),Z5275,(R u80 (R u76 Z790 76) 80),(R u80 (R u76 Z790 76) 80)⟩,⟨(R u36 Z1823 36),Z5786,(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨(R (R Z2873 u115 115) u127 127),Z6586,(R (R Z2873 u115 115) u127 127),(R (R Z2873 u115 115) u127 127)⟩,⟨(R (R Z4250 u63 63) u127 127),(R Z7274 u75 75),(R (R Z4250 u63 63) u127 127),(R (R Z4250 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4924 u32 32),Z7624,(R u65 Z31 65)⟩,⟨(R (R Z1018 u88 88) u92 92),(R (R Z5423 u93 93) u109 109),(R (R Z1018 u88 88) u92 92),(R (R Z1018 u88 88) u92 92)⟩,⟨(R u36 Z2047 36),(R Z5986 u88 88),(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨Z3318,(R Z6757 u75 75),Z3318,Z3318⟩⟩,⟨⟨(R u7 Z304 7),Z5052,Z7836,(R u7 Z304 7)⟩,⟨(R u121 Z1271 121),(R (R (R Z5558 u63 63) u93 93) u127 127),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u36 Z2247 36),(R Z6182 u75 75),(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨Z3589,Z6874,Z3589,Z3589⟩⟩,⟨⟨(R Z514 u12 12),Z5176,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R Z1600 u93 93),(R Z5650 u32 32),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R (R Z2582 u52 52) u54 54),Z6428,(R (R Z2582 u52 52) u54 54),(R (R Z2582 u52 52) u54 54)⟩,⟨Z3833,Z7112,Z3833,Z3833⟩⟩,⟨⟨(R u1 Z827 1),(R (R (R Z5306 u63 63) u115 115) u127 127),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1895,(R Z5808 u115 115),Z1895,Z1895⟩,⟨(R u57 Z2933 57),(R Z6622 u52 52),(R u57 Z2933 57),(R u57 Z2933 57)⟩,⟨(R Z4338 u109 109),Z7337,(R Z4338 u109 109),(R Z4338 u109 109)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4949,Z7673,(R u65 Z63 65)⟩,⟨(R Z1075 u93 93),Z5454,(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨(R u57 Z2086 57),(R Z6024 u52 52),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3372,Z6799,Z3372,Z3372⟩⟩,⟨⟨(R u71 Z329 71),Z5086,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u28 Z1344 28),(R Z5582 u93 93),(R u28 Z1344 28),(R u28 Z1344 28)⟩,⟨(R u76 Z2287 76),(R Z6220 u75 75),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3656,Z6892,Z3656,Z3656⟩⟩,⟨⟨Z623,Z5206,Z623,Z623⟩,⟨(R u65 Z1701 65),(R Z5741 u114 114),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2719,Z6468,Z2719,Z2719⟩,⟨Z3876,(R Z7182 u75 75),Z3876,Z3876⟩⟩,⟨⟨Z882,(R (R Z5332 u93 93) u109 109),Z882,Z882⟩,⟨(R (R Z1945 u46 46) u54 54),(R (R (R Z5836 u63 63) u109 109) u127 127),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u121 Z2954 121),Z6656,(R u121 Z2954 121),(R u121 Z2954 121)⟩,⟨(R (R Z4448 u32 32) u114 114),Z7493,(R (R Z4448 u32 32) u114 114),(R (R Z4448 u32 32) u114 114)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4976 u93 93),(R Z7727 u88 88),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1129,Z5492,Z1129,Z1129⟩,⟨(R Z2161 u46 46),Z6074,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3441,Z6822,Z3441,Z3441⟩⟩,⟨⟨(R u71 Z367 71),(R (R (R Z5114 u63 63) u93 93) u127 127),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u28 Z1396 28),(R (R Z5611 u32 32) u114 114),(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨Z2402,(R Z6288 u52 52),Z2402,Z2402⟩,⟨Z3721,Z6965,Z3721,Z3721⟩⟩,⟨⟨(R u80 Z693 80),(R (R (R Z5234 u63 63) u93 93) u127 127),(R u80 Z693 80),(R u80 Z693 80)⟩,⟨(R Z1763 u114 114),(R Z5766 u109 109),(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R u126 Z2800 126),(R Z6518 u88 88),(R u126 Z2800 126),(R u126 Z2800 126)⟩,⟨Z4154,(R (R Z7243 u75 75) u88 88),Z4154,Z4154⟩⟩,⟨⟨(R Z916 u114 114),(R (R (R Z5351 u32 32) u63 63) u127 127),(R Z916 u114 114),(R Z916 u114 114)⟩,⟨Z1972,(R Z5858 u114 114),Z1972,Z1972⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6696 u52 52),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,⟨(R Z4603 u115 115),(R Z7562 u52 52),(R Z4603 u115 115),(R Z4603 u115 115)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4730 u63 63) u127 127),Z7609,(R u65 Z19 65)⟩,⟨(R u28 Z975 28),(R Z5406 u114 114),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R u71 Z2016 71),Z5958,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6730,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z271,Z5026,(R Z7813 u52 52),Z271⟩,⟨(R Z1204 u32 32),(R (R Z5536 u93 93) u114 114),(R Z1204 u32 32),(R Z1204 u32 32)⟩,⟨Z2220,Z6142,Z2220,Z2220⟩,⟨Z3546,Z6859,Z3546,Z3546⟩⟩,⟨⟨Z472,(R (R Z5156 u63 63) u127 127),Z472,Z472⟩,⟨(R u62 Z1509 62),(R (R Z5633 u32 32) u115 115),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u80 Z2489 80),Z6404,(R u80 Z2489 80),(R u80 Z2489 80)⟩,⟨Z3789,(R Z7036 u52 52),Z3789,Z3789⟩⟩,⟨⟨(R u80 (R u76 Z797 76) 80),Z5281,(R u80 (R u76 Z797 76) 80),(R u80 (R u76 Z797 76) 80)⟩,⟨(R u36 Z1831 36),(R (R Z5790 u109 109) u114 114),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨Z2878,Z6600,Z2878,Z2878⟩,⟨(R Z4263 u32 32),(R Z7283 u75 75),(R Z4263 u32 32),(R Z4263 u32 32)⟩⟩⟩,⟨⟨⟨Z35,(R Z4931 u114 114),(R Z7630 u52 52),Z35⟩,⟨Z1032,(R Z5429 u93 93),Z1032,Z1032⟩,⟨Z2059,Z5998,Z2059,Z2059⟩,⟨Z3322,(R Z6761 u75 75),Z3322,Z3322⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z5056 u63 63) u127 127),(R Z7846 u52 52),(R u7 Z315 7)⟩,⟨(R u28 Z1290 28),(R (R Z5562 u93 93) u109 109),(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨Z2254,(R (R Z6192 u75 75) u88 88),Z2254,Z2254⟩,⟨Z3608,Z6878,Z3608,Z3608⟩⟩,⟨⟨Z519,(R Z5185 u115 115),Z519,Z519⟩,⟨(R Z1604 u127 127),Z5713,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2631,Z6436,Z2631,Z2631⟩,⟨Z3854,Z7147,Z3854,Z3854⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z5312 u63 63) u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1903,(R (R Z5813 u63 63) u127 127),Z1903,Z1903⟩,⟨(R u57 Z2941 57),Z6632,(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨(R (R Z4369 u32 32) u93 93),(R Z7350 u88 88),(R (R Z4369 u32 32) u93 93),(R (R Z4369 u32 32) u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4953 u32 32),(R Z7680 u52 52),(R u65 Z67 65)⟩,⟨Z1079,(R (R Z5463 u63 63) u127 127),Z1079,Z1079⟩,⟨(R u121 Z2112 121),Z6030,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3382,Z6806,Z3382,Z3382⟩⟩,⟨⟨(R u71 Z333 71),Z5092,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u28 Z1351 28),(R (R (R Z5586 u63 63) u93 93) u127 127),(R u28 Z1351 28),(R u28 Z1351 28)⟩,⟨Z2313,(R Z6232 u75 75),Z2313,Z2313⟩,⟨Z3675,Z6896,Z3675,Z3675⟩⟩,⟨⟨(R (R Z650 u93 93) u109 109),(R Z5214 u109 109),(R (R Z650 u93 93) u109 109),(R (R Z650 u93 93) u109 109)⟩,⟨Z1720,Z5748,Z1720,Z1720⟩,⟨(R Z2740 u54 54),Z6484,(R Z2740 u54 54),(R Z2740 u54 54)⟩,⟨Z3881,(R Z7219 u75 75),Z3881,Z3881⟩⟩,⟨⟨Z891,(R Z5337 u93 93),Z891,Z891⟩,⟨Z1952,(R Z5840 u114 114),Z1952,Z1952⟩,⟨(R u121 Z2958 121),Z6672,(R u121 Z2958 121),(R u121 Z2958 121)⟩,⟨(R (R (R Z4467 u32 32) u63 63) u127 127),Z7506,(R (R (R Z4467 u32 32) u63 63) u127 127),(R (R (R Z4467 u32 32) u63 63) u127 127)⟩⟩⟩,⟨⟨⟨(R u76 Z181 76),(R Z4981 u32 32),Z7769,(R u76 Z181 76)⟩,⟨(R u7 Z1139 7),(R (R (R Z5502 u63 63) u115 115) u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2185,Z6084,Z2185,Z2185⟩,⟨Z3454,(R Z6831 u88 88),Z3454,Z3454⟩⟩,⟨⟨(R u1 Z392 1),(R Z5120 u32 32),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R u28 (R Z1415 u12 12) 28) u32 32),(R Z5615 u32 32),(R (R u28 (R Z1415 u12 12) 28) u32 32),(R (R u28 (R Z1415 u12 12) 28) u32 32)⟩,⟨(R Z2427 u63 63),Z6356,(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3754,Z6974,Z3754,Z3754⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z5239 u32 32) u109 109),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1776,Z5770,Z1776,Z1776⟩,⟨(R u126 Z2813 126),(R (R Z6526 u52 52) u88 88),(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨(R Z4171 u115 115),(R Z7258 u75 75),(R Z4171 u115 115),(R Z4171 u115 115)⟩⟩,⟨⟨Z935,Z5371,Z935,Z935⟩,⟨Z1976,(R Z5864 u115 115),Z1976,Z1976⟩,⟨(R u57 Z3020 57),(R Z6704 u52 52),(R u57 Z3020 57),(R u57 Z3020 57)⟩,⟨(R (R Z4619 u63 63) u127 127),(R Z7580 u88 88),(R (R Z4619 u63 63) u127 127),(R (R Z4619 u63 63) u127 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4656 u115 115),(R Z7585 u88 88),(R u1 Z5 1)⟩,⟨Z945,(R Z5377 u115 115),Z945,Z945⟩,⟨(R u7 Z1987 7),(R (R Z5870 u63 63) u127 127),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z3034 57),(R Z6712 u52 52),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4989 u32 32),Z7787,(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1148 7),(R (R Z5510 u32 32) u93 93),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2193,(R Z6094 u52 52),Z2193,Z2193⟩,⟨Z3498,(R Z6836 u88 88),Z3498,Z3498⟩⟩,⟨⟨(R u65 Z431 65),(R (R (R Z5126 u32 32) u63 63) u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1449,(R (R Z5620 u32 32) u115 115),Z1449,Z1449⟩,⟨(R (R Z2450 u109 109) u127 127),Z6376,(R (R Z2450 u109 109) u127 127),(R (R Z2450 u109 109) u127 127)⟩,⟨Z3761,(R Z6988 u88 88),Z3761,Z3761⟩⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R Z5244 u32 32),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨(R (R Z1814 u100 100) u115 115),(R (R (R Z5778 u63 63) u114 114) u127 127),(R (R Z1814 u100 100) u115 115),(R (R Z1814 u100 100) u115 115)⟩,⟨Z2828,Z6570,Z2828,Z2828⟩,⟨(R Z4197 u93 93),(R Z7265 u75 75),(R Z4197 u93 93),(R Z4197 u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z4912,(R Z7616 u52 52),(R u65 Z24 65)⟩,⟨(R u28 Z984 28),(R (R Z5414 u63 63) u127 127),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R u71 Z2023 71),Z5968,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 Z3197 126),Z6743,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z293,Z5040,(R Z7825 u52 52),Z293⟩,⟨Z1235,(R (R Z5546 u93 93) u115 115),Z1235,Z1235⟩,⟨(R Z2239 u75 75),Z6154,(R Z2239 u75 75),(R Z2239 u75 75)⟩,⟨Z3568,Z6864,Z3568,Z3568⟩⟩,⟨⟨(R u76 Z481 76),(R (R Z5167 u109 109) u115 115),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1553,(R (R Z5641 u32 32) u114 114),Z1553,Z1553⟩,⟨(R u57 Z2512 57),Z6418,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3823,Z7062,Z3823,Z3823⟩⟩,⟨⟨(R u80 (R u76 Z803 76) 80),(R Z5293 u115 115),(R u80 (R u76 Z803 76) 80),(R u80 (R u76 Z803 76) 80)⟩,⟨(R (R u36 Z1844 36) u52 52),(R Z5797 u115 115),(R (R u36 Z1844 36) u52 52),(R (R u36 Z1844 36) u52 52)⟩,⟨Z2910,Z6611,Z2910,Z2910⟩,⟨(R (R Z4309 u63 63) u127 127),(R (R Z7292 u52 52) u75 75),(R (R Z4309 u63 63) u127 127),(R (R Z4309 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4938 u93 93),Z7654,(R u1 Z40 1)⟩,⟨Z1049,(R (R Z5435 u32 32) u109 109),Z1049,Z1049⟩,⟨Z2076,Z6010,Z2076,Z2076⟩,⟨Z3337,Z6772,Z3337,Z3337⟩⟩,⟨⟨(R u71 Z321 71),Z5069,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1322,(R Z5570 u93 93),Z1322,Z1322⟩,⟨(R u76 Z2272 76),(R Z6206 u75 75),(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨Z3620,(R Z6883 u52 52),Z3620,Z3620⟩⟩,⟨⟨(R (R u76 (R Z596 u75 75) 76) u92 92),(R (R Z5191 u63 63) u127 127),(R (R u76 (R Z596 u75 75) 76) u92 92),(R (R u76 (R Z596 u75 75) 76) u92 92)⟩,⟨(R u1 Z1672 1),(R (R Z5724 u63 63) u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2710,(R Z6444 u52 52),Z2710,Z2710⟩,⟨Z3862,Z7163,Z3862,Z3862⟩⟩,⟨⟨(R u65 Z856 65),Z5320,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1922 u109 109),(R (R Z5826 u109 109) u114 114),(R Z1922 u109 109),(R Z1922 u109 109)⟩,⟨(R u57 Z2946 57),Z6642,(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨(R Z4416 u93 93),Z7379,(R Z4416 u93 93),(R Z4416 u93 93)⟩⟩⟩,⟨⟨⟨Z87,(R (R Z4965 u63 63) u127 127),(R Z7705 u88 88),Z87⟩,⟨Z1108,(R Z5475 u114 114),Z1108,Z1108⟩,⟨(R Z2131 u109 109),Z6047,(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨Z3413,Z6813,Z3413,Z3413⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z5101 u63 63) u127 127),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1385,(R (R Z5603 u32 32) u115 115),Z1385,Z1385⟩,⟨(R u126 Z2388 126),Z6260,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3710,(R Z6911 u75 75),Z3710,Z3710⟩⟩,⟨⟨Z660,(R Z5224 u93 93),Z660,Z660⟩,⟨Z1729,Z5754,Z1729,Z1729⟩,⟨Z2761,(R Z6502 u88 88),Z2761,Z2761⟩,⟨(R (R Z4118 u63 63) u127 127),(R Z7224 u75 75),(R (R Z4118 u63 63) u127 127),(R (R Z4118 u63 63) u127 127)⟩⟩,⟨⟨Z904,(R Z5343 u32 32),Z904,Z904⟩,⟨Z1962,Z5848,Z1962,Z1962⟩,⟨(R u121 Z2963 121),(R Z6682 u52 52),(R u121 Z2963 121),(R u121 Z2963 121)⟩,⟨Z4564,Z7539,Z4564,Z4564⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4686 u114 114),Z7601,(R u1 Z12 1)⟩,⟨(R Z967 u115 115),Z5383,(R Z967 u115 115),(R Z967 u115 115)⟩,⟨(R u7 Z1995 7),Z5890,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3071,Z6718,Z3071,Z3071⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z5010,Z7799,(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1171 71),(R (R (R Z5515 u32 32) u93 93) u114 114),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2202,Z6108,Z2202,Z2202⟩,⟨Z3505,Z6849,Z3505,Z3505⟩⟩,⟨⟨Z458,Z5145,Z458,Z458⟩,⟨Z1461,(R (R (R Z5624 u32 32) u63 63) u127 127),Z1461,Z1461⟩,⟨Z2454,Z6384,Z2454,Z2454⟩,⟨Z3776,Z7017,Z3776,Z3776⟩⟩,⟨⟨(R u71 Z746 71),Z5266,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u36 Z1819 36),(R (R (R Z5782 u63 63) u115 115) u127 127),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨Z2854,Z6580,Z2854,Z2854⟩,⟨(R Z4222 u109 109),(R Z7269 u75 75),(R Z4222 u109 109),(R Z4222 u109 109)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4919,(R Z7621 u52 52),(R u65 Z28 65)⟩,⟨Z1006,(R (R Z5418 u32 32) u93 93),Z1006,Z1006⟩,⟨(R u36 Z2041 36),Z5980,(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨(R u126 Z3207 126),(R Z6752 u75 75),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z297,(R Z5045 u114 114),(R Z7830 u52 52),Z297⟩,⟨(R u57 Z1251 57),(R Z5552 u93 93),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2243,Z6168,Z2243,Z2243⟩,⟨Z3583,Z6868,Z3583,Z3583⟩⟩,⟨⟨Z485,(R Z5172 u114 114),Z485,Z485⟩,⟨(R Z1579 u63 63),(R (R (R (R Z5646 u32 32) u63 63) u115 115) u127 127),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u121 Z2551 121),Z6425,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3828,Z7104,Z3828,Z3828⟩⟩,⟨⟨(R u1 Z814 1),(R Z5301 u114 114),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1888,(R Z5805 u114 114),Z1888,Z1888⟩,⟨(R (R Z2928 u88 88) u128 128),Z6616,(R (R Z2928 u88 88) u128 128),(R (R Z2928 u88 88) u128 128)⟩,⟨(R Z4314 u93 93),Z7326,(R Z4314 u93 93),(R Z4314 u93 93)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4945,Z7668,(R u1 Z44 1)⟩,⟨Z1072,(R Z5440 u32 32),Z1072,Z1072⟩,⟨(R Z2081 u100 100),Z6018,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨Z3353,Z6778,Z3353,Z3353⟩⟩,⟨⟨(R u71 Z326 71),Z5078,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R Z1340 u92 92) u94 94),(R (R Z5579 u93 93) u115 115),(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨Z2280,(R Z6214 u75 75),Z2280,Z2280⟩,⟨Z3649,Z6888,Z3649,Z3649⟩⟩,⟨⟨Z618,Z5201,Z618,Z618⟩,⟨(R u65 Z1695 65),(R (R Z5737 u63 63) u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R (R Z2716 u100 100) u114 114) u115 115),(R Z6452 u88 88),(R (R (R Z2716 u100 100) u114 114) u115 115),(R (R (R Z2716 u100 100) u114 114) u115 115)⟩,⟨Z3873,(R Z7170 u52 52),Z3873,Z3873⟩⟩,⟨⟨Z875,(R (R Z5327 u32 32) u93 93),Z875,Z875⟩,⟨Z1928,(R (R (R (R Z5831 u63 63) u109 109) u115 115) u127 127),Z1928,Z1928⟩,⟨(R u121 Z2951 121),Z6650,(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨(R Z4432 u32 32),Z7392,(R Z4432 u32 32),(R Z4432 u32 32)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4973 u93 93) u114 114),(R Z7714 u88 88),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z1126 u88 88) u94 94),(R Z5484 u109 109),(R (R Z1126 u88 88) u94 94),(R (R Z1126 u88 88) u94 94)⟩,⟨Z2151,(R Z6060 u88 88),Z2151,Z2151⟩,⟨Z3425,Z6817,Z3425,Z3425⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R (R Z5109 u93 93) u114 114),(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨(R (R Z1391 u75 75) u92 92),(R Z5608 u32 32),(R (R Z1391 u75 75) u92 92),(R (R Z1391 u75 75) u92 92)⟩,⟨(R u126 Z2394 126),Z6272,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3716,Z6927,Z3716,Z3716⟩⟩,⟨⟨(R u80 Z680 80),(R (R Z5230 u93 93) u115 115),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨(R Z1760 u100 100),Z5759,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2769,(R Z6512 u88 88),Z2769,Z2769⟩,⟨(R Z4134 u93 93),(R Z7234 u75 75),(R Z4134 u93 93),(R Z4134 u93 93)⟩⟩,⟨⟨(R Z913 u114 114),(R (R Z5347 u32 32) u115 115),(R Z913 u114 114),(R Z913 u114 114)⟩,⟨Z1968,(R (R Z5852 u63 63) u127 127),Z1968,Z1968⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6690,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,⟨Z4584,(R Z7550 u52 52),Z4584,Z4584⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z4706 u63 63) u115 115) u127 127),Z7606,(R u1 Z16 1)⟩,⟨Z971,(R Z5398 u115 115),Z971,Z971⟩,⟨(R u71 Z2010 71),(R Z5947 u52 52),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R Z3120 u92 92) u128 128),Z6725,(R (R Z3120 u92 92) u128 128),(R (R Z3120 u92 92) u128 128)⟩⟩,⟨⟨Z268,Z5019,Z7809,Z268⟩,⟨(R Z1177 u88 88),(R (R (R (R Z5520 u32 32) u63 63) u93 93) u127 127),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2213,(R Z6128 u88 88),Z2213,Z2213⟩,⟨Z3521,Z6856,Z3521,Z3521⟩⟩,⟨⟨(R u76 Z467 76),Z5150,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1471,(R (R Z5630 u32 32) u109 109),Z1471,Z1471⟩,⟨(R (R (R Z2480 u16 16) u46 46) u64 64),(R Z6394 u52 52),(R (R (R Z2480 u16 16) u46 46) u64 64),(R (R (R Z2480 u16 16) u46 46) u64 64)⟩,⟨Z3783,Z7027,Z3783,Z3783⟩⟩,⟨⟨(R u80 (R u76 Z791 76) 80),(R (R Z5276 u63 63) u127 127),(R u80 (R u76 Z791 76) 80),(R u80 (R u76 Z791 76) 80)⟩,⟨(R u36 Z1825 36),(R (R Z5787 u63 63) u127 127),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R Z2875 u127 127),Z6588,(R Z2875 u127 127),(R Z2875 u127 127)⟩,⟨(R (R Z4252 u63 63) u127 127),(R Z7275 u75 75),(R (R Z4252 u63 63) u127 127),(R (R Z4252 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4926,(R Z7625 u52 52),(R u65 Z32 65)⟩,⟨(R (R Z1021 u88 88) u92 92),(R Z5424 u93 93),(R (R Z1021 u88 88) u92 92),(R (R Z1021 u88 88) u92 92)⟩,⟨(R u36 Z2048 36),(R Z5988 u88 88),(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨Z3319,(R Z6758 u75 75),Z3319,Z3319⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z5053 u63 63) u127 127),(R Z7842 u52 52),(R u7 Z305 7)⟩,⟨(R u121 Z1276 121),(R (R Z5559 u93 93) u109 109),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2248,(R Z6184 u75 75),Z2248,Z2248⟩,⟨Z3591,Z6875,Z3591,Z3591⟩⟩,⟨⟨(R Z515 u12 12),(R (R Z5177 u63 63) u127 127),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R (R Z1601 u93 93) u127 127),(R (R (R Z5651 u32 32) u63 63) u127 127),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R Z2585 u54 54),Z6430,(R Z2585 u54 54),(R Z2585 u54 54)⟩,⟨Z3835,(R Z7122 u88 88),Z3835,Z3835⟩⟩,⟨⟨(R u1 Z830 1),Z5308,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1897,(R Z5809 u115 115),Z1897,Z1897⟩,⟨(R u57 Z2938 57),(R Z6624 u52 52),(R u57 Z2938 57),(R u57 Z2938 57)⟩,⟨Z4342,Z7339,Z4342,Z4342⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4950,Z7675,(R u65 Z64 65)⟩,⟨Z1076,Z5455,Z1076,Z1076⟩,⟨(R u57 Z2089 57),Z6026,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3373,Z6801,Z3373,Z3373⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z5087 u63 63) u127 127),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u28 Z1346 28),(R (R (R Z5583 u63 63) u93 93) u127 127),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨(R Z2289 u100 100),(R Z6224 u75 75),(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨Z3658,Z6893,Z3658,Z3658⟩⟩,⟨⟨Z625,(R (R Z5207 u63 63) u127 127),Z625,Z625⟩,⟨Z1706,(R (R (R Z5742 u63 63) u114 114) u127 127),Z1706,Z1706⟩,⟨Z2731,Z6472,Z2731,Z2731⟩,⟨Z3877,(R Z7207 u75 75),Z3877,Z3877⟩⟩,⟨⟨Z883,(R Z5333 u93 93),Z883,Z883⟩,⟨(R (R Z1948 u46 46) u54 54),(R (R (R Z5837 u63 63) u109 109) u127 127),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u121 Z2955 121),Z6660,(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨(R Z4462 u32 32),Z7494,(R Z4462 u32 32),(R Z4462 u32 32)⟩⟩⟩,⟨⟨⟨Z141,(R Z4977 u93 93),(R (R Z7728 u52 52) u88 88),Z141⟩,⟨(R u7 Z1132 7),(R (R Z5493 u63 63) u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2162 u46 46),Z6076,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨Z3443,Z6823,Z3443,Z3443⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),(R Z5116 u32 32),(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨(R u28 Z1398 28),(R (R Z5612 u32 32) u115 115),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2408,Z6292,Z2408,Z2408⟩,⟨Z3722,Z6966,Z3722,Z3722⟩⟩,⟨⟨(R Z703 u94 94),(R Z5236 u32 32),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R (R Z1764 u100 100) u114 114),(R (R (R Z5767 u63 63) u109 109) u127 127),(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,⟨(R u126 Z2806 126),(R Z6520 u88 88),(R u126 Z2806 126),(R u126 Z2806 126)⟩,⟨Z4156,(R (R Z7244 u75 75) u88 88),Z4156,Z4156⟩⟩,⟨⟨Z917,Z5363,Z917,Z917⟩,⟨Z1973,(R (R (R Z5859 u63 63) u114 114) u127 127),Z1973,Z1973⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6698,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,⟨Z4614,(R Z7564 u52 52),Z4614,Z4614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4732 u63 63) u127 127),(R Z7610 u52 52),(R u65 Z20 65)⟩,⟨Z976,(R (R (R Z5407 u63 63) u114 114) u127 127),Z976,Z976⟩,⟨(R u71 Z2018 71),Z5959,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z6731 u75 75),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z289,Z5027,Z7814,Z289⟩,⟨Z1205,(R (R Z5537 u93 93) u115 115),Z1205,Z1205⟩,⟨Z2223,Z6144,Z2223,Z2223⟩,⟨Z3547,Z6860,Z3547,Z3547⟩⟩,⟨⟨Z476,Z5158,Z476,Z476⟩,⟨(R u62 Z1510 62),(R Z5636 u32 32),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u80 Z2495 80),(R Z6406 u88 88),(R u80 Z2495 80),(R u80 Z2495 80)⟩,⟨Z3801,(R Z7040 u75 75),Z3801,Z3801⟩⟩,⟨⟨(R u80 Z798 80),(R (R Z5284 u63 63) u127 127),(R u80 Z798 80),(R u80 Z798 80)⟩,⟨(R u36 Z1833 36),(R Z5792 u109 109),(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨Z2888,Z6602,Z2888,Z2888⟩,⟨(R Z4264 u32 32),(R Z7284 u75 75),(R Z4264 u32 32),(R Z4264 u32 32)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4932 u115 115),(R Z7632 u52 52),(R u1 Z36 1)⟩,⟨Z1038,(R (R (R Z5430 u63 63) u93 93) u127 127),Z1038,Z1038⟩,⟨Z2064,Z6002,Z2064,Z2064⟩,⟨Z3325,(R Z6763 u75 75),Z3325,Z3325⟩⟩,⟨⟨(R u7 Z317 7),(R Z5060 u32 32),Z7847,(R u7 Z317 7)⟩,⟨(R u28 Z1299 28),(R (R Z5563 u93 93) u109 109),(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨(R u36 Z2256 36),(R Z6198 u75 75),(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨Z3609,(R Z6879 u52 52),Z3609,Z3609⟩⟩,⟨⟨(R u80 (R u76 Z583 76) 80),(R (R (R Z5186 u63 63) u115 115) u127 127),(R u80 (R u76 Z583 76) 80),(R u80 (R u76 Z583 76) 80)⟩,⟨(R (R Z1605 u93 93) u127 127),Z5714,(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨Z2632,Z6440,Z2632,Z2632⟩,⟨Z3858,Z7148,Z3858,Z3858⟩⟩,⟨⟨(R u65 Z849 65),(R Z5313 u93 93),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1909,(R (R Z5815 u63 63) u127 127),Z1909,Z1909⟩,⟨(R u57 Z2942 57),Z6634,(R u57 Z2942 57),(R u57 Z2942 57)⟩,⟨(R Z4378 u93 93),(R (R Z7351 u52 52) u88 88),(R Z4378 u93 93),(R Z4378 u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4957,Z7682,(R u65 Z68 65)⟩,⟨Z1081,Z5466,Z1081,Z1081⟩,⟨(R u121 Z2117 121),Z6031,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3384,(R Z6807 u88 88),Z3384,Z3384⟩⟩,⟨⟨Z334,(R Z5094 u109 109),Z334,Z334⟩,⟨Z1352,(R Z5598 u32 32),Z1352,Z1352⟩,⟨(R Z2316 u46 46),Z6240,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3677,Z6897,Z3677,Z3677⟩⟩,⟨⟨(R (R Z651 u93 93) u109 109),(R Z5217 u115 115),(R (R Z651 u93 93) u109 109),(R (R Z651 u93 93) u109 109)⟩,⟨(R u36 Z1723 36),(R (R Z5749 u63 63) u127 127),(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R Z2741 u54 54),(R Z6488 u52 52),(R Z2741 u54 54),(R Z2741 u54 54)⟩,⟨Z4050,(R Z7220 u75 75),Z4050,Z4050⟩⟩,⟨⟨Z892,(R Z5338 u93 93),Z892,Z892⟩,⟨Z1954,(R Z5841 u114 114),Z1954,Z1954⟩,⟨(R u121 Z2959 121),Z6674,(R u121 Z2959 121),(R u121 Z2959 121)⟩,⟨(R (R (R Z4468 u32 32) u63 63) u127 127),Z7508,(R (R (R Z4468 u32 32) u63 63) u127 127),(R (R (R Z4468 u32 32) u63 63) u127 127)⟩⟩⟩,⟨⟨⟨(R u76 Z184 76),(R Z4982 u32 32),Z7772,(R u76 Z184 76)⟩,⟨(R u7 Z1141 7),Z5503,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2186,Z6086,Z2186,Z2186⟩,⟨Z3458,(R Z6832 u88 88),Z3458,Z3458⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z5121 u32 32) u114 114),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R u28 (R Z1417 u12 12) 28) u32 32),(R (R (R Z5616 u32 32) u63 63) u127 127),(R (R u28 (R Z1417 u12 12) 28) u32 32),(R (R u28 (R Z1417 u12 12) 28) u32 32)⟩,⟨Z2432,(R Z6360 u88 88),Z2432,Z2432⟩,⟨Z3756,Z6976,Z3756,Z3756⟩⟩,⟨⟨(R u7 Z720 7),(R Z5240 u32 32),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1782,Z5771,Z1782,Z1782⟩,⟨(R u126 Z2818 126),(R (R Z6527 u52 52) u88 88),(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z4176,(R Z7259 u75 75),Z4176,Z4176⟩⟩,⟨⟨Z938,(R (R Z5372 u63 63) u127 127),Z938,Z938⟩,⟨Z1977,(R (R (R Z5865 u63 63) u115 115) u127 127),Z1977,Z1977⟩,⟨(R u57 Z3021 57),Z6706,(R u57 Z3021 57),(R u57 Z3021 57)⟩,⟨(R (R Z4620 u63 63) u127 127),(R Z7581 u88 88),(R (R Z4620 u63 63) u127 127),(R (R Z4620 u63 63) u127 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4670 u63 63) u127 127),(R (R Z7586 u52 52) u88 88),(R u1 Z6 1)⟩,⟨Z948,Z5379,Z948,Z948⟩,⟨(R u7 Z1990 7),(R (R Z5871 u63 63) u127 127),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z3047 121),Z6713,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z4990 u32 32) u63 63) u127 127),Z7791,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1149 7),(R (R Z5511 u32 32) u93 93),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2194,(R Z6096 u52 52),Z2194,Z2194⟩,⟨Z3500,(R (R Z6837 u52 52) u88 88),Z3500,Z3500⟩⟩,⟨⟨(R Z436 u75 75),Z5138,(R Z436 u75 75),(R Z436 u75 75)⟩,⟨Z1450,(R Z5621 u32 32),Z1450,Z1450⟩,⟨(R (R Z2451 u109 109) u127 127),Z6380,(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,⟨Z3762,Z7011,Z3762,Z3762⟩⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R Z5245 u32 32),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨(R (R Z1815 u100 100) u115 115),(R Z5779 u115 115),(R (R Z1815 u100 100) u115 115),(R (R Z1815 u100 100) u115 115)⟩,⟨Z2832,Z6572,Z2832,Z2832⟩,⟨(R Z4200 u93 93),(R Z7266 u75 75),(R Z4200 u93 93),(R Z4200 u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4914,Z7618,(R u65 Z25 65)⟩,⟨(R u28 Z987 28),Z5415,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z2024,Z5974,Z2024,Z2024⟩,⟨(R u126 Z3198 126),(R Z6746 u52 52),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z294,(R (R Z5041 u63 63) u127 127),Z7827,Z294⟩,⟨(R u57 Z1239 57),(R Z5548 u93 93),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2240 u75 75),Z6160,(R Z2240 u75 75),(R Z2240 u75 75)⟩,⟨Z3570,Z6865,Z3570,Z3570⟩⟩,⟨⟨(R u76 Z482 76),(R Z5168 u109 109),(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R Z1574 u32 32),(R (R (R (R Z5642 u32 32) u63 63) u114 114) u127 127),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R u57 Z2518 57),Z6420,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3824,Z7100,Z3824,Z3824⟩⟩,⟨⟨(R u80 Z804 80),Z5295,(R u80 Z804 80),(R u80 Z804 80)⟩,⟨Z1871,Z5798,Z1871,Z1871⟩,⟨Z2916,Z6612,Z2916,Z2916⟩,⟨(R (R Z4310 u63 63) u127 127),(R Z7321 u88 88),(R (R Z4310 u63 63) u127 127),(R (R Z4310 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4939 u32 32),Z7660,(R u1 Z41 1)⟩,⟨Z1053,(R Z5436 u32 32),Z1053,Z1053⟩,⟨(R Z2077 u100 100),Z6012,(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨Z3341,Z6773,Z3341,Z3341⟩⟩,⟨⟨(R u71 Z322 71),Z5071,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R Z1336 u92 92) u94 94),(R (R (R Z5571 u63 63) u93 93) u127 127),(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨Z2274,(R Z6208 u75 75),Z2274,Z2274⟩,⟨Z3642,(R Z6884 u75 75),Z3642,Z3642⟩⟩,⟨⟨Z599,(R (R Z5192 u63 63) u127 127),Z599,Z599⟩,⟨(R u65 Z1689 65),(R Z5730 u109 109),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R (R Z2713 u100 100) u114 114) u115 115),Z6446,(R (R (R Z2713 u100 100) u114 114) u115 115),(R (R (R Z2713 u100 100) u114 114) u115 115)⟩,⟨Z3863,(R Z7165 u52 52),Z3863,Z3863⟩⟩,⟨⟨Z859,(R Z5321 u114 114),Z859,Z859⟩,⟨(R Z1923 u109 109),(R (R (R (R Z5827 u63 63) u109 109) u114 114) u127 127),(R Z1923 u109 109),(R Z1923 u109 109)⟩,⟨(R u57 Z2948 57),Z6644,(R u57 Z2948 57),(R u57 Z2948 57)⟩,⟨(R (R (R Z4418 u63 63) u93 93) u127 127),Z7385,(R (R (R Z4418 u63 63) u93 93) u127 127),(R (R (R Z4418 u63 63) u93 93) u127 127)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4966 u32 32) u93 93),(R Z7707 u88 88),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1121,Z5479,Z1121,Z1121⟩,⟨Z2136,Z6048,Z2136,Z2136⟩,⟨Z3415,Z6814,Z3415,Z3415⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z5102 u32 32) u93 93),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R Z1388 u75 75) u92 92),(R Z5605 u32 32),(R (R Z1388 u75 75) u92 92),(R (R Z1388 u75 75) u92 92)⟩,⟨(R u126 Z2390 126),Z6262,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3712,(R Z6913 u75 75),Z3712,Z3712⟩⟩,⟨⟨(R (R Z675 u16 16) u46 46),(R (R Z5227 u93 93) u109 109),(R (R Z675 u16 16) u46 46),(R (R Z675 u16 16) u46 46)⟩,⟨Z1743,(R Z5755 u114 114),Z1743,Z1743⟩,⟨Z2764,(R Z6504 u88 88),Z2764,Z2764⟩,⟨Z4124,(R (R Z7225 u52 52) u75 75),Z4124,Z4124⟩⟩,⟨⟨Z907,(R (R Z5344 u32 32) u109 109),Z907,Z907⟩,⟨Z1963,(R (R Z5849 u63 63) u127 127),Z1963,Z1963⟩,⟨(R u121 Z2964 121),(R Z6684 u52 52),(R u121 Z2964 121),(R u121 Z2964 121)⟩,⟨(R Z4570 u115 115),Z7543,(R Z4570 u115 115),(R Z4570 u115 115)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4688 u114 114),Z7602,(R u1 Z13 1)⟩,⟨(R Z968 u115 115),Z5388,(R Z968 u115 115),(R Z968 u115 115)⟩,⟨(R u7 Z1996 7),Z5906,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R Z3092 u52 52) u64 64),(R Z6720 u88 88),(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z5011 u63 63) u127 127),(R Z7801 u52 52),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1172 71),(R (R Z5517 u32 32) u93 93),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2207,Z6120,Z2207,Z2207⟩,⟨Z3506,Z6850,Z3506,Z3506⟩⟩,⟨⟨Z459,Z5146,Z459,Z459⟩,⟨Z1464,(R (R Z5625 u32 32) u109 109),Z1464,Z1464⟩,⟨(R (R Z2475 u46 46) u64 64),Z6386,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3778,Z7018,Z3778,Z3778⟩⟩,⟨⟨(R u71 Z751 71),Z5270,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u36 Z1820 36),Z5784,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨Z2855,Z6582,Z2855,Z2855⟩,⟨(R Z4224 u109 109),(R Z7271 u75 75),(R Z4224 u109 109),(R Z4224 u109 109)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4921,Z7622,(R u65 Z29 65)⟩,⟨Z1012,(R Z5420 u93 93),Z1012,Z1012⟩,⟨(R u36 Z2042 36),Z5982,(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R Z6753 u75 75) u88 88),(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R u126 (R Z3210 u94 94) 126) u128 128)⟩⟩,⟨⟨Z298,(R (R (R Z5046 u63 63) u114 114) u127 127),(R Z7832 u52 52),Z298⟩,⟨(R u121 Z1265 121),(R (R Z5553 u93 93) u114 114),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u36 Z2244 36),(R Z6172 u75 75),(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨Z3585,Z6869,Z3585,Z3585⟩⟩,⟨⟨Z486,(R Z5173 u115 115),Z486,Z486⟩,⟨Z1584,(R Z5648 u32 32),Z1584,Z1584⟩,⟨Z2570,Z6426,Z2570,Z2570⟩,⟨Z3829,(R Z7105 u52 52),Z3829,Z3829⟩⟩,⟨⟨(R u1 Z817 1),(R (R (R Z5302 u63 63) u114 114) u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1893,(R (R (R Z5806 u63 63) u114 114) u127 127),Z1893,Z1893⟩,⟨(R (R Z2929 u88 88) u128 128),Z6618,(R (R Z2929 u88 88) u128 128),(R (R Z2929 u88 88) u128 128)⟩,⟨Z4330,Z7329,Z4330,Z4330⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4946 u114 114),Z7669,(R u1 Z45 1)⟩,⟨(R Z1073 u93 93),(R Z5441 u32 32),(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨(R Z2082 u100 100),Z6020,(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨Z3355,Z6793,Z3355,Z3355⟩⟩,⟨⟨(R u71 Z327 71),Z5081,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1341,(R (R (R (R Z5580 u63 63) u93 93) u115 115) u127 127),Z1341,Z1341⟩,⟨(R u76 Z2281 76),(R Z6216 u75 75),(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3651,Z6889,Z3651,Z3651⟩⟩,⟨⟨Z620,(R Z5202 u114 114),Z620,Z620⟩,⟨(R u65 Z1698 65),(R (R Z5738 u114 114) u115 115),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2717 u100 100) u115 115),Z6460,(R (R Z2717 u100 100) u115 115),(R (R Z2717 u100 100) u115 115)⟩,⟨Z3874,(R Z7175 u75 75),Z3874,Z3874⟩⟩,⟨⟨Z877,(R Z5330 u93 93),Z877,Z877⟩,⟨Z1931,(R Z5832 u109 109),Z1931,Z1931⟩,⟨(R u121 Z2952 121),Z6652,(R u121 Z2952 121),(R u121 Z2952 121)⟩,⟨(R Z4436 u32 32),(R Z7393 u52 52),(R Z4436 u32 32),(R Z4436 u32 32)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4974 u93 93) u115 115),(R Z7723 u88 88),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1127 u94 94),(R (R (R Z5487 u63 63) u109 109) u127 127),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R Z2157 u46 46),Z6068,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z3427,(R Z6818 u88 88),Z3427,Z3427⟩⟩,⟨⟨(R u71 Z364 71),(R Z5112 u93 93),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R Z1392 u75 75) u92 92),(R (R Z5609 u32 32) u109 109),(R (R Z1392 u75 75) u92 92),(R (R Z1392 u75 75) u92 92)⟩,⟨(R Z2396 u109 109),Z6276,(R Z2396 u109 109),(R Z2396 u109 109)⟩,⟨Z3718,Z6955,Z3718,Z3718⟩⟩,⟨⟨Z683,(R Z5231 u93 93),Z683,Z683⟩,⟨(R (R Z1761 u100 100) u114 114),(R (R Z5760 u63 63) u127 127),(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨Z2770,(R Z6514 u88 88),Z2770,Z2770⟩,⟨Z4150,(R (R Z7240 u75 75) u88 88),Z4150,Z4150⟩⟩,⟨⟨(R Z914 u114 114),(R Z5349 u32 32),(R Z914 u114 114),(R Z914 u114 114)⟩,⟨Z1969,(R (R Z5855 u114 114) u115 115),Z1969,Z1969⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z6694 u52 52),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,⟨(R (R Z4586 u63 63) u127 127),Z7557,(R (R Z4586 u63 63) u127 127),(R (R Z4586 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4720 u63 63) u127 127),Z7607,(R u1 Z17 1)⟩,⟨(R u28 Z972 28),Z5401,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R u71 Z2012 71),Z5954,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R Z3123 u92 92) u128 128),Z6726,(R (R Z3123 u92 92) u128 128),(R (R Z3123 u92 92) u128 128)⟩⟩,⟨⟨Z269,(R (R Z5020 u63 63) u127 127),(R Z7810 u52 52),Z269⟩,⟨Z1195,(R Z5533 u93 93),Z1195,Z1195⟩,⟨Z2215,Z6136,Z2215,Z2215⟩,⟨Z3524,Z6857,Z3524,Z3524⟩⟩,⟨⟨(R u76 Z469 76),(R Z5151 u114 114),(R u76 Z469 76),(R u76 Z469 76)⟩,⟨Z1472,(R (R (R (R Z5631 u32 32) u63 63) u109 109) u127 127),Z1472,Z1472⟩,⟨Z2485,Z6398,Z2485,Z2485⟩,⟨Z3784,(R Z7029 u52 52),Z3784,Z3784⟩⟩,⟨⟨(R u80 (R u76 Z795 76) 80),(R Z5277 u109 109),(R u80 (R u76 Z795 76) 80),(R u80 (R u76 Z795 76) 80)⟩,⟨(R u36 Z1827 36),(R (R Z5788 u63 63) u127 127),(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R (R Z2876 u115 115) u127 127),Z6592,(R (R Z2876 u115 115) u127 127),(R (R Z2876 u115 115) u127 127)⟩,⟨(R Z4260 u93 93),(R Z7278 u75 75),(R Z4260 u93 93),(R Z4260 u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4928,Z7627,(R u65 Z33 65)⟩,⟨(R (R Z1022 u88 88) u92 92),(R (R Z5425 u93 93) u114 114),(R (R Z1022 u88 88) u92 92),(R (R Z1022 u88 88) u92 92)⟩,⟨Z2054,Z5994,Z2054,Z2054⟩,⟨Z3320,(R Z6759 u75 75),Z3320,Z3320⟩⟩,⟨⟨(R u7 Z308 7),Z5054,Z7843,(R u7 Z308 7)⟩,⟨(R u121 Z1277 121),(R (R (R Z5560 u93 93) u109 109) u114 114),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u36 Z2250 36),(R Z6188 u75 75),(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨Z3594,(R Z6876 u52 52),Z3594,Z3594⟩⟩,⟨⟨(R Z517 u12 12),(R Z5181 u114 114),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R (R Z1602 u93 93) u127 127),(R (R (R Z5652 u32 32) u63 63) u127 127),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R (R Z2586 u52 52) u54 54),Z6432,(R (R Z2586 u52 52) u54 54),(R (R Z2586 u52 52) u54 54)⟩,⟨Z3839,(R Z7127 u88 88),Z3839,Z3839⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z5309 u63 63) u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1898,(R (R (R Z5810 u63 63) u115 115) u127 127),Z1898,Z1898⟩,⟨(R u57 Z2939 57),Z6626,(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨(R Z4350 u115 115),(R Z7346 u88 88),(R Z4350 u115 115),(R Z4350 u115 115)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4951 u63 63) u127 127),(R Z7676 u52 52),(R u65 Z65 65)⟩,⟨Z1077,(R Z5458 u114 114),Z1077,Z1077⟩,⟨(R u57 Z2091 57),Z6028,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3375,Z6802,Z3375,Z3375⟩⟩,⟨⟨(R u71 Z331 71),(R Z5089 u32 32),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u28 Z1347 28),(R Z5584 u93 93),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2308,(R (R Z6228 u52 52) u75 75),Z2308,Z2308⟩,⟨Z3663,Z6894,Z3663,Z3663⟩⟩,⟨⟨(R Z646 u93 93),(R Z5208 u93 93),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1712,(R Z5745 u115 115),Z1712,Z1712⟩,⟨Z2735,Z6476,Z2735,Z2735⟩,⟨Z3878,(R Z7208 u75 75),Z3878,Z3878⟩⟩,⟨⟨Z885,(R (R Z5334 u93 93) u114 114),Z885,Z885⟩,⟨(R (R Z1950 u46 46) u54 54),(R (R Z5838 u114 114) u115 115),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u121 Z2956 121),Z6664,(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨(R Z4464 u32 32),Z7495,(R Z4464 u32 32),(R Z4464 u32 32)⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),(R (R (R Z4978 u63 63) u93 93) u127 127),(R (R Z7730 u52 52) u88 88),(R u36 Z160 36)⟩,⟨(R u7 Z1135 7),(R (R (R Z5498 u63 63) u114 114) u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2180,Z6080,Z2180,Z2180⟩,⟨Z3445,Z6824,Z3445,Z3445⟩⟩,⟨⟨Z387,(R Z5117 u32 32),Z387,Z387⟩,⟨(R u28 Z1403 28),(R Z5613 u32 32),(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨Z2412,Z6350,Z2412,Z2412⟩,⟨Z3733,Z6967,Z3733,Z3733⟩⟩,⟨⟨Z705,(R Z5237 u32 32),Z705,Z705⟩,⟨Z1765,(R Z5768 u114 114),Z1765,Z1765⟩,⟨(R u126 Z2807 126),(R Z6522 u88 88),(R u126 Z2807 126),(R u126 Z2807 126)⟩,⟨(R Z4166 u114 114),(R (R (R Z7246 u52 52) u75 75) u88 88),(R Z4166 u114 114),(R Z4166 u114 114)⟩⟩,⟨⟨Z926,(R Z5368 u115 115),Z926,Z926⟩,⟨Z1974,(R (R (R Z5861 u63 63) u114 114) u127 127),Z1974,Z1974⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6700,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩,⟨Z4616,Z7572,Z4616,Z4616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4904,Z7613,(R u65 Z21 65)⟩,⟨(R u28 Z978 28),(R Z5409 u115 115),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R u71 Z2019 71),Z5960,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6735,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z290,(R (R Z5028 u63 63) u127 127),Z7818,Z290⟩,⟨(R Z1206 u32 32),(R Z5540 u93 93),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨Z2236,Z6148,Z2236,Z2236⟩,⟨Z3548,(R Z6861 u52 52),Z3548,Z3548⟩⟩,⟨⟨(R u76 Z478 76),(R Z5159 u114 114),(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R u62 Z1518 62),(R (R (R Z5637 u32 32) u63 63) u127 127),(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨(R u80 Z2498 80),(R Z6408 u88 88),(R u80 Z2498 80),(R u80 Z2498 80)⟩,⟨Z3803,(R Z7046 u75 75),Z3803,Z3803⟩⟩,⟨⟨(R u80 Z800 80),(R (R Z5287 u109 109) u115 115),(R u80 Z800 80),(R u80 Z800 80)⟩,⟨(R u36 Z1836 36),(R Z5793 u109 109),(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z6604,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩,⟨(R Z4294 u115 115),(R Z7286 u75 75),(R Z4294 u115 115),(R Z4294 u115 115)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4933,(R Z7637 u88 88),(R u1 Z37 1)⟩,⟨Z1044,(R Z5432 u32 32),Z1044,Z1044⟩,⟨Z2070,Z6006,Z2070,Z2070⟩,⟨Z3326,Z6766,Z3326,Z3326⟩⟩,⟨⟨(R u71 Z318 71),Z5063,(R Z7848 u52 52),(R u71 Z318 71)⟩,⟨(R u28 Z1300 28),(R (R Z5564 u93 93) u109 109),(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨(R u36 Z2259 36),(R Z6200 u75 75),(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨Z3610,Z6880,Z3610,Z3610⟩⟩,⟨⟨(R u80 (R u76 Z585 76) 80),Z5187,(R u80 (R u76 Z585 76) 80),(R u80 (R u76 Z585 76) 80)⟩,⟨(R (R (R (R Z1654 u88 88) u92 92) u94 94) u128 128),Z5715,(R (R (R (R Z1654 u88 88) u92 92) u94 94) u128 128),(R (R (R (R Z1654 u88 88) u92 92) u94 94) u128 128)⟩,⟨(R Z2634 u52 52),(R Z6441 u52 52),(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3859,Z7153,Z3859,Z3859⟩⟩,⟨⟨(R u65 Z851 65),(R Z5314 u32 32),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1919 u109 109),(R (R Z5816 u63 63) u127 127),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u57 Z2943 57),Z6636,(R u57 Z2943 57),(R u57 Z2943 57)⟩,⟨(R (R Z4392 u93 93) u109 109),Z7364,(R (R Z4392 u93 93) u109 109),(R (R Z4392 u93 93) u109 109)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4960 u114 114),(R Z7683 u52 52),(R u65 Z69 65)⟩,⟨Z1082,Z5471,Z1082,Z1082⟩,⟨(R u121 Z2119 121),Z6032,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3385,Z6810,Z3385,Z3385⟩⟩,⟨⟨(R u7 Z335 7),Z5095,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1358,(R Z5599 u32 32),Z1358,Z1358⟩,⟨(R Z2318 u46 46),Z6244,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3689,Z6898,Z3689,Z3689⟩⟩,⟨⟨Z652,Z5218,Z652,Z652⟩,⟨(R u36 Z1724 36),Z5750,(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨(R Z2744 u54 54),Z6490,(R Z2744 u54 54),(R Z2744 u54 54)⟩,⟨Z4056,(R Z7221 u75 75),Z4056,Z4056⟩⟩,⟨⟨Z895,(R (R (R Z5339 u63 63) u93 93) u127 127),Z895,Z895⟩,⟨Z1957,(R (R (R Z5842 u63 63) u114 114) u127 127),Z1957,Z1957⟩,⟨(R u121 Z2960 121),Z6675,(R u121 Z2960 121),(R u121 Z2960 121)⟩,⟨Z4546,(R Z7516 u88 88),Z4546,Z4546⟩⟩⟩,⟨⟨⟨(R Z190 u100 100),(R Z4984 u32 32),Z7777,(R Z190 u100 100)⟩,⟨(R u7 Z1143 7),(R (R Z5505 u63 63) u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2187,Z6088,Z2187,Z2187⟩,⟨Z3489,(R Z6833 u88 88),Z3489,Z3489⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z5122 u32 32) u115 115),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u28 (R Z1418 u12 12) 28),(R (R Z5617 u32 32) u109 109),(R u28 (R Z1418 u12 12) 28),(R u28 (R Z1418 u12 12) 28)⟩,⟨Z2434,Z6368,Z2434,Z2434⟩,⟨Z3758,Z6977,Z3758,Z3758⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z5241 u32 32) u114 114),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1791,Z5772,Z1791,Z1791⟩,⟨(R Z2821 u114 114),(R (R Z6528 u52 52) u88 88),(R Z2821 u114 114),(R Z2821 u114 114)⟩,⟨Z4182,(R Z7261 u75 75),Z4182,Z4182⟩⟩,⟨⟨Z940,Z5373,Z940,Z940⟩,⟨(R u7 Z1981 7),(R Z5866 u115 115),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z3022 57),Z6708,(R u57 Z3022 57),(R u57 Z3022 57)⟩,⟨(R Z4642 u109 109),(R Z7582 u88 88),(R Z4642 u109 109),(R Z4642 u109 109)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4672 u63 63) u127 127),Z7598,(R u1 Z7 1)⟩,⟨Z964,Z5380,Z964,Z964⟩,⟨(R u7 Z1992 7),(R (R Z5872 u63 63) u127 127),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z3048 121),(R Z6714 u75 75),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5004 u109 109),(R Z7792 u52 52),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1167 71),(R (R (R Z5513 u32 32) u93 93) u109 109),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2196,Z6100,Z2196,Z2196⟩,⟨Z3501,(R Z6838 u88 88),Z3501,Z3501⟩⟩,⟨⟨Z440,Z5141,Z440,Z440⟩,⟨Z1455,(R Z5622 u32 32),Z1455,Z1455⟩,⟨(R Z2452 u127 127),Z6382,(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3763,Z7012,Z3763,Z3763⟩⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R (R (R Z5246 u32 32) u63 63) u127 127),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨(R (R Z1816 u100 100) u115 115),(R Z5780 u115 115),(R (R Z1816 u100 100) u115 115),(R (R Z1816 u100 100) u115 115)⟩,⟨Z2837,Z6574,Z2837,Z2837⟩,⟨(R Z4204 u32 32),(R Z7267 u75 75),(R Z4204 u32 32),(R Z4204 u32 32)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4915 u114 114),Z7619,(R u65 Z26 65)⟩,⟨Z999,(R (R Z5416 u63 63) u127 127),Z999,Z999⟩,⟨Z2030,Z5976,Z2030,Z2030⟩,⟨(R u126 Z3204 126),(R Z6748 u75 75),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z295,(R (R Z5042 u114 114) u115 115),(R Z7828 u52 52),Z295⟩,⟨(R u57 Z1242 57),(R Z5549 u93 93),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2241 u75 75),(R Z6162 u52 52),(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨Z3581,Z6866,Z3581,Z3581⟩⟩,⟨⟨Z483,(R Z5169 u109 109),Z483,Z483⟩,⟨(R (R Z1577 u32 32) u63 63),(R (R Z5643 u32 32) u115 115),(R (R Z1577 u32 32) u63 63),(R (R Z1577 u32 32) u63 63)⟩,⟨(R u57 Z2521 57),Z6422,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3826,Z7101,Z3826,Z3826⟩⟩,⟨⟨(R u80 Z808 80),Z5296,(R u80 Z808 80),(R u80 Z808 80)⟩,⟨Z1879,Z5800,Z1879,Z1879⟩,⟨(R Z2925 u128 128),Z6614,(R Z2925 u128 128),(R Z2925 u128 128)⟩,⟨(R (R Z4311 u63 63) u127 127),Z7324,(R (R Z4311 u63 63) u127 127),(R (R Z4311 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4942,Z7662,(R u1 Z42 1)⟩,⟨Z1056,(R (R Z5437 u32 32) u114 114),Z1056,Z1056⟩,⟨(R Z2078 u100 100),Z6014,(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨Z3351,Z6774,Z3351,Z3351⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z5072 u63 63) u127 127),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R Z1337 u92 92) u94 94),(R (R Z5575 u93 93) u114 114),(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨(R u76 Z2275 76),(R Z6210 u75 75),(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨Z3645,Z6885,Z3645,Z3645⟩⟩,⟨⟨Z609,(R Z5195 u32 32),Z609,Z609⟩,⟨(R u65 Z1692 65),(R (R (R Z5731 u63 63) u109 109) u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2714 u114 114) u115 115),Z6448,(R (R Z2714 u114 114) u115 115),(R (R Z2714 u114 114) u115 115)⟩,⟨Z3866,Z7167,Z3866,Z3866⟩⟩,⟨⟨Z864,Z5325,Z864,Z864⟩,⟨Z1924,(R (R Z5828 u109 109) u115 115),Z1924,Z1924⟩,⟨(R u121 Z2949 121),(R Z6646 u52 52),(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨(R (R (R Z4419 u63 63) u93 93) u127 127),Z7388,(R (R (R Z4419 u63 63) u93 93) u127 127),(R (R (R Z4419 u63 63) u93 93) u127 127)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4969 u93 93),(R Z7708 u88 88),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z1123 u88 88) u94 94),(R (R Z5480 u63 63) u127 127),(R (R Z1123 u88 88) u94 94),(R (R Z1123 u88 88) u94 94)⟩,⟨Z2138,Z6052,Z2138,Z2138⟩,⟨Z3422,Z6815,Z3422,Z3422⟩⟩,⟨⟨(R u7 Z344 7),(R Z5104 u93 93),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1389 u92 92),(R Z5606 u32 32),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u126 Z2391 126),Z6264,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3713,Z6920,Z3713,Z3713⟩⟩,⟨⟨(R (R Z678 u16 16) u46 46),(R Z5228 u93 93),(R (R Z678 u16 16) u46 46),(R (R Z678 u16 16) u46 46)⟩,⟨Z1756,Z5757,Z1756,Z1756⟩,⟨Z2766,(R Z6506 u88 88),Z2766,Z2766⟩,⟨Z4128,(R (R Z7227 u75 75) u88 88),Z4128,Z4128⟩⟩,⟨⟨Z911,(R Z5345 u32 32),Z911,Z911⟩,⟨Z1965,Z5850,Z1965,Z1965⟩,⟨Z2965,Z6686,Z2965,Z2965⟩,⟨(R Z4572 u115 115),Z7547,(R Z4572 u115 115),(R Z4572 u115 115)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R (R Z4692 u63 63) u114 114) u127 127),(R Z7603 u52 52),(R u1 Z14 1)⟩,⟨(R Z969 u115 115),(R (R Z5389 u63 63) u127 127),(R Z969 u115 115),(R Z969 u115 115)⟩,⟨(R u7 Z1997 7),Z5930,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3105,Z6723,Z3105,Z3105⟩⟩,⟨⟨Z247,(R Z5016 u115 115),Z7802,Z247⟩,⟨(R u71 Z1174 71),(R (R Z5518 u32 32) u93 93),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2208,Z6124,Z2208,Z2208⟩,⟨Z3517,Z6851,Z3517,Z3517⟩⟩,⟨⟨(R Z461 u12 12),(R (R Z5147 u63 63) u127 127),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1469,(R (R (R Z5626 u32 32) u109 109) u114 114),Z1469,Z1469⟩,⟨(R (R (R Z2477 u16 16) u46 46) u64 64),Z6390,(R (R (R Z2477 u16 16) u46 46) u64 64),(R (R (R Z2477 u16 16) u46 46) u64 64)⟩,⟨Z3780,Z7022,Z3780,Z3780⟩⟩,⟨⟨(R u80 (R u76 Z785 76) 80),(R Z5272 u115 115),(R u80 (R u76 Z785 76) 80),(R u80 (R u76 Z785 76) 80)⟩,⟨(R u36 Z1822 36),(R (R Z5785 u63 63) u127 127),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R (R Z2872 u115 115) u127 127),Z6584,(R (R Z2872 u115 115) u127 127),(R (R Z2872 u115 115) u127 127)⟩,⟨(R (R Z4249 u63 63) u127 127),(R Z7273 u75 75),(R (R Z4249 u63 63) u127 127),(R (R Z4249 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4923 u93 93),Z7623,(R u65 Z30 65)⟩,⟨(R (R Z1017 u88 88) u92 92),(R Z5422 u93 93),(R (R Z1017 u88 88) u92 92),(R (R Z1017 u88 88) u92 92)⟩,⟨Z2044,Z5984,Z2044,Z2044⟩,⟨Z3317,(R Z6756 u75 75),Z3317,Z3317⟩⟩,⟨⟨(R u7 Z303 7),(R (R (R Z5050 u63 63) u115 115) u127 127),Z7834,(R u7 Z303 7)⟩,⟨(R u121 Z1270 121),(R Z5557 u93 93),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2245,(R Z6180 u75 75),Z2245,Z2245⟩,⟨Z3586,Z6870,Z3586,Z3586⟩⟩,⟨⟨Z491,Z5175,Z491,Z491⟩,⟨Z1585,(R (R (R Z5649 u32 32) u63 63) u127 127),Z1585,Z1585⟩,⟨(R (R Z2581 u52 52) u54 54),Z6427,(R (R Z2581 u52 52) u54 54),(R (R Z2581 u52 52) u54 54)⟩,⟨Z3830,(R Z7107 u88 88),Z3830,Z3830⟩⟩,⟨⟨(R u1 Z823 1),(R Z5305 u115 115),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1894,(R Z5807 u115 115),Z1894,Z1894⟩,⟨(R (R Z2930 u88 88) u128 128),Z6620,(R (R Z2930 u88 88) u128 128),(R (R Z2930 u88 88) u128 128)⟩,⟨Z4334,(R Z7330 u52 52),Z4334,Z4334⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4947 u115 115),Z7672,(R u65 Z62 65)⟩,⟨(R Z1074 u93 93),(R (R (R Z5442 u32 32) u63 63) u127 127),(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨Z2083,(R Z6022 u52 52),Z2083,Z2083⟩,⟨Z3357,(R Z6795 u88 88),Z3357,Z3357⟩⟩,⟨⟨(R u71 Z328 71),(R Z5082 u114 114),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u28 Z1343 28),(R Z5581 u93 93),(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨(R u76 Z2284 76),(R Z6218 u75 75),(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3653,(R Z6890 u88 88),Z3653,Z3653⟩⟩,⟨⟨Z621,Z5204,Z621,Z621⟩,⟨(R u65 Z1700 65),(R Z5740 u114 114),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2718 u100 100) u114 114),Z6464,(R (R Z2718 u100 100) u114 114),(R (R Z2718 u100 100) u114 114)⟩,⟨Z3875,(R (R Z7177 u75 75) u88 88),Z3875,Z3875⟩⟩,⟨⟨Z879,(R Z5331 u93 93),Z879,Z879⟩,⟨Z1937,(R (R (R Z5834 u63 63) u109 109) u127 127),Z1937,Z1937⟩,⟨(R u121 Z2953 121),Z6654,(R u121 Z2953 121),(R u121 Z2953 121)⟩,⟨(R Z4444 u32 32),(R Z7490 u88 88),(R Z4444 u32 32),(R Z4444 u32 32)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4975 u93 93),(R (R Z7725 u52 52) u88 88),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z1128 u88 88) u94 94),(R Z5488 u114 114),(R (R Z1128 u88 88) u94 94),(R (R Z1128 u88 88) u94 94)⟩,⟨(R Z2159 u46 46),Z6070,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3428,Z6821,Z3428,Z3428⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R Z5113 u93 93),(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨(R Z1393 u75 75),(R Z5610 u32 32),(R Z1393 u75 75),(R Z1393 u75 75)⟩,⟨Z2401,Z6284,Z2401,Z2401⟩,⟨Z3719,Z6963,Z3719,Z3719⟩⟩,⟨⟨(R u80 Z689 80),(R Z5233 u93 93),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨(R (R Z1762 u100 100) u114 114),(R Z5765 u109 109),(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨Z2771,(R Z6516 u88 88),Z2771,Z2771⟩,⟨Z4152,(R (R Z7242 u75 75) u88 88),Z4152,Z4152⟩⟩,⟨⟨(R Z915 u114 114),(R Z5350 u32 32),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨Z1971,(R (R (R (R Z5856 u63 63) u114 114) u115 115) u127 127),Z1971,Z1971⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z6695 u52 52),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,⟨Z4596,Z7561,Z4596,Z4596⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4722,Z7608,(R u1 Z18 1)⟩,⟨Z973,(R (R Z5402 u63 63) u127 127),Z973,Z973⟩,⟨(R u71 Z2013 71),Z5956,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3124,Z6727,Z3124,Z3124⟩⟩,⟨⟨Z270,Z5022,Z7812,Z270⟩,⟨(R Z1203 u32 32),(R (R Z5534 u93 93) u109 109),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2217,Z6138,Z2217,Z2217⟩,⟨Z3545,Z6858,Z3545,Z3545⟩⟩,⟨⟨(R u76 Z470 76),Z5155,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u62 Z1507 62),(R (R Z5632 u32 32) u114 114),(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨(R u80 Z2487 80),Z6400,(R u80 Z2487 80),(R u80 Z2487 80)⟩,⟨Z3786,(R Z7032 u52 52),Z3786,Z3786⟩⟩,⟨⟨(R u80 (R u76 Z796 76) 80),Z5278,(R u80 (R u76 Z796 76) 80),(R u80 (R u76 Z796 76) 80)⟩,⟨(R u36 Z1829 36),(R Z5789 u109 109),(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨(R (R Z2877 u115 115) u127 127),(R Z6596 u52 52),(R (R Z2877 u115 115) u127 127),(R (R Z2877 u115 115) u127 127)⟩,⟨(R Z4261 u32 32),(R (R Z7281 u52 52) u75 75),(R Z4261 u32 32),(R Z4261 u32 32)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4930,(R Z7628 u52 52),(R u65 Z34 65)⟩,⟨Z1023,(R (R Z5426 u93 93) u115 115),Z1023,Z1023⟩,⟨Z2058,Z5996,Z2058,Z2058⟩,⟨Z3321,(R Z6760 u75 75),Z3321,Z3321⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z5055 u63 63) u127 127),(R Z7844 u52 52),(R u7 Z314 7)⟩,⟨Z1288,(R (R (R Z5561 u93 93) u109 109) u115 115),Z1288,Z1288⟩,⟨(R u36 Z2253 36),(R (R Z6190 u75 75) u88 88),(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨Z3596,Z6877,Z3596,Z3596⟩⟩,⟨⟨(R Z518 u12 12),(R (R (R Z5182 u63 63) u114 114) u127 127),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R (R Z1603 u93 93) u127 127),(R Z5712 u115 115),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨Z2626,Z6434,Z2626,Z2626⟩,⟨Z3840,Z7145,Z3840,Z3840⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z5311 u63 63) u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1900,Z5812,Z1900,Z1900⟩,⟨(R u57 Z2940 57),Z6628,(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨(R (R Z4366 u63 63) u127 127),(R Z7347 u88 88),(R (R Z4366 u63 63) u127 127),(R (R Z4366 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4952 u93 93),Z7677,(R u65 Z66 65)⟩,⟨Z1078,Z5460,Z1078,Z1078⟩,⟨(R u57 Z2095 57),Z6029,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3378,(R Z6804 u52 52),Z3378,Z3378⟩⟩,⟨⟨(R u71 Z332 71),Z5091,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u28 Z1349 28),(R (R (R Z5585 u63 63) u93 93) u127 127),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2310,(R Z6230 u75 75),Z2310,Z2310⟩,⟨Z3665,Z6895,Z3665,Z3665⟩⟩,⟨⟨(R (R Z649 u93 93) u109 109),Z5213,(R (R Z649 u93 93) u109 109),(R (R Z649 u93 93) u109 109)⟩,⟨(R u36 Z1715 36),(R (R (R Z5746 u63 63) u115 115) u127 127),(R u36 Z1715 36),(R u36 Z1715 36)⟩,⟨Z2738,Z6480,Z2738,Z2738⟩,⟨Z3879,(R Z7209 u75 75),Z3879,Z3879⟩⟩,⟨⟨Z887,(R (R Z5335 u93 93) u115 115),Z887,Z887⟩,⟨Z1951,(R Z5839 u114 114),Z1951,Z1951⟩,⟨(R u121 Z2957 121),(R Z6668 u52 52),(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨(R (R (R Z4466 u32 32) u63 63) u127 127),(R Z7499 u52 52),(R (R (R Z4466 u32 32) u63 63) u127 127),(R (R (R Z4466 u32 32) u63 63) u127 127)⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4980 u32 32),(R (R Z7732 u52 52) u88 88),(R Z162 u12 12)⟩,⟨(R u7 Z1137 7),(R Z5499 u115 115),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2183,Z6082,Z2183,Z2183⟩,⟨Z3447,Z6825,Z3447,Z3447⟩⟩,⟨⟨(R u1 Z389 1),(R Z5118 u32 32),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u28 Z1409 28),(R Z5614 u32 32),(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨(R Z2425 u63 63),Z6352,(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3735,Z6968,Z3735,Z3735⟩⟩,⟨⟨(R u7 Z716 7),(R Z5238 u32 32),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u36 Z1773 36),(R Z5769 u115 115),(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R u126 Z2812 126),(R Z6524 u88 88),(R u126 Z2812 126),(R u126 Z2812 126)⟩,⟨(R Z4170 u115 115),(R (R Z7247 u75 75) u88 88),(R Z4170 u115 115),(R Z4170 u115 115)⟩⟩,⟨⟨Z932,Z5370,Z932,Z932⟩,⟨Z1975,(R (R (R Z5862 u63 63) u114 114) u127 127),Z1975,Z1975⟩,⟨Z3018,(R Z6702 u52 52),Z3018,Z3018⟩,⟨(R (R Z4618 u63 63) u127 127),Z7575,(R (R Z4618 u63 63) u127 127),(R (R Z4618 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4907 u93 93),Z7614,(R u65 Z22 65)⟩,⟨(R u28 Z981 28),(R Z5410 u115 115),(R u28 Z981 28),(R u28 Z981 28)⟩,⟨(R u71 Z2021 71),(R Z5962 u75 75),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 (R u121 Z3155 121) 126),Z6740,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨Z291,(R (R (R Z5035 u63 63) u109 109) u127 127),Z7823,Z291⟩,⟨(R Z1207 u32 32),(R (R (R Z5541 u63 63) u93 93) u127 127),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R Z2237 u75 75),Z6150,(R Z2237 u75 75),(R Z2237 u75 75)⟩,⟨Z3550,Z6862,Z3550,Z3550⟩⟩,⟨⟨(R u76 Z479 76),(R (R Z5164 u63 63) u127 127),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u62 Z1519 62),(R (R (R Z5638 u32 32) u114 114) u115 115),(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨(R Z2501 u128 128),Z6414,(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3805,(R Z7047 u75 75),Z3805,Z3805⟩⟩,⟨⟨(R u80 (R u76 Z801 76) 80),(R Z5288 u109 109),(R u80 (R u76 Z801 76) 80),(R u80 (R u76 Z801 76) 80)⟩,⟨(R (R u36 Z1839 36) u52 52),(R Z5794 u109 109),(R (R u36 Z1839 36) u52 52),(R (R u36 Z1839 36) u52 52)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z6608,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,⟨Z4306,(R (R Z7288 u52 52) u75 75),Z4306,Z4306⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4935,(R Z7639 u88 88),(R u1 Z38 1)⟩,⟨Z1046,(R Z5433 u32 32),Z1046,Z1046⟩,⟨Z2071,Z6008,Z2071,Z2071⟩,⟨Z3331,Z6767,Z3331,Z3331⟩⟩,⟨⟨(R u71 Z319 71),Z5064,(R Z7851 u52 52),(R u71 Z319 71)⟩,⟨(R u28 Z1302 28),(R (R (R (R Z5565 u63 63) u93 93) u109 109) u127 127),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2269,(R Z6202 u75 75),Z2269,Z2269⟩,⟨Z3611,(R Z6881 u52 52),Z3611,Z3611⟩⟩,⟨⟨(R u76 Z587 76),(R (R Z5189 u63 63) u127 127),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1659,(R (R Z5716 u63 63) u127 127),Z1659,Z1659⟩,⟨(R Z2635 u52 52),(R Z6442 u52 52),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3860,Z7154,Z3860,Z3860⟩⟩,⟨⟨(R u65 Z853 65),Z5317,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1920,(R (R Z5817 u109 109) u114 114),Z1920,Z1920⟩,⟨(R u57 Z2944 57),Z6638,(R u57 Z2944 57),(R u57 Z2944 57)⟩,⟨(R (R Z4398 u93 93) u114 114),Z7372,(R (R Z4398 u93 93) u114 114),(R (R Z4398 u93 93) u114 114)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4961 u115 115),(R Z7699 u88 88),(R u65 Z70 65)⟩,⟨Z1087,(R (R Z5472 u63 63) u127 127),Z1087,Z1087⟩,⟨(R u121 Z2123 121),(R Z6036 u75 75),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3386,Z6811,Z3386,Z3386⟩⟩,⟨⟨(R u7 Z337 7),(R Z5096 u114 114),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1359,(R (R Z5600 u32 32) u109 109),Z1359,Z1359⟩,⟨(R Z2320 u46 46),Z6248,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3707,(R Z6899 u52 52),Z3707,Z3707⟩⟩,⟨⟨Z657,(R (R Z5221 u63 63) u127 127),Z657,Z657⟩,⟨(R u36 Z1726 36),(R (R Z5751 u63 63) u127 127),(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨Z2746,Z6492,Z2746,Z2746⟩,⟨Z4114,(R Z7222 u75 75),Z4114,Z4114⟩⟩,⟨⟨Z901,(R Z5341 u32 32),Z901,Z901⟩,⟨Z1959,(R Z5845 u115 115),Z1959,Z1959⟩,⟨(R u121 Z2961 121),Z6678,(R u121 Z2961 121),(R u121 Z2961 121)⟩,⟨Z4548,(R Z7518 u88 88),Z4548,Z4548⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4985 u32 32) u114 114),Z7778,(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1145 7),(R (R Z5507 u63 63) u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2188,Z6090,Z2188,Z2188⟩,⟨Z3491,(R Z6834 u88 88),Z3491,Z3491⟩⟩,⟨⟨(R u65 Z422 65),(R Z5123 u32 32),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R u28 (R Z1419 u12 12) 28) u32 32),(R Z5618 u32 32),(R (R u28 (R Z1419 u12 12) 28) u32 32),(R (R u28 (R Z1419 u12 12) 28) u32 32)⟩,⟨(R (R Z2448 u109 109) u127 127),Z6370,(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩,⟨Z3759,Z6978,Z3759,Z3759⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z5242 u32 32) u115 115),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1802,(R (R Z5773 u63 63) u127 127),Z1802,Z1802⟩,⟨Z2825,(R Z6530 u88 88),Z2825,Z2825⟩,⟨(R (R Z4188 u63 63) u127 127),(R Z7262 u75 75),(R (R Z4188 u63 63) u127 127),(R (R Z4188 u63 63) u127 127)⟩⟩,⟨⟨Z942,Z5375,Z942,Z942⟩,⟨(R u7 Z1984 7),(R (R (R Z5867 u63 63) u115 115) u127 127),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z3032 57),(R Z6709 u52 52),(R u57 Z3032 57),(R u57 Z3032 57)⟩,⟨(R Z4644 u109 109),(R Z7583 u88 88),(R Z4644 u109 109),(R Z4644 u109 109)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33900 ok33900)
