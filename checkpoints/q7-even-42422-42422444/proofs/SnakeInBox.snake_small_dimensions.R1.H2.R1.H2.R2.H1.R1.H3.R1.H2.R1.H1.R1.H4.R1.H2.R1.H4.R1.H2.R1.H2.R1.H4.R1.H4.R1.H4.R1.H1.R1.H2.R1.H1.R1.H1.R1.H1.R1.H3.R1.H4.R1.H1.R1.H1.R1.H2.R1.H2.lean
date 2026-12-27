import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1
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
private def s34337 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 102266124582956) (lf 155653) (lf 155653)) (node (lf 26941055131685) (lf 9150639022727563657306) (lf 26941055131685) (lf 26941055131685)) (node (lf 46734747664404) (lf 1130534363252768862) (lf 46734747664404) (lf 46734747664404)) (node (lf 3195149) (lf 7969876235535350530084) (lf 3195149) (lf 3195149))) (node (node (lf 139275) (lf 8043699249423435006004) (lf 139275) (lf 139275)) (node (lf 3557072917) (lf 134705744805900) (lf 3557072917) (lf 3557072917)) (node (lf 6376087639) (lf 7969903241739952013320) (lf 6376087639) (lf 6376087639)) (node (lf 3195211) (lf 7305793455477668479024) (lf 3195211) (lf 3195211))) (node (node (lf 119859250946194) (lf 126458065109076) (lf 119859250946194) (lf 119859250946194)) (node (lf 13624729795) (lf 1130507970812559392) (lf 13624729795) (lf 13624729795)) (node (lf 61030076604459) (lf 1044953870201716748) (lf 61030076604459) (lf 61030076604459)) (node (lf 981896874993221643) (lf 1044949476315889738) (lf 981896874993221643) (lf 981896874993221643))) (node (node (lf 99517413499043) (lf 8855419045659984740416) (lf 99517413499043) (lf 99517413499043)) (node (lf 43985633099788) (lf 1130512369932877872) (lf 43985633099788) (lf 43985633099788)) (node (lf 2056439) (lf 1044926383350136858) (lf 2056439) (lf 2056439)) (lf 1116978477548617756))) (node (node (node (lf 1597603) (lf 9150449846254446313516) (lf 1597603) (lf 1597603)) (node (lf 130303739076749) (lf 1130491476527284232) (lf 130303739076749) (lf 130303739076749)) (node (lf 53332287348821) (lf 7305604282303086018568) (lf 53332287348821) (lf 53332287348821)) (node (lf 3211543) (lf 1044957170347261988) (lf 3211543) (lf 3211543))) (node (node (lf 5436219409) (lf 1053941275965440052) (lf 5436219409) (lf 5436219409)) (node (lf 34638576115739) (lf 138002265882644) (lf 34638576115739) (lf 34638576115739)) (node (lf 123710025113761) (lf 765688905285664780) (lf 123710025113761) (lf 123710025113761)) (node (lf 864776894657298443) (lf 8781623053369664536624) (lf 864776894657298443) (lf 864776894657298443))) (node (node (lf 120956816408716) (lf 128657893703776) (lf 120956816408716) (lf 120956816408716)) (node (lf 117111747289221) (lf 1130507971080994852) (lf 117111747289221) (lf 117111747289221)) (node (lf 16175177901) (lf 882809985133166612) (lf 16175177901) (lf 16175177901)) (lf 1117012562409111563)) (node (node (lf 11275657378) (lf 1117004865827684428) (lf 11275657378) (lf 11275657378)) (node (lf 8707854109071898132676) (lf 1130517868430622782) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 8121147495) (lf 8781559990880253329434) (lf 8121147495) (lf 8121147495)) (lf 9150359772062875484200))) (node (node (node (lf 11074117765) (lf 1116987273641639980) (lf 11074117765) (lf 11074117765)) (node (lf 1450033) (lf 1130514566271811592) (lf 1450033) (lf 1450033)) (node (lf 52232909905995) (lf 1044926382142177288) (lf 52232909905995) (lf 52232909905995)) (node (lf 3227941) (lf 7674755353052736733222) (lf 3227941) (lf 3227941))) (node (node (lf 10182981059645083369476) (lf 9150639001836842729524) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 4362592315) (lf 1130507970141470742) (lf 4362592315) (lf 4362592315)) (node (lf 802884) (lf 7231817308207136849932) (lf 802884) (lf 802884)) (node (lf 918833285130780683) (lf 1044946176975650878) (lf 918833285130780683) (lf 918833285130780683))) (node (node (lf 10625756967207516225564) (lf 9150539925943575281722) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 5436399625) (lf 1130507971215212582) (lf 5436399625) (lf 5436399625)) (node (lf 1974385) (lf 1071971067906097172) (lf 1974385) (lf 1974385)) (lf 7527082315773431414812)) (node (node (lf 97318121824421) (lf 8634058127770183745620) (lf 97318121824421) (lf 97318121824421)) (node (lf 1071978771065159878) (lf 1130514570432561222) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 2056379) (lf 7674701306558673305632) (lf 2056379) (lf 2056379)) (lf 128654135607336))) (node (node (node (lf 1155085) (lf 119858847760436) (lf 1155085) (lf 1155085)) (node (lf 131954281685164) (lf 1103472078054785036) (lf 131954281685164) (lf 131954281685164)) (node (lf 9224371956382669815962) (lf 7674701293364533772296) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3309873) (lf 7453367404769078444074) (lf 3309873) (lf 3309873))) (node (node (lf 1269787) (lf 123158187999296) (lf 1269787) (lf 1269787)) (node (lf 35738289045536) (lf 1130496975293464602) (lf 35738289045536) (lf 35738289045536)) (node (lf 9076870068535266394278) (lf 7231979437793722482700) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 954865381221548043) (lf 1044949475913236548) (lf 954865381221548043) (lf 954865381221548043))) (node (node (lf 15235063971) (lf 8265060184905422045248) (lf 15235063971) (lf 15235063971)) (node (lf 14698520779) (lf 1103489672254357546) (lf 14698520779) (lf 14698520779)) (node (lf 1085498367919587504) (lf 8191147084731138834454) (lf 1085498367919587504) (lf 1085498367919587504)) (lf 7527109337371195686940)) (node (node (lf 32438747504683) (lf 1035951066443415638) (lf 32438747504683) (lf 32438747504683)) (node (lf 5839167571) (lf 138004280197194) (lf 5839167571) (lf 5839167571)) (node (lf 3187075) (lf 1044949473497317408) (lf 3187075) (lf 3187075)) (lf 8634058103580927934504)))) (node (node (node (node (lf 155659) (lf 11543429164) (lf 155659) (lf 155659)) (node (lf 216197523944275980) (lf 9150666047623862812768) (lf 216197523944275980) (lf 216197523944275980)) (node (lf 1098997070630109380) (lf 7231754255613330292744) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 3326221) (lf 7453376408669798318116) (lf 3326221) (lf 3326221))) (node (node (lf 385031) (lf 8855355988668131672116) (lf 385031) (lf 385031)) (node (lf 16376045732) (lf 137999446966292) (lf 16376045732) (lf 16376045732)) (node (lf 15034212570) (lf 7969930263337716285448) (lf 15034212570) (lf 15034212570)) (node (lf 3342667) (lf 1044942877501194288) (lf 3342667) (lf 3342667))) (node (node (lf 15944730714125) (lf 14630469718) (lf 15944730714125) (lf 15944730714125)) (node (lf 15235375299) (lf 1130514567882424352) (lf 15235375299) (lf 15235375299)) (node (lf 60480320782378) (lf 127553415331860) (lf 60480320782378) (lf 60480320782378)) (node (lf 116554004594699) (lf 8781623070961850581072) (lf 116554004594699) (lf 116554004594699))) (node (node (lf 99517413499013) (lf 8855473088855513284672) (lf 99517413499013) (lf 99517413499013)) (node (lf 121510062301387) (lf 1103500667773452336) (lf 121510062301387) (lf 121510062301387)) (node (lf 2056419) (lf 7453277323980437848090) (lf 2056419) (lf 2056419)) (lf 8634085118581622439964))) (node (node (node (lf 1409359877) (lf 8633995055385167888428) (lf 1409359877) (lf 1409359877)) (node (lf 1062944631225090188) (lf 1130494775062216712) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 66526963769431) (lf 8781343808202534502408) (lf 66526963769431) (lf 66526963769431)) (node (lf 3162395) (lf 7453277330577507614758) (lf 3162395) (lf 3162395))) (node (node (lf 1812127763) (lf 8486484157588052852788) (lf 1812127763) (lf 1812127763)) (node (lf 34088820293658) (lf 134705073340436) (lf 34088820293658) (lf 34088820293658)) (node (lf 1013431976714764448) (lf 891789696731086860) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 1008892084880637963) (lf 7674728344649111994430) (lf 1008892084880637963) (lf 1008892084880637963))) (node (node (lf 4228128799) (lf 131956831289446) (lf 4228128799) (lf 4228128799)) (node (lf 116561454579844) (lf 1130514568150859812) (lf 116561454579844) (lf 116561454579844)) (node (lf 62129856929895) (lf 972885277557686292) (lf 62129856929895) (lf 62129856929895)) (lf 1053968763756265483)) (node (node (lf 15436406946) (lf 9150593979034708475980) (lf 15436406946) (lf 15436406946)) (node (lf 8707854107422429315212) (lf 138004280098878) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7986798679) (lf 7231862355198526914592) (lf 7986798679) (lf 7986798679)) (lf 7822230227550390878248))) (node (node (node (lf 188423) (lf 8634085127377715462188) (lf 188423) (lf 188423)) (node (lf 62126769446953) (lf 1130522262853320712) (lf 62126769446953) (lf 62126769446953)) (node (lf 51683154083914) (lf 7674611221371986198536) (lf 51683154083914) (lf 51683154083914)) (node (lf 3227943) (lf 8781559997477323096102) (lf 3227943) (lf 3227943))) (node (node (lf 1252047976952643590) (lf 116560715481146) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 4228341791) (lf 1103492969447112726) (lf 4228341791) (lf 4228341791)) (node (lf 1892455) (lf 6272631652368769122316) (lf 1892455) (lf 1892455)) (node (lf 1080962874132037643) (lf 8781587032269226901566) (lf 1080962874132037643) (lf 1080962874132037643))) (node (node (lf 15100813469) (lf 8265123232001670463546) (lf 15100813469) (lf 15100813469)) (node (lf 5973254153) (lf 1103492970520854566) (lf 5973254153) (lf 5973254153)) (node (lf 62129789599792) (lf 7453178242589612261398) (lf 62129789599792) (lf 62129789599792)) (lf 9150395794262824747036)) (node (node (lf 128104984289447) (lf 8855446078252865290324) (lf 128104984289447) (lf 128104984289447)) (node (lf 5436448785) (lf 1103503967784779846) (lf 5436448785) (lf 5436448785)) (node (lf 2007261) (lf 7453367399271520305184) (lf 2007261) (lf 2007261)) (lf 8633913988392851816488))) (node (node (node (lf 81000833945388945089052676) (lf 131953475846196) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 3959857203) (lf 1130496974353940492) (lf 3959857203) (lf 3959857203)) (node (lf 14832853149) (lf 7453367386077380771848) (lf 14832853149) (lf 14832853149)) (node (lf 3277113) (lf 7674755355251759988778) (lf 3277113) (lf 3277113))) (node (node (lf 85231410240267290920763402) (lf 136352327729216) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12953567392) (lf 1103492969715548186) (lf 12953567392) (lf 12953567392)) (node (lf 9076870067985174806694) (lf 7674728317161321299980) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 918839882200645643) (lf 8781650085962545086532) (lf 918839882200645643) (lf 918839882200645643))) (node (node (lf 12013887651) (lf 8043735284817523802176) (lf 12013887651) (lf 12013887651)) (node (lf 129207314784459) (lf 1130514568553513002) (lf 129207314784459) (lf 129207314784459)) (node (lf 974947) (lf 8191210135125922136086) (lf 974947) (lf 974947)) (lf 8043645193033766928412)) (node (node (lf 90068884478223274941366282) (lf 1053968763756265558) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 6107619411) (lf 1103503968455868496) (lf 6107619411) (lf 6107619411)) (node (lf 3252619) (lf 7231871364596804927524) (lf 3252619) (lf 3252619)) (lf 8855473075661373751336)))) (node (node (node (node (lf 548883) (lf 128654404042796) (lf 548883) (lf 548883)) (node (lf 26391299260428) (lf 1103458883646619656) (lf 26391299260428) (lf 26391299260428)) (node (lf 52232775720983) (lf 8781280757807751200776) (lf 52232775720983) (lf 52232775720983)) (node (lf 3260687) (lf 1044943976207532068) (lf 3260687) (lf 3260687))) (node (node (lf 2214731789) (lf 8265096207105371308084) (lf 2214731789) (lf 2214731789)) (node (lf 8120705065) (lf 138000118136852) (lf 8120705065) (lf 8120705065)) (node (lf 53332689952801) (lf 1044953869933281288) (lf 53332689952801) (lf 53332689952801)) (node (lf 3285391) (lf 8191246178216592326704) (lf 3285391) (lf 3285391))) (node (node (lf 15944663597068) (lf 16107044950) (lf 15944663597068) (lf 15944663597068)) (node (lf 46734412128323) (lf 134705744969760) (lf 46734412128323) (lf 46734412128323)) (node (lf 9224444023324234498218) (lf 882795691481792532) (lf 9224444023324234498218) (lf 9224444023324234498218)) (node (lf 1117009263874179083) (lf 1044957173836922968) (lf 1117009263874179083) (lf 1117009263874179083))) (node (node (lf 810740302977712260) (lf 8265096220299510841420) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 121509793849485) (lf 138004279984176) (lf 121509793849485) (lf 121509793849485)) (node (lf 1859763) (lf 7969876230037792391194) (lf 1859763) (lf 1859763)) (lf 8855491083462813499420))) (node (node (node (lf 2483134469) (lf 8486457131592242069548) (lf 2483134469) (lf 2483134469)) (node (lf 4228259887) (lf 1130500272620437512) (lf 4228259887) (lf 4228259887)) (node (lf 8120901717) (lf 7305649318299359805448) (lf 8120901717) (lf 8120901717)) (node (lf 3293467) (lf 7305793449980110340134) (lf 3293467) (lf 3293467))) (node (node (lf 12013723795) (lf 8486511179185817124916) (lf 12013723795) (lf 12013723795)) (node (lf 105015911276699) (lf 138004682096660) (lf 105015911276699) (lf 105015911276699)) (node (lf 1859683) (lf 999876089398591500) (lf 1859683) (lf 1859683)) (node (lf 11274616843) (lf 7453376422963449479230) (lf 11274616843) (lf 11274616843))) (node (node (lf 6375596059) (lf 136355548954736) (lf 6375596059) (lf 6375596059)) (node (lf 6912925767) (lf 1103503965503078436) (lf 6912925767) (lf 6912925767)) (node (lf 7449960551) (lf 909835981346619412) (lf 7449960551) (lf 7449960551)) (lf 92369446043676)) (node (node (lf 22542605918217) (lf 9150666036628746534988) (lf 22542605918217) (lf 22542605918217)) (node (lf 1827025) (lf 1103492972534120516) (lf 1827025) (lf 1827025)) (node (lf 136905775456473) (lf 1044926383752790048) (lf 136905775456473) (lf 136905775456473)) (lf 102265856147496))) (node (node (node (lf 2751602697) (lf 9150620983040286703660) (lf 2751602697) (lf 2751602697)) (node (lf 91882494649641645491191824) (lf 138004279656456) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 423388398255423514) (lf 7305703361494888349704) (lf 423388398255423514) (lf 423388398255423514)) (node (lf 3162411) (lf 1044957170481479718) (lf 3162411) (lf 3162411))) (node (node (lf 14563942551) (lf 126456320278586) (lf 14563942551) (lf 14563942551)) (node (lf 12886466746) (lf 1103500666028621846) (lf 12886466746) (lf 12886466746)) (node (lf 128108608643271) (lf 7453232280287582666764) (lf 128108608643271) (lf 128108608643271)) (node (lf 12885426187) (lf 1071984267414585406) (lf 12885426187) (lf 12885426187))) (node (node (lf 1335331) (lf 9150566947541339553850) (lf 1335331) (lf 1335331)) (node (lf 50032947060803) (lf 1103500667102363686) (lf 50032947060803) (lf 50032947060803)) (node (lf 132507192074449) (lf 1044923084546768918) (lf 132507192074449) (lf 132507192074449)) (lf 116558702215196)) (node (node (lf 128104447385737) (lf 9150621005030519259220) (lf 128104447385737) (lf 128104447385737)) (node (lf 62128917192721) (lf 1103512763877933126) (lf 62128917192721) (lf 62128917192721)) (node (lf 7986864191) (lf 7453376406470775062560) (lf 7986864191) (lf 7986864191)) (lf 9150503887250951602216))) (node (node (node (lf 112710479093893) (lf 8043645206227906461748) (lf 112710479093893) (lf 112710479093893)) (node (lf 12550840499) (lf 1103490769752735756) (lf 12550840499) (lf 12550840499)) (node (lf 14832804045) (lf 1044942874816839688) (lf 14832804045) (lf 14832804045)) (node (lf 3309887) (lf 8781559999676346351658) (lf 3309887) (lf 3309887))) (node (node (lf 102814874558611) (lf 123158993305676) (lf 102814874558611) (lf 102814874558611)) (node (lf 4765294659) (lf 1130525562596212762) (lf 4765294659) (lf 4765294659)) (node (lf 136905372803241) (lf 7674737324360576057356) (lf 136905372803241) (lf 136905372803241)) (node (lf 1008911876090232843) (lf 1044949476047454278) (lf 1008911876090232843) (lf 1008911876090232843))) (node (node (lf 3557072931) (lf 981890277923536960) (lf 3557072931) (lf 3557072931)) (node (lf 1053962173263995074) (lf 1130522265135022122) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 811059) (lf 7969885235038023893014) (lf 811059) (lf 811059)) (lf 8633995046589074866204)) (node (node (lf 129205167038635) (lf 1117024657037197398) (lf 129205167038635) (lf 129205167038635)) (node (lf 14698569923) (lf 1103512764549021776) (lf 14698569923) (lf 14698569923)) (node (lf 3318163) (lf 7969759141945038684196) (lf 3318163) (lf 3318163)) (lf 98967589650476)))) (node (node (node (node (lf 1335429) (lf 7527109346167288709164) (lf 1335429) (lf 1335429)) (node (lf 95119232770189) (lf 1103464381204840456) (lf 95119232770189) (lf 95119232770189)) (node (lf 52232641372183) (lf 7305586267904576503816) (lf 52232641372183) (lf 52232641372183)) (node (lf 3195157) (lf 8191291207615796346916) (lf 3195157) (lf 3195157))) (node (node (lf 3288473609) (lf 9150539922645040398388) (lf 3288473609) (lf 3288473609)) (node (lf 171531867521064) (lf 138001460477972) (lf 171531867521064) (lf 171531867521064)) (node (lf 53332622835744) (lf 693631310173995020) (lf 53332622835744) (lf 53332622835744)) (node (lf 3187075) (lf 8781560002974881234992) (lf 3187075) (lf 3187075))) (node (node (lf 121506840682637) (lf 128657491050586) (lf 121506840682637) (lf 121506840682637)) (node (lf 696389) (lf 1130496975964553252) (lf 696389) (lf 696389)) (node (lf 16175177963) (lf 909818389160312852) (lf 16175177963) (lf 16175177963)) (lf 1008926169741606923)) (node (node (lf 88859811084653856798556166) (lf 981896874993303628) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 121510062301325) (lf 1130511271360757822) (lf 121510062301325) (lf 121510062301325)) (node (lf 2007253) (lf 7674755346455666966554) (lf 2007253) (lf 2007253)) (lf 774711500656181288))) (node (node (node (lf 4630814725) (lf 981879282807259180) (lf 4630814725) (lf 4630814725)) (node (lf 7449468971) (lf 1130511267736879112) (lf 7449468971) (lf 7449468971)) (node (lf 16711885013) (lf 7231871349203642138632) (lf 16711885013) (lf 16711885013)) (node (lf 3244321) (lf 7453376409769309945894) (lf 3244321) (lf 3244321))) (node (node (lf 945853788618670227) (lf 8634112153373526245428) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 1126004372998078618) (lf 1130493676490096662) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 15772475619) (lf 1044917586317459468) (lf 15772475619) (lf 15772475619)) (node (lf 1053936877918584843) (lf 1044943977952362558) (lf 1053936877918584843) (lf 1053936877918584843))) (node (node (lf 1318945) (lf 8633941019886220738618) (lf 1318945) (lf 1318945)) (node (lf 5436399685) (lf 1130534359360454692) (lf 5436399685) (lf 5436399685)) (node (lf 16175194347) (lf 972888576092618772) (lf 16175194347) (lf 16175194347)) (lf 7822194192156302082076)) (node (node (lf 3288670245) (lf 1053958868151484500) (lf 3288670245) (lf 3288670245)) (node (lf 1958091) (lf 134705745264708) (lf 1958091) (lf 1958091)) (node (lf 1121531563521933528) (lf 7969786161343779700768) (lf 1121531563521933528) (lf 1121531563521933528)) (lf 11274993704))) (node (node (node (lf 106507) (lf 105565196386356) (lf 106507) (lf 106507)) (node (lf 132504104607917) (lf 137998104690700) (lf 132504104607917) (lf 132504104607917)) (node (lf 9224371956933029675210) (lf 1044931879700398088) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3309867) (lf 7453340383171314171946) (lf 3309867) (lf 3309867))) (node (node (lf 118757994446984) (lf 112163071557696) (lf 118757994446984) (lf 118757994446984)) (node (lf 4362592305) (lf 1130534358420930582) (lf 4362592305) (lf 4362592305)) (node (lf 127008828350631) (lf 7969759128750899150860) (lf 127008828350631) (lf 127008828350631)) (node (lf 15704342539) (lf 1044943978355015748) (lf 15704342539) (lf 15704342539))) (node (node (lf 3422904355) (lf 8855473085556978401338) (lf 3422904355) (lf 3422904355)) (node (lf 12175328511995280900106) (lf 1103512761730449446) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 132507057856689) (lf 7453250300183650320406) (lf 132507057856689) (lf 132507057856689)) (lf 128653330300956)) (node (node (lf 1044928033423917192) (lf 1035947767908483158) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 16175079633) (lf 1103500669518282826) (lf 16175079633) (lf 16175079633)) (node (lf 7919747134) (lf 8191264183819008819232) (lf 7919747134) (lf 7919747134)) (lf 1035920280117755944))) (node (node (node (lf 112160656171140) (lf 8855301945472603127860) (lf 112160656171140) (lf 112160656171140)) (node (lf 12550824083) (lf 1130517865075179532) (lf 12550824083) (lf 12550824083)) (node (lf 1826911) (lf 7969885227341442498568) (lf 1826911) (lf 1826911)) (node (lf 3260743) (lf 7305766433879904206896) (lf 3260743) (lf 3260743))) (node (node (lf 102265051635858) (lf 136353133035596) (lf 102265051635858) (lf 102265051635858)) (node (lf 5570650179) (lf 1130493677161185312) (lf 5570650179) (lf 5570650179)) (node (lf 136355080093864) (lf 7969903243938975268876) (lf 136355080093864) (lf 136355080093864)) (node (lf 1080969471201902603) (lf 8781623065464292442182) (lf 1080969471201902603) (lf 1080969471201902603))) (node (node (lf 3557072901) (lf 1116998268757917760) (lf 3557072901) (lf 3557072901)) (node (lf 42336231399437) (lf 1130534359763107882) (lf 42336231399437) (lf 42336231399437)) (node (lf 2056437) (lf 1044957169407737878) (lf 2056437) (lf 2056437)) (lf 9150539909450900865052)) (node (node (lf 128655344107691) (lf 9150593986731289870426) (lf 128655344107691) (lf 128655344107691)) (node (lf 48933972254741) (lf 134705745428568) (lf 48933972254741) (lf 48933972254741)) (node (lf 3227913) (lf 7453340379872779288612) (lf 3227913) (lf 3227913)) (lf 8043591158634331406380))))) (node (node (node (node (node (lf 286725) (lf 105564659515436) (lf 286725) (lf 286725)) (node (lf 26941055131661) (lf 8634112177562782056544) (lf 26941055131661) (lf 26941055131661)) (node (lf 48384216432660) (lf 134706148212846) (lf 48384216432660) (lf 48384216432660)) (node (lf 3244301) (lf 8191237164420267802660) (lf 3244301) (lf 3244301))) (node (node (lf 253969) (lf 8265060178308352278580) (lf 253969) (lf 253969)) (node (lf 29140413874196) (lf 1130534357749841932) (lf 29140413874196) (lf 29140413874196)) (node (lf 6376054815) (lf 8191264170624869285896) (lf 6376054815) (lf 6376054815)) (node (lf 3244363) (lf 7453367408067613327408) (lf 3244363) (lf 3244363))) (node (node (lf 1286173) (lf 128657088397396) (lf 1286173) (lf 1286173)) (node (lf 14161600707) (lf 1103489671583268896) (lf 14161600707) (lf 14161600707)) (node (lf 58830516477995) (lf 1044957168736649228) (lf 58830516477995) (lf 58830516477995)) (node (lf 1008918473160097803) (lf 1044953874362466378) (lf 1008918473160097803) (lf 1008918473160097803))) (node (node (lf 99517413531813) (lf 8634085138372831739968) (lf 99517413531813) (lf 99517413531813)) (node (lf 42336164282380) (lf 1130514568956166192) (lf 42336164282380) (lf 42336164282380)) (node (lf 2023651) (lf 7453250302382673575962) (lf 2023651) (lf 2023651)) (lf 8634058096983858167836))) (node (node (node (lf 106663500726404) (lf 7822338316140471222316) (lf 106663500726404) (lf 106663500726404)) (node (lf 792728653582860428) (lf 1103472077786349576) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 5973401685) (lf 7453178234893030866952) (lf 5973401685) (lf 5973401685)) (node (lf 3227927) (lf 7453250308979743342630) (lf 3227927) (lf 3227927))) (node (node (lf 1204243) (lf 1080962874132316212) (lf 1204243) (lf 1204243)) (node (lf 34638576050203) (lf 134704133701652) (lf 34638576050203) (lf 34638576050203)) (node (lf 123709890896033) (lf 792710503452540940) (lf 123709890896033) (lf 123709890896033)) (node (lf 918820090991050763) (lf 1044957171152568368) (lf 918820090991050763) (lf 918820090991050763))) (node (node (lf 120957017759884) (lf 131956428636256) (lf 120957017759884) (lf 120957017759884)) (node (lf 116561924366530) (lf 1103489671851704356) (lf 116561924366530) (lf 116561924366530)) (node (lf 15906480301) (lf 909831583300042772) (lf 15906480301) (lf 15906480301)) (lf 1035951066443415563)) (node (node (lf 126455112851618) (lf 8634058123372137234508) (lf 126455112851618) (lf 126455112851618)) (node (lf 8117504253868195217548) (lf 1130522266477199422) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 8121147479) (lf 1044953871141240858) (lf 8121147479) (lf 8121147479)) (lf 98967321215016))) (node (node (node (lf 13221601413) (lf 8634058105779951190060) (lf 13221601413) (lf 13221601413)) (node (lf 35737416605737) (lf 1103496267042521096) (lf 35737416605737) (lf 35737416605737)) (node (lf 52232909905947) (lf 8781397851398063046664) (lf 52232909905947) (lf 52232909905947)) (node (lf 3309861) (lf 7969903258232626429990) (lf 3309861) (lf 3309861))) (node (node (lf 1237015) (lf 9150666023434607001652) (lf 1237015) (lf 1237015)) (node (lf 4362592303) (lf 1103489670912180246) (lf 4362592303) (lf 4362592303)) (node (lf 802852) (lf 7453178237092054122508) (lf 802852) (lf 802852)) (node (lf 954862082686615563) (lf 7969930293024530235454) (lf 954862082686615563) (lf 954862082686615563))) (node (node (lf 10625756967207516225552) (lf 981886979388653626) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 5973270537) (lf 1103489671985922086) (lf 5973270537) (lf 5973270537)) (node (lf 62129856716849) (lf 127557845057556) (lf 62129856716849) (lf 62129856716849)) (lf 7822230220953321111580)) (node (node (lf 92919941079177) (lf 8855419056655101018196) (lf 92919941079177) (lf 92919941079177)) (node (lf 1712209) (lf 1103496271203270726) (lf 1712209) (lf 1712209)) (node (lf 2056429) (lf 7969849211738563002400) (lf 2056429) (lf 2056429)) (lf 131952670539816))) (node (node (node (lf 24740957921293) (lf 123157382692916) (lf 24740957921293) (lf 24740957921293)) (node (lf 131954281685160) (lf 1130493675819008012) (lf 131954281685160) (lf 131954281685160)) (node (lf 15101305051) (lf 7969849198544423469064) (lf 15101305051) (lf 15101305051)) (node (lf 3178809) (lf 7674728333653995716650) (lf 3178809) (lf 3178809))) (node (node (lf 50029725442067) (lf 126456722931776) (lf 50029725442067) (lf 50029725442067)) (node (lf 106115691323553) (lf 1130500273828397082) (lf 106115691323553) (lf 106115691323553)) (node (lf 8781695141208057757862) (lf 7453340366678639755276) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 1008908577555300359) (lf 8191327254005001420868) (lf 1008908577555300359) (lf 1008908577555300359))) (node (node (lf 11476983971) (lf 8633995066380284166208) (lf 11476983971) (lf 11476983971)) (node (lf 15772262603) (lf 1103490771766001706) (lf 15772262603) (lf 15772262603)) (node (lf 1085498367919390896) (lf 7305766419586253045782) (lf 1085498367919390896) (lf 1085498367919390896)) (lf 8043618171436002656284)) (node (node (lf 58827831877675) (lf 1053965465221333078) (lf 58827831877675) (lf 58827831877675)) (node (lf 6107603027) (lf 1130534361910591562) (lf 6107603027) (lf 6107603027)) (node (lf 3195139) (lf 8191327234213792120864) (lf 3195139) (lf 3195139)) (lf 8634085125178692206632)))) (node (node (node (node (lf 286731) (lf 119858310889516) (lf 286731) (lf 286731)) (node (lf 26391299309604) (lf 9150639029324633423974) (lf 26391299309604) (lf 26391299309604)) (node (lf 1098999269653364932) (lf 7305541231908302716936) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 3162383) (lf 7674737337554715590692) (lf 3162383) (lf 3162383))) (node (node (lf 385055) (lf 9150503893848021368884) (lf 385055) (lf 385055)) (node (lf 4362510377) (lf 134701180551188) (lf 4362510377) (lf 4362510377)) (node (lf 1843297) (lf 8191291192222633558024) (lf 1843297) (lf 1843297)) (node (lf 3342673) (lf 7453376415266868084784) (lf 3342673) (lf 3342673))) (node (node (lf 18143888187405) (lf 15033172054) (lf 18143888187405) (lf 18143888187405)) (node (lf 8338874188302428700867) (lf 1130517866417356832) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 58830449360938) (lf 909811792090447892) (lf 58830449360938) (lf 58830449360938)) (node (lf 981901273039798283) (lf 1044957173300052048) (lf 981901273039798283) (lf 981901273039798283))) (node (node (lf 6641602578041397330052) (lf 8855491103254022799424) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 114912724082829) (lf 1130522265537675312) (lf 114912724082829) (lf 114912724082829)) (node (lf 2056403) (lf 7453340374375221149722) (lf 2056403) (lf 2056403)) (lf 9150593952646429409308))) (node (node (node (lf 2483101701) (lf 9150503889449974857772) (lf 2483101701) (lf 2483101701)) (node (lf 1062946280693858444) (lf 1103475376321282056) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 8120901719) (lf 7453205256490795139080) (lf 8120901719) (lf 8120901719)) (node (lf 3195163) (lf 1044931881713664038) (lf 3195163) (lf 3195163))) (node (node (lf 3422773267) (lf 8634058110177997701172) (lf 3422773267) (lf 3422773267)) (node (lf 34088820228122) (lf 138003608223764) (lf 34088820228122) (lf 34088820228122)) (node (lf 1013431976714698912) (lf 909804095509004300) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 1053928081825431563) (lf 7969876249829001691198) (lf 1053928081825431563) (lf 1053928081825431563))) (node (node (lf 6375612447) (lf 136354877866086) (lf 6375612447) (lf 6375612447)) (node (lf 116561924366468) (lf 1103496268921569316) (lf 116561924366468) (lf 116561924366468)) (node (lf 7584211051) (lf 999906875724562452) (lf 7584211051) (lf 7584211051)) (lf 1117019159478976523)) (node (node (lf 1384489) (lf 8634112166567665778764) (lf 1384489) (lf 1384489)) (node (lf 8707854109071898083468) (lf 1130534361105285182) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16712130791) (lf 7453223284083444187168) (lf 16712130791) (lf 16712130791)) (lf 810740297675210792))) (node (node (node (lf 319495) (lf 9150593961442522431532) (lf 319495) (lf 319495)) (node (lf 91880723694654925561987088) (lf 1103503963624030216) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 51683154083866) (lf 1044928581165465608) (lf 51683154083866) (lf 51683154083866)) (node (lf 3260711) (lf 8191291208715307974694) (lf 3260711) (lf 3260711))) (node (node (lf 10256777031044682629126) (lf 12482953274) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 11732417495893935505438) (lf 1130514567211335702) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 61029808136231) (lf 7453223273088327909388) (lf 61029808136231) (lf 61029808136231)) (node (lf 1116991671687872519) (lf 8191327250706466537534) (lf 1116991671687872519) (lf 1116991671687872519))) (node (node (lf 123708011454621) (lf 8486484160886587736122) (lf 123708011454621) (lf 123708011454621)) (node (lf 5973352457) (lf 1130514568285077542) (lf 5973352457) (lf 5973352457)) (node (lf 7583957040) (lf 8191048005539336503318) (lf 7583957040) (lf 7583957040)) (lf 102265050841116)) (node (node (lf 128104447402121) (lf 9150593983432754987092) (lf 128104447402121) (lf 128104447402121)) (node (lf 62128917192781) (lf 1130525565549002822) (lf 62128917192781) (lf 62128917192781)) (node (lf 1941725) (lf 7969876233336327274528) (lf 1941725) (lf 1941725)) (lf 8633941009990616088616))) (node (node (node (lf 81000834017446539126980612) (lf 136351522422836) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3557187619) (lf 1130500272888872972) (lf 3557187619) (lf 3557187619)) (node (lf 15101305045) (lf 7674728314962298044424) (lf 15101305045) (lf 15101305045)) (node (lf 3211583) (lf 7969903260431649685546) (lf 3211583) (lf 3211583))) (node (node (lf 85232590831888008332066826) (lf 116561923440716) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 106115624206496) (lf 1130514567479771162) (lf 106115624206496) (lf 106115624206496)) (node (lf 136905372803303) (lf 7969876222341210996748) (lf 136905372803303) (lf 136905372803303)) (node (lf 954868679756480523) (lf 1071984267817238596) (lf 954868679756480523) (lf 954868679756480523))) (node (node (lf 15235113123) (lf 8265096213702441074752) (lf 15235113123) (lf 15235113123)) (node (lf 14698504387) (lf 1103496269324222506) (lf 14698504387) (lf 14698504387)) (node (lf 974931) (lf 1044939577221431318) (lf 974931) (lf 974931)) (lf 8486367050803601473564)) (node (node (lf 90068884532267570048622602) (lf 1080990361923141718) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 14698586323) (lf 1130525566220091472) (lf 14698586323) (lf 14698586323)) (node (lf 3260675) (lf 7453232293481722200100) (lf 3260675) (lf 3260675)) (lf 8855491090059883266088)))) (node (node (node (node (lf 548899) (lf 131952938975276) (lf 548899) (lf 548899)) (node (lf 97318390292645) (lf 1130480481410842632) (lf 97318390292645) (lf 97318390292645)) (node (lf 48934106488855) (lf 909801896485748744) (lf 48934106488855) (lf 48934106488855)) (node (lf 3293455) (lf 7674755351953225105444) (lf 3293455) (lf 3293455))) (node (node (lf 3288473613) (lf 8486457135990288580660) (lf 3288473613) (lf 3288473613)) (node (lf 171528109326376) (lf 134701985955860) (lf 171528109326376) (lf 171528109326376)) (node (lf 53332287299617) (lf 8781623031379431981064) (lf 53332287299617) (lf 53332287299617)) (node (lf 3309935) (lf 7674755358550294872112) (lf 3309935) (lf 3309935))) (node (node (lf 17594132365324) (lf 16643981398) (lf 17594132365324) (lf 17594132365324)) (node (lf 5704818755) (lf 1130534359092019232) (lf 5704818755) (lf 5704818755)) (node (lf 9224444023324234301610) (lf 909817289648668692) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 123151745466379) (lf 1071984269159415896) (lf 123151745466379) (lf 123151745466379))) (node (node (lf 810742502000967812) (lf 8486457149184428113996) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 121510062301381) (lf 1103512762401538096) (lf 121510062301381) (lf 121510062301381)) (node (lf 1728691) (lf 1044942876024799258) (lf 1728691) (lf 1728691)) (lf 9150638988642703196188))) (node (node (node (lf 4630618117) (lf 8634031084182186917932) (lf 4630618117) (lf 4630618117)) (node (lf 7449485359) (lf 1103486371437723656) (lf 7449485359) (lf 7449485359)) (node (lf 8120967257) (lf 7453223270889304653832) (lf 8120967257) (lf 8120967257)) (node (lf 3326235) (lf 7453367402570055188518) (lf 3326235) (lf 3326235))) (node (node (lf 14161207443) (lf 8634085131775761973300) (lf 14161207443) (lf 14161207443)) (node (lf 105015911211163) (lf 1130488178931875862) (lf 105015911211163) (lf 105015911211163)) (node (lf 843875) (lf 127552744226828) (lf 843875) (lf 843875)) (node (lf 1116985074618007563) (lf 7674737351848366751806) (lf 1116985074618007563) (lf 1116985074618007563))) (node (node (lf 4228112407) (lf 864793388808405050) (lf 4228112407) (lf 4228112407)) (node (lf 12027736550504384708614) (lf 1130525563267301412) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7449960495) (lf 936857579513495572) (lf 7449960495) (lf 7449960495)) (lf 8633832917002489233436)) (node (node (lf 3288670247) (lf 981901273039814740) (lf 3288670247) (lf 3288670247)) (node (lf 1958097) (lf 1103496271069052996) (lf 1958097) (lf 1958097)) (node (lf 1121531563521933528) (lf 7453250305681208459296) (lf 1121531563521933528) (lf 1121531563521933528)) (lf 105564391079976))) (node (node (node (lf 9740061023700435124228) (lf 9150638997438796218412) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 91882494649641645491159056) (lf 1103512759717183496) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 122610379350171) (lf 7453277314084833198088) (lf 122610379350171) (lf 122610379350171)) (node (lf 3195179) (lf 7453277332776530870314) (lf 3195179) (lf 3195179))) (node (node (lf 14563860617) (lf 128655343566906) (lf 14563860617) (lf 14563860617)) (node (lf 1573055) (lf 1130522263792844822) (lf 1573055) (lf 1573055)) (node (lf 131407277777095) (lf 1044926382410612748) (lf 131407277777095) (lf 131407277777095)) (node (lf 704523) (lf 7674737355146901635140) (lf 704523) (lf 704523))) (node (node (lf 2617548835) (lf 8634085135074296856634) (lf 2617548835) (lf 2617548835)) (node (lf 58829979623499) (lf 1130525563401519142) (lf 58829979623499) (lf 58829979623499)) (node (lf 132507192074417) (lf 7453223278585886048278) (lf 132507192074417) (lf 132507192074417)) (lf 10469687324)) (node (node (lf 128104984289417) (lf 8855491114249139077204) (lf 128104984289417) (lf 128104984289417)) (node (lf 12396716473473078755344) (lf 1130534361642156102) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 7986733119) (lf 7969885240535582031904) (lf 7986733119) (lf 7986733119)) (lf 8486457129393218813992))) (node (node (node (lf 112711552835717) (lf 8265006135112823734324) (lf 112711552835717) (lf 112711552835717)) (node (lf 12148170915) (lf 1130512367516958732) (lf 12148170915) (lf 12148170915)) (node (lf 14832803997) (lf 8781532959386884407304) (lf 14832803997) (lf 14832803997)) (node (lf 3350935) (lf 1044953872214982698) (lf 3350935) (lf 3350935))) (node (node (lf 120407060603027) (lf 126457528238156) (lf 120407060603027) (lf 120407060603027)) (node (lf 5033730115) (lf 138004279803930) (lf 5033730115) (lf 5033730115)) (node (lf 136355549880550) (lf 7969885229540465754124) (lf 136355549880550) (lf 136355549880550)) (node (lf 1053947873035026439) (lf 8781587036667273412678) (lf 1053947873035026439) (lf 1053947873035026439))) (node (node (lf 3020234789) (lf 1008911876090413120) (lf 3020234789) (lf 3020234789)) (node (lf 1679437) (lf 1130525563669954602) (lf 1679437) (lf 1679437)) (node (lf 679987) (lf 1044946174291296278) (lf 679987) (lf 679987)) (lf 9150503880653881835548)) (node (node (lf 129205167022243) (lf 8486511200076538052698) (lf 129205167022243) (lf 129205167022243)) (node (lf 14698569875) (lf 1130534362313244752) (lf 14698569875) (lf 14698569875)) (node (lf 3350935) (lf 8191120070829955956772) (lf 3350935) (lf 3350935)) (lf 7084360466799689891884)))) (node (node (node (node (lf 1597573) (lf 8043618180232095678508) (lf 1597573) (lf 1597573)) (node (lf 97318390243469) (lf 1130485978969063432) (lf 97318390243469) (lf 97318390243469)) (node (lf 4353854988144777773126) (lf 7453160220494521352200) (lf 4353854988144777773126) (lf 4353854988144777773126)) (node (lf 3227925) (lf 1044949473765752868) (lf 3227925) (lf 3227925))) (node (node (lf 5435957257) (lf 981883680853770292) (lf 5435957257) (lf 5435957257)) (node (lf 1405189058732654632) (lf 134703328296980) (lf 1405189058732654632) (lf 1405189058732654632)) (node (lf 53332220182560) (lf 720652908340871180) (lf 53332220182560) (lf 53332220182560)) (node (lf 3219847) (lf 7969930285327948841008) (lf 3219847) (lf 3219847))) (node (node (lf 87971467575436) (lf 131956025983066) (lf 87971467575436) (lf 87971467575436)) (node (lf 5704884293) (lf 1103478676735262756) (lf 5704884293) (lf 5704884293)) (node (lf 15906726093) (lf 909820588183601172) (lf 15906726093) (lf 15906726093)) (lf 1035947767908483083)) (node (node (lf 10847144907794660253702) (lf 1008918473160179788) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 130306155323533) (lf 1130512370872401982) (lf 130306155323533) (lf 130306155323533)) (node (lf 2007221) (lf 7969903251635556663322) (lf 2007221) (lf 2007221)) (lf 8043555127638289121320))) (node (node (node (lf 9463472261) (lf 1008900880974135340) (lf 9463472261) (lf 9463472261)) (node (lf 4228243495) (lf 1103490769484300296) (lf 4228243495) (lf 4228243495)) (node (lf 16711950553) (lf 7305658325498614562824) (lf 16711950553) (lf 16711950553)) (node (lf 3277089) (lf 7674737338654227218470) (lf 3277089) (lf 3277089))) (node (node (lf 46732801187861) (lf 8855473082258443518004) (lf 46732801187861) (lf 46732801187861)) (node (lf 1126004372998013082) (lf 1130494776001740822) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 15504007363) (lf 6051225687487578062860) (lf 15504007363) (lf 15504007363)) (node (lf 1080958476085461003) (lf 8781541996272953114686) (lf 1080958476085461003) (lf 1080958476085461003))) (node (node (lf 53330676293661) (lf 8855301948771138011194) (lf 53330676293661) (lf 53330676293661)) (node (lf 5973270597) (lf 1130496976098770982) (lf 5973270597) (lf 5973270597)) (node (lf 16175194343) (lf 1071967769371164692) (lf 16175194343) (lf 16175194343)) (lf 8633850931400998748188)) (node (node (lf 26940786647049) (lf 1080980466318360660) (lf 26940786647049) (lf 26940786647049)) (node (lf 1827015) (lf 138004280148036) (lf 1827015) (lf 1827015)) (node (lf 136905574121688) (lf 7231979448788838760480) (lf 136905574121688) (lf 136905574121688)) (lf 119858042454056))) (node (node (node (lf 221195) (lf 112162266251316) (lf 221195) (lf 221195)) (node (lf 132504104607913) (lf 1130485979237498892) (lf 132504104607913) (lf 132504104607913)) (node (lf 9224371956933029675162) (lf 7231979435594699227144) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3178801) (lf 7969849217236121141290) (lf 3178801) (lf 3178801))) (node (node (lf 14496825494) (lf 116561118134336) (lf 14496825494) (lf 14496825494)) (node (lf 4362592289) (lf 1130491477735243802) (lf 4362592289) (lf 4362592289)) (node (lf 131407143297191) (lf 7453277316283856453644) (lf 131407143297191) (lf 131407143297191)) (node (lf 16107044875) (lf 7969903274725300846660) (lf 16107044875) (lf 16107044875))) (node (node (lf 6644129827) (lf 8855491099955487916090) (lf 6644129827) (lf 6644129827)) (node (lf 12175328519691929477130) (lf 1130534359494672422) (lf 12175328519691929477130) (lf 12175328519691929477130)) (node (lf 132507057660081) (lf 7010555464011580047382) (lf 132507057660081) (lf 132507057660081)) (lf 131951865233436)) (node (node (lf 1044931881915957384) (lf 1053962166686400598) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 132506252353741) (lf 1103503968053215306) (lf 132506252353741) (lf 132506252353741)) (node (lf 7919616062) (lf 1044946174962384928) (lf 7919616062) (lf 7919616062)) (lf 1053934678895673384))) (node (node (node (lf 112161729912964) (lf 9150449850652492824628) (lf 112161729912964) (lf 112161729912964)) (node (lf 837768498751226002) (lf 1103500665357533196) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 53332690034775) (lf 8191246156226359771144) (lf 53332690034775) (lf 53332690034775)) (node (lf 3293511) (lf 7453340386469849055280) (lf 3293511) (lf 3293511))) (node (node (lf 119857237680274) (lf 14227783764) (lf 119857237680274) (lf 119857237680274)) (node (lf 6644392003) (lf 1130494776672829472) (lf 6644392003) (lf 6644392003)) (node (lf 136355549880488) (lf 1044946173620207628) (lf 136355549880488) (lf 136355549880488)) (node (lf 1116998268757737479) (lf 1044957172628963398) (lf 1116998268757737479) (lf 1116998268757737479))) (node (node (lf 88253503491431971867082756) (lf 8265123235300205346880) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 44535388872717) (lf 1130507971886301232) (lf 44535388872717) (lf 44535388872717)) (node (lf 2007267) (lf 7453205266386399789082) (lf 2007267) (lf 2007267)) (lf 981870486714236956)) (node (node (lf 1053944578930204834) (lf 8634112174264247173210) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 48384216547396) (lf 1103512765085892696) (lf 48384216547396) (lf 48384216547396)) (node (lf 3260681) (lf 8191210142822503530532) (lf 3260681) (lf 3260681)) (lf 8264952087519248678956))))) (node (node (node (node (node (lf 548869) (lf 112161729380396) (lf 548869) (lf 548869)) (node (lf 24741897609229) (lf 8855473106447699329120) (lf 24741897609229) (lf 24741897609229)) (node (lf 9003002018649834406084) (lf 138004683096174) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3260685) (lf 1044942876695887908) (lf 3260685) (lf 3260685))) (node (node (lf 385041) (lf 8486421107193269551156) (lf 385041) (lf 385041)) (node (lf 134152566751396) (lf 137999044263956) (lf 134152566751396) (lf 134152566751396)) (node (lf 12913153249393756520478) (lf 1044946173351772168) (lf 12913153249393756520478) (lf 12913153249393756520478)) (node (lf 3260747) (lf 7674728336952530599984) (lf 3260747) (lf 3260747))) (node (node (lf 18143888236565) (lf 131955623329876) (lf 18143888236565) (lf 18143888236565)) (node (lf 15235342531) (lf 1130512368859136032) (lf 15235342531) (lf 15235342531)) (node (lf 60480320979018) (lf 1071984264059142156) (lf 60480320979018) (lf 60480320979018)) (node (lf 1035940071326973963) (lf 8191327260602071187536) (lf 1035940071326973963) (lf 1035940071326973963))) (node (node (lf 95119098552453) (lf 9150593972437638709312) (lf 95119098552453) (lf 95119098552453)) (node (lf 43985633050636) (lf 1103496269726875696) (lf 43985633050636) (lf 43985633050636)) (node (lf 2023635) (lf 7969759136447480545306) (lf 2023635) (lf 2023635)) (lf 9150566931048665137180))) (node (node (node (lf 1089541) (lf 918828887755554860) (lf 1089541) (lf 1089541)) (node (lf 1062946280693907620) (lf 1130493675550572552) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 66526426882133) (lf 7674539163777948139528) (lf 66526426882133) (lf 66526426882133)) (node (lf 3277079) (lf 1044928583178731558) (lf 3277079) (lf 3277079))) (node (node (lf 1543675923) (lf 1116991671688151092) (lf 1543675923) (lf 1543675923)) (node (lf 32439015923739) (lf 138002668584980) (lf 32439015923739) (lf 32439015923739)) (node (lf 123709622460577) (lf 855760899175251980) (lf 123709622460577) (lf 123709622460577)) (node (lf 954848888546885643) (lf 7305793463174249873470) (lf 954848888546885643) (lf 954848888546885643))) (node (node (lf 2214846491) (lf 136354475212896) (lf 2214846491) (lf 2214846491)) (node (lf 954875284410613892) (lf 1103490771363348516) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1080994218401956012) (lf 999903577189629972) (lf 1080994218401956012) (lf 1080994218401956012)) (lf 1053965465221333003)) (node (node (lf 126455112851618) (lf 9150566957436944203852) (lf 126455112851618) (lf 126455112851618)) (node (lf 8707800064226900869260) (lf 1130525565012131902) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 974951) (lf 8781623041275036631066) (lf 974951) (lf 974951)) (lf 7084360464600666636328))) (node (node (node (lf 13221798021) (lf 9150566939844758159404) (lf 13221798021) (lf 13221798021)) (node (lf 62125695672361) (lf 1130517864806744072) (lf 62125695672361) (lf 62125695672361)) (node (lf 52232909840411) (lf 7231889363602151653384) (lf 52232909840411) (lf 52232909840411)) (node (lf 3162407) (lf 8191264187117543702566) (lf 3162407) (lf 3162407))) (node (node (lf 1252017190627065862) (lf 105565599039546) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 4362592287) (lf 1103490770423824406) (lf 4362592287) (lf 4362592287)) (node (lf 6577225764) (lf 7453205258689818394636) (lf 6577225764) (lf 6577225764)) (node (lf 98961818288139) (lf 8191291221909447508030) (lf 98961818288139) (lf 98961818288139))) (node (node (lf 10625756967207516209168) (lf 1008908577555529786) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 5973352517) (lf 1103490771497566246) (lf 5973352517) (lf 5973352517)) (node (lf 7584202832) (lf 127558247759892) (lf 7584202832) (lf 7584202832)) (lf 8043591149838238384156)) (node (node (lf 128104447402149) (lf 9150566961834990714964) (lf 128104447402149) (lf 128104447402149)) (node (lf 6510223437) (lf 1130517868967493702) (lf 6510223437) (lf 6510223437)) (node (lf 2056413) (lf 8191210140623480274976) (lf 2056413) (lf 2056413)) (lf 136350717116456))) (node (node (node (lf 42334217805837) (lf 126455917625396) (lf 42334217805837) (lf 42334217805837)) (node (lf 1080969475564863656) (lf 1103473177566429196) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 14832853205) (lf 8781505937789120135176) (lf 14832853205) (lf 14832853205)) (node (lf 3211577) (lf 7453376411968333201450) (lf 3211577) (lf 3211577))) (node (node (lf 50031738724379) (lf 128655746220096) (lf 50031738724379) (lf 50031738724379)) (node (lf 106115624206496) (lf 1130507970409906202) (lf 106115624206496) (lf 106115624206496)) (node (lf 9076843046387410583718) (lf 8191210129628363997196) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 1053944574500093959) (lf 1044953873959813188) (lf 1053944574500093959) (lf 1053944574500093959))) (node (node (lf 12013854883) (lf 9150503900445091135552) (lf 12013854883) (lf 12013854883)) (node (lf 120410282221763) (lf 1130512369530224682) (lf 120410282221763) (lf 120410282221763)) (node (lf 1085498367650955440) (lf 7453340372176197894166) (lf 1085498367650955440) (lf 1085498367650955440)) (lf 8633913981795782049820)) (node (node (lf 58827831894059) (lf 1080987063388209238) (lf 58827831894059) (lf 58827831894059)) (node (lf 5704933443) (lf 1103500669920936016) (lf 5704933443) (lf 5704933443)) (node (lf 3219847) (lf 1044953871543894048) (lf 3219847) (lf 3219847)) (lf 9150593959243499175976)))) (node (node (node (node (lf 548875) (lf 123156845821996) (lf 548875) (lf 548875)) (node (lf 26391299309580) (lf 9150666050922397696102) (lf 26391299309580) (lf 26391299309580)) (node (lf 1098999269854716100) (lf 7453115184498247565320) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 3211535) (lf 7969885242734605287460) (lf 3211535) (lf 3211535))) (node (node (lf 9961448981879765155846) (lf 954862082821095476) (lf 9961448981879765155846) (lf 9961448981879765155846)) (node (lf 8120705077) (lf 134701314785300) (lf 8120705077) (lf 8120705077)) (node (lf 53332690018385) (lf 1044949471886704648) (lf 53332690018385) (lf 53332690018385)) (node (lf 3277151) (lf 7674737344151785357360) (lf 3277151) (lf 3277151))) (node (node (lf 17594132414484) (lf 15435874390) (lf 17594132414484) (lf 17594132414484)) (node (lf 1613893) (lf 1103500666699710496) (lf 1613893) (lf 1613893)) (node (lf 131407411765419) (lf 909815090625380372) (lf 131407411765419) (lf 131407411765419)) (node (lf 1035944469373550603) (lf 8781650092559614853200) (lf 1035944469373550603) (lf 1035944469373550603))) (node (node (lf 810742502202319010) (lf 9150639008433912496192) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 121509793849541) (lf 1130525564072607792) (lf 121509793849541) (lf 121509793849541)) (node (lf 2056371) (lf 8191210137324945391642) (lf 2056371) (lf 2056371)) (lf 8634112140179386712092))) (node (node (node (lf 4630585349) (lf 954857684774584364) (lf 4630585349) (lf 4630585349)) (node (lf 3288719403) (lf 1130496974085505032) (lf 3288719403) (lf 3288719403)) (node (lf 6510288981) (lf 1044923083607244808) (lf 6510288981) (lf 6510288981)) (node (lf 3244315) (lf 7231979452087373643814) (lf 3244315) (lf 3244315))) (node (node (lf 5570256915) (lf 8855419039062914973748) (lf 5570256915) (lf 5570256915)) (node (lf 32438948806682) (lf 16443572244) (lf 32438948806682) (lf 32438948806682)) (node (lf 1013431976446263456) (lf 936825693675880460) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 1080949679992307723) (lf 1044942878440718398) (lf 1080949679992307723) (lf 1080949679992307723))) (node (node (lf 2080595991) (lf 131957099724906) (lf 2080595991) (lf 2080595991)) (node (lf 1630279) (lf 1130517866685792292) (lf 1630279) (lf 1630279)) (node (lf 7584211047) (lf 127556502716436) (lf 7584211047) (lf 7584211047)) (lf 1080992560946429963)) (node (node (lf 26940786663461) (lf 9150621000632472748108) (lf 26940786663461) (lf 26940786663461)) (node (lf 1712331) (lf 1103490773510832196) (lf 1712331) (lf 1712331)) (node (lf 2039929) (lf 1044925284241145888) (lf 2039929) (lf 2039929)) (lf 8633886966795087544360))) (node (node (node (lf 581639) (lf 8634112148975479734316) (lf 581639) (lf 581639)) (node (lf 91882494649641645491191848) (lf 1130525561388253192) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 51683154018330) (lf 8781415865796572561416) (lf 51683154018330) (lf 51683154018330)) (node (lf 3309863) (lf 1044949473899970598) (lf 3309863) (lf 3309863))) (node (node (lf 1237138) (lf 119859250413626) (lf 1237138) (lf 1237138)) (node (lf 12886466746) (lf 1103496267982045206) (lf 12886466746) (lf 12886466746)) (node (lf 531485236082262086) (lf 7969732107153134878732) (lf 531485236082262086) (lf 531485236082262086)) (node (lf 1116991671687872523) (lf 1044953873557159998) (lf 1116991671687872523) (lf 1116991671687872523))) (node (node (lf 15101075617) (lf 8634058113476532584506) (lf 15101075617) (lf 15101075617)) (node (lf 48383880888328) (lf 1103496269055787046) (lf 48383880888328) (lf 48383880888328)) (node (lf 132507192107241) (lf 1044919786011836438) (lf 132507192107241) (lf 132507192107241)) (lf 105563585773596)) (node (node (lf 97318121808009) (lf 8634112170965712289876) (lf 97318121808009) (lf 97318121808009)) (node (lf 7584096337) (lf 134705745281094) (lf 7584096337) (lf 7584096337)) (node (lf 137455329968348) (lf 8191237162221244547104) (lf 137455329968348) (lf 137455329968348)) (lf 7822338313941447966760))) (node (node (node (lf 81000834017453136196747268) (lf 8633913994989921583156) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 3557187603) (lf 1130507969470382092) (lf 3557187603) (lf 3557187603)) (node (lf 15101305037) (lf 7969876220142187741192) (lf 15101305037) (lf 15101305037)) (node (lf 3244351) (lf 8191264189316566958122) (lf 3244351) (lf 3244351))) (node (node (lf 85232590957989897477251082) (lf 13690912844) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 12953452704) (lf 1130517866014703642) (lf 12953452704) (lf 12953452704)) (node (lf 132506789404841) (lf 8781532961585907662860) (lf 132506789404841) (lf 132506789404841)) (node (lf 105558888153099) (lf 7969930297422576746566) (lf 105558888153099) (lf 105558888153099))) (node (node (lf 1351717) (lf 8634031095177303195712) (lf 1351717) (lf 1351717)) (node (lf 15772246211) (lf 1130517867088445482) (lf 15772246211) (lf 15772246211)) (node (lf 974899) (lf 7453367393773962166294) (lf 974899) (lf 974899)) (lf 8633941003393546321948)) (node (node (lf 90068884532267569981440010) (lf 1080992560946430038) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14295916739) (lf 134705745363024) (lf 14295916739) (lf 14295916739)) (node (lf 3285391) (lf 1044926384021225508) (lf 3285391) (lf 3285391)) (lf 9150638995239772962856)))) (node (node (node (node (lf 77978150488493595035746308) (lf 136350985551916) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 97318390292621) (lf 134699301371912) (lf 97318390292621) (lf 97318390292621)) (node (lf 52232641470535) (lf 936823494652624904) (lf 52232641470535) (lf 52232641470535)) (node (lf 3326223) (lf 7969903257133114802212) (lf 3326223) (lf 3326223))) (node (node (lf 5435957261) (lf 8634031088580233429044) (lf 5435957261) (lf 5435957261)) (node (lf 171531867521076) (lf 138000520839188) (lf 171531867521076) (lf 171531867521076)) (node (lf 53332622901328) (lf 1044957168468213768) (lf 53332622901328) (lf 53332622901328)) (node (lf 3342703) (lf 8191264192615101841456) (lf 3342703) (lf 3342703))) (node (node (lf 88521223397517) (lf 123159932829786) (lf 88521223397517) (lf 88521223397517)) (node (lf 5704884293) (lf 1103473179177041956) (lf 5704884293) (lf 5704884293)) (node (lf 9224435015574619766954) (lf 936838887815544852) (lf 9224435015574619766954) (lf 9224435015574619766954)) (node (lf 126450683002891) (lf 1071984269562069086) (lf 126450683002891) (lf 126450683002891))) (node (node (lf 810742502202318980) (lf 8634031101774372962380) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 130306155323589) (lf 1130534360165761072) (lf 130306155323589) (lf 130306155323589)) (node (lf 9224480056518695862450) (lf 7453376403172240179226) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 9150666010240467468316))) (node (node (node (lf 2483200005) (lf 8855392013067104190508) (lf 2483200005) (lf 2483200005)) (node (lf 3154468903) (lf 1130507969201946632) (lf 3154468903) (lf 3154468903)) (node (lf 136904298930389) (lf 7674584199774221926408) (lf 136904298930389) (lf 136904298930389)) (node (lf 3178785) (lf 7674728331454972461094) (lf 3178785) (lf 3178785))) (node (node (lf 12013756563) (lf 8855446060660679245876) (lf 12013756563) (lf 12013756563)) (node (lf 102816351084699) (lf 1130491477466808342) (lf 102816351084699) (lf 102816351084699)) (node (lf 876643) (lf 1071933684510261260) (lf 876643) (lf 876643)) (node (lf 11543085067) (lf 7969885257028256448574) (lf 11543085067) (lf 11543085067))) (node (node (lf 6375596055) (lf 8043645209526441345082) (lf 6375596055) (lf 6375596055)) (node (lf 15503777987) (lf 134705745002532) (lf 15503777987) (lf 15503777987)) (node (lf 13503521126143666995246) (lf 972886377069330452) (lf 13503521126143666995246) (lf 13503521126143666995246)) (lf 9150341751067296202780)) (node (node (lf 26940786663433) (lf 1008922871206690900) (lf 26940786663433) (lf 26940786663433)) (node (lf 1663175) (lf 1103500669115629636) (lf 1663175) (lf 1663175)) (node (lf 136905708437736) (lf 7305703374689027883040) (lf 136905708437736) (lf 136905708437736)) (lf 112161460944936))) (node (node (node (lf 11342520453) (lf 9150666019036560490540) (lf 11342520453) (lf 11342520453)) (node (lf 106114751766697) (lf 1130534357481406472) (lf 106114751766697) (lf 106114751766697)) (node (lf 121510733373595) (lf 7674638242969750470664) (lf 121510733373595) (lf 121510733373595)) (node (lf 3244331) (lf 7969786166841337839658) (lf 3244331) (lf 3244331))) (node (node (lf 14563942537) (lf 131953878499386) (lf 14563942537) (lf 14563942537)) (node (lf 1564858) (lf 1130525562327777302) (lf 1564858) (lf 1564858)) (node (lf 131407277777063) (lf 7231889365801174908940) (lf 131407277777063) (lf 131407277777063)) (node (lf 14630469643) (lf 7969885260326791331908) (lf 14630469643) (lf 14630469643))) (node (node (lf 2885984291) (lf 9150593969139103825978) (lf 2885984291) (lf 2885984291)) (node (lf 58829979607107) (lf 134705745018918) (lf 58829979607107) (lf 58829979607107)) (node (lf 132507191877809) (lf 7453232285785140805654) (lf 132507191877809) (lf 132507191877809)) (lf 123155772080156)) (node (node (lf 792726454291169416) (lf 9150639019429028773972) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 15101206733) (lf 1103496271471706186) (lf 15101206733) (lf 15101206733)) (node (lf 7449862207) (lf 1044943975939096608) (lf 7449862207) (lf 7449862207)) (lf 9150539916047970631720))) (node (node (node (lf 112711552966797) (lf 8486367063997741006900) (lf 112711552966797) (lf 112711552966797)) (node (lf 12148170899) (lf 1130514566540247052) (lf 12148170899) (lf 12148170899)) (node (lf 14832738461) (lf 7453376393276635529224) (lf 14832738461) (lf 14832738461)) (node (lf 3211591) (lf 1071984266072408106) (lf 3211591) (lf 3211591))) (node (node (lf 120409073885339) (lf 128656551526476) (lf 120409073885339) (lf 120409073885339)) (node (lf 5033746499) (lf 1130534358689366042) (lf 5033746499) (lf 5033746499)) (node (lf 1117024664621465768) (lf 1044943974596919308) (lf 1117024664621465768) (lf 1117024664621465768)) (node (lf 1053947873035026443) (lf 8191327255104513048646) (lf 1053947873035026443) (lf 1053947873035026443))) (node (node (lf 3557105701) (lf 1053947873035206720) (lf 3557105701) (lf 3557105701)) (node (lf 44535388921925) (lf 134705745051690) (lf 44535388921925) (lf 44535388921925)) (node (lf 64877763379250) (lf 1044949472826228758) (lf 64877763379250) (lf 64877763379250)) (lf 8634031075386093895708)) (node (node (lf 102266125508770) (lf 8634085152666482901082) (lf 102266125508770) (lf 102266125508770)) (node (lf 1744981) (lf 1103503968992739416) (lf 1744981) (lf 1744981)) (node (lf 3178761) (lf 7453277329477995986980) (lf 3178761) (lf 3178761)) (lf 7527082324569524437036)))) (node (node (node (node (lf 1335443) (lf 8043645201829859950636) (lf 1335443) (lf 1335443)) (node (lf 130304007577765) (lf 1130488177992351752) (lf 130304007577765) (lf 130304007577765)) (node (lf 4353854988144777674774) (lf 7674521149379438624776) (lf 4353854988144777674774) (lf 4353854988144777674774)) (node (lf 3293461) (lf 8191327236412815376420) (lf 3293461) (lf 3293461))) (node (node (lf 3288604689) (lf 1008905279020646452) (lf 3288604689) (lf 3288604689)) (node (lf 1531963) (lf 134703462531092) (lf 1531963) (lf 1531963)) (node (lf 123710025179345) (lf 738667307118788620) (lf 123710025179345) (lf 123710025179345)) (node (lf 10469212171) (lf 8191327243009885143088) (lf 10469212171) (lf 10469212171))) (node (node (lf 120957017759898) (lf 136354072559706) (lf 120957017759898) (lf 120957017759898)) (node (lf 46734412128261) (lf 1130500274499485732) (lf 46734412128261) (lf 46734412128261)) (node (lf 15906726061) (lf 127554757672980) (lf 15906726061) (lf 15906726061)) (lf 1053962166686400519)) (node (node (lf 10847144907794593103878) (lf 1053954470104973388) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 121509793800333) (lf 1103492972131467326) (lf 121509793800333) (lf 121509793800333)) (node (lf 2023543) (lf 8191264180520473935898) (lf 2023543) (lf 2023543)) (lf 8486276985408123666472))) (node (node (node (lf 11074084997) (lf 1053936877918928940) (lf 11074084997) (lf 11074084997)) (node (lf 7449468967) (lf 1130512367248523272) (lf 7449468967) (lf 7449468967)) (node (lf 136354476007636) (lf 7453232278088559411208) (lf 136354476007636) (lf 136354476007636)) (node (lf 3293473) (lf 7969885243834116915238) (lf 3293473) (lf 3293473))) (node (node (lf 10182836931262867980292) (lf 9150620987438333214772) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1126002723126591642) (lf 1130496975025029142) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 15772442819) (lf 6125012663782550487052) (lf 15772442819) (lf 15772442819)) (node (lf 12080021515) (lf 7674755366246876266558) (lf 12080021515) (lf 12080021515))) (node (node (lf 10625612834976808796176) (lf 8043699252721969889338) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 4765294601) (lf 1103478676869480486) (lf 4765294601) (lf 4765294601)) (node (lf 16040943847) (lf 972891874627551252) (lf 16040943847) (lf 16040943847)) (lf 9150359765465805717532)) (node (node (lf 2751766537) (lf 1117009263874195540) (lf 2751766537) (lf 2751766537)) (node (lf 1958087) (lf 1103512763743715396) (lf 1958087) (lf 1958087)) (node (lf 2056427) (lf 7305766425083811184672) (lf 2056427) (lf 2056427)) (lf 123156577386536))) (node (node (node (lf 352267) (lf 116560312827956) (lf 352267) (lf 352267)) (node (lf 105564995944616) (lf 1130488178260787212) (lf 105564995944616) (lf 105564995944616)) (node (lf 9224371956933029609626) (lf 7305766411889671651336) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3211569) (lf 1044939578563608618) (lf 3211569) (lf 3211569))) (node (node (lf 14496743560) (lf 12885606464) (lf 14496743560) (lf 14496743560)) (node (lf 35738356162593) (lf 1130493676758532122) (lf 35738356162593) (lf 35738356162593)) (node (lf 135805189808295) (lf 7674638245168773726220) (lf 135805189808295) (lf 135805189808295)) (node (lf 16643981319) (lf 7969930296323065118788) (lf 16643981319) (lf 16643981319))) (node (node (lf 11208532131) (lf 9150639005135377612858) (lf 11208532131) (lf 11208532131)) (node (lf 12175328519691862294538) (lf 1130500274902138922) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 132506789224625) (lf 7305703369191469744150) (lf 132506789224625) (lf 132506789224625)) (lf 136349911810076)) (node (node (lf 1044931881915941000) (lf 1080983764853276758) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 131956429430988) (lf 1130525565817438282) (lf 131956429430988) (lf 131956429430988)) (node (lf 7382745150) (lf 8781559994178788212768) (lf 7382745150) (lf 7382745150)) (lf 1116985074618384424))) (node (node (node (lf 112161730035853) (lf 7822338320538517733428) (lf 112161730035853) (lf 112161730035853)) (node (lf 1482805) (lf 1130522263121756172) (lf 1482805) (lf 1482805)) (node (lf 6510338139) (lf 1044943974328483848) (lf 6510338139) (lf 6510338139)) (node (lf 3342663) (lf 7969849220534656024624) (lf 3342663) (lf 3342663))) (node (node (lf 119859250954395) (lf 119860995244116) (lf 119859250954395) (lf 119859250954395)) (node (lf 13356277955) (lf 1130496975696117792) (lf 13356277955) (lf 13356277955)) (node (lf 1925227) (lf 8781559983183671934988) (lf 1925227) (lf 1925227)) (node (lf 1116998268757737483) (lf 8781650087062056714310) (lf 1116998268757737483) (lf 1116998268757737483))) (node (node (lf 95119098552483) (lf 8486484164185122619456) (lf 95119098552483) (lf 95119098552483)) (node (lf 43985633099844) (lf 1103489672657010736) (lf 43985633099844) (lf 43985633099844)) (node (lf 2007251) (lf 7453223280784909303834) (lf 2007251) (lf 2007251)) (lf 1053928081825906716)) (node (node (lf 128655344099490) (lf 8855473103149164445786) (lf 128655344099490) (lf 128655344099490)) (node (lf 48384216547348) (lf 134705745477726) (lf 48384216547348) (lf 48384216547348)) (node (lf 3293449) (lf 7305793448880598712356) (lf 3293449) (lf 3293449)) (lf 8633886968994110799916))))) (node (node (node (node (node (lf 548871) (lf 116559775957036) (lf 548871) (lf 548871)) (node (lf 26941055082509) (lf 9150639026026098540640) (lf 26941055082509) (lf 26941055082509)) (node (lf 1098999269854716114) (lf 630578715964833800) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 3293453) (lf 8781532974780047196196) (lf 3293453) (lf 3293453))) (node (node (lf 385035) (lf 8633995059783214399540) (lf 385035) (lf 385035)) (node (lf 16376045746) (lf 134700912082964) (lf 16376045746) (lf 16376045746)) (node (lf 15101321435) (lf 8781559980984648679432) (lf 15101321435) (lf 15101321435)) (node (lf 3293515) (lf 7969876242132420296752) (lf 3293515) (lf 3293515))) (node (node (lf 18143888236557) (lf 136353669906516) (lf 18143888236557) (lf 18143888236557)) (node (lf 14161633475) (lf 1103492970118201376) (lf 14161633475) (lf 14161633475)) (node (lf 60480320978986) (lf 909809593067159572) (lf 60480320978986) (lf 60480320978986)) (node (lf 1053954470104891403) (lf 1044953874765119568) (lf 1053954470104891403) (lf 1053954470104891403))) (node (node (lf 99517145063557) (lf 8634112159970596012096) (lf 99517145063557) (lf 99517145063557)) (node (lf 114912724082885) (lf 1130517867491098672) (lf 114912724082885) (lf 114912724082885)) (node (lf 2023603) (lf 1044928582373425178) (lf 2023603) (lf 2023603)) (lf 8486511165991677591580))) (node (node (node (lf 872488965) (lf 8486421102795223040044) (lf 872488965) (lf 872488965)) (node (lf 1062946280693907596) (lf 1103473177297993736) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 6510288983) (lf 1044919785072312328) (lf 6510288983) (lf 6510288983)) (node (lf 3293463) (lf 7231916401692590342182) (lf 3293463) (lf 3293463))) (node (node (lf 1812111379) (lf 8265123228703135580212) (lf 1812111379) (lf 1812111379)) (node (lf 34088820293674) (lf 134704670638100) (lf 34088820293674) (lf 34088820293674)) (node (lf 1013431976714764496) (lf 882782497342128140) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 85767678558219) (lf 7453367415764194721854) (lf 85767678558219) (lf 85767678558219))) (node (node (lf 2214846487) (lf 128658296356966) (lf 2214846487) (lf 2214846487)) (node (lf 112163408068740) (lf 1130512369127571492) (lf 112163408068740) (lf 112163408068740)) (node (lf 1957999) (lf 909834881834975252) (lf 1957999) (lf 1957999)) (lf 1117015860944044043)) (node (node (lf 15436415143) (lf 8634085144969901506636) (lf 15436415143) (lf 15436415143)) (node (lf 8707854109071898132620) (lf 134705745215550) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 974935) (lf 1044957169676173338) (lf 974935) (lf 974935)) (lf 7527082322370501181480))) (node (node (node (lf 73735) (lf 8486511174787770613804) (lf 73735) (lf 73735)) (node (lf 62126769446957) (lf 1103500665089097736) (lf 62126769446957) (lf 62126769446957)) (node (lf 50033349713947) (lf 7453250292487068925960) (lf 50033349713947) (lf 50033349713947)) (node (lf 3211559) (lf 1044946175365038118) (lf 3211559) (lf 3211559))) (node (node (lf 10256777031044682629126) (lf 112162668904506) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 4228341807) (lf 1130512368188047382) (lf 4228341807) (lf 4228341807)) (node (lf 557092) (lf 8191075021639542636556) (lf 557092) (lf 557092)) (node (lf 1053941275965161483) (lf 1044949475510583358) (lf 1053941275965161483) (lf 1053941275965161483))) (node (node (lf 12953329821) (lf 1116994970223034426) (lf 12953329821) (lf 12953329821)) (node (lf 5436383241) (lf 1130512369261789222) (lf 5436383241) (lf 5436383241)) (node (lf 7584202800) (lf 7010456384819777716246) (lf 7584202800) (lf 7584202800)) (lf 8633886960198017777692)) (node (node (lf 97318121824393) (lf 8634085149367948017748) (lf 97318121824393) (lf 97318121824393)) (node (lf 7583965261) (lf 1103500669249847366) (lf 7583965261) (lf 7583965261)) (node (lf 2007277) (lf 1044939577892519968) (lf 2007277) (lf 2007277)) (lf 8043618178033072422952))) (node (node (node (lf 80999653353768227677749252) (lf 128654940913716) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1466419) (lf 1130494775330652172) (lf 1466419) (lf 1466419)) (node (lf 14832853197) (lf 7305793433487435923464) (lf 14832853197) (lf 14832853197)) (node (lf 3227961) (lf 7674737340853250474026) (lf 3227961) (lf 3227961))) (node (node (lf 50031738740763) (lf 131954281152576) (lf 50031738740763) (lf 50031738740763)) (node (lf 12953567408) (lf 1130512368456482842) (lf 12953567408) (lf 12953567408)) (node (lf 9076870068535266164902) (lf 7453367388276404027404) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 1053944574500093963) (lf 8781623064364780814404) (lf 1053944574500093963) (lf 1053944574500093963))) (node (node (lf 15235080355) (lf 954868679890862144) (lf 15235080355) (lf 15235080355)) (node (lf 129206375243971) (lf 1103492970789290026) (lf 129206375243971) (lf 129206375243971)) (node (lf 1085497268139327664) (lf 7969849206241004863510) (lf 1085497268139327664) (lf 1085497268139327664)) (lf 7527136358968959959068)) (node (node (lf 90067113590792198824411146) (lf 1117015860944044118) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 5704933395) (lf 1130522267685158992) (lf 5704933395) (lf 5704933395)) (node (lf 3227907) (lf 8781650066171335786528) (lf 3227907) (lf 3227907)) (lf 8634112146776456478760)))) (node (node (node (node (lf 286739) (lf 126455380754476) (lf 286739) (lf 286739)) (node (lf 24741830492172) (lf 9150666053121420951658) (lf 24741830492172) (lf 24741830492172)) (node (lf 52232775721031) (lf 7674476113383164837896) (lf 52232775721031) (lf 52232775721031)) (node (lf 3244303) (lf 8191246171619522560036) (lf 3244303) (lf 3244303))) (node (node (lf 1140957193) (lf 8043735278220454035508) (lf 1140957193) (lf 1140957193)) (node (lf 8120606761) (lf 137999849668628) (lf 8120606761) (lf 8120606761)) (node (lf 53332690018337) (lf 8191327221019652587528) (lf 53332690018337) (lf 53332690018337)) (node (lf 3318163) (lf 7969885249331675054128) (lf 3318163) (lf 3318163))) (node (node (lf 17594132414476) (lf 15704342614) (lf 17594132414476) (lf 17594132414476)) (node (lf 565315) (lf 1130525562998865952) (lf 565315) (lf 565315)) (node (lf 9224444023324234498250) (lf 127554086502420) (lf 9224444023324234498250) (lf 9224444023324234498250)) (node (lf 1053958868151468039) (lf 1071984268622544976) (lf 1053958868151468039) (lf 1053958868151468039))) (node (node (lf 774711505958748292) (lf 954875276960628812) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 112713566560397) (lf 134705745100848) (lf 112713566560397) (lf 112713566560397)) (node (lf 1859795) (lf 7453367395972985421850) (lf 1859795) (lf 1859795)) (lf 9150620974244193681436))) (node (node (node (lf 1409392645) (lf 8043735273822407524396) (lf 1409392645) (lf 1409392645)) (node (lf 3288719399) (lf 1103478674856214536) (lf 3288719399) (lf 3288719399)) (node (lf 66526963769429) (lf 7231862342004387381256) (lf 66526963769429) (lf 66526963769429)) (node (lf 3277083) (lf 7453340380972290916390) (lf 3277083) (lf 3277083))) (node (node (lf 10403111059) (lf 9150566944242804670516) (lf 10403111059) (lf 10403111059)) (node (lf 105015911276715) (lf 16846225428) (lf 105015911276715) (lf 105015911276715)) (node (lf 1013430876934635680) (lf 972854491231715340) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 1116978477548142603) (lf 8781532989073698357310) (lf 1116978477548142603) (lf 1116978477548142603))) (node (node (lf 4228112411) (lf 136355146301546) (lf 4228112411) (lf 4228112411)) (node (lf 6912794691) (lf 1103500666968145956) (lf 6912794691) (lf 6912794691)) (node (lf 7584210991) (lf 1071964470836232212) (lf 7584210991) (lf 7584210991)) (lf 6641584557038233780252)) (node (node (lf 2751782949) (lf 9150639015030982262860) (lf 2751782949) (lf 2751782949)) (node (lf 1712327) (lf 1130512371275055172) (lf 1712327) (lf 1712327)) (node (lf 8121139288) (lf 7453232291282698944544) (lf 8121139288) (lf 8121139288)) (lf 9150395800859894513704))) (node (node (node (lf 1122313) (lf 8855473077860397006892) (lf 1122313) (lf 1122313)) (node (lf 91882494582086001678942224) (lf 134705744773128) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 50033282596890) (lf 7231916385199915925512) (lf 50033282596890) (lf 50033282596890)) (node (lf 3326247) (lf 1044953871946547238) (lf 3326247) (lf 3326247))) (node (node (lf 10805764233) (lf 123157785346106) (lf 10805764233) (lf 10805764233)) (node (lf 12886466746) (lf 1130517865746268182) (lf 12886466746) (lf 12886466746)) (node (lf 531485236082262054) (lf 8191093036038052151308) (lf 531485236082262054) (lf 531485236082262054)) (node (lf 12482723851) (lf 8781623061066245931070) (lf 12482723851) (lf 12482723851))) (node (node (lf 123158188531868) (lf 8855419042361449857082) (lf 123158188531868) (lf 123158188531868)) (node (lf 1663051) (lf 1130517866820010022) (lf 1663051) (lf 1663051)) (node (lf 132507192107185) (lf 8191075027137100775446) (lf 132507192107185) (lf 132507192107185)) (lf 112160655638556)) (node (node (lf 128104984289445) (lf 8855473099850629562452) (lf 128104984289445) (lf 128104984289445)) (node (lf 6510223377) (lf 138004280164422) (lf 6510223377) (lf 6510223377)) (node (lf 7986864223) (lf 1044942876427452448) (lf 7986864223) (lf 7986864223)) (lf 8486421100596199784488))) (node (node (node (lf 95118293049477) (lf 864790090273521716) (lf 95118293049477) (lf 95118293049477)) (node (lf 3959840787) (lf 1103489670241091596) (lf 3959840787) (lf 3959840787)) (node (lf 15101304989) (lf 8191237149027105013768) (lf 15101304989) (lf 15101304989)) (node (lf 3277119) (lf 1044946175633473578) (lf 3277119) (lf 3277119))) (node (node (lf 85232590957989897410068490) (lf 119860458373196) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1597507) (lf 1103500666297057306) (lf 1597507) (lf 1597507)) (node (lf 136904835915945) (lf 7453376395475658784780) (lf 136904835915945) (lf 136904835915945)) (node (lf 981890277923356683) (lf 8191291226307494019142) (lf 981890277923356683) (lf 981890277923356683))) (node (node (lf 3020202019) (lf 9150539929242110165056) (lf 3020202019) (lf 3020202019)) (node (lf 129207314768067) (lf 1103500667370799146) (lf 129207314768067) (lf 129207314768067)) (node (lf 811091) (lf 1044942875756363798) (lf 811091) (lf 811091)) (lf 9150449837458353291292)) (node (node (lf 102815948431523) (lf 1117021358502264918) (lf 102815948431523) (lf 102815948431523)) (node (lf 14295916691) (lf 138004280246352) (lf 14295916691) (lf 14295916691)) (node (lf 3293443) (lf 7453250307880231714852) (lf 3293443) (lf 3293443)) (lf 9150666016837537234984)))) (node (node (node (node (lf 1204357) (lf 7084387488397454164012) (lf 1204357) (lf 1204357)) (node (lf 130304007577771) (lf 137997836255240) (lf 130304007577771) (lf 130304007577771)) (node (lf 65427317907527) (lf 1071931485487005704) (lf 65427317907527) (lf 65427317907527)) (node (lf 3178773) (lf 8191264186018032074788) (lf 3178773) (lf 3178773))) (node (node (lf 2214731785) (lf 8855392017465150701620) (lf 2214731785) (lf 2214731785)) (node (lf 171531867422760) (lf 134702925594644) (lf 171531867422760) (lf 171531867422760)) (node (lf 53332622901280) (lf 675616911396077580) (lf 53332622901280) (lf 53332622901280)) (node (lf 3252619) (lf 1044946176036126768) (lf 3252619) (lf 3252619))) (node (node (lf 121506572230797) (lf 126458467762266) (lf 121506572230797) (lf 121506572230797)) (node (lf 630853) (lf 1130494776941264932) (lf 630853) (lf 630853)) (node (lf 9224444022773874507946) (lf 972867685371379732) (lf 9224444022773874507946) (lf 9224444022773874507946)) (lf 128649974693899)) (node (node (lf 10846892702916925472774) (lf 9150539935839179931724) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 114912724033677) (lf 1103489673596534846) (lf 114912724033677) (lf 114912724033677)) (node (lf 2040053) (lf 7674737332057157451802) (lf 2040053) (lf 2040053)) (lf 94569274638376))) (node (node (node (lf 4630683653) (lf 9150539918246993887276) (lf 4630683653) (lf 4630683653)) (node (lf 4228243499) (lf 1103489669972656136) (lf 4228243499) (lf 4228243499)) (node (lf 15101272277) (lf 1044925282630533128) (lf 15101272277) (lf 15101272277)) (node (lf 3211553) (lf 7969876236634862157862) (lf 3211553) (lf 3211553))) (node (node (lf 14161240211) (lf 9150593965840568942644) (lf 14161240211) (lf 14161240211)) (node (lf 1126004372998078634) (lf 1103472078725873686) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 7181492323) (lf 7453160222693544607756) (lf 7181492323) (lf 7181492323)) (node (lf 918828887084204043) (lf 8191246185913173721150) (lf 918828887084204043) (lf 918828887084204043))) (node (node (lf 6375858207) (lf 8486367067296275890234) (lf 6375858207) (lf 6375858207)) (node (lf 15436669122) (lf 1103512761596231716) (lf 15436669122) (lf 15436669122)) (node (lf 132507192090855) (lf 936859778536783892) (lf 132507192090855) (lf 132507192090855)) (lf 94568469331996)) (node (node (lf 2751782921) (lf 1035944469373567060) (lf 2751782921) (lf 2751782921)) (node (lf 1827019) (lf 1103503967650562116) (lf 1827019) (lf 1827019)) (node (lf 136905708437720) (lf 7453277327278972731424) (lf 136905708437720) (lf 136905708437720)) (lf 116559507521576))) (node (node (node (lf 11275411588) (lf 102266661453876) (lf 11275411588) (lf 11275411588)) (node (lf 132503030833321) (lf 134699569807372) (lf 132503030833321) (lf 132503030833321)) (node (lf 122610245066907) (lf 7969786148149640167432) (lf 122610245066907) (lf 122610245066907)) (node (lf 3260715) (lf 7231979454286396899370) (lf 3260715) (lf 3260715))) (node (node (lf 10738647176) (lf 136351925076026) (lf 10738647176) (lf 10738647176)) (node (lf 1581121) (lf 134705744887830) (lf 1581121) (lf 1581121)) (node (lf 128108608413863) (lf 7453250294686092181516) (lf 128108608413863) (lf 128108608413863)) (node (lf 15033171979) (lf 8191246189211708604484) (lf 15033171979) (lf 15033171979))) (node (node (lf 2886000675) (lf 8634112156672061128762) (lf 2886000675) (lf 2886000675)) (node (lf 12175256454401242972170) (lf 138004279902246) (lf 12175256454401242972170) (lf 12175256454401242972170)) (node (lf 132507057856721) (lf 1044926383081701398) (lf 132507057856721) (lf 132507057856721)) (lf 126454307012636)) (node (node (lf 1044931881915957412) (lf 9150666041026793046100) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 16174948557) (lf 1130517869235929162) (lf 16174948557) (lf 16174948557)) (node (lf 7919747166) (lf 7674755349754201849888) (lf 7919747166) (lf 7919747166)) (lf 1008898681950879784))) (node (node (node (lf 94568470126724) (lf 8633941016587685855284) (lf 94568470126724) (lf 94568470126724)) (node (lf 12550824099) (lf 1103496267310956556) (lf 12550824099) (lf 12550824099)) (node (lf 8265136760400524181660) (lf 7674737322161552801800) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3227975) (lf 7231979457584931782704) (lf 3227975) (lf 3227975))) (node (node (lf 120409073868947) (lf 131955086458956) (lf 120409073868947) (lf 120409073868947)) (node (lf 6644359235) (lf 1103472079396962336) (lf 6644359235) (lf 6644359235)) (node (lf 131957033582760) (lf 7674755338759085572108) (lf 131957033582760) (lf 131957033582760)) (node (lf 1080969471201902599) (lf 1044953874094030918) (lf 1080969471201902599) (lf 1080969471201902599))) (node (node (lf 3557138469) (lf 1080969471202082880) (lf 3557138469) (lf 3557138469)) (node (lf 44535388921869) (lf 138004279935018) (lf 44535388921869) (lf 44535388921869)) (node (lf 2023669) (lf 1044953870872805398) (lf 2023669) (lf 2023669)) (lf 8855392004271011168284)) (node (node (lf 128654404575394) (lf 8855446081551400173658) (lf 128654404575394) (lf 128654404575394)) (node (lf 46734814781461) (lf 1130525566756962392) (lf 46734814781461) (lf 46734814781461)) (node (lf 3211529) (lf 7969786163542802956324) (lf 3211529) (lf 3211529)) (lf 7822230229749414133804)))) (node (node (node (node (lf 1597587) (lf 8633941012189639344172) (lf 1597587) (lf 1597587)) (node (lf 130304007577741) (lf 1103469878763061256) (lf 130304007577741) (lf 130304007577741)) (node (lf 1777753) (lf 8781325793804024987656) (lf 1777753) (lf 1777753)) (node (lf 3162391) (lf 1044953871812329508) (lf 3162391) (lf 3162391))) (node (node (lf 5436088337) (lf 1035926877187522612) (lf 5436088337) (lf 5436088337)) (node (lf 34638576115755) (lf 138001997414420) (lf 34638576115755) (lf 34638576115755)) (node (lf 123710025179297) (lf 747674506507747340) (lf 123710025179297) (lf 123710025179297)) (node (lf 837755296490422283) (lf 1044953872617635888) (lf 837755296490422283) (lf 837755296490422283))) (node (node (lf 990879889489084556) (lf 126458870415456) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 117111747289283) (lf 1103486373316771876) (lf 117111747289283) (lf 117111747289283)) (node (lf 16175177933) (lf 909823886718533652) (lf 16175177933) (lf 16175177933)) (lf 1053962166686400523)) (node (node (lf 127004935774371) (lf 1080976068271849548) (lf 127004935774371) (lf 127004935774371)) (node (lf 130305886822541) (lf 1130514569895690302) (lf 130305886822541) (lf 130305886822541)) (node (lf 991351) (lf 1044946174559731738) (lf 991351) (lf 991351)) (lf 8633850937998068514856))) (node (node (node (lf 13221568645) (lf 1080958476085805100) (lf 13221568645) (lf 13221568645)) (node (lf 7449600047) (lf 1103492968507588616) (lf 7449600047) (lf 7449600047)) (node (lf 1794139) (lf 7674593206973476683784) (lf 1794139) (lf 1794139)) (node (lf 3195173) (lf 1044943976341749798) (lf 3195173) (lf 3195173))) (node (node (lf 10182981046450943836164) (lf 8855491096656953032756) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1564735) (lf 1130500273559961622) (lf 1564735) (lf 1564735)) (node (lf 15772442787) (lf 6272586616372495335436) (lf 15772442787) (lf 15772442787)) (node (lf 837768490630152203) (lf 7969903271426765963326) (lf 837768490630152203) (lf 837768490630152203))) (node (node (lf 10625756950164884652048) (lf 8634031091878768312378) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 5973352519) (lf 1130500274633703462) (lf 5973352519) (lf 5973352519)) (node (lf 131957436268774) (lf 999913472794427412) (lf 131957436268774) (lf 131957436268774)) (lf 98966515908636)) (node (node (lf 3288670217) (lf 8265123246295321624660) (lf 3288670217) (lf 3288670217)) (node (lf 1958111) (lf 1130534361507938372) (lf 1958111) (lf 1958111)) (node (lf 2056411) (lf 7453340377673756033056) (lf 2056411) (lf 2056411)) (lf 126455112319016))) (node (node (node (lf 614411) (lf 12080300084) (lf 614411) (lf 614411)) (node (lf 131953275011240) (lf 1130491476795719692) (lf 131953275011240) (lf 131953275011240)) (node (lf 9224362949183415074970) (lf 7453340364479616499720) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3244337) (lf 8781505956480817807402) (lf 3244337) (lf 3244337))) (node (node (lf 14496825480) (lf 119859653066816) (lf 14496825480) (lf 14496825480)) (node (lf 4362477601) (lf 1130494776270176282) (lf 4362477601) (lf 4362477601)) (node (lf 9076870068535266394310) (lf 7969786150348663422988) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 16643981323) (lf 8191291225207982391364) (lf 16643981323) (lf 16643981323))) (node (node (lf 11476967587) (lf 7822338327135587500096) (lf 11476967587) (lf 11476967587)) (node (lf 13758980291) (lf 1130507971483648042) (lf 13758980291) (lf 13758980291)) (node (lf 1085498367919587536) (lf 7453277321781414592534) (lf 1085498367919587536) (lf 1085498367919587536)) (lf 7084387479601361141788)) (node (node (lf 1400875) (lf 1117012562409111638) (lf 1400875) (lf 1400875)) (node (lf 1728595) (lf 134705745313866) (lf 1728595) (lf 1728595)) (node (lf 3162371) (lf 8191291205416773091360) (lf 3162371) (lf 3162371)) (lf 8486484150990983086120))) (node (node (node (lf 918828892453707908) (lf 918833285802065972) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 3557187621) (lf 1130525561656688652) (lf 3557187621) (lf 3557187621)) (node (lf 6510338135) (lf 7674755336560062316552) (lf 6510338135) (lf 6510338135)) (node (lf 3162443) (lf 1044939578966261808) (lf 3162443) (lf 3162443))) (node (node (lf 981886983818403986) (lf 123159530176596) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 13624713411) (lf 1130500274231050272) (lf 13624713411) (lf 13624713411)) (node (lf 61030076801099) (lf 1044949472155140108) (lf 61030076801099) (lf 61030076801099)) (node (lf 954875276826345483) (lf 1071984267951456326) (lf 954875276826345483) (lf 954875276826345483))) (node (node (lf 99517145063587) (lf 8634058116775067467840) (lf 99517145063587) (lf 99517145063587)) (node (lf 360330306353922060) (lf 1103490772168654896) (lf 360330306353922060) (lf 360330306353922060)) (node (lf 2007219) (lf 7453232287984164061210) (lf 2007219) (lf 2007219)) (lf 1080949679992782876)) (node (node (lf 1417261) (lf 8855491117547673960538) (lf 1417261) (lf 1417261)) (node (lf 396363501956268052) (lf 138004280361054) (lf 396363501956268052) (lf 396363501956268052)) (node (lf 3178765) (lf 7674728330355460833316) (lf 3178765) (lf 3178765)) (lf 9150395803058917769260))))))
set_option maxRecDepth 524288 in
private def p34337 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x429613482a884df09bc84b8f9b214e06548528ac121522c04093804916f616fc2e08101003a42ac5af822d00ba400a855c5bd0b8207f2854c5bf0b7a17040808fdf003a07f42e185bd044e2042852d0a5213f0b5c2de85c1213d429e7cd85bd0b822b9485382d7213f427c46950a79f362b9484b90a585ce42827abc6511eae092a850c5bd0b824282851c54312b5428684f8938a137012c2de85c11f2e065c8148ae0a12f09bc7cd909721362b948508255213d42862de8810a13f16f416088e4a13716fc2e0908d0b7a426c472509d83922ea284dd0970582425c84d81cf1751426e2de85790b1a0a14590886704fe0aa284cc4e1077a1392137c26f212f16f42e088d2a12b0f6c2b150938b4e424623f85da84df09bc15f90910582424c2de909505ce239284ac1cf15e5424e2bc858d15ba0a142de886705022a12848c2bf058216fc2de85c111ca42361748619828e03f2137c2a9055609bc13481e10c323e6c84642d1828e0b42846c1ff15ca28d48478a6d032a2b0481a81151602049c54c8049018a187c31286990d22185c325908d1f2e00d45a081c31641423e1028203164207345bd46199f362b948478b011fbe29b40478618a11f025c30cd08b008e014c2fb869b0c3242362df85c1153202f408180fca11700a454c5089828e048a843cae10a022baa842c1b31695420e0d98ade9e7b3cf450e508183662d4a83fc28102f541f683e907f14b2041452e507f8216041c542507d95122b6c0848a5ea0f72c240938acaa0f307a42f6c08d0bda194a836c6990ca14176836905d14d141de5b483b516c941d60ab84cb033941ce34b8648a0e3031455e506f8132024c509506d840e080c58c506b8c7241a634b85f8a0cf29041da8a3c9fbb012c0da8fdca0cb0124065c08d1ffe032a831c0a1011941862958252979f132c5e7505f813a0264510505d8402298a82dc5bd125a14b449350599696132c5e04f8d8d361802127cf8d049d415e1d68bc4a0ab2f141dd8beaa0a7010403b5051a06240d2827c05d0096055c81381e90c8e413634d8652a097033c520504980963e648134ffd9ffa1922823c14b05d941160259026a0870ebc5eb5041862e131a81fc3b115e140f630586990bfd40ee1cb9039808601ea81bc093040e093a81ac03b00ed40ce2e085bd0a56255a818c5c5019e0472817c5c5007604825b8cb6d067e034c5b845f3811a17cc30a502d8d2e19da33dc64d0d1e19ea815c04b009a2d1a814c15103f9409e0ab81989ff33fe4325502585ea106419950239f06408600e81fca03f3f7c57f501d875e13a280dcb83076a2e0280cc027011e3fc280bc3b5179540560248fd0a027014c00080c4a02300f47a1466181421982807c03d00ad4036033824b20171804804c69b0cb9401e0a38fb8a00b1a5c31149898b7a262c2988988a007027416f8f8ea0030b7c5874fff8c463ff634b860e9ff718447fccf510189198604685430c2609442f8c5f10cc13fde02d805d15c13fd60248281052603143318ff38d32187a7f8c0531f2702347c985f49fdf1a443174fed85da3fae0a380769fd3051c1764fe782c607f27f2c25500ad3f8e0d581a09f633ec43224fe1825a03127efc1151f713f7601480529fb701047ecc1c300ad3f5e34c86449fab1a6c3154fd38456057c0fe4fd1818a17a631185e90d0b183c04645ed8d3618322f2c3bb17a5001e075862b0c5e17942f6860d0d0a023400383569f9f17047e6c2e305a13f2e23e89e29f93017411682df013a3efa7e3c04b03660b7c0cb813d1f8b191434c86349f870b447e0c2d71f7f04f47dec08d1f2618d27ddc03b00ad3ee62e085bf01f93ede0cb8fb58c4a1a443254fb3818a014c30f8fb18d3217d27d7c69b0c313eb60e48c049f5717042de81f89f53027c5f94fa78b4a175a7d2c04901893e8e140803502f53e862f8864c9f3f12d42824f9d813e04f27cdc5c105a93e66326808d0be2184a0cac5c10b7e3e520c6c18d003206527cbc157032d3e5605781009f271a643054f9181423e3e1258f8d8cb617862f0860b01193e2e0828ab09f132f4c1da8be28f3716fc3cd84810f313e1e0ae81a09f0b00fc02b4f838b8216fc0804f81829a0bb20b3c4330b5d05960b281670b293dfe21c8f6c9efb16642e64f7b861a0eaa2d0c5a10b5d3de62cf85da9eef13c412e45a98b520cc420d45b38b2e16ca7bac59f0b5d3dc62cb8f709ee716647b8c271050d3bce29683311de53dbe21383311df13db62cb85b69ed7165c27585ab0b6916ce27585b29ed3052c2574f678b820ae415d827703ed3d962c4857b1e713d8e2118f6187c20fea7afcceb040e3a1a7aec2bd1eb7057c0fb4f598b360a127abc6990cb50af62e082bc9eab0cfc63e4f538cf23d4634886249e9f09c41424f4d877e157a7a5c46d074d3d262d585b89e8f148c2e645bb8b2e16ea7a2c1cd00ad3d0e0e880569e8306040114f3f8946173279eca41088a293279dc58b0afa3ce623a85cc9e6f0d4c2244f3582c607d2799c46d0b993cc61a9844e9e5f164c2be82869e5b02dc07d49c99e5a272421289e49e5b10a421789ba9e570fb41f780229e53091c2a54f2782c606a2792c47b1e470fa42244f21885610cc4854f1f9e360a4478ec7bd08521ee278dc8dd085223824bcc979084e261278cc24704153c5e1e383cd1351) (ReplayFast.packedGroup 6 0x4bc895919501c60d448ba519b87762f028bad12b025e016c8ba919987762d1a8bac23f008e02342de85c103fa05441dd860f0d2e192411f8047170206d40cb4351847e04bc1a84b278006014a1a8c05b008e02341a88b3f14c7182c34c85f5008e16f42e081fd02be2c5c01581bb00a50d4602385bd0b82132c1a083b103fa2e1c0a8917481c7016c023808d225616f42e090cf21b607e40fe81ff02a2038c1dd8bc10c1a1a6c2f1860b0d3217fc02d8047164e29cc015835081c7016c023808d0c1a1a6c2f1860b0d3217fc531802b232e2d2c53382f501c5465e02384cb0362447a531c60d0d36178c30586990bfe016c0238b2914c60bd401380e381c6019a8cad19123270eec5b2519186820ec45b645e5a2560efc2f2834107622fca8c7c60b0d3217d45bc90bb16b64434883518d836a3eca8c5c23104762cfa8c3c0470b7a17045a38b65170207f40da8151033145560549064a25744ac8aa9169876a2f2c1a083ad17d545568b4912b1802016c5ee9155012e0264047809b161e2e3453f8beb1f9e2e9486d8b730a020a8c8c38bff0b7a17040e4855d0f92097c0de821b1665461e2de85c101322e340478a7f21b62dcc04d8beb010a30045a9815703da195434b8649230e14b44ad91898aba2ffa8c3c085008e0144813518596a630042c485810b7a17045e5916f89d245862658956a2ab44ac5ee85c122de45a48958c0100b6011c097823f011a183434d865322c242ec8aa8b72a30307b400780e8a2c345a48958c0100b604bc023823f011a183434d865316a645845b985010546055c0f65161a2562d4c8b48c0100b604bc023823f011a45845c681b522fe150c8c08beaa30713fc2ba5181971a06d402385bd0b8207f40a883af223e132c5e5517f847e023430786970c9216f42e0824f22d707fc0fd8151032d4586306869b0bc6182c34c85ff2256016c02385bd0b82436c0fc81fd14fe07fc0a8802706a345ec033835101c7038c00a512ba2d245ac8b08f9b22960d04895517d85aa2e828b0c5d5076a2f4c1a0916097573e6c5d5517b804e01aa8b5d169088a170489d916aa2d30ecc8b48beb077a0d045e551798132023c535517786822e828bac1b5223d45ce53a822722e3080c894516f85aa2e928b6c3b317d545ae16a8b9ea2d311148b483b9077a2f028b4c3b3088a0ee48b3c34117ad45962ae8ba8a2b342ec8ac51639802106456c5161875a2fca8afd15717c544ae5d28ba1088a44aa8aecb7316da11141d68b68950b011c0158155150a07b2880c5d52201456e7c58b12a2b345145af46158c2a02328abc5d517b9455615181598a02111c0f685d102b1454e56a84451595454660084451f11453e5e985d51795453634b85e6a29343fc8a4514b97362e941da8445173d45265af82391755451e20c80c6a28b44e45bc514395fa041454851418d2e056e31190c882b3056c0ac8574a27f18648438af4a27b14041ae513b8baa2f8a89cc5d516e543fe11b90fea26f0d045f75135846e0a8c008801301de0d540f651338baa2e32898c08d0c221a4433782caa25f173c1528574a25b1064832512b875a2e7a894c2dd0546205a893d10304622d7a80bd017047a08fc5a0501796b608ec5d54417a02e2f7220ac417082a15d2892c5d516bd448e1a08b9aa23b0a942e7911ca24314044a6511f9f32066288ec2f905f615d288dc1b7033144662a98af2a22f02647d950b780ce42dc326511585821ec2889c157054607fc0f351118aba098a887c5bf11bd24ce2408932a21b011c0d8802b00a5442e15182caa21341a432f510796f2433c59c51058b8a017402f8afd16d241dc1d6841909562db42488712a20708dc1168b7aa20314045ee50ff847e2de287ec2dd04a543ee16b82629f67011c809868f0c9a065c00780031f65404e02385fd0c4e404a7fccff91f2d3ff67fe819aa1f316fc2e082c1119943de2ea8b78a1eb1a4433750f3843643c62ae825ea1df0b5c876c1ff04b943ae05490e9825a017415180e92192401431650e7a13e24e2872c68f0cb1438e2a9853ea1c3438457a50cf82be433a870c2a316f119c6097805b0ce1437e0c890dd82be089a33ec6730cf9436e2de85c1042a07e2338c2cb01d219c43478630a1b340f404650d78d364356306808ca1a7029c0528adf032a2aea868cb5d05462dea867c5bd0b82084c0fd506ba0d604f2866c5890b024262865d0690c05432605480c4a18f0a8c0f350c587d211ec22550c380ba079a860c53b0b1216042e184df217f0ebc2af50bd8b8616f42e081fd045142ee2de85c11fcd1a2e34886568c131a2c3398608a173196485bc68f0c0d42d610d825c82cf167c0b350b38436414a856c14d095d17ce2f9868aa11b04e41744a858cb200542f7c68f0bdd1866846909f214216fc2de85c1123242b430c8147029a03f4490847d15e20ec41dd875995da0d0457346198eb242342df909f2142170430c8a1c8eb316f4846909f214217142bc85bf0b1a17042c5814701aa1d6407e8287080e2a1443380bb120542b6856908ca15f005c01d812301fd42b684f90a1057e0ba2846cf9b0b7a42b447285bf0b82423457250ada15e42b2858d0050ca942be2e082d7059e15e42df85810b7a0a4449789190b6e10ec487848909022e92856c5bd04de1f02854c6130119429e57281951581)) (q (ReplayFast.packedGroup 6 0x11c07181b521f23e3a8d9c05b008e0234306869b0d02194c31583c3000a170c5f385630682038c07085bf0b8244d689085d51f122de48709135129e0f1c1ab51878b1216045e984e9234944ce0028be706822dec5c08b95000a0eec8994be78b820b541a0800501c6016c02385bf0b7a17048d991872176449c1df83b9077a455c5e08bcb17362d9404682a30c1a253434d85030ba62f9a8c3c34123660014071805b008e16f41df83bd22ae2d1c5cd823b036a0234305860f0d321a5c32d8649230e132429f854121f2094a8c3cb47008e409c8c351b3800a0ef45c051b18a5627ea8d2c54301552efe5bd91331729256e5cf850113fd1fae295894e815716fc2de89ff0a6227f2002cbbf000a04bc4ad8fcf0fd6455a002c5c105aa02ac5df80052176038c11fd1a5047e46748d491af8baa44828d4cba1075e2e6a8cec23f17e60ebc5e9516d96da0ebc5b2423f87660ef45e240ab8b820b545df80052176016c02380ab22ca4524046860d0d361a045df9165000a42ec071805b047e44f41d883b706a244745eb5165877e45b2055cbbf000a42ec071805b008e45948a4808d0c1a1a6c34080ab16be463e5d08bab075a44745cf40ab80b6011c046860d0d3618ac5df80e30b7e16f42e0918f0546253407785d50ba602b40558bf3075a44ec2818574a2d30a848c1516580b616fc2de85c107720ecc5eb8ba122ca2db2890c5bf0b7a17045e58b7318020ed4151912117b944f6071805b18022dcc8b4911d17b92efe2e082d5177d447617a913ca23716fc2e0894908fe250a5dfc341177e04bc8ab83bb17352efe1a08005217646748a480e300b6011c2df85bd0b820234306869b0d022efc5af8b9b17560ed41dd8b9f174a140488d911d12992efe00290bb233a452402d8047011a0d041e180e30b7e170c2de85c1177e17548c982a3129a14042958531129e252c2af84d717960edc5e05193a3262dca11fd0bb047e2dca8c7c5d5231d467600290bb01c6016c02385bf0b7a17041df83b9077a455c1a08b9b16ca2f2c5e09165854608dc4a6808d0a06174c306869b17cf18ac5f380eea2af04bc0988ba483cb0f0c2e28139092212ac0f25029960208dc57e41e58b7e16f42e0894913ea07941638b5e800b3e6c0024ffd9ffa02325d7c2351f2d00160028baf17422d0407185bf0b1216042de83af07662e6c2748bab099627ec295916513f92ebe5d7800501c616fc2c485810b7a17041d883bb077e0edc1a891a5169e2f5c27484cb13f6252c28082c10a5646544be89fd04b207e25d7c005175e405c814914f075e44be5f585d517e540a62c48581065a13a48d6812f00b6011c046860f0d2e192407185bf0b7a170489784cb12960a8c2ea8b7320520672897c12f00b6011c046860d0d3618ac07185bf0b7a17046008bf3231e0eb489d82a3129a444e07785030ba62f9e05680ab0ae92ebe097800501c6016c02383b907660ef45eb8beb169e2f1411d808d0c1a183c34d86970c5619dc0099025159e0d0c8d78be6802716f4264919d0a7d001600280130776448a17dc69b0d01001600983bb077e405c0028341168d001602d812f008e0234306869b0d02194c30586990bfe0edc1dd80e30b7a17041a0916717822ebc1ad83570a02001488942f98aa62ea2009c34101c6016c0238013174a2e6c09883b5077a2e7c80b8bab011a182c30686990d3617fc31586812236001400882f905f603bc8ab912f16bd455e2de85c121b607e453681ff06ee01aa88dd13d06ae2d7c1bb90db14d9004e1a080e300b6011c09791a9202e0234306869b0d02453c1da8bbf0026446c89e9156a23717545ee8b7306ae436c1bb8a7e80270d0402380e32352016c0979017011a453c8d6860f0d2e19241778013066e132488d51af81a244aa5dfc60d0d36194c315812f00b63e248c79135177d46b65a985d516b52efe306869b0d0218ac09780e300b63e248c7835705460dcc1ba837701da2efc54181032357010c03c51a9825e016c2de85c107720ef45e08b4704760234305860d0d321a6c2ff862b0ca61a045d78357000a44d4889cb6521b607e453981ff00d52ebe11d805b06e60dd41bb8baf14e6436c0218b65222601ea8becb3b21b6299a8a1ca6d21b62d7a895c0cd025e016c2de85c1003a028c0fe80ef01d60a8c8a1503387622e824adc5c1024a0b5458047eb87623f3c5d047e98fd214c43f540e38b82038c89583bb12b60b545cd495b8b82038c89583b1068245f24acc7c90a5a256a3e4c5c120662562071d12b01c6026c3e491a4a34f140446951a587620eec5e247c9a2560edc3e4516f97ae2fcc280916ea3470ec48d0ca7921b62db28cfcb7921b62a0a3e4c0e30136023c04c912b07620efc1a88bd7170e29e486d8b6d054614048b7809901362e1c2de85c100a21f240e48bee82b3194c0ac516f865a16242c085bd0b8245bc5a740e381c60edc895519b829a0baa2f2c2dd1271038e0718237025e44ac02d8047011a183434d86530bca467c0ac919aa33f17948b3912aa2ab04bc02d9154a33b154c5f7516787760efc5e945e581c608dc02d812f008e0234306869b0ca617940ac912b0762459a0acc2a3046e016c0ac51918ba215d28bac04100fd1796895834106a30ec41df8bf281c744ac1db912b01c642ec8c9823fa1764642071c5e5047e) (ReplayFast.packedGroup 6 0x3fee0098bbf1ff60eb48974ffb800a014400990170c3216fc2de85c1207a0654080801d014607f47ff8097011e45147fd850116123f7c53a503d800a18642de85c115ea2b7c575908700be433c86d81fd15ba29740a8808f232d2efe00980050b7e16242c085c106822efc0289071217643fc81e8101003a06a483b83b5224541de85d8005078618641e084d7228a301428084178baa105a838c00506822efc0288013202e41c25dfc0050c32459c1dd83b7177e14045e050718136011c2df85bd0b8240f40ca8101003a028c0fe8fff069e0ed483b8ac700ba3f427ffc0050c32011c071805d011a183c34b86231ffe14040628aca9fff011c0628ad881c7011c071805f011a3ffc838503d8136001430c80470b7a17045738af5076a421c57590cf21b607e402f8add14ba07fc046802b06ee40f4035512389be44060e481a0a1f304cc56c8acb213b140455e4ffb96263f7c5414ad596f2132c59d4943800a2bd4163c5d515e1004e1d98ad500260ecc53c80050b7e17041dc83bf00a23fec1a08aed22ca2f5c0ca810100be2b3c051841912860b1c8324ffb800a0efc02883bd076629e402385bf0b822efc573805d046e0654080808d158e028c7fd4fad84762cea009c3b300262b565d083bd2245004e1d9801314f3001404b808f01362c2c53c8fdf15d9004e00283bf00a20ef456a823700ba0ecc02385bf0b820234305860f0d321a5c2fa8623002642741a08aed22ca06540808fad159d427600280470b7e17045738101003a2a7c830c029204f3f8c0294fad8146451a009cad500ba08dc00283bf00a2011c046860d0d36178c1de83b907663eb41a0801317ad3eb602e80050c32011c2df85c115ce2d1c5e0810102ae0d54051801500522a7a56ac3b315aa42ec5b683bd06822efa055c0050b7e16f42e08ae501562d7a56acfad000a0ee41df83bd15aa2efc07180510476004a7d6c08f01364682009c05f000a011c046860f0d2e19dc1a08aed22ca004c0ca9025159d2efe00285bf0b7a170457380ab16c92b5600285bf0b7a170456f80ab1675038e00285bf0b7a17045758b69015740840804051826604dc56a819515e100167cd8005013602648308bbf0156038c0028099011e026c83090f90b7e16f481383ad1f5a2eac5cf850100a242743f04fad81c6001404c808f0136418487c83ad015616fc2de85c1054625341d8910101c6418481385c10b7e01447d687c6a04f02ac07180050132023c04d906121f2409c5d583ad173e14041d7910f96822eac2df85890b0216f42748b9b099627ea813c0e3204e02ae0028099013641845df8005011e026c83091a322864564002808f22fa026c8d19061233e038c0028099011e026c83090f90b7e16242c085bd075e13a48a784cb13f614ac2ea9189015543e62df85bd0b822e1c5d08bf323420a8c2ea894d17d614041db8bd6a0c30ecc002809b011e02640718b8717424684813c2a317cd0146028800497cf16fc2e088cc93fb0b7449a494f85ce252e87c910e8fd70ed427440059f36253c071894b217608fc81389fd129e461c02d804717ce00144a590bb224e0234306869b0d02038c8c7902713fa253c8c3805b008e2f9c002894b2176449c046860d0d361a0431580e3054603bc05387eb076244f42ea8ab08fd717042df85bd129a170c2b187eb17e5409e4fe894f230e016c0238be7000a252c85d9127011a182c34c865b01c62de45af91270b7e16f417382d9037e41844bf49fd929e461c02d804717ce00144a590bb224e0234306869b0c5627f481383b31741409e4a780e300b60a8c07780a707662a924fed0bb07662db24a5c94b13fa038c4a781df047d27f64a5894f2352252c89a89fd16b646648db49fd929e461c89a901713fa252c89a80e316f246548d749fd97ce16f42e091329297253c8c3805b008e44d480b808d0c1e1a5c324860d0d3618ac5f3832d13fa252c1518b41175606d42659026929716042c484e901c6016c2df85bd0b822534077894b014e14c455849fd8b0244d42c4832d09d2405c4a7918717ce038c02d80470b7e16f42e089fd16822d7c5d581b5099627ec88f81510a56298e0fd81ff049d27f64a79135230e016c0239017011a2f9c4fe8a63167527f60718005129e44d44fe918700b6011c80b808d0c1a1a6c3408be70b7a17041d891ad226744cc0fc51ad96f2449489e49fd8b02162419684e90b7e170c2de8b4f0ac62fcc26591b113f9461e097903322ad44d689a83b3000a253c07185bf0b822e8415182e721f224d289ac3b317ce253c2de85c1169e2db45d0823b03f204bc899c1ff23692f9e7cd800517ce253c5dfcb8707622efa5f3c005129e0ecc5c3495b854623324a7cf9b22660f0c00285c317ce158c1a080e3230e42ec8a4895b025e253a4adc5bf0b7a2eac5cd8b5f0a860ed44ad494f80b6011c046860d0d361a04329862b21760f0c00285c317ce158c1a080e301c216fc2e0894f077644d24a7c5bf0b822f4c5b285430546253a8c3d133078600142e18be70ac60d0407191870776455c2de85bf01c60d045f383c3000a170c2b19133230e0ed480b805b008e17048d68bab16822e7c2a181b513fe093c28081ff236707e45af51ad81c60d045f383c3000a170c2b19187077616f42e091b303f207fc8da91aca36f17545a951b580b6))) (q (q (ReplayFast.packedGroup 6 0x2a404f8fd092b700142df85c1146a3cf44ad4f8996d20ef455e85bf077e2d945b980e38832111448440138026038c89f42c9974a2c042e285bf0b7a12ac5d0849113e908fe60085c509563eb45f940e380260b2407180cf0592004c07180cb1fee08fc1dd83b120563e245a58bc1153e2f8c046860f0d2e192483a4f898b02004c2c48ff70592038c11f83bb09d20ec423c80cb0b7a17047c48b4117362eac2658501221e255c07290310f193e2681585bf0b7a17041518f8b1f1225342808b13013e0234306869b0c56456c0764f8ba2de41527c4c2a30b021624274902b0b7a17047c4850102b2255c34d860d011a027c57d84cb16093e26589809f011a183434d862b1f162d1e07480a7156108fe5a3832d075e3e242e284ab019608fc5d28b5318022c3c5f591210096027c86b8158847f16fc2de8445047e3eb45808bab092214044fa4fad8b7e170415185d5129212445894b478b12160427483c114c62d1c7c4d15f173d2d1e5a38ba518020a8c5b8c50123092d1e2228b47221e14045d54b478baa3012531c1d3079f157427b40e3800a16fc2c485810b7a17045148a35148229541518501129a3cf41dd84e922c228f2009c013000a038c0678a1c81c70efc0098005079e038c0678a4c879f001482540e3877a40ac00982c901963fdc071869b0c1a02340678445077e0ecc00285c50b7e170451a8a4505460f3c4a480d1094d038e06786530c5611140028a29146a055c151911303d9004e1d980cb00262bb40718ada80270ecc16480cb077e004c4a18a9f14c62c3c04f9164953f2f5c04f8b0894c70a8c2e284ab088a446a4a1cba1013e2c023acc0051442027c52242c985922de40028a2d224a2dcc8c983b116e10b260028a2d019e0ecc5b680cb15fa038e04f80128197032c11b82351681032e7d68b5e80270ef481583bf1fee023400982e9077a40ac046860f0d2e19240658adf213606ac88c826281970ef4815808d0c1e1a5c324860d0d36194c31583bf019606ac7cb8b4116962d4c222894a81970efc131825d0aa607fc06582a31751032e0f3800f02ae03bc5a5844516a502ae866853e8027183434d862b16be2da45708b73088a44aa002cf9b000a011c2df85bd0b82004c0658ae5214e06540808759003a028c0718b9f076a2e6c1dc83ad076e02ac0fe9149174a017409a8b470119038e00280cb214e2b942df85c10202007400987592116186402f80e3168242ec5af8bbf0a022eac16481350c030efc5d242c9808e298a071c05f000a032c8538ae515323ee408180130eb2422c5bd8fdd0bee1a6c30080e3026a049c5d28b0120663f7c536837700d1038e00980cb16f600145728a990eb23f742fa86990c1608bc02f80470119032e009800501960b2485d8bbf0772250c1a780e31f120edc20b40e38b7e011c2e08a9f01c604043ac80a3075a0edc5a3808d00ba016455e8b7314d23f7c8824b47808e183c34b862306822b3c8a38bea953f065407142c9819600141648943876e0142164c0132316032c1da834f000a0b2480d8ae7168e02640ca8a9e8593032c1dc8341075a0edc89740e3876e250a065c0050c32038c16490bb1ff6065487c80e3059242ec7fd85bf0b82040400e80130eb243fc02380cb15422da4014805d14c70234023860b0d3217d481340cb81c60b2485d8ffb0b7e1704080801f003a004c3ac90ff0196011c02f808d000a186485d80470c161a642fa8a630a0241845484a6397a6301426b83368593032c0718013000a405c164819514c604cc02883bb158d298e07190170026032c7f182c9800a2bd47fd8ae315d62b9c56f805f05920eec02842c9836a02640028619008e16f42e0808d0c1e1a5c3248ffd032e14a40a88a628197038c00980050c320b2485d8ffb032a1d6487c90ff1ffe032a821c2dd0279032e7fd85bf0b8204040518195000a186402380cb00be023430786970c4640f4821850122c6031a821c047228e2dca81ed09d15b1032e0238b6915962f7402e84190195407e5c18b5d0a022e52164c005059201447ffc34120790b2600980e3202e0b247f1c5bf0b820404051801d032a1d642de85c103fa3ffa164c32d0b02162427480050b862bd45758adf09963f8c02883b10ac60b243e44fe38996017c0028ae3036a02640238ffc953f46345634a79888215d23acc0970132407c8bc40e38026001402385bf0b7a17041d983bf077a29e40288759020200740fe8bbf01c62e045e08a9f00be00a4046860b0d3217d47ee80531fc62d1a071c5c10b7e1d64080801d0766038c0d484d5226d2efe881912716b9038e2e085bd0b7e004c3ac8101003a07f40518195000a0efc02883b314f2011c8c580e300ba023430586990bea0d0453c8b4f154a3f745c34759800a0ecc1de87588027001430c8013177e2eac8218501173e0ed45cd83ad22ed410e5df80aa858f0eec1634ffb800a44fa5dfc0050c322efc7fd90bb20e246748b6850120ae410c5e05071802642ec83885bf0b82040400e81a90b1216041969122a0e3001430c8aed15ea0eb48434ffb800a2efc81e8051002618642df85bd0b82405c7fd919d20e20654080801d014607f48b6850120ee415e1da9056a0ef3ffc53c83af178141c657683af15cd40f600286190b7e16f42e083b106a20edc5768bd70202140400e81fd16d9) (ReplayFast.packedGroup 6 0x407c59f8b5d21a22e54372894d0baa05645c6869b0c8e0eec83a8b809033004c8c5812f00b616f42e0881903f207f40ff815f1f5a0ecc1de8b4b17062ca45eb902b035a3e227d6c0130b7a20642e081f903fe462c097805b077e0ef48158ad9129e11148b290811f13028416c8f8e97cf17142df85c115fe2e3422283b309562e1c248897b05822522533cafb22e2299a337c66f14492cee27680569557004c1758b3b0cde293240cc0130b8220645c18aab16d124ce2df85c1126a24cc5ee4bcf96d22e0c2e185c122e520661d9881894d71844046466f8096004c8c5812f00b629ac56c894f088a2c3c16e809d011a1844348866f22152b6649e8b8c94d70f0c8ae894e94bf17142e185c1044e047c56c82a314d6206c2228b0f22e229fa40dc5bf0b8224d440d82dd0406297a535c5bf0b822bfc5358b8d020e11143b14ad98b7e2d745348afd16e6041c16e84450ed127f600285bf0b8228b45188a211e7a0a8c4fe48198026170440c8b3b167e2aae15182e714f30b644624a25927a2d4a40cc013144a0efc025918b025e206453c82a302ae24f45f5805b171a0284046860d0d3618ac32981e703fe40d40818aab014e03a253cc93d16e520662e285bf0b86170411383a714f20a8c56c8819170e2fac101844510352b6653f893d888a253a40cc5bf0b820ddc40c893d040611145c64a798b7e29a45b98b6d088a3e22539c04b025e016c52682a302ae29cc306869b0c56194c0f381ff206a414408180ed01d202a48a94a7394c62e1c585809d0119298e04680a1013e2bfa526c5c5095616fc5ae8afd16e62db416e8445092225ea512d18b025e016c0028a29148a28b4518804b01420a8c0ab808d0c1a1a6c315865303ce07fc1018201142628940208a1700ee029c08180e892b72e845cf85c50b8616f453683a7023e0ddc083877091a7006402b48cd8a02439a2e8c04b21d508fe22285d5047d105e2e284ab000a16fc2e08f3d149a291451082c78922252214fc5bf0b7a170446988cd06a6231a009c29f082e2b9457a82c70026105c14f8af515be2bac57290db0b8a16242c085c309d22b9c2658ad9074e175481f44178b82004c2de81fd000a105c51a8a791751105e02d829f0b82004c2de81fd003207e40ff90db219e077c0978a63065a0eec1d7895b0ba229e4539841717c529ce2e1855f0b8a0e9c5398ad916af14c482d4a7980322b522e8c5890b021742539c5bf17e6467c8a88f8892b7001452080051452012c4ad4a63853e405c00985bd21b617142df85890b02170c2748a7914c611e41d883a714e62b2c5f1905917ae29d448b892711e602548aa8acf87d23cda539c5c30b8a436c1d385bd0b8207e40ff81fd0b021624274902b02a2077c56790db03be16f456c8a7322fa2d5c5a74ad98b7e16f456c891694e716f42658bc514e62d5e1bb853111e92b66493835311e52b3e02d8ad917e6467c8838bd301522b3a531c29f22be170400985bd219e436c0fc81ff053e016c0978be70b02162427483c114c629e42c0858909d22d5c2df8fad122e24245e7916317a53eb62de85c1088a111c6008bcf124e234427f82a1854246425f3d02b000a29044ad83b114b91d2e3a582c10e9929e62e080130b7a29e40fe4a5d800a295452dc5d514990a7e2e080130b7a07f486d85c50b860ecc1d383bf077a0a7c5788ae715d62bb452e8a7906ee2acc20c88ec853f004c1de83bf0b86171486d83b3074e17042de81fd03be16fc14f8b9f1742450c5d28b9b14f20ddc2228ac10832266214fc05b053e0ecc2de80130b8207e40ff81fd21b6433c81583bf17ce29e452d8b4b15962f045eb8a7517ba08ec0548f8b883202548324a5b877e40ac02d90db076617042de81fd02a200640fc81ff219e296c0548f8b088a3f944a54f8b97d62f2c5998a7f159f0bd40188377012a01ac00a914d0c05296e2e185c5074e16fc8a98acf14b63e261bb88ee97cf00144ad8a4094f30074066495b800a28a45228a25142608ec0188377012a255e86c806a802716242c085bd0b82004c14f913f025e455c5cf8b4116be2eac1dd850109d22e6c88784cb01ce255a14fc29f15ca0efc028429f877e455a009c013227e0a7c4ad8a79173e2eac2808be697ef001451a832d0b7e16f48a58057007640bc83e878297cf0cb42df85bd12320eec8a54b718356015a53cca7917c617541dd8bdc94f30cb415185bf0b7a170446688d3088a14048b38c0092b70a7c00985810b1216f4274895b173e2d045cd8bab09961404493495b8b02004c2c484e9053e44fc2e082a312b62f8c82c88d092b70a7c009913f12b60ec41518a790b7e170446685c50b8616f42e088d30a020d4c46383a7180a00ec56ac1d300ad29e600285bd0b82469c52a495b85462f9c2228b7118010a7e009913f16be2da45bc829f077644e22e8c05703a6138214fcb790b7e16242c085bd0b822d942748ad511a2245c49380e38542111c2e891828027004c0718ae515d62b841de8ab30c32140c2df85c1077e2b9c5788419119624242e9829f14f1038e0098f89077a032c7fb85bf077e256c5fb8b9f17362e940718ac097ef0efc1d985c105463e2c5f3915317ee2f045ee841911952fde2e09153088a2f2c465841301aa2fda7c5d02b17ce454c7c580a917822f7454f912c9f1711148a98b0f22ca)) (q (ReplayFast.packedGroup 6 0xb1c0718a35038e18040718b9f002642ec5af82c7175614040028a35038e2c047dd895a81c70b1c00980050b1216040718a41038e1984300c3af0c02157438e466181c600145208013058e198227fcfa91625038e00990bb1fee038c16384ff0dc60ebc0e387c70aba18023e3c5890b021c7626f86e591a6068a371c01321763fdc07182c709fe19862e186010cc2157a340c5bd0b82023402686e50a022f4a330c1c7034e2cec305c019034118060e382e904c513fe09790bb229200142df85bd0b82295451685010546253437281590d36183404683b10eb10b1e1df80e28543071c11fc8d3034107960028a5081c7004c85d8ff7000a16fc2de915701c628d45cf8b5f16022e940e3844503ca2eac8a485010e3a2fdc5cd911d0d021a6c306808d01223eec53641e5974a001451a8b0121760ecc1de8ba112862e6c0f28491009a023430886910d1a121420c840f1582034c5d140e3802642ec0718bdd16d20a8c89d8bdd161217142df85c1076612ac5eb8491129212044a240e3802642ec07182e905422c3c5b982a305b608fa150d0f70546175411f82db1625038e8ab801321763fdc2bc85bf0b0217041d980e3077a079c15081c705d2097413181ff0aa616d420b82c7013e2bf458782a3088a254449a82910f8d105e2df85c116162fac5b6844505460b6c49a42c7811a183434d86530c562ffc2228b770546431c00780ee854308dc8148b7316da11140f241e78b8a12ac2e0804d16ca2f2c5e28b050546124437140e78b7e170458c8b3315f20a8c22282c681c7001451682a3082d004e00980e315d6079c1508ae307622bb40028a1d15be012c02f8ae52316039c8318133019e2aca073c60f0d2e192407342a181c6004c5788ae315ca0b9c4a782d909022372073c0e715bd079e00980e315c62b6c04e8ae502522b7c0258aeb00be462c046860f0d2e1924073d0832135038e00980050b86016c0718a35173e2d045bd804b045e079c27f8601076240cc2b182a117562d042c48581077613a45cd91a50996039c3e44601800a28d42bc85bf0b1a2e942228ba920222c841428a990502218227fc3bf16f62d041d99157000a28d4117804b00b62e84150d0630c1e1a5c31180cf21922b020f3c0e31682004c5bd822f00962e7c02d8b01024a02741508bab011a182c34c865b03ce0b7c0d982530a8640ca0f3cb01024a016c5bd809d1682012c117808d0c161a6432d8bab05d62e7c0028a350b7e16f45d28445175240440f38b2102a60b7c88f82530a5225fa150cb7b1602027409282eb168208bc02582df0366180402d85bf0b7a17042228f8f126a25fc0ff81e32365079e0028a35035606b402b803d1641038e02d8013000a04bc8c580e30cc20ec40f38a4116962e0c5eb804b0142023430786970c46033c8648aca83cf206400986610762079c17385c30762158c2e082a1213e0b0427f429f85820a7a466c5bd0b820a8c46641e7a31604bc02d85bd0b822e545ad8bf300960284046860d0c1e1a6c34b862b0ca619240f382d9036645ac7c741e7800a2954097805b16f243840ab81e703fe080c541903502062d1a4becb571251111e2238574927b00142de85c1145a2914151850121451d7e1dd84e88cc320648af875f1032004c539866115b1206e0028a5a8ebf004c173466185b20a8227fc52b11a90a864a584470b820a8485043518b7a170480f90d121cd08fe2df85bd0b8224d449c84450a023002071c0131032462c097805b01c62d2c5c18be316120b7404e823f22762f74330875e847f2e0c58482dd17c60bac2e185bd0b822da41518939126614ac1d885631275038e00982eb103208fc4c4893d0ebe0d4416c83bb01c50a8627f82a11189038e5898afb0b7e16242c085bd0b8213a458284cb12fa24dc071898686a3462c16e835116b616242c085c307620eec2b18b4f09d2206a1a8c09d05ba04bc02d83510cc3012c2de85c1076207e40ff82190cc23e3c0d68b2c86a30b74097805b009616f42e0835103f207fc10c8f91035a2ce249ec0131032298c52e8a67144a00ec539894f025e016c04e804b2316023430786970cee0bac49e82dd14fe0ebc025812f00b62fac2a18b7122fd29fe223804b0b1216042de85c109d22f2c17a84cb066624dc4c385a722d129ce49e8c0094c70bac2e2811f14c6299e49e8b0e94c716fc2de85c105ba298c49e866f14fd298e2df8c011506111408387689313462c097805b000a28c459f8b95127a2e343af803b009600145188aff0b7a17041d883bb03fa2e1c5c08151013e132c5b8911e8ebf170c2de85c11fa607e211fc01305d620648c5812f00b616242c085c31f1208fc2f2875f07620eec2b1902b09d226241518aab20c6183434d862b0ca6298c007815701de05645ad4a638076079c0f682010a022ce47a18c0493132de457e8b6d05ba206e2a189888ebf004c40c82eb1f1217142e185c1044e047c3af8a67047e0ec4009881905d63e242e2811f0ebe0a8c2e18227103608fc0ab804b0546462c097805b077629cc34d860d14c62aae8b78bc494e70a8c02d865302b2079c1018a828ebf16fc2de85c116f22bf453482dd0cdf041c3b4875f01c61db22f2c0050b7a170452a8a2d1442140415185e4847f004c40c82eb155619bc52f89fd231629cc11f8b529f13462c2df85bd0b82) (q (ReplayFast.packedGroup 6 0x3ee408181332316065414283c9013a0b747df43c9850a2cfc54a8b1d02a63edc06542f9832a2ad455f8ab90252027416e8f8f03fe08047d58abc82b308c40ac429f80be3ee40818fdf032a00145188a1b20de284c50b8231009204cc017829f05934364033429f800a07fc1018fab1459079e85d85bd009a1bcc56383bd207905660ca80051462417c50d8a2102660b7400281951436012402f8fb902063efa065c0a5018902ae00980e1015605640d59097038e032a0acc0ab0026038430c81a111a6032e05590bb000a290451681e70a022952055c013000a15e42df858d0b8202ac7ef8101003a42ac06582f902b228d45368a9916be07348478287164242f41e441598b7e1704080801d2156028c7dc8fdf01c218640ca85c50af2170c2c58159200e0a7c16483b101aa101c20a83a906a2457a20ac01f002e0ca21e4c2810fe10be600980ab1f72038430c83c9173e2d7c280814717560be413143c98b7e170408080171f723f7c070861900ae0562164c2850b8a170c1d3835116d22b2c5eb8a7500ba04cc06280950bd10a7e2df85c10202028c0708619032a17142e183b3074e0efc1de805106a22da45658bd714ea2f745e0805d1f1505660a3894b000a17142e18a41145a0d4c280829f14aa038e1d983a68157004c0558b9f0b7a1704811805f160203848538127032a0a1430c80cb16be14045d583b31286023430786970c46056406240ab802616f42e090230af2004c0ca858101c60b240e985b50156073417481ab0792105406d8be101c218642e285790b160d441ed8fb902460e5c205843c882b16242c080e303a6138407086190a0610545f1450381c218642e283511f72048c03a82608793405c00980e1032a18641e4907b16122ca45658aa105b613fe0528ff4890b015c20bc5c50b7e170485744158a5625f21a8c35112950f2681e813316ee140455884ff014a0a1402f8fd1207902ae00980e307660b240d581cd03a602ac12b8fab05d2004c07086190b82032c20a8b0907922da220ac195050a038430c805f16ee105409984851f2e19343478416890b04cc57d8a8f162e434c220c2db1fe9105e3098627011a03140528a89013e2a9220ac5c1156a0f2616d88c503c6200a055c5bd01550b2600985bd0b82408c00980e30b860b24174841704b90d461a9829f853e2362164c01301c60b1e01e8f44850b01240258aba82b3028c7c140e381c2186400285bd0b8228a45208a21047604a40718a550a02408c51640e7803a3e0a071c05f009600142de85c107661d64046860f0d2e1924071819d02a2055c0fe8a2c81c700142de84c90a7e154c5284013800a15e42df858d0b02170c2e080132176038c30c8ae515d62874570913f0a06039c57181590396070c1df85b505ce2b74112828515e20b6410082c90fe6174c220881704d215d20accae315ca0b9c16c81a10f6605740dc8adc81cf038c00990bb227e039c57940e38026038c163815885931fe4422828d10390566071801302b22dec85d8b5f173e170c2de82c9175614041a88b21044a08040dc879e86a300148078a3485932dec85d8b5f0b8606840ae8b21044a0efc10081b90f362e920acc005146a0b240e385c321760f22071c01302b2038c1518351082a072c173860b17210d4607182a302b2004c85d84850bca0d44305c5c114f117962e0894b034e13541df85e514f22e0a2f2c44517fd12160ac82e6882b038c1518159002642ec00285bf0b8228c420a82e7090a0b6449a4485800a0efc79e4415800a28c452085c314aa206c1d885631279038e00990bb000a28b42f280e3000a004c85d8a2d02b22d742bc858d0b020b9c16c80d50b6e0a1c47487b3051e21620acc013082a42ec8a4812f090a05640e382c90b860f261e484179f7608a21e4c1c704be182c20b4159854604bc85d8ff7000a16fc2c485810b8616f42e08a4114aa206c28083b1129a05641dd869b147a183433582f50d020f240e4855f09be25621e4c005148a2954280866104ba07fc0f586590d1e1a1c1e483588cc30b5c165448581c6004c85d80050af216fc2c685c1145a0b2458c80cf157a012405490c9050a2a4430f803505021a6442b88610c2e039405e4417838e069c59d90c0882b004c15081e68593071c7c341e7800a2944073c5bd09aa438a071c01321763fdc00285c30b7a038c0738a35173e2dec5af81e7175614041638057007a00ec817822520ba41f439d42c7800a28d40e58ba883cf0ecc580812516f6027485d8bbf077a2e6c026808d0c221a443468b5f0b8a16fc2e08ba1077e12ac5d2844509220b244a484850a060a9420a40e781c60bac00990bb000a170c2de85c101ce29045c18b0916d22f3c16e82a3007624e449983bf17c614ac298893b126e2cec2b040e781c60bac00990bb0b86170416380e7082e0a8c0f38057038608941a888cd16262ce410091288c0305740c7441785d642ec5ae8b7915fa0b7420b803b00ae17960e58b76882f2bf42e285bf0b7a170408f866f14d1039e1d980e683cf17142df85c30b7a170401d902f007e41f41d487630eca0d4c3b040e78026038c17582c721762efc7fb83bf14be29345f3803b0b8a12ac85d83bd03ce04bc02b81ab0386252c20b80e7088a028410090011f1d0b1e85d8005146227f41df85e481c7004c00285890b02) (ReplayFast.packedGroup 6 0x55c02d822f0076348c16f8105027a18ec348865703d218be0ff8625a06a17e603d8475023917be6918e591cf608bc02580cf18be02640da82e59fba17d434c86451f2d079e0f382e50bf217ba307d06b00a517e6312823100ba183c6858d7f1846330c0ab820303d2195434b85f90a05183e02e8231025e0a8c317815703da195434b860e8c93304c0848c0c8c5f01746688d190406029c08481eb05f203a2172c1e705ca17be6c48e291ca6016c151823b02ae17ba315c05b014e041407442e583ce0b94312cd830c4a311a314c4bd004518967118099009604bc02d82310ba7174c68d46238a3617322f7c1ed0caa1a5c2f745d39f263f72172c05d0462079c17281570c1e1a5c32a81ed0546308c68585031f62174a307c2310bdf19242e9c04b04de3e5a281c0991fb90b9602e823103ce30f46bf8047013204bc1518d19037e00a405380530bea1a64314865101d2040c1e441e7818a0b946c48e291ca608ec02d8157054607b4329869b0cd604bc06781e722150b9606285ef0a06033c6d982dd013a360c097823105ca06cc3d98d1b020a3f1c0a98def03a239ba281c23100ba055c06785d30a06330c6bd820303d2194c34d865d0366183a30fc61f020e0414655461f998a0424686460f8462183a2e9c157009608c42818d7b025202742e9460f813a0b74125435180ba04bc151835101d117be1188e231afe017409782a3019e36bc04e85ef19a2080c08381eb0cb21a3c30386310c1d17be16e809d054604bc11885ef03fe40d4081860d8c1a04f2309c4911c89183602e863b0c6e1a4434d86570c5646022f7c2310546027416e812f00ba07ac329869b0c6e04f4242c1051a3106568048652818b06540628e2f1cf639646b28d8b015204b4117804b03663fe2062c0c51b1238a47298d5f00b60a8c11d815703da195434b862308810316062860d090a17ba308cf99032d183e033800101d112160ab805d009608c42818cc3040607a424286548c1b08c47118d7f1aaa334402e812f054602a410181eb0cb21a3c31880e9082f042468c40c5882e03142f7cd830bde3562305c523074117be22086250d22192c02582310366065c2f4c1530bcb37bc8088e6e818b140c6a48133046203122e9c2dd0b6e121634b8649090916de02e86390caa04f40f48579820607fc81a40c5809606cc7cb864d0d1e189c06280a51a15140e0ab805d04620a8c0f686550d2e19240258231090b06cc7cb4441825e012c86444179afe3554024812f1c460a8c118841702060f248a08654882f355414fc0a9009243a20cac195053e362a142c021032506560ca8e291c4630f46bf82851aa90f2602e81ed03d605540ff90531bd50a160978099008e0a8c02e82312192187c31286230d321a4434b85f5050a195c33681eb0486442a142c04700ba404c3478659164e07b20cac23b050a308c6c48d49013206d40ca42858476012c02d812f07920a8c0ab81ed0caa194c34b869b0c9219ac7cb828522150f26729823b025e35646238355836a445a1a8c1ed05f31a2c317426f836609ba14fce2f1cf6317c6b2822f013206d40968fb2850b0b64137c1b718a5079e16c82db1b6d06560998fb281c73e6c00940cb88fe20e2055c6730d1102362ff80518d3218a2009c0050b86170400980e101560b9c30c805114822e7c5c182d9118a023485d8b6903c609bc1138fdb04490236009819501560b9c2e0805115962e0c5cf82d90266001452085bf169642141e4810101462a847fa8b2903a22f82028c01301c2186405585bf0b82017c0658fdf1f720404081801d00a2429c5bd8a6d15320124049802f011a42ec5af850104062eac03383bd0c0606a45cd8697077e132433b90251749023600980cb1fbe01445368fb9153200bc07090a7009202ac5bd8005146a16fc2e08101003a040c02f8b41036602340718b5f1f5642f40e88ba881c708bc0498f97040642da046c051002600140718a3480a3032c0098fdf01560b9c2e1829f00a242ec113808d03ce070c82e826f8b82200c160880083cf004c05580cb053e038e2df85c10202005c02b408d802602ac17380cb1fbe038430c8051217617142e1901f01c60d42028c01301c216040ca861901560b9c065829f0b7e170408080a31f723f7c02f85c50af2170c142918b06a20e9c1d880d500a216dc0a4826f018a18943488611011a0be404981e714f90be65c68b8b08223c84489426f8b0215e42db8abf15a6079e16c81599e4225e2065c05f0026038405582e702b20d540d580cb214e2c045bd8049024e079c5a090bb03862efc5af8b210402400a0f3c2df01c2429c093804900be18642e0822f118a400c0ff81e31f562d7a065c3550356004c055815900be0b9c13790bb03862efc0f38f8302662efc070861905ce028c17c80cb15f22a2416c8ff4819704cc02480ca85f304cc57f8b1d08822a520f3c05f032a2ad455f82f905ba079a137c01301560b9c1aa8159082e09ba065c5c1013a0b747c7808d118a183c0f186971522188c065441781c218641a884170b8a15e42df858d0b823ee4080801d02460a1c03a8192879306cc3d94355802602ac0ac8485002505660028a3502b228c2137c2eb00be06ac070826f12960d540ca828523160be42df85c10202028c1e48afb15f22a240a98035032e00542f7864c8793))))) (q (q (q (ReplayFast.packedGroup 6 0x28724a2c9450d1924e611081e71272049450ec04b1f9124e611081e7020640d40ff81b31271233610288cc943709a41534a1786f601a2509c471080d079e6bf81e71c4527f60ff9078802b031c7a880149313155c2e6498780420c9a4adc5970b9924e604e815700ba0b7c326422183ce06cc11047f99996404467d422183ce055c1168221013224e44ad87f9198925f60ab906d12f319140f647f98406009c3fc495b927208840f38157045a20644bc820312b632aa4bcc157045a07a432a906912f90be607482f903d924e649c822103ce055c116895b1a19255e2fc8076927308840f389790082055c11689870c8e3e8482685fd03d2140c4ab81ff00f620641cb8d071a6e034449c498782ae08b40cb497d8a0625f40688d0692fb140c69c834b068634dc1d78d3092f320040ab822d1a26256e28189598bea3f5c0cb49578132140c029802d1a4d24e61a58d388eb31d6432a422183ce24e40498221198a30344a8c0cf1279253e6d590111bb5252e1cd807a9277206449d49498a3a089249cc1e702ae08b41108939198a080c0f490e50c0e331430f87c71a1924e60ab822d1272303410181e921ca181c60686490f8e304a4a2c64b128718fc1494939819e24f41018938927b206465b493982ae08b40f490e50c0e20646838cb70fe700bc08480668f8f00bc033469b9032306a110c1e7044230ac01d862502ae08b40ff86508443079c3f9866d147e304c40c87c7183630cc020869b03fe01dc03d8119127203442e68c811826088428d851f18d210341fc89d29273304c3e38c330082206460d869b03fe01ec03b8119048e24e40688c81127a31fc1cd839718d210341fc896d0766144a49ec543190e0ef419f8c74927301047f547f383ce1fcc10080cf103224e46a9493b95922b2c2e64939a02235ca49acd0710331a347da868a8fe7079c34dc157045a19460f4865520e6065a172c0cf1a0d079e0f386511031079e0f38daf013a0b9461e869b013a049416f881d1bd601043f981ff126a24de0818076926b011c7e447f3845a0174125864d0cbe000c3f94933824a0414014860e91a70bf419442e583ce36bc04e82e50d37334408382df040608b402e869b00061932466c03102aa019c85c81e885cb36bc04e803b05be0b9440ec05d0402055432641e783ce33441018093119a206468c8109005e2072466ccd10126080c68c8109005e019c3019069119a014c61e48cd99a234640178093021220760338603200a033c3458d54903306fc61e4221808208841cf807a902f08842e641e783ce30f40df81e7187a03144008d191bd6010404c8b4b1692029c01480530bea17dc8368faf1032040c08c8147017e205c6aa80d11c860fe4719881d03fe01ec1cf85cc903b08b440dc64503d520662fe85f100822d2c5a4822d00ee01e40ff822104960b5c799814e902f00a404c80530bea011c116805d025a1782400c099045a00ac10081550ff307a432a87f3a0d2014a0f3c1e70ca306e472390111bd5079e0628d19014e079c08180cf1aaa04b432880a11c82035472181470fe6031c20883b11c891fce3108fd50f93191407447c7845a08043cdc0350c81079e5a58b49007640d403c81ff019e148c6aa81e7014239041cc85cc8c83055414081e902f6190432a46f382121bca3b2cfa10bfa014a3b1c3e30ec30c541fd4759a0e61a3238ec1ff03151bce0538350800f017c003464d845a1932142c01b05091a6e02c900c8d3301644ab469780ba2a121a8c23706a11a5611890fc8d2701648bd4691846a413a347c34b1ea9014e023805281d3016c07441978096065a035c05900d501b602c806c83d301740f440eb80b603aa077c05b01dd019e02c806686b3017c1ac4333809a0cca076c05b01d90676025819c8333012c0cc419b8096066a063c049018d032602480c886af017c1ab435b80be0d6a034c05900d107b602e81ec86bb017c1ae41eb80ba07aa2f3c6970bcd199e34b86668c831a5c320461b8d2e186a2efc6990bbd19fe34c867e8ce719cc34a46698d1e1a4a321c68f0c8518fe34886688c771a4431d45e38d36178a2f5c69b0c7d00562f580148bcf179c00a45e38bc600522efc5df0029183e04b80470c1d0b2e151812f046e0b2a371c047024a02640da8029020a183a346c04b175d1a2e05480491fc118ae092862a8d13165c7a44687808a3d0a288c5bd0a210ae62e082b8880f1664203445b8b7e116a28ac5bd0a2911762df845c88bf16fc22f44598b7e1162206c599081910262cc8408880b1664202440b8b32102a289c5bd0a25145e2de85168a1f16f428742878b360a1a144c59b051116d62cb85b48b73165c2dc42bb8b820aea15bc5c1056d11862df84608d03001483345b38b5616ca33bc59b1e9d19be0028a488cdb0014520466b800a28f2330c005147119660028a1a8ca7001451a465180762dc40628d7f007638a471181e704020b922f7c39b0b99079e714822d00ba079c16b85ef03d6191614e82cc8bdf19540adc69702b50b966f58f431c8d079e09680491c5208b402e8f8e82b704b4024815a818b03140f38e2f1cf6362c72c822f00b6055c2f78dbf013a0b94671820303660b7c32642e59cf617bc6df8e590c8a317c1728d228c9b3d5c0f442e5836a0274117804b05c9191673d85ef1b7e02746c581251cb2) (ReplayFast.packedGroup 6 0x7b2074c001046a055c06280e919c60a8c0f68655200a11040678cb681d308d40ab90b3206a07fc0f48655200a41cc06780ad0882354c0d7868c815b1a2c6b24051825e04946df400f820640d4001cc2b020a304a000c0c51afe388c0ad8c3d00063344000800f02aa36bc30982c904723924092808f004e105c2fa85f70bf601447c6863b00ce04fc0ff81e104c203a40768555015a390424884488593388c0628d7f02b630f40018cd10002023c0aa8daf024a011c02d8f930c260494007808f004e011c02d8053035609740ff82c88c270494007808f004e011c02d82d70c1e04f40d586370c763e34723806703fe29ac11c8e490c1b154c12f4155818a388c0ad800319a2055400041e78ab617320aac2e31afe30f4007808f004e34640538155011608e472481e7082f014c0d58a2882ab35fc61e82e3001e023c01388cd1bd6055420b448580a21f2220bc00f011e0b8c0138053035609740ff80670bfe41b440d41e78bea17dc0288f8d01d2078403341558bee3e3403381ff03cd003e083826f1b5d00060ad8c3d1c4638bc11b800319a2023c20b80271afe003c00081ab0bfe019c0ff812f008e016c062825d14d643d40aa4417800635fc20b8cd083cf193412e415585ae0b2a001c15b187a2d2c5a480c5000606ac0de8deb21660104306400382b630f46bf8e2302aa36bc242800300523462001c097024a011c02d80530bf641a431d813f0d0a08e472483b3077e184c7204001801e17d4029800100060d42007c2a3046e01448368631001e07b20aac0c502b6388c6bf81e702aa18721e4c2e32166010410d83c882ab30f468c80a700520d44318815102aa18b46f5861b0082086c05e827d031619360e78e468c630a8c09780e883cf03140ad8e231afe040c0f3861d9c5e09be17182d283cf30f48598deb046e0a8c68c802b014e190434b81ff061e01dc0218e3282b7031471181e70c3a33446bf815b1b5e0494083826f0c99181630186050c3618ec05e828b027909be04881ab0062081446680671c8e08e43028e490c76154c87d813c83d708dc15182db04dd056e66881ab1c463464053810903d638bc17180cf1aaa04b40ad862d0f9107ae084802f014e08dc151812f0de603a40a881550c5a18c46f5861b21ca00f405e81eb04fa1c7230ec1e703563eea2dbc21d0a2a16440b082870321079e6bf8e2303ce36bc2db8cd1018a193404881070c3a23322dbc0c51afe388c0f38daf0b6e02145a48b4b12ae37ac01d8d190c5f00d431786408b6f2d245a589571bd612142db861d9a32055405380350502088430b861d00a2190c31581e102f5255e01d81cd2166183610d825f00f6147c79c45b7890a34640aa8125014e00d411086410c3607fc2db82d704ba074c723426f824a18320f3c0c51c4635fc0f382e304de33440678d551a32255c042864d0ba700bc2e94957821202a451282391c92255c6f581cd1453098c2a98e4692af00bc1028956944b2334326c2c71bd509be1718b4b1692346413780850c9a37ac3d8c1cd2169193601d82e3006a15e632081ff206a0f2603d82610232147c2e6426f81aa390c13782391c920ecc1de8e41067e38e2137cd7f019e3554054812d0092016c53590a91fde0b34872829d04de0f220f3ce231afe031471782a303ce33442bc8deb039a0aec3d8457982aa1bcc68c41e79afe38bc0978e23054603140678d551a3202a47d281e70c4237ac7ea90b304df040c07441e782aa08dc053803506a215e432040c583ce362471480c518a609bc72982350c9a026c74983b31d320ebc74584cb208a193c339854b0a69193611a804b144a193474a83bf07763a642658e8a8c9b016c09885e10bea1932512c235208a3e842fe864d9a3e17a60148052818b079c714864d03ce17a46db8e291ca6055c6c4805b046a012c0628a250122027c66d8e930076347c0538105075e3a2c51480350c8208840ff861700f6177c1cb82f11d0528a66fa90111d2d28967148d891b6e04940ab805b046a347c053810505f20a7411a804b1f8517a60f38e290bd219360d581af201e37d22f4c1e71ca638a46c48819019e357a2e9c2050c81088601a82810179079e0f382210ba636cc6c1822f05be049404e805b0096346c0828fbe8ba7079c11081b31b0608bc2e98099188e0b4434586271f4217a40cb45d38442079c1178d830366193462385d3026239b41df8e711a36140c2fa8fd70336132c1dd8e648627016c02580250082010c0298d1b1bde39842fb80a702a60a047d785e3062603022e9c22f00b6012c2e949578502207603380bd0c36180a326c1e70442360c117864d025a0b42326cd1b014e016c0258685200a3e94168c0cf1ab108860f38157045e088410181e90caa41cc0d9868c8443079c1108cc305a206cc0ab809d00ba0b7c32681ff103a35f4020813912ad0b461108cc31af6079c0d980c505a2308c5128d0a85a306cc01d8157045e1a34323904d03d207b40ff829d05a201da512c503143b17d449bcfd70d191b8e0678d488443079c11086e3126d24e61a183af19dd24de09281390c3e2872371c22103ce24e43718936944317d4836880183da0a7416a46e3836a2004092809d02ae017402582df0dc6193468981ff008201dc0818fc8926f02740d982df103a30cc020815700ba19340ff8125126e)) (q (ReplayFast.packedGroup 6 0x40c0f58067015a033c60640ada166033c0d78c3280cf055c083806702ae42cc81a81ff03d2195480280ad08821912033cce300ce32da083c15718be306c033c2a3088242c40f640518206056c03381eb00a242cc4a8406782ae04f4033405182b6040c0f58051019e041a0adc15718be04f6151875903d9041e371869b127a00d481a80ed83fe1902033cd23020a36fa028c15b1825003e00780c5000201440768d1b036e360c120802900a617dc7c68faf020e055409e806719ad04f66c181b70052014c2fb8faf020e05546f78b6916ce0f246d9893305ae0b4a083c1b70052014c2fb85eb0206042466b8313216601dc6f781ff02a641fa076c051001e360c00080c51cb208ec0db80ed1bde39bc0e78d1b047606dc0768def048200a402985f50bee3f5c7c6819702a2041c66b810900cd041e0db802900a617dc7d780a70626086c859818b020609f405e40678416019a076c15312b24432028c00f00020314623805101da311c30e85fd020e09741318521045200f46c18cd7027a07fc68d85b7005e1ccc033811b0c06033c802868b1ab104f60848d1a820f360c66b82d705c636cc0928107027a18e430d871d1a3605546f7461d8c3a3eec623461d988e17f60e98e6e80a303140078c4700020144076c1af0bd901460078e59018a311c6c1800100a203b46f781cd0bfa0974308c03d039a16dc3e045fd818a003c0008d831cb203b46f781cd19ae17f46d9810702361cc2076c23b02a6065c3258f510882356407682db019e36ca2fec1471a3604243984051988e39646c180510bfa1ec46f745fd825e08ec02d804b02a618422f6c2c71bdd0556053822080a3396416b80ed1bde014417440ed8476054c0cb864b0c7e0a4c1408d1a801f0004062800f01da06dc0aa81b70bda049411a81570c3a17f466280271442014a2fec5fd0c3b17b409880050c3a18c4171879b07620eec31b83410ce642d4704479b9c2e2f6c1e446f38dc62b241e44673800a0d0433983c9039e2f7a339ce170776382231bce1317aa0f22318c131024a37641d883bb1bae0d046e8461d846a055c510910c8bdb055c11a85ed100117f611a82e312fa17d40298027005232aa076c00f01da00040db81558d1a3e842fe80530052342a034d0cb00d103b60078001036e003c00080ed025e0552302c1190b9917b611a805d009617b2076c001001e03b40aacd2300520552164c51b0a2903b611a815700ba012c0764155943a014a028c1472165003e00080c500a2003c61182c902aa0b4c11a82e31af604ac6ce861d077e0eec6d08d9509961a4482281ff0c9e181412f461d83a6367a0aac631046a055c02582e31af6342c31b81030216055466142c9835e0b1c6be400f859209bc6158125001e30340838636801f049411a815700ba012c31b89fd001d181633985410a6917fe17182350206034460986491902029c8598c33035e00d4140897d0c82185c0ff80c100ee0fe40218c68859308d430e80610bfe0b2446686f30c0a04941638daa8c0b08d446682c7035608d402e804b1b56344c053802f0c0a019c0ff8fc104b91bce38e8dab024a1bca38ec1cd007a046c39985b704be146429c85128de718dc6d546e39032354a2ffc0cf05c608d40ab85ff035609740ff81e90caa439480286070fe61a5e3458d068bff0b8c11a897d0bfe194446680a91aa6073412e8d0703fe1f1a328c1091269187630e8651198a049430f86368ca308d40ab805d00961a5c0d58651024a05548548a6b0206439431d813d21de07a234bc2350d2e04940988dd9077e0eec6ee8dd109961a4482281ff0c9e19cc29a854104be074c6ed4697807608d40ab805d0096055485490e503d207fc2fc4651960e2c244ab864d835e36aa322c1af1aa518de11a805d00963f04318461d819e1872318c23502ae017402590a921ca25e230ec2e31f9e08d430e8103015232dc56483c91a0e354c053822112fa185a054c2e3046a055c09680a90c8a0be230ec2e3046a187465b8d07216640d46a981ff035e1e6a30ec23502ae012c0968155127a1a2c0d5862104ba41340ff81e882ab01744fe903480a3000411a805d009603140288d8b184605546bd81290c62330c30e810b1a1518c60aa8d7b025208d402e804b01d2040c30ec2db1f7d0b963718d0b020604cc0528fa50c423ebc11081e19afa40446cf41558dc604cc685823500ba012c0528fd081d308d40ab90b3206a35f40ff81af0ca10146000823502ae017402580c501d2078402882c902aa08d446682e5058e37e2172c1570de61872164c0610c3d07860ab81eb03c2317c3798c1283c308d446682c91bf200f40f042c982ae1bcc2e882e483d70184084864902b7348c11a8157054607b432a900508820b92074c001046a055c02e804b01d2056c02881550592338c0f58cc485930004062863100760b2402b463182ae0d44053861d83d634320adc0e90002055c0ad861398be0d440538c1282b703a4000813f02b6105c11a805d009604b434241e183c2105e0678d648593074c76041e196e220620add005019e02b209fc15706a2174405382e481d3000411a815700ba012c0748051027e055662f80ed854603b209fc61f020640d40ff803b00ae055c11a81e90caa41cc0d5868c81d3040c000823502ae017402580e918be0a8c09780ed8bda) (ReplayFast.packedGroup 6 0x107c25345098a561422242c46706d21162226c46901ea116a221c47d0899110612d82ec882f0fac22c43c98aee17321a8c57d0b990836123820c822302ec088431380b6017c231846b06250cbe12c82ec86271c6c0f0870c861f07c428842f983e20ada17bc1f105cb09c415b42d184b2158a156c26905590b3628d87290597017c02e81ea854b0954173429787960e02137c05b00b207b609d810e83d712d428541e187c6113a0ecc2b305a906c602f85e08317119c22f417b831604b40bd418b8316351c09a8d8c831704cc09781371a9505ee098812f1ad1056e04d808f013233720aac049083240947a980c6827f12e4287413d88de048a08cccfd099633ba083c03b00f1041605780f881fb148c1d440ed88ae3cb2074c1cf21e1031612e82610aa60762060c0b504e203e205fc03f15a902f60c6818f015b09cc143408181f203f405b845880db0ef41854067897e18a2007c4711ef9001623985cc80070e542e64001818a000400780850106000c0028c47012e026c0478db31cd2335c6c18b6916ce019c0368dee80cf346c5b48b6700ce0b8c737855d04c2087c0408f3f0206053a033c1b102a6346c01480a71cb2019c6ac8281032e191c3258faf0c7e030414b843101a239aa033c4411f6a065a002c003001e021400080c5000a36cc6c18d1b058e04146f781550c2e3f5c028c1af02a6065a002c001001e000c0028cd700ce360c04180c51a36042402882e30bda02060538155090a185a033c1af0bc901460018d83000a335c68d8109005e003c0428001018a0b4472c80a7088218843138faf1f4202f40cb827d02a2054c6f781cd007a18440c54005818a000400180051b062da45b38d1b12ae37bc01a828100a2040c0aa86171fe61a2c168405182a6033c81a8d5903fe0144345400580762da45b381ab035e37bc73790b3043600143438119028e099403d8559074101460bd86430c4d001601d806701d1000e0078083010a00040628003012e026c04780511af636646618d0b036e2ba40028157010235243468647209a07a40ff80ad017e04640f38260817f01dc06880431b360d246c740ad95d20b5c4a282811afa01b68598041023201b2040c0a50d1a3ed47d24051801e000c047809b012e021400080c500a2331467b808119c60b8c05681ab222233ea056c93d01a224e467c4081836e02b2028c00f000600040628051036e026c04b815701020214025826f1a1a375c053802907660ebc6ee8dd109964114348864703fe178c178903b1b91014600780030136025c00081570102020c042804b018a01446df8d0d1bae0a8c053802903da0be432a810320e6179c8598dab0362411419783af1ba101460018001036e003c001809b000a02040428001018a014405f80a7005202b45ce810701da01046fc864103fe04fc302855b028e0992076cb9d010a019c30290b300ee03b46fc41078052055c02581070082010c6fc8ea70c8207fc09f8103027a088209fcb9d000a01f41cc85ee820f00a40ab804b020e073c6fc864103fe01dc03d8103072e0884753813d8c2e0c3c2ef410780ce2e74002804f03b203a630290b2817f055c09e8d2280a3055c09e8ebc8007003c0418001018a000c61180511b1603a46618095012236646bd82e3020e02fc6854107835644446cf40e980a2362c01d80851a1603a45b88aeb15d2255c6be8d0b006a021432081ff059503a65758ae912ae35f401a803b05c606bc2bc40518106342c0288cc3012235ec05f81af03c102fe346864b1ea2033c6a480a9814a3e92028cd0b00a235ec1638d7d05b60a040d7894480a30b940744003801e0004062800300a101b62e68067843e252a001c1570106021400180671826192460680a701220be4615829d1f99019e04280670c3e041c036871d015202446658155126e185a054ccc50ba636aa036c06d012206bc3fc406d835e253a033c0cf05c6055c04080850096019c0d5825d03fe07a432a90e50c3640143038697014e04fc084802f015202fc2f3806d06223e146b6413f8d1632da033c085127a19440548d070ba60b1c6a9400382ae020c04280671826029c09f800318560be404f82a518fe056c1d983b1075e321c6418c7509964114323864f1faa19f407584810886173c19982f70ae9056e0d581af186643cc642413f947e19b417183c9186606bc4be88190c2e306c2ff815480cf00ec5b8808500ce055c09f809f03d60ecc1d782cb03fe07a434886571fde0c4c166829d0c56056a189c03b1fc90b2e01d862483d700ec0428a9f1a6e2f544ab862f1c25056e69d84cb1a6104fe01d8b09160e34344ab862f1b55019e1718067020602a409f81ab019e42d4322413f80ce040c05482e312fa185c0678fcf0de60554683406785c600ec067814f206a01e406a846d043e0f5456a893b0356098c7a684a680a300040ab800f0102021406280510c26019c09f815b1a4636fc053809f1d7a0b1c6fc81af0076055c02580350c8208840ff861700f6177c1cb8ea7075e0bc4758415b82ae0a8c1a881ed014e195c68690f505b60b2a09fc107014e0d4467180911b7d041e68680911955019e0008157018a003c042805100ce184a056c1570279019e09f80671032105a033c1af1d8240446fc405182060144033861f216602b4082864c815b06bc689406780a2))) (q (q (ReplayFast.packedGroup 6 0x2e7602283aa973702ec1fe4b9597062e54849828d12e92e5684989ee96f32de44b64b91883e100c1fd80bb07c21df25c6c7950176275a5c5c14d09552e1e29687289707281c5c0c28d13052dee09d849a96f30a344ea4b77931a0a3c3e54b738492152a5b8c0bb08052db609d810c96d305d42634b6783d62d9621389b896bf09641734b5d939a26e41e68ef296b70c642624b5383d622ca59fc5311edd2c9e0f58894960f0a343c94af5855621b2575c42f08422292573c2e7029d1eb614887ac95c33dd443d4ac98b4a2b1a379c0a10de5055609a815486ab08bc1aa4abb87862aea560c03115910236025808c957f2afc5604a518a562942077c13101dd19260a48648942f025450b445187d2114234ac09d0d292b7e0269024954311a45a946bb88ca2c9a35cc045160d1a4e23a8aa08c3b023c349458980b6017c57583b515ce017457090bb15be0ee457a85890b022cfa1bfce671cc60cf4624432b8d72146430e832b00b2017428e837f0d752d5e0208192889f15bc2274b5381ea11725a7c5cb169703d45a4c45b0b260af25a3c05b00ba0ab235cc61d0656016402e82cb06fe1ae25a0c07b003207da59fc4cb09d20b3235cc72d0a421ae230ec32b0c3a017c02c8381078e187259dc437094d2ce62c382b6966705342544b2d8296296a593c0f516011b1e02f805d0a111ade0ba84c28c3b1874363851d0a361ada363c61d0d8e148c16586b88e0f152c09c824105d918862e586208d8f0b2c383432b86561b0428d86c68d9310d47b6432b964e1b2402f805906552ca62d385d6964f1464363c2cb0d8d2c8618b8382963b12cc52a4b1989de28a258bc4b514a91d9600e80170321022e0ae81a4810b06dc0528029010a3e9404580830c4f1d940cd4085805206dc3138f511f4217ec0cd808500a52c4e13882b8961f07047c34b0b86361c32569c46b080d2aee1a08ad28d1f0af41098f5c8cf319e4646868f192119e655d867888af02dc22b4b0982a608ec0cb4b07839e084c582c15f031d2c061f5845a95ff167c2eb4afd857a0b5257dc09700a52be628d84bd06ce143a558c46f15612bce014809900a52bc60ae81a895db010c03b4a7d899629f2574c47502452b8e238840a95bb0f8c1fd4adb8c8e066256cc59908792b5618c84231da92b4e76c83471de12b2e23383a6811b01740ab85e2806f00dc0464ac9840e01aa2f9c5f307a52b1e29684cc95833b641a48ef6957f0cf41a18ee4957b2f0c1a38bac95770d0c1a08f06957308d48224ab5840e093a559cc7d067631c2008c01106652ac629085cc955731fc1bc8c0e8cf33bc41a58ef6818f19e48168f510d0a002406344e78b363ce2271c4e70b06138a552c3690a1d2a86291807507552a7e0bb84c6953331bc1a08ed6952b119c2e74a918b4e176a547c3411de906760ce8fb5018d2a2677d84cb1e292a1623480f5023903ae23485cc811b02540988109088a285c04680ea950711a40914a7f82a629f611e819894f311cc20240eb814e0424075445788ae04020b2c165034103be22280ee94eb012409a90a8822b045403b40a9826602a2539c16303ed29b605980cc94d3166c7a34a678b821732531c3ed064d297e18c8a5d896a130252dc46f0955295618b84c094a329042b7850487ef15bc1fb84c4949b172c08e4a4989661302522c0650709290623e8448947f148c03a8226947b10dc3024a3985ce09042a34a358636131a518c3c70a8928b62598574945316ac2da4a2587961252510c3c50929287621d8f6c93fb053406d497d84b63e024bcc14d05d1256618d84c092af05b4263495188ea0e9a4a7c25b0acd252e0a3811e927b149c2ec493b86320fea49cc4b503c624de1a9850a926b009c029493382e61942466c4b50985206e23c8f78903311f42254801828e0ba23fcc149023d1fce18684c68f9b058c0d147c982ba07040d147c7862e1f323d8c5690ade106a0b4c16902d616523cdc15d038a068a3acc2f509960cca395c21500f51ca62d285d88e47084c38ec15f03e91c6e38d8c59036e38aa38dc1b3037e310238ac319098d1c3625a84c48e0b146c2884195845a092c0ca90c28de7150c12946e3815e033234dc2b303e91a5e283868b857e077c15b468788ea01d40914673887616ea336c2bf2119195e0a6846b0c4919561d884ae8ca312cc261464d87c210841fe4649887611bc254464588e6101a321c587050d190623585cc8c6f11ac20246118a561762166c2cd0c221cac20f86410e4610e431b870c8c83184421d872a8c6f1c5423f83e11ec6125420f85a70672106a318c3eb080918be21a86048c5714642e64625895e0ec4254432b862e0caa310c4050b0a3db230fc05b00be078230ec05900ba0dfe0bb820e86570f1c1bf43238646006c1954613879a152a192c04306270e3c17f8324859b184c38683130c221cac2cb805b00be078438d85bf0b9a184c386805f00b20b343828617862a0e0a189c61706261c8a30bc05b00be01640f0871b08ce1c141e2831506fd184e02d805f0c0a1c6c309846b08861c8a309c4070b0a18447b6872a8c233dd421587148c0f11f424b460588ca0fac20345ff82da0a22228c48108a117f61f5840a85570b0415545ef8b7e17322f6c5bd0b99179613882868bbf03d409045d384b615822e7c59b0b9915e60f882bc8ab7) (ReplayFast.packedGroup 6 0x15962e0895b055a0d845e5834f01c2186407d8279056e0afc2b2886f0eca26fc4e5874513691d96446828d138a1d944de488d92d225bc438c47d1ef121be446888e8acb0ee41eb801d076a0ab41a7856510e22e0c4a6886f04ae06441148061051a04443c5494d92f6254c4b94871869e0ab41da83d70772159400e8b9510e221bc12b8191045201840f6828d05161cd2438c86f04ae06441148061022207843b4486f844a05b446645658aca22dc453889d0e8b167c4a6456597c20074575856504ae0644114806110de21c42cf81ed0e8a22f623e85da90e31d245f588ae90df21c4437876588fa2a422b2c2250aca1d94276843d11792e7e21585ae95eb16ac274498d875a129a4aec4810891254e2d3894d8902176a3fcc97f1e4a25d230cc01701f5109617f843908090b16219842b13c50ab61b081df069e0b1423a8075179e4084080811f02920ab40f5834f138e270479289b8855b1fe43f08075055a300463f834f18a61092156c2ad03be18644ae894d1319186603a847512b604840708618929b0b0450d42ad80ea0ab44a5c14b02790ab61dc8fe7076a077c1a78075055a252c4a68613140d25362d58f6509d1252e1f1894d1296184a4a6c953140609a425985a50ae9252e23a895b0b020f8c03a8ba10d0e04e45cf42ad88ea253415680e112951fe60ef834f187a07ac03a847519021fe457a4c8182961a1a63fc149027930f60ef834f187931d60ef834f164d314e1468c2b1305312600d8190979f0b141b08bce988f0a3446d4c01828e1a1a5e7c7e11802314c6238bd71802314c623834f189230ac5c08149179d31266298c01084a311e6238c4902ce271a624cc7500ea11d41a781471892047a63acc470b3e27d421785ae98df09541154c538b8211d46378c5312b62752629c07508ea0d3c6158c5318e91fe607087f898eb0f8c1a784490902278a637c47512b6280262fc40307f60a041fb4c59884227ba600c1df069e07ac03a8475069e22ac44a8c0118a71fe4624c0e103c1311e0a58bcf875a296a5adc481113924fe236895a858b0b143f0c1df0f230d3c0f542c5858a1e441a787e1127e1dd41f1844909021df249fc1df16b62f3c49f4c1b863210023f0c361058a1e440ef894d0f06270405d82690506286c0ba82bf05821f84152897e97ff06bc2674b5b81ca0ab2436c17509662d6a3c8c2c506c21e42227c44f0a151e460ef834f164e07ac43688ab0e8e03940f04425851a25fa162c2c506c20d3c0ef879117fe1094609c1df03d5109623681df084a27547ba841f051a12a40a68bd2884b304c60d8f75084a1df260dc46d0176306c1f183fd083e0f542534c1b9eea10944ed4c1394020f8c224848113dd2ffe0f588c1112a2d4e2cf85af0f5b1094450479183d61c3c4e389d51eea10a44dc470f8e1e281c7ba842513c51c3e297861398562802297c42f1ee90f4615f838d81c20ae2162c3b9075a0d842cb87ad0b820d3c1b985cd08da0e441c6861303be07ac0a781ff0f22274c4e389c10eea25b4387847d0276377c6f38dcd198e0f44297854300661a6416282e08f23077c5a9814f0f221e244fa8bcf863202ec5d1c3e308011e463c88c1b185625fc09d842d16bb0f3424d47918f22262c60989fe96a72d4c5ff8b268c270ee41d683610f5a184a544c267057121ce1e685448f97169429685d68c27077c1a781eb0b82165c2e6838d08da07bc1da834f0c2628a460081a912421f2c4e989c1139a11f41e68a891c951f2e5d18c490f95184e1a785c10b2e1734236839118020e345ae85ab09de184c3f18175179d184e309816d04262e8c4398715188e2702439c2ed1eda04e420f8c4910e6125a624c0bb1835184e11582410c25311e1e6847d1a7d306e3c1847d079a0c6476f4b5d8b82165c2e6846d12420ed427b825505ce0bb415f813918362d744e94c1b885a424c30389da975f2ebc4e94c01916622545ffcc2b11552fde2d584de8c27184c5d14bcf8e2a271a5d1c9d313fe2e8c5e74baf8a5a27325d1c7910176274a5bbc52b0a62273a439c47d08fe26ca3e5c64d17451eb61b081df069e2f2c1eb83b90f5a11b41c685630abe095c3e5887303d62f6c4c1896d185625fa439c25703d62eba3e5c2570426053c1dc81df069e13ac43981eb0f9521d61fd841b067212523e5cbff130625b45fb87ca90e72c9c43981eb183521ce438887710e621d423e83190a623ba23d6c3b906be0f5c5e585c103be0d3c4ad85630482085412b83ab1802129c25585cd083e04e42bf8329002e03ec15c82bf0f5a0b840f58b768f5b2b840f587ac9803158c5e581df069e311c0f582570b82256c6004c4783be30f659381eb115630ce4598c2b87c62902611c2d305712cfe24089e0917b10b47ba88a5167e22f260dc8ab0e8e22cc609c47d02760c646e64c05808a0ca2600cbdb11c92ffe14587c097ef0c640ba8e031b5212446ff4bf38b0e0ae25f5c47d17cf04ec24b4be3851a244a5f0c8ab11662f7679288a097b70a2c14687ec97af0a344b64bd383d625b25e7c47d063234aa446c8911e4a22325e5c259178b0f5c5e0c3b90ac52efe2178402975f21dc3d6c7ad11812bd657a887697570cc42664aff8a562bfa5d4c0bb0c992e9618c8f6297471df44f689e313d202ec29683cd1a812e8620f8f6c973f126c1e18f7b07f5)) (q (ReplayFast.packedGroup 6 0x7b441985c1107a260c05d834f17d6214c500889507c6184c4d78a0707fa11b42ad483d869e22ac3fe8c2b116624fc460483383da040c2b28371003e0eb41dc82d10702297c07d82ff069e20cc05d8c23055e23d418d8d2f1a56175469048339156221c1f1831b080207840848382900b038415d47918ac6157c12d88cd02ea1e84275879c8eeb11b41ed8a6709562f142bf82e31ece0adc4af80fa8e7315dc2bd84de885f11b439c438181f60b4c15d41ed8f2210bc28f85210b960d3c5a78805107a26543ba883300ca05dc10782110702077c12083c31692038408781390956271c0f682ed12d920f64028791085e21bc290851f096a29544114805885e148428f8b4f0f221fdc43e874300ca147c51a887c8f2310bc28f8521069e2d3c40287910a3e14843fe80bb107a2f5e0bb8bd385062e562b884c2907b02ec41e4805972a21bc575842f0a42147c4024b95885e0d3c5e98aa9069e2e5428f8beb1ed6222a5cacaa90a3e2e525e9c42f096a148428f89590fe92f0623f85d6969f172c40f8b4e975712dc2988baa977f10ac4dc4b6d84b60b9a43ac5a707c211fc43a4b4b8b0a16d25a0c52709d6157a54bc2bf0bb51eb612d8562885f0d84217455b87b6156a39cc3db094d1cde20f8f7488ab0f0c293855e885f10bc54b84550e6e1eb43a1873910de1dd2593c17709851eb622a87370f5a20cc4ca8065146b0d3c59047ad8e6e11543b6c7ad0e8321bc4034737885e2a5c22a8a350e821db422a842f146a0d3c54b873715521d3a39bca970e6d1d063a0874695530c6c0f58383040a2c2a54bc469169528d622a8a5f146a2a3605d834f107a225447a483d90520c6c20083e1107928d61a787fc937f2de4428496189e216d2437c1771199207e5a080f5023e3d9c0a382d28fc3165c533442f88aa2d042e0842f103e31d43f0877508d203d408f895b13aa051c5eb481f885e11540ef886f0fc2207a437c34f03be10bc593481f90662db44ca442f90de10bc22a87e10f231d1c3b6c73b0ee205dc51a442f8eda11540ef842f0f221f8405d85c1137e256c23188f506362f842014791869e1e443fe442f83be0d3c4b0881f01762d0453983b5151a118c217831b177e2482217c5ad085e3dd2546c2d7053a299c2be8a9d151a2aa452b845b009a016407082b3021a2a5c0958091047644c240fc0bb03be207a5d0c1771615207e285856f08620ff23b6c4551682077c1a78983103e1db40f585df0f251db640f84551682077c1a78ba103d6177c3b64ba1903e11545a081df051a0d3c0f587470bbf11a42ef481f88aa207c4c181df069e25843f089be9723118c4ad49bf90a62db44d74983875a0ee44bd8f770abd207e22a81df13060d3c4df8791103e258c5b6c17716a70194107498388aa0a341a781df12c307ac3fe495f803a07da3fec7fd110e225618d877d80ca0e0a297c04100f111562e0877d0a5e256c22a82bb16da0b4a30cc907188e2172297c52f16da225430c852f16da1eb4483828d10ef2c5c4af47ad962e21f22b9c57305051d9e146875c8a5f186429787670f5a18644378b6d10ee258c4c1846306362e444c647ad869e230414689af06361eb412b8bda91832d4c46047678c3221bc3be8b6d069e25845d08aeb0ecd2e863a0828d1781258630c877d12c2118c5a480e117a602ec086813917412f4e1a78bd317d710c47ba4ba1875a12aa4b0cb6d12c12ce61698b388a5f14bc5b6c25912f525863be8619069e14bc4b08a0713060a3445945738ae610024b0c961174226a24b0cb6d174225825b6c28d1742220a297c61910de2db429788c1135e1e4c05d831b18b2100a5b6c77d0c3221bc1a7852f16da2f065d0877296db2db45d0896496db04ec5e980bb16da044c07080610576089c15f8bc097a7222c5d0c31b07062e843864bc184820b825d0c16d00c208a25cac88516f314c47cf489596f222524bdc3ad17811df63be87e112051df63be825903be18641a781eb12f623d25b3cf6b110925ee18d87ad870601844ab822a885f26bc21789a68efb1eb40ef886f0b820d3c3be8bd303d61dd44dc897b085627544ad846316ce271a4bdc28d13aa256c231897b138d2c1e2758bf68efb1eb40ef861910de17041a78b0712b6118c5ca81eb17420c6c5f0878908421df25f0c0bb173610b44f14ba1933a10844d34b9583be07ac5d080bb172a25d4326898297431df45708770972b07ac05d8b9517412f3e12b8566974326744bd89a6960f1eb40ef861910de0d3c0f58b0708621e4c4d789ef01760c6c5cdc3e108012c1e0f58b0712ea2e0c3b64b0783d62c1c05d828d135e2e5618d840297070f845cd48a187c20ff23d6c1df10de17041a78b270f5a256c23181eb11661d1c43b88a10276223621089728f5b0d3c30c81df164e1eb444647418e822bae18d8a5c8f5b07ac45088870f5a2b861f08760937f07ac43b497b827625ce23f849692d33b0c75a83391d5525362c982b8911b07ac460486f88d21d1607a845b0afa299a30cc467055a2d2c2b2c2ad06c22f2c2b28391044e08a412b82d3056e0aec13b8619032115961568361179617041a7895b0aca0f6c25584a714ce04e420f857f057a0adc07082bf0772158c120874505c21da67ba896e8e8b1d1417081e10ed21d9618c8b708e8b0b845704565855a159415e857f14cd) (q (ReplayFast.packedGroup 6 0xe261db8388917f23042168433117d257643882b69183257421888c0931b051c4c1c11d12db1b8c06d495d936a10ac4e548c18846279a45fc42713790dc6239843906e2101a45cc47320720482458c47f08fa226a456c3530e7522ae44488ad117e22a61a9850889271b8c06b448f90e20ae2246c48d1d8a124c6e2448d891e12346e048959b863b0c2488eca90e309dc13c802290931f1414588e8900b168c48546bb86a6294234bc4730d7512de25b85310d2e1ca23fcc47f16511e462d58f7e8f0715ac15f85070896077c402477588fe25c23b8c48116511d1e1ef84048e67249414688e08a1311f42218a4101c215bc2b5850b0bb6077c3c145058a1214140ef82bf100a1cca39dc3e912b91cce48a845112151aee21c840c8a0b14ac28285690bb1083e10780610241159627786888ab70cc456443718b0a3dfa183c5a50a5a2f020b3c1670ab60dc4183838911660d3c5ee88aa86e30e243ba837106120ee41da8307069e15944908747069e1cea2b2c3b9075a1594168830717020e241dc83ad060e0d3c168828d0ff115961c4877506e20c2400d802107720eb41da8307069e01ec0c985650e661aec3a3cb0711823c944ce8b1d13d11cce4fa8a0710922c1c0bb89e3140612041988e0e8d77280442989af02ee2a7c23e87711c3115963ba830707120dc400f8167124221c407d8f67057e167c2ed847d12310e260b3876b0711109628f895a8713059c183877508ca0fac2cc8a670a421aec1a78565135e1e4c1c4885287031484533430782ce0e04183846b086a2632183c38102ce22541da876d06e20eb41dc802100360c2417f8b07060e172c239855f00f213c40c883ad069e1ccc1a78425075a0ee443785ad069e260c5bc8790884b304c1144307912a059c1c0876d06e20c1c21247338e661d1c23e8b79110a0c5c45c42ad82ee0ab244ac16707021dae21c86048e672de445843818ed621ac0b38733070214843a0c59908e6299a1c0c7410eea0ee41d6873305a20e02399c7410eea059c399887186e20c1c17f895e8e671d043ba876b06e2007c07d802106120ee41da834f0e6621bc4df479d890211f44f3476b8e821dd41b882ff060e0eb43b581670f3a22544af837100420ee41d682d10612007c1da834f01f63d9c39982bf16f222c443888a88f3b1d043ba837105fe0c1c0b3895f070312d41b8801f069e0e02399c79d0b0e1cca3cec1f705791dae3a081670f3a1daa44ac46b17151e763b6837105fe0c1c4af876d075a0ee41688371004207dc17f8309060e007c1da80fb057a161c39983ad07720b441a7840b0b9625ec12d886f119a2de40ba879c8ed71d043ba837105fe0c2418383b9112a0ed40b3834f12be007c01080fb051a2de43b582d317e61cca4afc473081522563a0834f020612d43ba8371003e0e061c0889383be142a443c41f0b5d21de0708783857e0aea2adc46b0ab51dd60b3876d8b32147c2388a668ed3164415b474182ce16641a783eb08ca1aec53385210a3e1d043b4874911160e243ff47698e82059c437859908ca299c2908814855b0ab426247418aca059a309c4370cad159639b8604871301941c4455b875a2cea1c4c383055b0c3420541ed808a102a0b3c55b12060ab43a081ed0a3e059c2cb856514cd0ab60f6851f02ce156c2e0834f12b60e241568b411f3d07b60f6816706e20c241da855b07722c1c1a78768855b2de44494167855a1db40b386130e83156c3a046138a3e2f2a0b3c76d0a3e0ab42ad81ed1132184c3ba81671121184e28f82590c251db6156855b075a0ee4168876c8ee30dec667476996f22402168c52105a10ab644383ad0ab60ab443b846d094e107c3b442ad83da0eb42ad8771112a1e0c2ad82ad10de20da3c1c3b5069e0dc41dc830903d63e7c0ef853113a21e0c59c84de912b0a343b842ad8a3e0ab2443c55b0ee207b4443855b11b5221e1a7828d138a272c79289bc8f13095c115478389da233452e81750f8d1dc62ad885c8e77281c4f78f2514011c3e08b82288ab707b42ad85210a3e0dc401081f7075a172c38784ab029a007c0a483808e1f156c29081ed0a3e0dc418483b9076a0d3c3878b070e76221c3b8831b153e2c744264771934e30ac4d1474791022c74454473b869e07b42ad85210a3e1cec615880d155223c239dc80b155223ba399c4df09d213b40d0455b83da1e0c1d6889514be156c1da873313061dd459683710e8e1cec3b883b912f6008400d830905fe05dc18d825b0342064c5838dfd1c0e37a4265878c8e671e0c44a859714be156c533856508de1d1c4bd82570e651e0e0f68a5f112a165c2ad834f12da1e0c41983ad12bd1e0e3c48c2b0f05257e1da83710772260c4bd801b06120bfc12d895e92db07b452f88950b2e0ed4533856506e20eb41dc897b00360c2417f825712bf2c1c02b88c10632257c2408fca92bf2a6476f48b9878a3b7a443c887163a22e2460c9a3163a27ea44ac55b14be1c3c1d68beb0d261e4a399c7710e660c6c5b4470f94be07b41a7870e88ab175c22a8494907b10b449d48338b823ce22b2c4750ac91dd61d68b2d0ee91a4e0a48a5a855b0ab42b2869300ea0bfc60282288ffb14c47d346138aca0ab451f455b9066297c0f6855b02060d3c3098a8d0eea248461589188c27040c1a788ab0ffa1dd4619455b94be) (ReplayFast.packedGroup 6 0x17b628e85ec90932124435498d934e28024c0c51d0b7a0e324bac319153d25c61db8f4a92c70e24065841f11dd24ee2188bbe92331b8c06c48ef88de05244c148b38dc60472457c0f508bd0e3623785cc87130e24065846f071a260a448c17702ea1e82437c4fb09bd214e0a484ae908b161c7b64389819610dc1c4484385fa0cda1c4cf75071120962998f5887130e24421827110d6241c52f885313de05dc1f083191049210e0658587143920e629285cc903f21540bb88c28e8b3d7c700438d8292032a1c4c3890e8a241c40f88430ec60e344d0481f81ea207a3a2c0cb08de17044ad85250e8a052c237843b07b212ba3a2cc2301ea1d1441c88b3071a1d8c4ce48399346276c57089c08e8b308c07a8f710e8a20e45a088fa9073308c0708481105b0fa422547458e8a26cc41c89991742226a3a2c8ab11f90e26416892f07121d142e0851f09ce2114452886f108121161c6884510de22ba3a2c51f0e8a032a1c4c891123a0e241c689f0871314ac3b88389108120be2d389128e8b11bc2438744905b20bc4168b4111670e344dc482d905e297c2e080cb08de1094416838d137520b62958771071220b2417c5c1019611bc212889111de16742d5882f13b627fc4fd833109662b1a417ca5f116620ba477ca1d019522ce25b89c291570f8449d489181960d842438aa09087277c57089a4904b0fec38689d48a0b14a41c440cb90862484065886f10862032065c843019609c4431438d89020e32065c5051086032c412880508e616bc20f898c904b1414448828d1e363dd21c6c3e912a60afc1c6844a8197209406588be9123210c448828711652246448844d10860a1c28288a7113a0fa42408aff116a1db479b888291230a1c421889117d614123a3c30d0e8d22a618f840a9103011419388738042063a421c505086620967ba85048d2f14c45a7467188f2125a226c3eb089914ce0bf8187004514261a784488a0b141406588148a0b1794065892f10de032c43544b78a560e22223c8df051a21821c4c8cd0a8e08045a7424f8142150c119824e841f147c41940cb81962484065820f07123dc448a829d02060b5c25a890b0b4e0fa424089530aea218c2eb844b04da14cc33843898196083c1c4891511e222b4485438981963dc410784750b821094470880d12461414421817710c50dc60388ae8841f083c5c040cb81960e2425b8371088e2a6443944478b8212d434b8247110222a42848447164e2092440c881107226cc5d08998910323bc47e831b0f0710847b04697896a1a5c3c18509088e244234bc90908fe260448d420f81ea165c234820f14cd12de07a844d0b260ae415f9093121e03d415c82bf21260af40ef84b7169e14ac34b8f6b12190e260658f71071222c45e58a990bb50e267b88bcb01ea11342c982b9057e22ac1c4888091570afc2cb846914ce14941b08881954211e42ed4873a126243a34bd0931221091e23a8424841f051c52640cb841e2e040658f710d2e091a405c317153d1a5e34b88a9121e11f42d3909310e63c9486285d7057e29cc22380e10a4e12c425982b9125a249c2c384eb09c11a5e23e88f5096a1424223882511ea1ff4437880a888f169c84990c50d2e111a405cb6711551a5e15f80e11511091e7b8820f1702202c4778919048e23f434b8775861a2972123cb0b02ee226c21088808197083c5c08775048e032a43bc56b0895091e12387831021091e123878312c623d2439d0c510ee424a065cb81041e1dd4065824710e6268c4b1c3cb0a9521ce29588728eeb1dd44b885410f0625d44b18967884e12523c1c47d096a14ac2ee87830bad210e1a782470422018478c870d0a020c345b48b2c841f083c07085c108ea10945c08967108625fc48d90c51032112c4dd83df178925de18684c4908725dc06590c51011032e06588391522210a4bbc47512ee11f4862881908960f7c2b58bc50bae14ac4dc49779ee211d44bb89819212169c2eb852b123125de123847f1162276c0bb852b04221c347cf8b2d00c20c341a78b6892cf259c4bb90c51301259e3ba8971218a112c40c83df178a259a4bfc47d08fe27724b8c97112fe2a462d38a8c841f2e045ed84750b82109454882bf0576077c107881110262f062958b4e95232e042448be117822f74548890e97c32e0406585db0b4e2022065c47d01952f065ed847517823dc40bb8c2304ee064c5ee8dfb055e37cc5f085090a0217725f0ca9112112f7623e847f12112f6e5ed82bf1ecd2f6e7b88bcb1162176a5e5c5a710bd083e0bb820e978b10e4203477588fa1dd25c0cb8101ea11342c9881f903e0af25c0c0f51702164c611481f88d2207a226c46901ea11341db845e978301c40904b8181ea0d840c54b79879a12525b4c3c307452d3e25a85069693107c24b4b4186322b72440c89b15c2220259dc3151dba3b6c1bb8cea93170f1c1be496393160f2c4b14b3985221ed2596c2470a912ca61228546960f0b6c2ed4ac9862a10b456e44558b4e11fc22a4aa98086048254cc2bf10012a3629585d694b70c547b14a51828e1102520c3e3089528fe03d8120946b15ac1fd481987c62062500c7a3052221624fac277056d2716216892492d710cc4b548b7938a22dc2168898938b10cc2188890937f10c447f49b59092269e146828f0f6523061d883610741)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x17411b86849cb30d1c653425181a20d0c65741c3809a017c04f8339067e329c657803f017e328c0b18e490bc218d432d8143079a0b7c1298251036606e40ff8c9f03863272724c12701a6325a686ce59196108b602f8cb30672329c05f8ca302c6392464d809f009a04ac2f08e6082c708b411782331942327c65a816303963432730ce49193612440958339194e32cc05f8ca3013e3982731c22f009a02841df83b9196232ac02f8e49193604ac24885e11cc318d40a1c2df0285396620c840f192e39560698cae9ca7103c64b8e4b81a232ba723c0cd192d38ce7248cac8337072c65940119c66033c64b8e471946004464f81cb019303546578f850676329a008c233035a132c0cd864b0c9e3d4433e80110191391e05f8ca701aa0cec6574e339c66104c7234e4986820cfc6038e4781aa32ba722c339194d390e02e90489c7304ac0dac3b1196106b60d681b5196638e464e4e4199660d0471cd011180d38ce0678c969c5f0d5464b4e2b94b2295c2e641c383861802714ce23180e034c657833f1c31388e1a08e19876232b270bc2c71c2706bc64e4e0f89960bc41994c6d9c1e31b41a08edc9c1f0ce419e8c889baf148412b8dd691a3238c16088d09c132cac591837b14c10b7651782dd146525be4b7876f017621ea69bc47507410de67048d3706f232b2704c37b06ea32aa703c4f90abd380e2528ad89bf7029480a4dab9b562f926fcd10d1f6229fa189c0430b320c4a6c1c5991b0537de245843c9beb165c2cc83d9117d367e12b82591b3d37b60218d64988337b40de8c409be7218c0bb880c9bdf0ec46f74df186820ce46384def8a3214e42af4deb887612226f4c01900420ca26f3c5231e71377e2c3859109bd377632185b492ef0f7c2b7897712bd376e0c182889bb314844ad418b803e0fc407c818a80f307c403c82289baf060c1124db79afa36dc1408cdd0b2e244a6e8c43d01bd37362bd85770b2e13ec27981c909d136e65278db917d937260698bf89b8b124409581429b87287c16f8a2e8c3b432c30e4db39b6622626e0c4e909e536fe1e688a29b1f0d041a38d8f179936e61a08bcc95b3165c56c4db78b36217a6d9c31b111536be2a984fa9b570d045e34da9851e218a6d0c09b01322e126cfc5970b3621226cec55d09f53666293830e9b2b052c2544d8f977201146b24d8b964a0d045954d8986920d2c5d94b93847a08bc5c94d83872e0c8a6bfc397235535f62cb89130862166447d49cb8f1602ec4e54d7b8b2e166445f49ff8b36165c2cc88b702ee27fa6b6c03f11a535962cc88d29abf051c06f4d598972144266cc47119b135561208cb695eb0ed457a40058b3200126a9c16509d1261e00c89869a9709cc7ac4d49837a131a550c3691541351e1df83b7027d35060238049009a3062683ccfd0376341a662c5990b7e331269fc437081934ee2e582269a7300ec03d4d318a56141a5e2c4b9178934be29b813e9a5714340fb4d2783be038415182bb1281348e23e88770bad348627885ba9a3f1ebc0bb87a09a3705d40b987f099fb00ac67e46418b32190268cc16903e9344e15980809a1b13540d14d0b887e03ea101c203045a092a683d109049533f60dd805299f311ac21b84ae912b005c44a4cbf80ba016c65f408d846a023244ac01f064d0666264815303311236246889495b7058c0d0408d811a2b6a67bc521044933be1b4818a99c72364146885a99bf01140c94cdd8b5e15a42614cdb8b7e11a44ad4cd98b7a146c4ad4a39857e28e23f5c4b90fd604fa667cf2703ad32de25a8cb709852a562df8a9483f3123c057802282d707e40fa816b0a1d2c062328b00999b12e4187494d81ea2532665c34f0a1d331e07290c4998b11942e64cb7969e05b40ef8224990f148412c8560990b01e41154be1861e07c43b4430f8a3a0c3a379c2330de52f1628c8be081fb01d407e48af88d222ba560c473178918c60498ac08b6f119431843a5842616da063c049018d0e8e1d285cb074519ee26587590cf6066a641c1831eb131d60668275050d316621b8ad2966710dc5994c558a223cd42744c53957e3242623c0d5024526ce4d98e7d05be370a61ec73310c530ce0a484938926046a4dcc59f137102e643884731e5602e401149f98a6e07f24efc79d13be27e2609c02301e2123a600c3c517e711fc24a4be18a6e144250bcf35142d2f765ee8eaa8403080472a8cdf040a37da100cbe10402081c66c4be1999a080c6f842a985820aa25eecee30baa3b9a50bc3b509c500ce0198a1697b7057c0fd4bbf85fe008a5d0c259045507a628081e8937f10cc4df4b8187b601ea5b4c8df08fa23825b3cc551d0a0cf474640eb8b7e03aa05cc9dd01e202e4068811c965b159c1d9856095ff1f941e287d0934b2694474495594020a1a4a3c95508fe251a563c2fd14012a6688a87b29523033406b4a8981661652526c1f50a2928061398275004527fe425842d106d277e23f89de93f70fa424085a893bb11cc4edcf2b080d27160808120938701d44a848cb8582232a4b5c8b712d60a344e2890692d725ac4b7842d130925ae218896a9383052425649b98b4a24aa4d9c2d905b636e24d3c0cd01b9269616088d6854f0b04153482f8b3e20ba07ec47501f9268e2348458933b0f1c2a54999878a2662424c98d1091266618a842d1db9) (ReplayFast.packedGroup 6 0x32d41d98e6e824b03240048c0709920d1c4218ca6818f04ac09a8c9b01a2325a05bc4c91966072405b83cf195902de26480ef016732a4008ce6d001332cc0088c9b0166325c0248127018e32b404f800903a6072c0e88ca3193e32740b1819a8013002465a8a57001232d40638cad0022326c0e180b68013002465181431952031c6568155193e06b40924143818e32b40048ca302c6027c0088c9b0166325c093804905be0eec6588491028618f431a85f10bc21bcc02e81b319422b6c64f40098022326c0638cad013e02cc64b81270092065c65a82c7193a002465486e5193e08f40cdca7500a100260638cad065a05547338008832f031c656801119360ef41dc8ca9038632aa063c0c71c26328a063c3af02c63a4c1d98cb50166325c0088c9b076232c40938ca9032e106400c803f018e329c70782f1193e0ccc0e584c90349050e7498142832f0ecc65a9011193a015c0d581cb001105560cd8f851c8904966548c9f1c8232740a98251196a0d0453e8c0720e6004432f8c9b05be1bca077ccb303921a3474140b380160332055ce2f180d025e2078e4a810f0b8c12e400b801632c405980ab1952025c64b800b1962021c0938c9b076238ca043c097192e021c0519015001632c402f83b7195502ce04f8e18801700740058c9f034202cc7498e70816702cc64c80ef03b2328402e8097192e04d40558ca90832021c051906481df002c64f801d024a3a4c65180ef0992179a092cca5015632a40518097192e04d420c808720ca04940cb400b815632a40aa8cb50996025c64b81350832021c05180ef001641920aac097192e04d40558ca90832021c051868f20ca049602f80b7877232aa059c0b3196a02ac0448ca8816702ac65480b7193e132c05980ef815632a404b8c970146027c65683b1075a32c40aa8caa816f007465980b31d26440465140b3812e325c096805b0092021c0518fd0815f02d405b863281570eec6588097192e04d41d78cad013e028c04383b51956017c80a4097845a327c092809681130ecc1df83b9011232b204bc22d193e025c0778ca1009602bc64c805b010e02cc65483bb076a0ef46588cab196a04c422285010c2a02ac17940b381660d6a128c3bf07720222059c09701de32841168c9f015e326404383af07660ec46548cb51962132c0988e42812f08b464f80af0166027c3478cad075e0ec41d68ca908c204941ae8c07012e094464d435d9932027c65683ad19560ec46588445075e32d40088c9b013a328c1ae8e1309c50d760088c9b013a328c64f809f195a0ebc65484cb0fbe07340048c9c824b06b465181b71c2e301a077c0af193203bc09881251962326c1dd83b11c6632a2077c0ef076a0eb4654835b995a0d0419f8e55180d03be0578c9900b6021c1168c9f009629ac7f78615015618b4051801d19560d6c0fe829d01de32c41dd8e2919510d6e6558cb500b6021c0258615015642a433484fd05e6111465883bb076232a465684cb05ea14d41e3835885e7007c00b835d06b60bcc1b98327194d18b6051801d077a0efc1dc8ca9196232ac22280ef05ea18b252bc3bd19511a3e04f83b3195908b605980b1003a296452b81a9045a32a4319c4d909ba1652116c01d034202bc64c80870336301c319822d0262388c6584633813239c2316c35d053a39a2116c19b180e01340d5805b1fe200ac65981c51939021e1168cb5003a021c73581a88bcf3a140d1422d8466328c043801d1d0a0682044ccb119560d041164087993e08ec65282d5047a32d41dc8cab077a32a417a83bf196239246568235194208bc651823b194a022404380a3003e005c14e88710566326422280ef0c5a18cc055835d09fa1a3c64e81530bce00ac116c22d180d392611e83b3196934362c1850e8d1b008419b464b8096027c0db868d20e639840948133001b326c64b80d1069632ba004cc9f02a632a453e864f20e63e8433e800d1a1a327c654815314fa192c7a89073047a012c0088c9b076232b404f8e95195e034c7248009192d3a5619f8ca8801b08f4265804b0022326c7078333194e003401f8e9519620ec4656809f067e42a47248cae9d2b004464d812b0d0a027402b8ca303a632ca709c3b3196a02fc6539011193a0a8464f81531c263a361d78ca89c270ec46588e13067629f4657864f01a619f464b84191c1d37160e981c709c508e616b809f05c6326c0958fbd1b890546650815103d308e40f44213819a036a04fc09b013e3a32074c21301d105a60b481fc9d27027404c8e8d993600446034e8b813233f2742c1c919653a0e26b81a29cfb084c12f4e7b837a32726e2c09b1b8939c665981c91945399e0d781b9193e0a846514a758c9641cc7a880098d0a00247d241978baa32d2008ccb3032e004465440c9875e32b2008c011196a399c64f80c903a629d46514e679cce066c02b4e67833600640d18cb309ae135465480111969398e0ff824c94eb0ecc7318cac832f065c64f819d83961b920cbc3b5075e32b41dd83bd196a065c7338ca2832f08f48088cab00be32c465681b3014232740a980cf192e065c7d08a7480170024005819c951303340588a889cdf0d046564e6d8682301a723c4191c8d39ae26a8cb29cd313f40fe4e67817e03546538345195d384e0d5900f1c251b9626b86e49ccb04a411885e09cc3)) (q (ReplayFast.packedGroup 6 0xb545734e13807a3f621e9cee51dee0ce4783406b80d60f4a661c05900be330a304ceed0a863a3a035c60900d535e6235840c9aeb3cac2054d73882610447484d6f9ade10642088eb49adf3adc2098eca9ab71ee4489829111b9353616d82df1ab5029e1f980a69a130524237811c814f0fc4011402f812600bc0534cb99ade35d465c8d4d1a1235e401b8d729c1f0e748d54dbf81d20ee41874d95862e262a4e4c9c9141227c421089d6849f016c1274d638132011c1198ff093270c644c94d57923e0cc44854d2f896605d4262441782ce105a67ec0490096355a67bc03d01792076231848708b9029e053810910392a0e541811a997f046c091846902012a0e5418f94996b172c4294cb3881e10446b14cb1874e2bb41d0400b86d2002a657c5a5117932b6318900b206d0dde04a8376995714ac2a24ca9808a234a653c7670e7d23164d2874b01ca23141468856830b05f40c28022926b023c49a437786ee1a62652c2c10bb615b41544ca382760432650c315078a10b4201849b193f042c1c24c9d99c623e20b4c5870afe05a264dc43310c5326605880cc82d316342c9816884f3317c2c9887104f2102264bc0f908bd09e613c8c5f007e269a63bc0b501fd31b61e68a4498bf317c21b84390e6e0ed41dd8417083e0cb448983e913be169c20d41b5836a2802635c3e90902106a633c47b159d317e1da83bb08721cdc20b891c94eb19d453a4875884621d20c5c3650315080e0498202941f11ac507433388da0cca2f3c5bd0bcd2a562918a94915311c44544c4184b233da584c1af16112e862908ba0882f119420b4c378a3234ba603c059197d293628c8a4c8cf708f433d48c188ce23025cfc2fd0606102a5bdc3b5075e0e9a599c3bd0a1d111e223891c95f711b4257438f80860bfc1c78326956b024c55a4adf8a1a3d6a0b1c16318da0d0c19f833b18d5058e0b18adf06920d1463b4adf9da60d2c633416382c63b52552c46b086a129a53ec521000929d652c80ca94cf0f345bd4a598a4620ca52bc0e51031191e29082590c8e2e82507c435080d2836235843513ef29b4203465588de19524ecc4370c89270e072844a927b11bc7b448cb85b2151a44ec46f1b2921162d38b9e904b148c53347df8b563db23e3c46b1665133625984cc82c7058c776410d817604323cdc3230652010c7a5478990d2239c14689308eb31d645068531141d1d66295852d14151b9602c8047203102a60d780a91f6a2c2235cc06504211a4629685448d1f11c4202468d84d20a0a046c15701191a164228f588cfb34e406b46758a3620ca0dcc1b9119919a6216831918bd193e2588569127a1442325c2c12125191e0c681910a4243722a7c54f0b9918f6213847b092918d6635837718d118b618c87c68347071c0d1462b8082048230acf071dca0d1c64845f9829a0cba2f8c46b080e164c1f683ef1049179e28e895a8aab14846624535919623721e7cdbf11390d7662081b7035e30da1adc51b15490cce2bb85811e8d0c8601081f485e7007400b818e84a314740f882288473147c799422d8a4206143c442178b7a18aa0f4c5371999070e29082590acd06d61908ae2836300f406e41ad8a4608aa0d2c46b095d066e4ec847f13e5065e4bf89f682c731b41a38c7882ab0c344ab415184aa0bb20a1c5f9023503be45980d681d314740f8851481930da416440c780463cac18f895e816f146c29180ca8167148c4e140ab8aaa098204fc53f012f0ee428a4089871601f2008c071182500361b1800b8a3604fa004c009180e00446548089195a002c1dd8cb1025604d400640899d1a00460088cad0012301c0058343195e38e464d80d1192e04d40da400b801603340448097193e00240554097812e32b41d68cab0166027c65440b3812e032204fc097195a06d404b8cad01120024603834319660ecc6578cb5018e08cc17a805f1d260024603804700161a14816809f1c8e0cca04fc2331d2600246038047036217d4264879b19fa327204bccb30166135c34681a88113328c6598089012e327c26b80ee812f002460381b7194602dc04f8c9d0286328455c8647209a055c11a805d01d2025c6568ca301120024603804707760ed41de864b196232ac65a8ca503d208e48764143812e32b46518cb30012301c35c8e58813f025c6568ca3011202dc04f40e9812e32b46518089016e32cc0d581cf0392327464f809f813e17d47eb8a7f077a32d204fc009180e027c886409799460ebc044cca9016e32cc0048c070112025c07491111cdd03a60748259002232b40048c07067a329c1c983dd024b11ac19140e9816e02246598009180e097c2ae8e6e812f02dc6548089196600246038a59012e03a412f85590b9e06f40c68c9c81d300246038e2b043a39ea04bcca90012301c73780b7011232cc0048c0714b20ecc2ae83b1075a32d412f8cb11956025c0158c9d043a256c27d409783fe157404b8c9f024a32740748ca10a021a4204bc0970bea41b40a1409785ea025c1998675209a050e0d08adb02a1025e0048c070832325c04b8afb193504960ff8a5914fe054c323904d09f607a44ad8217194102266598009180e06ac0e781c9193a327c0158089196a29fc3278fd70cfa17d457d8c9b068232b41d883ad196232ac56f8e530eb102de0048c07016e327c0928ca90996) (ReplayFast.packedGroup 6 0x3d41388c22997309d465c4cf78a6e174a677c1730d7117c621b85f099bb0f6c57d4cb9829204f455882391a722a425cfc07508ea047a31acb9f00ea18d263ec2551f012276295894c8cab052c32a889c98bf11bc0a4811d1f2a036a62ac3230615312e2368a68832301040c84bd98b322b1c20f8bd8815b29f40564141808a3caa056c59908e60502042c0ad010930362e5822a8cfb102c33e83ef07da06247a04aab85120a1c0c485931152255231ac4730c0a101c1f789c486eb18d4555837506f630325cfc4730c0a101c20683ef07da2e7a613c47b09312f66239874b01462b4c0228a62973f0c9c02189c496b701d44e24b3b80aa0c9a577c1d101dd2b9e23989d9086e0524254845702392b8e0e78562958f11bc558821707112aee412867512c50206040845c954306fc61c495b8a46256a429c43b10a52a261ed846d215927e62cd823893bb12e462a42298a4601d4114494d9aaa151a3b4c1f10ed203a2463c94d115d231646282b319dd231628d8369077e144a458c4851542163c23383690192344c22e4887829e037a41dc46706d2146c242845d1e760fce1f980f8903b119c311480581e2046a3fac31f0d1d18d631a8c088fdf0cf471a47638866337233ec67d1eb11d2e7ac8593080d051616a82e88283085c0654083828a020c0a045fd88ca17f233ec593081518ce6b78d6889bb3cbc4af44d989f6123e3ef84f6888b14842e743f988d6129a1bccd6f1acd02c60f982bc815b0a1c14482750a6602b4143859311520a240c38ddb01620de421b8439102a249447c83f90eb902b614481871bb60a1c2c988a901620de421b80ad0b46201447688090ea60fe61e282a3862e2912056c88706f1021604282870b260a2405683a5081502b6151808506f2107c143859318b2161c7bf8275015a0a247b9859908e6119407f818f19ee010462f84450116122441785af13be369c6818c951ca2351408481b70e690e9602280bc85473dcc16a80ad050e161c7bf82e70342164415184fb09f2154c27442a398be0de2042c2870b0e3dfc13a8593015a0a247b981891bb6008c45483f9173e0c0423982a316be13ec04242a38b9616441448c99033a14bc59981691a7506761638fcd01ad02167b9828704ea02b4144818900460fe45cf847308ca03fc1808ac70b2622a46ed8379083e31640ce85871efe09f416b8b5f05ce0ba41ee84890e46068410d82c7074a034465c83bd066a123c1518e251cea3474625867d010a14b43f4448f984e36046c381b712890fe6143859304ea0a246ed8379083e06742c38f7f0b2216347b9859907f2111404584d9190e1374391821b043a0b1c2888603091e18cc07c82e30cfa0a8c61381b71b010a8e1518f750e8b1d64768467d9c4a06dc62546338512137430dc28704ea0b1c548460388e64222247c2890b320a1c2c9858d0b0e16447bf83791bb60fe426c8c8704ea02b40c480231152137410e8f730e461444222841f1eea123a26ec2870512136413a80ad03123dcc17681470b26008c454852f0b22137428e836d0a1d13760b681691a761fcc6ba448f8eb2123a26cc2891bb6166414385930b1a161c2c88f7f07f206247b982d50b3211145af853f07720e94173448f8fde28c43e844458b22161c2c6859302ca13921fcc4fb09f214ec6a94379850e164c096840884f310ac41d424f838a370211fcd190a29088616a82e684030b545af419d850e164c096828902da2b8c7b9819d098d067e0cf8abb1be231f20cfcc8d1dc20cf4778419d862e231a098c9f909f104b60aa8288816311cc51f8147024602be371867c814711cc206403781aa3e1420640339da23b042808e5c805f0354255400789b2136c13c819d1c2608fc02a81c7033e00bc01183b5075e0eec01985c70b32165c2e4850f0742041c69c81030d26089421e8fe701e2001a019c3bb09b608fc0e383b501c60ebc02a819f005e008c0d584dd04f2067405780330162040c0038c5f0b6a10f2003c02301461a2401b88bf1dca3a7c6d18f071e263c4478180a1046611140988375000d02c601184db076a038c05784d909ba0ebc13c819d020e40d40ff852307422a2423885b5117e10f474f8d771b463c1c7898049025a093a019cd09020e40d4236860a805f08fc0cf81c700aa136426d8279033a384c1d783b50776008c07183a3014602c406a8689006e00bc057859b0b8e1fd4287822b117e29cc5538b2f05020802017c0d507760ed41d78033005d00de79584088067035434483af076a0e8c45f814d029220741698289091e00cc30c83f906f23272019cd931a5a00cc67088c5088d00ce084874b1d5900be0198d910e8a3a1c6948ceb1c020a0401740339a02368c7838d43021200cc301861b006e088470a4037806e3c42058c23f076a038c0cf805500460eec1d78279033a1d8c0698a6d0dc602c434484ad081218cc45f8aa717b22fd45da8a7b17ca00dc577476384f208fc0e3819d1c260ebc1da83bb01b6317c06d841f09ba16d421e84ab08c60a2417683a3088e32743b18618914f22c45ad88a68feb1724253413f8a3a04fa2e2c5d51d85080610087f716761fd213cc03f05fa09e442183291aca034c06680b114da101c2e2863284f3210c150803f1aca0bf419483b500ae067c795827901c618ca13ccf2b18be09e44ee8ad301b6))) (q (q (ReplayFast.packedGroup 6 0x3fe49d8b6513a9000600080ff09f606c406f40ff891e16ea000c289030239c40008873065100060008181064603fc21e81e5189503fe6ee8001830239c400182d704fa030427d832306520dcc010801f05de0bfc0c78f71152a03fc7c381fd00020d643418667052906060c085ad052710f410ec14d0bc106060018181037f27bc5d289d4830337740c084fb1ee20b5412f82e6830313ec7b881810b1a0a1a0c0c4fb09ee3e1c2d581890302166c0df84d109a60a1c2c98d5304420a1c13a85930876166c07c83a2833b03340ce41bf850e09d471580228007000c0df821d0512092e2d682d704fa0b1c7098f81117e10f47278e9f0366403c0c18f5b128906fe0df8288843b0304001420399aa339c2808cec837f000c2d682d704fa03042f0814d117e10f40d881ab030e060c03b82e3128617ea0d8c14d087a22fc64882d704fa080c74f81bf043a0bcc06681b10c022c144a2421d9d3e02640df82d704fa07fc0c081a11c9e08bc125865f0cce0a4a101c14d04be10f40f2859b0312087455f85cd06520c8c1c982fd0cf103062d68e1709f5000e14480031f02053430d400385ae09f406081ab053618fc2fd86670cbe17440c18187000622fc21e8077180e0b1c2f28bdb0405301e21e88bf03560b8a271c1c1066a138c1d986788407340473982031d3d0b8e64889351a01030600185d11816403c0a688bf087a324460382e31cfa3b3473980c11b46297c6934c0ba01e1782603ce9f037e297c3ea4abf917e10f40adcee519220d1c78383af157d000e14485d1180e13cc0c181d1030e073c0d582d704fa3e0414d88bf087a199c31f865f0bf6000c03b815b0652302600f89a682b7056c26981628007174460381cf1f0210f40e888bf0cde13cc0c3859b07ba0ecc1d783ad12aa12ec127858506160e4c0014c0789f617462e88ddc94d3403c14447ef986230d419c8c2e8cc7198c61f45d1851217442d58c930b36364c62b82870182164c2c6859104ea09cc5878d530746134c306818900461dd471543a3a16616ac27483b519520eec1d1846108ee173410e85248cc730e419c8c3a8bc30a1c64c80d6873b0c8c534839d1a75174664984f682f7319460b8c11189a307c6218c2902121742004c17b00120dfe67481b7053f0a7c1a383411c610a7e3f78e3a801300a4013800882f705ec6a08c0718120a7c04a82950bc2198a14fc37f183a30946308c1502120a7a604cc09181e0ce46054c51989e0ce46284c698352076a622cc4518e614046344ce9853618fc2fd8053126a026c678833d19d139c60228288992732246ee46f383a20a220adc6f302b624d4029802d19d5322662b81cf0511315e1738f7105a91bce6448c570de6324a559c9350bd200224bfcabf156506d618f81b4832f25fc0cb4e6f8b220c2a5d5c5a7175539b60f188369b273e0421d8685058e364a735c3c51361065e4f28481032d39a65c389cc96cb108c4f749e38c863db24e3c9c7085a108c4f149c796ca271a71ac3c7062a29126a9c3b3075e354a472c319098215bc1fd45f19c6a39a42d188e505221f042f88e6a81b338d42d18e6901b239ae5f589029ccf14ac29889289c6b39b47338e6b1c6939b673585ad14be1862735c5a31c3239a64228d688b47168c7338f210b5d168e2d68c3d086616bc2d18d689ccf168c2d68e171ab53996186838493230f2c7944401898215bc20040c181820a1a48cc2cf002522ce0a4846f027a246408e40d988d6052445980d8923334e448c498f915206d2214c9910852263a730cfbb017e08aa72cc52b14611d1e25a84c10e8e15d206cc149086e028c2f880d894c70524237812300de1a1c4ec843714c6028a4c1c46f029210dc4c141b5836a0a1a222c5bf08c611120aac155051139561e288889ca70a241d284dc8d2f078c34b4995939a2c744ca4e4b866e0c0c20241b58b2606d2724c4370ca902b62e080ac957711d455d481d8b7e2072635c5a718d5214e23788528e9711cc3a54cc380b6330a723c2af02d122a61f688a89c8b011c7f84d27857e349a721c09d1cc901e628e80789a0f02646834e419b0e24aa71cc3c71e51190629086409c6b16bc719c431085623ea717c317132908a60fe82289c5716442c3859306160ee42744d1d87b6147c68e4e29863223aa55ac059156905560aa84dc9c4b0f542554e178b3e16bc21584311c2e3c82711c9bf1ee938667978c589c2f17c447d4e15873e04f2299c5330511251673989451c9d20160a388049b4f03bc23a8da69c0311cc08e4df18a561fe2077c14701dd369e0a3807b0925086e10d807a9b27053406f4d91830e0a22642cf610efd08b6037822c967f00640be8c848a5f14842978c408337066c23e8b3e9b0f238c14688649b03096c6bbc1dd15e2076a667c289030e255212bcdd70306095c6674d758a5e08926b7c523001d02be2398147024602bc08e4cb5829232d481d813c9ad32374146885e9973166c143858d1971359e1ca83229acb01040914c8784aa411a312c14d0c4914be29782268387321c1d981c2958f170456349f98b8227e26aac4630b99144e010801b031d05ae0b58512834b10dc0a681a49a8b146429b855e8b2b11642e485949a87171c2b340d99f0a03620c8c2250322089a696c01700de32fa68ecf4d085d344e06884aa93870fa424089c29a07) (ReplayFast.packedGroup 6 0x2712139c729050d08f6321896082830efc4d1410982120ee403f8d91050e164c2c88ac106460c2c4aa410987720004167807f050e376c144859104e6042452680d9134a14ec0a08683047914ee000807f050e16446ed83b904e6042452680d9134a0b3c00082870b22376c1398a4d01b20a24009859b0a9a08f4129854f0e8a076c29d81a8847b137411e454d8a9a1a0c12985cc821301fc14481090ccf0f740a0866682130424000807f1bb60a1c16783b90026166c39482530b9a149434287459a72311a342c53d0d091ca62c885930616333a084c41f00fe0a240008ddb059e0ee4009859b09e6042412985cd0a7a1492084c4dd02111c8e25e8a4c8d0b09846bb46838aa20744125466782c607441e9c3d30cce3b8419f8ed88cf310f414f407f8bca01fa333c34506763bc2331ca4911a114ce0c588d106bf0c64524415b82b6077203fcddb00fd061e2798744818310f445f848913be3b2a03fc0c1030e01fc164c43b1a4101fe0c380c100020b3c6c8859b00fe08e44aa835f002501fe00080c10592364403f8e190a2e0c8c16783a30b1a292467089ad10a201943c743a39c663dd2164c0c11c32061c1d184ed064600042f889a501823864167823d8b1a3ab20dfc70d0479061e06081870c3638640df82c908761a140b685328c7f39a44e94533919a131c261831909662732164c0010a6506fe060863f0002061c0bf80c11c3217c4144816d119a06fa0bfcd91001212e4144817f059118fe21d85648c531a140b688cd098e0c644ca45338be21d644d287290a65061e0608e19051205b40c34615934a10c40c5460d92ae0a220c5c8db058223220c3c4d1098d04260b68f750b1a131a060c1090002030458c828902da061c0c5865111a21832060c1090c2a0304144816d0c5215942618651096a1e345018995194226aa314c41f0c2a0a240b680c10c47130c25a84c711ca38ba30ac6150c37186c1444615999e042430a80c10646008425e8289163203e4311836f07e20c2a311c16d0c1b130c2b4860c8c2b042400080c11632145a299c5f1125508f64ea89af15c227ba084c28902da14cc084823c8317062c4aa41098512061c30a82890212061c0bf8a4d06da2552084c28902da14cc084823d919a24ba084c0010a66269414480c1059e186c19183dd021208f42c68ea88a670304299461b830e05fc00482c90c2b12f44aa42c983ea0b222c6c3170632265a2afca5f125d14ce45f8f74821310f4060c001059e0a2414385930b0e09d40608f7f134a14cc45481b122ea31dc084436b95c6157a084c9df091236346928ce502121e044a98784836311941b58c96818300042f88737050e16442c3858d0b26166c20380c10b9606c411f460d8bb6130c259819a8c030ce475645fb9d7e396c2808ece8ba316f431145598b7e355228bc8d10966130458e8e2889c73b0c63183411d69134618b8e28874b0ef41da816a874713b45e28c370a6e285a007c5bd001d03e60fa80f8873b20bc2ed4399897a145a1c8c3391dd50dfe144818912a90dd60ee84d703a90b8e19e8e0a85a337841a08dd4853f25fc629424b853e092c19e83471d650a7e7548c5b06823a9214ac34706823a020c0c61503020d241a28c8c830331c41a58ee080030604000414184a60c8c4c3874b0282101a149c35f07b9094e23984750645000600081470bc1092e62e833918c100060428000836339c417f895482b713540ea40f9876a06c2060cf2f0811000614480f9000100261b389548007147463740018512000c00080090a32096c0608b2c8013000c0bf8d91000200240ad81db12aa12f40d4853d066a0db426f8af90b0a31520adc00900063644000825305260a540a688bf12aa092c33c84e31086056a14ac0df05270a4c129c0091bb9092e1ee83b315f1002600181cf1f02002400181cf18ad000e5348002847b3c5c4d889d713322822110cc95036e394210ec5190abe063e1d6850e800700040c78003051214641438f710b2214e42878511075a1c8c2b1418f831e0a22101c51d03e906c61de8516813f027c288418f8bca05140c78ddd036107960ce8629013d06760338510831f0884000872309f60a1c5878591031e183428b8af509ed063e28e85110a7a13da000c00103030a2407cc2c705ce179416a400180020a1c2c385b5000717840a680088003000480882888003000400180c192fa13c4004402587260c8a001c289000600947c08008804b000c2f2828704ea06744bc8009887a0602001c28918ae000c00084eb05ae09f412c85590aa6157485987c905e63d6c7b88287017a06742c383a5003600941748f6d066e034407c85ad018207940048deb076e23041bf837511e9000e4f18f71000608820bdc2532212014a001c00109d6000c05e801b066e01041d28f7117b63e1c17982d704fa15642a9855d033a0ba406880f90b5a03040f280091bd60edc460818f188a0dd40bd85311325079611a823d0476397a0c7c37f004e00b41014003800209640c4852116be255414385930b1a16447238dd90a5e0e741138399072201b416840018512000c000818f03ca092c0df41e580021bcc144900f0001063e53486f31bb9000610e80030002271c7ba89ef13aa21d4503400180023772060c29f0cc500060608003037e3224000418198ea0372000c0010511)) (q (ReplayFast.packedGroup 6 0xc5c2278a9f0a3a200a190c0650b5a00cc3c48c9d163a361c2f884b90066216419a8317086109e63a780bb11d5088e03285f1044630dc27683ad1a89088e2d680331c8216b40ebcb1d193904fe2598bff0ca1025642d828f0f690196032852f000202547ba40659eea10cc2978f750b2a01940eb852f0ab63dd41118a311b2a3964293834f027e2482111c42b13c9075e03285ad0ab613cc12a81dd03ae041c793822280cb3dd42198f750a5e165429780651eea202c13c40658ab63dd421980330a5e220c3aa87fb116a019444183170641156e2ad8ba1020e310412d81c303aa13b4793455b9eea10cc2ad8f750a5e1656215899a8ab73dd4219852f101a202c7ba852f0066326a2a7c51909da33da218c51d089d10a621884288a9b0914677453b8966156a297c613000214bc18ac53b051e1ed418a87b68a77217418a885a8a5f184c2974533857e09048cd452f98fa14bc5f588eb1016201a297c52f006631f45f5887d0e861fdc1e382a28a5f14bc0198897062a2222297c979057e05347ba841f10360f642564525835e18b210dc5e50435145e1f687f489cf27e45ec424f849e13ea11fc5bd047d133e23a8b5a899b096429744bb8b7e165214fc8c5116101e603c829f002e17f46df859101f615e21d4c51d03e20c3c29e809e862b10c418a83a8889f28c44c583f78a4e332a1d4ca350b5d0e661d883bf0ac50cd642d8e390fe10c861e38384861336a43de409599360a3c78e406b812a01aa040c36906b6119c07483bf01010c1630e8934860314d419888d0853f01e40218250852b0da41ad8293876632c2139c25d0ac5095e5f587b70522236a125c29f0aa2058a11ec62b147d086e1438147051209d41768cbf0407010410d41fb81c228fa0c3c1871351073678f85ae836b210403289a0830f10844d041839e5631620bfcb67052a31420b4c331099905561a9844e825b12cc267400f8a36003a084c3bd217d03e621c8d2081b336f416f8e7881830eb41d440a792d2029c754833f1d49029e19d83451d6501fe02a81d4806701fc0198cb90bca333c060803300fe166c05380d907e2156407c8ddb050e14942c383651eda268c1cc849f1c2903e613983bb13450366053803300fe10ec62f40a7814e030429f807f0002036416789a5030d0306019807f199e006c6ed81490c3601ec09e40a78bca00041678033163201fc2378103014e376c1448149199e04f408e86e301ae384c0e68d3902fe0c8406c89a519fa371c72e8d6b1cfe049c7e440a780fe00cc237828902922bba019c5e5199e029c019810901f2030464181691bad0306000807f006608f408480a701f203640aa830d05fa03040964155804207ec00080d9059e137411e89a5117e10f475581831cb503e628c84bd01f2143c64182570602377a053c033000201fc27884ed1bb603e406c80a7061a04b6524892a814f00cc0aa851f00fe11d40108ddb0002042407c81fb01b2029c27884ed059e166c26e81b504060c645cc89891a6e0c04752824b025a132c0e58e2c8407275429889d0836b3abc72f8183863206d20aac07f0066376c00080f909e213b40c181550645060e06c84dd0b1a2924096ca5d141503e6010836d0e45029e00084f109da269446885f10a3212f428782ff09ba18542d04033825a0424019807f01f2029c0c18001059e2be406c8ddd030d03e609680f8836b2754736894081f3080c03f8273021200cc57c802101f2029c26e81b50642000416782931d5e395c75382290a02271c4724293836a0424019807f014e2be426e8319051205b4466863e84532ddc5d742038a9a06d41498001059e0fda0dac0a70002060c18686628307000403f80a709ba14ca07cc1830451029e08480a7006601fc0008af901b20b3c58c89a501820bf426e88bf087a3b32060cddf050d029e019807f0002042457c80d9059e13bc4d280a704e60bf407e84dd117e10f419085fb1d560c644ea40a7800201fc084803315f2036427789a5059e166c05381b505fe004c2738de7072a0c8449888bf087a17ec76183cd140d029e27784bb0036008426e80f90616029c06040f989de0d940604033866a080c17e830900fe137400082730042042407c83051bb60b3c0fd8ead1da200cc18c8bae860b000428b40f984060c141398021021203e219ac33504050c26084820304e60bf419a83090a7601fc27984dd0c5114ee03f8109040609cc17e84dd0612107c144816d0c450c26182802101f3143c28e80f8840701fc1018001059e0c24009854f0b3614ea2a7c3090a9b0e64143453b84a6376c41c43998b2639ba184c10906120e642a6807f05fe1374000853b07ba180229dc39907ba0424184854d00fe0bfc26e8001059e145c1fbc6f304950e6603f82ff0612080c084800101b2269416783dd07ee1d6475d8ec906723aba101c021021212f429d850f04060e6229dc54f021212f429d854d00fe0bfc26e83dd0002180616785171d721804763454f8de60bfc29d83dd021212f42a6807f09ba00041678533049515362778bf68a770bfc084807f0a7613741ee84f3087a0f4a29dc2ff097a0fde26e853b07ee137a29dc4dd07ee093c14443f78b0e3d6421e866682130ef408442738602333a0a0c40307ee0fea084c001059e0ee4009807f021211d42738273073e0a1c2c982750282) (q (ReplayFast.packedGroup 6 0xcfc72742b185623bc47808f0f1e0e132c33d842b12550ac609482b08287387c70d833f1c2103c60a385df05d2023612d8147076201540e983bb058e09541db8dc5038e050c22980f11f062ba423a80d303560b5454282b31bd60e442e68bcd155a2f7c56b8b3516aa2dd460182f50996029401a808c8723107c1cf851b0bfe3bfc1c88f0e8bff3dd43ac40f1828e095402a814301e20512229c74508de114c2444143828e050a2efc2550882051c06b45d386960d0c7594441819a005c6d3436b9be60f3418a893085632c247e28f9c855f10fc244429f935a1f2c4d842958a3632c211fc6850ffd07d60c68b35033f347c0b988910ffd064e21d8a1d0b7616ac27b4187887619520b0cd2109e2110406a8d8082bf13c40e140ab8a3207c412c8c41032205846df4087830e265a040cc7908223062038c3710be101161b889de8083057c02281f5055e1a6c0cf829503260204020811b00e215747f48c2280e3146429c836b010e158a022c071033e0a5428c81930156011456f85370e3a1d0427c88c7053d0116022815f010201042ef81f4808b020402280ab033e0a5428c8193056213e40c6859b0bca0a1c7978587047d0ac60c981cf033e0a5428c856300e2067c14a851901560eb4287858f12be0a7e5b680330561064e0c9819f88de02040a48d6483271c740c980330156057c0408cdf007a067c2398abe833f057c14a819300662d5c2ef8081007a02ac038829f0a72057c040803d052a064c0198cdf0a3202ac2e985ff0a1e0ed40cf45ff8b1e1c1c158cc9d0c32111c5648c3c853f00cc66f8519075a0ecc28783af0b1e1c1c33c407187ae01c214ac0cb17b501c628f80710101064e158871c8157165c0af871d015611bc10b81f681570a540c9818d010200f406583ad186e2bc428c84f114a2076c4b080ab1a190a560c9818d02be07dc28c853906d5064e0af85e503e902060af819300662c12005c00b053e24c2005c54101021d740058257090e1e32040c9310102002e492800b0ff2244a040c1030102163c2ff84848103119c28d8081052917fe1b4851b06a215ec2ac41a59652069410542a7898a15c4153864e8a5311e41ce41e395d6078c48344e787ea22fa0f1c1e3102a11cc33e830d0bfe1c320f1c7ad03c62c2c48341e383fe0dcc27e81e3123a24e425b88d71262170427380ca847b14a44a641e383fe08f40f188d6847b032c1c4841f1165078e0f1800111d1078e23481ff05120a1c13385910fb2077c0f1892f019208f407082a88fb30b043d6820b04861f140198a1b10d51f261da83af10860e823e3cfb9123a039457247ad82ee05cc435878f80661f123c6c983120e20ec2af400b8a4e14ac296892f001624aa158c5e5031909ee158827a8f0b3a746b98d61081e3572319ccb30c651a0662e833f18c1194e2e082cf00260d3c32983010d011d8e0e8822a8ebf0efc3af4273875e0ef4139474f8b7e119c4ad474b88fe1ff23a3c42713f51d0e23f8b7886070eec1da83370606116239bc46706d2325a394c42718011c8e1da8b328e0f337c20546f3977e0e9a0dfc58d098a06fc25a80fe8d1b06cc75143fd87c2108c1fe468781761f52342c83701761cf2341c4210c45100618d84008cdb05d4466434d885a0d3209fc5a50a5a04fa1a6c319079a35241a646678b4a169c3ec41858e0e126a060c47f0b4e25cc33685da80df03041ee4067897a03c4033818500de0942149c0e52149044e28e868d02da08ac030811282d70d8c149816a8cc711cc554895e847f12e411f83b513b918fe28d836307aa32c2200c4c705021002315c4b3164d18a618c86288c370f74191861a8c5313042b7883c8c3b14b430e46238b4e11fc58389728c3b232c5c3461b8b1a17ec21e88bf1db918566fe8dff06821fba300c4f31e1501b61f6806c8bf73c5c7358a088b5f10e42b245a194ba131c524886702ee21322cfc46d0c49067604b819c8b2b3eec02b803f075506f60de83048a673e1406e436783de27d218fc7f3080901b618f8af906ce01b2297c03f065101c623a807117390d461df850e84af146c23a85bd06a2095a1b8c001062902f6019814705120dc434380bc862b003c2978533208e09543098c81062914ce297800f028e388c3018e010dc601bc06b82c500ad14be007853308de14bc32a855b8e8a03ba299c00f0a5e02bc711452f801e051c23a811d0dc61cdc06d444f829605121e4c51b06c605ac190c51b06c60ecc69b42c584aa3fa213fc5810791095e1b488ae839b008462440958642304a007c00f012a00cc2cf81cd012a00cc0078e1904ad02567ba800f085635a2007c001089e003c04a852f08e2167c2d7841f19360b14466827f0e8d003e04a800f0a5f388c227c09508da3dd420f86248867334c2658cf4886305dc105432183e6257214fc81d0af614e41ad42798f5a381a074c36901d21da42c7829e834b149c0ef8704812b0254019832100022ce446c4095812a0c84032816d0ec623c204ac32119c60254218832111ee01940b6859f034a2e5413c41a5834a1f1c1e184790a9614cc2ed427980ca05b413c8282812b0c844be809488630c8442d433589da070a190c06502da4102111c34f03be1452032c06504460a244c642a783be0a9a111c03300ca16b41118c9d06420a342d680330f1217c458e8d870972) (ReplayFast.packedGroup 6 0xafc1c98a050c22280c2f382530f0e044c2ec8d99119d0e4e7b6858104260b4469085bb07261f7c15282bf1086030c2ce858508020f3469e8d33084e10b41a183a9136e305428e8cd90c8a041c0e88c6e8803424c4f5439387ba0e4c4ad43a993d218444f542d185a23e14199c415134d0b467c28f6d0b0235bc44a89a68427195c10942478b7613c40a684b6844719547b6833309c5084e0b480c30fbe084c5e98bd702ea20c463e87d2842705a406187df08022f4c5eb81750b3e1f3c63e882682d305a400088630426109c00082130182218a109c2130fbe227c04289b684271f7c1098001113d084e00080c302d219344314169829a037c2dd82ed03a619ea0afc47f08421252061c0c3048e084c0af80bb0ea61f7c33e82231eda16740b4415f8446057c10980c311f62414168862b0ca2201c0ba8c7d0f6d0b4618388fe848f030c395422382be084c06187df120202ec395875682bf030c7b685850fbe19145078a130c0a1024186815f121a1d5c4798929123e245c1e58c9f184d057e7b68585080e172c3028a13141e102432282130186160c0af830d048e24443ad88f7032e246c1f48f37125a331c46a83a910260a041114247848e0c1c476424787961a42109c0c31eda161c143859d0b0a1f7c43288690a5a084c5078605114e175a109cf6d0b0e0a1c42e8f6d0b0e0a1c5d2885e81873db42c382870186217c1098ba510b9030e06182138b763db42c28a130812225427882d1134e033c10940c39eda16742c087df0f8e23ec48083310fce091c3a8878d01862a2447f847f084e10723f3c7c70fbe1f664808b1d11d51f1e2dd84f11eda16043e38ba50f7223b40ba90408f8f02ec1238ba50ea51cae7b685870b7620040a380df05da036c10981d30dc6005c08d825f173e1cac57e478d9eda161c143878d10ba217c06d89fd02722234431478d9eda161c14387df017623ec48089fd11fe11fc3c683071a4224123c6c62b100e1edc3e5866d0f1a241448180ab81560b523c6c7cb0c5624145af88068efb037c7c28d788e3b00cc6ad41b788e6126424a8139083e048c05180611cc906ce0d98c4f036e389a0d9c1b315411c5629084f1179d1c3e49583711c81057e478904102ea057c3de892316320f1c348891e8e0b10e43ef8651123d057e13e8df302ea057c3de463f86e220522ffc47f0bfd182e2138bf28bff0f344b345ef8b961c3a0a1c1431225177674d83b11d39153623e85dc8a7b0f0c23c8aa48a670a2c004427b825217fa05ac0b504f5138e236863e862b0c544c644dd88e634fa267c6811185003629e800c874b14641d244b7887619ec06f408b81163c9c620422396a6088c3be44458f7a10ce470828b10c50dfe3c4827d00660022170c25916590b467bf84390a660aa62c28408854f10cc68241b5836a1e02144ca4f04eb2f3419e8bb8848b1eb440a421b86e60192105c3bb02c5078e28b83371dea181424441b988da20920d8c5f1088e32741a9892e834b0b4443540bd9a361e8c0bb879680e716d4424404186c2147c23385bf0b9a15f42338459076215f4457804108ce147c65840418a3e119c2df85cd0082367c28f83bf07ae158a020c04108ce11642be851f0bdd01060748a9502cd002643587c50082205400485e511ad002600080bd0eba0a7447489a5036224c412481b911f2148c5558907034a18342a58925061a22741e1846d0c160eac4978073001106e64748249133906c647480bd0eba0a740dc88f903c6241c14482870312164c133827514020aa40d880e51239078e18d860c83730a7416789a511d202f43ae859b1556241c0d28925088a1f1c11c41a58276295c48e800b125e06e417040bd850e0dfc2f2859304ea235c0d281e3099e11d403a80bd06ca048447489a301c211e465241e38bca235c144816d11f2078c497821b11d2269427182a7120e0c3426e41a58a46147447c81e3125d01063e281ff008224c409f84b7125624bc25c81a50eba394c1058906834b12dc49782450f5a15340d288f880831eb43e280410eba1c1448380851ee623a44d2824305c2131c09d830d08562492382c7ad0e2901063d681ff05122334261892f09660104495420b848a1eb459484c70416149c18d81df0e0a23e2383c7c3006621a234dc00b12391a5629e8ccc8d0b217c01987b88d030c542d687888cfb1d6c29687568c9f193c3f4467b80ae005c1094679802e269a0d0c6791f0e21246a581a08cf31f7c0d341619632058232dc25f05d9193e296852b0fcd18ce34a8e430cb517fe04e90428bbf081c18245d3955e2ab42e644e386360a9a229c42301e111065c688c2885711ac69f409f8a3a0be40f88591013d0fde23e8c2b07ee175a1e9c14b08de2e846b28646873f0c645d1404180822f121c8c47f084e2f9a1bcc03314d10dae27185d30d010b463ae80bb120d0ac6319837882870a3c42f40f19ad2244a046c08d03a6177a054c44101ad02360a383b101e20eec1df8dd51bc20b4419f8c2d1bca071c16380d3011a36c46d68d511a1e02a46e340f1877e0ec42ef81d30776095407883d3028634e430183228287177c0e983b1077603c432a85bb076e071c6e282c7020606ac16b814307220ac41b5847517da2fbc76385cd016e0b521b5c25b0762074c1dd82c7028619542dd825500660daa1c8ce3f1c9a))))) (q (q (q (ReplayFast.packedGroup 6 0x822100c1ab03370c54004410f83560c540878209021e066c0d58315124a070c0cf818d028601dc23d84891c41043e0a1843b145237ac0b9810e8337050c100843b145237ac0878197027e066a087c1ab034e043a100c1ab062a24c40d5831504022494104c437120e2e9403b420183560f3431e8076835f0c24492417388fa1204485410f9ca206bc0878e208287050c0b9891d018610e40f4c90903c32e9447e417382860a3c0008860828706ac46f82910a6605cc48a8143143905ce0d588df052214cc14588610c863dfc47e83190f0624220a1c58711be0a2c1438860821f088472882c70d1903b62c7901c81d7076c38d81c30f863e043de83070f7103a618a87c4817b1a1c3d7407782861ee202fc3190c31017601984ed09e2096c720405b8f2a14ac3c9405980b6016414682910d7a00cc358405b8da20dc402cc05900ee1b4202cc05b0d6a016436b826f052d016602c80ed041a0b2436d40598d6205cc121805900ba082202dc10f00b603a405e405b8556016c074851d01da165c10080eb0bda24fc235870103d21c2a02dc2ab00b6017c02c8b2080b7016c02f81e10a3a03b42cb820101d617b449f846b0dfd0aae07482cb00b6017c38f84510e2d0a5e100869c821f080434e826f01d201dc02d805f08861bba074c07701d2043c28e80ed0b2e331440e86eb0dd207a602f80590c2d03a6195826f0656043c100805f00b20aac07486a303d20a5c35641e98402043c07486a303d22c74166432b821e1474076820101d601dc1958b910de10cae087851d01da0804075832b01d22e44381805f00b20e0c186831b0bfa23fa195c10f0a3a03b410080eb06b61a7c46784630b9e1afc02d8059022218bc37042ab840201dc02d805d0d3e0aac350410f821e1b1c36c410f821e03b410080eb05961aac3968dd908c609bc392410f821e01dc37a86e90d8e1be42908cc50dd6296c376410f88ce03b410080eb12b503b607680770dfa0804357805b00b209bc3938a3d0e22044419540ed84021abc03b86fd00b60164390810f04de1c9c09c861f0e2211ac67c8437085631646bf83ad095203b4661420184021b7a195c6cd006614cc359420180ee080419586d500be1b5c79286d286570e2c681832b19b50e2e36786d106b7016c02e82aa854f0e2c03d420d80b20174106429587722f82100c43b11dd01de03b86df023310ec06140eb9f72162203bc07701d60464390805b00be110a08cc6d5018610e402d805f03c23c9438440eb80ee02f638c871300b6017c228407780b6016436f85970186000403b8863087223fc19580eb02221aa203bc0770002165c05e83a90fc203ac23381190d46296c353411988d2119435240bd8186107c19587e1198a119c05e811901821c2208cc05b00b2044205ec6c30d82296c36240778002030c2cb8077017a10e437040bd8d7e016c02c8111065603ac34f407780ee2d1c43185ff0d8901de20086db0002165c28c80eb040201dc6f780bd1ed601f41d28119034e096c5964119859a046402c83b9054d046602f805919f502f65a5848480ef08042cb851901d6030c27584f10b620b341d280bd08ce0da408c80770aa20a5203bc35b00ee163c00b87368233017c02c805d19ae2b2c79a85510232334205ec18d0a3203ac2df805b00b201f405e8f351a320fac19183f3198232f42928cba817b063402c805d017a3322200c00100be017420081eb0dcd100602f805d168e07ac43343a980020caa1cac3710b450e4e3db84ef12010d9e28f909485c7170448c42d18ee6259409d89a8855318543f7834705c5091e1b380ca8447103401f89da835b0dc442041698cde1964209866a82270c8c19480430359030e000816910be16ec111800109e205a408980c30fbe0aa4198824710c611fc2138b1d0f4e078c45087a88553088c000816902263db42c1824710c60aa42598d1b09850aa600083950e96219a111c001044605a4089853b10bd088e00081690446219c154811314be1d2c4318657112d088e00082a902d2030c111886307260b44444439399b2193444b42d1963a044a111c113096605a432b8223112e256444442a982d20004451416985520b440b4838792222e9448242a9870e0aa47b642d19eda091c2dd84f104fa044c061859d0b060b441ca818d07260ea45eb817510120cc423f84271c1a0eec70e43a9926620321cacb5f1b7e0b52168c3a91eda16ec061811309e2091c1ca859d05a21f5c5d587e285a313c45eb840104b20b443ed8531196d10063cc874b0f3d0e4e278839317ae1e5a1d4cf6d0186044c123858102ea0ea4382892114be23fa1d4cbd7119a243c43a881112062c746b788f4872b0e1c2dd84f101861f7c28f86210a42155c28c827d031a0e5431685a0872b05d46888d17068a34521c9c4f10f720b443de4387822612cc18684c084a70e1c2874169822614b47b6859d02d1084e1ca83dc82d328e42ec41138fbe3db42ce80c302d2084c08982531a422f5c1c983a913d6213c23f8a9705490ea63ef8f6d02d2084c089858504a6030c5eb8393079a182c3348409136d0e4e4f08847054a0afc4a989f3174a16dc47f42538fbe094c3df42d188fe2a5c5af425382d2030c0ba8bd282271f7c089880f02d2030c5eb4113842605a40618f6d0b3a160c3ef82d11a42054412a82a50272) (ReplayFast.packedGroup 6 0x166c04780970612029204bc08f012e165c2cc828d09f20aac0ff808f0b92165c2cc859b0656067c59788490c4a22fa155c43d0b9215ec2bb85970b36212456d875f17150a360ff808f03eb166c052c31503e9023e04b81ff011e02941d78bcd0b2e07242ae82ab09e5063e1d78bcc814b023c03085c90b2e16642e380a517da2f345bd832317720d1c2c68345149e01943a28bf8814b023c03085c90b2e16642e3859b03a602941d5818f148628dc1a2837b0b1a291c64e806503ef10f40468692831f17242bd85770afe165c2cc85c70afa362455e83b5077a143c0fb8021066e0eec27684bb04c22e2c21e804517e9029603085c90b2e16642e3832316f60e9c51d8bc305fe0d2c1948bc7003210f40fb8c3309c5023e0d580610b9216642e3832d014a013c047833d0682063c6dc8bb3165607241918b4d074e443417f85f506523f5c00c8d2b0519063e1ad818f17710296026832d00c217242cb85990b8e0d341c3803106b6293c0c781c717722d5419d82f102a600565fc843d093a129406985d317fa2c4456b812b014a106400a435b8aba0ecc6e6434d865a17242cc85c7040a074c5218339146e0c8c1d382ff0652285400c8db703ee0cc4286805d1b9908162e485990b8e2fb4527833917720c8c20a8de9007e1bca0c7c5991bd2063c0fb4097812e0812197c4530c31025e1978097061a165c2af834c812f171c2bd8096869b165c2cc859b153e2262197c5c70af601c404bc0970a21081603085c90b8e0cbc1ad8b7b040a0d321adc57b0b2e16642e3858d06b60d341da851500e1081619780610b92171c19e835b07560e1c1028b75070628aa1c3cb3514460e0e0e9830886b70cec19e81ff0b92165c2cc858d00ca0d6c1028b2f0e8a288a1adc5c916de1d14515434d964a08145b1432f964608145b0428d969a0a3453f8bf08657166c18a431f863605020c7c57b0b8e0ecc0c740458b2e0112184c5971b390b3618a819f16550b2e2e485c70b290aae2bd8577076640720fac5970b3607d214bc5970a7e1d646014291862a067a147c34717710a365a68bf109962f0a145ca271476132c52940418082218a143c3d1117909ee3a680bb10b102c613b80b084df1a6c49740878852021a089cc05022502360468fe881b3036416c82db1b6909967dd8ba0828704a4118827b0c76050a124c57b1b81016602c8632802b016400a420d80b237ea104c0591ac5078e02c8e44836701642f9419b80b2178a0a1c05914d504fe02c90d4821f24942138912811735644954041879a3952005c2b315050026020848b0012002c1378a1d0b562194045885f1756219a045c0410916002c137800910be022c236846b10b6296c42e408b8082002c0d58597042e064a005c0090356002c0cd4009808206ac13e808b0012003c0a4813d1f761782045c0410c862872020c13f00820884104813f00820884087808b02860e1a0bacba51221050e1108f6b028624345d28900828708840a18a95163a23ac4768e290f05050e49981b2821f010409f8221041204fc02082210286022c08781751209043e0a1813f00823dac110810f11f605d62168b40821f0fa43a3883d120101060ba813f0b5a043c045843310d23dac432804110be1d1c0a140419ed6219442c885f084e0cc43a58b1d10ce216c28c846700821f241678857058221d475a843910b905d609f85ad021e000406188630872217c43a885c827f06ac0ba800b851e002a045c1ab0116000418a810f10d606bc09f408b8356022c4da8175872a0022045c20d0116078a09fc17510c5022e106808b0a8206ac21c822110c6217c42c8bcb079a04fc23f824914ce21942ee8a8d0e7e099443386950c6908863218f7e841b08341108f7f027e16ac48f4221884e3dfc2d588dd0c3a2432106c20d079a10b45b988da841b022c43188ff063218320f1c201079a0d3430588fa82eb0d3442e410f8016022e13781e3035e09f408782211ed6030c20f817501160a1c407890d08fe0832143c62b0367202443a8806811706bc7b580c303560cbc12c808b0e9e035419184d10365088613781e3035e0a1c23f8220850f078c137827d021e06bc061841f02ea2de4061841f122224141068a5b10261d3c47b41e384de0a2c0f188e7027e0d34471879111b5078e145826f09160a1c5b48f6b11c62374213833110ea2c7446d88d90872078a143c26f051605d414388e7069a236c232843907d60c7a143c28b04de3dac47188dd08fe109c2d483e10ed6236a137c28b04fa06ac1218445087628742c285ab11ba0a2c1378ba511b509be14588e30c6e0c3469742438186107c0d7843b0403239447f400b84fa06ac005810f136906be21c80c2801705d4336892f0016410447c410f821e030c0d58077021e030c0d58315035e109c21189250402241a0d7c1ab021e030c18a8009174a241c0d78201829a1df20d7c10f018606ac18a8143124a11ec0d784891e2106be08780c3035606ba087c143083e043c21c843b0402082647f8ba5121508061008209044324441a688fa841311ec5d28b79120908067b5820108f60fa410485a9120108267b58ba50403243442f886d11f5043e0d582010412043c20f81af89f6050c0d581af00ee11ec110863f16be0afc1ce4221828611ec0ba820d97e62a7c26183390f6108260d58201051e)) (q (ReplayFast.packedGroup 6 0x9e0188e030062009c20f800705d6166450f82dd11ca236a013c0070aee166c013802b05ce01ca015c0270096001c0ee40278062009c70180d6804f165c27d81ab00d600ac01880270096001c2bd85c701a20b9c1ba815b011e0eb428785f101260cf45cb8b7d177a2c0c09482088127001c17385970b36036454e828110f5023e2cc8415019901ae01880270096001c2cb859916362cd458f84fb046206ac0358b25067a2c8c191839714c2023c55b80d10dca04a457b408f800e2c6c11881330dc901ae003837480630ebc02580070b32011c0188a4717122f1c0dd8065867a2ed4191839706e6177c53d4031800e16640298a2f146628ec118804d067628dc191839706e628440188093040e1a6409b83b11495014e003859906920d0c5d68b7f06460e5c0dd83730bbe29c2023ca23164a0d0c59740398b3226fc4ff40278096009c02e8b35174e00e42528052807301745278bf90686063a013c3dd0096001c2cb85c7004e08ac1cb84f3075e0a22013c3730762012c0038597075e13cc01c8a4f171e2cd45d38bfd004e024c1038047046204dc34c405d8b2e13ca029ca4f0056001c5c781bb04622c440948a4f000e2e3c04c81e2809f06440c6404b8096166c0c680070af615dc2cb88491f0e0ecc27d80eb09c21c3a025c3b3009607140ae81a9075e1ce2025c007076615ec2bb859703b60ebc127403b8b2e16642cd805e802b165c2cc859b0c320c6c64e4007800e165c00a803b039236ba01dc01500760a845274015800e00542cb859b0096013c1de8053179a017412a81ad06621c3a02ec5970b360b340784053800e165c2a984f2809f012c01d80150b2e013c0e781d3144601ac2cb85990b36186407883e10632108c422886b05020ffa027c57b0aee4262025c57b0aee012c84c80070b2e36ba025c0070076165c1de84f9179a293c7dd83b30409001e01d85970b36001c02584f9149e300c02b80190036068c19b8b55179a132c18a892a809700ec02581c900c9012e003857b0b8e012c0e9804f076a0424287808f052d013e02581d3000e165c2cd8bcd18062d54265870e8097001c01d857b0b2e171c025808f0a1e0ed41458a4f00ba13ca025c007007617242cb85c71256013c3e4828a800f17242bb85970b8e001c02581c903a613b412487eb076a023c029804e811f00542cb85f100d7095431f404b800e00ec2bb85970b8e166c18484fb1b3e063403587eb0556166c0c685971f0a3eec165804a80d7001c2cb84fb1b3e0a842cd818d0076165c1554007807615ec2bb84e10e7201ac0038a4e809f00ec2cb8599009d001e02b801b000d01ae01d8065838e293a027c3230b1a28da01dc03b0b8e0ed42e4804f00a72dec6f683af0741013e02781ab00760ed42e4857b0b2e16642e3859b0646014c0e781c9077a0ebc2878065176201ac26484f3060609e40d840658b320c8c01d8053075e36241da85c70af60ef4287804f039e165c1a3858d17ca01940fb85f080d72ecc5918b43177a026c6fc40538b320c8c01d83af00a5013e01d83af00760ed42e485c7009e0ca45bd404f809e16641918053851e2fb2027c03b076a17242cb85990b8e166c27d84f91b3e30dc0c681f516f60c8c025c04b05223822025c0150b32208c52f8828807700542cb85990b36012c01d804f17862af41a58323179a2f1c1b984fb087a15046cf848b031a2c94146802b00d5013e01d804b002a165c2cc859b06820cf45f68bb309f60c8c6cf8373031a0a340de8b2a8077012c18480090075012e0d5803b06b606ac01d81cf00962c940e48b4502a600ac00a8bc30136014c2fb85eb1f462a72025c5970b32166c1a08343067a012c5d98be5082a10f4066804f02922a8c03ec00f0349013e02780d6809706ac1ad803b809e00542cc827506460dcc6dc8397060a2a0200ac57b0aee16642cd81ff002a0a140c682c7180a073c0e09099066e0a2200ac1ff011e025c03e83af002a0d6c01cca8120760a2200ac1d3038e0ebc00a8a8100760a9a00ac5c90b2e16642e38b3515022d545e68bdf2076012c0a982f517720cec01c801480fb025c0c0807d03a62fb203ec181011e025c0cf81ff00fa290c5e1834317da2f940e480c48303023c04b819f03fe0bc403e8db9012e07fc047819f05e201f40e48181018b16642cb843d083e025c0ff808f033e01f40628aed0552003c3d64333893e2a42062c09703fe023c0cf807d0af615dc2cb85990b361a4c23c808d018a186407884e907c216a438741818b320ccc0b1407d8b92171c1da8ded074201ec03e801b066e0eec2cb85990d2610f40c08d5f09da0982178c5c90b8e40d469c82f1076a0ca66f683a085e3071c0e9857b0aee13945e681d30b92165c2cc85c70b360cfc5fc843d0d26174c0468db7059b0cc4720419f8b9216642e38a77033e29bc1918b7b074e29c417f8341065200fc508419f868e2a040e98a10812f023c0ff85c90b2e166404b819f059a02fc7dd82cb14de29dc2c6834500ca1d1453d42cd83fe023c04b828d0b2e166c155c29114450a362e485990b8e07d453b8341068e29c45378b7b064507d62cb859b059a165c2cd8341068e0d2c0fa8291164907d62e485970b32171c1da8ded07422ed403e843d07761a4a0cfcbed15023eec6dc8a4f014b37b4147409783fe0c240fa408f83fe) (q (ReplayFast.packedGroup 6 0x16642cd802d1f0218645f5802d006205240038f810076172409e83bf0956360c0224031805a165c2cd8599000e3e0430c8015006203540788423034a2a9a018c5990b36165c0d28597000e00b47c08a9300622a1a025c0150b36165c2cc861900760c8c0258b0301aa014a025c00716fa166c2cb859905be25bc54d402d8b32165c21e802c808b001c2cb8b7d160600c616f88e8805b165c2cc88bf0b32165c2cd802d187a18a430c402d802a001c17683bf019e2fd45538ad1077a36dc20c8bc6805700542cc8d6c80530d9c21e4027893a10f200ac015004e001c2e38398802b011400a802b004e15040038009005a0b5c7c082ed0766034401880291af62fec5c48233009500c62cb8599117e2a9a016c5970b36166430c802700560054022802d009e0c8c01880d100a72ed42118d7c8063001c5be8bb7160604ac16f8a9b0b36165c00485990052183c0818030809f009c01580070b2e16642cd83db12d6013c21e8b88809f00ac00a80450012166c013802d07b616642cb896b1ba202641b980d1176a2a9c0a7839700522bcc081806914f500b601d802d0012150400382d705da0ecc068804f009608cc6fa8bfa809f001c1a48b88809702640bd4045802a00ac013804500962fd41d78bc90b2e166421e833d07b60c8c5db404b808a00540158343075e2f22022c0150056013c02283af06862b12022c04f0056009c022804b15a1013e0158027008a104420c804b075e2f1a025c5970b3210f400385970b32166c1ed8f81193a296c30c40458056012c2bd85770afe165c2cd857d01e201141d684ba8097001c7c085970b3603c200ac5c90b2e16642cd8a4b0096286400a8a47082222fc254814d01e100560158027000e165c2cc843d07b612941918a3705da0052025c02b1496012c5238d7d081e0ebc51d404b800e17242cb85990b36034450a82ed1b861b8c08e8031801e25ba015c0310056009c00385c70ac617242cb8599077a012c50c8a471a2610f2025c5c90b2e16646d5843d095603445668341158900c600380270062171c2b183bd0096013c01585970b32166c0298a4b148e017451d4053800e350c2e38563077a13b42cb85990b36014c1a08be517d2017621e841912fa03c2029c0070b2e16642e38bc9178e2dfc09a843d06aa2d140d483b900421e6a027cbad17660d0451b404b800e009c2e3856300620ef42cb85990b360c34125843d12fa017a01cc4d309f100c60138009000e350c2cb84f9000e171c2b185370b2e166419587d514be1fb2015c5c9083e129c6bd4027806200e400381d50b3200ac0258a37082a009c5218597180a0bf451d833f148e28546db843d019a0ccc50c84191495012e013802b1486012c00385970b32166c19c8a3b149e13cc2698a530a861e247f48319001e275a015c04b006206ac01c80270b2e013c5a6822f00562fb427984c9176600b40038da10c4d00ae0138039009e2d340038da1006206ac2e485970b32171c2cd832317da13cc264802b180a0bfc14283a704322dac5518ab91f6217a2027c04b006206ac01c8599068e0d040278b43168a0c8c6f68ca9077a0dcc5328b1516b208cc2a18cac809f0d041a3804b006206ac01380070b2e16642cd802b1b1e13cc264804f157a134c5de85430f123fa400784411535013e2e485990b8e166c1918c0519520bfc14283a704322d8c54e8ab91f62140a015c031007200aa025c031035600e401380070b2e16645c28a2f167a368402585f51fae0d1c1a08b7d16fe2e3c65483bd09e62c6c5c981988097001c1a38b7d06822dfc6f68ab28063165c01380310096013c27d8bec809f165c27d8d8e8097165c02540318b2e00c4025c4fb149d00c62cb802700a613ec5f680a5006100e600385970b8e166c01c804b09ea1f340278b35044a0a42027c0070b8e166c0ae804e8097001c025803900ba0772035c0071fd9012e0ae81c50072001c6344039804e165c2cd8039009601ac5278a4309aa07145298a230a86133c1408a1480d701ac0ff804b0072009c00385970b32171c2cd807309ae13540e2822b1b16023c5f88bc304660cf41a18d0717663a2c16b832302260c4c2fa861906e60bbc5ea867f15ba0d5a047c5970b360d045e882330a86341c16b878880e7009c025803917da01cc60184db1b7101ce0d5857b0aee149c04784de80d7012c0d58039004e01cc03584d709b62fb4601808f811e363c59a408f8a8608cc2cc834717720c8c6f68373195a2a02035c02700e6012c01c8db909aa07146c5806b17a20d045f8406b8af616642e3806b17860cf45d98e8b064617d42fb83730cfe3e343188a770626143c5ea8a7305ea0d642808b6a80d7165c2cd806a80e7012c01c80270b2e166c5278a4309aa07145298a2300d7150c032c681103d014e013859709f636e2025c0530072009c26b84db17da012c6014053804e014c26a8db880a715ec2bb859710dd012e2a1804780121f0a01cc027000e2e3c5c28a2f09ae0d045bf4031966a001c2cb85c70b3608ac14840278096001c2cb8027006213cc27d8047148e00e451b833b06ea28ea01cca23148e001c2cc85c706460e5c11583d50071011e2cb804b004e00c427d800709e60dd40d580070b32011c0298b8900ca2f1a018ca4f166a2fe41d78052804f009c56c80071f020b4a015c00703a9) (ReplayFast.packedGroup 6 0xa86007837e847f003c11f429f801e24aa14dc00f053d0a660078afe852f003c30d41bf801e06fa147c00f1b650a3600785fa8517003c2c64289801e277a142c00f0eb10a0600789a484f3003c3ce4275801e1b2a12bc00f0db9094e00786fa849f003c14d424b801e0a62124c00f137908e600789f08467003c4894231801e279a115c00f1149086e0078984842f003c47c420f801e20aa105c00f1115082600789a0840b003c4b241f7801e26c20fac00f135107a6007873483cf003c3c541e3801e1cf20f0c00f10f50776007886a83b7003c44c41d5801e24ba0e4c00f11d1071e0078906838b003c3f241c1801e20da0dec00f10a906ee007884a8373003c41041b3801e28220d8c00f124906b600788d6834b003c4a041a3801e20520cfc00f12610666007876e832f003c3e8418f801e21020c3c00f0fb9060e00787fe8303003c3d0417b801e1d220b2c00f0f890576007878082b7003c3ae4153801e1f520a1c00f0ef104fe00789d6826b003c497852b126104ce1f58026819311b4064409d813a050a01ecfbb058e00f486f412b990a1dda093c5fd004d04960418a7c812711c404940e788ea01d409085230096039c85e410388b2009a07fcb01004d0346498892f0d7623e2041c1470b820512009c5c1076e0b5400940539c920b146408053001218b2029ce4919020c8c00082c5030e052c237848b02060b5c06884fb1b9e2eec041804b0c7241a44a58bbb1f76014c10f8c711c0a3a2c74440d181360f4c7dd8660808b002402280d11c9232040698c870fa21fb457587d481a3011413e80d114c61862068c27d008a034407f841f01e200bc5708c9c81ff011407f852300ea0f544b889c081ff09f402280d108de01ac3c48c9d063603fc64e83f501e20c8c1e384231db903fe068804504fa327418d846f00d61e241e186910e1e0fd434a832305a60ec41d98bdd14ba03fa068c9a511ae42940708d08813315a4262404581a209f404c841f086e0e24022861901e20c6452d8add193a095c0134045818a011204cc149027a037c69c809912c5034613e844f15ce18640a4846f134a0b3c068882f063204942e1812704fa022c06487890c2224ba093c0f107c2107c3b08c9c824b012c09182e3064a2e62068c44f059e2b9c0a4846f095e04940688c5e824b113c30c80f108460c646b38eaa821311f443b88bc81f710ec2358aa519f200dc10540eb9cee0b7c6dd40e995f6049425740d58e3a03c2003c0070bd9034e003898081a3001c2ac40c9800e1742062c007157502960038ac68137001c5584099800e19d204bc00714e9024e0038824811f001c52c408b800e08e2039c007042d01c6003838c80d7001c1c04069800e20ca02fc00702c9017600381e680a7001c40b4051800e2622025c0070b9901262338026801f0e8c1ca800f06e217c4237843713b231fc0a484dd14c632d42c7838f008640ec08e8515030612b40f98456808b1954237855a8077002454c40318d222432016c2fb027d009e0f480090f7600b401380310b5e03e44848915122e0c1c48d4031887223ba016c91d06e200c2015c007041d00a6293852d0115009e01588df005600a4223802d004e10ec6908a1d0b56246c30e8916805b00b401d80090f76242407c81e08077246c48a85ff121100c60148446805f001c0dc402d801e2472015c00f123a030c21d8029035e00ac4478ba5113500ae0d788fd122a0c6401588750ef500ae061841f16e100a6019802780121eea00ac4bf003a07cc05880c901f5001e00a85970b32166c1978015000e165c2cc8f81117d005600a802701a600b400385c70052158400a8563004e1664808857b0b2e166c5c48b2f154e0a040678b0d05da0b7c01d887b176a01c412983228053009c00a8007005200c401580cf01a60bb401d8bb48053009c6e48014804f009c5fc802f00520eec018402f805a009c5fd8007171208cc00a85c70a8215842b19011165e014c0d581cb16a2014402a90730cbe40dc53d8d83176a00ec16b8e6300d5009e014802f004e0ec40168007002a165c2cc8c0315ae2e3c5f68bcd046601242a180a106722ee419180d506e62c440938df70365009e0178029005a001c2cb85990b8e00c40138562806300b4018402f877600a6014802f002a011406a8bf8808b00b400385c70ac20f0c00a857b0aee165c2cc859b05da1e24424803b00aa1a445dc870f11a6137a014c015202200b4003802916362cdc5978ab716622a2c11980d5026a011457b4029802a00bc02981ab0052360c02580d515a22fd45da8aa7026a00ec16b84fe809700bc0148d83005a001c176805f00762ef45618bb715362c0c1198135008b02741064029802a165c8088053008a13cc2a081cb035600b400385c90b32017406a82ed0246012c01483228097017c025803b14dd017e003803b16f9012e0168007009608cc5c98b58809732b41b9821b009501762cb8053008a13cc2a081ab005a001c5fd8b8915a22fd453d8233009204d455a40538b2e166c027c00901d1011600a802f005a15ec2bb81cb203900be0178045005a001c2e385630aee17242bd857f0afa2fec5c484a717ea2f945e38543032e0ed425d4045808a2fe4017c0150b92165c2cc802f08790116196802d000e171c2b18031802a15dc2cb84fb03960922016c0070b2e)))) (q (q (ReplayFast.packedGroup 6 0x1c03380cb10e202e407a80e2817302b42c985e5000e019c04c85cb02b6047c05c80d30ade09e4225895f01c222e205ccc3d0c3207ec40c4099800e02b42f28067019602e425c815b023e02c464e88490e82071c0158069063605dc04c83f6817302e40b68651053d02e614f8067000e032c33b80d10a3202c40a580b9038e0f8c2d28a2d00d22064133828680d3019c08f806910c5052e00e8021097e052a05cc067023e001c06580b9097a18ac4318067000e02c4065820508fa149c287834f1e4608aa069c2ad03b9034600380ad0cee0a7c033815b023e034c06887890ca2264407940ad80ce025c056417d80120592056c19d00ce047c0be8177015a071c10b88bf063d06760338007015e0a5a0bec15b02fa001c0574191841e133a0bec15b00ce179445b822b051e3d840ed415b812e019e2f280668297008c0f9819c827f254c078413583760f340de411f800e068a080c00700d2068a062c4b10ad20fda034c0c502ee085c18d8141008a139a015c0b100d200cc431847d0056133c1058a25006622da015c03303b602c41f1802b041600cc43181db085a1d82058c5c10161038e14482a705a1034e0dc862b03c103460dd862b10c502c6132804a813711cc07a813305a202c433182a70171023e1f4821706a6112423d81b0805f04040f54007800e014c169800701a200bc1ef89d8805f001c01782b704ce20bc04780d303a9023e25a8574805f001c04780f50b82026c0ef81f103aa12d401780e281a3034417c82b703be1704003809b011e03d408f81d501c23cc425a850b169e0d3c0fb83d50165047e0ea83e3178204fa068c0d1000d0426417857501df0fa4119408f800e052404740e38a0e24dc0fb408f800e11bc08f8007011e03461388066811f001c15e82191eb2019e02281dc800f025c00381d5096a019c13280f5011e00f415c859305a20d3c071408f800e0754033826501ea023c1688593057a077c09a8b4e811f019c07a83b701fe0a5a003c06704ca001a033c067011e03440f885790576164415f803d061e06cc293854c81a3025c03381d501a200f4077810186a6085a077c4b501c503460cf808f812e023c0ea80d103ea22b411840d183aa1aec10486bb0a820642047c0670af216446df406781c2023c00481c5012e07d407781d500ce36fa047c08f0202025c068410181c204045f085271a45040607082bf0211023e070808f042e00e401e80ef03aa05f45f081dd0a4e348c39940ef86a6110c39d823081c7224c15d40bd85a20edc01340a5811a0a7c63e84b3048a130a046c001009d01c615f81190a5101760ad82930359004e08c801300ba00cc309807c80bb184c00980010232002405e81e8802711bc0a58013095601741d680e280bb252c237814b002612ac0298071073634e40774013811a01744a5814b08de004c10f405d80ba0edc071814b08de04741d8893d083e0a2c029894b011601ec00b80a502010176237814b023a014c4a584ab1702005c8238f8300b9087e176804b043e196a0fbc52b03ed0b9e12c8102832f1c340ea4181832e060452281e885c704cc12c840685c311b47124101887e0402013c45b004d0b7622e802685a3117c01342cd88c2009a165c361004d0aae1b48026854f0dbc013429b86ca009a145c487004d03de07b802681eb03d4013428987e2009a132c469004d09662328026849f118c013424d8b7e009a125c393038d05ae28d816a80db12f403642358012093a116c0090495089e01987c2843714b42a3420f8796082a102c7f90455078e13e8618833334c43458610832307dc23f87f91be20a6c2938ccd03a905fe653819882fb00f417b415783c604ec0dc4131921a1e6431587aa825b1edc43a87bc824b14d41808ad50315048684987b882271d9c0cc40f3841605dc10740ed80120aaa06ac4b514aa327201ec2d3007309647c082591fd2035401e80ab04b21484079832301da10f401c40ed8a420b845af855101aa13e407980ab0a420c8c01e828b0cc2012c23b82591aea0ec41d68adb03b211842c280ec81e7148406a8113007a096407983d70071044e055800104b214840898021003606443238d7f1c1e158c2b3806b026100f60008521007a0992079c0ab087900e62b185670072058a06ac2590a420a9452881c3066a0a7c06a85630a4e0ef429c81d50b4a0b5414e806b025a2d3c0d5825905ae14842a081ff03be055c11a8c41044e430c0e88e0f209a05fc32e824c81ab0cd414f8a5101560ecc1eb83af099a0a2c1918f27117e10f476a8e3709963b9a055c5f90aaa2d7c05582d5018e0afc013882f117902ae06a8b5f000202aa06acb5f024a09642908335053e3e6c6b784cd167e03540f882d481ab0afc2aa802703fa32bc063c09303aa2c5c0fa407585ae30f403a809305ae039c06a8427018d039e23c84170511031e24b8a21054d01d6056820500ea0494239882f0502212461e80e7045a05f445e8121018e03cc0134205824a08140e4812501e206b432581b0840b049464e8205089a086c5f1822a843707540138289159d08160928205043623740ea8c67089a009a007c00f1395034600780d0808b003c02242ab801e1e3a014c00f005109be007826e8553003c4a3405b801e016a05ec00f0179043e007810e854f003c1684245801e09120dac00f0369) (ReplayFast.packedGroup 6 0x63c3a581ba80db00a400280a500720a7c0ea80070b4a14c42eb869701ce0aa201cc0a5000a14fc1428039014a001414281d5011a0a7c014806d04aa148c65b406d919a019428281350a8900e61ee828d09e63c3a002c039053e0cdc002851b0a32029427983dd051a01c2002c00700da01ec05584710eda16f4002816a80fb043c20d407b80da029401c833709e60a7c03e8279055e01ea03ec4fd04dd01ee77d83310f9608e203bc2ab006901b6003861300da00e419b84f3051a0f7414f80719de20cc4348823880db001c309808d00da096c4bd406d800e023412d829f0b4a0e6401a8b6d04f22a5a01cc007097a0db403b843700da00e42878007076614e41df828d09e600d413c8f0a8073001c03b836d097a10dc036807107da0c2c00d829f0a321474109828d09e601ec67f8ef10c0600e2038c00707760ebc01a872304f21464038407786da12f400383ed00ee0c2c20285cb0e4501de1868a49053d01c6146860080a70c5c079403d8012061c0e282990c1500e619881b4806b04cc1734029810a001a007c1bb08fe063a003c07d000e00040ee4007801e001c03888cf0c520692003c071036200a40ea805300e200d44178007015a37c429582490bae02ec23e828302da00f2014c03900fa014c01a82d709fa07c428e882f00521fe42eb824902ba11f405d803d02da02c2029c07700e2014c0dd407782ee0242038c07100fa31f40be407180fa004c05c81c700fa053403b8013006a0ff44bc807105c238d41044077807201f4009814307fa0572007c07d016a053403b800f04fa02f40a88092817b09a403b800f050605dc05cc1c107fa063a05ac0770361003e01c807d0026003a03bc629006a17fc1244053807209f40e0823f0c9a063a01cc03900fa0b1401c807d00a609f40048153038a21d403b4093801201dc1fe8152807300e4048c4c70632071a01cc04502ee070431481ba806b01f40cf817d12fa01f401a8249117e030447f403582fa00e445f80348073067c03e897d02f900d60cf807d063200e4528809105ae100c11f814107f600d40bb816f07ca0f9c13a819b0cca08d2048c00100f9023e07681dc80fb03b40ee807d039203b430c87330d0603c203ec0ed0c32023c076807d1ec608aa03ec0450392023c0768ca700fa08ca047c31901da186203ec0bb1735017e0fa828d0545016e18b8c6c809712044864007800e00bc01c805b009500f633b802f0072170401e85911b7e024c047807d00be172c048819e811f16440178dbf04ee164c04785cb017a02d4152408f844a391c152405f8b8200bc01e85911b7e00e404985870b26017c047807d0b96089415a875f059901f60178039007a161c2c88dbf0b82164c02f808f00f9024e0ea85910b0e164c01c825500be023c03e85cb113a067a048c1d5047a0a7a03ec10308f21d7c03e408f83aa0d3c1dc83b509d20a147cf407d93720a142eb403d807a00bc01c819e807b00bc01e81d5096a20bc0cc404b83ce1fe40ae403d8072001c2e0851d03e22524128824104aa012c34a8049034e0a7c27a810706ba086c3e1402f812202e4017807500fa00f458980f705ca07bc13885211eb205b410c8189004606fc02483d705360e9a03ec075012200f400381dd0126164c15c80e100fa031404782491946237203ec091005e01f461e409381720244017807d00ea30f40038093018b050c43a815c8127077404980c717ce04ec23c80c50c31031e3b288da818b059c08680e10599024e2168618811f11fc04784210c31023e5f38b8311b501d6048802f00fa02e40998259011e024c03a80c7193a2374203841f1801023e017827104b204cc05c840b1eb20c340b6819680fb093c035402f805e038405c81d5012201f4047803d05ca077c0aa8216811f02442e0808b005e03840778279089501f601780e10172075404885c103ba01f4047808b0e6611f45208618811f023c1f18618811f3cc410b407d8172075404885c10c82024c047807511b900be05c81d5012200f415d81df00fa024c017407d8122001c01e8b1300fa0e7c30c40b9812200f429c8be081230b4c04882950ed102460ea82a10a56024425a882f1f3e175c1a78479033202b42c9810905cd024615081d5096a001c0ff829d0a5634c47cf81df01da077408986b703c602b405d828302f205c405c82bf0576038411b810d022204a416d809104a606541bb8548817317642b58c1a81630a0c135826d04ae071c137822d042e15cc332831d0622066a056c57104ce15b40cc40a38a3e253a04dc3cd033d021e52e81d51492021c2a7829e8133060c522817a810f0a640c0406980d2365c1a58c2080d30cfc1a18c2480cf0644431402b823e001c03380ad02b6026404380b10bca00ac0348c3d12ee11f4239844b01c2047455481391692028a034c17701e6218c23e83c5036d00ae00385e5010e02c403380cb023e071c034809b018a13140bb802b0521026e0e385e502b6040414740878bca001c0568067019614642e5809902b6026c13c813f01e20afc1f4844b01c2047415c81390b26198c043409b800e02b403380cb0a32172c0ad80f50136047409c8087987a03c423f8973093227241e58086813302e40038067019602b42f28099013609e4078882d01c2308a04cc00700ce032c04c851902b60a5a05cc0990b96)) (q (ReplayFast.packedGroup 6 0x23fc00980331376273c849862b057e0a9441a400b800600d409c804f0072004c00580330186107c0298055121a279401f804b0c0e0c6452e8b1d13da01244cf40558006014c01a8139009e030c20f89730072248a01ac055063200d2029c053079a004c01883cd02bd00d60298035005a005402781510026016c0194055802a0544027802d002600cc02a805700b7273c315883480af00d4029405580a6000c01980c3083e2dc4001804f005a002c061841f006a04aa029c2430005013e00181610029012e5eb883e802b000c00481190f7a0114004800b006600b43db8ba90e61004e0018b191ed6011c01a80030012004c58c802d02320052024c0490bcd00fe01680330efe02ec4dd40138026002c019802d11fe02ec3aa400b828e002a01ec5a50b4e2432005c00b05da012c10182c70925002e01f803d009e0bb412a80830016085410f811701ae326415e814480170ba4027803f0246046c06b800b0bdd00fe176804f04aa0ba47dd8057007e048c69682b30bdd013e001804b05d20bb401e80a91a72097c09e812302362c642e5805505aa076440280cb02960792025c0030232025c0a2403d807a2944022c0090f7100fe7dd811a807b000c01e811909e20024016812c807b000c0e185b50b06046440082d5019614e410e403b80121eaa01cc119000500ce001803302c2000400487a28067000c000811910c600cc01ac003079a030c20f81848067000c000802d0186107c45188ab112d00be1d68034805b06bc00140158fae0ff447f4001800200cc004801502421ef2015c90d08fe247a000c01500060de40008a1d0876179416780090b020884019819301160c8c3168eab18b60d0c1a58ea5075e3aa2011c00901021ee200ac5e5000200cc01d400d800616ec00184710b960884011802b09e23db42c2800d002a0c9c44a81cd1cc2269a015c4d90006008c7b68585002a11cc23885cb112a269c08380bf0ec5008e0018023018600ac2d980090006088412c81310cce0fa4240895308960afc54c80e10572099c51687be8057000c247802380063db42c1858509de088412c802b1492008c48685270ee100ae18684088053036419d89b2804709642e585a109822924287856f0096142200ac637080a29e43478023000616ec00a810703a2074c606402394f218dc0068057002b000c0618886801f3db4001400d881200fc33c40079dde3c141a18c8a800b1a24001c029000609e4006882f04660fa403e4003800600a400a8007001e01d40158023193a001418b8015078a017a011c007000601d400a80330cee2204093400f81da06b40168007026600bc4af830d098e0a440d580150052008c52e8a490982131c0ea829f0ad2011416085db051a00e4794800e805f000c00a80290046327418b8b1d14ba1304263829f03aa15a414880450582176c01e800e805b03b4027803300060054017802d008a075c14f4045801a000c61b84ed05020b3c1da8eb8805f00a400a8007051a014c18b8b1d14ba0df414f81d5069e1474030402d8006005406a81d48053001c001802900ea00b40ee8015042e0c5c54f81a2805b001c001802900ea00540198677110210aa014c0ed03ba000c003804501e205fc0d68437138604cc56940238006072200ac00d000600bc00a802311ba0564635402381da00a400180ed005e30f40878622802b000c016800708e204cc02d807500ba00cc33b816d0a260bcc0f68023002a23340ea405d800600bc002805d01e2109c4b9405d805a00bc001805d000a05fc003800300b601d4099802f005a11c40068157027623740ac847f0f620ab202ec02f005a000c431817b03c20e44115405b811e09f40018063005f00b4003800300ca00bc033808f00ba00d41da805a80bb000c0168065005e0a0402e4067805a000c032802f0776016e02d81ac80cb03b4016882f09c6001c62c81d5000e000c078843708e204cc2408a8d0f12147c1ed842f076e32c2016c02d000e263c0ee406381e230f41409092801b023c006802d800600ac140827d008a03c48498c3c801b001c0768003065a016c0d6807503460774016813304b203c462c8c3d08fe0ab425984b5053e0754171800d083e288464e402d800e000c07680f109020fa4196805b035a01d40d1882f02fe07240bb804d0896176c22485d7025e0b6416182f508621ae4108850106b2018c016405b800603b4078829d0502254c001829d059e0a0400380ed01e220bc02d843700ca11e407f81050561019600182810739016e00180f1212230f201cc22700c900a600180f0800b30f4001c0070c2608cc0018029036209e404d896680070014001800d03aa1dd409380068007019c0018029051a00e402d4067800e04cc4af830d000a019c52e800d03a9019e0038003015d01866a38034800700a40338217051a0c5c1c284c70012018452e816d02ca000c0ea4067849a35bc003405f8c1606d41c2405b8472182c0d9403d82ee03cc0338098807300a401e803900a500f60dd805f03cd00e601c805b0c16057201cc60b031d00a601c8005005213b41eb80a28053001401c802903aa30dc1a782ab046609e47914029800e02ac0148291119900e601c803c80a7082430581f4807300142a781d5035600a400380ab14a2021c02988cc800b001c14f800503aa029401c80ab00da) (q (ReplayFast.packedGroup 6 0xc3400a805500f600640368075002e0eb41d783dd01fa004401c80cb004201c419d8eba80230f7423a83ad01fa146c2878af9079201bc25f8010804300e406580711d9d005e003801500aa01ec00c806d00ea006c1a2801f002e0ed41b18020803f0064003806d06321f6200ececf05b23a8200bc30d1a6e02dc28d807100723b3a003c01500aa006403a807b00da000400b801d078602641e283cd11ee001c1da83bd077602cc5ee80311bd2337c46981a900fd001e00a805500ea0074036801901320f141e688f708ea0f0c00b807b0272001c29f83b9077e0c8428d80b312a2010c08a860705b9001e33883c117ba0c8c17f852f059611f4003401d802e005409c806d0936026200bc01900ea01b404a8096802b00640368075013a005404a8017061a3d8200bc07500da006404e80150632052403a806d00c6006404e8095002a01ec755802f019e0334015801d002e007c0fc800a805f34a400080dd03a63a1c16c8090803300bc0368037001a01ec05280350446101c171840d0b0a0c34019809700aa0abc19882b1003201ca01ac0a501b900be036800d012600bc1a28097013600d4019402f80360ecc03a83b100da00dc03d80a5005e0ac475d890d0a5a2442017c0a5003600bc1d9806300ea0ec4049806d006e02a44888049084e120449182d905823bf43c283d5130623547338031039e01e449640a9803600bc036854b05b2010402e84810f95024e036803700f63ad4049801b07620ecc77a85d51df1024e031806d006e029403d8eb50152052406e82e303a6072c157809281530154042858518b1029600689f681470ce4198809681430f34100409d812e0c6447d409b884e0266524891e812f2924486409588460052049cef51c7a35c47478d35026e08ec050820c80cf0024049402b98120cda010c53f06720d1401c8ef88033008400c802a80a7108c21388fe809b34a476a8e871b9633ac026810b01390016002805300ce1362049c7c3079a023a003c007012631ec19f8c8e81270d2c5474071863201c202dc31900b5002e0058124800703ec0014091801609ea047c00b0889023625b8002810f002c0d04085943a000a041c00b04c50206005827280fb002c54c407b80160b4a03bc853000501d6690800280e7002c46840718016062a036c565000501a6324800280cf16cc00140658876000a031c5bb00050186278800280bf002c3d9405d8016237202dc00b11b5015e00586f680ab002c0a7405389de000a024c00b11cd011e00588e0807710e4001403180160982015c095048d006e00180490012006c0158901049628a2015c0030092000400d885d00a61a4448287150c56201a00dc00300a6011c21c80f90b5e0034015801b0b1e101a015c00308721884186802b0c3a32ac79489270a3a203a015ca491251006e0018439001a00ac01880210036276a018c003087200340188a1d006b16142034031800610e402982e30b5e00dc157817300a63c1477783430676322c59d8ede8057000c02984390b5e00dc07c80570056015415781731e0a3bbc6ab842700622442015c00300a610e42d7803701f2011c02d803b0056187401a403b8006014c2d780f90a7e10e401b8f051dde3c346ab84270075016e01e84790bae399c01d860b1241015e0018439001a09fc50e405585560d4403b40538092004c0018439001a103420383ef1f0a269a016c02d0e5d00d64888035124501260248009174a1a12024cba5009201140018691121a1594028c41f11c901260048ba50f72000c5d281750e2a25d440440478016012402388dc8093000c3ef800b009223740288eed0662238a028c00b077a0eec7848f0505a61712024c0030016000402485ab0aca2874222842711b90126001800b11ba108c46d8049009e2a9423c88e70f96238a027c00b084e2382025c003001600040c984448093002c001800911ba011c69087b2808f000c005841f087222ac46d40418016238a01dce67121d00e618c8228805f0ec40174037801a210c72540358662109c776402d800600b401a843500723474278803b000610d42388a0d1a3a13c466e80370a2e16cc19b8169084900e602480410072011a024c03b0083217c0d58707007300d401680390a56010201cc5a70072010606488668073000c655853d0bad00d64318035008201241c8800b0071012607c80028083000c07c88a3079e000c2d780308073109c3a18878806b002c01a80090f4900d64318391007500b601680350072010443f8b1d121901064318041078a00243d340418c16218a01cc035007200fe0c980028073000c01a846b086a00e407d86370b0a162c02885b8807300b401a80390516000c005803508d610d401f84af006e22544c3802d00720eec68582d3077e0edc020807310ce07f442b80e500d236146cd85011b490106005806b04ba158c28c8f66807f000c01a802d0072128425b40398016000c2358435095200dc32983f90ce6014427b4035800600d401682c900720f0c5528479007e2c743e58888807f22141e388ba807300b4434869110c900d600184391a420104431860b10bd00b600185af00063dac01640338d92000a016c0030b56287443180410c1600ea00ac9050a762402009c0090f6d002e001802d0072030c20f80350272002c47f8b5d005a005401c804f0016) (ReplayFast.packedGroup 5 0x180510001000e0018007000a23fc00480610002107c47d84550e52147c4754009800e000c47f8001083e23ec3a18904800f00ec0004005800200ec000841f002622ac022400380ca00060018005075e002c0038001008a003c198801100c602142c2801521e201a40048797008a005c2118013001a101a00bc009010e38f4747822f1dea006424084830946040c01380890dc633cc37282070046404470640158006001c250808c802301140078331075e023c213847f07623bd2001c0050036002c0038001001201143cb800f0662000c033808f084e0f140c680150a3e020470681770f45000e0008007008a003c198800900161e5c00d8063010a01dc2c080110696108c0098037000600b47c2818d02ee30c2008c077001e0cc43cb84f7031a12cc045801512b2004c01b802d02ee3832007c0090f7d002e00380450012001403d800b001e020c04f853f0c9e0044213804a80230024003801d00bd003e005807b000e0024035800f001a161c00982f9063229743e0400b80f6001c0228009000a01f4005808300c6157400880371086004c21183191d5500461b58f85014d002e004800700fa01ec022800b07660ef41df83b900360ac43718a6d059a1204765833f1d6d002e004800700fa001401e80110a42158c1ec800a80230024003807d00f600fc008401580121ed2008c001000e01140478067084e11fc00d83b11d95002e0008007008a42440474007801601b402080150036001c005805d075e005c198852d0766004477c4007800e002c0368040800f002c02e8017000e1f2c00cc4790902093c254400b80f6005400d800b0762007a005c015003601b41d78007003200a4006800f0b0e0094075800b12da0ae200fc0150036001c03683af003203644d98029003e025c209840f1a9a353a00fc007095201b44fb8053012d006600c81d300c5006600380de802f01d4003806d002e00344fb80da802f24a41af8904802b0f0c003806d00ea005c00a84ad095e018c57d83bb001a11bc0b18107013a074c04a807b014e26cc02d804c802b006400f8923014600540108b86802b0d1400a4021808e0b6c6e980370141007e00c83c3079a2444198842708fe008403d801f05b60122010cdd30776378a00fc0a70776123200bc3c3000e01b403a80e9002e028c00cc91f079a24a200bc1ab00ea01b418683c3000e03a442180151ba6005c06f80bf1ded005e74782df002e3be41df8ef50922011a00bce8f0786182402b805900f63ad200ac09b012d0046027805c800f01b403a801500aa001c18680110a7e0c8400f4011800e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34337 : (runProg 6 (evenMask 217) (s34337,get4 s34337 0) p34337).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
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
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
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
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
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
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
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
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4361 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4573 := (m.poolC true [41, 52] [2] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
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
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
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
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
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
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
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
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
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
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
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
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h27 h28 h30 h36 h46 h50 h52 h54 h63 h64 h74 h76 h91 h94 h100 h103 h107 h114 h127 h128
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u103 (R u71 Z322 71) 103)
  have u69 := (R u103 (R u71 Z326 71) 103)
  have u67 := (R u103 (R u71 Z329 71) 103)
  have u79 := (R u103 (R u71 Z331 71) 103)
  have u87 := (R u103 (R u71 Z332 71) 103)
  have u12 := (R u76 Z546 76)
  have u92 := (R u28 Z1394 28)
  have u39 := (R u103 Z1977 103)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u58 := (R u62 (R u57 (R u50 Z2970 50) 57) 62)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3882 u208 208)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u164 := (R Z3653 u208 208)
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
  have good : Claims4 f s34337 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5208 u27 27) u91 91),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1077,Z5833,Z1077,Z1077⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),Z6708,(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,⟨Z3373,Z7542,Z3373,Z3373⟩⟩,⟨⟨(R u7 Z302 7),Z5365,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u28 Z1302 28),(R Z6094 u52 52),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R u63 Z2413 63),Z6870,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3663,Z7705,Z3663,Z3663⟩⟩,⟨⟨(R (R Z651 u69 69) u79 79),(R (R Z5468 u27 27) u91 91),(R (R Z651 u69 69) u79 79),(R (R Z651 u69 69) u79 79)⟩,⟨(R u65 Z1698 65),Z6316,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2735,(R Z7032 u52 52),Z2735,Z2735⟩,⟨Z4523,(R Z7835 u52 52),Z4523,Z4523⟩⟩,⟨⟨Z895,Z5629,Z895,Z895⟩,⟨(R (R (R Z1948 u46 46) u54 54) u166 166),Z6508,(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z1948 u46 46) u54 54) u166 166)⟩,⟨(R u121 Z2954 121),(R Z7330 u52 52),(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R Z5027 u107 107)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z5245,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1121,Z5972,Z1121,Z1121⟩,⟨Z2243,Z6772,Z2243,Z2243⟩,⟨Z3424,(R Z7564 u52 52),Z3424,Z3424⟩⟩,⟨⟨(R u7 Z344 7),(R Z5386 u107 107),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1459,(R Z6148 u74 74),Z1459,Z1459⟩,⟨Z2489,(R Z6889 u74 74),Z2489,Z2489⟩,⟨Z4071,Z7729,Z4071,Z4071⟩⟩,⟨⟨(R (R Z703 u74 74) u94 94),(R (R Z5490 u27 27) u91 91),(R (R Z703 u74 74) u94 94),(R (R Z703 u74 74) u94 94)⟩,⟨Z1756,Z6368,Z1756,Z1756⟩,⟨(R u126 Z2813 126),(R Z7137 u74 74),(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z4643⟩,⟨⟨(R (R (R Z964 u67 67) u87 87) u91 91),(R Z5723 u107 107),(R (R (R Z964 u67 67) u87 87) u91 91),(R (R (R Z964 u67 67) u87 87) u91 91)⟩,⟨Z1971,Z6584,Z1971,Z1971⟩,⟨(R u57 Z3020 57),Z7387,(R u57 Z3020 57),(R u57 Z3020 57)⟩,Z5071⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5283 u107 107),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1182,Z6008,Z1182,Z1182⟩,⟨Z2306,(R Z6816 u52 52),Z2306,Z2306⟩,⟨Z3491,Z7618,Z3491,Z3491⟩⟩,⟨⟨(R Z464 u12 12),Z5413,(R Z464 u12 12),(R Z464 u12 12)⟩,⟨(R u63 Z1557 63),Z6200,(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R (R (R (R (R u50 Z2581 50) u52 52) u54 54) u58 58) u178 178),Z6924,(R (R (R (R (R u50 Z2581 50) u52 52) u54 54) u58 58) u178 178),(R (R (R (R (R u50 Z2581 50) u52 52) u54 54) u58 58) u178 178)⟩,⟨Z4271,(R Z7785 u52 52),Z4271,Z4271⟩⟩,⟨⟨(R Z781 u12 12),Z5549,(R Z781 u12 12),(R Z781 u12 12)⟩,⟨(R u36 Z1825 36),Z6416,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨Z2878,(R Z7166 u74 74),Z2878,Z2878⟩,Z4941⟩,⟨⟨Z997,Z5764,Z997,Z997⟩,⟨(R u103 Z2024 103),Z6632,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z7456,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩,(R (R Z5098 u27 27) u91 91)⟩⟩,⟨⟨⟨Z247,(R (R Z5319 u27 27) u91 91),Z247,Z247⟩,⟨(R (R Z1232 u72 72) u87 87),Z6046,(R (R Z1232 u72 72) u87 87),(R (R Z1232 u72 72) u87 87)⟩,⟨Z2347,Z6851,Z2347,Z2347⟩,⟨Z3550,Z7661,Z3550,Z3550⟩⟩,⟨⟨Z599,(R (R Z5436 u27 27) u91 91),Z599,Z599⟩,⟨(R (R (R Z1630 u30 30) u64 64) u160 160),Z6248,(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R (R Z1630 u30 30) u64 64) u160 160)⟩,⟨Z2661,Z7001,Z2661,Z2661⟩,⟨Z4383,(R Z7810 u52 52),Z4383,Z4383⟩⟩,⟨⟨(R u65 Z847 65),Z5601,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u103 Z1899 103),Z6462,(R u103 Z1899 103),(R u103 Z1899 103)⟩,⟨(R Z2926 u128 128),Z7245,(R Z2926 u128 128),(R Z2926 u128 128)⟩,Z4968⟩,⟨⟨Z1025,(R Z5797 u107 107),Z1025,Z1025⟩,⟨(R u57 Z2086 57),(R Z6668 u52 52),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3318,(R Z7481 u52 52),Z3318,Z3318⟩,Z5168⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R (R Z5213 u27 27) u91 91) u107 107),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z1097 u30 30) u150 150),Z5850,(R (R Z1097 u30 30) u150 150),(R (R Z1097 u30 30) u150 150)⟩,⟨(R Z2186 u74 74),Z6723,(R Z2186 u74 74),(R Z2186 u74 74)⟩,⟨Z3380,Z7546,Z3380,Z3380⟩⟩,⟨⟨(R u7 Z312 7),Z5370,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R (R (R Z1340 u74 74) u92 92) u94 94),(R Z6112 u74 74),(R (R (R Z1340 u74 74) u92 92) u94 94),(R (R (R Z1340 u74 74) u92 92) u94 94)⟩,⟨(R (R (R Z2450 u79 79) u107 107) u127 127),Z6874,(R (R (R Z2450 u79 79) u107 107) u127 127),(R (R (R Z2450 u79 79) u107 107) u127 127)⟩,⟨Z3670,(R Z7710 u52 52),Z3670,Z3670⟩⟩,⟨⟨Z657,(R (R (R Z5473 u27 27) u91 91) u107 107),Z657,Z657⟩,⟨(R u65 Z1704 65),Z6328,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R Z7051 u52 52) u74 74),(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R (R Z2743 u54 54) u61 61) u181 181)⟩,⟨(R Z4555 u107 107),Z7845,(R Z4555 u107 107),(R Z4555 u107 107)⟩⟩,⟨⟨Z907,Z5644,Z907,Z907⟩,⟨Z1952,Z6518,Z1952,Z1952⟩,⟨(R u121 Z2958 121),Z7347,(R u121 Z2958 121),(R u121 Z2958 121)⟩,Z5038⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5264,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1127 u94 94),Z5980,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2248,Z6778,Z2248,Z2248⟩,⟨Z3441,Z7582,Z3441,Z3441⟩⟩,⟨⟨(R u1 Z398 1),Z5392,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),(R Z6158 u74 74),(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨(R Z2503 u128 128),(R Z6894 u74 74),(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z4095,Z7771,Z4095,Z4095⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z5500 u27 27) u91 91),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R Z1762 u100 100) u114 114),Z6380,(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨Z2826,(R Z7148 u74 74),Z2826,Z2826⟩,Z4695⟩,⟨⟨(R (R (R Z969 u67 67) u87 87) u91 91),Z5736,(R (R (R Z969 u67 67) u87 87) u91 91),(R (R (R Z969 u67 67) u87 87) u91 91)⟩,⟨Z1975,(R Z6596 u52 52),Z1975,Z1975⟩,⟨(R u57 Z3032 57),Z7403,(R u57 Z3032 57),(R u57 Z3032 57)⟩,Z5078⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z5294,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1200,Z6016,Z1200,Z1200⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),Z6824,(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,⟨Z3501,Z7622,Z3501,Z3501⟩⟩,⟨⟨(R (R Z517 u12 12) u27 27),(R (R Z5421 u27 27) u91 91),(R (R Z517 u12 12) u27 27),(R (R Z517 u12 12) u27 27)⟩,⟨(R u63 Z1569 63),Z6210,(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨Z2613,Z6947,Z2613,Z2613⟩,⟨Z4303,Z7790,Z4303,Z4303⟩⟩,⟨⟨(R u76 Z797 76),Z5559,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R u36 Z1833 36),Z6426,(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R (R (R Z2902 u54 54) u64 64) u184 184),Z7182,(R (R (R Z2902 u54 54) u64 64) u184 184),(R (R (R Z2902 u54 54) u64 64) u184 184)⟩,Z4950⟩,⟨⟨Z1003,Z5771,Z1003,Z1003⟩,⟨(R u36 Z2043 36),Z6642,(R u36 Z2043 36),(R u36 Z2043 36)⟩,⟨(R u126 Z3205 126),Z7462,(R u126 Z3205 126),(R u126 Z3205 126)⟩,Z5111⟩⟩,⟨⟨⟨Z269,(R (R Z5324 u27 27) u91 91),Z269,Z269⟩,⟨(R u57 Z1242 57),Z6056,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u126 Z2384 126),Z6857,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3585,Z7673,Z3585,Z3585⟩⟩,⟨⟨Z620,(R (R Z5441 u27 27) u91 91),Z620,Z620⟩,⟨(R (R (R Z1655 u92 92) u94 94) u128 128),Z6270,(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R (R Z1655 u92 92) u94 94) u128 128)⟩,⟨Z2665,Z7011,Z2665,Z2665⟩,⟨Z4427,Z7816,Z4427,Z4427⟩⟩,⟨⟨(R u65 Z854 65),Z5609,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1905,Z6472,Z1905,Z1905⟩,⟨(R u57 Z2939 57),Z7262,(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z4983⟩,⟨⟨Z1046,(R Z5807 u107 107),Z1046,Z1046⟩,⟨(R u57 Z2095 57),Z6678,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3322,Z7493,Z3322,Z3322⟩,Z5184⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z5218 u27 27) u91 91),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),Z5954,(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨Z2196,Z6730,Z2196,Z2196⟩,⟨Z3386,(R Z7550 u52 52),Z3386,Z3386⟩⟩,⟨⟨(R u7 Z336 7),Z5375,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u28 Z1412 28),(R Z6124 u74 74),(R u28 Z1412 28),(R u28 Z1412 28)⟩,⟨Z2463,(R Z6879 u52 52),Z2463,Z2463⟩,⟨Z3823,Z7715,Z3823,Z3823⟩⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z5478 u27 27) u91 91) u107 107),(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨Z1717,(R Z6342 u52 52),Z1717,Z1717⟩,⟨Z2767,(R Z7087 u74 74),Z2767,Z2767⟩,⟨Z4583,(R Z7849 u52 52),Z4583,Z4583⟩⟩,⟨⟨(R Z914 u114 114),Z5710,(R Z914 u114 114),(R Z914 u114 114)⟩,⟨Z1959,(R Z6528 u52 52),Z1959,Z1959⟩,⟨(R u121 Z2962 121),Z7373,(R u121 Z2962 121),(R u121 Z2962 121)⟩,Z5051⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5272,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u7 Z1137 7),Z5988,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u36 Z2256 36),Z6799,(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨Z3447,Z7605,Z3447,Z3447⟩⟩,⟨⟨(R u65 Z427 65),Z5398,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1485,(R Z6168 u74 74),Z1485,Z1485⟩,⟨Z2507,(R Z6898 u74 74),Z2507,Z2507⟩,⟨(R (R Z4131 u27 27) u91 91),Z7776,(R (R Z4131 u27 27) u91 91),(R (R Z4131 u27 27) u91 91)⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z5506 u27 27) u91 91),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u36 Z1773 36),Z6390,(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R u63 Z2836 63),(R Z7152 u74 74),(R u63 Z2836 63),(R u63 Z2836 63)⟩,(R (R Z4906 u27 27) u91 91)⟩,⟨⟨Z973,Z5750,Z973,Z973⟩,⟨(R u103 (R u71 Z2012 71) 103),Z6606,(R u103 (R u71 Z2012 71) 103),(R u103 (R u71 Z2012 71) 103)⟩,⟨Z3105,(R Z7421 u52 52),Z3105,Z3105⟩,(R (R Z5088 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u36 Z160 36),Z5305,(R u36 Z160 36),(R u36 Z160 36)⟩,⟨Z1206,(R Z6024 u52 52),Z1206,Z1206⟩,⟨(R (R Z2321 u61 61) u173 173),Z6832,(R (R Z2321 u61 61) u173 173),(R (R Z2321 u61 61) u173 173)⟩,⟨Z3517,(R Z7630 u52 52),Z3517,Z3517⟩⟩,⟨⟨(R u76 Z579 76),(R (R Z5426 u27 27) u91 91),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R (R (R Z1603 u79 79) u87 87) u127 127),Z6218,(R (R (R Z1603 u79 79) u87 87) u127 127),(R (R (R Z1603 u79 79) u87 87) u127 127)⟩,⟨Z2642,Z6965,Z2642,Z2642⟩,⟨(R (R Z4319 u27 27) u91 91),(R Z7796 u52 52),(R (R Z4319 u27 27) u91 91),(R (R Z4319 u27 27) u91 91)⟩⟩,⟨⟨Z811,Z5564,Z811,Z811⟩,⟨Z1876,Z6434,Z1876,Z1876⟩,⟨Z2910,(R Z7200 u52 52),Z2910,Z2910⟩,(R (R Z4956 u27 27) u91 91)⟩,⟨⟨Z1012,Z5781,Z1012,Z1012⟩,⟨Z2050,Z6650,Z2050,Z2050⟩,⟨(R u63 Z3229 63),Z7468,(R u63 Z3229 63),(R u63 Z3229 63)⟩,Z5146⟩⟩,⟨⟨⟨Z291,Z5344,Z291,Z291⟩,⟨(R u121 Z1268 121),Z6074,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u126 Z2391 126),(R Z6861 u52 52),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3611,Z7677,Z3611,Z3611⟩⟩,⟨⟨Z631,(R (R Z5457 u27 27) u91 91),Z631,Z631⟩,⟨(R u1 Z1663 1),Z6284,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2710,Z7017,Z2710,Z2710⟩,⟨Z4443,(R Z7825 u52 52),Z4443,Z4443⟩⟩,⟨⟨(R u50 Z873 50),(R Z5617 u107 107),(R u50 Z873 50),(R u50 Z873 50)⟩,⟨(R Z1922 u69 69),Z6480,(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨(R u57 Z2946 57),Z7274,(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z5008⟩,⟨⟨Z1058,(R Z5814 u107 107),Z1058,Z1058⟩,⟨(R u121 Z2126 121),Z6686,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3326,Z7508,Z3326,Z3326⟩,(R (R Z5193 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5224,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1108,Z5962,Z1108,Z1108⟩,⟨Z2207,Z6757,Z2207,Z2207⟩,⟨Z3413,Z7558,Z3413,Z3413⟩⟩,⟨⟨(R u7 Z340 7),Z5380,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u28 (R (R Z1419 u12 12) u27 27) 28),(R Z6136 u74 74),(R u28 (R (R Z1419 u12 12) u27 27) 28),(R u28 (R (R Z1419 u12 12) u27 27) 28)⟩,⟨(R (R (R Z2478 u46 46) u64 64) u176 176),(R Z6885 u74 74),(R (R (R Z2478 u46 46) u64 64) u176 176),(R (R (R Z2478 u46 46) u64 64) u176 176)⟩,⟨Z3866,Z7722,Z3866,Z3866⟩⟩,⟨⟨Z693,(R (R Z5484 u27 27) u91 91),Z693,Z693⟩,⟨(R u50 (R u36 Z1726 36) 50),Z6356,(R u50 (R u36 Z1726 36) 50),(R u50 (R u36 Z1726 36) 50)⟩,⟨(R u126 Z2800 126),(R Z7101 u74 74),(R u126 Z2800 126),(R u126 Z2800 126)⟩,Z4623⟩,⟨⟨Z940,(R Z5717 u107 107),Z940,Z940⟩,⟨Z1965,Z6572,Z1965,Z1965⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7383,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,(R Z5064 u107 107)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5277 u107 107),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u7 Z1145 7),Z6000,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u76 Z2284 76),Z6810,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3471,Z7612,Z3471,Z3471⟩⟩,⟨⟨(R Z436 u74 74),Z5408,(R Z436 u74 74),(R Z436 u74 74)⟩,⟨(R Z1496 u94 94),Z6180,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u121 Z2544 121),(R Z6915 u52 52),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z4239,(R Z7780 u52 52),Z4239,Z4239⟩⟩,⟨⟨Z758,Z5517,Z758,Z758⟩,⟨(R u36 Z1819 36),Z6400,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u103 Z2854 103),(R Z7159 u74 74),(R u103 Z2854 103),(R u103 Z2854 103)⟩,Z4927⟩,⟨⟨(R u28 Z981 28),(R Z5757 u107 107),(R u28 Z981 28),(R u28 Z981 28)⟩,⟨(R u103 (R u71 Z2019 71) 103),(R Z6622 u52 52),(R u103 (R u71 Z2019 71) 103),(R u103 (R u71 Z2019 71) 103)⟩,⟨(R Z3121 u92 92),Z7440,(R Z3121 u92 92),(R Z3121 u92 92)⟩,(R (R (R Z5093 u27 27) u91 91) u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z5314 u27 27) u91 91),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1223,(R Z6032 u74 74),Z1223,Z1223⟩,⟨Z2342,(R Z6837 u52 52),Z2342,Z2342⟩,⟨Z3524,Z7654,Z3524,Z3524⟩⟩,⟨⟨(R u76 (R Z594 u74 74) 76),(R (R Z5432 u27 27) u91 91),(R u76 (R Z594 u74 74) 76),(R u76 (R Z594 u74 74) 76)⟩,⟨(R u28 Z1611 28),Z6232,(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨Z2655,Z6978,Z2655,Z2655⟩,⟨(R (R Z4355 u27 27) u91 91),(R Z7801 u52 52),(R (R Z4355 u27 27) u91 91),(R (R Z4355 u27 27) u91 91)⟩⟩,⟨⟨(R u1 Z828 1),Z5578,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R Z1894 u39 39),Z6446,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨Z2917,Z7232,Z2917,Z2917⟩,(R (R Z4962 u27 27) u91 91)⟩,⟨⟨(R Z1020 u92 92),(R Z5791 u107 107),(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨(R u103 Z2064 103),Z6658,(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨(R (R (R u63 (R Z3233 u61 61) 63) u64 64) u191 191),Z7476,(R (R (R u63 (R Z3233 u61 61) 63) u64 64) u191 191),(R (R (R u63 (R Z3233 u61 61) 63) u64 64) u191 191)⟩,(R Z5160 u107 107)⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u72 72),Z5349,(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨(R u121 Z1280 121),Z6084,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2401,Z6865,Z2401,Z2401⟩,⟨Z3647,Z7698,Z3647,Z3647⟩⟩,⟨⟨(R (R Z646 u69 69) u79 79),(R (R Z5462 u27 27) u91 91),(R (R Z646 u69 69) u79 79),(R (R Z646 u69 69) u79 79)⟩,⟨(R u1 Z1677 1),Z6296,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R (R Z2716 u100 100) u114 114),Z7023,(R (R Z2716 u100 100) u114 114),(R (R Z2716 u100 100) u114 114)⟩,⟨Z4459,Z7829,Z4459,Z4459⟩⟩,⟨⟨(R u50 Z884 50),(R Z5623 u107 107),(R u50 Z884 50),(R u50 Z884 50)⟩,⟨Z1931,Z6492,Z1931,Z1931⟩,⟨(R u121 Z2950 121),(R Z7290 u52 52),(R u121 Z2950 121),(R u121 Z2950 121)⟩,Z5019⟩,⟨⟨(R (R Z1073 u69 69) u87 87),Z5821,(R (R Z1073 u69 69) u87 87),(R (R Z1073 u69 69) u87 87)⟩,⟨Z2151,(R Z6694 u52 52),Z2151,Z2151⟩,⟨Z3353,Z7533,Z3353,Z3353⟩,Z5200⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z5209 u27 27) u91 91),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1079,Z5843,Z1079,Z1079⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),(R Z6710 u52 52),(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,⟨Z3375,Z7543,Z3375,Z3375⟩⟩,⟨⟨(R u7 Z304 7),Z5366,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R (R Z1313 u30 30) u58 58) u154 154),Z6100,(R (R (R Z1313 u30 30) u58 58) u154 154),(R (R (R Z1313 u30 30) u58 58) u154 154)⟩,⟨(R u63 Z2420 63),Z6871,(R u63 Z2420 63),(R u63 Z2420 63)⟩,⟨Z3665,Z7706,Z3665,Z3665⟩⟩,⟨⟨Z652,(R (R Z5469 u27 27) u91 91),Z652,Z652⟩,⟨(R u65 Z1700 65),Z6318,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2738,(R Z7034 u52 52),Z2738,Z2738⟩,⟨Z4527,(R Z7838 u52 52),Z4527,Z4527⟩⟩,⟨⟨Z901,Z5634,Z901,Z901⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),Z6512,(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,⟨(R u121 Z2955 121),Z7337,(R u121 Z2955 121),(R u121 Z2955 121)⟩,Z5032⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z5258,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R Z1123 u94 94),Z5974,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u36 Z2244 36),Z6773,(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨Z3425,Z7572,Z3425,Z3425⟩⟩,⟨⟨Z387,(R Z5387 u107 107),Z387,Z387⟩,⟨Z1461,(R Z6150 u74 74),Z1461,Z1461⟩,⟨Z2495,(R Z6890 u74 74),Z2495,Z2495⟩,⟨Z4079,(R Z7730 u52 52),Z4079,Z4079⟩⟩,⟨⟨(R (R Z704 u74 74) u94 94),(R (R Z5491 u27 27) u91 91),(R (R Z704 u74 74) u94 94),(R (R Z704 u74 74) u94 94)⟩,⟨(R (R Z1759 u100 100) u114 114),Z6370,(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,⟨(R u126 Z2818 126),(R Z7139 u74 74),(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z4655⟩,⟨⟨(R (R Z966 u67 67) u87 87),Z5728,(R (R Z966 u67 67) u87 87),(R (R Z966 u67 67) u87 87)⟩,⟨Z1972,Z6588,Z1972,Z1972⟩,⟨(R u57 Z3021 57),(R Z7393 u52 52),(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R (R Z5073 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5288,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1193,Z6010,Z1193,Z1193⟩,⟨Z2308,Z6817,Z2308,Z2308⟩,⟨Z3495,Z7619,Z3495,Z3495⟩⟩,⟨⟨Z493,Z5415,Z493,Z493⟩,⟨(R u63 Z1562 63),Z6202,(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨(R (R (R (R (R u50 Z2582 50) u52 52) u54 54) u58 58) u178 178),Z6926,(R (R (R (R (R u50 Z2582 50) u52 52) u54 54) u58 58) u178 178),(R (R (R (R (R u50 Z2582 50) u52 52) u54 54) u58 58) u178 178)⟩,⟨Z4275,Z7787,Z4275,Z4275⟩⟩,⟨⟨(R Z783 u12 12),(R Z5551 u107 107),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u36 Z1827 36),Z6418,(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨Z2888,(R (R Z7168 u52 52) u74 74),Z2888,Z2888⟩,Z4942⟩,⟨⟨Z999,Z5765,Z999,Z999⟩,⟨Z2030,Z6634,Z2030,Z2030⟩,⟨(R u126 Z3197 126),Z7457,(R u126 Z3197 126),(R u126 Z3197 126)⟩,(R (R Z5099 u27 27) u91 91)⟩⟩,⟨⟨⟨Z261,(R (R Z5320 u27 27) u91 91),Z261,Z261⟩,⟨(R (R Z1233 u72 72) u87 87),Z6048,(R (R Z1233 u72 72) u87 87),(R (R Z1233 u72 72) u87 87)⟩,⟨(R u126 Z2377 126),Z6852,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3581,Z7662,Z3581,Z3581⟩⟩,⟨⟨Z606,(R (R Z5438 u27 27) u91 91),Z606,Z606⟩,⟨Z1640,Z6252,Z1640,Z1640⟩,⟨Z2662,Z7003,Z2662,Z2662⟩,⟨Z4393,Z7812,Z4393,Z4393⟩⟩,⟨⟨(R u65 Z849 65),Z5604,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u103 Z1900 103),Z6466,(R u103 Z1900 103),(R u103 Z1900 103)⟩,⟨(R Z2928 u128 128),Z7258,(R Z2928 u128 128),(R Z2928 u128 128)⟩,Z4971⟩,⟨⟨Z1032,(R Z5798 u107 107),Z1032,Z1032⟩,⟨(R u57 Z2089 57),Z6672,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3319,Z7483,Z3319,Z3319⟩,Z5174⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z5214 u27 27) u91 91),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),Z5864,(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨(R Z2187 u74 74),Z6724,(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨Z3382,Z7547,Z3382,Z3382⟩⟩,⟨⟨(R u7 Z314 7),Z5371,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u28 Z1405 28),(R Z6114 u74 74),(R u28 Z1405 28),(R u28 Z1405 28)⟩,⟨Z2454,Z6875,Z2454,Z2454⟩,⟨Z3696,Z7712,Z3696,Z3696⟩⟩,⟨⟨Z663,(R (R (R Z5474 u27 27) u91 91) u107 107),Z663,Z663⟩,⟨Z1706,Z6332,Z1706,Z1706⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),(R Z7062 u74 74),(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩,⟨Z4559,(R Z7846 u52 52),Z4559,Z4559⟩⟩,⟨⟨Z911,Z5647,Z911,Z911⟩,⟨Z1954,Z6520,Z1954,Z1954⟩,⟨(R u121 Z2959 121),Z7364,(R u121 Z2959 121),(R u121 Z2959 121)⟩,Z5040⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5266,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1128 u94 94),Z5982,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u36 Z2250 36),Z6787,(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨Z3443,(R Z7586 u52 52),Z3443,Z3443⟩⟩,⟨⟨(R u1 Z404 1),Z5393,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),(R Z6160 u74 74),(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,⟨(R Z2504 u128 128),(R Z6895 u74 74),(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z4107,Z7772,Z4107,Z4107⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z5501 u27 27) u91 91),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R Z1764 u100 100) u114 114),Z6382,(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,⟨(R u63 Z2827 63),(R Z7149 u74 74),(R u63 Z2827 63),(R u63 Z2827 63)⟩,Z4703⟩,⟨⟨Z970,Z5743,Z970,Z970⟩,⟨Z1976,Z6600,Z1976,Z1976⟩,⟨(R u121 Z3046 121),Z7405,(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R Z5079 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5296,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1203,Z6018,Z1203,Z1203⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),(R Z6827 u52 52),(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,⟨Z3503,Z7624,Z3503,Z3503⟩⟩,⟨⟨(R Z519 u27 27),(R (R (R Z5422 u27 27) u91 91) u107 107),(R Z519 u27 27),(R Z519 u27 27)⟩,⟨(R Z1574 u27 27),Z6212,(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨Z2632,Z6953,Z2632,Z2632⟩,⟨Z4305,Z7791,Z4305,Z4305⟩⟩,⟨⟨Z800,Z5561,Z800,Z800⟩,⟨(R u36 Z1836 36),Z6428,(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨(R (R (R (R Z2904 u52 52) u54 54) u64 64) u184 184),Z7185,(R (R (R (R Z2904 u52 52) u54 54) u64 64) u184 184),(R (R (R (R Z2904 u52 52) u54 54) u64 64) u184 184)⟩,(R (R Z4952 u27 27) u91 91)⟩,⟨⟨Z1006,Z5772,Z1006,Z1006⟩,⟨Z2044,Z6644,Z2044,Z2044⟩,⟨(R u126 Z3207 126),Z7464,(R u126 Z3207 126),(R u126 Z3207 126)⟩,Z5123⟩⟩,⟨⟨⟨Z270,(R (R Z5325 u27 27) u91 91),Z270,Z270⟩,⟨(R u57 Z1244 57),Z6060,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u126 Z2386 126),Z6858,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3608,Z7674,Z3608,Z3608⟩⟩,⟨⟨Z621,(R (R Z5454 u27 27) u91 91),Z621,Z621⟩,⟨(R (R Z1656 u94 94) u128 128),Z6272,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨Z2697,Z7012,Z2697,Z2697⟩,⟨Z4431,(R Z7817 u52 52),Z4431,Z4431⟩⟩,⟨⟨(R u65 Z856 65),Z5610,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u103 Z1908 103),Z6474,(R u103 Z1908 103),(R u103 Z1908 103)⟩,⟨(R u57 Z2940 57),(R Z7263 u52 52),(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z4986⟩,⟨⟨Z1047,(R Z5808 u107 107),Z1047,Z1047⟩,⟨(R u121 Z2115 121),Z6680,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3323,Z7495,Z3323,Z3323⟩,Z5187⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z5219 u27 27) u91 91),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1103,Z5956,Z1103,Z1103⟩,⟨Z2198,(R Z6742 u74 74),Z2198,Z2198⟩,⟨Z3388,Z7552,Z3388,Z3388⟩⟩,⟨⟨(R u7 Z337 7),Z5377,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u28 (R (R Z1415 u12 12) u27 27) 28),(R Z6126 u74 74),(R u28 (R (R Z1415 u12 12) u27 27) 28),(R u28 (R (R Z1415 u12 12) u27 27) 28)⟩,⟨Z2472,Z6880,Z2472,Z2472⟩,⟨Z3824,Z7718,Z3824,Z3824⟩⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z5479 u27 27) u91 91) u107 107),(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨(R u50 Z1720 50),Z6348,(R u50 Z1720 50),(R u50 Z1720 50)⟩,⟨Z2769,(R Z7089 u74 74),Z2769,Z2769⟩,⟨(R Z4595 u107 107),(R Z7851 u52 52),(R Z4595 u107 107),(R Z4595 u107 107)⟩⟩,⟨⟨(R Z915 u114 114),Z5712,(R Z915 u114 114),(R Z915 u114 114)⟩,⟨Z1961,Z6530,Z1961,Z1961⟩,⟨(R u121 Z2963 121),(R Z7375 u52 52),(R u121 Z2963 121),(R u121 Z2963 121)⟩,Z5052⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5273,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u7 Z1139 7),Z5994,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u36 Z2259 36),Z6800,(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨Z3449,Z7606,Z3449,Z3449⟩⟩,⟨⟨(R u65 Z428 65),Z5399,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1487,Z6172,Z1487,Z1487⟩,⟨(R u57 (R u50 Z2509 50) 57),(R (R Z6899 u52 52) u74 74),(R u57 (R u50 Z2509 50) 57),(R u57 (R u50 Z2509 50) 57)⟩,⟨Z4183,Z7777,Z4183,Z4183⟩⟩,⟨⟨(R u7 Z722 7),(R Z5512 u107 107),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1791 u39 39),Z6392,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u63 Z2840 63),(R Z7153 u74 74),(R u63 Z2840 63),(R u63 Z2840 63)⟩,Z4917⟩,⟨⟨(R u28 Z975 28),(R Z5753 u107 107),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R u103 (R u71 Z2013 71) 103),Z6610,(R u103 (R u71 Z2013 71) 103),(R u103 (R u71 Z2013 71) 103)⟩,⟨(R Z3118 u128 128),Z7428,(R Z3118 u128 128),(R Z3118 u128 128)⟩,(R (R Z5089 u27 27) u91 91)⟩⟩,⟨⟨⟨(R Z162 u12 12),Z5308,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1207,Z6026,Z1207,Z1207⟩,⟨Z2325,Z6833,Z2325,Z2325⟩,⟨Z3519,Z7637,Z3519,Z3519⟩⟩,⟨⟨(R u76 Z581 76),(R (R Z5427 u27 27) u91 91),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R (R (R (R Z1604 u79 79) u87 87) u91 91) u127 127),Z6220,(R (R (R (R Z1604 u79 79) u87 87) u91 91) u127 127),(R (R (R (R Z1604 u79 79) u87 87) u91 91) u127 127)⟩,⟨Z2645,(R Z6969 u52 52),Z2645,Z2645⟩,⟨(R (R (R Z4335 u27 27) u91 91) u107 107),Z7798,(R (R (R Z4335 u27 27) u91 91) u107 107),(R (R (R Z4335 u27 27) u91 91) u107 107)⟩⟩,⟨⟨(R u1 Z814 1),Z5568,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1879,Z6440,Z1879,Z1879⟩,⟨Z2911,Z7209,Z2911,Z2911⟩,(R (R (R Z4957 u27 27) u91 91) u107 107)⟩,⟨⟨Z1015,Z5783,Z1015,Z1015⟩,⟨(R Z2054 u39 39),Z6652,(R Z2054 u39 39),(R Z2054 u39 39)⟩,⟨(R u63 Z3230 63),Z7470,(R u63 Z3230 63),(R u63 Z3230 63)⟩,Z5152⟩⟩,⟨⟨⟨Z292,Z5345,Z292,Z292⟩,⟨(R u121 Z1270 121),Z6076,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u126 Z2393 126),Z6862,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3613,(R Z7683 u52 52),Z3613,Z3613⟩⟩,⟨⟨Z632,(R (R Z5459 u27 27) u91 91),Z632,Z632⟩,⟨(R u1 Z1666 1),(R Z6288 u52 52),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2713 u100 100) u114 114),Z7018,(R (R Z2713 u100 100) u114 114),(R (R Z2713 u100 100) u114 114)⟩,⟨Z4453,Z7826,Z4453,Z4453⟩⟩,⟨⟨(R u50 Z877 50),(R Z5618 u107 107),(R u50 Z877 50),(R u50 Z877 50)⟩,⟨Z1924,Z6484,Z1924,Z1924⟩,⟨(R u57 Z2947 57),(R Z7281 u52 52),(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z5010⟩,⟨⟨Z1067,Z5818,Z1067,Z1067⟩,⟨(R u121 Z2128 121),Z6688,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3328,Z7509,Z3328,Z3328⟩,Z5195⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5227,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1114,Z5964,Z1114,Z1114⟩,⟨(R Z2210 u171 171),Z6758,(R Z2210 u171 171),(R Z2210 u171 171)⟩,⟨Z3415,(R Z7559 u52 52),Z3415,Z3415⟩⟩,⟨⟨(R u7 Z341 7),(R Z5382 u107 107),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u28 (R Z1420 u12 12) 28),(R Z6138 u74 74),(R u28 (R Z1420 u12 12) 28),(R u28 (R Z1420 u12 12) 28)⟩,⟨(R (R (R Z2480 u46 46) u64 64) u176 176),(R Z6886 u74 74),(R (R (R Z2480 u46 46) u64 64) u176 176),(R (R (R Z2480 u46 46) u64 64) u176 176)⟩,⟨Z3868,Z7723,Z3868,Z3868⟩⟩,⟨⟨(R (R Z699 u74 74) u94 94),(R (R Z5485 u27 27) u91 91),(R (R Z699 u74 74) u94 94),(R (R Z699 u74 74) u94 94)⟩,⟨(R u50 Z1729 50),Z6358,(R u50 Z1729 50),(R u50 Z1729 50)⟩,⟨(R u126 Z2806 126),(R Z7112 u74 74),(R u126 Z2806 126),(R u126 Z2806 126)⟩,Z4631⟩,⟨⟨(R Z942 u27 27),(R Z5718 u107 107),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨Z1966,Z6576,Z1966,Z1966⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7384,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩,Z5065⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5278 u107 107),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u7 Z1146 7),Z6002,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u76 Z2287 76),Z6811,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3472,Z7613,Z3472,Z3472⟩⟩,⟨⟨Z459,Z5409,Z459,Z459⟩,⟨(R Z1497 u94 94),Z6184,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u121 Z2547 121),Z6918,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z4243,Z7781,Z4243,Z4243⟩⟩,⟨⟨Z774,Z5518,Z774,Z774⟩,⟨(R u36 Z1820 36),Z6404,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R u103 Z2857 103),(R Z7162 u74 74),(R u103 Z2857 103),(R u103 Z2857 103)⟩,Z4933⟩,⟨⟨Z982,(R Z5758 u107 107),Z982,Z982⟩,⟨(R u103 (R u71 Z2021 71) 103),(R Z6624 u52 52),(R u103 (R u71 Z2021 71) 103),(R u103 (R u71 Z2021 71) 103)⟩,⟨(R (R Z3123 u92 92) u128 128),Z7453,(R (R Z3123 u92 92) u128 128),(R (R Z3123 u92 92) u128 128)⟩,(R (R Z5094 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z5316 u27 27) u91 91),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1226,Z6036,Z1226,Z1226⟩,⟨Z2344,Z6848,Z2344,Z2344⟩,⟨Z3545,Z7656,Z3545,Z3545⟩⟩,⟨⟨(R (R u76 (R Z595 u74 74) 76) u92 92),(R (R Z5433 u27 27) u91 91),(R (R u76 (R Z595 u74 74) 76) u92 92),(R (R u76 (R Z595 u74 74) 76) u92 92)⟩,⟨(R u28 Z1612 28),Z6236,(R u28 Z1612 28),(R u28 Z1612 28)⟩,⟨Z2658,Z6986,Z2658,Z2658⟩,⟨(R (R Z4359 u27 27) u91 91),Z7804,(R (R Z4359 u27 27) u91 91),(R (R Z4359 u27 27) u91 91)⟩⟩,⟨⟨(R u1 Z830 1),Z5581,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R Z1895 u39 39),Z6448,(R Z1895 u39 39),(R Z1895 u39 39)⟩,⟨Z2920,Z7239,Z2920,Z2920⟩,(R (R Z4963 u27 27) u91 91)⟩,⟨⟨(R Z1021 u92 92),(R Z5792 u107 107),(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨Z2070,Z6662,Z2070,Z2070⟩,⟨(R (R (R u63 (R Z3234 u61 61) 63) u64 64) u191 191),(R Z7477 u52 52),(R (R (R u63 (R Z3234 u61 61) 63) u64 64) u191 191),(R (R (R u63 (R Z3234 u61 61) 63) u64 64) u191 191)⟩,(R Z5161 u107 107)⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u72 72),Z5350,(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨(R Z1282 u91 91),Z6086,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2402,Z6866,Z2402,Z2402⟩,⟨Z3649,Z7699,Z3649,Z3649⟩⟩,⟨⟨(R (R Z647 u69 69) u79 79),(R (R (R Z5464 u27 27) u91 91) u107 107),(R (R Z647 u69 69) u79 79),(R (R Z647 u69 69) u79 79)⟩,⟨(R u1 Z1678 1),Z6300,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R (R Z2718 u100 100) u114 114),(R Z7025 u52 52),(R (R Z2718 u100 100) u114 114),(R (R Z2718 u100 100) u114 114)⟩,⟨Z4461,(R Z7830 u52 52),Z4461,Z4461⟩⟩,⟨⟨Z885,Z5625,Z885,Z885⟩,⟨Z1937,Z6500,Z1937,Z1937⟩,⟨(R u121 Z2951 121),Z7301,(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R Z5021 u107 107)⟩,⟨⟨(R Z1074 u69 69),Z5828,(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),Z6698,(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,⟨Z3355,Z7536,Z3355,Z3355⟩,Z5201⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z5211 u27 27) u91 91),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1082,Z5844,Z1082,Z1082⟩,⟨Z2183,(R Z6712 u52 52),Z2183,Z2183⟩,⟨Z3376,(R Z7544 u52 52),Z3376,Z3376⟩⟩,⟨⟨(R u7 Z305 7),Z5368,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R (R Z1336 u92 92) u94 94),(R Z6108 u74 74),(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨(R Z2423 u39 39),(R Z6872 u52 52),(R Z2423 u39 39),(R Z2423 u39 39)⟩,⟨Z3666,Z7707,Z3666,Z3666⟩⟩,⟨⟨Z653,(R (R Z5470 u27 27) u91 91),Z653,Z653⟩,⟨(R u65 Z1701 65),Z6324,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),(R Z7036 u52 52),(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩,⟨Z4535,Z7843,Z4535,Z4535⟩⟩,⟨⟨Z902,Z5636,Z902,Z902⟩,⟨(R (R (R Z1950 u46 46) u54 54) u166 166),Z6514,(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z1950 u46 46) u54 54) u166 166)⟩,⟨(R u121 Z2956 121),Z7339,(R u121 Z2956 121),(R u121 Z2956 121)⟩,Z5034⟩⟩,⟨⟨⟨Z35,(R Z5259 u107 107),Z35,Z35⟩,⟨(R Z1124 u94 94),Z5976,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2245,Z6774,Z2245,Z2245⟩,⟨Z3427,(R Z7576 u52 52),Z3427,Z3427⟩⟩,⟨⟨(R u1 Z389 1),(R Z5388 u107 107),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1464,(R Z6152 u74 74),Z1464,Z1464⟩,⟨Z2498,(R Z6892 u74 74),Z2498,Z2498⟩,⟨Z4083,Z7769,Z4083,Z4083⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z5492 u27 27) u91 91),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1760 u100 100),Z6374,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R Z2821 u114 114),(R Z7142 u74 74),(R Z2821 u114 114),(R Z2821 u114 114)⟩,Z4659⟩,⟨⟨(R (R Z967 u67 67) u91 91),Z5730,(R (R Z967 u67 67) u91 91),(R (R Z967 u67 67) u91 91)⟩,⟨Z1973,Z6592,Z1973,Z1973⟩,⟨(R u63 (R u57 Z3029 57) 63),Z7394,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩,Z5075⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5290,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1195,Z6012,Z1195,Z1195⟩,⟨Z2310,Z6821,Z2310,Z2310⟩,⟨Z3498,Z7620,Z3498,Z3498⟩⟩,⟨⟨(R (R Z514 u12 12) u27 27),(R (R Z5418 u27 27) u91 91),(R (R Z514 u12 12) u27 27),(R (R Z514 u12 12) u27 27)⟩,⟨(R u63 Z1563 63),Z6206,(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨(R (R (R (R u50 Z2585 50) u54 54) u58 58) u178 178),Z6940,(R (R (R (R u50 Z2585 50) u54 54) u58 58) u178 178),(R (R (R (R u50 Z2585 50) u54 54) u58 58) u178 178)⟩,⟨(R Z4279 u107 107),Z7788,(R Z4279 u107 107),(R Z4279 u107 107)⟩⟩,⟨⟨(R Z784 u12 12),(R Z5552 u107 107),(R Z784 u12 12),(R Z784 u12 12)⟩,⟨(R u36 Z1829 36),Z6422,(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184),(R (R Z7170 u52 52) u74 74),(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184),(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184)⟩,Z4944⟩,⟨⟨Z1000,Z5766,Z1000,Z1000⟩,⟨(R u36 Z2041 36),Z6636,(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨(R u126 Z3198 126),Z7458,(R u126 Z3198 126),(R u126 Z3198 126)⟩,(R (R Z5100 u27 27) u91 91)⟩⟩,⟨⟨⟨Z267,(R (R Z5322 u27 27) u91 91),Z267,Z267⟩,⟨(R Z1234 u72 72),Z6050,(R Z1234 u72 72),(R Z1234 u72 72)⟩,⟨(R u126 Z2380 126),Z6855,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3582,Z7667,Z3582,Z3582⟩⟩,⟨⟨Z609,(R (R Z5439 u27 27) u91 91),Z609,Z609⟩,⟨(R (R Z1653 u92 92) u94 94),Z6260,(R (R Z1653 u92 92) u94 94),(R (R Z1653 u92 92) u94 94)⟩,⟨Z2663,Z7006,Z2663,Z2663⟩,⟨Z4405,(R Z7813 u52 52),Z4405,Z4405⟩⟩,⟨⟨(R u65 Z851 65),Z5606,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1902,Z6468,Z1902,Z1902⟩,⟨(R Z2929 u128 128),Z7259,(R Z2929 u128 128),(R Z2929 u128 128)⟩,Z4975⟩,⟨⟨Z1038,(R Z5799 u107 107),Z1038,Z1038⟩,⟨(R u57 Z2091 57),Z6674,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3320,(R Z7484 u52 52),Z3320,Z3320⟩,Z5176⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z5215 u27 27) u91 91),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),Z5866,(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨(R Z2188 u74 74),Z6725,(R Z2188 u74 74),(R Z2188 u74 74)⟩,⟨Z3384,Z7548,Z3384,Z3384⟩⟩,⟨⟨(R (R u7 Z317 7) u39 39),(R Z5373 u107 107),(R (R u7 Z317 7) u39 39),(R (R u7 Z317 7) u39 39)⟩,⟨(R u28 Z1407 28),(R Z6118 u74 74),(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨Z2459,(R Z6876 u52 52),Z2459,Z2459⟩,⟨Z3754,Z7713,Z3754,Z3754⟩⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z5476 u27 27) u91 91) u107 107),(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨Z1712,Z6334,Z1712,Z1712⟩,⟨Z2761,(R Z7076 u74 74),Z2761,Z2761⟩,⟨Z4571,Z7847,Z4571,Z4571⟩⟩,⟨⟨(R Z912 u114 114),Z5648,(R Z912 u114 114),(R Z912 u114 114)⟩,⟨Z1955,Z6524,Z1955,Z1955⟩,⟨(R u121 Z2960 121),Z7367,(R u121 Z2960 121),(R u121 Z2960 121)⟩,Z5047⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5268 u107 107),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u7 Z1132 7),Z5984,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u36 Z2253 36),(R Z6791 u52 52),(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨Z3445,Z7597,Z3445,Z3445⟩⟩,⟨⟨(R u1 Z405 1),Z5394,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R Z6162 u52 52) u74 74),(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨(R Z2505 u128 128),(R Z6896 u74 74),(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z4111,(R Z7774 u52 52),Z4111,Z4111⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z5503 u27 27) u91 91),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1765,Z6384,Z1765,Z1765⟩,⟨(R u63 Z2830 63),(R (R Z7150 u52 52) u74 74),(R u63 Z2830 63),(R u63 Z2830 63)⟩,Z4711⟩,⟨⟨Z971,Z5745,Z971,Z971⟩,⟨(R u103 (R u71 Z2007 71) 103),Z6602,(R u103 (R u71 Z2007 71) 103),(R u103 (R u71 Z2007 71) 103)⟩,⟨Z3071,(R Z7409 u52 52),Z3071,Z3071⟩,Z5084⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z5303,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1204,Z6020,Z1204,Z1204⟩,⟨(R (R (R Z2319 u46 46) u61 61) u173 173),Z6828,(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R (R Z2319 u46 46) u61 61) u173 173)⟩,⟨Z3505,(R Z7625 u52 52),Z3505,Z3505⟩⟩,⟨⟨(R (R (R (R Z545 u67 67) u79 79) u91 91) u107 107),(R (R Z5423 u27 27) u91 91),(R (R (R (R Z545 u67 67) u79 79) u91 91) u107 107),(R (R (R (R Z545 u67 67) u79 79) u91 91) u107 107)⟩,⟨(R (R (R Z1600 u79 79) u87 87) u91 91),Z6214,(R (R (R Z1600 u79 79) u87 87) u91 91),(R (R (R Z1600 u79 79) u87 87) u91 91)⟩,⟨(R (R Z2634 u52 52) u179 179),Z6955,(R (R Z2634 u52 52) u179 179),(R (R Z2634 u52 52) u179 179)⟩,⟨Z4307,(R Z7792 u52 52),Z4307,Z4307⟩⟩,⟨⟨(R u76 Z803 76),Z5562,(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R (R (R u36 Z1844 36) u52 52) u164 164),Z6430,(R (R (R u36 Z1844 36) u52 52) u164 164),(R (R (R u36 Z1844 36) u52 52) u164 164)⟩,⟨Z2905,(R Z7186 u52 52),Z2905,Z2905⟩,(R (R Z4953 u27 27) u91 91)⟩,⟨⟨Z1008,Z5779,Z1008,Z1008⟩,⟨(R u36 Z2047 36),(R Z6646 u52 52),(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R (R u126 (R Z3210 u94 94) 126) u128 128),Z7465,(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R u126 (R Z3210 u94 94) 126) u128 128)⟩,Z5138⟩⟩,⟨⟨⟨Z272,Z5336,Z272,Z272⟩,⟨(R u57 Z1245 57),Z6068,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u126 Z2388 126),Z6859,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3609,Z7675,Z3609,Z3609⟩⟩,⟨⟨Z623,(R (R (R Z5455 u27 27) u91 91) u107 107),Z623,Z623⟩,⟨(R (R (R Z1658 u92 92) u94 94) u128 128),Z6276,(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R (R Z1658 u92 92) u94 94) u128 128)⟩,⟨Z2699,Z7015,Z2699,Z2699⟩,⟨(R Z4435 u107 107),Z7823,(R Z4435 u107 107),(R Z4435 u107 107)⟩⟩,⟨⟨Z864,Z5613,Z864,Z864⟩,⟨(R u103 Z1909 103),Z6476,(R u103 Z1909 103),(R u103 Z1909 103)⟩,⟨(R u57 Z2941 57),Z7266,(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z4987⟩,⟨⟨Z1049,(R Z5811 u107 107),Z1049,Z1049⟩,⟨(R u121 Z2117 121),(R Z6682 u52 52),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3324,(R Z7499 u52 52),Z3324,Z3324⟩,Z5188⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5220 u27 27) u91 91),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1105,(R Z5958 u74 74),Z1105,Z1105⟩,⟨Z2200,(R Z6743 u74 74),Z2200,Z2200⟩,⟨Z3390,Z7553,Z3390,Z3390⟩⟩,⟨⟨(R u7 Z338 7),Z5378,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u28 (R (R Z1417 u12 12) u27 27) 28),(R Z6128 u74 74),(R u28 (R (R Z1417 u12 12) u27 27) 28),(R u28 (R (R Z1417 u12 12) u27 27) 28)⟩,⟨(R (R (R Z2475 u46 46) u64 64) u176 176),(R Z6881 u52 52),(R (R (R Z2475 u46 46) u64 64) u176 176),(R (R (R Z2475 u46 46) u64 64) u176 176)⟩,⟨Z3825,Z7720,Z3825,Z3825⟩⟩,⟨⟨Z680,(R (R Z5481 u27 27) u91 91),Z680,Z680⟩,⟨(R u36 Z1723 36),Z6350,(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨Z2770,(R Z7090 u74 74),Z2770,Z2770⟩,⟨(R Z4603 u107 107),(R Z7852 u52 52),(R Z4603 u107 107),(R Z4603 u107 107)⟩⟩,⟨⟨(R Z916 u114 114),Z5713,(R Z916 u114 114),(R Z916 u114 114)⟩,⟨Z1962,Z6532,Z1962,Z1962⟩,⟨(R u121 Z2964 121),Z7377,(R u121 Z2964 121),(R u121 Z2964 121)⟩,Z5054⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5274,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u7 Z1141 7),Z5996,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2280,Z6801,Z2280,Z2280⟩,⟨Z3469,Z7607,Z3469,Z3469⟩⟩,⟨⟨(R u65 Z430 65),Z5400,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1490,Z6176,Z1490,Z1490⟩,⟨(R u57 (R u50 Z2512 50) 57),(R Z6900 u74 74),(R u57 (R u50 Z2512 50) 57),(R u57 (R u50 Z2512 50) 57)⟩,⟨(R (R Z4195 u27 27) u91 91),Z7778,(R (R Z4195 u27 27) u91 91),(R (R Z4195 u27 27) u91 91)⟩⟩,⟨⟨(R u7 Z723 7),Z5513,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u103 Z1803 103),(R Z6394 u52 52),(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨(R Z2848 u39 39),(R Z7154 u74 74),(R Z2848 u39 39),(R Z2848 u39 39)⟩,Z4919⟩,⟨⟨Z976,(R Z5754 u107 107),Z976,Z976⟩,⟨(R u103 (R u71 Z2016 71) 103),Z6614,(R u103 (R u71 Z2016 71) 103),(R u103 (R u71 Z2016 71) 103)⟩,⟨(R (R Z3119 u92 92) u128 128),Z7437,(R (R Z3119 u92 92) u128 128),(R (R Z3119 u92 92) u128 128)⟩,(R (R Z5091 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u76 Z181 76),Z5310,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨Z1219,Z6028,Z1219,Z1219⟩,⟨Z2330,Z6834,Z2330,Z2330⟩,⟨Z3521,Z7639,Z3521,Z3521⟩⟩,⟨⟨(R u76 Z590 76),(R (R Z5428 u27 27) u91 91),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R (R (R (R Z1605 u79 79) u87 87) u91 91) u127 127),Z6224,(R (R (R (R Z1605 u79 79) u87 87) u91 91) u127 127),(R (R (R (R Z1605 u79 79) u87 87) u91 91) u127 127)⟩,⟨Z2646,Z6974,Z2646,Z2646⟩,⟨(R (R Z4339 u27 27) u91 91),Z7799,(R (R Z4339 u27 27) u91 91),(R (R Z4339 u27 27) u91 91)⟩⟩,⟨⟨(R u1 Z817 1),Z5570,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1888,(R Z6442 u52 52),Z1888,Z1888⟩,⟨Z2914,Z7221,Z2914,Z2914⟩,(R (R Z4959 u27 27) u91 91)⟩,⟨⟨(R Z1017 u92 92),Z5784,(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨(R u103 Z2058 103),Z6654,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R u63 Z3231 63),(R Z7472 u52 52),(R u63 Z3231 63),(R u63 Z3231 63)⟩,Z5155⟩⟩,⟨⟨⟨Z293,Z5347,Z293,Z293⟩,⟨(R u121 Z1271 121),Z6080,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u126 Z2394 126),Z6863,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3644,(R Z7687 u52 52),Z3644,Z3644⟩⟩,⟨⟨Z635,(R (R Z5460 u27 27) u91 91),Z635,Z635⟩,⟨(R u1 Z1672 1),Z6292,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2714 u114 114),(R Z7020 u52 52),(R Z2714 u114 114),(R Z2714 u114 114)⟩,⟨Z4455,Z7827,Z4455,Z4455⟩⟩,⟨⟨(R u50 Z879 50),(R Z5621 u107 107),(R u50 Z879 50),(R u50 Z879 50)⟩,⟨Z1925,(R Z6486 u52 52),Z1925,Z1925⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R Z7285 u52 52),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩,Z5017⟩,⟨⟨(R (R Z1070 u69 69) u87 87),Z5819,(R (R Z1070 u69 69) u87 87),(R (R Z1070 u69 69) u87 87)⟩,⟨Z2136,Z6690,Z2136,Z2136⟩,⟨Z3351,Z7516,Z3351,Z3351⟩,Z5197⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5239,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1115,Z5968,Z1115,Z1115⟩,⟨(R Z2214 u171 171),Z6759,(R Z2214 u171 171),(R Z2214 u171 171)⟩,⟨Z3418,Z7561,Z3418,Z3418⟩⟩,⟨⟨(R u7 Z342 7),(R Z5383 u107 107),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1447,(R Z6142 u74 74),Z1447,Z1447⟩,⟨Z2485,(R Z6887 u74 74),Z2485,Z2485⟩,⟨(R (R Z4063 u27 27) u91 91),Z7727,(R (R Z4063 u27 27) u91 91),(R (R Z4063 u27 27) u91 91)⟩⟩,⟨⟨(R (R Z701 u74 74) u94 94),(R (R Z5486 u27 27) u91 91),(R (R Z701 u74 74) u94 94),(R (R Z701 u74 74) u94 94)⟩,⟨Z1730,Z6360,Z1730,Z1730⟩,⟨(R u126 Z2807 126),(R (R Z7116 u52 52) u74 74),(R u126 Z2807 126),(R u126 Z2807 126)⟩,Z4633⟩,⟨⟨(R Z943 u27 27),(R Z5721 u107 107),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨Z1968,Z6578,Z1968,Z1968⟩,⟨Z3018,Z7385,Z3018,Z3018⟩,Z5068⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5281 u107 107),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u7 Z1148 7),Z6004,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R Z2289 u100 100) u107 107),Z6812,(R (R Z2289 u100 100) u107 107),(R (R Z2289 u100 100) u107 107)⟩,⟨Z3473,Z7614,Z3473,Z3473⟩⟩,⟨⟨(R Z461 u12 12),Z5410,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R Z1498 u94 94),Z6188,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R u121 Z2550 121),Z6919,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨(R (R Z4255 u27 27) u91 91),Z7782,(R (R Z4255 u27 27) u91 91),(R (R Z4255 u27 27) u91 91)⟩⟩,⟨⟨(R Z779 u12 12),Z5534,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u36 Z1822 36),Z6406,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u103 Z2863 103),(R Z7163 u74 74),(R u103 Z2863 103),(R u103 Z2863 103)⟩,Z4935⟩,⟨⟨(R u28 Z984 28),(R Z5759 u107 107),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R u103 (R u71 Z2022 71) 103),Z6626,(R u103 (R u71 Z2022 71) 103),(R u103 (R u71 Z2022 71) 103)⟩,⟨(R u126 (R u121 Z3155 121) 126),Z7454,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩,(R (R Z5095 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z5317 u27 27) u91 91),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1229 u72 72) u87 87),Z6040,(R (R Z1229 u72 72) u87 87),(R (R Z1229 u72 72) u87 87)⟩,⟨Z2345,Z6849,Z2345,Z2345⟩,⟨Z3546,(R Z7658 u52 52),Z3546,Z3546⟩⟩,⟨⟨(R (R u76 (R Z596 u74 74) 76) u92 92),(R (R (R Z5434 u27 27) u91 91) u107 107),(R (R u76 (R Z596 u74 74) 76) u92 92),(R (R u76 (R Z596 u74 74) 76) u92 92)⟩,⟨Z1614,Z6240,Z1614,Z1614⟩,⟨Z2659,Z6987,Z2659,Z2659⟩,⟨(R (R Z4361 u27 27) u91 91),Z7808,(R (R Z4361 u27 27) u91 91),(R (R Z4361 u27 27) u91 91)⟩⟩,⟨⟨(R u65 Z840 65),Z5582,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1897 u39 39),Z6452,(R Z1897 u39 39),(R Z1897 u39 39)⟩,⟨Z2923,Z7241,Z2923,Z2923⟩,(R (R Z4964 u27 27) u91 91)⟩,⟨⟨(R Z1022 u92 92),(R Z5793 u107 107),(R Z1022 u92 92),(R Z1022 u92 92)⟩,⟨(R (R Z2082 u72 72) u100 100),Z6664,(R (R Z2082 u72 72) u100 100),(R (R Z2082 u72 72) u100 100)⟩,⟨(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191),Z7478,(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191),(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191)⟩,(R Z5163 u107 107)⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u72 72),Z5363,(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨Z1288,Z6088,Z1288,Z1288⟩,⟨(R u63 Z2404 63),(R Z6867 u52 52),(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3651,Z7701,Z3651,Z3651⟩⟩,⟨⟨(R (R Z649 u69 69) u79 79),(R (R Z5465 u27 27) u91 91),(R (R Z649 u69 69) u79 79),(R (R Z649 u69 69) u79 79)⟩,⟨(R u65 Z1689 65),Z6304,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2719,Z7026,Z2719,Z2719⟩,⟨Z4463,Z7831,Z4463,Z4463⟩⟩,⟨⟨Z891,Z5627,Z891,Z891⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),Z6502,(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,⟨(R u121 Z2952 121),Z7314,(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R Z5025 u107 107)⟩,⟨⟨(R (R Z1075 u69 69) u87 87),Z5829,(R (R Z1075 u69 69) u87 87),(R (R Z1075 u69 69) u87 87)⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),(R Z6702 u52 52),(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,⟨Z3357,Z7539,Z3357,Z3357⟩,Z5204⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R Z5212 u27 27) u91 91),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1088,Z5848,Z1088,Z1088⟩,⟨(R Z2185 u74 74),(R Z6713 u74 74),(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨Z3378,Z7545,Z3378,Z3378⟩⟩,⟨⟨(R u7 Z309 7),Z5369,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R (R (R Z1337 u74 74) u92 92) u94 94),(R Z6110 u74 74),(R (R (R Z1337 u74 74) u92 92) u94 94),(R (R (R Z1337 u74 74) u92 92) u94 94)⟩,⟨(R u103 Z2429 103),Z6873,(R u103 Z2429 103),(R u103 Z2429 103)⟩,⟨Z3668,Z7708,Z3668,Z3668⟩⟩,⟨⟨Z654,(R (R Z5471 u27 27) u91 91),Z654,Z654⟩,⟨(R u65 Z1703 65),Z6326,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),(R Z7047 u74 74),(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩,⟨Z4539,(R Z7844 u52 52),Z4539,Z4539⟩⟩,⟨⟨Z904,Z5643,Z904,Z904⟩,⟨Z1951,Z6516,Z1951,Z1951⟩,⟨(R u121 Z2957 121),(R Z7341 u52 52),(R u121 Z2957 121),(R u121 Z2957 121)⟩,Z5037⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5263,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1126 u94 94),Z5978,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u36 Z2247 36),(R Z6777 u52 52),(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨Z3428,Z7580,Z3428,Z3428⟩⟩,⟨⟨(R u1 Z392 1),Z5390,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),(R Z6154 u74 74),(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨(R Z2501 u128 128),(R Z6893 u74 74),(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨(R Z4087 u107 107),Z7770,(R Z4087 u107 107),(R Z4087 u107 107)⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z5499 u27 27) u91 91),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R Z1761 u100 100) u114 114),Z6376,(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨Z2825,(R Z7146 u74 74),Z2825,Z2825⟩,Z4667⟩,⟨⟨(R (R (R Z968 u67 67) u87 87) u91 91),Z5734,(R (R (R Z968 u67 67) u87 87) u91 91),(R (R (R Z968 u67 67) u87 87) u91 91)⟩,⟨Z1974,(R Z6594 u52 52),Z1974,Z1974⟩,⟨(R u63 (R u57 Z3030 57) 63),(R Z7395 u52 52),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩,Z5077⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z5293,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1197,Z6014,Z1197,Z1197⟩,⟨Z2313,Z6823,Z2313,Z2313⟩,⟨Z3500,(R Z7621 u52 52),Z3500,Z3500⟩⟩,⟨⟨(R Z515 u12 12),(R (R Z5420 u27 27) u91 91),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u63 Z1568 63),Z6208,(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨(R (R (R (R (R u50 Z2586 50) u52 52) u54 54) u58 58) u178 178),Z6943,(R (R (R (R (R u50 Z2586 50) u52 52) u54 54) u58 58) u178 178),(R (R (R (R (R u50 Z2586 50) u52 52) u54 54) u58 58) u178 178)⟩,⟨Z4299,(R Z7789 u52 52),Z4299,Z4299⟩⟩,⟨⟨(R u76 Z796 76),(R Z5557 u107 107),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R u36 Z1831 36),Z6424,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184),Z7179,(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184),(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184)⟩,Z4948⟩,⟨⟨Z1002,Z5770,Z1002,Z1002⟩,⟨(R u36 Z2042 36),Z6638,(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨(R u126 Z3204 126),(R Z7459 u52 52),(R u126 Z3204 126),(R u126 Z3204 126)⟩,Z5107⟩⟩,⟨⟨⟨Z268,(R (R Z5323 u27 27) u91 91),Z268,Z268⟩,⟨Z1235,Z6052,Z1235,Z1235⟩,⟨(R u126 Z2382 126),Z6856,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3583,Z7668,Z3583,Z3583⟩⟩,⟨⟨Z615,(R (R Z5440 u27 27) u91 91),Z615,Z615⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),Z6268,(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,⟨Z2664,Z7010,Z2664,Z2664⟩,⟨Z4407,Z7814,Z4407,Z4407⟩⟩,⟨⟨(R u65 Z853 65),(R Z5608 u107 107),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1903,Z6470,Z1903,Z1903⟩,⟨(R Z2930 u128 128),Z7261,(R Z2930 u128 128),(R Z2930 u128 128)⟩,Z4980⟩,⟨⟨Z1044,(R Z5800 u107 107),Z1044,Z1044⟩,⟨(R u57 Z2093 57),Z6676,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3321,Z7487,Z3321,Z3321⟩,Z5183⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5217 u27 27) u91 91),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),Z5869,(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨Z2194,Z6726,Z2194,Z2194⟩,⟨Z3385,Z7549,Z3385,Z3385⟩⟩,⟨⟨(R u7 Z335 7),Z5374,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u28 Z1409 28),(R Z6120 u74 74),(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨Z2461,Z6878,Z2461,Z2461⟩,⟨Z3756,Z7714,Z3756,Z3756⟩⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z5477 u27 27) u91 91) u107 107),(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨(R u50 (R u36 Z1715 36) 50),Z6340,(R u50 (R u36 Z1715 36) 50),(R u50 (R u36 Z1715 36) 50)⟩,⟨Z2766,(R (R Z7080 u52 52) u74 74),Z2766,Z2766⟩,⟨Z4573,(R Z7848 u52 52),Z4573,Z4573⟩⟩,⟨⟨(R Z913 u114 114),(R Z5708 u107 107),(R Z913 u114 114),(R Z913 u114 114)⟩,⟨Z1957,(R Z6526 u52 52),Z1957,Z1957⟩,⟨(R u121 Z2961 121),Z7371,(R u121 Z2961 121),(R u121 Z2961 121)⟩,Z5049⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5269,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u7 Z1135 7),Z5986,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2254,Z6798,Z2254,Z2254⟩,⟨Z3446,Z7599,Z3446,Z3446⟩⟩,⟨⟨(R u65 Z424 65),Z5395,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1484,(R (R Z6164 u52 52) u74 74),Z1484,Z1484⟩,⟨(R Z2506 u128 128),(R Z6897 u74 74),(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z4115,Z7775,Z4115,Z4115⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z5504 u27 27) u91 91),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u36 Z1768 36),Z6386,(R u36 Z1768 36),(R u36 Z1768 36)⟩,⟨(R u63 Z2834 63),(R Z7151 u74 74),(R u63 Z2834 63),(R u63 Z2834 63)⟩,Z4905⟩,⟨⟨(R u28 Z972 28),Z5748,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R u103 (R u71 Z2010 71) 103),Z6604,(R u103 (R u71 Z2010 71) 103),(R u103 (R u71 Z2010 71) 103)⟩,⟨(R (R (R (R Z3092 u52 52) u58 58) u64 64) u188 188),Z7417,(R (R (R (R Z3092 u52 52) u58 58) u64 64) u188 188),(R (R (R (R Z3092 u52 52) u58 58) u64 64) u188 188)⟩,Z5086⟩⟩,⟨⟨⟨Z141,Z5304,Z141,Z141⟩,⟨Z1205,(R Z6022 u52 52),Z1205,Z1205⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),Z6831,(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,⟨Z3506,(R Z7628 u52 52),Z3506,Z3506⟩⟩,⟨⟨(R u76 Z577 76),(R (R Z5424 u27 27) u91 91),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R (R (R Z1602 u79 79) u91 91) u127 127),Z6216,(R (R (R Z1602 u79 79) u91 91) u127 127),(R (R (R Z1602 u79 79) u91 91) u127 127)⟩,⟨(R (R Z2635 u52 52) u179 179),Z6956,(R (R Z2635 u52 52) u179 179),(R (R Z2635 u52 52) u179 179)⟩,⟨(R (R Z4315 u27 27) u91 91),Z7793,(R (R Z4315 u27 27) u91 91),(R (R Z4315 u27 27) u91 91)⟩⟩,⟨⟨(R (R Z808 u72 72) u79 79),Z5563,(R (R Z808 u72 72) u79 79),(R (R Z808 u72 72) u79 79)⟩,⟨Z1871,Z6432,Z1871,Z1871⟩,⟨Z2908,Z7199,Z2908,Z2908⟩,(R (R Z4955 u27 27) u91 91)⟩,⟨⟨Z1009,Z5780,Z1009,Z1009⟩,⟨(R u36 Z2048 36),(R Z6648 u52 52),(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R u63 Z3228 63),(R Z7466 u52 52),(R u63 Z3228 63),(R u63 Z3228 63)⟩,Z5143⟩⟩,⟨⟨⟨Z290,(R Z5343 u107 107),Z290,Z290⟩,⟨(R u57 Z1254 57),Z6070,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u126 Z2390 126),Z6860,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3610,(R Z7676 u52 52),Z3610,Z3610⟩⟩,⟨⟨Z625,(R (R Z5456 u27 27) u91 91),Z625,Z625⟩,⟨Z1659,Z6278,Z1659,Z1659⟩,⟨Z2701,Z7016,Z2701,Z2701⟩,⟨Z4439,Z7824,Z4439,Z4439⟩⟩,⟨⟨(R u50 Z871 50),Z5615,(R u50 Z871 50),(R u50 Z871 50)⟩,⟨Z1914,Z6478,Z1914,Z1914⟩,⟨(R u57 Z2945 57),(R Z7270 u52 52),(R u57 Z2945 57),(R u57 Z2945 57)⟩,Z4989⟩,⟨⟨Z1054,(R Z5812 u107 107),Z1054,Z1054⟩,⟨(R u121 Z2119 121),(R Z6684 u52 52),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3325,Z7506,Z3325,Z3325⟩,Z5190⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5222,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1106,(R Z5960 u74 74),Z1106,Z1106⟩,⟨Z2206,(R Z6747 u74 74),Z2206,Z2206⟩,⟨Z3412,Z7554,Z3412,Z3412⟩⟩,⟨⟨(R u7 Z339 7),Z5379,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u28 (R (R Z1418 u12 12) u27 27) 28),(R Z6134 u74 74),(R u28 (R (R Z1418 u12 12) u27 27) 28),(R u28 (R (R Z1418 u12 12) u27 27) 28)⟩,⟨(R (R (R Z2477 u46 46) u64 64) u176 176),(R Z6884 u74 74),(R (R (R Z2477 u46 46) u64 64) u176 176),(R (R (R Z2477 u46 46) u64 64) u176 176)⟩,⟨Z3854,(R Z7721 u52 52),Z3854,Z3854⟩⟩,⟨⟨Z687,(R (R Z5483 u27 27) u91 91),Z687,Z687⟩,⟨(R u50 (R u36 Z1724 36) 50),Z6352,(R u50 (R u36 Z1724 36) 50),(R u50 (R u36 Z1724 36) 50)⟩,⟨Z2771,(R Z7091 u74 74),Z2771,Z2771⟩,(R Z4607 u107 107)⟩,⟨⟨(R Z938 u27 27),Z5715,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1963,Z6570,Z1963,Z1963⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7378,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R (R Z5058 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5275,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u7 Z1143 7),Z5998,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u76 Z2281 76),(R Z6804 u52 52),(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3470,Z7608,Z3470,Z3470⟩⟩,⟨⟨(R u65 Z431 65),Z5401,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1495 u94 94),Z6178,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u57 Z2518 57),Z6911,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z4211,Z7779,Z4211,Z4211⟩⟩,⟨⟨(R u7 Z725 7),Z5516,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R (R Z1815 u67 67) u100 100) u107 107),Z6398,(R (R (R Z1815 u67 67) u100 100) u107 107),(R (R (R Z1815 u67 67) u100 100) u107 107)⟩,⟨Z2852,(R Z7158 u74 74),Z2852,Z2852⟩,(R (R Z4922 u27 27) u91 91)⟩,⟨⟨(R u28 Z978 28),(R Z5756 u107 107),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R u103 (R u71 Z2018 71) 103),Z6618,(R u103 (R u71 Z2018 71) 103),(R u103 (R u71 Z2018 71) 103)⟩,⟨(R (R Z3120 u92 92) u128 128),Z7438,(R (R Z3120 u92 92) u128 128),(R (R Z3120 u92 92) u128 128)⟩,(R (R Z5092 u27 27) u91 91)⟩⟩,⟨⟨⟨(R (R (R Z190 u67 67) u72 72) u100 100),(R (R Z5313 u27 27) u91 91),(R (R (R Z190 u67 67) u72 72) u100 100),(R (R (R Z190 u67 67) u72 72) u100 100)⟩,⟨Z1221,(R Z6030 u74 74),Z1221,Z1221⟩,⟨Z2334,Z6835,Z2334,Z2334⟩,⟨Z3522,Z7652,Z3522,Z3522⟩⟩,⟨⟨(R (R u76 (R Z593 u74 74) 76) u92 92),(R (R Z5429 u27 27) u91 91),(R (R u76 (R Z593 u74 74) 76) u92 92),(R (R u76 (R Z593 u74 74) 76) u92 92)⟩,⟨Z1606,(R Z6226 u52 52),Z1606,Z1606⟩,⟨Z2649,Z6976,Z2649,Z2649⟩,⟨(R (R Z4343 u27 27) u91 91),Z7800,(R (R Z4343 u27 27) u91 91),(R (R Z4343 u27 27) u91 91)⟩⟩,⟨⟨(R u1 Z823 1),Z5577,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1893 u39 39),(R Z6444 u52 52),(R Z1893 u39 39),(R Z1893 u39 39)⟩,⟨Z2916,(R Z7225 u52 52),Z2916,Z2916⟩,(R (R Z4961 u27 27) u91 91)⟩,⟨⟨(R Z1018 u92 92),Z5786,(R Z1018 u92 92),(R Z1018 u92 92)⟩,⟨(R u103 Z2059 103),Z6656,(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191),Z7474,(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191),(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191)⟩,(R Z5158 u107 107)⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),Z5348,(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R u121 Z1279 121),Z6082,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2396,Z6864,Z2396,Z2396⟩,⟨Z3645,Z7697,Z3645,Z3645⟩⟩,⟨⟨Z644,(R (R Z5461 u27 27) u91 91),Z644,Z644⟩,⟨(R u1 Z1675 1),Z6294,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R (R Z2715 u100 100) u114 114),Z7022,(R (R Z2715 u100 100) u114 114),(R (R Z2715 u100 100) u114 114)⟩,⟨Z4457,(R Z7828 u52 52),Z4457,Z4457⟩⟩,⟨⟨(R u50 Z882 50),(R Z5622 u107 107),(R u50 Z882 50),(R u50 Z882 50)⟩,⟨Z1928,(R Z6488 u52 52),Z1928,Z1928⟩,⟨(R u121 Z2949 121),(R Z7288 u52 52),(R u121 Z2949 121),(R u121 Z2949 121)⟩,Z5018⟩,⟨⟨(R (R Z1072 u69 69) u87 87),Z5820,(R (R Z1072 u69 69) u87 87),(R (R Z1072 u69 69) u87 87)⟩,⟨Z2145,Z6692,Z2145,Z2145⟩,⟨Z3352,Z7518,Z3352,Z3352⟩,Z5198⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5243,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1118,Z5970,Z1118,Z1118⟩,⟨Z2242,Z6763,Z2242,Z2242⟩,⟨Z3422,(R Z7562 u52 52),Z3422,Z3422⟩⟩,⟨⟨(R u7 Z343 7),(R Z5385 u107 107),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1458,(R Z6144 u74 74),Z1458,Z1458⟩,⟨Z2487,(R Z6888 u74 74),Z2487,Z2487⟩,⟨Z4067,(R Z7728 u52 52),Z4067,Z4067⟩⟩,⟨⟨(R Z702 u94 94),(R (R Z5489 u27 27) u91 91),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1743,Z6366,Z1743,Z1743⟩,⟨(R u126 Z2812 126),(R Z7122 u74 74),(R u126 Z2812 126),(R u126 Z2812 126)⟩,Z4635⟩,⟨⟨Z947,(R Z5722 u107 107),Z947,Z947⟩,⟨Z1969,Z6580,Z1969,Z1969⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z7386 u52 52),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩,Z5069⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5282 u107 107),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u7 Z1149 7),Z6006,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2295,Z6813,Z2295,Z2295⟩,⟨Z3489,(R Z7616 u52 52),Z3489,Z3489⟩⟩,⟨⟨(R Z462 u12 12),Z5412,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1553,Z6192,Z1553,Z1553⟩,⟨(R u121 Z2551 121),Z6920,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z4259,Z7783,Z4259,Z4259⟩⟩,⟨⟨(R Z780 u12 12),Z5547,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u36 Z1823 36),Z6408,(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨(R (R Z2873 u87 87) u127 127),(R Z7164 u74 74),(R (R Z2873 u87 87) u127 127),(R (R Z2873 u87 87) u127 127)⟩,(R (R Z4937 u27 27) u91 91)⟩,⟨⟨(R u28 Z987 28),Z5761,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R u103 (R u71 Z2023 71) 103),Z6628,(R u103 (R u71 Z2023 71) 103),(R u103 (R u71 Z2023 71) 103)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z7455,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩,(R (R Z5097 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z5318 u27 27) u91 91) u107 107),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1231 u72 72) u87 87),Z6044,(R (R Z1231 u72 72) u87 87),(R (R Z1231 u72 72) u87 87)⟩,⟨Z2346,Z6850,Z2346,Z2346⟩,⟨Z3547,Z7659,Z3547,Z3547⟩⟩,⟨⟨(R (R u76 (R Z598 u74 74) 76) u92 92),(R (R Z5435 u27 27) u91 91),(R (R u76 (R Z598 u74 74) 76) u92 92),(R (R u76 (R Z598 u74 74) 76) u92 92)⟩,⟨(R u28 Z1623 28),Z6244,(R u28 Z1623 28),(R u28 Z1623 28)⟩,⟨Z2660,Z6988,Z2660,Z2660⟩,⟨(R (R Z4363 u27 27) u91 91),Z7809,(R (R Z4363 u27 27) u91 91),(R (R Z4363 u27 27) u91 91)⟩⟩,⟨⟨(R u65 Z843 65),Z5598,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u103 Z1898 103),Z6460,(R u103 Z1898 103),(R u103 Z1898 103)⟩,⟨(R Z2925 u128 128),Z7242,(R Z2925 u128 128),(R Z2925 u128 128)⟩,Z4966⟩,⟨⟨Z1023,(R Z5794 u107 107),Z1023,Z1023⟩,⟨Z2083,(R Z6666 u52 52),Z2083,Z2083⟩,⟨Z3317,Z7480,Z3317,Z3317⟩,Z5167⟩⟩,⟨⟨⟨(R Z298 u69 69),(R Z5364 u107 107),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u28 Z1290 28),Z6092,(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨(R u63 Z2407 63),Z6869,(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3661,(R Z7703 u52 52),Z3661,Z3661⟩⟩,⟨⟨(R Z650 u69 69),(R (R Z5466 u27 27) u91 91),(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R u65 Z1692 65),Z6308,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2731,(R Z7029 u52 52),Z2731,Z2731⟩,⟨Z4515,(R Z7832 u52 52),Z4515,Z4515⟩⟩,⟨⟨Z892,Z5628,Z892,Z892⟩,⟨(R (R Z1946 u46 46) u166 166),Z6506,(R (R Z1946 u46 46) u166 166),(R (R Z1946 u46 46) u166 166)⟩,⟨(R u121 Z2953 121),Z7326,(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R Z5026 u107 107)⟩,⟨⟨Z1076,Z5832,Z1076,Z1076⟩,⟨(R (R Z2160 u58 58) u170 170),(R Z6704 u52 52),(R (R Z2160 u58 58) u170 170),(R (R Z2160 u58 58) u170 170)⟩,⟨Z3372,Z7541,Z3372,Z3372⟩,Z5206⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34337 ok34337)
